module

public import Gacs.Paper.Uniform.LiveScalarStripe
public import Gacs.Paper.Uniform.LiveScalarHoldCode
public import Gacs.Paper.Uniform.LiveCodeSum

/-! §19.11. At the end of the protection window each vote bank holds Hold at the Process entry xor the code word of the gated draw, on both boxes. Hold at the entry is the code word of the deterministic result and the encoder is additive, so the bank holds the code word of the expected header. It survives through the last physical call of the ballot. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def callAt (s : Level) (p : Plan) (i : ℤ) := date s.next i (resume s p) - 1

theorem resumed : resume s p = ballots s p+s.next.Q := (Nat.add_assoc _ _ _).symm

theorem ballotDate (f : Funded v (task y)) :
    s.next.process ≤ ballots s p ∧ ballots s p < resume s p ∧ resume s p < s.next.growing := by
  have q := (stages s.next).1
  rw [resumed]
  exact ⟨(Bands.counting f).first.1,by omega,(Bands.counting f).after.2⟩

theorem deadline (l : Fin 3) :
    s.next.process ≤ stageAt s p (l.val+1) ∧ stageAt s p (l.val+1) ≤ ballots s p := by
  have e := Nat.mul_le_mul_right (bench p s).passCost (show l.val+1 ≤ 3 from l.isLt)
  unfold ReadBack.stageAt ballots commitAt endPass done
  omega

theorem readXor {n : ℕ} {u w z : Strong.Word n} (e : ∀ j, u j = (w j ^^ z j)) (a : ℕ) :
    Upper.readBit u a = (Upper.readBit w a ^^ Upper.readBit z a) := by
  by_cases q : a < n <;> simp [Upper.readBit,q,e]

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
variable (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include cap ok codec

/-- The expected header is the deterministic result xor the gated draw. -/
theorem expectedSplit (j : Draw.Strip s) :
    Draw.expected v d x y j = (deterministic v y j ^^ Proc.drawn p d x j) := by
  rw [← overlay h reads md setup cap ok codec j,Draw.readyBit,hold h md reads setup cap ok codec,
    sample h reads codec md setup cap ok]
  rfl

/-- The code word of the expected header is the sum of the two code words. -/
theorem summed (g : Symbols s.next) (k : Bits s.next r) :
    response v d x y ok g k = (plainWord v y ok g k ^^ drawWord p d x ok g k) := by
  have e : bits v d x y r = fun a b => plainBits v y r a b ^^ drawBits p d x r a b := by
    funext a b
    exact readXor (expectedSplit h reads md setup cap ok codec) _
  unfold response plainWord drawWord
  rw [e]
  exact RS.binaryXor _ _ _ g k

theorem bank (l : Fin 3) (g : Symbols s.next) (k : Bits s.next r) :
    let a := index s.next g.val k.val
    registers v d x (callAt s p a) a (Slot.box (Slot.vote l.val) (rail s.next g)) =
      response v d x y ok g k := by
  intro a
  have e : a < s.next.Q := inside (s:=s.next) ok g k
  have pos : Wave.inside s.next a := ⟨by omega,by omega⟩
  have w := sides s.next _ pos
  have f := ballotDate reads.cost
  have en : Protection.endAt (visitAt p s a) = ballots s p := rfl
  have st : stageAt s p (l.val+1) = Protection.begin (visitAt p s a) +
      (l.val+1)*(visitAt p s a).passCost := rfl
  have base : registers v d x (date s.next a (ballots s p)) a
      (Slot.box (Slot.vote l.val) (rail s.next g)) = response v d x y ok g k := by
    have S := stored h reads md ok codec pos (rail s.next g) l
    rw [en,← st] at S
    have E : Proc.word v d x a (date s.next a (stageAt s p (l.val+1)))
        (Slot.box (Slot.vote l.val) (rail s.next g)) = drawWord p d x ok g k :=
      encoded h reads md setup cap ok codec l g k
    have H : Proc.word v d x a (entry s.next a) (Slot.box Slot.hold (rail s.next g)) =
        plainWord v y ok g k := holdCode h reads md setup cap ok codec g k
    rw [E,H] at S
    exact S.trans (summed h reads md setup cap ok codec g k).symm
  suffices ∀ t, date s.next a (ballots s p) ≤ t → t ≤ callAt s p a →
      registers v d x t a (Slot.box (Slot.vote l.val) (rail s.next g)) =
        response v d x y ok g k by
    exact this _ (by unfold callAt date;omega) le_rfl
  intro t start end₀
  induction t,start using Nat.le_induction with
  | base => exact base
  | succ t lo ih =>
    have active : t < date s.next a s.next.growing := by unfold callAt date at *;omega
    have beginAt : entry s.next a ≤ t := by rw [entry_date];unfold date at *;omega
    have q : s.next.Q ≤ s.next.compute := Fabric.available _
    have st' := stages s.next
    have age : Wave.count s.next a t < s.next.growing := by
      unfold date at active;unfold Wave.count;omega
    have late : ballots s p ≤ Wave.count s.next a t := by
      unfold date at lo;unfold Wave.count;omega
    have c := (h.sound t (by unfold date at active;omega) ((warmEntry _ _).trans ((Nat.sub_le _ _).trans beginAt))).clock
    have free := voteSafe v y pos ok l (rail s.next g)
      (n:=Wave.count s.next a t) (by have dl := (deadline (s:=s) (p:=p) l).2;omega)
    rw [← h.job reads pos beginAt active] at free
    have reach : Slot.box (Slot.vote l.val) (rail s.next g) < Slot.boxes := by
      fin_cases l <;> cases rail s.next g <;> decide
    have off : sharedSlot (Slot.box (Slot.vote l.val) (rail s.next g)) = false := by
      fin_cases l <;> cases rail s.next g <;> decide
    have ag : (current (d.site v x t a).blur).head.age = Wave.count s.next a t :=
      (Seed.located c root pos).2.trans (Nat.mod_eq_of_lt (by omega))
    have vi : Access.visit p (d.site v x t a).blur = visitAt p s a :=
      congrArg (fun r => (⟨s.next,r,p.setup⟩ : Visit)) (Seed.located c root pos).1
    have out : ¬(Protection.begin (Access.visit p (d.site v x t a).blur) ≤
        (current (d.site v x t a).blur).head.age ∧
        (current (d.site v x t a).blur).head.age <
          Protection.endAt (Access.visit p (d.site v x t a).blur)) := by
      rw [vi,ag,en]
      omega
    exact (saved c reads.cost codec reach off free (by rw [ag]; rw [entry_date] at beginAt; unfold Wave.count; unfold date at beginAt; omega) out).trans (ih (by omega))


end
end Gacs.Paper.Uniform.Live.Parity.Scalar
