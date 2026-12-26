module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveCold23
public import Gacs.Paper.Uniform.LiveProcBank
public import Gacs.Paper.Uniform.LiveRandomWord

/-! §19.11. Connect the seven-bit invariant to real calls
of the scheduled interpreter. Neither the carrier contents nor
the local timing within the 132 physical calls are assumed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

namespace Proc
variable {root : Turn.seat s.next x = 0}


private theorem shared (s : Level) (i : Ten.Input Card) :
    spares (Gacs.Paper.Uniform.Live.Deck23.lanesOf s i {}) := by
  intro k g
  rcases g with rfl|rfl
  · exact Gacs.Paper.Uniform.Live.Deck23.spared s i Slot.hold false (by decide)
  have other (j l : Bool) (f : Field) : 54 ≠ track j l f := by
    cases j <;> cases l <;> cases f <;> decide
  change Mail.code (Gacs.Paper.Uniform.Live.Deck23.lanesOf s i {}) 54 false = Mail.idle
  simp only [Gacs.Paper.Uniform.Live.Deck23.lanesOf,List.foldl,Mail.changed,ite_eq_right (other _ _ _)]
  rfl

theorem baseOps (z : Sample) (j : z.s.compute ≤ (current z).head.age) :
    initialOps .guarded z = Gacs.Paper.Uniform.Live.Deck23.lanesOf z.s (Access.pre z) {} := by
  exact Access.initial_late j

theorem stagesCorrect (v : Literal p m) (y : Wave.Triple s) (i : ℤ) (k : ℕ) :
    acts (workJob v y i k) (effect (event ⟨s.next,i,p.setup⟩ k)) := by
  unfold workJob event
  dsimp only
  split
  · apply refresh
  apply after

theorem physical (p : Plan) (z : Sample) (codec : p.codec = wires)
    (q : Access.cut z = false) (late : z.s.process ≤ (current z).head.age)
    (out : ¬(Protection.begin (Access.visit p z) ≤ (current z).head.age ∧
      (current z).head.age < Protection.endAt (Access.visit p z))) :
    (p.call z).effect.mail.narrow =
      run (Access.job p z) (Access.adv z) z.s (looks (input z)) (Access.initialOps p.mode z) (Access.sees z) := by
  have off : (clock z.s (current z).head.age).closing = false := decide_eq_false (by omega)
  rw [Access.wovenAll (Access.cold_done late),Protection.outside out,Access.endingOps,q,Bool.false_and]
  simp only [Live.hold,off,Bool.false_eq_true,ite_false,ite_self]
  simp only [Access.narrowOps,Access.codecRows,codec]
  rfl

/-- Inside its window the protected arm alone writes the narrow rail of a member. -/
theorem windowed (p : Plan) (z : Sample) (codec : p.codec = wires)
    (member : (current z).head.member = true)
    (on : Protection.begin (Access.visit p z) ≤ (current z).head.age)
    (off : (current z).head.age < Protection.endAt (Access.visit p z)) :
    (p.call z).effect.mail.narrow =
      Live.weave (looks (input z)) (visible
        (Protection.branch (Frontier.Binary.width z.s.next + utility z.s.next) wires
          (Access.visit p z) ((current z).head.age - Protection.begin (Access.visit p z)))
        (Access.sees z)) := by
  rw [Access.wovenAll (Access.cold_begun on),Protection.route,codec,ite_eq_left (by
    rw [member,Bool.true_and,decide_eq_true_eq]
    exact ⟨on,off⟩)]

variable (h : Colonies v d) (codec : p.codec = wires) (mode : p.mode = .guarded)
    (reads : TwoReads v d root y) (a : Wave.inside s.next i)

def word (v : Literal p m) (d : Seed s) (x i : ℤ) (t : ℕ) :=
  (d.memo v x t i).narrow

def elapsed (s : Level) (i : ℤ) (t : ℕ) := Wave.count s i t - s.process
def place (p : Plan) (s : Level) (i : ℤ) : Visit := ⟨s,i,p.setup⟩

include h codec mode reads a
theorem step (lo : entry s.next i ≤ t) (hi : t < date s.next i s.next.growing) :
    stepped (place p s.next i) (Frontier.Binary.width s.next.next + utility s.next.next)
      (elapsed s.next i t) (word v d x i t) (word v d x i (t+1)) := by
  have st := stages s.next
  have k := sides _ _ a
  have q : s.next.Q ≤ s.next.compute := Fabric.available _
  have top : t < 132*(s.next.U+s.next.process) := by unfold date at hi;omega
  have b := (h.sound t top ((warmEntry _ _).trans ((Nat.sub_le _ _).trans lo))).clock
  have age : s.next.process ≤ Wave.count s.next i t ∧ Wave.count s.next i t < s.next.growing := by
    rw [entry_date] at lo
    unfold date at lo hi
    unfold Wave.count;omega
  let z := (d.site v x t i).blur
  have localAge : (current z).head.age = Wave.count s.next i t :=
    (Seed.located b root a).2.trans (Nat.mod_eq_of_lt (by omega))
  have early : Access.cut z = false := by
    change Access.cut (d.site v x t i).blur = _
    rw [Access.cut,decide_eq_false_iff_not]
    intro bad
    have last : (current z).head.age = s.next.U-1 := bad.1.1
    omega
  have k₀ : z.s.process ≤ (current z).head.age := by rw [localAge];exact age.1
  have k₁ : z.s.compute ≤ (current z).head.age := by rw [localAge];change s.next.compute ≤ _;omega
  have va : Access.visit p z = place p s.next i :=
    congrArg (fun r => (⟨s.next,r,p.setup⟩ : Visit)) (Seed.located b root a).1
  have e₁ : Protection.begin (place p s.next i) =
      s.next.process + (place p s.next i).refreshCost := rfl
  have e₂ : Protection.endAt (place p s.next i) = s.next.process +
      (place p s.next i).refreshCost + Protection.cut (place p s.next i) := rfl
  have e₃ : Proc.cut (place p s.next i) = (place p s.next i).refreshCost +
      (3*(place p s.next i).passCost + (place p s.next i).gap) := rfl
  have e₄ : Protection.cut (place p s.next i) =
      3*(place p s.next i).passCost + (place p s.next i).gap := rfl
  have el : (current z).head.age = s.next.process + elapsed s.next i t := by
    rw [localAge];unfold elapsed;omega
  refine ⟨fun w₁ w₂ j bj => ?_,fun out j w => ?_⟩
  · have b₀ : word v d x i (t+1) j = (p.call z).effect.mail.narrow j :=
      (Seed.returned b x i reads.cost).narrow j (by
        unfold banked at bj;unfold Ribbon.count;omega)
    have member : (current z).head.member = true := by
      change decide ((d.site v x t i).data.center.2.1.kind = .member) = true
      exact decide_eq_true (Seed.member b x i)
    have on : Protection.begin (Access.visit p z) ≤ (current z).head.age := by
      rw [va,el,e₁];omega
    have off : (current z).head.age < Protection.endAt (Access.visit p z) := by
      rw [va,el,e₂];omega
    have W := windowed p z codec member on off
    rw [va] at W
    have ag : (current z).head.age - Protection.begin (place p s.next i) =
        elapsed s.next i t - (place p s.next i).refreshCost := by rw [el,e₁];omega
    rw [b₀,W,branchActs _ _ _ _ _ bj,ag]
    rfl
  have b₀ : word v d x i (t+1) j = (p.call z).effect.mail.narrow j :=
    (Seed.returned b x i reads.cost).narrow j (small w).1
  have out' : ¬(Protection.begin (Access.visit p z) ≤ (current z).head.age ∧
      (current z).head.age < Protection.endAt (Access.visit p z)) := by
    rw [va,el,e₁,e₂]
    intro bad
    exact out ⟨by omega,by omega⟩
  rw [b₀,physical p z codec early k₀ out',mode,baseOps z k₁]
  have task₀ : Access.job p z = workJob v y i (elapsed s.next i t) := h.job reads a lo hi
  rw [task₀]
  exact stagesCorrect v y i _ (Access.adv z) z.s _ _ _ (shared _ _) j w

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
