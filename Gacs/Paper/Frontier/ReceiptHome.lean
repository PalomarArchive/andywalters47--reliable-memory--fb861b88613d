module

public import Gacs.Paper.Frontier.ReceiptBand
public import Gacs.Paper.Frontier.GlassInit
public import Gacs.Paper.Frontier.CallerCapture

/-! §§19.3–5. Read the center information directly at any genuine early capture. The seed for the present strip may precede the capture. Util remains unchanged between them, including a pending first observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {v : Time}
include b on
theorem retained (early : v ∈ Set.Icc lo hi) (under : heightAt j o i v < j.s.compute)
    (d : Bool) :
    (memory j o i lo).narrow (Slot.box Slot.util d) =
      (memory j o i v).narrow (Slot.box Slot.util d) := by
  let x := point j o i
  have life := b.run on
  have run : MemberRun j.A x lo v := ⟨j.ground,early.1,
    fun _ l => life.live _ ⟨l.1,l.2.trans early.2⟩,fun _ l => life.tests _ ⟨l.1,l.2.trans early.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x early.1
  have each (k : ℕ) (bound : k ≤ g.n) :
      (memory j o i (g.date k)).narrow (Slot.box Slot.util d) =
      (memory j o i lo).narrow (Slot.box Slot.util d) := by
    induction k with
    | zero => rw [g.first]
    | succ k ih =>
      have prev := Nat.le_of_succ_le bound
      apply Eq.trans _ (ih prev)
      by_cases stay : j.h x (g.date (k+1)) = j.h x (g.date k)
      · exact congrArg (fun z => (Caller.bank a.frame j.n z).narrow (Slot.box Slot.util d)) stay
      obtain ⟨u,act,eq⟩ := PairGrid.active (A:=j.A) g run bound stay
      have l := (g.point prev).1
      have r := (g.point prev).2.1
      have low : heightAt j o i (g.date k) < j.s.compute := by
        by_contra! high
        have h := b.heated on l (r.trans early.2) high
        exact under.not_ge (high.trans (b.strip.monotone on h.le r early.2))
      exact center a j b on ⟨l,g.strict _ _ (Nat.lt_succ_self _) bound,
        (g.point bound).2.1.trans early.2,act,eq,
        lt_of_eq_of_lt (congrArg (fun z => (j.A.F z).age.val) eq) low⟩ d
  have h := each _ le_rfl
  rw [g.last] at h
  exact h.symm

omit b on in
theorem enlarged {s : Level} {k : Upper.Sizes} (x : Upper.Raw s (WidthZero.thin k)) :
    Desk.narrow (s:=s) (a:=k) (widenWord s k x) =
    Desk.narrow (s:=s) (a:=WidthZero.thin k) x := by
  have e : (k.bus s).utilityOfAux (widenWord s k x).2.2 =
      ((WidthZero.thin k).bus s).utilityOfAux x.2.2 :=
    WidthZero.leftPart (k.bus s) _ (fun _ _ => false)
  simp only [Desk.narrow,e]
  rfl

theorem fromCapture (z : Ten.Input j.U.S) (e : v ∈ Set.Icc lo hi)
    (cap : captures j.r j.h o v)
    (image : Ribbon.encoded (p:=a.frame) (n:=j.n) a.scale (block j.s j.L j.h o v) z.center)
    (small : i ≤ (message a.frame j.n z).trailer) :
    data j o i lo Slot.util = Upper.readBit (Desk.narrow (message a.frame j.n z).data.center) i := by
  have h := retained a j b on e (Caller.young a j cap on) false
  refine h.trans ?_
  let q : Fin (stem Access.fixed (a.frame.lev j.n)+1) := ⟨i,Nat.lt_succ_of_le small⟩
  have e₀ := Ribbon.exposed (a.headerWidth j.n) image q
  have m := Caller.link a.frame j.n (block j.s j.L j.h o v) i on 2
  have n := enlarged (s:=j.s) (k:=Physical.slots j.s) z.center
  change _ = Upper.readBit (Desk.narrow (widenWord j.s (Physical.slots j.s) z.center)) i
  rw [n]
  erw [Upper.readBit,dite_eq_left (show i < _ from q.isLt)]
  exact m.symm.trans e₀

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

