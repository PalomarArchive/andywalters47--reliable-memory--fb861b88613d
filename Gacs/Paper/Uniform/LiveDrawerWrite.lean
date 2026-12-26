module

public import Gacs.Paper.Uniform.LiveDrawerLoad

/-! §19.11. Return the evaluated answer to exactly its drawer.
The input and gate ages are disjoint from the result shelf. The
return sweep spares every other interval of that same shelf. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

theorem answerFits (j : Box s.next) : FromTo s.next Slot.updated resultSlot 0 (baseAt j) :=
  ⟨by decide,by decide,by decide,(Repair.fitsAt _).1,Recover.space j⟩

theorem separate {j l : Box s.next} (diff : l ≠ j) (g : Slice s) :
    offsite (cross s.next Slot.updated resultSlot 0 (baseAt j) false)
      (addressAt l g) (.bank (low resultSlot)) := by
  right
  simp only [cross,Copy.finish,Copy.into,lane,Place.w,Int.toNat_natCast,Nat.div_one,
    decide_eq_false_iff_not]
  intro h
  apply diff
  have eq : addressAt l g / Live.span s.next = j.val :=
    Nat.div_eq_of_lt_le h.1 (by rw [Nat.succ_mul];exact h.2)
  exact Fin.ext ((splitAddr l g).1.symm.trans eq)

theorem preparatory (j : Box s.next) {w ℓ : ℕ} (c : Command s.next w ℓ)
    (i : ℤ) (cfg : ℕ) (e : t < 61*s.next.Q) :
    Excludes s ((Visit.mk s.next i cfg).doOne c j t) (fun k => k = resultSlot) := by
  simp only [Visit.doOne]
  split
  · rename_i a
    have q : t / (20*s.next.Q) < 3 :=
      (Nat.div_lt_iff_lt_mul (by have := (stages s.next).1;omega)).mpr (by omega)
    split
    · exact vacated _ _
    apply singleLane s (b:=Slot.toUpdate (t/(20*s.next.Q)))
    · unfold Slot.toUpdate;omega
    intro k _ r
    unfold resultSlot Slot.plUpdate at r
    unfold Slot.toUpdate;omega
  split
  · apply fromLocal (oneWrite Slot.updated _)
    intro k _ g
    subst k
    rfl
  exact vacated _ _

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable {j : Box s.next} (run : Block v y n j)
include run

theorem preserved {l : Box s.next} (different : l ≠ j) :
    tray v d x (n+81*s.next.Q) resultSlot (baseAt l) =
      tray v d x n resultSlot (baseAt l) := by
  have first := safeOn h reads md cd room (run.start (61*s.next.Q) _ (by omega)
    (fun _ _ _ => rfl)) (fun i _ b => preparatory j (targetOrder v y) i p.setup b)
  refine Eq.trans ?_ (first.lanes _ (by decide) rfl _ (Recover.space l))
  rw [show n+81*s.next.Q=n+61*s.next.Q+20*s.next.Q by omega]
  apply congrArg (Fabric.gather s.next)
  funext g
  exact LocalCopy.apart h reads md cd.inner room (ending run) ((answerFits j).ready false)
    (subcolumn (Recover.space l) g) (lowerAvailable _ (k:=resultSlot) (by decide))
    (k:=0) (by change 0 < 1;decide) (free (by decide)) (separate different g)

def selectedWord (v : Literal p m) (y : Wave.Triple s) (j : Box s.next) :=
  (targetOrder v y).sent (oldPack y) j

structure Stock (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (y : Wave.Triple s) : Prop where
  old : ∀ a, sample v d x n (operand a) = Command.source (oldPack y) a
  post : ∀ j q, (targetOrder v y).offer j = some q →
    sample v d x n (postSlot,0) = (oldPack y).center (payloadAt q)

theorem write (src : Stock v d x n y) :
    tray v d x (n+81*s.next.Q) resultSlot (baseAt j) = selectedWord v y j := by
  have ready := collected h reads md cd room run
  have r := issue j (targetOrder v y) src.old (src.post j) ready
  have w := fired h reads md cd room (firing run) r
  rw [show n+81*s.next.Q=n+61*s.next.Q+20*s.next.Q by omega,
    movedLow h reads md cd room (answerFits j) (ending run),
    show n+61*s.next.Q=n+60*s.next.Q+s.next.Q by omega,w]
  rfl


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
