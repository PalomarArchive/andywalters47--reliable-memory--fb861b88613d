module

public import Gacs.Paper.Uniform.LiveScalarClass

/-! §19.11. Only the active repetition may coherently rewrite a narrow vote bank. Capture the repetition number from the real quotient clock. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

variable (w : Visit) {a b : ℕ} (c : Command w.s a b)

theorem passCases (j t : ℕ) :
    Regular (w.pass c j t) ∨ ∃ z, w.pass c j t = w.comp false resultSlot (Slot.vote j) z := by
  unfold Visit.pass
  dsimp only
  split
  · exact .inl (silent rfl)
  split
  · exact .inl (silent rfl)
  split
  · left
    split
    · exact localRead _ _ _ _ (by decide)
    exact localRead _ _ _ _ (Nat.le_add_right 8 _)
  split
  · exact .inl (staging _ _ _)
  split
  · exact .inl (sending _ _ _)
  split
  · exact .inl (fetching _ _ _ _)
  exact .inr ⟨_,rfl⟩

theorem pastCases (t : ℕ) (l : 3*w.passCost ≤ t) : Regular (w.after c t) := by
  have a (n : ℕ) : Regular (w.restore c n) := by unfold Visit.restore;split <;> exact silent rfl
  have b (n : ℕ) : Regular (w.displays n) := by unfold Visit.displays;split <;> exact silent rfl
  rw [Visit.after,ite_eq_right l.not_gt]
  dsimp only
  split_ifs <;> first | exact silent rfl | apply a | apply b

theorem issued (v : Literal p m) (y : Wave.Triple s) (i : ℤ) (u : ℕ) :
    let W := visitAt p s i
    Regular (workJob v y i u) ∨ ∃ (j : Fin 3) (t : ℕ),
      u < W.refreshCost + (j.val+1)*W.passCost ∧
      workJob v y i u = W.comp false resultSlot (Slot.vote j.val) t := by
  intro W
  change Regular (if u < W.refreshCost then W.repair _ _ else W.after _ _) ∨ _
  by_cases f : u < W.refreshCost
  · exact .inl (by rw [ite_eq_left f];apply repairing)
  rw [ite_eq_right f]
  let n := u-W.refreshCost
  by_cases g : n < 3*W.passCost
  · let j := n / W.passCost
    have jl : j < 3 := (Nat.div_lt_iff_lt_mul (ReadBack.positive W)).mpr g
    have ja : n < (j+1)*W.passCost := (Nat.div_lt_iff_lt_mul (ReadBack.positive W)).mp (Nat.lt_succ_self j)
    have e : W.after (targetOrder v y) n = W.pass (targetOrder v y) j (n%W.passCost) :=
      by erw [Visit.after,ite_eq_left g]
    have job : workJob v y i u = W.after (targetOrder v y) n := by
      change (if u < W.refreshCost then W.repair _ _ else W.after _ _) = _
      exact ite_eq_right f
    rcases passCases W (targetOrder v y) j (n%W.passCost) with q|⟨t,q⟩
    · exact .inl (e.symm ▸ q)
    have lim : u < W.refreshCost + (j+1)*W.passCost := by unfold n at ja;omega
    exact .inr ⟨⟨j,jl⟩,t,lim,job.trans (e.trans q)⟩
  exact .inl (pastCases W _ n (le_of_not_gt g))

theorem voteSafe (v : Literal p m) (y : Wave.Triple s)
    (addr : Wave.inside s.next i) (ok : Height.Scale s.plan r) (l : Fin 3) (b : Bool)
    (lo : stageAt s p (l.val+1) ≤ n) :
    spare (workJob v y i (n-s.next.process)) (Slot.box (Slot.vote l.val) b) := by
  rcases issued v y i (n-s.next.process) with reg | ⟨j,t,a,e⟩
  · exact fun U e => (reg U e).2 _ (by fin_cases l <;> cases b <;> decide)
  change n-s.next.process < (bench p s).refreshCost + (j.val+1)*(bench p s).passCost at a
  have diff : l ≠ j := by
    rintro rfl
    unfold ReadBack.stageAt done at lo;omega
  rw [e]
  refine encoder _ _ _ _ _ addr ok (.inl rfl) (.inl (by unfold Slot.vote;omega)) ?_
  have ne := mt Fin.ext diff
  cases b <;> simp [Warp.away,Live.low,Live.high,Slot.vote,Slot.box,Systematic.relay,Slot.work] <;> omega


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

