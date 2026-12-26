module

public import Gacs.Paper.S17.ScarCut

/-! §§14.17, 14.23 → §17.2. When a charged correction can move
an age across zero, this same call installs a full thaw. A stale
pin already present at the capture need not have any time left. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Control
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {u : Ten.Input (Control.S s)} {z : Control.D s}

theorem permit_refresh (h : permitted u) :
    let z := exposedPulse (pulseRead u) u.center.2.thawWait
    z.pin.val ≠ 0 ∧ z.keep.val = coolTime := by
  obtain ⟨r,_,signal⟩ := h.1.2.2.2
  have present : ∃ j, discrepancy (rows (pulseRead u)) j ∨ receives (rows (pulseRead u)) j := by
    refine ⟨r,?_⟩
    rcases signal with ⟨_,_,a⟩|⟨b,_⟩
    · exact .inl a.2.1
    exact .inr b
  have fresh (r z : Bool) : (freshPulse r z).pin.val ≠ 0 ∧ (freshPulse r z).keep.val = coolTime := by
    cases r <;> cases z <;> exact ⟨by decide,rfl⟩
  have forward (r : Bool) (q : receives (rows (pulseRead u)) r) :
      let z := sendPulse (frost ((pulseRead u).side r) (loaded coolTime)) r q.2.1
      z.pin.val ≠ 0 ∧ z.keep.val = coolTime := by
    have g := (directed _ _ q.2.1 q.2.2).2
    refine ⟨?_,rfl⟩
    intro eq
    change (transfer ((rows (pulseRead u)).side r).frozen r q.2.1).val = 0 at eq
    unfold points at g
    rw [eq] at g
    cases r <;> simp at g
  dsimp only [exposedPulse,emit]
  split_ifs with a b c d l r
  · exact fresh _ _
  · exact fresh _ _
  · exact fresh _ _
  · exact fresh _ _
  · exact forward _ l.1
  · exact forward _ r
  obtain ⟨j,g⟩ := present
  cases j
  · exact False.elim (g.elim c (fun q => l ⟨q,fun y => False.elim (r y)⟩))
  exact False.elim (g.elim d r)

theorem modest_age (read : Control.Follows u z)
    (mem : u.center.2.kind = .member) (now : z.kind.live) (off : ¬permitted u) :
    z.core.val.age.val ≤ u.center.2.core.val.age.val+1 := by
  have old : u.center.2.kind.live := by rw [mem];trivial
  by_cases free : u.center.2.core.val.frozen.val = 0
  · exact unpinned_step read old now free
  have eq := congrArg Head.age (read.head now.1)
  rcases (read.survivor old now).2 with ⟨_,g⟩|⟨_,_,g⟩
  · rw [g] at eq
    change z.core.val.age = ageOut u at eq
    rw [eq,ageOut,ite_eq_left ⟨mem,free⟩,rephase,ite_eq_right off]
    split <;> exact Nat.le_succ _
  rw [g] at eq
  change z.core.val.age = zeroAge s at eq
  rw [eq]
  exact Nat.zero_le _

end
end Gacs.Paper.Seventeen
