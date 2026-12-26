module

public import Race.Keep

/-! §§13.2, 14.6, 15. The induction: a home which is whole at the dates p … p+h stays whole until its center finishes. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
namespace Ripe
variable {g : Goal} {e : Round g} {c x y z : ℤ} {r : Bool} {p m n v : ℕ} {G : ℕ → Prop}

/-- What the row gives while the home is whole. -/
def Flat (S : Row) (p n : ℕ) : Prop := ∀ v, p ≤ v → v ≤ n → S.lay v ∧ ∀ x, S.X x → 2 ≤ S.T x v

theorem fullReport {s : Level} (f : Ends s) (h : ∀ r, (f r).val = germEnd s r) : (Fourteen.report f).val = 5*s.Q := by
  have q := (stages s).1
  have pop : population f = 5*s.Q := by
    unfold population measureSize
    rw [h,h]; unfold germEnd; simp; ring
  unfold Fourteen.report
  rw [dite_eq_left ⟨by rw [pop]; omega,pop.le⟩]
  change (population f).toNat = _
  rw [pop]; omega

section
variable (seed : Seeded) (H : housed e c) (from₀ : (p:Time) ≤ e.stop) (F : Fort e c G p n) (cap : ((n+1:ℕ):Time) ≤ dusk e)
include seed H from₀ F cap

theorem Fort.next (flat : Flat (home e c G) p n) (lo : p + hi e.j ≤ n) (more : ∀ u, G u → G (u+leg e))
    (open' : (home e c G).A 0 n = e.j.s.U-2 → (home e c G).W 0 n ≠ 1) (fresh : ∀ x, spot e x → (home e c G).A x (p+hi e.j) < e.j.s.U-2) :
    Fort e c G p (n+1) := by
  have B := (duskBudget e).1
  have capN : (n:Time) ≤ dusk e := (Nat.cast_le.mpr (Nat.le_succ n)).trans cap
  have fine : ∀ v : ℕ, v ≤ n+1 → (v:Time) ≤ byFinish (installed g).plan e.j.n := fun v h =>
    (Nat.cast_le.mpr h).trans ((cap.trans le_self_add).trans B)
  have ok := F.ok seed H from₀ capN
  have U := deepU e
  have last : ∀ x v, spot e x → p ≤ v → v < n+1 → (home e c G).A x v = e.j.s.U-2 → (home e c G).W x v ≠ 1 := by
    intro x v X a b
    rcases Nat.lt_or_ge v n with h|h
    · exact F.last x v X a h
    obtain rfl : v = n := by omega
    by_cases z : x = 0
    · rw [z]; exact open'
    · intro top
      have := (Row.waits ok (fun u a b => (flat u a b).1) (fun y Y => fresh y Y) X v lo le_rfl top).1 z
      omega
  -- the record of a cell at n+1
  have now : ∀ x, spot e x → at' e c x (n+1:ℕ) = at' e c x n ∨ ∃ m, p ≤ m ∧ m ≤ n ∧
      Follows (atCol e.j c (center e.j.s + x) m) (at' e c x (n+1:ℕ)) ∧ (at' e c x (n+1:ℕ)).kind = .germ ∧ (home e c G).Act x m (n+1) := by
    intro x X
    by_cases w : e.j.h (body e.j c (center e.j.s + x)) (↑(n+1:ℕ)) = e.j.h (body e.j c (center e.j.s + x)) n
    · exact .inl (congrArg (fun z => (e.j.cell z).2) w)
    right
    obtain ⟨m,mv,near',same,act⟩ := call e.waiting.1 (homeSafe H X) (fine _ le_rfl) ((F.shape n (by omega) le_rfl).live X).1 w
    have am : p ≤ m := by omega
    have S := F.shape m am mv
    have on : (at' e c x (n+1:ℕ)).kind = .germ := by
      refine standStep act (S.germ x X) (fun h => ?_) ((flat m am mv).2 x X)
      have : (at' e c x m).core.val.age.val = e.j.s.U-1 := h
      have := S.low x X
      omega
    have N : Known e c G m := ⟨S,(flat m am mv).1,fun _ X => homeSafe H X,fine m (by omega)⟩
    refine ⟨m,am,mv,act,on,N.act X (F.ports seed H from₀ capN X am mv) (F.young seed H from₀ capN X am mv) act on (last x m X am (by omega)) (fun z eq => ?_)⟩
    subst z
    obtain ⟨_,_,h,_⟩ := F.stage 0 m (spot0 e) am mv
    rcases h with h|h
    · rw [eq] at h; omega
    · rw [eq] at h; exact h
  have R5 : 1 ≤ e.j.s.plan.R*e.j.s.Q := Nat.mul_pos (by have := huge g; exact (by omega : 0 < (installed g).plan.R)) (by have := (stages e.j.s).1; omega)
  refine ⟨fun v a b => ?_,last,fun x v X a b => ?_⟩
  · rcases Nat.lt_or_ge n v with h|h
    swap
    · exact F.shape v a h
    obtain rfl : v = n+1 := by omega
    have S := F.shape n (by omega) le_rfl
    have hue : ∀ x, spot e x → (at' e c x (n+1:ℕ)).core.val.color = (at' e c x n).core.val.color := by
      intro x X
      by_cases w : e.j.h (body e.j c (center e.j.s + x)) (↑(n+1:ℕ)) = e.j.h (body e.j c (center e.j.s + x)) n
      · exact congrArg (fun z => (e.j.cell z).2.core.val.color) w
      obtain ⟨m,mv,near',same,act⟩ := call e.waiting.1 (homeSafe H X) (fine _ le_rfl) (S.live X).1 w
      have eq : at' e c x m = at' e c x n := congrArg (fun z => (e.j.cell z).2) (same m le_rfl mv)
      have on : (at' e c x (n+1:ℕ)).kind = .germ := by
        rcases now x X with h|⟨_,_,_,_,h,_⟩
        · rw [h]; exact S.germ x X
        · exact h
      rw [←eq]
      exact act.live_hue ((F.shape m (by omega) mv).live X) (on.trans_ne (by decide))
    constructor
    · intro x X
      rcases now x X with h|⟨_,_,_,_,h,_⟩
      · rw [h]; exact S.germ x X
      · exact h
    · intro x X
      rcases now x X with h|⟨m,am,mv,act,on,_⟩
      · rw [h]; exact S.addr x X
      · have M := F.shape m am mv
        exact (congrArg Subtype.val (captured act (M.germ x X) on).1).trans (M.addr x X)
    · intro x y X Y
      rw [hue x X,hue y Y]; exact S.ink x y X Y
    · intro x X
      rcases now x X with h|⟨m,am,mv,act,on,_⟩
      · rw [h]; exact S.size x X
      · have M := F.shape m am mv
        rw [(readout act (M.germ x X) on).2.2.1]
        unfold sizeStep
        dsimp only
        split_ifs
        · exact fullReport _ fun r => M.ends x r X
        · exact M.size x X
    · intro x r X
      rcases now x X with h|⟨m,am,mv,act,on,_⟩
      · rw [h]; exact S.ends x r X
      · have M := F.shape m am mv
        have N : Known e c G m := ⟨M,(flat m am mv).1,fun _ X => homeSafe H X,fine m (by omega)⟩
        rw [(readout act (M.germ x X) on).1]
        unfold endsStep
        dsimp only
        split_ifs with al
        · have Y := (N.aligned X (r:=r)).mp al.2
          rw [(N.sees X Y).1]; exact M.ends _ r Y
        · exact M.ends x r X
    · intro x X
      rcases now x X with h|⟨m,am,mv,act,on,_⟩
      · rw [h]; exact S.cold x X
      · have M := F.shape m am mv
        exact thaw_old act (M.live X) (by rw [show (atCol e.j c (center e.j.s + x) m).center.2.kind = .germ from M.germ x X]; decide)
    · intro x X
      rcases now x X with h|⟨m,am,mv,_,_,act⟩
      · rw [h]; exact S.old x X
      · have := (F.shape m am mv).old x X
        change 1 ≤ (home e c G).A x (n+1)
        change 1 ≤ (home e c G).A x m at this
        rcases act.age with h|h <;> omega
    · intro x X
      rcases now x X with h|⟨m,am,mv,_,_,act⟩
      · rw [h]; exact S.low x X
      · have := (F.shape m am mv).low x X
        change (home e c G).A x (n+1) ≤ (home e c G).K
        change (home e c G).A x m ≤ (home e c G).K at this
        rcases act.age with h|h <;> omega
    · intro x X
      rcases now x X with h|⟨m,am,mv,_,_,act⟩
      · rw [h]; exact S.wait x X
      · have w0 := (F.shape m am mv).wait x X
        have a0 := (F.shape m am mv).low x X
        have l := last x m X am (by omega)
        change 1 ≤ (home e c G).W x (n+1)
        change 1 ≤ (home e c G).W x m at w0
        change (home e c G).A x m ≤ (home e c G).K at a0
        change (home e c G).A x m = (home e c G).K → _ at l
        have := act.slow
        rcases Nat.lt_or_ge 1 ((home e c G).W x m) with h|h
        · omega
        rcases a0.lt_or_eq with k|k
        · rcases act.one (by omega) k with q|q <;> omega
        · exact absurd (by omega) (l k)
  · rcases Nat.lt_or_ge n v with h|h
    swap
    · exact F.stage x v X a h
    obtain rfl : v = n+1 := by omega
    rcases now x X with h|⟨m,am,mv,act,on,row⟩
    · rw [h]; exact F.stage x n X (by omega) le_rfl
    have M := F.shape m am mv
    obtain ⟨s1,s2,s3,s4⟩ := F.stage x m X am mv
    have gm := M.germ x X
    obtain ⟨_,t1,t2⟩ := captured act gm on
    have ages : (at' e c x (n+1:ℕ)).core.val.age.val = (at' e c x m).core.val.age.val ∨
        (at' e c x (n+1:ℕ)).core.val.age.val = (at' e c x m).core.val.age.val + 1 := by
      rcases row.age with h|h
      · exact .inl h
      · exact .inr h.1
    change (at' e c x (n+1:ℕ)).core.val.stageStart = (stageUpdate (at' e c x m).core.val).stageStart at t1
    change (at' e c x (n+1:ℕ)).core.val.stageEnd = (stageUpdate (at' e c x m).core.val).stageEnd at t2
    unfold Staged
    rw [t1,t2]
    by_cases turn : (at' e c x m).core.val.age.val = (at' e c x m).core.val.stageEnd.val
    · obtain ⟨d1,d2⟩ := Fourteen.duration (at' e c x m).core.val gm turn
      have sz : (at' e c x m).core.val.size.val = 5*e.j.s.Q := M.size x X
      rw [d1,d2,sz]
      have eq : (e.j.s).plan.R*(5*e.j.s.Q) = 5*(e.j.s.plan.R*e.j.s.Q) := by ring
      have eq' : ((installed g).lev e.j.n).plan.R*(5*e.j.s.Q) = 5*(e.j.s.plan.R*e.j.s.Q) := eq
      rw [eq']
      exact ⟨by omega,more _ s2,.inr s2,le_rfl⟩
    · have : stageUpdate (at' e c x m).core.val = (at' e c x m).core.val := ite_eq_right fun h => turn h.2
      rw [this]
      exact ⟨by omega,s2,s3.imp (fun h => by omega) id,s4⟩
end
#print axioms Fort.next

/-- **The home stays whole** until its center has finished its last wait. -/
theorem stay (seed : Seeded) (H : housed e c) (from₀ : (p:Time) ≤ e.stop) (F : Fort e c G p (p+hi e.j))
    (more : ∀ u, G u → G (u+leg e)) (fresh : ∀ x, spot e x → (home e c G).A x (p+hi e.j) < e.j.s.U-2)
    (row : ∀ n, p + hi e.j ≤ n → (home e c G).Ok p n → Flat (home e c G) p n) :
    ∀ n, p + hi e.j ≤ n → (n:Time) ≤ dusk e →
      (∀ v, p + hi e.j ≤ v → v < n → (home e c G).A 0 v = e.j.s.U-2 → (home e c G).W 0 v ≠ 1) → Fort e c G p n := by
  intro n lo
  induction n,lo using Nat.le_induction with
  | base => exact fun _ _ => F
  | succ n lo ih =>
    intro cap free
    have capN : (n:Time) ≤ dusk e := (Nat.cast_le.mpr (Nat.le_succ n)).trans cap
    have F' := ih capN fun v a b => free v a (by omega)
    exact F'.next seed H from₀ cap (row n lo (F'.ok seed H from₀ capN)) lo more (free n lo (by omega)) fresh
#print axioms stay

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
