module

public import Race.Stay

/-! §§13.2, 14.6, 15. A home which is whole for one call before its stop comes to the last age, and its center ends its last wait,
well before dusk. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {p n v : ℕ} {G : ℕ → Prop} {β β₀ : Bool}

/-- What the end of the growth needs of the home at the dates p … p+h. -/
structure Start (e : Round g) (c : ℤ) (G : ℕ → Prop) (p : ℕ) (β β₀ : Bool) : Prop where
  home : housed e c
  before : (p:Time) ≤ e.stop
  fort : Fort e c G p (p+hi e.j)
  base : (Ripe.home e c G).Base p β β₀
  safe : ∀ v, p ≤ v → v ≤ p+hi e.j → ∀ x, spot e x → 2 ≤ (Ripe.home e c G).T x v
  gate : (Ripe.home e c G).Gate (3*e.j.s.Q+20) (p+hi e.j)
  wide : ∀ a b, G a → G b → a < b → a+leg e ≤ b
  more : ∀ u, G u → G (u+leg e)
  fresh : ∀ x, spot e x → (Ripe.home e c G).A x (p+hi e.j) < e.j.s.U-2
  early : (Ripe.home e c G).A 0 (p+hi e.j) + (9*e.j.s.Q+4) ≤ e.j.s.U-2

theorem Start.flat (S : Start e c G p β β₀) (_lo : p+hi e.j ≤ n) (ok : (Ripe.home e c G).Ok p n) : Flat (Ripe.home e c G) p n := by
  have q := (stages e.j.s).1
  have R := huge g
  have D : 3*e.j.s.Q+20 ≤ leg e := by
    have : 400000000*e.j.s.Q ≤ e.j.s.plan.R*e.j.s.Q := Nat.mul_le_mul_right _ R
    unfold leg; omega
  intro v a b
  rcases Nat.lt_or_ge v (p+hi e.j) with h|h
  · exact ⟨S.base.lay v a h.le,S.safe v a h.le⟩
  · obtain ⟨h1,h2⟩ := Row.row (E:=0) (C:=p+hi e.j) ok (spot0 e) S.base S.gate S.wide D
      (fun x _ _ => ⟨p+hi e.j,by omega,le_rfl,fun u a b => absurd a (not_le.mpr b),by omega⟩) h b
    exact ⟨h1,fun x X => (by omega : 2 ≤ 256).trans (h2 x X).1⟩

/-- The number of calls after which the center has ended its last wait. -/
def ripeCalls (s : Level) := duskCalls s - 3000*s.Q

theorem stageLoss {j U R Q c : ℕ} (rich : 400000000 ≤ R) (q : 210 ≤ Q) (h : (j-1)*(5*(R*Q)) ≤ U-2) (u : U ≤ 3*c+13*Q) (_cq : 1000*Q ≤ c) :
    (j+1)*(2*(3*Q)+140) ≤ c/8 + 20*Q := by
  have a : (j-1)*(5*(400000000*Q)) ≤ (j-1)*(5*(R*Q)) := by gcongr
  have b : (j+1)*(2*(3*Q)+140) ≤ ((j-1)+2)*(7*Q) := Nat.mul_le_mul (by omega) (by omega)
  have c : ((j-1)+2)*(7*Q) = 7*((j-1)*Q)+14*Q := by ring
  have d : (j-1)*(5*(400000000*Q)) = 2000000000*((j-1)*Q) := by ring
  omega

/-- **A whole home ends its growth in time**: the first date at which the center has the last wait 1. -/
theorem Start.ends (S : Start e c G p β β₀) (seed : Seeded) :
    ∃ n, p+hi e.j ≤ n ∧ n ≤ p+ripeCalls e.j.s*hi e.j ∧ Fort e c G p n ∧ Flat (Ripe.home e c G) p n ∧
      (Ripe.home e c G).W 0 n = 1 ∧ (∀ x, spot e x → (Ripe.home e c G).A x n = e.j.s.U-2 ∧ (x ≠ 0 → (Ripe.home e c G).W x n = 2) ∧
        256 ≤ (Ripe.home e c G).T x n) ∧
      ((∀ a, G a → a ≤ e.j.s.U-2 → a+(9*e.j.s.Q+4) ≤ e.j.s.U-2) → ∃ b, ∀ v, p+hi e.j ≤ v → n ≤ v+hi e.j → v ≤ n →
        ∀ x, spot e x → (Ripe.home e c G).B x v = b) := by
  have q := (stages e.j.s).1
  have U := deepU e
  have R := huge g
  have u : e.j.s.U = 2*e.j.s.compute + scale e.j.s + 13*e.j.s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute scale; ring
  have k : 1024*scale e.j.s ≤ e.j.s.compute := by
    rw [Level.compute,mul_assoc e.j.s.plan.K,mul_assoc e.j.s.plan.K]
    exact Nat.mul_le_mul_right _ (room1024 e)
  have sc : 400000000*e.j.s.Q ≤ scale e.j.s := by
    have p : 1 ≤ e.j.s.next.P := (Eleven.lengths e.j.s.plan (e.j.s.n+1)).2.2.1
    exact Nat.mul_le_mul_right _ (R.trans (Nat.le_mul_of_pos_right _ p))
  have hp : 0 < hi e.j := by
    have := (limits e.j.s).2.2.1.trans_le (limits e.j.s).2.2.2.1
    exact (Nat.cast_pos (α:=Time)).mp this
  have capD : ∀ n : ℕ, n ≤ p+duskCalls e.j.s*hi e.j → (n:Time) ≤ dusk e := by
    intro n h
    refine (Nat.cast_le.mpr h).trans ?_
    unfold dusk
    rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add_left S.before _
  have calls : ripeCalls e.j.s + 3000*e.j.s.Q = duskCalls e.j.s := by unfold ripeCalls duskCalls; omega
  have less : ripeCalls e.j.s*hi e.j ≤ duskCalls e.j.s*hi e.j := Nat.mul_le_mul_right _ (by omega)
  have row : ∀ n, p+hi e.j ≤ n → (Ripe.home e c G).Ok p n → Flat (Ripe.home e c G) p n := fun n => S.flat
  have some : ∃ n, p+hi e.j ≤ n ∧ n ≤ p+ripeCalls e.j.s*hi e.j ∧ (Ripe.home e c G).A 0 n = e.j.s.U-2 ∧ (Ripe.home e c G).W 0 n = 1 := by
    by_contra! no
    obtain ⟨N,hN⟩ : ∃ N, N = p+ripeCalls e.j.s*hi e.j := ⟨_,rfl⟩
    have big : p+hi e.j ≤ N := by
      rw [hN]
      have : 1*hi e.j ≤ ripeCalls e.j.s*hi e.j := Nat.mul_le_mul_right _ (by unfold ripeCalls duskCalls; omega)
      omega
    have capN : (N:Time) ≤ dusk e := capD N (by omega)
    have F := stay seed S.home S.before S.fort S.more S.fresh row N big capN fun v a b t => no v a (by omega) t
    have ok := F.ok seed S.home S.before capN
    have flat := row N big ok
    obtain ⟨m,hm⟩ : ∃ m, m = p+(ripeCalls e.j.s-(2*(3*e.j.s.Q)+140))*hi e.j := ⟨_,rfl⟩
    have split : m+(2*(3*e.j.s.Q)+140)*hi e.j = N := by
      rw [hm,hN,add_assoc,←Nat.add_mul,Nat.sub_add_cancel (by unfold ripeCalls duskCalls; omega)]
    have pm : p+hi e.j ≤ m := by
      rw [hm]
      have : 1*hi e.j ≤ (ripeCalls e.j.s-(2*(3*e.j.s.Q)+140))*hi e.j := Nat.mul_le_mul_right _ (by unfold ripeCalls duskCalls; omega)
      omega
    have D : 3*e.j.s.Q+20 ≤ leg e := by
      have : 400000000*e.j.s.Q ≤ e.j.s.plan.R*e.j.s.Q := Nat.mul_le_mul_right _ R
      unfold leg; omega
    have all : ∀ x, spot e x → ∀ v, m ≤ v → v ≤ N → (Ripe.home e c G).A x v = e.j.s.U-2 := by
      intro x X v a b
      have top := ok.top x v X (by omega) b
      by_contra ne
      have young : (Ripe.home e c G).A x v < (Ripe.home e c G).K := lt_of_le_of_ne top ne
      obtain ⟨_,h⟩ := Row.row (E:=0) (C:=p+hi e.j) ok (spot0 e) S.base S.gate S.wide D
        (fun x _ _ => ⟨p+hi e.j,by omega,le_rfl,fun u a b => absurd a (not_le.mpr b),by omega⟩) (pm.trans a) b
      obtain ⟨j,j1,j2⟩ := (h x X).2 young
      have loss := stageLoss R q j1 (by omega) (by omega : 1000*e.j.s.Q ≤ e.j.s.compute)
      have bound := ok.bound x X
      change v+0 < p+hi e.j+(j+1)*((2*(3*e.j.s.Q)+140)*hi e.j)+((Ripe.home e c G).work x v+1)*hi e.j at j2
      have w : (Ripe.home e c G).work x v ≤ 132*e.j.s.U+200*e.j.s.Q := by
        change x.natAbs ≤ 3*e.j.s.Q at bound
        change (Ripe.home e c G).A x v < e.j.s.U-2 at young
        unfold Row.work; omega
      have tot : hi e.j+(j+1)*((2*(3*e.j.s.Q)+140)*hi e.j)+((Ripe.home e c G).work x v+1)*hi e.j ≤
          (ripeCalls e.j.s-(2*(3*e.j.s.Q)+140))*hi e.j := by
        have eq : hi e.j+(j+1)*((2*(3*e.j.s.Q)+140)*hi e.j)+((Ripe.home e c G).work x v+1)*hi e.j =
          (1+(j+1)*(2*(3*e.j.s.Q)+140)+((Ripe.home e c G).work x v+1))*hi e.j := by ring
        rw [eq]
        refine Nat.mul_le_mul_right _ ?_
        unfold ripeCalls duskCalls
        omega
      omega
    have two : ∀ x, spot e x → x ≠ 0 → ∀ v, m ≤ v → v ≤ N → 2 ≤ (Ripe.home e c G).W x v := fun x X z v a b =>
      (Row.waits ok (fun u a b => (flat u a b).1) S.fresh X v (pm.trans a) b (all x X v a b)).1 z
    obtain ⟨v,v1,v2,v3⟩ := Row.summit ok (spot0 e) (fun u a b => (flat u a b).1) two pm all split.le
    exact no v (pm.trans v1) (by omega) (all 0 (spot0 e) v v1 v2) v3
  obtain ⟨n,⟨n1,n2,n3,n4⟩,least⟩ : ∃ n, (p+hi e.j ≤ n ∧ n ≤ p+ripeCalls e.j.s*hi e.j ∧ (Ripe.home e c G).A 0 n = e.j.s.U-2 ∧
      (Ripe.home e c G).W 0 n = 1) ∧ ∀ v < n, ¬(p+hi e.j ≤ v ∧ v ≤ p+ripeCalls e.j.s*hi e.j ∧ (Ripe.home e c G).A 0 v = e.j.s.U-2 ∧
      (Ripe.home e c G).W 0 v = 1) := ⟨Nat.find some,Nat.find_spec some,fun _ => Nat.find_min some⟩
  have capN : (n:Time) ≤ dusk e := capD n (by omega)
  have F := stay seed S.home S.before S.fort S.more S.fresh row n n1 capN fun v a b t w => least v b ⟨a,by omega,t,w⟩
  have ok := F.ok seed S.home S.before capN
  have flat := row n n1 ok
  have wait := fun x (X : spot e x) => Row.waits ok (fun u a b => (flat u a b).1) S.fresh X n n1 le_rfl
  have D : 3*e.j.s.Q+20 ≤ leg e := by
    have : 400000000*e.j.s.Q ≤ e.j.s.plan.R*e.j.s.Q := Nat.mul_le_mul_right _ R
    unfold leg; omega
  have paid : ∀ x, (Ripe.home e c G).X x → (Ripe.home e c G).Paid p 0 (p+hi e.j) x (p+hi e.j) :=
    fun x _ _ => ⟨p+hi e.j,by omega,le_rfl,fun u a b => absurd a (not_le.mpr b),by omega⟩
  have timers := (Row.row (E:=0) (C:=p+hi e.j) ok (spot0 e) S.base S.gate S.wide D paid n1 le_rfl).2
  have nine : (3*(Ripe.home e c G).L+4) = 9*e.j.s.Q+4 := by change 3*(3*e.j.s.Q)+4 = _; ring
  suffices ends : ∀ x, spot e x → (Ripe.home e c G).A x n = e.j.s.U-2 ∧ (x ≠ 0 → (Ripe.home e c G).W x n = 2) by
    refine ⟨n,n1,n2,F,flat,n4,fun x X => ⟨(ends x X).1,(ends x X).2,(timers x X).1⟩,fun none => ?_⟩
    refine Row.calmEnd (E:=0) (C:=p+hi e.j) ok (spot0 e) S.base S.gate S.wide D paid n1 ?_ fun a ga la => ?_
    · rw [nine,n3]; exact S.early
    · rw [nine,n3] at *; exact none a ga la
  have : ∀ k x, x.natAbs = k → spot e x → (Ripe.home e c G).A x n = e.j.s.U-2 ∧ (x ≠ 0 → (Ripe.home e c G).W x n = 2) := by
    intro k
    induction k with
    | zero =>
      intro x h X
      obtain rfl : x = 0 := by omega
      exact ⟨n3,fun h => absurd rfl h⟩
    | succ k ih =>
      intro x h X
      have z : x ≠ 0 := by rintro rfl; simp at h
      have i := Row.inr_abs z
      have Y := ok.inner x X z
      obtain ⟨a,b⟩ := ih (Row.inr x) (by omega) Y
      have low : (Ripe.home e c G).W (Row.inr x) n ≤ 2 := by
        by_cases o : Row.inr x = 0
        · rw [o]; omega
        · exact (b o).le
      obtain ⟨s,t⟩ := (wait _ Y a).2 low x X z rfl
      exact ⟨s,fun _ => t⟩
  exact fun x => this _ x rfl
#print axioms Start.ends

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
