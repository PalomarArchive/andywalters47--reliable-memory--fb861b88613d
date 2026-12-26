module

public import Cont.Limbfill
public import Cont.Turnstand
public import Cont.Alone

/-! **A full arm from the left makes the target stand.** The outside conditions of the arm on clean ground, its last age, and the
standing step together. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section outside
variable {p : Design} {d : ℝ} {j : Stage p d} {z o : ℤ} {a N N₁ n s q : ℕ} {t lo : Time}

/-- **An arm full for a while leaves no overlapping claim.** -/
theorem Clean.limb_bare {D : Bool} {z' : ℤ} {r : ℕ} (C : Clean j z' a N) (wide : 160000000000000000 ≤ j.s.Q) (ne : z' ≠ z)
    (near : |z'-z| < (j.s.Q:ℤ)*j.s.B) (F : ∀ i, r ≤ i → i < q → limbFull j z a D i) (far : r+99000000001*(j.s.Q*highN j.s) ≤ q)
    (qN : q ≤ N) : bare j z' (date a q) := by
  have two := two_le j
  have H := highN_pos j
  have X0 : 0 < j.s.Q*highN j.s := Nat.mul_pos (by omega) H
  obtain ⟨X,hX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  rw [← hX] at far X0
  obtain ⟨u,hu⟩ : ∃ u, q = u+(99000000000*X+1) := ⟨q-(99000000000*X+1),by omega⟩
  have b := (C.part (m := u) (n := 99000000000*X+1) (by omega)).beside_full wide ne near (by unfold reachN; rw [← hX]; omega) (by rw [← hX]; omega)
    (fun m mM l l0 lQ => by
      rw [← hX] at mM
      rw [date_shift]
      obtain ⟨n,n1,nQ,e⟩ : ∃ n : ℕ, 1 ≤ n ∧ n ≤ j.s.Q ∧ pit j D n = l := by
        cases D
        · exact ⟨((j.s.Q:ℤ)-l).toNat,by omega,by omega,by simp only [pit,Bool.false_eq_true,ite_false]; omega⟩
        · exact ⟨(l+1).toNat,by omega,by omega,by simp only [pit,ite_true]; omega⟩
      have ar := (F (u+m) (by omega) (by omega)).arms n n1 nQ
      rw [← e]
      refine ⟨Ext.wing_arm (D := D) (.inr ar.1),?_⟩
      have h : rawAt j (pt j z (pit j D n)) (date a (u+m)) = pit j D n+sign D*j.s.Q := ar.2.1
      rw [h,Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)) (99000000000*X+1) (by rw [← hX]; omega) le_rfl
  rwa [date_shift,← hu] at b

/-- **The outside conditions hold** on clean ground without overlapping rows. N₁ is a date at which the root has left the growth
window. -/
theorem Clean.limb_outside {D : Bool} {u : ℕ} (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q)) (Ta : Tame j z (a+u) (N-u) D) (us : u ≤ s) (C : Clean j z a N)
    (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (late : bareN j ≤ s) (sN₁ : s+99000000001*(j.s.Q*highN j.s) ≤ N₁)
    (beside : ∀ z', z' ≠ z → |z'-z| < (j.s.Q:ℤ)*j.s.B → Clean j z' a N)
    (al : ∀ z', z' ≠ z → |z'-z| < (j.s.Q:ℤ)*j.s.B → ∀ i, s ≤ i → i ≤ N₁ → bare j z' (date a i))
    (roots : ∀ q, s ≤ q → q ≤ N₁ → limbRoot j z a D q) (top : linkAt j.s+1 < limbAge j z a D 0 N₁)
    (hush : ∀ q, s ≤ q → q ≤ N₁ → limbFull j z a D q → ∀ m, 1 ≤ m → m ≤ j.s.Q → limbAge j z a D m q ≤ linkAt j.s →
      ∀ dir g, ¬dueExt (j.readControl (pt j z (pit j D m)) (date a q)) dir g)
    (sq : s ≤ q) (qN : q ≤ N) (run : limbRun j z a D s q) : Outside j z a D q := by
  have two := two_le j
  have al' {k : ℤ} {dir : Bool} (k0 : 0 ≤ k) (kQ : k < j.s.Q) (out : ¬SteadyBirth.inner j k dir) :
      ¬Seventeen.offer (read (j.readControl (pt j z k) (date a q))) dir := by
    have h := Clean.edge_offer (a := a+q) (N := 0) (n := 0) (z := z) (fun z' ne near k n n0 => by
      obtain rfl : n = 0 := by omega
      rw [date_shift,Nat.add_zero]
      rcases le_or_gt q N₁ with b|b
      · exact al z' ne near q sq b k
      · exact (beside z' ne near).limb_bare wide ne near (fun i x y => (run i x y).1) (by omega) qN k) le_rfl k0 kQ out
    rwa [date_shift,Nat.add_zero] at h
  refine ⟨fun arm low => ?_,?_,?_,fun F m m1 mQ x dir g => by
      have h := Ta _ dir (q-u) (pit_body (D := D) m1 mQ).1 (pit_body (D := D) m1 mQ).2 (by omega)
      rw [date_shift,show u+(q-u) = q by omega] at h
      have e1 : linkAt j.s = j.s.U-2*j.s.Q := rfl
      have r1 := link_room C.fund
      have use (old : linkAt j.s ≤ limbAge j z a D m q+j.s.Q) : ¬dueExt (j.readControl (pt j z (pit j D m)) (date a q)) dir g := by
        refine h (.inl ⟨⟨x.1,x.2.1,?_⟩,?_⟩) g
        · change stopAt j.s < limbAge j z a D m q
          have e2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
          have := big_age C.fund
          omega
        · change j.s.U-1 ≤ limbAge j z a D m q+12000*j.s.Q
          omega
      rcases le_or_gt q N₁ with b|b
      · rcases le_or_gt (limbAge j z a D m q) (linkAt j.s) with y|y
        · exact hush q sq b F m m1 mQ y dir g
        · exact use (by omega)
      have F₁ := (run N₁ (by omega) b).1
      have one : linkAt j.s ≤ limbAge j z a D 1 N₁ := by
        by_contra! c
        have := (F₁.root c.le).2.1
        simp only [zero_add] at this
        omega
      have down : ∀ m, 1 ≤ m → m ≤ j.s.Q → limbAge j z a D 1 N₁ ≤ limbAge j z a D m N₁+(m-1) := by
        intro m m1
        induction m, m1 using Nat.le_induction with
        | base => intro _; omega
        | succ m m1 ih =>
          intro mQ
          have := ih (by omega)
          have := (F₁.links m m1 mQ).2.1
          omega
      obtain ⟨k0,kQ⟩ := pit_body (j := j) (D := D) m1 mQ
      have mono := ((C.rowsites _ k0 kQ).keeps (m := N₁) (n := q) b.le qN fun i x' y' => by
        have w : Ext.wing j (pt j z (pit j D m)) D (date a i) := by
          rcases Nat.lt_or_ge i q with c|c
          · exact .inr ((run i (by omega) c).1.arms m m1 mQ).1
          · obtain rfl : i = q := by omega
            exact .inr x.1
        exact Ext.wing_arm w).2
      have le : limbAge j z a D m N₁ ≤ limbAge j z a D m q := mono
      have := down m m1 mQ
      exact use (by omega),fun m _ _ x => P.limb_plain A dry l K wide ez (late.trans sq) qN x,
    fun m m1 mQ x => P.limb_unspent A dry l K wide ez C size (late.trans sq) qN m1 mQ x⟩
  · rcases le_or_gt q N₁ with h|h
    · exact roots q sq h
    exfalso
    have F := (run N₁ (by omega) h).1
    obtain ⟨k0,kQ⟩ := pit_body (j := j) (D := D) (m := 1) le_rfl (by omega)
    have S := C.rowsites _ k0 kQ
    have mono := (S.keeps (m := N₁) (n := q) h.le qN fun i x y => by
      have w : Ext.wing j (pt j z (pit j D 1)) D (date a i) := by
        rcases Nat.lt_or_ge i q with c|c
        · exact .inr ((run i (by omega) c).1.arms 1 le_rfl (by omega)).1
        · obtain rfl : i = q := by omega
          exact .inr arm.1
      exact Ext.wing_arm w).2
    have le : limbAge j z a D 1 N₁ ≤ limbAge j z a D 1 q := mono
    have := (F.root (by omega)).2.1
    simp only [zero_add] at this
    omega
  · exact fun _ => al' (pit_body le_rfl (by omega)).1 (pit_body le_rfl (by omega)).2 (by cases D <;> simp [pit,SteadyBirth.inner])
  · exact fun _ => al' (pit_body (by omega) le_rfl).1 (pit_body (by omega) le_rfl).2 (by cases D <;> simp [pit,SteadyBirth.inner])

end outside

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x o z : ℤ} {T lo lo' : Time} {a N N₁ s e : ℕ}

/-- **A full arm from the left makes the target stand.** -/
theorem Clean.arm_stands {D : Bool} {u : ℕ} (init : j.startBirth) (G : guarded j.r j.h x T true) (low : x-2*(j.s.next.B:ℤ) ≤ z)
    (high : z ≤ x+2*(j.s.next.B:ℤ)) (from₀ : T+((533*(j.s.Q*highN j.s):ℕ):Time) ≤ date a s)
    (to₀ : date a N ≤ T+2*j.s.next.high)
    (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q)) (Ta : Tame j z (a+u) (N-u) D) (us : u+1000*(j.s.Q*highN j.s) ≤ s) (C : Clean j z a N)
    (dr : dryRow j z lo' (date a N)) (back : lo'+attribSpan j.s+400*j.s.high ≤ date a 0) (warm : 2*j.s.high ≤ lo')
    (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (O : Order j z a N D)
    (beside : ∀ z', z' ≠ z → |z'-z| < (j.s.Q:ℤ)*j.s.B → Clean j z' a N)
    (late : bareN j+1000*(j.s.Q*highN j.s) ≤ s) (full : ∀ q, s ≤ q → q ≤ s+2*highN j.s → limbFull j z a D q)
    (sN₁ : s+99000000001*(j.s.Q*highN j.s) ≤ N₁)
    (al : ∀ z', z' ≠ z → |z'-z| < (j.s.Q:ℤ)*j.s.B → ∀ i, s ≤ i → i ≤ N₁ → bare j z' (date a i)) (roots : ∀ q, s ≤ q → q ≤ N₁ → limbRoot j z a D q)
    (hush : ∀ q, s ≤ q → q ≤ N₁ → limbFull j z a D q → ∀ m, 1 ≤ m → m ≤ j.s.Q → limbAge j z a D m q ≤ linkAt j.s →
      ∀ dir g, ¬dueExt (j.readControl (pt j z (pit j D m)) (date a q)) dir g)
    (top : linkAt j.s+1 < limbAge j z a D 0 N₁) (N₁e : N₁ ≤ e)
    (gone : ∀ n, e ≤ n → n ≤ e+limbN j → Ext.rootAt j (endOf j o D) D a n → limbAge j z a D 0 n+4*j.s.Q < j.s.U)
    (room : e+limbN j+600*(j.s.Q*highN j.s) ≤ N) :
    ∃ c, T ≤ c ∧ c ≤ date a N ∧ captures j.r j.h z c ∧ standing j.r j.h z c := by
  have two := two_le j
  have hN := highN_pos j
  have QH : highN j.s ≤ j.s.Q*highN j.s := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨N',hN'⟩ : ∃ N', N' = N-600*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  have C' : Clean j z a N' := by
    have h := C.part (m := 0) (n := N') (by omega)
    simpa using h
  obtain ⟨h,sh,hN',F,m,m1,mQ,last⟩ := C'.arm_hot (D := D) (s := s) (e := e) (by omega) full
    (fun q x y run => P.limb_outside A dry l K wide ez Ta (by omega) C size (by omega) sN₁ beside al roots top hush x (by omega) run)
    (fun k kQ => by
      rw [root_end ez]
      have h := A D k kQ
      exact ⟨h.fund,h.warm,fun y hy v l u => h.tests y hy v l (u.trans (date_le.mpr (by omega)))⟩) (by omega) N₁e top
    (fun n x y r => gone n x y (by rwa [root_end ez] at r)) (by omega)
  obtain ⟨k0,kQ⟩ := pit_body (j := j) (D := D) m1 mQ
  have arm := F.arms m m1 mQ
  have dh : date a (h+600*(j.s.Q*highN j.s)) ≤ date a N := date_le.mpr (by omega)
  obtain ⟨c,c0,c1,cap,st⟩ := P.hot_stands (k := pit j D m) (h := h) init G low high (from₀.trans (date_le.mpr sh)) (dh.trans to₀) A dry l K wide ez Ta (by omega) C dr back warm
    size O (by omega) (by omega) beside k0 kQ (Ext.wing_arm (D := D) (.inr arm.1)) (fun g => Kind.noConfusion (arm.1.symm.trans g))
    arm.2.1 last
  refine ⟨c,?_,c1.trans dh,cap,st⟩
  exact le_of_add_le_add_right ((from₀.trans (date_le.mpr sh)).trans c0)

end
end Gacs.Paper.SteadyBirth
