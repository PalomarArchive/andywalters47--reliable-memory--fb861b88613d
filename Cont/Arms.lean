module

public import Cont.March

/-! In a clean stretch a cell of another kind which stands at the last age has stood at its pitch since the first date. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a N n m c : ℕ} {t v : Time}

/-- A clean site with clean neighbours. -/
structure Site (j : Stage p d) (x : ℤ) (a N : ℕ) : Prop where
  fund : funded j.s
  warm : 6*highN j.s ≤ a
  tests : ∀ y, (y = x ∨ ∃ i, y = Gap15.near j.A x i) → ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N →
    tested j.A ⟨y,v⟩ ∧ guard j.A.M j.A.h y v true

def ageOf (j : Stage p d) (x : ℤ) (t : Time) : ℕ := (j.data x t).repair.age.val

theorem step_switch (h : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n)) : switch j.A.h x (date a (n+1)) := by
  have := next_date (j := j) (z := x) (k := 0) (a := a) (n := n) (by simpa [pt] using h)
  simpa [pt] using this

namespace Site
variable (S : Site j x a N)
include S

theorem read_at (nN : n+1 ≤ N) (sw : switch j.A.h x (date a (n+1)))
    (live : (j.A.F (j.A.h x (date a (n+1)))).kind.live) :
    ∃ u : Time, PhysicalRead j.A x u (date a (n+1)) := by
  have g := j.ground
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨w,start,next,_⟩ := prior g.regular.finite pos sw
  have test := S.tests x (.inl rfl) (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr nN)
  have old : j.A.M.L.present (j.A.h x w) := by
    rcases Fifteen.prior_live j.A g test.1 live with ⟨q,_⟩|⟨r,hr,r₀⟩
    · exact (pos.ne' q).elim
    have pred₀ : leftValue j.A.h x (date a (n+1)) (j.A.h x w) :=
      ⟨w,next.1,fun _ l₀ d₀ => throughout g.regular.right next l₀.le d₀⟩
    rwa [left_unique pred₀ hr]
  obtain ⟨u,wu,lag,short,eq,call⟩ := observation g.tests g.regular.right g.regular.finite start next old test.2
  have ub := (lt_add_of_pos_right u (div_pos j.A.M.P.pos (by norm_num) : 0 < j.A.M.P.lower/4)).trans_le lag
  exact ⟨u,⟨ub,short,call,fun _ d z => (throughout g.regular.right next (wu.le.trans d) z).trans eq.symm,
    fun _ p z q => z.not_ge (next.2.2 _ (wu.trans p) q)⟩⟩

/-- Two changes of a live cell are a lower dwell apart. -/
theorem spaced (nN : n+1 ≤ N) (cn : c ≤ n) (first : switch j.A.h x (date a c)) (sw : switch j.A.h x (date a (n+1)))
    (live : (j.A.F (j.A.h x (date a n))).kind.live) : c+lowN j.s ≤ n+1 := by
  have g := j.ground
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨v,start,next,last⟩ := prior g.regular.finite pos sw
  have test := S.tests x (.inl rfl) (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr nN)
  have wv := last _ (date_lt.mpr (by omega)) first
  have vn : v ≤ date a n := by
    obtain ⟨m,rfl⟩ := switches_integer j.gridline start
    have := next.1
    unfold date at this ⊢
    rw [Nat.cast_lt] at this
    rw [Nat.cast_le]
    omega
  have old : j.A.M.L.present (j.A.h x v) := by
    have l := live
    rw [throughout g.regular.right next vn (date_lt.mpr (Nat.lt_succ_self n))] at l
    exact (g.letters _ l).1
  have low := lower g.tests start next old (own_guard _ test.2)
  have : date a c+((lowN j.s:ℕ):Time) ≤ date a (n+1) := (add_le_add_left wv _).trans low
  unfold date at this
  have : a+c+lowN j.s ≤ a+(n+1) := by exact_mod_cast this
  omega

/-- The read before a change saw the cell of the date before. -/
theorem follows (nN : n+1 ≤ N) (ch : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n))
    (live : (j.A.F (j.A.h x (date a (n+1)))).kind.live) :
    ∃ u, PhysicalRead j.A x u (date a (n+1)) ∧ j.A.h x u = j.A.h x (date a n) := by
  obtain ⟨u,r⟩ := S.read_at nN (step_switch ch) live
  refine ⟨u,r,?_⟩
  rcases le_total u (date a n) with q|q
  · exact (r.held _ q (date_lt.mpr (Nat.lt_succ_self n))).symm
  · obtain ⟨i,l,_,b,s⟩ := grid_of (j := j) q r.before.le
    have : i = n := by
      have := date_lt.mp (b.trans_lt r.before)
      omega
    rw [s,this]

/-- The speed limit in dates. -/
theorem speed (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) :
    lowN j.s*tread (j.data x (date a n)) ≤ lowN j.s*(tread (j.data x (date a m))+1)+(n-m) := by
  suffices h : ∃ c, m ≤ c ∧ c ≤ n ∧ ((c = m ∧ tread (j.data x (date a n)) = tread (j.data x (date a m))) ∨
      (switch j.A.h x (date a c) ∧
        lowN j.s*tread (j.data x (date a n)) ≤ lowN j.s*(tread (j.data x (date a m))+1)+(c-m))) by
    obtain ⟨c,mc,cn,⟨_,e⟩|⟨_,e⟩⟩ := h
    · rw [e,mul_add]; omega
    · omega
  induction n, mn using Nat.le_induction with
  | base => exact ⟨m,le_rfl,le_rfl,.inl ⟨rfl,rfl⟩⟩
  | succ n mn ih =>
    obtain ⟨c,mc,cn,h⟩ := ih (by omega) fun i l e => all i l (by omega)
    by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
    · have e : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) st
      exact ⟨c,mc,by omega,by rwa [e]⟩
    have old := all n mn (by omega)
    have new := all (n+1) (by omega) le_rfl
    obtain ⟨u,r,same⟩ := S.follows nN st new.1
    have f := j.physical (atTime j.A.h u) x _ r.called
    have e : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
    have up : tread (j.data x (date a (n+1))) ≤ tread (j.data x (date a n))+1 := by
      rw [e]
      refine tread_step f ?_ new.1 new.2
      rw [←e]; exact old.1
    refine ⟨n+1,by omega,le_rfl,.inr ⟨step_switch st,?_⟩⟩
    have mul := Nat.mul_le_mul_left (lowN j.s) up
    rcases h with ⟨rfl,h⟩|⟨sw,h⟩
    · rw [h] at mul; omega
    · have := S.spaced nN cn sw (step_switch st) old.1
      rw [mul_add,mul_one] at mul
      omega

/-- A new cell of another kind is not older than the end of the growth window. -/
theorem young (nN : n+1 ≤ N) (old : ¬arm j x (date a n)) (new : arm j x (date a (n+1))) :
    ageOf j x (date a (n+1)) ≤ stopAt j.s := by
  have ch : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n) := fun e => old (by unfold arm; rw [←e]; exact new)
  obtain ⟨u,r,same⟩ := S.follows nN ch new.1
  have f := j.table S.fund
  have dark : ¬(atCell j.A ⟨x,u⟩).kind.live := by
    intro l
    have call := j.physical (atTime j.A.h u) x _ r.called
    have k := (arm_motion call l new.1 new.2).2.1
    refine old ⟨?_,?_⟩ <;> rw [←same]
    · exact l
    · intro q
      exact new.2 (k.symm.trans q)
  have held : Gap15.holdsUntil j.A x u (date a (n+1)) := fun _ h => r.held _ h.1 h.2
  have live : (atCell j.A ⟨x,date a (n+1)⟩).kind.live := new.1
  change (ageAt j.A ⟨x,date a (n+1)⟩).val ≤ _
  by_cases germ : (atCell j.A ⟨x,date a (n+1)⟩).kind = .germ
  · rcases f.inward r.called held dark live (.inl germ) with ⟨_,zero⟩|⟨dir,v₀⟩
    · omega
    have gift := v₀.germWish germ
    have back : date a 0 ≤ u+j.s.high := (date_le.mpr (Nat.zero_le _)).trans r.short.le
    have warm : j.A.M.P.upper ≤ u := by
      have w := S.warm
      have : date a 0 = ((a:ℕ):Time) := by unfold date; simp
      rw [this] at back
      have six : (6:Time)*j.s.high ≤ ((a:ℕ):Time) := by
        change (6:Time)*((highN j.s:ℕ):Time) ≤ _
        exact_mod_cast w
      have : j.s.high+j.s.high ≤ u+j.s.high := by
        refine le_trans ?_ (six.trans back)
        rw [←two_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
      exact le_of_add_le_add_right this
    have obs : viewed j.A (Gap15.near j.A x dir) u := by
      intro v e g
      refine S.tests _ (.inr ⟨dir,rfl⟩) v (back.trans ?_) (e.trans (r.before.le.trans (date_le.mpr nN)))
      refine (add_le_add_left (le_of_lt g) _).trans ?_
      change v+j.s.high+j.s.high ≤ _
      rw [add_assoc,←two_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    obtain ⟨_,_,_,written⟩ := recent_input j.ground obs (by rw [gift.1]; trivial) warm
    rw [←(v₀.copy f rfl).2.2.2]
    exact j.orders.cap f written gift.1 gift.2
  · exact f.early r.called dark live ((cases_live live germ).resolve_left new.2)

/-- **An old cell of another kind was there from the first date.** The stretch may last 1.3·10¹² upper dwells per pitch. -/
theorem veteran (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N) (on : arm j x (date a n))
    (last : j.s.U ≤ ageOf j x (date a n)+1+c) (small : c ≤ 1000000*j.s.Q) : ∀ i ≤ n, arm j x (date a i) := by
  by_contra! h
  obtain ⟨i,iN,off⟩ := h
  have first : ∃ m, i ≤ m ∧ m < n ∧ ¬arm j x (date a m) ∧ ∀ q, m+1 ≤ q → q ≤ n → arm j x (date a q) := by
    clear nN last
    induction n, iN using Nat.le_induction with
    | base => exact (off on).elim
    | succ n l ih =>
      by_cases b : arm j x (date a n)
      · obtain ⟨m,x1,x2,x3,x4⟩ := ih b
        refine ⟨m,x1,by omega,x3,fun q y z => ?_⟩
        rcases Nat.lt_or_ge n q with r|r
        · rwa [show q = n+1 by omega]
        · exact x4 q y r
      · exact ⟨n,l,by omega,b,fun q y z => by rwa [show q = n+1 by omega]⟩
  obtain ⟨m,_,mn,no,all⟩ := first
  have birth := S.young (by omega) no (all (m+1) le_rfl (by omega))
  have go := S.speed (m := m+1) (by omega) nN all
  have top := tread_low (j.data x (date a n))
  have bot := tread_high (j.data x (date a (m+1)))
  have r := ratio j.s
  have cut : j.s.U = stopAt j.s+10200000000*j.s.Q := (Gap15.funded.fit S.fund).2.2 |> fun h => by
    simpa [shrinkAges] using h
  have two := two_le j
  unfold ageOf at last birth
  have a1 := Nat.mul_le_mul_left (lowN j.s) ((show 132*(j.s.U-1-c) ≤ 132*(j.data x (date a n)).repair.age.val by omega).trans top)
  have a2 : lowN j.s*(tread (j.data x (date a (m+1)))+1) ≤ lowN j.s*(132*stopAt j.s+133) :=
    Nat.mul_le_mul_left _ (by omega)
  have a3 : lowN j.s*(132*(j.s.U-1-c)) = lowN j.s*(132*stopAt j.s+133)+lowN j.s*(1346400000000*j.s.Q-265-132*c) := by
    rw [←mul_add]; exact congrArg (lowN j.s * ·) (by omega)
  have a4 : lowN j.s*(1346400000000*j.s.Q-265-132*c) ≤ N := by omega
  have a5 : 1346200000000*j.s.Q ≤ 1346400000000*j.s.Q-265-132*c := by omega
  have a6 := Nat.mul_le_mul_left (lowN j.s) a5
  have hp := (low_pos j.s).trans_le (low_high j.s)
  have qh : 0 < j.s.Q*highN j.s := Nat.mul_pos (by omega) hp
  have a7 := Nat.mul_le_mul_left j.s.Q r
  have a8 : j.s.Q*(402*highN j.s) = 402*(j.s.Q*highN j.s) := by ring
  have a9 : j.s.Q*(403*lowN j.s) = 403*(lowN j.s*j.s.Q) := by ring
  have a10 : lowN j.s*(1346200000000*j.s.Q) = 1346200000000*(lowN j.s*j.s.Q) := by ring
  rw [a8,a9] at a7
  rw [a10] at a6
  omega

end Site
end
end Gacs.Paper.SteadyBirth
