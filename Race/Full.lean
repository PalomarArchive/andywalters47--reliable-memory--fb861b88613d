module

public import Race.Dawn

/-! §§15.6, 21.11. There is no full home well before the stop of a pending round. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b s t u v w T : Time} {L : Life e}

/-- After its count a stage keeps its size, and gives it to the next one. -/
theorem Stamp.turn {R a : ℕ} {f : ℕ → ℕ} (before : a < (Stamp.series R f a).limit) (gate : (Stamp.series R f a).gate ≤ a+1) :
    Stamp.series R f (Stamp.series R f a).limit =
      ⟨(Stamp.series R f a).limit,(Stamp.series R f a).limit+R*(Stamp.series R f a).width,(Stamp.series R f a).width⟩ := by
  obtain ⟨b,hb⟩ : ∃ b, (Stamp.series R f a).limit = b+1 := ⟨_,(Nat.sub_add_cancel (by omega)).symm⟩
  have same := Stamp.persist (R:=R) (f:=f) (a:=a) (d:=b) (by omega) (by omega) gate
  rw [hb,Stamp.series,same,Stamp.later,ite_eq_right (show b+2 ≠ (Stamp.series R f a).gate by omega),Stamp.roll,ite_eq_left hb.symm]

/-- Three calls of a full home which are inside one stage, clear of its ends. -/
structure Life.Lull (L : Life e) (s : Time) (q S N : ℕ) : Prop where
  lo : s + (10*e.j.s.Q:ℕ)*e.j.s.high ≤ q
  cap : ((q+3*hi e.j:ℕ):Time) ≤ e.stop
  start : ∀ t ∈ Set.Icc (q:Time) (q+3*hi e.j:ℕ), (L.tag t).start = S
  stop : ∀ t ∈ Set.Icc (q:Time) (q+3*hi e.j:ℕ), (L.tag t).limit = N
  inn : ∀ t ∈ Set.Icc (q:Time) (q+3*hi e.j:ℕ), S + 3*e.j.s.Q < L.age t ∧ L.age t + 3*e.j.s.Q + 26 ≤ N
  span : N ≤ S + Ripe.leg e

theorem Life.lull (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ s) (sa : s ≤ a) (cap : a + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop)
    (whole : ∀ t ≤ e.stop, L.sound t) (wide : (L.tag s).width = 5*e.j.s.Q) : ∃ q S N, L.Lull s q S N ∧ a ≤ q := by
  have q0 := (stages e.j.s).1
  have hh : e.j.s.high = ((hi e.j:ℕ):Time) := rfl
  have pos : 0 < hi e.j := hi_pos
  have H : (0:Time) < e.j.s.high := zero_lt_one.trans_le (high_one e)
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  obtain ⟨n,an,na⟩ : ∃ n : ℕ, a + (10*e.j.s.Q:ℕ)*e.j.s.high ≤ n ∧ (n:Time) ≤ a + (10*e.j.s.Q+1:ℕ)*e.j.s.high := by
    refine ⟨⌈a⌉₊ + 10*e.j.s.Q*hi e.j,?_,?_⟩
    · rw [hh]; push_cast
      exact add_le_add_left (Nat.le_ceil a) _
    · have := (Nat.ceil_lt_add_one (zero_le (a:=a))).le
      have H1 := high_one e
      rw [hh] at H1 ⊢
      push_cast
      calc (⌈a⌉₊:Time) + 10*(e.j.s.Q:Time)*(hi e.j:Time) ≤ a + (hi e.j:Time) + 10*(e.j.s.Q:Time)*(hi e.j:Time) :=
            add_le_add_left (this.trans (add_le_add_right H1 a)) _
        _ = _ := by ring
  let n' := n + 2640*e.j.s.Q*hi e.j
  have en' : (n':Time) = n + (2640*e.j.s.Q:ℕ)*e.j.s.high := by rw [hh]; unfold n'; push_cast; ring
  have top : ((n'+3*hi e.j:ℕ):Time) ≤ n + (110*e.j.s.Q:ℕ)*(25*e.j.s.high) ∧ ((n'+3*hi e.j:ℕ):Time) ≤ e.stop := by
    have e1 : ((n'+3*hi e.j:ℕ):Time) = n + (2640*e.j.s.Q+3:ℕ)*e.j.s.high := by
      push_cast; rw [en',hh]; push_cast; ring
    rw [e1]
    constructor
    · refine add_le_add_right ?_ _
      rw [←mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      exact_mod_cast (by omega : 2640*e.j.s.Q+3 ≤ 110*e.j.s.Q*25)
    · refine (add_le_add_left na _).trans (le_trans ?_ cap)
      rw [add_assoc,←add_mul]
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) a
      exact_mod_cast (by omega : 10*e.j.s.Q+1+(2640*e.j.s.Q+3) ≤ 12288*e.j.s.Q)
  have nn' : (n:Time) ≤ n' := by rw [en']; exact le_self_add
  have n'top : (n':Time) ≤ ((n'+3*hi e.j:ℕ):Time) := by exact_mod_cast Nat.le_add_right _ _
  have sn : s ≤ n := sa.trans (le_self_add.trans an)
  have capN := (nn'.trans n'top).trans top.2
  have stop1 : s ≤ e.stop := sn.trans capN
  obtain ⟨_,_,f,_,book,_,_,ph⟩ := L.view seed (lo.trans stop1) le_rfl (whole _ le_rfl)
  have at' (t : Time) (h1 : s ≤ t) (h2 : t ≤ e.stop) : L.tag t = Stamp.series e.j.s.plan.R f (L.age t) :=
    book t h2 L.m (L.core seed (lo.trans h1) h2 (whole t h2))
  have grow (t u : Time) (h1 : s ≤ t) (h2 : t ≤ u) (h3 : u ≤ e.stop) : L.age t ≤ L.age u :=
    Run.agesTo seed L (lo.trans h1) h2 h3 (whole u h3)
  have full (t : Time) (h1 : s ≤ t) (h2 : t ≤ e.stop) : (L.tag t).width = 5*e.j.s.Q := by
    have := L.topped seed lo h1 h2 (whole t h2) wide (L.core seed (lo.trans h1) h2 (whole t h2)) (grow s t le_rfl h1 h2)
    exact (stampWidth _).trans this
  -- the ages after n
  have up (t : Time) (h1 : (n:Time) ≤ t) (h2 : t ≤ ((n'+3*hi e.j:ℕ):Time)) : L.age t ≤ L.age n + 110*e.j.s.Q :=
    spanMarch (e:=L.round) seed (h2.trans top.2) (whole t (h2.trans top.2)) (L.core seed (lo.trans sn) capN (whole _ capN)) h1 _ (h2.trans top.1)
  have rise : L.age n + 10*e.j.s.Q ≤ L.age n' + 4 := by
    have sl := L.slow seed (lo.trans sn) nn' (n'top.trans top.2) (whole _ (n'top.trans top.2))
    rw [full _ (sn.trans nn') (n'top.trans top.2),en'] at sl
    have sl := le_of_mul_le_mul_right (le_of_add_le_add_left sl) H
    rw [←en'] at sl
    have sl : 2640*e.j.s.Q ≤ 132*(L.age n' - L.age n + 2*(5*e.j.s.Q)+4) := by exact_mod_cast sl
    omega
  have tagN := at' n sn capN
  obtain ⟨v,p⟩ := ph (L.age n) (grow n e.stop sn capN le_rfl)
  rw [←tagN] at p
  have wN := full n sn capN
  have span := p.span
  have lov := p.hi
  have hiv := p.lo
  rw [wN] at lov hiv
  have after := p.after
  have before := p.before
  have r1 : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  have r2 : e.j.s.plan.R*v ≤ e.j.s.plan.R*(5*e.j.s.Q) := Nat.mul_le_mul_left _ hiv
  have r3 : e.j.s.plan.R*(5*e.j.s.Q) = Ripe.leg e := by unfold Ripe.leg; ring
  have loN : s + (10*e.j.s.Q:ℕ)*e.j.s.high ≤ n := (add_le_add_left sa _).trans an
  have aN : a ≤ n := le_self_add.trans an
  have same (t : Time) (h1 : (n:Time) ≤ t) (h2 : t ≤ e.stop) (h : L.age t < (L.tag n).limit) :
      (L.tag t).start = (L.tag n).start ∧ (L.tag t).limit = (L.tag n).limit := by
    rw [at' t (sn.trans h1) h2,tagN]
    exact Stamp.forward (grow n t sn h1 h2) (by rw [←tagN]; exact h)
  by_cases early : L.age n ≤ (L.tag n).start + 3*e.j.s.Q
  · -- soon after the turn: wait
    have ages (t : Time) (h : t ∈ Set.Icc (n':Time) (n'+3*hi e.j:ℕ)) : (L.tag n).start + 3*e.j.s.Q < L.age t ∧ L.age t + 3*e.j.s.Q + 26 ≤ (L.tag n).limit := by
      have h1 := grow n' t (sn.trans nn') h.1 (h.2.trans top.2)
      have h2 := up t (nn'.trans h.1) h.2
      omega
    have eq (t : Time) (h : t ∈ Set.Icc (n':Time) (n'+3*hi e.j:ℕ)) := same t (nn'.trans h.1) (h.2.trans top.2) (by have := (ages t h).2; omega)
    exact ⟨n',_,_,⟨loN.trans nn',top.2,fun t h => (eq t h).1,fun t h => (eq t h).2,ages,by omega⟩,aN.trans nn'⟩
  by_cases late : L.age n + 3*e.j.s.Q + 27 ≤ (L.tag n).limit
  · have small : ((n+3*hi e.j:ℕ):Time) ≤ n + (1:ℕ)*(25*e.j.s.high) := by
      rw [hh]; push_cast
      refine add_le_add_right ?_ _
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    have more : ((n+3*hi e.j:ℕ):Time) ≤ e.stop := by
      refine le_trans ?_ top.2
      push_cast; exact add_le_add_left nn' _
    have ages (t : Time) (h : t ∈ Set.Icc (n:Time) (n+3*hi e.j:ℕ)) : (L.tag n).start + 3*e.j.s.Q < L.age t ∧ L.age t + 3*e.j.s.Q + 26 ≤ (L.tag n).limit := by
      have h1 := grow n t sn h.1 (h.2.trans more)
      have h2 : L.age t ≤ L.age n + 1 := spanMarch (e:=L.round) seed (h.2.trans more) (whole t (h.2.trans more)) (L.core seed (lo.trans sn) capN (whole _ capN)) h.1 1
        (h.2.trans small)
      omega
    have eq (t : Time) (h : t ∈ Set.Icc (n:Time) (n+3*hi e.j:ℕ)) := same t h.1 (h.2.trans more) (by have := (ages t h).2; omega)
    exact ⟨n,_,_,⟨loN,more,fun t h => (eq t h).1,fun t h => (eq t h).2,ages,by omega⟩,aN⟩
  · -- soon before the turn: wait for the next stage
    have turn := Stamp.turn (R:=e.j.s.plan.R) (f:=f) (a:=L.age n) (by rw [←tagN]; exact before) (by rw [←tagN,p.span_gate]; omega)
    rw [←tagN,wN] at turn
    have ages (t : Time) (h : t ∈ Set.Icc (n':Time) (n'+3*hi e.j:ℕ)) : (L.tag n).limit + 3*e.j.s.Q < L.age t ∧
        L.age t + 3*e.j.s.Q + 26 ≤ (L.tag n).limit + e.j.s.plan.R*(5*e.j.s.Q) := by
      have h1 := grow n' t (sn.trans nn') h.1 (h.2.trans top.2)
      have h2 := up t (nn'.trans h.1) h.2
      omega
    have eq (t : Time) (h : t ∈ Set.Icc (n':Time) (n'+3*hi e.j:ℕ)) :
        (L.tag t).start = (L.tag n).limit ∧ (L.tag t).limit = (L.tag n).limit + e.j.s.plan.R*(5*e.j.s.Q) := by
      have ag := ages t h
      rw [at' t ((sn.trans nn').trans h.1) (h.2.trans top.2)]
      have := Stamp.forward (R:=e.j.s.plan.R) (f:=f) (a:=(L.tag n).limit) (d:=L.age t) (by omega) (by rw [turn]; change _ < _ + _; omega)
      rw [turn] at this
      exact this
    exact ⟨n',_,_,⟨loN.trans nn',top.2,fun t h => (eq t h).1,fun t h => (eq t h).2,ages,by omega⟩,aN.trans nn'⟩
#print axioms Life.lull

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
