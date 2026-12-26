module

public import Cont.Glide

/-! **A whole row which loses an exit site is bare or it is whole and young, within `cutN+mendN`.** After the first retirement the site is
spared. The other site may be retired once more, soon or while the row passes its last ages. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion.Life
variable {Q : ℤ} {G L H M D N : ℕ} {l : Life Q G L H M D N} {n : ℕ}

/-- A row which touches for one upper dwell is full. -/
theorem full_of_touch (h : ∀ r, n ≤ r+H → r ≤ n → ∀ i, 0 ≤ i → i < Q-1 → l.touch r i) : l.full n := fun i a b =>
  .inl ⟨h n (by omega) le_rfl i a b,fun ⟨r,_,d,rn,nc,nt⟩ => nt (h r (by
    have := d.elim (fun d => l.short d.1) fun d => l.short d.1
    omega) rn i a b)⟩

end Gacs.Paper.SteadyBirth.Erosion.Life

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m w₀ b m₀ : ℕ}

/-- The time after a cut in which the row is young again. -/
def mendN (j : Stage p d) : ℕ := 5*healN j+2*passN j

theorem heal_cut (wide : 160000000000000000 ≤ j.s.Q) : healN j+3000*highN j.s ≤ cutN j ∧ 6000*highN j.s ≤ healN j ∧ 5*healN j ≤ cutN j := by
  have := Nat.mul_le_mul_right (highN j.s) wide
  unfold healN cutN
  omega

/-- **After a cut the row stays in the band.** -/
theorem Window.band_cut (W : Window j z a N) (T : Thaws j z a N) (S : ∀ x, Ext.Site j (pt j z (exitSite j x)) a N)
    (wide : 160000000000000000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀) (w0 : w₀+2819*highN j.s ≤ b)
    (row : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i) {x : Bool} (off : ¬claim j z (exitSite j x) (date a (b+1))) {h : ℕ} (bh : b+1 ≤ h) (hN : h ≤ N)
    (hs : h ≤ b+1+cutN j+4*healN j) :
    ∃ s, s+highN j.s = b+1 ∧ ∀ n, s ≤ n → n ≤ h → banded j z a (liftN j 400 s n) (j.s.Q+3) n := by
  have H := highN_pos j
  have big := big_age W.fund
  have hc := heal_cut (j := j) wide
  obtain ⟨e0,eQ,_,_⟩ := exit_span (j := j) (by omega) x
  refine ⟨b+1-highN j.s,by omega,?_⟩
  obtain ⟨s,hs'⟩ : ∃ s, s = b+1-highN j.s := ⟨_,rfl⟩
  rw [← hs']
  have cold : ∀ i, b+1 ≤ i+highN j.s → i ≤ b → (j.A.F (j.A.h (pt j z (exitSite j x)) (date a i))).frozen.val = 0 := fun i x' y =>
    T w₀ i (by omega) (by omega) (fun i' x' y' => row i' x' (by omega)) _ e0 eQ
  have pre : ∀ i, s ≤ i → i < b+1 → banded j z a 400 (j.s.Q+3) i := fun i q y =>
    W.band_before (S x) (w₀ := s) (by omega) (by omega) (by omega) (fun i q y => row i (by omega) y) (fun i q y => cold i (by omega) y)
      (by omega) rfl off i q (by omega) y
  have lift := (lift_small j wide (s := s) (n := h)).2 (by omega)
  exact (W.trunc hN).band_on (by omega) (by omega) pre (by omega) (by omega) (by omega)

/-- **In the band a site is spared from the date c on**, if there is no member on it at c, or if it was spared before. -/
theorem Window.spared_cut (W : Window j z a N) (wide : 160000000000000000 ≤ j.s.Q) {s c h : ℕ} {e : ℤ} (sc : s+highN j.s ≤ c)
    (hN : h ≤ N) (hs : h ≤ s+cutN j+5*healN j) (band : ∀ n, s ≤ n → n ≤ h → banded j z a (liftN j 400 s n) (j.s.Q+3) n)
    (first : ¬claim j z e (date a c) ∨ spared j z e a (j.s.Q+3) (c-1)) : ∀ i, c ≤ i → i ≤ h → spared j z e a (j.s.Q+3) i := by
  have big := big_age W.fund
  have lift := (lift_small j wide (s := s) (n := h)).2 (by omega)
  exact (W.trunc hN).spared_on (by omega) (g := liftN j 400 s h) (fun i x y => (band i (by omega) y).mono
    (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)) first (by omega) (by omega) (by omega)

/-- **A site which left and is spared from then on is not retired again.** -/
theorem Window.no_ret (W : Window j z a (warmup j+N)) {x : Bool} {c e R v : ℕ} (off : ¬claim j z (exitSite j x) (date a c))
    (sp : ∀ i, c ≤ i → i ≤ e → spared j z (exitSite j x) a R i) (R1 : 1 ≤ R) (v0 : 0 < v) (cv : c < warmup j+v) (ve : warmup j+v ≤ e) :
    ¬W.lawful.ret x v := fun h => by
  obtain ⟨_,u,C,re,_⟩ := (show cutAt j z (exitSite j x) a N v from h).resolve_left (by omega)
  have Sp := C.spread
  have un := C.lt
  have after : c ≤ u := by
    by_contra! before
    have eq := Sp.2.2.1 c (by omega) (by omega)
    have := re.1
    apply off
    unfold claim member Stage.markAt at this ⊢
    rwa [eq]
  exact (sp u after (by omega)).stays R1 re

/-- **One refill of the real row.** -/
theorem Window.refilled (W : Window j z a (warmup j+N)) (wide : 160000000000000000 ≤ j.s.Q) {x : Bool} (n0 : 4*highN j.s ≤ n) (room : n+1+cutN j ≤ N)
    (fn : W.lawful.full n) (rv : W.lawful.ret x (n+1)) :
    ∃ q, 0 < q ∧ q ≤ cutN j ∧ ((q+highN j.s ≤ healN j ∧ W.lawful.full (n+1+q)) ∨
      ∀ m, warmup j+(n+1+q) ≤ m → m ≤ warmup j+N → bare j z (date a m)) := by
  have H := highN_pos j
  obtain ⟨V,hV⟩ : ∃ V, V = 221*(3200007*highN j.s+4*highN j.s+2+(6000*highN j.s+4*highN j.s+2)) := ⟨_,rfl⟩
  obtain ⟨s1,s2,s3,s4,s5⟩ := cut_sums H wide hV
  obtain ⟨q,q0,qB,h⟩ := Erosion.Life.refill (l := W.lawful) (n := n) (P := (j.s.Q-3)*highN j.s) (B := cutN j) (b₀ := 1000000001) (V := V)
    (by omega) hV (by omega) (by omega) s1 (fun _ v v' x y a b c => W.spaced (by omega) x y a b c) s2 (by rw [Int.toNat_natCast]; exact s3) s4 fn rv
  have hh : healN j = 8151000000000*highN j.s := rfl
  refine ⟨q,q0,qB,h.imp (fun h => ⟨by omega,h.2⟩) fun empty m x y i o => ?_⟩
  obtain ⟨m,rfl⟩ : ∃ r, m = warmup j+r := ⟨m-warmup j,by omega⟩
  exact Erosion.Life.empty_on (l := W.lawful) (n := n+1+q) (m := m) (by omega) empty (by omega) (by omega) i (.inl o)

/-- A full row without retirements is whole. -/
theorem Window.wholes (W : Window j z a (warmup j+N)) {r e : ℕ} (r0 : 2*highN j.s ≤ r) (full : W.lawful.full r) (eN : e ≤ N)
    (once : ∀ x v, r < v → v ≤ e → ¬W.lawful.ret x v) : ∀ i, warmup j+r+highN j.s ≤ i → i ≤ warmup j+e → whole j z a i := fun i x y => by
  obtain ⟨i,rfl⟩ : ∃ q, i = warmup j+q := ⟨i-warmup j,by omega⟩
  exact fun k k0 kQ => Erosion.Life.full_touch (l := W.lawful) (m := i) (by omega) (by omega)
    (fun r' x' y' => Erosion.Life.full_on (l := W.lawful) (n := r) (by omega) full (by omega) (by omega)
      fun b v' x'' y'' => once b v' x'' (by omega)) k k0 kQ

/-- **A row after a cut at the date c**: whole from `c+healN` to h, in the band, and the sites of P are spared. -/
structure Mended (j : Stage p d) (z : ℤ) (a c h : ℕ) (P : Bool → Prop) : Prop where
  rows : ∀ i, c+healN j ≤ i → i ≤ h → whole j z a i
  band : ∀ i, c+healN j ≤ i → i ≤ c+2*healN j → ∃ g, 200*g ≤ j.s.Q ∧ banded j z a g (j.s.Q+3) i
  spare : ∀ x, P x → ∀ i, c ≤ i → i ≤ c+cutN j → spared j z (exitSite j x) a (j.s.Q+3) i

/-- **A cut while the other site is spared.** -/
theorem Window.mended_one (W : Window j z a (warmup j+N)) (T : Thaws j z a (warmup j+N)) (S : ∀ x, Ext.Site j (pt j z (exitSite j x)) a (warmup j+N))
    (wide : 160000000000000000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀) (w0 : w₀+2819*highN j.s ≤ b)
    (row : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i) {x : Bool} (off : ¬claim j z (exitSite j x) (date a (b+1)))
    (prior : spared j z (exitSite j !x) a (j.s.Q+3) b) (room : b+1+cutN j ≤ warmup j+N) :
    Mended j z a (b+1) (b+1+cutN j) (fun _ => True) ∨ ∀ m, b+1+cutN j ≤ m → m ≤ warmup j+N → bare j z (date a m) := by
  have H := highN_pos j
  have wu : warmup j = 50*highN j.s := rfl
  have hc := heal_cut (j := j) wide
  obtain ⟨e0,eQ,_,_⟩ := exit_span (j := j) (by omega) x
  obtain ⟨s,hs,B⟩ := W.band_cut T S wide late w0 row off (h := b+1+cutN j) (by omega) room (by omega)
  have sp : ∀ y i, b+1 ≤ i → i ≤ b+1+cutN j → spared j z (exitSite j y) a (j.s.Q+3) i := fun y =>
    W.spared_cut wide (by omega) room (by omega) B (by
      by_cases e : y = x
      · subst e; exact .inl off
      · rw [show y = !x by revert e; cases x <;> cases y <;> decide]; exact .inr prior)
  obtain ⟨v,C,r,gone⟩ := W.broken (w₀ := w₀) (by omega) (by omega) (by omega) e0 eQ row off
  obtain ⟨n,rfl⟩ : ∃ n, b = warmup j+n := ⟨b-warmup j,by omega⟩
  have fn : W.lawful.full n := Erosion.Life.full_of_touch fun r x y i i0 iQ => row (warmup j+r) (by omega) (by omega) i i0 iQ
  obtain ⟨q,q0,qB,h⟩ := W.refilled wide (by omega) (by omega) fn (show W.lawful.ret x (n+1) from .inr ⟨by omega,v,C,r,gone⟩)
  rcases h with ⟨soon,full⟩|empty
  swap
  · exact .inr fun m x y => empty m (by omega) y
  refine .inl ⟨fun i x' y => W.wholes (by omega) full (e := n+1+cutN j) (by omega) (fun y v x' y' h => ?_) i (by omega) (by omega),
    fun i x' y => ⟨_,(lift_small j wide (s := s)).1 (by omega),B i (by omega) (by omega)⟩,fun y _ => sp y⟩
  by_cases e : claim j z (exitSite j y) (date a (warmup j+n+1))
  · obtain ⟨_,u,C',re,_⟩ := (show cutAt j z (exitSite j y) a N v from h).resolve_left (by omega)
    have Sp := C'.spread
    have un := C'.lt
    rcases Nat.lt_or_ge u (warmup j+n+1) with l|l
    · -- the state is held from the read on
      have eq := Sp.2.2.1 (warmup j+n+1) (by omega) (by omega)
      have top := re.2.1.1
      have bit := re.2.2
      have := sp y (warmup j+n+1) le_rfl (by omega) e (by
        unfold rowAge
        rw [eq]
        change (j.A.F (j.A.h (pt j z (exitSite j y)) (date a u))).age.val = j.s.U-1 at top
        omega)
      unfold rowBit at this
      rw [eq] at this
      exact Bool.false_ne_true (this.symm.trans bit)
    · exact (sp y u l (by omega)).stays (by omega) re
  · exact W.no_ret (c := warmup j+n+1) e (sp y) (by omega) (by omega) (by omega) (by omega) h

/-- **A cut of a whole row**: the site which left is spared, and the other one may leave once more in the next `2*healN` dates. -/
theorem Window.mended_any (W : Window j z a (warmup j+N)) (T : Thaws j z a (warmup j+N)) (S : ∀ x, Ext.Site j (pt j z (exitSite j x)) a (warmup j+N))
    (wide : 160000000000000000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀) (w0 : w₀+2819*highN j.s ≤ b)
    (row : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i) {x : Bool} (off : ¬claim j z (exitSite j x) (date a (b+1)))
    (room : b+1+(cutN j+2*healN j) ≤ warmup j+N) :
    (∃ c, ∃ P : Bool → Prop, b+1 ≤ c ∧ c ≤ b+1+2*healN j ∧ P x ∧ Mended j z a c (c+2*healN j) P) ∨
      ∀ m, b+1+(cutN j+2*healN j) ≤ m → m ≤ warmup j+N → bare j z (date a m) := by
  have H := highN_pos j
  have wu : warmup j = 50*highN j.s := rfl
  have hc := heal_cut (j := j) wide
  obtain ⟨e0,eQ,_,_⟩ := exit_span (j := j) (by omega) x
  obtain ⟨s,hs,B⟩ := W.band_cut T S wide late w0 row off (h := b+1+(cutN j+2*healN j)) (by omega) room (by omega)
  have sp : ∀ i, b+1 ≤ i → i ≤ b+1+(cutN j+2*healN j) → spared j z (exitSite j x) a (j.s.Q+3) i :=
    W.spared_cut wide (by omega) room (by omega) B (.inl off)
  obtain ⟨v,C,r,gone⟩ := W.broken (w₀ := w₀) (by omega) (by omega) (by omega) e0 eQ row off
  obtain ⟨n,rfl⟩ : ∃ n, b = warmup j+n := ⟨b-warmup j,by omega⟩
  have fn : W.lawful.full n := Erosion.Life.full_of_touch fun r x y i i0 iQ => row (warmup j+r) (by omega) (by omega) i i0 iQ
  have once : ∀ v', n+1 < v' → warmup j+v' ≤ warmup j+n+1+(cutN j+2*healN j) → ¬W.lawful.ret x v' := fun v' x' y' =>
    W.no_ret (c := warmup j+n+1) off sp (by omega) (by omega) (by omega) y'
  obtain ⟨q,q0,qB,h⟩ := W.refilled wide (by omega) (by omega) fn (show W.lawful.ret x (n+1) from .inr ⟨by omega,v,C,r,gone⟩)
  rcases h with ⟨soon,full⟩|empty
  swap
  · exact .inr fun m x y => empty m (by omega) y
  have two (y : Bool) : y = x ∨ y = !x := by cases x <;> cases y <;> decide
  by_cases ex : ∃ v', n+1+q < v' ∧ v' ≤ n+1+2*healN j ∧ W.lawful.ret (!x) v'
  swap
  · push Not at ex
    refine .inl ⟨warmup j+n+1,(· = x),le_rfl,by omega,rfl,
      fun i x' y => W.wholes (by omega) full (e := n+1+2*healN j) (by omega) (fun y v x' y' => ?_) i (by omega) (by omega),
      fun i x' y => ⟨_,(lift_small j wide (s := s)).1 (by omega),B i (by omega) (by omega)⟩,fun y e i x' y' => e ▸ sp i x' (by omega)⟩
    rcases two y with rfl|rfl
    · exact once v (by omega) (by omega)
    · exact ex v x' y'
  obtain ⟨x1,x2,x3⟩ := Nat.find_spec ex
  have before := fun i h => Nat.find_min ex (m := i) h
  generalize Nat.find ex = c at *
  obtain ⟨c,rfl⟩ : ∃ q, c = q+1 := ⟨c-1,by omega⟩
  have fc : W.lawful.full c := Erosion.Life.full_on (l := W.lawful) (n := n+1+q) (by omega) full (by omega) (by omega) fun y v' x' y' => by
    rcases two y with rfl|rfl
    · exact once v' (by omega) (by omega)
    · exact fun h => before v' (by omega) ⟨x',by omega,h⟩
  have off' : ¬claim j z (exitSite j !x) (date a (warmup j+(c+1))) := by
    obtain ⟨_,_,_,_,no⟩ := (show cutAt j z (exitSite j !x) a N (c+1) from x3).resolve_left (by omega)
    exact fun h => no h.1
  have sp' : ∀ i, warmup j+(c+1) ≤ i → i ≤ warmup j+n+1+(cutN j+2*healN j) → spared j z (exitSite j !x) a (j.s.Q+3) i :=
    W.spared_cut wide (by omega) room (by omega) B (.inl off')
  obtain ⟨q',q0',qB',h⟩ := W.refilled wide (by omega) (by omega) fc x3
  rcases h with ⟨soon',full'⟩|empty
  swap
  · exact .inr fun m x y => empty m (by omega) y
  refine .inl ⟨warmup j+(c+1),fun _ => True,by omega,by omega,trivial,
    fun i x' y => W.wholes (by omega) full' (e := c+1+2*healN j) (by omega) (fun y v x' y' => ?_) i (by omega) (by omega),
    fun i x' y => ⟨_,(lift_small j wide (s := s)).1 (by omega),B i (by omega) (by omega)⟩,fun y _ i x' y' => ?_⟩
  · rcases two y with rfl|rfl
    · exact once v (by omega) (by omega)
    · exact W.no_ret off' sp' (by omega) (by omega) (by omega) (by omega)
  · rcases two y with rfl|rfl
    · exact sp i (by omega) (by omega)
    · exact sp' i x' (by omega)

/-- **A mended row is young after `passN`**, or a site which is not spared leaves before. -/
theorem Mended.glide {c h : ℕ} {P : Bool → Prop} (M : Mended j z a c h P) (W : Window j z a N) (T : Thaws j z a N) (sites : armSites j z a N)
    (wide : 160000000000000000 ≤ j.s.Q) (late : 43*highN j.s ≤ c) (late' : j.s.Q*(266*highN j.s) ≤ c) (ch : c+2*healN j ≤ h)
    (long : c+healN j+2819*highN j.s+passN j ≤ N) :
    (∃ i, c+healN j+2819*highN j.s ≤ i ∧ i ≤ c+healN j+2819*highN j.s+passN j ∧ young j z a i ∧
      ∀ i', c+healN j ≤ i' → i' ≤ i → whole j z a i') ∨
      ∃ b, c+healN j+2819*highN j.s ≤ b ∧ b < c+healN j+2819*highN j.s+passN j ∧ (∀ i, c+healN j ≤ i → i ≤ b → whole j z a i) ∧
        (∀ x, P x → spared j z (exitSite j x) a (j.s.Q+3) b) ∧ ∃ x, ¬P x ∧ ¬claim j z (exitSite j x) (date a (b+1)) := by
  have two := two_le j
  have H := highN_pos j
  have big := big_age W.fund
  have hc := heal_cut (j := j) wide
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have c0 : 0 ≤ center j.s := by omega
  have cQ : center j.s < j.s.Q := by omega
  obtain ⟨m₀,hm⟩ : ∃ m₀, m₀ = c+healN j+2819*highN j.s := ⟨_,rfl⟩
  rw [← hm] at long ⊢
  obtain ⟨g,small,A⟩ := M.band m₀ (by omega) (by omega)
  have w0 := M.rows m₀ (by omega) (by omega)
  have band : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (2*rowAge j z a k m₀ ≤ 2*|k-center j.s|.toNat+j.s.Q/100 ∧ rowAge j z a k m₀ ≤ j.s.Q) ∨
      j.s.U ≤ rowAge j z a k m₀+(j.s.Q+3) := fun k k0 kQ => by
    have := A k (w0.claims k0 kQ)
    have := abs_cases (k-center j.s)
    omega
  by_cases high : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ j.s.U ≤ rowAge j z a k m₀+(j.s.Q+3)
  · obtain ⟨k,k0,kQ,hk⟩ := high
    exact W.glides_young T sites (w₀ := c+healN j) (m₀ := m₀) (by omega) (by omega) (by omega)
      (fun i x y => M.rows i x (by omega)) (fun k k0 kQ => (band k k0 kQ).imp And.right id) k0 kQ hk (by omega) P
      (fun x px i x' y' => M.spare x px i (by omega) (by omega)) long
  · push Not at high
    refine .inl ⟨m₀,le_rfl,Nat.le_add_right _ _,⟨fun k k0 kQ => ?_,?_⟩,fun i x y => M.rows i x (by omega)⟩
    · exact ((band k k0 kQ).resolve_right (by have := high k k0 kQ; omega)).2
    · have := ((band _ c0 cQ).resolve_right (by have := high _ c0 cQ; omega)).1
      rw [sub_self,abs_zero] at this
      have e0 : (0:ℤ).toNat = 0 := rfl
      omega

theorem Window.heals (W : Window j z a (warmup j+N)) (T : Thaws j z a (warmup j+N)) (sites : armSites j z a (warmup j+N))
    (S : ∀ x, Ext.Site j (pt j z (exitSite j x)) a (warmup j+N)) (wide : 160000000000000000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀)
    (w0 : w₀+2819*highN j.s ≤ b) (late' : j.s.Q*(266*highN j.s) ≤ b) (row : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i)
    {x : Bool} (off : ¬claim j z (exitSite j x) (date a (b+1))) (room : b+1+(cutN j+mendN j) ≤ warmup j+N) :
    (∃ i, b+1+healN j+2819*highN j.s ≤ i ∧ i ≤ b+1+mendN j ∧ young j z a i ∧ ∀ i', i ≤ i'+2819*highN j.s → i' ≤ i → whole j z a i') ∨
      ∀ m, b+1+(cutN j+mendN j) ≤ m → m ≤ warmup j+N → bare j z (date a m) := by
  have H := highN_pos j
  have hc := heal_cut (j := j) wide
  have hm : mendN j = 5*healN j+2*passN j := rfl
  rcases W.mended_any T S wide late w0 row off (by omega) with ⟨c,P,c1,c2,px,M⟩|br
  swap
  · exact .inr fun m x y => br m (by omega) y
  rcases M.glide W T sites wide (by omega) (by omega) le_rfl (by omega) with ⟨i,x,y,yg,wh⟩|⟨b',x1,x2,rows,sp,y,ny,off'⟩
  · exact .inl ⟨i,by omega,by omega,yg,fun i' x' y' => wh i' (by omega) y'⟩
  have e : (!y) = x := by
    have : y ≠ x := fun e => ny (e ▸ px)
    revert this; cases x <;> cases y <;> decide
  rcases W.mended_one T S wide (w₀ := c+healN j) (by omega) x1 rows off' (sp _ (e ▸ px)) (by omega) with M'|br
  swap
  · exact .inr fun m x y => br m (by omega) y
  rcases M'.glide W T sites wide (by omega) (by omega) (by omega) (by omega) with ⟨i,x,y,yg,wh⟩|⟨_,_,_,_,_,_,no,_⟩
  · exact .inl ⟨i,by omega,by omega,yg,fun i' x' y' => wh i' (by omega) y'⟩
  · exact (no trivial).elim

end
end Gacs.Paper.SteadyBirth
