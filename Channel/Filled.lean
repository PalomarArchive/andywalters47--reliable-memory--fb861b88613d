module

public import Channel.Shifts
public import Cont.Calmleft

/-! §21.4. **A short gap between two standing bodies is filled at some time within two periods**, by the arm of one of them. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

/-- The right arm of e covers the pitches up to K. -/
def coversLeft {p : Design} {d : ℝ} (j : Stage p d) (e : ℤ) (K : ℕ) (q : Time) : Prop := ∀ k, k < K →
  j.M.L.present (j.h (rootAt j e+((k+1:ℕ):ℤ)*j.s.B) q) ∧
    siblings (j.data (rootAt j e+((k+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (rootAt j e+(k:ℤ)*j.s.B) q).core.val false

/-- The left arm of r covers the pitches up to K. -/
def coversRight {p : Design} {d : ℝ} (j : Stage p d) (r : ℤ) (K : ℕ) (q : Time) : Prop := ∀ k, k < K →
  j.M.L.present (j.h (r-((k+1:ℕ):ℤ)*j.s.B) q) ∧
    siblings (j.data (r-((k+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (r-(k:ℤ)*j.s.B) q).core.val true

/-- The time in which a gap is filled, at least. -/
def fillT {p : Design} {d : ℝ} (j : Stage p d) : Time := (100000000000*(j.s.Q*highN j.s):ℕ)

theorem clear_le {p : Design} {d : ℝ} {j : Stage p d} (F : funded j.s) : Ext.clearN j ≤ 4000000000000*(j.s.Q*highN j.s) :=
  clear_size F (Nat.mul_le_mul_right _ (stages j.s).1)

theorem pace_le {p : Design} {d : ℝ} (j : Stage p d) {K : ℕ} (h : K ≤ j.s.Q) (_ : 210 ≤ j.s.Q) :
    (K:Time)*pace j.M 1 ≤ ((1300000000*(j.s.Q*highN j.s):ℕ):Time) := by
  have e : pace j.M 1 = (((3*growDelay+1441)*highN j.s:ℕ):Time) := by
    have u : j.M.P.upper = j.s.high := rfl
    unfold pace
    rw [u]
    push_cast
    rw [high_cast]
    ring
  rw [e]
  have c : growDelay = 423150816 := by decide
  have : K*((3*growDelay+1441)*highN j.s) ≤ 1300000000*(j.s.Q*highN j.s) := by
    rw [c]
    calc _ ≤ j.s.Q*((3*423150816+1441)*highN j.s) := Nat.mul_le_mul_right _ h
      _ = (3*423150816+1441)*(j.s.Q*highN j.s) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  exact_mod_cast this

/-- From the end of a march to the end of the growth window. -/
theorem fill_time {p : Design} {d : ℝ} (j : Stage p d) (wide : 160000000000000000 ≤ j.s.Q) {K a n : ℕ} {c v t : Time} (KQ : K+1 ≤ j.s.Q)
    (vc : v ≤ c+j.s.high) (tv : t ≤ v+((K+1:ℕ):Time)*pace j.M 1) (long : c+(growN j:Time)*j.s.high < date a (n+1)) :
    t+fillT j ≤ date a n := by
  have P := pace_le j KQ (by omega)
  have H := highN_pos j
  have hX : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have e1 : (growN j:Time)*j.s.high = ((300000000000*(j.s.Q*highN j.s):ℕ):Time) := by
    unfold growN; push_cast; rw [high_cast]; ring
  have e2 : date a (n+1) = date a n+1 := by rw [date_add]; simp
  have e3 : t ≤ c+((highN j.s+1300000000*(j.s.Q*highN j.s):ℕ):Time) := by
    calc t ≤ v+((K+1:ℕ):Time)*pace j.M 1 := tv
      _ ≤ (c+j.s.high)+((1300000000*(j.s.Q*highN j.s):ℕ):Time) := add_le_add vc P
      _ = _ := by push_cast; rw [high_cast]; ring
  rw [e1,e2] at long
  have e4 : highN j.s+1300000000*(j.s.Q*highN j.s)+100000000000*(j.s.Q*highN j.s)+1 ≤ 300000000000*(j.s.Q*highN j.s) := by omega
  have e5 : ((highN j.s+1300000000*(j.s.Q*highN j.s)+100000000000*(j.s.Q*highN j.s)+1:ℕ):Time) ≤ ((300000000000*(j.s.Q*highN j.s):ℕ):Time) := by
    exact_mod_cast e4
  have e6 : t+fillT j+1 ≤ date a n+1 := by
    calc t+fillT j+1 ≤ c+((highN j.s+1300000000*(j.s.Q*highN j.s):ℕ):Time)+fillT j+1 := by gcongr
      _ = c+((highN j.s+1300000000*(j.s.Q*highN j.s)+100000000000*(j.s.Q*highN j.s)+1:ℕ):Time) := by unfold fillT; push_cast; ring
      _ ≤ c+((300000000000*(j.s.Q*highN j.s):ℕ):Time) := by gcongr
      _ ≤ _ := long.le
  exact le_of_add_le_add_right e6

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e r : ℤ} {a N K m m' i q s n₁ F w₀ : ℕ} {lo lo' : Time}

/-- The flags and the colour of a stretch with a flagged date. -/
theorem gap_flags_of (S : Stretch j r (date a m') (date a i) (j.s.Q/2)) (F : funded j.s) {D : Bool} (mq : m' ≤ q) (qi : q ≤ i) (f : ripeFlag j r a D q) :
    ∀ t ∈ Set.Icc (date a m') (date a i), ∀ k < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s r k) t →
      (j.cell (j.h (Nineteen.place j.s r k) t)).2.core.val.growing D = true := by
  obtain ⟨eQ,_,en⟩ := end_on j.s D
  refine common_flags j S (k := D) (t₀ := date a q) ⟨date_le.mpr mq,date_le.mpr qi⟩ eQ ?_ ?_
  · change j.s.process < heightAt j r (endIx j.s D) (date a q)
    rw [end_height]
    exact (le_self_add.trans F.fit.1).trans_lt f.1
  · have : Nineteen.place j.s r (endIx j.s D) = pt j r (endAddr j.s D) := by rw [pt_place,en]
    rw [this]
    exact f.2.2

/-- **Case A.** The row e carries the growth flag at q. -/
theorem fill_a (L : Law j.s j.M) (cell : L.cell = j.cell) (G : Gap j e r a N) (E : Upstand j e lo a w₀ N) (R : Upstand j r lo' a w₀ N)
    (inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r) (full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B) (KQ : K+1 ≤ j.s.Q)
    (h : w₀+2819*highN j.s ≤ m') (late : j.s.Q*(266*highN j.s) ≤ m') (y : young j e a m') (last : ∀ i', i' ≤ q → young j e a i' → i' ≤ m')
    (mq : m' ≤ q) (qi : q ≤ i) (iN : i ≤ N) (S : Stretch j e (date a m') (date a i) (j.s.Q/2)) (f : ripeFlag j e a true q) :
    ∃ t u, date a m' ≤ t ∧ t+fillT j ≤ u ∧ u ≤ date a N ∧ ∀ q, t ≤ q → q ≤ u → coversLeft j e K q := by
  have H := highN_pos j
  have wide := E.wide
  have hX : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have bare := bare_le E.C.fund wide
  have cl := clear_le E.C.fund
  have wu : warmup j = 50*highN j.s := rfl
  have far := E.flag_far h y mq (by omega) f
  obtain ⟨r₀,hr⟩ : ∃ r₀, r₀ = m'+2818*highN j.s := ⟨_,rfl⟩
  obtain ⟨n₀,hn⟩ : ∃ n₀, r₀+n₀ = i := ⟨i-r₀,by omega⟩
  have sh (i : ℕ) : date (a+r₀) i = date a (r₀+i) := SteadyBirth.date_shift ..
  obtain ⟨n,c,v,t,nN,mc,cv,vc,vt,tv,tn,long,_,_,cover⟩ := gap_left_fill (a := a+r₀) (N := n₀) (K := K)
    (m₀ := 3000000000000000*(j.s.Q*highN j.s)) L cell S rfl (gap_flags_of S E.C.fund mq qi f) (dyed_of S)
    (G.part (by omega) (by omega)) (armSites.part E.A (by omega))
    (by rw [sh,Nat.add_zero,hr,date_add]; push_cast; rw [high_cast]) (by rw [sh,hn]) (by rw [sh]; exact date_lt.mpr (by omega))
    E.K inside (by omega) (by omega) (by omega)
    (fun t l u => E.before_flag h late y last (M := r₀+(3000000000000000*(j.s.Q*highN j.s)+6*highN j.s+2)) (by omega) (by omega) l
      (by rwa [sh] at u))
    (fun y y0 y1 q l u on => by
      rw [sh] at l u
      exact (G.east_quiet R L cell full (m := r₀) (n := i) (by omega) iN y0 y1 inside
        ((date_le.mpr (by omega)).trans l) (u.trans (date_le.mpr (by omega))) on).1)
  refine ⟨t,date (a+r₀) n,?_,fill_time j wide KQ vc tv long,?_,fun q l u k kK => ?_⟩
  · refine le_trans ?_ (mc.le.trans (cv.le.trans vt))
    rw [sh]; exact date_le.mpr (by omega)
  · rw [sh]; exact date_le.mpr (by omega)
  · obtain ⟨x,_,z⟩ := cover q l u k kK
    exact ⟨x,z⟩

/-- **Case B.** The row r carries the growth flag at q; the row e was bald at n₁, long before, and has no growth flag from there to the end. -/
theorem fill_b (L : Law j.s j.M) (cell : L.cell = j.cell) (G : Gap j e r a N) (E : Upstand j e lo a w₀ N) (R : Upstand j r lo' a w₀ N)
    (inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r) (full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B) (KQ : K+1 ≤ j.s.Q)
    (h : w₀+2819*highN j.s ≤ m') (late : j.s.Q*(266*highN j.s) ≤ m') (y : young j r a m') (last : ∀ i', i' ≤ q → young j r a i' → i' ≤ m')
    (mq : m' ≤ q) (qi : q ≤ i) (iN : i ≤ N) (S : Stretch j r (date a m') (date a i) (j.s.Q/2)) (f : ripeFlag j r a false q)
    (_ : w₀ ≤ n₁) (h₁' : highN j.s ≤ n₁) (none : ∀ c, ¬Ext.onAt j (endOf j e true) true a c n₁)
    (nq : n₁+3000000000000000*(j.s.Q*highN j.s) ≤ q) (un : ∀ q, n₁ ≤ q → q ≤ i → ¬ripeFlag j e a true q) :
    ∃ t u, date a m' ≤ t ∧ t+fillT j ≤ u ∧ u ≤ date a N ∧ ∀ q, t ≤ q → q ≤ u → coversRight j r K q := by
  have H := highN_pos j
  have wide := E.wide
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have hX : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have bare := bare_le E.C.fund wide
  have cl := clear_le E.C.fund
  have wu : warmup j = 50*highN j.s := rfl
  have far := R.flag_far h y mq (by omega) f
  obtain ⟨r₀,hr⟩ : ∃ r₀, r₀ = m'+2818*highN j.s := ⟨_,rfl⟩
  obtain ⟨n₀,hn⟩ : ∃ n₀, r₀+n₀ = i := ⟨i-r₀,by omega⟩
  obtain ⟨m₀,g1,g2,g3⟩ : ∃ m₀, 2900000000000000*(j.s.Q*highN j.s) ≤ m₀ ∧ n₁+2900000000000000*(j.s.Q*highN j.s) ≤ r₀+m₀ ∧
      r₀+m₀+3000000000000*(j.s.Q*highN j.s) ≤ q := by
    rcases le_total r₀ n₁ with c|c
    · exact ⟨n₁-r₀+2900000000000000*(j.s.Q*highN j.s),by omega,by omega,by omega⟩
    · exact ⟨2900000000000000*(j.s.Q*highN j.s),by omega,by omega,by omega⟩
  have sh (i : ℕ) : date (a+r₀) i = date a (r₀+i) := SteadyBirth.date_shift ..
  obtain ⟨n,c,v,t,nN,mc,cv,vc,vt,tv,tn,long,_,_,cover⟩ := gap_right_fill (a := a+r₀) (N := n₀) (K := K)
    (m₀ := m₀) L cell S rfl (gap_flags_of S E.C.fund mq qi f) (dyed_of S)
    (G.part (by omega) (by omega)) (armSites.part R.A (by omega)) (armSites.part E.A (by omega))
    (fun x rx v h h' => E.dry x rx v h (h'.trans (by rw [sh]; exact date_le.mpr (by omega))))
    (E.l.trans_le (by rw [sh]; exact date_le.mpr (by omega)))
    (by rw [sh,Nat.add_zero,hr,date_add]; push_cast; rw [high_cast]) (by rw [sh,hn]) (by rw [sh]; exact date_lt.mpr (by omega))
    E.K inside (by omega) (by omega) (by omega)
    (fun t l u => R.before_flag h late y last (M := r₀+(m₀+6*highN j.s+2)) (by omega) (by omega) l (by rwa [sh] at u))
    (fun y y0 y1 i' l u gr => by
      rw [sh] at gr
      obtain ⟨c,sp,on'⟩ := G.on_left y0 y1 (i := r₀+i') (by omega) (by omega) (.inr gr)
      exact E.no_growth_flag (n₀ := n₁) (s := n₁) le_rfl h₁' none (by omega) (by omega) (fun q' z z' => un q' z (by omega)) c on'
        (by rw [sp]; exact gr))
    (fun y y0 y1 q l u on => by
      rw [sh] at l u
      obtain ⟨x,x'⟩ := G.west_quiet E L cell full (m := r₀+m₀) (n := i) (by omega) iN inside y0 y1 l (u.trans (date_le.mpr (by omega))) on
      refine ⟨x,fun g => ?_⟩
      obtain ⟨q',z,z',_,f'⟩ := x' g
      exact un q' (by omega) z' f')
  refine ⟨t,date (a+r₀) n,?_,fill_time j wide KQ vc tv long,?_,fun q l u k kK => ?_⟩
  · refine le_trans ?_ (mc.le.trans (cv.le.trans vt))
    rw [sh]; exact date_le.mpr (by omega)
  · rw [sh]; exact date_le.mpr (by omega)
  · obtain ⟨x,_,z⟩ := cover q l u k kK
    exact ⟨x,z⟩

end
end Gacs.Paper.SteadyBirth
