module

public import Gacs.Paper.Frontier.HueFilm
public import Gacs.Paper.Frontier.HueKin

/-! §21.12. The switch dates of a finite window, in order, and the film of the two colors at these dates. The sign says from which side
the front is seen. -/

@[expose] public section

namespace Gacs.Paper.Frontier.HueFilm
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus Cradle.Splice
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- A finite set of dates in order. -/
theorem dates {F : Set Time} (fin : F.Finite) {a b : Time} (ab : a ≤ b) :
    ∃ (n : ℕ) (T : ℕ → Time), T 0 = a ∧ T n = b ∧ (∀ i < n, T i < T (i+1)) ∧ ∀ s ∈ F, a < s → s ≤ b → ∃ l ≤ n, T l = s := by
  suffices ∀ k : ℕ, ∀ a ≤ b, (F ∩ Set.Ioo a b).ncard ≤ k →
      ∃ (n : ℕ) (T : ℕ → Time), T 0 = a ∧ T n = b ∧ (∀ i < n, T i < T (i+1)) ∧ ∀ s ∈ F, a < s → s ≤ b → ∃ l ≤ n, T l = s from
    this _ a ab le_rfl
  intro k
  have last (a : Time) (ab : a ≤ b) (none : F ∩ Set.Ioo a b = ∅) :
      ∃ (n : ℕ) (T : ℕ → Time), T 0 = a ∧ T n = b ∧ (∀ i < n, T i < T (i+1)) ∧ ∀ s ∈ F, a < s → s ≤ b → ∃ l ≤ n, T l = s := by
    rcases ab.eq_or_lt with e|l
    · exact ⟨0,fun _ => a,rfl,e,fun i h => by omega,fun s _ as sb => absurd (as.trans_le sb) (by rw [e]; exact lt_irrefl _)⟩
    refine ⟨1,fun i => if i = 0 then a else b,by simp,by simp,fun i h => by obtain rfl : i = 0 := by omega
                                                                            simpa using l,fun s hs as sb => ⟨1,le_rfl,?_⟩⟩
    rcases sb.eq_or_lt with e|l'
    · simpa using e.symm
    exact absurd (show s ∈ F ∩ Set.Ioo a b from ⟨hs,as,l'⟩) (by rw [none]; simp)
  induction k with
  | zero =>
    intro a ab few
    exact last a ab ((Set.ncard_eq_zero (fin.inter_of_left _)).mp (Nat.le_zero.mp few))
  | succ k ih =>
    intro a ab few
    by_cases none : F ∩ Set.Ioo a b = ∅
    · exact last a ab none
    have fin' : (F ∩ Set.Ioo a b).Finite := fin.inter_of_left _
    obtain ⟨c,hc,least⟩ := fin'.exists_minimal (Set.nonempty_iff_ne_empty.mpr none)
    have small : (F ∩ Set.Ioo c b).ncard ≤ k := by
      have : F ∩ Set.Ioo c b ⊂ F ∩ Set.Ioo a b := by
        refine ⟨fun s hs => ⟨hs.1,hc.2.1.trans hs.2.1,hs.2.2⟩,fun all => ?_⟩
        exact (all hc).2.1.false
      have := Set.ncard_lt_ncard this fin'
      omega
    obtain ⟨n,T,h0,hn,lt,all⟩ := ih c hc.2.2.le small
    refine ⟨n+1,fun i => if i = 0 then a else T (i-1),by simp,by simpa using hn,fun i hi => ?_,fun s hs as sb => ?_⟩
    · rcases Nat.eq_zero_or_pos i with e|e
      · subst e; simpa [h0] using hc.2.1
      have := lt (i-1) (by omega)
      rw [show i-1+1 = i by omega] at this
      simpa [show i ≠ 0 by omega] using this
    rcases lt_or_ge c s with l|l
    · obtain ⟨l,ln,e⟩ := all s hs l sb
      exact ⟨l+1,by omega,by simpa using e⟩
    refine ⟨1,by omega,?_⟩
    have cs : c ≤ s := by
      rcases l.eq_or_lt with e|l'
      · exact e.ge
      exact least ⟨hs,as,l'.trans hc.2.2⟩ l
    simpa [h0] using le_antisymm cs l

variable {p : Design} {δ : ℝ} (r : Stage p δ)

/-- The dates T 0 to T n meet every switch of the window. -/
structure Reel (lo hi : ℤ) (n : ℕ) (T : ℕ → Time) : Prop where
  lt : ∀ i < n, T i < T (i+1)
  tick : ∀ x, lo ≤ x → x ≤ hi → ∀ w, switch r.h x w → T 0 < w → w ≤ T n → ∃ l ≤ n, T l = w

theorem reel_exists (lo hi : ℤ) {a b : Time} (ab : a ≤ b) : ∃ n T, T 0 = a ∧ T n = b ∧ Reel r lo hi n T := by
  let F := ⋃ y ∈ Set.Icc lo hi, {u | u ≤ b ∧ switch r.h y u}
  have fin : F.Finite := (Set.finite_Icc lo hi).biUnion fun y _ => r.ground.regular.finite y b
  obtain ⟨n,T,h0,hn,lt,all⟩ := dates fin ab
  refine ⟨n,T,h0,hn,lt,fun x l h w sw aw wb => ?_⟩
  rw [h0] at aw
  rw [hn] at wb
  exact all w (Set.mem_biUnion ⟨l,h⟩ ⟨wb,sw⟩) aw wb

variable {r} {lo hi : ℤ} {n : ℕ} {T : ℕ → Time} (L : Reel r lo hi n T)
include L

theorem Reel.mono {i l : ℕ} (il : i ≤ l) (ln : l ≤ n) : T i ≤ T l := by
  induction l, il using Nat.le_induction with
  | base => exact le_rfl
  | succ l il ih => exact (ih (by omega)).trans (L.lt l (by omega)).le

theorem Reel.strict {i l : ℕ} (il : i < l) (ln : l ≤ n) : T i < T l := (L.lt i (by omega)).trans_le (L.mono il ln)

theorem Reel.order {i l : ℕ} (hi : i ≤ n) (h : T i < T l) : i < l := by
  by_contra no
  exact (L.mono (not_lt.mp no) hi).not_gt h

omit L in
/-- The index of a date. -/
theorem reel_index {v : Time} (m : ℕ) (lo' : T m ≤ v) (k : ℕ) (mk : m ≤ k) (hi' : v < T k) (kn : k ≤ n) :
    ∃ l, m ≤ l ∧ l < k ∧ T l ≤ v ∧ v < T (l+1) := by
  induction k, mk using Nat.le_induction with
  | base => exact absurd hi' lo'.not_gt
  | succ k mk ih =>
    rcases lt_or_ge v (T k) with h|h
    · obtain ⟨l,a,b,c⟩ := ih h (by omega)
      exact ⟨l,a,by omega,c⟩
    exact ⟨k,mk,by omega,h,hi'⟩

theorem Reel.still {i : ℕ} (hin : i < n) {x : ℤ} (lx : lo ≤ x) (xh : x ≤ hi) {v : Time} (a : T i ≤ v) (b : v < T (i+1)) :
    r.h x v = r.h x (T i) := by
  by_contra diff
  obtain ⟨w,iw,wv,sw⟩ := Thirteen.change_between r.ground.regular.right a diff
  obtain ⟨l,ln,e⟩ := L.tick x lx xh w sw ((L.mono (Nat.zero_le _) hin.le).trans_lt iw) ((wv.trans b.le).trans (L.mono (by omega) le_rfl))
  subst e
  have h₁ := L.order hin.le iw
  have h₂ := L.order ln (wv.trans_lt b)
  omega

/-- A cell of the window at a date of the reel stood at the date before, or its parent stood at both. -/
theorem Reel.born (up : r.s.n ≠ 0) (late : r.M.P.upper ≤ T 0) {x : ℤ} {d : Bool} (lx : lo ≤ x-r.M.B) (xh : x+r.M.B ≤ hi) {i : ℕ} (hin : i < n)
    (guard : ∀ y, |y-x| ≤ (r.M.B:ℤ) → ∀ a ≤ T (i+1), Fourteen.guard r.M r.h y a true)
    (cover : r.present x (T (i+1)) → ¬Ten.isolatedBefore r.M.L r.M.B r.h x (T (i+1)))
    (here : Tinted r d x (T (i+1))) :
    Tinted r d x (T i) ∨ (¬r.present x (T i) ∧ Ten.birth r.M.L r.h x (T (i+1)) ∧
      ∃ y, (y = x-r.M.B ∨ y = x+r.M.B) ∧ Tinted r d y (T i) ∧ Tinted r d y (T (i+1))) := by
  have b0 : (0:ℤ) < r.M.B := by exact_mod_cast r.M.width
  have lt := L.lt i hin
  by_cases old : r.present x (T i)
  · left
    refine ⟨old,?_⟩
    rw [←here.2]
    refine (r.keep_hue up lt.le (fun u _ h => guard x (by simp [b0.le]) u h) fun u a b => ?_).symm
    rcases b.eq_or_lt with e|l
    · exact e ▸ here.1
    change r.M.L.present (r.h x u)
    rw [L.still hin (by omega) (by omega) a l]
    exact old
  right
  have born : Ten.birth r.M.L r.h x (T (i+1)) :=
    ⟨here.1,r.h x (T i),⟨T i,lt,fun q a b => L.still hin (by omega) (by omega) a.le b⟩,old⟩
  refine ⟨old,born,?_⟩
  obtain ⟨j,v,vu,stand⟩ := birth_parent r up (late.trans_lt ((L.mono (Nat.zero_le _) hin.le).trans_lt lt)) guard born (cover here.1)
  rw [here.2] at stand
  have near : Ten.shift x j r.M.B = x-r.M.B ∨ Ten.shift x j r.M.B = x+r.M.B := by cases j <;> simp [Ten.shift,sub_eq_add_neg]
  refine ⟨_,near,?_,stand _ ⟨vu.le,le_rfl⟩⟩
  generalize Ten.shift x j r.M.B = y at stand near
  have k := stand (max v (T i)) ⟨le_max_left _ _,(max_lt vu lt).le⟩
  unfold Tinted Stage.present at k ⊢
  rwa [L.still hin (by omega) (by omega) (le_max_right v (T i)) (max_lt vu lt)] at k

omit L in
theorem flip {σ : ℤ} (sign : σ = 1 ∨ σ = -1) (z : ℤ) : σ*(σ*z) = z := by rcases sign with rfl|rfl <;> ring

/-- The film of the reel, seen from the side σ. -/
def Reel.film {σ : ℤ} (sign : σ = 1 ∨ σ = -1) (up : r.s.n ≠ 0) (late : r.M.P.upper ≤ T 0) (M : Bool) (lo' hi' : ℤ)
    (win : ∀ z, lo' ≤ z → z ≤ hi' → lo ≤ σ*z-r.M.B ∧ σ*z+r.M.B ≤ hi)
    (guard : ∀ z, lo' ≤ z → z ≤ hi' → ∀ y, |y-σ*z| ≤ (r.M.B:ℤ) → ∀ a ≤ T n, Fourteen.guard r.M r.h y a true)
    (cover : ∀ z, lo' ≤ z → z ≤ hi' → ∀ w, T 0 < w → w ≤ T n → r.present (σ*z) w → ¬Ten.isolatedBefore r.M.L r.M.B r.h (σ*z) w) :
    Films (r.M.B:ℤ) n where
  bad i z := Tinted r (!M) (σ*z) (T i)
  good i z := Tinted r M (σ*z) (T i)
  lo := lo'
  hi := hi'
  pos := by exact_mod_cast r.M.width
  legal := by
    intro i _ x y hx hy lt
    have hx : r.present (σ*x) (T i) := hx.elim (·.1) (·.1)
    have hy : r.present (σ*y) (T i) := hy.elim (·.1) (·.1)
    have legal := r.ground.regular.legal (T i)
    rcases sign with rfl|rfl
    · have := legal _ _ hx hy (by linarith)
      change 1*x+(r.M.B:ℤ) ≤ 1*y at this
      linarith
    have := legal _ _ hy hx (by linarith)
    change -1*y+(r.M.B:ℤ) ≤ -1*x at this
    linarith
  one := by
    intro i _ x a b
    have := a.2.symm.trans b.2
    cases M <;> exact Bool.noConfusion this
  badBorn := by
    intro i hin x a b h
    rcases L.born up late (win x a b).1 (win x a b).2 hin (fun y hy c hc => guard x a b y hy c (hc.trans (L.mono hin le_rfl)))
      (cover x a b _ (L.strict (Nat.succ_pos i) hin) (L.mono hin le_rfl)) h with k|⟨_,_,y,near,k⟩
    · exact .inl k
    refine .inr ⟨σ*y,?_,by rw [flip sign]; exact k⟩
    rcases sign with rfl|rfl <;> omega
  goodBorn := by
    intro i hin x a b h
    rcases L.born up late (win x a b).1 (win x a b).2 hin (fun y hy c hc => guard x a b y hy c (hc.trans (L.mono hin le_rfl)))
      (cover x a b _ (L.strict (Nat.succ_pos i) hin) (L.mono hin le_rfl)) h with k|⟨_,_,y,near,k⟩
    · exact .inl k
    refine .inr ⟨σ*y,?_,by rw [flip sign]; exact k⟩
    rcases sign with rfl|rfl <;> omega

#print axioms reel_exists
#print axioms Reel.film
end
end Gacs.Paper.Frontier.HueFilm
