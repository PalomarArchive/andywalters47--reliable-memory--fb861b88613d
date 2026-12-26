module

public import Gacs.Paper.S17.Launch

/-! Lemma 14.7 in 17.2. A competing vacancy request needs
an uninterrupted clock on its last body. Separate time after a
hard lock from the time spent testing a fresh request. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S} {x : ℤ}
    {a t : Time} {j : Bool}

def cooldown (p : Issuer s M) (z : S) (j : Bool) :=
  if (p.req z j).on then 0 else (p.req z j).wait.val

def locked (p : Issuer s M) (h : History ℤ S) (x : ℤ) (a : Time) (j : Bool) :=
  ¬M.L.present (h x a) ∨ (switch h x a ∧ hard (p.req (h x a) j) = rearmDebt)

variable {p : Issuer s M}

/-- On an uninterrupted occupied stretch starting at a switch,
a countdown whose loss is at most one per transition cannot be
paid faster than one unit per lower dwell. The transition test
uses the actual read, so it also applies to a sighting-dependent lock. -/
theorem debt_bound (q : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (d : ∀ b, a < b → b ≤ t → guard M h x b true)
    (l : a ≤ t) (i : switch h x a)
    (e : ∀ b, a ≤ b → b ≤ t → M.L.present (h x b))
    (D₀ : S → ℕ)
    (pay : ∀ b, a < b → b ≤ t → switch h x b → ∀ u, a < u → u < b →
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) x) (h x b) →
      D₀ (h x u) ≤ D₀ (h x b)+1) :
    a+(D₀ (h x a):Time)*M.P.lower ≤ t+(D₀ (h x t):Time)*M.P.lower := by
  let C := fun b => b+(D₀ (h x b):Time)*M.P.lower
  let A := {b | a ≤ b ∧ b ≤ t ∧ switch h x b ∧ C b < C a}
  have F : A.Finite := (f x t).subset fun _ b => ⟨b.2.1,b.2.2.1⟩
  by_contra! y
  obtain ⟨v,vt,sw,eq,hi⟩ := latest r f x t
  have Z : F.toFinset.Nonempty := by
    refine ⟨v,F.mem_toFinset.mpr ⟨hi _ l i,vt,sw,?_⟩⟩
    rw [eq] at y
    exact (add_le_add_left vt _).trans_lt y
  let b := F.toFinset.min' Z
  have y₀ : b ∈ A := F.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨ab,bt,w,early⟩ := y₀
  have ab' : a < b := lt_of_le_of_ne ab (fun E => early.ne (congrArg C E.symm))
  obtain ⟨u,k,ub,latest'⟩ := prior f (zero_le.trans_lt ab') w
  have au := latest' _ ab' i
  have old := e _ au (ub.1.le.trans bt)
  have lo := lower q k ub old (own_guard _ (d b ab' bt))
  obtain ⟨v',uv,vb,_,vw,pr⟩ := observation q r f k ub old (d b ab' bt)
  have pos := M.P.pos
  have lt := (lt_add_of_pos_right _ (by positivity : 0 < M.P.lower/4)).trans_le vb
  have dec₀ := pay _ ab' bt w _ (au.trans_lt uv) lt pr
  rw [vw] at dec₀
  have dec : C u ≤ C b := by
    calc
      _ ≤ u+((D₀ (h x b):Time)+1)*M.P.lower :=
        add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast dec₀) zero_le) _
      _ = u+M.P.lower+(D₀ (h x b):Time)*M.P.lower := by ring
      _ ≤ _ := add_le_add_left lo _
  exact ub.1.not_ge (Finset.min'_le _ _ (F.mem_toFinset.mpr
    ⟨au,ub.1.le.trans bt,k,dec.trans_lt early⟩))

/-- An armed request strictly before the retry deadline rules
out any hard lock since the beginning of its present life. -/
theorem paid_lock (p : Issuer s M) (j : Bool) (r : IntervalChecks M h x a t)
    (l : a ≤ t) (i : switch h x a) (e : (p.fields (h x t)).creating j = true)
    (delay : t < a+603*M.P.lower) : hard (p.req (h x a) j) ≠ 603 := by
  intro h₀
  have f := debt_bound r.passed r.regular r.finite (fun _ k y => r.checks _ k.le y) l i
    r.occupied (fun o => hard (p.req o j)) (by
      intro b k y _ u g d o
      have act := p.action _ _ _ (r.occupied _ g.le (d.le.trans y)) (r.occupied _ k.le y) o j
      change hard (p.req (h x u) j) ≤ hard (p.req (h x b) j)+1
      rw [act]
      exact (guarded_bounds _ _ _ _).1)
  rw [p.agrees] at e
  have f₀ : hard (p.req (h x t) j) = 0 := by simp [hard,e]
  exact delay.not_ge (by simpa [f₀,h₀] using f)

/-- A fresh timer has exactly seven testing credits, and has
to pay at least sixteen dwells before a request can issue. -/
theorem born_debt (p : Issuer s M) (j : Bool) (r : IntervalChecks M h x a t)
    (l : a ≤ t) (i : switch h x a) (e : (p.fields (h x t)).creating j = true)
    (c : cooldown p (h x a) j = creatingDelay) :
    testing (p.req (h x a) j) = 7 ∧ a+16*M.P.lower ≤ t := by
  have f := debt_bound r.passed r.regular r.finite (fun _ k y => r.checks _ k.le y) l i
    r.occupied (fun o => quick (p.req o j)) (by
      intro b k y _ u g d o
      have act := p.action _ _ _ (r.occupied _ g.le (d.le.trans y)) (r.occupied _ k.le y) o j
      change quick (p.req (h x u) j) ≤ quick (p.req (h x b) j)+1
      rw [act]
      exact (guarded_bounds _ _ _ _).2.1)
  rw [p.agrees] at e
  have f₀ : quick (p.req (h x t) j) = 0 := by simp [quick,e]
  have u : testing (p.req (h x a) j) = 7 ∧ quick (p.req (h x a) j) = 16 := by
    unfold cooldown creatingDelay at c
    split at c
    · contradiction
    rename_i n
    simp [testing,quick,rearmDebt,n,c]
  exact ⟨u.1,by simpa [f₀,u.2] using f⟩

/-- A sustained issuer too early to have paid a hard lock
must have seen no facing cell on any tested read through four
upper periods after birth. -/
theorem blind (p : Issuer s M) (j : Bool) (r : IntervalChecks M h x a t)
    (i : switch h x a) (e : (p.fields (h x t)).creating j = true)
    (delay : t < a+603*M.P.lower) (k : 2*M.P.upper ≤ 3*M.P.lower)
    (start : testing (p.req (h x a) j) = 7)
    {u v : Time} (au : a ≤ u) (uv : u < v) (vt : v ≤ t) (b : v ≤ a+4*M.P.upper)
    (y : Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) x) (h x v)) :
    ((view M.L p.fields M.B (atTime h u) x).side j).kind = .vac := by
  have ut := uv.le.trans vt
  have n : ∀ w, a ≤ w → w ≤ t → hard (p.req (h x w) j) ≠ 603 := by
    intro w aw wt
    obtain ⟨s',sw,sb,eq,last⟩ := latest r.regular r.finite x w
    have g := last a aw i
    rw [eq]
    exact paid_lock p j ⟨r.passed,r.regular,r.finite,
      fun _ o => r.occupied _ (g.trans o),fun _ o => r.checks _ (g.trans o)⟩
      (sw.trans wt) sb e (delay.trans_le (add_le_add_left g _))
  have f := debt_bound r.passed r.regular r.finite
    (fun _ l q => r.checks _ l.le (q.trans ut)) au i
    (fun _ l q => r.occupied _ l (q.trans ut)) (fun o => testing (p.req o j)) (by
      intro w l q _ d z m o
      by_cases pos : 0 < testing (p.req (h x d) j)
      · have wt := q.trans ut
        have act := p.action _ _ _ (r.occupied _ z.le (m.le.trans wt)) (r.occupied _ l.le wt) o j
        have h₁ := n w l.le wt
        rw [act] at h₁
        change testing (p.req (h x d) j) ≤ testing (p.req (h x w) j)+1
        rw [act]
        exact ((guarded_inspect _ _ _ _ pos).resolve_left h₁).2
      exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _))
  have pos : 0 < testing (p.req (h x u) j) := by
    by_contra! h₀
    simp only [start,Nat.cast_ofNat,Nat.eq_zero_of_le_zero h₀,Nat.cast_zero,zero_mul,add_zero] at f
    have ll : 4*M.P.upper ≤ 6*M.P.lower := by
      calc
        _ = 2*(2*M.P.upper) := by ring
        _ ≤ 2*(3*M.P.lower) := mul_le_mul_of_nonneg_left k zero_le
        _ = _ := by ring
    exact (uv.trans_le b).not_ge ((add_le_add_right (ll.trans
      (mul_le_mul_of_nonneg_right (show (6:Time) ≤ 7 by norm_num) zero_le)) _).trans f)
  have act := p.action _ _ _ (r.occupied _ au ut) (r.occupied _ (au.trans uv.le) vt) y j
  have l₀ := n v (au.trans uv.le) vt
  rw [act] at l₀
  have occ := ((guarded_inspect _ _ _ _ pos).resolve_left l₀).1
  simpa using occ

end
end Gacs.Paper.Seventeen
