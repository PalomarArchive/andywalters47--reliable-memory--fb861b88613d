module

public import Gacs.Paper.Gap15.InspectionDates

/-! G → F. Select an entire undamaged 120-pitch observation collar from the two candidates. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

variable {o : ℤ} {dir : Bool} {c : Time}

/-- Place even the adjacent switch guards in the actual tested box. -/
theorem inspection_site (addr : i < s.Q)
    (on : 25*|y-Nineteen.place s o i| ≤ (s.next.B:ℤ))
    (small : |z-y| ≤ 6*(s.B:ℤ)) : Nineteen.tested s o z := by
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have p : 0 ≤ (i:ℤ)*s.B := by positivity
  have q : (i:ℤ)*s.B ≤ (s.Q:ℤ)*s.B := by gcongr
  have room : (210:ℤ)*s.B ≤ (s.Q:ℤ)*s.B := by exact_mod_cast Nat.mul_le_mul_right s.B (stages s).1
  rw [Nineteen.place,abs_eq_max_neg,(limits s).1,Nat.cast_mul] at on
  rw [abs_le] at small
  unfold Nineteen.tested
  rw [add_mul,add_mul,mul_assoc,mul_assoc]
  omega

/-- If the diameter of the one island is at most fifteen pitches,
it cannot affect both guarded collars. No centering condition. -/
theorem separated_collars {m n : ℕ} {w : ℤ}
    (one : m ≤ 120) (_two : n ≤ 120)
    (first : |z-(Locus.ray s y dir).place m| ≤ 6*(s.B:ℤ))
    (second : |w-(Locus.ray s y dir).place (192+n)| ≤ 6*(s.B:ℤ)) :
    ¬Restore.near (12*(s.B:ℤ)) z w := by
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have low : (m:ℤ)*s.B ≤ 120*(s.B:ℤ) := by gcongr;omega
  have hi : (192:ℤ)*s.B ≤ ((192+n:ℕ):ℤ)*s.B := by gcongr; omega
  unfold Restore.near
  cases dir <;> simp only [Locus.ray,sign,Bool.false_eq_true,ite_false,ite_true,
    mul_one,mul_neg_one,neg_mul,abs_le] at first second <;> omega

/-- The only asymmetry between the two observations is the
stamp date and the choice of address. -/
theorem OneIsland.band {e : Overlap r h} (one : OneIsland e)
    (ready : 2*s.high ≤ a) (room : a+100000000000*s.high ≤ c)
    (first : c ≤ b) (span : b ≤ a+reachSpan s)
    (addr : i < s.Q) (row : cohort r h o b)
    (edge : Outer s o (Nineteen.place s o i) dir)
    (side : ∀ z t, Nineteen.tested s o z → t ≤ b+3*s.high →
      b < t+Gap15.attribSpan s → e.inBand z t)
    (clean : e.quietTime a c) : InspectionBand r h o i dir a c b := by
  have bound {x z t} (on : 25*|x-Nineteen.place s o i| ≤ (s.next.B:ℤ))
      (small : |z-x| ≤ 6*(s.B:ℤ)) (l : a < t+5*s.high) (r : t ≤ b+3*s.high) :=
    side z t (inspection_site addr on small) r (inspection_time span l)
  refine ⟨ready,room,first,span,addr,row,edge,?_,?_⟩
  · intro x on z small t l p
    exact clean z t (bound on small l (p.trans (add_le_add_left first _))) l p
  let Y := Locus.ray s (Nineteen.place s o i) dir
  have inRange {n : ℕ} (mn : n ≤ 312) :
      25*|Y.place n-Nineteen.place s o i| ≤ (s.next.B:ℤ) := by
    exact inspect (n:=n) (by have := reach_modulus s;omega) (ray_distance _ _ _ _).le
  by_cases left : ∀ k ≤ 120, Quiet s L h (Y.place k) a b
  · refine ⟨0,by decide,?_⟩
    simpa [Y] using left
  unfold Quiet at left
  push Not at left
  obtain ⟨m,hm,z,hz,t,be,en,bad⟩ := left
  have inside := bound (inRange (show m ≤ 312 by omega)) hz be en
  refine ⟨6,le_rfl,?_⟩
  intro n hn w hw v l k f
  have next := bound (inRange (show 192+n ≤ 312 by omega)) hw l k
  exact separated_collars hm hn hz hw (one.close _ _ _ _ inside bad next f).1

end
end Gacs.Paper.Frontier
