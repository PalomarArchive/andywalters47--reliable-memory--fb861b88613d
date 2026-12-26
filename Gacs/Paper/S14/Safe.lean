module

public import Gacs.Paper.S14.Lifetime

/-! Integrate service between real dates, using
direct local rectangles only, as needed for 14.6.
An initial partial dwell might have arbitrarily
little time left. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)

variable {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x : ℤ} {a u v t : Time}

/-- A value persists until the next switch. -/
theorem throughout (r : rightConstant h) (g : Seven.nextSwitch h x u v)
    (z : u ≤ a) (k : a < v) : h x a = h x u := by
  by_contra l
  obtain ⟨w,p,j,b⟩ := change_between r z l
  exact (j.trans_lt k).not_ge (g.2.2 w p b)

/-- A successful legal test and its preceding switch
give a legal move from exactly the preceding letter. -/
theorem prior_legal (r : rightConstant h) (g : Seven.nextSwitch h x u v)
    (k : Ten.validStep M.L M.Tr h x v) :
    Ten.allowed M.L M.Tr (h x u) (h x v) := by
  obtain ⟨z,⟨w,l,o⟩,m⟩ := k
  obtain ⟨d,p,e⟩ := exists_between (max_lt g.1 l)
  rw [← throughout r g ((le_max_left _ _).trans p.le) e,o d ((le_max_right _ _).trans_lt p) e]
  exact m

variable {s : Level} {d : ℕ} (F : S → Actor s) (c : S → Counter d)
    (p : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (live : ∀ z, (F z).kind.live → M.L.present z)
    (rule : deathCalls F c M) (pos : 0 < d)
    (g : ∀ b, a < b → b ≤ t → switch h x b → armGuard M h x b)
    (start : d < remaining F c (h x a))

include p r f live rule pos g start

/-- A cell seen live and unannounced at a stays
live through any interval of length at most d lower
periods, under the actual test support and the single
death timer hypothesis. -/
theorem safe (l : a ≤ t) (k : t ≤ a+d*M.P.lower) : (F (h x t)).kind.live := by
  let E := {z | a < z ∧ z ≤ t ∧ switch h x z ∧
      z+(remaining F c (h x z):Time)*M.P.lower ≤ a+d*M.P.lower}
  have finite : E.Finite := (f x t).subset fun _ m => ⟨m.2.1,m.2.2.1⟩
  have seed : (F (h x a)).kind.live := alive_of_pos _ _ (pos.trans start)
  by_contra bad
  have ne : finite.toFinset.Nonempty := by
    obtain ⟨z,b,i,e,last⟩ := latest r f x t
    have z' : a < z := by
      by_contra! d'
      obtain ⟨y,m,n,o⟩ := change_between r l (fun d => bad (d.symm ▸ seed))
      exact m.not_ge ((last _ n o).trans d')
    have zero : remaining F c (h x z) = 0 := by
      rw [← e]; simp [remaining,status,bad,rest]
    exact ⟨z,finite.mem_toFinset.mpr
      ⟨z',b,i,by simpa [zero] using b.trans k⟩⟩
  let z := finite.toFinset.min' ne
  obtain ⟨az,zt,sz,pay⟩ := finite.mem_toFinset.mp (Finset.min'_mem _ ne)
  change a < z at az
  obtain ⟨w,sw,n,_⟩ := prior f (zero_le.trans_lt az) sz
  have g' := g _ az zt sz
  by_cases y : w ≤ a
  · rw [throughout r n y az] at start
    have occ := alive_of_pos _ _ (pos.trans start)
    have h' := prior_legal (M := M) r n (permitted p r f sw n (live _ occ) g')
    have c' := costs F c pos rule h' occ
    have q' : d ≤ remaining F c (h x z) := by omega
    exact pay.not_gt (add_lt_add_of_lt_of_le az
      (mul_le_mul_of_nonneg_right (by exact_mod_cast q') zero_le))
  have o : a+d*M.P.lower < w+(remaining F c (h x w):Time)*M.P.lower := by
    apply lt_of_not_ge
    intro he
    exact n.1.not_ge (Finset.min'_le _ _ (finite.mem_toFinset.mpr
      ⟨lt_of_not_ge y,n.1.le.trans zt,sw,he⟩))
  have occ : (F (h x w)).kind.live := by
    apply alive_of_pos F c
    by_contra! le
    have z0 := Nat.eq_zero_of_le_zero le
    simp only [z0,Nat.cast_zero,zero_mul,add_zero] at o
    exact o.not_ge (n.1.le.trans (zt.trans k))
  have a' := live _ occ
  have h' := prior_legal (M := M) r n (permitted p r f sw n a' g')
  have cost : (remaining F c (h x w):Time) ≤ (remaining F c (h x z):Time) + 1 := by
    exact_mod_cast costs F c pos rule h' occ
  have q := mul_le_mul_of_nonneg_right cost (show 0 ≤ M.P.lower from zero_le)
  rw [add_mul,one_mul] at q
  have b := lower p sw n a' (arm_direct _ g')
  exact pay.not_gt (o.trans_le (by
    rw [add_comm _ M.P.lower] at q
    exact (add_le_add_right q _).trans (by rw [← add_assoc]; exact add_le_add_left b _)))

end
end Gacs.Paper.Fourteen
