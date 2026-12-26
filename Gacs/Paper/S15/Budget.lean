module

public import Gacs.Paper.S15.Duration

/-! Effect of 15.5 on 15.8(b). The cost
bound is separate from the question whether
the trace-back choice can always be made. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event} {a n : ℕ} {x : ℤ}

/-- On the marked first grid the printed
bound follows without a separate test for
dwell duration. -/
theorem half_grid (g : Grid A) (u : TraceBudget A p ps q) :
    p.t + ((ps.length-(delta+1):ℕ):Time)*(1/2) ≤ q.t := by
  have d := half_time A u (weaken u.1 (fun i j _ => grid_charge A g i j))
  simpa only [g.period,Ten.one] using d

/-- At a simulated level it is enough
to pass the actual deterministic tests on
the old history and have the occupied
lower endpoints and clear direct windows
for the long vertical links. -/
theorem half_upper (m : passed A.M A.h) (u : TraceBudget A p ps q)
    (b : Chain (dwellTest A) p ps q) :
    p.t+((ps.length-(delta+1):ℕ):Time)*(A.M.P.lower/2) ≤ q.t :=
  half_time A u (weaken b (fun _ _ k => test_charge A m k))

/-- The skirting trace constructed here
costs at most Δ exceptions. Hence the
additional allowance of one is available
for the use in 15.8(b) and p.154. -/
theorem skirt_budget (h : skirts A x a n) :
    ∃ m ≥ a, ∃ i ps, stops A a i m ∧
      TraceBudget A (tick i m) ps (tick x n) ∧
      missed A (tick i m) ps ≤ delta ∧
      ps.length + m ≤ n + delta := by
  obtain ⟨m,l,b,i,y,z,ls,hs,us,t,d,c,w,r,v,e⟩ := assembled A h
  have k : missed A (tick i m) (ls++hs++us) ≤ delta := by
    rw [List.append_assoc,joined_missed A c,joined_missed A w,
      missed_slow A c,missed_slow A r,zero_add,add_zero]
    exact (missed_size A _ _).trans v
  exact ⟨m,l,i,_,t,⟨d,by omega⟩,k,by omega⟩

end
end Gacs.Paper.Fifteen
