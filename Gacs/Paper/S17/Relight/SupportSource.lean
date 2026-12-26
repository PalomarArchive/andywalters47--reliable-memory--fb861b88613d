module

public import Gacs.Paper.S17.Relight.SupportStep

/-! §17.2. Every surviving exposed donor has an actual deep read before its turn. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}


namespace Support
variable {r : Rims j.s} {u : Time} {n : ℕ}


variable (h : Fixed j x r a b)

theorem pair_input {dir : Bool} (seen : supportsAt (Seventeen.neighborsAt j.A x t) dir) :
    j.contact x dir t := by
  obtain ⟨⟨adj,sib⟩,_⟩ := seen
  change (view j.A.M.L j.A.F j.A.M.B (atTime j.A.h t) x).adjacent dir at adj
  have eq := (location j.A.M.L j.A.F adj).2.2
  unfold Seventeen.neighborsAt basis at sib
  dsimp only at sib
  rw [eq] at sib
  exact sib

include h

/-- A physically missing target stays missing all the way back to
the initial observation because every prior member is retained. -/
theorem Fixed.exposed (f : funded j.s) (turn : k < r.length)
    (empty : missingAt j.A x r a k) (early : a ≤ t)
    (last : t ≤ rounds j.A a k) (stop : rounds j.A a k ≤ b)
    (live : member j.A (r.point j.A x k) t)
    (off : ¬purgeAt (Seventeen.neighborsAt j.A (r.point j.A x k) t)
      (j.A.F (j.A.h (r.point j.A x k) t)).depth) :
    delta < depthAt j.A (r.point j.A x k) t (!r.rightward) := by
  have reach := r.can_aim turn (atCell j.A ⟨r.point j.A x k,t⟩)
    (h.stay.aligned _ (r.on_grid turn) t early (last.trans stop) live) live
  have clear : ¬endCell r.rightward (j.A.F (j.A.h (r.point j.A x k) t)).toHead :=
    fun E => reach.2 (.inl ⟨live,E⟩)
  by_contra! shallow
  apply off
  refine ⟨r.rightward,⟨?_,?_,?_⟩,.inl shallow⟩
  · change (j.A.F (j.A.h (r.point j.A x k) t)).kind.live
    rw [show (j.A.F (j.A.h (r.point j.A x k) t)).kind = .member from live]
    trivial
  · intro supported
    have next := (r.motion turn).2.1.trans_le r.inside
    have later := h.peer f next ⟨early,last.trans stop⟩ (r.aimed j.A x turn) live clear
      (pair_input supported)
    exact empty _ le_rfl (earlier _ _ (Nat.le_succ _))
      (later.live _ ⟨early.trans last,stop⟩)
  change ¬protectedNow (j.A.F (j.A.h (r.point j.A x k) t)).toCell r.rightward
  simp [protectedNow,show (j.A.F (j.A.h (r.point j.A x k) t)).kind = .member from live,
    Kind.extension,clear]

/-- A positive turn number leaves room for a full Purge cycle
starting 100 dwells into the measured interval. The rear reading
survives all the way to the end of that turn. -/
theorem Fixed.source (f : funded j.s) (turn : k < r.length) (pos : 0 < k)
    (live : workingAt j.A x r a k) (empty : missingAt j.A x r a k)
    (early : rounds j.A a k ≤ t) (stop : t ≤ b) :
    ReadDepth j x r a b t k 0 := by
  obtain ⟨w,l,past,donor⟩ := live
  have bound := early.trans stop
  have run := h.run (r.on_grid turn) ⟨l,past.trans bound⟩ donor
  have wait : a+100*j.s.high+266*j.s.high ≤ rounds j.A a k := by
    refine le_trans ?_ (earlier j.A a (show 1 ≤ k from pos))
    rw [rounds,Nat.cast_one,one_mul,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have part := run.during (le_self_add : a ≤ a+100*j.s.high) le_self_add (wait.trans bound)
  obtain ⟨z,from₀,to₀,off⟩ := (actualPurge j).interrupt part.run le_rfl
  have now := to₀.trans wait
  have price : since j a 0 ≤ z := by
    refine le_trans ?_ from₀
    change a+41*j.s.high+(↑(21:ℕ):Time)*(2*j.s.high) ≤ _
    rw [← mul_assoc,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  unfold ReadDepth
  rw [show r.behind k 0 = r.addr k by simp [Rims.behind],Nat.sub_zero]
  exact ⟨run,z,⟨price,now.trans early⟩,
    h.exposed f turn empty (le_self_add.trans from₀) now bound
      (part.live z ⟨from₀,to₀⟩) off⟩

end Support
end Stage

end
end Gacs.Paper.Frontier
