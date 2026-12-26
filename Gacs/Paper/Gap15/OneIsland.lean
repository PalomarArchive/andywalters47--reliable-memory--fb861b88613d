module

public import Gacs.Paper.S17.ProtectedExchange

/-! G → F. A guarded overlap has a single lower island across both observation windows whenever the direct test contains an error. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

/-- The joint space-time band on the two sides of the same
displaced observation. These are actual lower error letters. -/
def Overlap.inBand (e : Overlap r h) (z : ℤ) (v : Time) :=
  (Nineteen.tested s e.left z ∧ v ≤ e.old+3*s.high ∧ e.old < v+Gap15.attribSpan s) ∨
  (Nineteen.tested s e.other z ∧ v ≤ e.later+3*s.high ∧ e.later < v+Gap15.attribSpan s)

structure OneIsland (e : Overlap r h) : Prop where
  close : ∀ w u z v, e.inBand w u → h w u ∈ L.L.bad → e.inBand z v → h z v ∈ L.L.bad →
    Restore.near (12*(s.B:ℤ)) w z ∧ Ten.within (15*(s.high:ℝ)) (-(u:ℝ)) (-(v:ℝ))

/-- The lower error in the watched core is removed by the
upper marking rule. Every other error in the two relevant
bands is linked to that same error, hence in its island.
This does not assume that the enclosure is centered on it. -/
theorem Overlap.one_island (e : Overlap r h) (funds : Gap15.funded s)
    (core : e.directCore x a)
    (hit : ¬Ten.clear L.L s.next.B s.next.high h x a false) : OneIsland e := by
  obtain ⟨side,clear,beg,late⟩ := core
  have pairs : |e.left-x| < (s.next.B:ℤ) ∧ |e.other-x| < (s.next.B:ℤ) := by
    have d := (limits s.next).2.1
    rcases side with rfl|rfl
    · exact ⟨by simpa using d,e.distance⟩
    exact ⟨by rw [abs_sub_comm];exact e.distance,by simpa using d⟩
  unfold Ten.clear at hit
  push Not at hit
  obtain ⟨u,at₀,w,on,bad⟩ := hit
  have cut : ¬Nineteen.marked s L h w u :=
    fun p => clear u at₀ ⟨w,on,(marked_iff r h w u).mpr p⟩
  have own : Ten.point w u ∈ Ten.damage L.L.bad h := (Ten.damage_iff ..).mpr bad
  obtain ⟨I,island,base⟩ := Ten.removed_island own cut
  have inI (z : ℤ) (v : Time) (inside : e.inBand z v) (m : h z v ∈ L.L.bad) :
      Ten.point z v ∈ I := by
    have together : Restore.near (Ten.grip (s.next.B:ℤ)) w z ∧ Ten.active s.next.high a v := by
      rcases inside with ⟨q,l,o⟩|⟨q,l,o⟩
      · exact ⟨common_space on pairs.1 q,
          history_inside funds beg late e.recent (e.order.le.trans e.before) l o⟩
      exact ⟨common_space on pairs.2 q,history_inside funds beg late
        (e.recent.trans (add_lt_add_left e.order _)) e.before l o⟩
    refine (Ten.far_iff ..).mp island.2.2 _ base _
      ((Ten.damage_iff ..).mpr m) ⟨together.1,?_⟩
    have d := common_time at₀ together.2
    change Ten.within (5*(Eleven.upper s.plan.R (s.n + 1) : ℝ)) (-(u:ℝ)) (-(v:ℝ))
    change Ten.within (5*((Eleven.upper s.plan.R (s.n + 1) : Time):ℝ)) (-(u:ℝ)) (-(v:ℝ)) at d
    rwa [NNReal.coe_natCast] at d
  constructor
  intro z v z' v' f m g n
  have q := Ten.close_bounds (Ten.island_close island (inI z v f m) (inI z' v' g n))
  refine ⟨Ten.island_span island (inI z v f m) (inI z' v' g n),?_⟩
  unfold Level.high
  rw [NNReal.coe_natCast]
  exact q.2

end
end Gacs.Paper.Frontier
