module

public import Race.WholeRun

/-! §§14.4, 14.16. When the cells ahead of a run are weaker. `Frail` is a condition on one
record: empty ground, a germ away from its count with fewer digits than the taker, or with as many and its
bit down, or any germ with two digits less. If the cell ahead and every cell just behind it are frail
and carry only germ orders, the step of a run is not stopped by them. -/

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
variable {s : Level} {p : Design} {δ : ℝ} {j : Stage p δ} {x y z w : ℤ} {a b t u v : Time}
  {r : Bool} {L m : ℕ}

/-- A record that loses to a taker of size L whose bit is up. -/
def Frail (d : D s) (L : ℕ) : Prop :=
  d.kind = .latent ∨ d.kind = .germ ∧ (dwarf L d.sprout ∨ offCount d.sprout ∧
    (sizeRank d.sprout.size.val < sizeRank L ∨
      (sizeRank d.sprout.size.val ≤ sizeRank L ∧ d.sprout.dominant = false)))

theorem Frail.mild {d : D s} (h : Frail d L) : mild d.kind := h.elim .inr fun h => .inl h.1

theorem Frail.lower {d : D s} (h : Frail d L) (e : Sprout s) : lower r L d.sprout e := by
  rcases h with h|h
  · left
    change d.kind.strength < _
    rw [h]; decide
  · exact .inr h

/-- A germ or an empty cell posts only a germ order or none. -/
theorem quietPost {i : Input (Control.S s)} {d : D s} (step : Follows i d) (old : mild i.center.2.kind)
    (on : d.kind ≠ .vac) (q : Bool) : d.sprout.wish q = .latent ∨ d.sprout.wish q = .germ := by
  obtain ⟨x,eq⟩ := step.on on
  rw [eq,put_sprout]
  have plain : wishStep i q ≠ .member := by
    rcases quiet_wish i old q with h|h <;> rw [h] <;> decide
  have same : (Control.assembled i (change i)).sprout.wish q = wishStep i q := by
    change (if wishStep i q = .member ∧ _ then Kind.latent else wishStep i q) = wishStep i q
    exact ite_eq_right fun h => plain h.1
  exact same ▸ (quiet_wish i old q).symm

/-- A cell that has been a germ or empty for two periods. -/
theorem quietCell (loc : LocalInput j.trial p.orbit j.n x j.w) (site : inner p.plan j.n x w)
    (stop : t ≤ byFinish p.plan j.n + 3*j.s.high) (long : 2*j.s.high ≤ t)
    (kinds : ∀ u, t ≤ u+2*j.s.high → u ≤ t → mild (j.data w u).kind) (q : Bool) :
    (j.data w t).sprout.wish q = .latent ∨ (j.data w t).sprout.wish q = .germ := by
  have here (u : Time) (lo : t ≤ u+2*j.s.high) (hi : u ≤ t) : j.present w u :=
    (p.present _ _).mpr (by rcases kinds u lo hi with h|h <;> rw [h] <;> decide)
  have one : j.s.high ≤ 2*j.s.high := le_mul_of_one_le_left' (by norm_num)
  obtain ⟨u,low,late,act⟩ := Fourteen.last_read j.ok.2 j.ground.regular.right j.ground.regular.finite
    (show Fourteen.up j.M j.h w t from fun u before near => here u (near.trans (add_le_add_right one _)) before)
    (show Fourteen.observed j.M j.h w t from fun _ before _ => dayGuard loc site (before.trans stop))
    (one.trans long)
  have before : u ≤ t := le_self_add.trans low
  exact quietPost (j.physical _ _ _ act) (kinds u late.le before)
    ((p.present _ _).mp (here t le_self_add le_rfl)) q

/-- What a capture at z has to beat at date t: z itself and every live cell next behind it. The two
dates of a germ at z and the last clause say that it is not about to end its stage, and that it is not
already the next cell of the taker's own arm. -/
structure Open (j : Stage p δ) (x z : ℤ) (r : Bool) (L : ℕ) (t : Time) : Prop where
  here : Frail (j.data z t) L
  dates : (j.data z t).kind = .germ → (j.data z t).sprout.age.val < j.s.U-1 ∧
    (10*(j.data z t).sprout.age.val + shiftCost (j.data z t).sprout <
      10*(j.data z t).sprout.stageEnd.val ∨ dwarf L (j.data z t).sprout) ∧
    (j.data z t).sprout.size.val < 5*j.s.Q ∧
    (tip j z r t).addr.val ≠ (j.data z t).sprout.addr.val + sign r
  behind : ∀ w, Ten.nearSide j.M.B z (!r) w → (j.data w t).kind.live →
    inner p.plan j.n x w ∧ Frail (j.data w t) L ∧
      ∀ u, t ≤ u+2*j.s.high → u ≤ t → mild (j.data w u).kind

theorem Open.receiver (loc : LocalInput j.trial p.orbit j.n x j.w) (h : Open j x z r L t)
    (stop : t ≤ byFinish p.plan j.n + 3*j.s.high) (long : 2*j.s.high ≤ t)
    (ink : (j.data z t).core.val.color = (j.data (donor j z r) t).core.val.color) : Receiver j z r L t := by
  have rearCase : ((sight j z t).side (!r)).2 = blankData j.s ∨ ∃ w,
      inner p.plan j.n x w ∧ Frail (j.data w t) L ∧
        (∀ u, t ≤ u+2*j.s.high → u ≤ t → mild (j.data w u).kind) ∧
        ((sight j z t).side (!r)).2 = j.data w t := by
    rcases actualSide j z t (!r) with e|⟨w,near,live,e⟩
    · exact .inl e
    · obtain ⟨a,b,c⟩ := h.behind w near live
      exact .inr ⟨w,a,b,c,e⟩
  constructor
  · exact h.here.mild
  · unfold rear
    rcases rearCase with e|⟨w,_,weak,_,e⟩
    · rw [e]; left; change Kind.vac.strength < _; decide
    · rw [e]; exact weak.lower _
  · unfold rear
    rcases rearCase with e|⟨w,site,_,kinds,e⟩
    · rw [e]; exact .inl rfl
    · rw [e]; exact quietCell loc site stop long kinds r
  · intro germ
    obtain ⟨age,due,small,off⟩ := h.dates germ
    exact ⟨age,due,⟨⟨ink,small⟩,off⟩,h.here.lower _⟩

/-- One cell of a run through weaker ground. What is left to ask about the taker is that it stands. -/
theorem Tip.passes (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (site : inner p.plan j.n x z) (next : donor j z r = y) (h : Tip (j.data y v) r L (m+1) 23)
    (up : Upright j y v (v+(4+responseCalls:Time)*j.s.high))
    (ground : ∀ t ∈ Set.Icc v (v+(4+responseCalls:Time)*j.s.high), ¬taken j z r L v t → Open j x z r L t)
    (ink : (j.data z v).core.val.color = (j.data y v).core.val.color)
    (apart : ∀ t, v ≤ t+j.s.high → t < v+(4+responseCalls:Time)*j.s.high → (switch j.h y v → v < t) →
      ¬taken j z r L v t → ¬alignedGerm (j.inputAt y t) (!r))
    (own : bold j z (v+(4+responseCalls:Time)*j.s.high))
    (there : bold j y (v+(4+responseCalls:Time)*j.s.high)) (long : 2*j.s.high ≤ v)
    (cap : v+(4+responseCalls:Time)*j.s.high ≤ byFinish p.plan j.n + 3*j.s.high) :
    ∃ u q, v < u ∧ u < q ∧ q ≤ v+(4+responseCalls:Time)*j.s.high ∧ Taking j z r L u q ∧
      Tip (j.data z q) r L m 23 := by
  refine h.step loc safe site ⟨next,up,?_,ink,own,there,apart⟩ cap
  intro t ht no
  have stop := ht.2.trans cap
  refine (ground t ht no).receiver loc stop (long.trans ht.1) ?_
  rw [next]
  have mine := inkHeld loc site ht.1 stop (fun w n q k => own w n q (k.trans ht.2))
    fun u hu => (ground u ⟨hu.1,hu.2.trans ht.2⟩ fun k => no (k.more le_rfl hu.2)).here.mild
  have other := inkHeld loc safe ht.1 stop (fun w n q k => there w n q (k.trans ht.2))
    fun u hu => Or.inl (up.on u ⟨hu.1,hu.2.trans ht.2⟩)
  exact mine.trans (ink.trans other.symm)

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Tip.passes
