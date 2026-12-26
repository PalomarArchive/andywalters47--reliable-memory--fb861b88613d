module

public import Race.Capture
public import Gacs.Paper.Frontier.Count
public import Gacs.Paper.Time19.PressureIntent

/-! §§14.6, 14.16. The color premise of a capture. A cell which stays a germ or
dormant keeps its color, because a dormant cell takes a germ order only from a
germ of its own color. So equal colors at the start of a stand last until the cell
is taken. `callInk` is the case without arms and members of `call_keeps` in the
origin work (HueBottom), proved again here for any level. -/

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

/-- A germ or a dormant cell. -/
def mild (k : Kind) : Prop := k = .germ ∨ k = .latent

section call
variable {s : Level} {i : Input (Control.S s)} {d : D s}

theorem callInk (step : Follows i d) (old : mild i.center.2.kind) (now : mild d.kind)
    (face : ∀ j, (i.side j).2.kind = .germ → (i.side j).2.raise = (i.side j).2.core.val.color) :
    d.core.val.color = i.center.2.core.val.color := by
  have out : d.kind ≠ .vac := by rcases now with h|h <;> rw [h] <;> decide
  rcases old with g|lat
  · exact step.live_hue (by rw [g];decide) out
  have ink : d.core.val.color = (change i).core.val.color := congrArg Head.color (step.head out)
  have kind := step.kind
  have wake := change_latent _ step.clean lat
  rw [ink]
  rw [kind] at now out
  generalize change i = e at wake now out
  cases wake with
  | start => rfl
  | hold => rfl
  | gone => exact (out rfl).elim
  | member =>
    rcases now with h|h
    · exact Kind.noConfusion (show Kind.member = .germ from h)
    · exact Kind.noConfusion (show Kind.member = .latent from h)
  | expand j k x _ order ad _ fit =>
    rcases order with ⟨_,g,_,_,like⟩|⟨g,k',_⟩
    · change (i.side j).2.core.val.color = _
      rw [←face j g]
      exact (show i.center.2.core.val.color = (i.side j).2.raise from like.1).symm
    change mild k at now
    rw [k'] at now
    rcases now with h|h <;> cases g <;> exact Kind.noConfusion h
end call

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}

/-- The germs around y show their own color up to date b. -/
def bold (j : Stage p δ) (y : ℤ) (b : Time) : Prop :=
  ∀ z, |z-y| ≤ 2*(j.M.B:ℤ) → ∀ t ≤ b, (j.data z t).kind = .germ →
    (j.data z t).raise = (j.data z t).core.val.color

theorem inkHeld (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (le : a ≤ t) (stop : t ≤ byFinish p.plan j.n+3*j.s.high) (face : bold j y t)
    (kinds : ∀ u ∈ Set.Icc a t, mild (j.data y u).kind) :
    (j.data y t).core.val.color = (j.data y a).core.val.color := by
  obtain ⟨_,_,k,_⟩ := Stage.pay_calls (j:=j) (x:=y)
    (fun _ (z : D j.s) => mild z.kind ∧ z.core.val.color = (j.data y a).core.val.color) le
    (fun v _ vt => dayGuard loc safe (vt.trans stop)) ⟨kinds a ⟨le_rfl,le⟩,rfl⟩
    (fun _ _ h => by rcases h.1 with h|h <;> rw [h] <;> decide) (by
      intro b ab bt _ u ub _ _ step n _ old
      refine ⟨kinds b ⟨ab.le,bt⟩,(callInk step old.1 (kinds b ⟨ab.le,bt⟩) fun q germ => ?_).trans old.2⟩
      rcases actualSide j y u q with h|⟨z,near,_,eq⟩
      · have bad : (blankData j.s).kind = .germ := h ▸ germ
        exact Kind.noConfusion (show Kind.vac = .germ from bad)
      change ((sight j y u).side q).2.kind = .germ at germ
      change ((sight j y u).side q).2.raise = ((sight j y u).side q).2.core.val.color
      rw [eq] at germ ⊢
      refine face z ?_ u (ub.le.trans bt) germ
      rw [abs_le]
      cases q <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near <;> omega)
  exact k.2

/-- Equal colors at the start of a stand are enough for the whole stand. -/
theorem Stand.hued (w : Stand j y r L a b) (loc : LocalInput j.trial p.orbit j.n x j.w)
    (safe : inner p.plan j.n x y) (pitch : inner p.plan j.n x (donor j y r))
    (own : bold j y b) (there : bold j (donor j y r) b)
    (start : (j.data y a).core.val.color = (j.data (donor j y r) a).core.val.color) :
    hued j y r a b := by
  intro t ht no
  have stop := ht.2.trans w.endAt
  have me := inkHeld loc safe ht.1 stop (fun z n q h => own z n q (h.trans ht.2))
    fun u hu => (w.receive u ⟨hu.1,hu.2.trans ht.2⟩ fun k => no (k.more le_rfl hu.2)).occupied
  have other := inkHeld loc pitch ht.1 stop (fun z n q h => there z n q (h.trans ht.2))
    fun u hu => Or.inl (w.heads u ⟨hu.1,hu.2.trans ht.2⟩).bids.1
  exact me.trans (start.trans other.symm)

/-- After a capture the two cells have one color. -/
theorem entry.color (h : entry j y r u v) :
    (j.data y v).core.val.color = ((sight j y u).side r).2.core.val.color := by
  obtain ⟨_,_,_,_,same,_⟩ := h
  rw [same];rfl

variable {g : Goal} {e : Round g}

/-- Near a round no germ hides its color. -/
theorem roundBold (seed : Seeded) (stop : b ≤ e.stop)
    (space : ∀ z, |z-y| ≤ 2*(e.j.M.B:ℤ) → coreGuard (installed g).plan e.j.n e.x z) :
    bold e.j y b := fun z near _ dt on => calmInk seed (space z near) (dt.trans stop) on

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Stand.hued
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.roundBold
