module

public import Gacs.Paper.Time19.PressureSteady
public import Gacs.Paper.Frontier.Count

/-! Colors inside one steady germ colony. A link which was read through real contact joins two cells of one color. -/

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

section
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {t : Time}

/-- Contact with a live side, from a cell which is not dormant, joins cells of one color at every level. -/
theorem touchInk {i : Bool} (q : (j.inputAt x t).adjacent i = true)
    (own : (j.data x t).kind ≠ .latent) (other : (j.data (Ten.shift x i j.M.B) t).kind ≠ .latent) :
    (j.data x t).core.val.color = (j.data (Ten.shift x i j.M.B) t).core.val.color := by
  let w := atTime j.h t
  let r := Ten.neighborhood j.M.L j.M.B w x
  change (Fourteen.ports j.M.L r).adjacent i = true at q
  have g : j.M.L.present r.center ∧ Fourteen.seenLetter j.M.L (r.side i) := by
    by_contra e
    simp [Fourteen.ports,e] at q
  have n : (Ten.port j.M.L j.M.B w x i).2 = true :=
    (Fourteen.unchanged _ _ _ g.1 g.2).2.symm.trans q
  by_cases y : ∃ z, Ten.neighbor j.M.L j.M.B w x i z
  · have there := y.choose_spec.2.1
    rw [Ten.port,dite_eq_left y] at n
    obtain ⟨at₀,fit⟩ := of_decide_eq_true n
    rw [at₀] at fit there
    rcases (p.fits_iff j.n g.1 there).mp fit with free|same
    · exact (free.2.elim own other).elim
    exact same
  rw [Ten.port_of_absent _ y] at n
  contradiction
end

section
variable {s : Level} {i : Input (Control.S s)} {d : D s}
theorem keepsInk (step : Follows i d) (was : i.center.2.kind = .germ) (on : d.kind = .germ) :
    i.center.2.core.val.color = d.core.val.color := by
  have active : i.center.2.kind.live := by rw [was];decide
  have live : d.kind.live := by rw [on];decide
  have projection := step.head live.1
  rcases (step.survivor active live).2 with keep|⟨_,_,finish⟩
  · rw [keep.2] at projection
    have result := congrArg Head.color projection.symm
    exact result
  have g := step.kind.symm.trans on
  rw [finish] at g
  exact Kind.noConfusion g
end

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

/-- The color of the cell at one address of the colony. -/
abbrev ink (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) := (col e.j c i.val t).core.val.color

theorem ink.eq (same : e.j.h (body e.j c i.val) q = e.j.h (body e.j c i.val) t) : ink e c i q = ink e c i t := by
  unfold ink col Stage.data
  rw [same]

theorem inkStays (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (start : stands e c i t) (first : t ≤ u) (last : u ≤ b) : ink e c i t = ink e c i u := by
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n → t ≤ v → v ≤ b → ink e c i t = ink e c i v from
    this _ u rfl first last
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date lo hi
    have st := clear.stay seed cap start lo hi
    obtain ⟨w,older,lag,_,read,hist⟩ := previous (seed g e.j) (clear i v hi st).1
      (hi.trans cap) st.on
    have gap := hist.either
    have before := le_self_add.trans lag
    rcases le_total t w with old|late
    · have was := clear.stay seed cap start old (before.trans hi)
      exact (ih _ (older.trans_eq date) w rfl old (before.trans hi)).trans
        (keepsInk read was.on st.on)
    rcases gap t ⟨late,lo⟩ with prev|same
    · exact (ink.eq prev).trans (keepsInk read (hist.atRead st start prev).on st.on)
    exact ink.eq same

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
