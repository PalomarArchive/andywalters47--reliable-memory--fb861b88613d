module

public import Race.AgeFloor
public import Race.Press

/-! §§13.3, 14.3, 21.9. A germ whose arm once went on beyond it, and has no cell of the arm there now, is charged on
every call. So it is gone when its two-part timer has run down. This is the decay of a cut germ in Lemma 21.9. -/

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
variable {s : Level} {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time} {q : Bool}

/-- One charged call on a germ takes one unit from its timer, or takes the germ. -/
theorem chargedStep {i : Input (Control.S s)} {d : D s} (step : Follows i d) (old : i.center.2.kind = .germ)
    (pay : charged i) (early : ¬atCut i) :
    match Fourteen.next i.center.2.death with
    | none => d.kind = .latent
    | some w => d.kind = .germ ∧ d.death = w := by
  have starts : i.center.2.kind.live := by rw [old]; decide
  have act : change i = living i := by rw [change,ite_eq_right starts.1,ite_eq_right starts.2]
  obtain ⟨z,eq⟩ := step.on (step.remains starts)
  rw [act,living,timerOut,ite_eq_left pay] at eq
  cases h : Fourteen.next i.center.2.death with
  | none =>
    rw [h] at eq
    rw [eq,put_kind]
    rfl
  | some w =>
    rw [h] at eq
    change d = put (Control.assembled i (if ending i then finish i w else proceed i w)) z at eq
    rw [ite_eq_right fun e => early e.1] at eq
    rw [eq,put_kind,put_death]
    exact ⟨old,rfl⟩

/-- The length of a whole timer, with one call to begin it. -/
def drain (s : Level) : Time := ((2*p₁+3:ℕ):Time)*s.high

/-- A germ which is charged on every call while it stands does not stand for a whole timer. -/
theorem drained (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (cap : b ≤ byFinish p.plan j.n + 3*j.s.high) (span : a + drain j.s ≤ b)
    (pay : ∀ t, a < t → t < b → (∀ w ∈ Set.Icc a t, (j.data y w).kind = .germ) →
      charged (sight j y t) ∧ ¬atCut (sight j y t)) :
    ∃ v ∈ Set.Icc a b, (j.data y v).kind ≠ .germ := by
  by_contra! on
  have press : ∀ fuel : ℕ, ∀ t, a ≤ t → t+(fuel+1:ℕ)*j.s.high ≤ b → switch j.h y t →
      Fourteen.left (j.data y t).death ≤ fuel → False := by
    intro fuel
    induction fuel with
    | zero =>
      intro t _ _ _ left
      have := (Fourteen.range (j.data y t).death (by decide)).1
      omega
    | succ n ih =>
      intro t after byThen stamp left
      rw [Nat.cast_succ,add_mul,one_mul,add_comm (((n+1:ℕ):Time)*j.s.high),←add_assoc] at byThen
      have soon : t+j.s.high ≤ b := le_self_add.trans byThen
      have old := on t ⟨after,le_self_add.trans soon⟩
      have here : j.present y t := (p.present _ _).mpr (old.trans_ne (by decide : Kind.germ ≠ .vac))
      obtain ⟨v,next,up⟩ := nextAt (j:=j) here (dayGuard loc safe ((le_self_add.trans soon).trans cap))
      have stop := up.trans soon
      obtain ⟨u,lt,room,_,eq,act⟩ := observation j.ok.2 j.ground.regular.right
        j.ground.regular.finite stamp next here (dayGuard loc safe (stop.trans cap))
      change j.h y u = j.h y t at eq
      have h : u < v := (lt_add_of_pos_right _ (by
        have := j.M.P.pos
        positivity : 0 < j.M.P.lower/4)).trans_le room
      have same : (sight j y u).center.2 = j.data y t := by
        change (j.cell (j.h y u)).2 = (j.cell (j.h y t)).2
        rw [eq]
      have before := h.trans_le stop
      obtain ⟨charge,early⟩ := pay u (after.trans_lt lt) before
        fun w k => on w ⟨k.1,k.2.trans before.le⟩
      have step : Follows (sight j y u) (j.data y v) := j.physical _ _ _ act
      have c := chargedStep step ((congrArg D.kind same).trans old) charge early
      rw [same] at c
      have there := on v ⟨after.trans (lt.trans h).le,stop⟩
      cases g : Fourteen.next (j.data y t).death with
      | none =>
        rw [g] at c
        exact Kind.noConfusion (there.symm.trans c)
      | some d =>
        rw [g] at c
        have drop := Fourteen.drops _ (by decide) g
        exact ih v (after.trans (lt.trans h).le) ((add_le_add_left up _).trans byThen) next.2.1
          (by rw [c.2]; omega)
  have total : a + drain j.s = a + j.s.high + ((2*p₁+2:ℕ):Time)*j.s.high := by
    rw [drain]; push_cast; ring
  have room := total.symm.trans_le span
  have first : a + j.s.high ≤ b := le_self_add.trans room
  have old := on a ⟨le_rfl,le_self_add.trans first⟩
  have here : j.present y a := (p.present _ _).mpr (old.trans_ne (by decide : Kind.germ ≠ .vac))
  obtain ⟨v,next,up⟩ := nextAt (j:=j) here (dayGuard loc safe ((le_self_add.trans first).trans cap))
  exact press (2*p₁+1) v next.1.le ((add_le_add_left up _).trans room) next.2.1
    (Fourteen.range (j.data y v).death (by decide)).2

/-- Where the arm is missing there is no sibling either. A cell of age 0 is left out: it could be the sibling of the
last age of an older structure. -/
theorem severed_bare {i : Input (Control.S s)} (h : severed i q) (late : 0 < (cells i).center.age.val) :
    ¬supportsAt (cells i) q := by
  rintro ⟨⟨seen,_,_,same|split,_⟩,_⟩
  · exact h.2.2.2 ⟨seen,same.2.2.1.mp h.1,same.2.1⟩
  · have ages := stages s
    have young := h.2.1
    have some : 1 ≤ Gap15.shrinkAges*s.Q := Nat.mul_pos (by decide) (by omega)
    unfold Gap15.stopAt at young
    rcases split.crossing with k|k
    · exact late.ne' k.2.1
    · have top : (cells i).center.age.val = s.U-1 := k.2.2
      omega

/-- §13.3 as corrected: a germ with a missing part of its arm is charged. -/
theorem severed_charged {i : Input (Control.S s)} (h : severed i q) (late : 0 < (cells i).center.age.val) :
    charged i :=
  .inr (.inr (.inl ⟨q,severed_bare h late,.inr h,.inr (.inl (by rw [h.1]; decide))⟩))

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.drained
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.severed_charged
