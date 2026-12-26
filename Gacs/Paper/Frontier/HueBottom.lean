module

public import Gacs.Paper.Frontier.HueLost
public import Gacs.Paper.Frontier.HueRefill
public import Gacs.Paper.Frontier.HueSweep

/-! §§14.6, 21.12. The bottom level. There a vacancy is damage, so in the guarded window every place is occupied. A dormant cell takes
a germ order only from a germ of its own color. So while no wrong arm or member is in the window, no place changes its color,
and both ends of the held interval stay where they are. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
open FirstHue (byStart)

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- One call keeps the color c, unless it ends in an arm or a member of the other color. -/
theorem call_keeps {c : Bool} (step : Follows i d) (on : i.center.2.kind ≠ .vac) (out : d.kind ≠ .vac)
    (own : i.center.2.core.val.color = c) (calm : Kind.solid d.kind → d.core.val.color = c)
    (face : ∀ j, (i.side j).2.kind = .germ → (i.side j).2.raise = (i.side j).2.core.val.color) :
    d.core.val.color = c := by
  by_cases lat : i.center.2.kind = .latent
  swap
  · exact (step.live_hue ⟨on,lat⟩ out).trans own
  by_cases hard : Kind.solid d.kind
  · exact calm hard
  have ink : d.core.val.color = (change i).core.val.color := congrArg Head.color (step.head out)
  have kind := step.kind
  have wake := change_latent _ step.clean lat
  rw [ink]
  rw [kind] at hard out
  generalize change i = e at wake hard out
  cases wake with
  | start => exact own
  | hold => exact own
  | gone => exact (out rfl).elim
  | member => exact (hard ⟨⟨out,fun h => Kind.noConfusion (show Kind.member = .latent from h)⟩,
      fun h => Kind.noConfusion (show Kind.member = .germ from h)⟩).elim
  | expand j k x _ order ad _ fit =>
    rcases order with ⟨_,g,_,_,like⟩|⟨g,k',_⟩
    · change (i.side j).2.core.val.color = c
      rw [←face j g]
      exact (show i.center.2.core.val.color = (i.side j).2.raise from like.1).symm.trans own
    refine (hard ?_).elim
    change Kind.solid k
    rw [k']
    cases g <;> exact ⟨⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩,fun h => Kind.noConfusion h⟩

end call

variable {p : Design} {δ : ℝ}

/-- At the bottom a guarded place is occupied. -/
theorem low_present (r : Stage p δ) (low : r.n = 0) {z : ℤ} {v : Time} (guard : Fourteen.guard r.M r.h z v true) :
    r.present z v := by
  have pos : 0 < r.M.P.upper := r.M.P.pos.trans_le r.M.P.ordered
  have calm := guard v le_rfl le_self_add v ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
  intro off
  refine calm ⟨z,Ten.center_in r.M.width z true,?_⟩
  rcases r with ⟨m,n,w,k,e⟩
  change n = 0 at low
  subst n
  exact off

/-- At the bottom a guarded place keeps its color while no arm or member of the other color stands there. -/
theorem low_keeps (r : Stage p δ) (low : r.n = 0) (init : r.startBirth) {z : ℤ} {a t : Time} (le : a ≤ t) {c : Bool}
    (guard : ∀ y, |y-z| ≤ 2*(r.M.B:ℤ) → ∀ v ≤ t, Fourteen.guard r.M r.h y v true)
    (own : (r.data z a).core.val.color = c)
    (calm : ∀ v ≤ t, Kind.solid (r.data z v).kind → (r.data z v).core.val.color = c) :
    (r.data z t).core.val.color = c := by
  have site (v : Time) (vt : v ≤ t) : Fourteen.guard r.M r.h z v true := guard z (by simp) v vt
  have on (v : Time) (vt : v ≤ t) : (r.data z v).kind ≠ .vac := (p.present _ _).mp (low_present r low (site v vt))
  obtain ⟨_,_,k,_⟩ := Stage.pay_calls (fun _ (y : Control.D r.s) => y.kind ≠ .vac ∧ y.core.val.color = c) le
    (fun v _ vt => site v vt) ⟨on a le,own⟩ (fun _ _ h => h.1) (by
      intro b ab bt _ u ub _ _ step n _ old
      refine ⟨on b bt,call_keeps step old.1 (on b bt) old.2 (calm b bt) fun j germ => ?_⟩
      rcases side_real r (x:=z) (j:=j) (q:=u) with h|⟨y,near,_,_,eq⟩
      · exact Kind.noConfusion (h.symm.trans germ)
      rw [eq] at germ ⊢
      refine (germ_face init (guard y ?_ · <| ·.trans (ub.le.trans bt)) germ).1
      rw [abs_le]
      cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near <;> omega)
  exact k.2

variable {g : Goal} (R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val)

/-- The sweep statement at the bottom level, with no loss at all. -/
theorem sweep_low (low : (lower R).n = 0) (init : (lower R).startBirth) (K : ℕ) : SweepAt R K := by
  intro l h _ _ _ _ Y _ Y1 u date none a b t t' _ tt' _ t'u ha hb _ _ held
  have pos : 0 < ((lower R).s.B:ℤ) := by exact_mod_cast (limits (lower R).s).2.1
  have width : ((lower R).M.B:ℤ) = (lower R).s.B := rfl
  have wide : 23*((lower R).s.B:ℤ) ≤ (lower R).s.next.B := by
    exact_mod_cast (Eleven.step (Assembly.receiver.design g).plan.large R.n).bigW
  have flat : ∀ z ∈ Set.Icc a b, ∀ v, t ≤ v → v ≤ t' →
      (lower R).present z v ∧ (lower R).hue ((lower R).h z v) = R.m.msg 0 := by
    intro z hz v tv vt
    have near : |z-R.x| ≤ Y := by
      rw [abs_le] at ha hb ⊢
      constructor <;> [have := hz.1; have := hz.2] <;> omega
    have safe : ∀ y, |y-z| ≤ 2*((lower R).M.B:ℤ) → ∀ q ≤ v, Fourteen.guard (lower R).M (lower R).h y q true := by
      intro y hy q qv
      refine strip_guard R ?_ date q (qv.trans (vt.trans t'u))
      change |y-R.x| ≤ 5400*((lower R).s.next.B:ℤ)
      have := abs_sub_le y z R.x
      omega
    have old : (lower R).present z t := low_present _ low (safe z (by simp) t tv)
    refine ⟨low_present _ low (safe z (by simp) v le_rfl),low_keeps _ low init tv safe (held.2.2 z hz t le_rfl old) ?_⟩
    intro q qv hard
    by_contra bad
    exact none z near q (qv.trans (vt.trans t'u)) ⟨hard,bad⟩
  have room : 0 ≤ (K:ℤ)*(lower R).s.B := by positivity
  have ab : a ≤ b := by
    by_contra no
    have : 0 < ((lower R).s.next.B:ℤ) := by omega
    omega
  refine ⟨a,b,le_rfl,by omega,by omega,le_rfl,flat a ⟨le_rfl,ab⟩ t' tt' le_rfl,flat b ⟨ab,le_rfl⟩ t' tt' le_rfl,?_⟩
  intro z hz v vt on
  rcases le_total v t with e|e
  · exact held.2.2 z hz v e on
  exact (flat z hz v e vt).2

#print axioms call_keeps
#print axioms sweep_low
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
