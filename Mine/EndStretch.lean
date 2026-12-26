module

public import Mine.TwoClear
public import Mine.SeamsInput
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

@[expose] public section

/- A seam must touch a struck or lost pitch. If all struck and lost pitches
fit in any interval of at most 21 with two free places on each side, apply
the terminal-column bound to the smallest such interval. Otherwise either
there is a genuine unstruck loss or the strike spans the extreme possible
pair of positions one pitch off an end. -/
namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
  {a T v b : Time} {k i : ℕ}

def disruptedSeat (e : j.RecoveryWindow) (a T : Time) (m : ℕ) :=
  e.scar m ∨ ¬∀ w ∈ Set.Icc a T, member j.A (Nineteen.place j.s e.y m) w

/-- An unstruck extremum actually lost its occupant before the end of the observation. -/
def lostClean (e : j.RecoveryWindow) (a T : Time) (m : ℕ) :=
  ¬e.scar m ∧ fell j e.y m a T

theorem lost_of_bad (q : e.Urgent i v a b) (on : k < j.s.Q) (h : disruptedSeat e a T k)
    (clear : ¬e.scar k) : lostClean e a T k := by
  have start := (q.start_row on ⟨le_rfl,le_self_add.trans q.land.near.le⟩).1
  have gap := h.resolve_left clear
  push Not at gap
  obtain ⟨w,hw,absent⟩ := gap
  let y := Nineteen.place j.s e.y k
  obtain ⟨t,lo,hi,sw,out,yes⟩ := firstExit (x:=y)
    (P:=fun z => (j.A.F z).kind = .member)
    j.ground.regular.right j.ground.regular.finite hw.1 start absent
  exact ⟨clear,t,⟨lo,hi.trans hw.2⟩,sw,out,a,le_rfl,lo,fun u hu => yes u hu.1 hu.2⟩

/-- The extremal unstruck loss is required only when the two extremes
are not both in the original strike. Distances of 20 are possible only
for the two stated positions of the seam. -/
def stretched (e : j.RecoveryWindow) (a T : Time) (k : ℕ) : Prop :=
  (disruptedSeat e a T k ∨ disruptedSeat e a T (k+1)) ∧
  ∃ l h, l ≤ k+1 ∧ k ≤ h ∧ h < j.s.Q ∧ disruptedSeat e a T l ∧ disruptedSeat e a T h ∧
    (∀ m < j.s.Q, disruptedSeat e a T m → l ≤ m ∧ m ≤ h) ∧
    ((l=1 ∧ h=21 ∧ k=21) ∨ (l+22=j.s.Q ∧ h+2=j.s.Q ∧ k+23=j.s.Q) ∨ l+21 ≤ h) ∧
    ((e.scar l ∧ e.scar h ∧ h=l+20) ∨ lostClean e a T l ∨ lostClean e a T h)


def StretchedEnds : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∀ r' : Rims j.s, e.nearClear r' → (r'.L ≤ 1 ∨ j.s.Q ≤ r'.R+1) →
      ∀ n < 1000, e.NearHeld r' a (slot j v n) →
      ∀ k, 21 ≤ k → k+23 ≤ j.s.Q → r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r'),
        ¬joint j.A e.y t k) →
      stretched e a (j.warmEnd (slot j v n) r') k →
      (∃ s, purged j.A (slot j v n)+349*j.s.high ≤ s ∧
        s+3590*j.s.high ≤ j.observeAt (slot j v n) r' ∧ EndClock j e.y r' k s) ∨
      Sewn e r' a v k (purged j.A (slot j v n)+41*j.s.high) ∨
      ∃ r₀ : Rims j.s, e.nearClear r₀ ∧ 2 ≤ r₀.L ∧ r₀.R+2 ≤ j.s.Q ∧ r₀.L ≤ k+1 ∧ k < r₀.R ∧
        e.planted r₀ a (j.warmEnd (slot j v n) r₀)


theorem end_rest_of_stretched (work : StretchedEnds) : NearEndRest := by
  intro g j init e req i v a b r rem tip dark r' cover edge n idx held k lo hi kl kr row cut
  have q := rem.toUrgent
  let T := j.warmEnd (slot j v n) r'
  have big := q.core.size
  have shape := end_shape r' (by omega) edge lo hi kl kr
  have len : 1 ≤ r'.length := by unfold Rims.length; omega
  have last := (near_dates (j:=j) (r:=r') v idx).2
  by_cases touched : disruptedSeat e a T k ∨ disruptedSeat e a T (k+1)
  case neg =>
    have dt : purged j.A (slot j v n)+41*j.s.high ≤ T := by
      have early : purged j.A (slot j v n)+41*j.s.high ≤ purged j.A (slot j v n)+349*j.s.high :=
        add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
      have clip : j.observeAt (slot j v n) r' ≤ T := by
        dsimp [T]; rw [←observe_end]; exact le_self_add
      exact early.trans ((le_self_add.trans (near_split (j:=j) (u:=slot j v n) len)).trans clip)
    have nl : ¬disruptedSeat e a T k := fun m => touched (.inl m)
    have nr : ¬disruptedSeat e a T (k+1) := fun m => touched (.inr m)
    exact .inr (.inl (.never (fun t => nl (.inl t)) (fun t => nr (.inl t))
      (fun y h => (not_not.mp (fun f => nl (.inr f))) y ⟨h.1,h.2.trans dt⟩)
      (fun y h => (not_not.mp (fun f => nr (.inr f))) y ⟨h.1,h.2.trans dt⟩)))
  let hits := (Finset.range j.s.Q).filter (disruptedSeat e a T)
  obtain ⟨n₀,on,hit⟩ := rem.hitSite
  have ne : hits.Nonempty := ⟨n₀,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,Or.inl hit⟩⟩
  let l := hits.min' ne
  let h := hits.max' ne
  have low : l ∈ hits := hits.min'_mem ne
  have high : h ∈ hits := hits.max'_mem ne
  have low' := Finset.mem_filter.mp low
  have high' := Finset.mem_filter.mp high
  have ll := Finset.mem_range.mp low'.1
  have hh := Finset.mem_range.mp high'.1
  have band (m : ℕ) (ok : m < j.s.Q) (z : disruptedSeat e a T m) : l ≤ m ∧ m ≤ h := by
    have y : m ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ok,z⟩
    exact ⟨Finset.min'_le _ _ y,Finset.le_max' _ _ y⟩
  have lh := (band l ll low'.2).2
  have lk : l ≤ k+1 ∧ k ≤ h := by
    rcases touched with t|t
    · have := band k (by omega) t; omega
    have := band (k+1) (by omega) t; omega
  by_cases ok : 2≤l ∧ h+3 ≤ j.s.Q ∧ h<l+21
  · let z : Rims j.s := ⟨l,h+1,by omega,by omega,by unfold delta; omega,fun _ _ => by unfold delta; omega⟩
    have none (m : ℕ) (bd : m < j.s.Q) (out : m < z.L ∨ z.R ≤ m) : ¬disruptedSeat e a T m := by
      intro there
      have := band m bd there
      dsimp [z] at out
      omega
    have free : e.nearClear z := fun m bd out t => none m bd out (.inl t)
    have short : z.length ≤ r'.length := by unfold Rims.length; dsimp [z]; omega
    have earlier := (slot_shrinks (j:=j) (u:=slot j v n) short).2
    refine .inr (.inr ⟨z,free,ok.1,ok.2.1,lk.1,Nat.lt_succ_of_le lk.2,
      two_age_of_hold q (Stage.paid (Assembly.receiver.room g) j) init
        (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
        free (by dsimp [z]; omega) (earlier.trans last) ?_⟩)
    intro m side y date
    have kept := not_not.mp (fun f => none m side.1 side.2 (.inr f))
    exact kept y ⟨date.1,date.2.trans earlier⟩
  apply work g j init e req rem tip dark r' cover edge n idx held k lo hi kl kr row cut
  refine ⟨touched,l,h,lk.1,lk.2,hh,low'.2,high'.2,band,by omega,?_⟩
  by_cases left : e.scar l
  · by_cases right : e.scar h
    · have span := e.scar_span left right
      unfold delta at span
      exact .inl ⟨left,right,by omega⟩
    exact .inr (.inr (lost_of_bad q hh high'.2 right))
  exact .inr (.inl (lost_of_bad q ll low'.2 left))

theorem near_end_from_stretched (work : StretchedEnds) : NearEndSeams :=
  near_end_seams_of_rest_gaps at_very_end (end_rest_of_stretched work)

#print axioms near_end_from_stretched

