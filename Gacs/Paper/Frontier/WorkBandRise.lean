module

public import Gacs.Paper.Time19.OpeningAge
public import Gacs.Paper.Gap15.RimAge
public import Gacs.Paper.Frontier.WorkBandWrites
public import Gacs.Paper.Gap15.ClockVoteOrigin
public import Gacs.Paper.Gap15.ClockBodyDrift

/-! §§16.4, 19.5 → §20.2. A clear passage from a low capture to the
high row in the retirement and duplicate tests crosses every Compute
age at every address, after the warm-up. The actual switch at a
crossing supplies its earlier observation and integer commit date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

def point (j : Stage D δ) (o : ℤ) (i : ℕ) := Nineteen.place j.s o i

def heightAt (j : Stage D δ) (o : ℤ) (i : ℕ) (t : Time) :=
  ageAt j (point j o i) t

/-- One R*Q, the unit of the loose start, fits below Compute and below Process. -/
theorem rate (s : Level) : s.plan.R*s.Q ≤ s.compute ∧ s.plan.R*s.Q ≤ s.process := by
  have pos : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have low : s.plan.R*s.Q ≤ s.compute :=
    Nat.mul_le_mul_right s.Q ((Nat.le_mul_of_pos_left _ s.plan.positive).trans
      (Nat.le_mul_of_pos_right _ pos))
  exact ⟨low,low.trans (stages s).2.2.1.le⟩

theorem openingBelow (strip : j.RimStrip o lo hi pivot) (on : k < j.s.Q)
    (room : 400000000 ≤ j.s.plan.R) (start : openingAge j.r j.h o lo)
    (time : lo+j.s.high ≤ hi) : ageAt j (Nineteen.place j.s o k) lo + 1 < j.s.process := by
  have sz := patch_size (s:=j.s) room
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q)
    (strip.rows lo ⟨le_rfl,le_self_add.trans time⟩).2.1 (by omega : j.s.Q/2 < j.s.Q)
    k on (by omega) (by omega)
  have start := start.1
  change 264*(stateRow j.r j.h o lo (j.s.Q/2)).age.val ≤ j.s.plan.R*j.s.Q at start
  change (stateRow j.r j.h o lo k).age.val + 1 < j.s.process
  have := (Ballot.margin j.s room).1
  have := rate j.s
  omega

/-- Full histories still reach the high row. For §19.4 one needs only
each first Compute+1 crossing, available before any later injury. -/
structure ReceiverSpan (j : Stage D δ) (o : ℤ) (lo hi : Time) (pivot : ℕ)
    (full : Bool) : Prop where
  strip : j.RimStrip o lo hi pivot
  room : 400000000 ≤ j.s.plan.R
  start : openingAge j.r j.h o lo
  time : lo+j.s.high ≤ hi
  late : if full then ¬j.belowAt o pivot hi else
    ∀ i, i < j.s.Q → j.s.compute+1 ≤ heightAt j o i hi

abbrev Stretch (j : Stage D δ) (o : ℤ) (lo hi : Time) (pivot : ℕ) :=
  ReceiverSpan j o lo hi pivot true

abbrev Hearing (j : Stage D δ) (o : ℤ) (lo hi : Time) (pivot : ℕ) :=
  ReceiverSpan j o lo hi pivot false

structure Rise (j : Stage D δ) (o : ℤ) (lo hi : Time) (i target date : ℕ) : Prop where
  warm : EarlyStrip.margin j lo < (date : Time)
  ends : (date : Time) ≤ hi
  jump : switch j.h (point j o i) date
  pre : ∃ u, EarlyStrip.margin j lo < u ∧ PhysicalRead j.A (point j o i) u date ∧
      heightAt j o i u = target
  post : heightAt j o i date = target+1

theorem compute (s : Level) (room : 400000000 ≤ s.plan.R) :
    400000000*s.Q ≤ s.compute := by
  have pos : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  exact Nat.mul_le_mul_right s.Q ((room.trans (Nat.le_mul_of_pos_left _ s.plan.positive)).trans
    (Nat.le_mul_of_pos_right _ pos))

namespace ReceiverSpan
section
variable {full : Bool} (b : ReceiverSpan j o lo hi pivot full)
include b

theorem past (on : i < j.s.Q) : j.s.compute+1 ≤ heightAt j o i hi := by
  cases full
  · exact b.late i on
  exact (Nat.succ_le_of_lt (stages j.s).2.2.1).trans
    (Ballot.above b.strip on b.room b.late b.time).le

theorem hearing : Hearing j o lo hi pivot :=
  ⟨b.strip,b.room,b.start,b.time,fun _ on => b.past on⟩

theorem run (on : i < j.s.Q) : MemberRun j.A (point j o i) lo hi :=
  Ballot.column b.strip on b.time

theorem slight (on : i < j.s.Q) : 264*heightAt j o i lo ≤ j.s.plan.R*j.s.Q + 264*j.s.Q := by
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q)
    (b.strip.rows lo ⟨le_rfl,le_self_add.trans b.time⟩).2.1
    (by omega : j.s.Q/2 < j.s.Q) i on (by omega) (by omega)
  have seed := b.start.1
  change 264*(stateRow j.r j.h o lo (j.s.Q/2)).age.val ≤ j.s.plan.R*j.s.Q at seed
  change 264*(stateRow j.r j.h o lo i).age.val ≤ _
  omega

/-- The start below the margin of the latch. -/
theorem modest (on : i < j.s.Q) : 2*heightAt j o i lo ≤ j.s.plan.K*j.s.Q + 4*j.s.Q := by
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q)
    (b.strip.rows lo ⟨le_rfl,le_self_add.trans b.time⟩).2.1
    (by omega : j.s.Q/2 < j.s.Q) i on (by omega) (by omega)
  have seed := b.start.2
  change 2*(stateRow j.r j.h o lo (j.s.Q/2)).age.val ≤ j.s.plan.K*j.s.Q+2*j.s.Q at seed
  change 2*(stateRow j.r j.h o lo i).age.val ≤ _
  omega

theorem small (on : i < j.s.Q) : 264*heightAt j o i lo ≤ j.s.compute + 264*j.s.Q :=
  (b.slight on).trans (Nat.add_le_add_right (rate j.s).1 _)

theorem drift (on : i < j.s.Q) (start : lo ≤ u) (order : u ≤ t) (stop : t ≤ hi)
    (duration : t ≤ u+(k:Time)*j.s.high) :
    heightAt j o i t ≤ heightAt j o i u + 2*k+2 := by
  have g := b.run on
  have run : MemberRun j.A (point j o i) u t :=
    ⟨j.ground,order,fun v d => g.live v ⟨start.trans d.1,d.2.trans stop⟩,
      fun v d => g.tests v ⟨start.trans d.1,d.2.trans stop⟩⟩
  exact j.body_drift run duration
    (fun v d => Ballot.notCut b.strip on b.time v ⟨start.trans d.1,d.2.trans stop⟩)

/-- The lower side of `drift`: before the thaw margin an age may also go down, by the same amount at most. -/
theorem sink (on : i < j.s.Q) (start : lo ≤ u) (order : u ≤ t) (stop : t ≤ hi)
    (duration : t ≤ u+(k:Time)*j.s.high) :
    heightAt j o i u ≤ heightAt j o i t + 2*k+2 := by
  have g := b.run on
  have run : MemberRun j.A (point j o i) u t :=
    ⟨j.ground,order,fun v d => g.live v ⟨start.trans d.1,d.2.trans stop⟩,
      fun v d => g.tests v ⟨start.trans d.1,d.2.trans stop⟩⟩
  have safe := fun v (d : v ∈ Set.Icc u t) =>
    Ballot.notCut b.strip on b.time v ⟨start.trans d.1,d.2.trans stop⟩
  obtain ⟨gr⟩ := PairGrid.build j.ground.regular.finite (point j o i) (point j o i) run.first
  have cap := j.grid_span run gr duration
  let age (n : ℕ) := (j.A.F (j.h (point j o i) (gr.date n))).age
  have down (n : ℕ) (l : n ≤ gr.n) : (age 0).val ≤ (age n).val+n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have sub := Nat.le_of_succ_le l
      have prev := ih sub
      have m : |offset (age n) (age (n+1))| ≤ 1 := j.pin_step run gr l
      have top : (age n).val < j.s.U-1 := safe _ ⟨(gr.point sub).1,(gr.point sub).2.1⟩
      have h := (ordinary_upper (reverse_amount m)).resolve_right (fun q => top.ne q.2)
      omega
  have end' := down gr.n le_rfl
  simp only [age,gr.first,gr.last] at end'
  change (j.A.F (j.h (point j o i) u)).age.val ≤ (j.A.F (j.h (point j o i) t)).age.val + 2*k+2
  omega

theorem heated (on : i < j.s.Q) (start : lo ≤ u) (stop : u ≤ hi)
    (phase : j.s.compute ≤ heightAt j o i u) : EarlyStrip.margin j lo < u := by
  by_contra! bad
  have cap := b.drift (k:=2820) on le_rfl start stop (by
    rw [Nat.cast_ofNat]; exact bad)
  have a := b.small on
  have c := compute j.s b.room
  omega

end
variable (b : Stretch j o lo hi pivot)
include b

theorem locate (on : i < j.s.Q) (lower : j.s.compute ≤ k) (upper : k ≤ j.s.process) :
    ∃ date, Rise j o lo hi i k date := by
  have start : heightAt j o i lo < k := by
    have := b.small on
    have q := compute j.s b.room
    omega
  have late := Ballot.above b.strip on b.room b.late b.time
  let x := point j o i
  have life : MemberRun j.A x lo hi := b.run on
  obtain ⟨a,c,la,last,call,before,after,_⟩ := sourceAt life
    (Ballot.notCut b.strip on b.time) k 0 (fun _ => ()) (fun _ => ()) (by
      intro g i l change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g life l change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩)
    start (upper.trans_lt late)
  have warm := b.heated on la.le (call.before.le.trans last) (lower.trans before.ge)
  have changed : j.h x c ≠ j.h x a := by
    intro same
    change ageAt j x c = k+1 at after
    unfold Ballot.ageAt at after before
    rw [same] at after
    omega
  obtain ⟨v,av,vc,sw⟩ := change_between j.ground.regular.right call.before.le changed
  obtain rfl := vc.eq_of_not_lt (fun lt => call.stable v av lt sw)
  obtain ⟨d,hd⟩ := switches_integer j.gridline sw
  subst v
  exact ⟨d,warm.trans call.before,last,sw,⟨a,warm,call,before⟩,after⟩

end ReceiverSpan
end
end Gacs.Paper.Frontier.WorkBand
