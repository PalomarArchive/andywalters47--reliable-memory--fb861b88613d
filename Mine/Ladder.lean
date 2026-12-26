module

public import Mine.LadderSweep
public import Gacs.Paper.S17.FinalService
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

/-! The library's shoulder argument (§17.2) carried 62 pitches out instead of 20. The tips are the same, so
their facts come from the library's `Duel`; only the outward steps are redone, with wider margins. A pair that
stays open for 3590 dwells has heights 62 pitches out on each side more than 125 apart. Ported from
`S17/Final*` and `S17/Gate*`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Control Control.Gate RecoveryWindow
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k n l : ℕ} {a b t u : Time} {dir : Bool}

structure Long (j : Stage p d) (x : ℤ) (k : ℕ) (a b : Time) : Prop extends Duel j x k a b where
  left : 129 ≤ k
  right : k+130 < j.s.Q
  span : a+3590*j.s.high ≤ b

def rankL (j : Stage p d) (a : Time) (n : ℕ) := longPin j.M a n

/-- The two successive decision gates produce a correction exactly
when the signal is active and both paid clocks authorize it. -/
private theorem split_updateL (P Q : Prop) [Decidable P] [Decidable Q] {α : Type} (a b : α) :
    (if P then if Q then a else b else b) = (if P ∧ Q then a else b) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

/-- A uniform lower height floor can advance until it reaches
the cap descending from the actual far position. The minimizing
position need not be the same at successive reads. -/
theorem obligatedL {f : ℕ → ℤ} (h : slope f 62) {i : ℕ} (le : i < 62)
    {N M : ℤ} (floor : ∀ n : ℕ, n ≤ 62 → min N (M - n) ≤ f n)
    (short : f i < min (N+1) (M-i)) : Seventeen.fits f i := by
  have p := floor (i+1) le
  have g := h i le
  refine ⟨by omega,?_⟩
  by_cases z : i = 0
  · exact .inl z
  have prev := h (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at prev
  have := floor (i-1) (by omega)
  exact .inr (by omega)

namespace Long
variable (q : Long j x k a b)
include q

/-- All tested shoulders lie strictly inside the covered row. -/
theorem inside (r : Bool) (short : n ≤ 128) :
    0 < tooth k r n ∧ tooth k r n+1 < j.s.Q := by
  have := q.right
  have := q.left
  cases r <;> simp [tooth] <;> omega

/-- No assumed alignment at the back of a pulse.
The actual pitches are adjacent and already siblings. -/
theorem arm (r : Bool) (short : n < 128) (when₀ : t ∈ Set.Icc a b) :
    Gap15.near j.A (pointAt j x k r n) (!r) = pointAt j x k r (n+1) ∧
    siblings (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) (!r) := by
  have := q.left
  have := q.right
  cases r
  · simp only [pointAt,tooth,Bool.false_eq_true,ite_false,Bool.not_false]
    rw [← Nat.add_assoc]
    exact ⟨forward_site _ _ _,q.paired t when₀ _ (by omega) (by omega)⟩
  · simp only [pointAt,tooth,ite_true,Bool.not_true]
    rw [show k-n=k-(n+1)+1 by omega]
    exact ⟨prior_site _ _ _,Thirteen.swap _ _ true (q.paired t when₀ _ (by omega) (by omega))⟩

/-- The selected lattice position supplies all the marked bits
of the side, including direction, sign and physical color. -/
theorem observe {y : ℤ} (r : Bool) (le : n ≤ 127) (h : t ∈ Set.Icc a b)
    (pos : Gap15.near j.A (pointAt j x k r n) dir = y) (peer : member j.A y t)
    (hue : (j.markAt (pointAt j x k r n) t).color = (j.markAt y t).color) :
    (signal j x k r n t).adjacent dir ∧
    (signal j x k r n t).side dir = j.markAt y t := by
  have life := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2)
  have m : member j.A (Gap15.near j.A (pointAt j x k r n) dir) t := pos.symm ▸ peer
  obtain ⟨adj,eq⟩ := j.contact_on (hue.trans (congrArg (fun z => (j.markAt z t).color) pos).symm) (life.live _ h) m (life.tests _ h)
  refine ⟨adj,?_⟩
  change (j.readControl (pointAt j x k r n) t).side dir = _ at eq
  change markedData ((j.readControl (pointAt j x k r n) t).side dir).2 = _
  rw [eq]
  exact congrArg (fun z => j.markAt z t) pos

/-- The rear side is a paired arm cell on every read. -/
theorem rear (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) :
    Thirteen.paired (rows (signal j x k r n t)) (!r) ∧
    (signal j x k r n t).side (!r) = j.markAt (pointAt j x k r (n+1)) t := by
  obtain ⟨pos,bond⟩ := q.arm (n:=n) r (by omega) h
  have run := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2)
  obtain ⟨adj,eq⟩ := q.observe r (by omega) h pos (run.live t h) bond.2.2.2.1
  refine ⟨⟨adj,?_⟩,eq⟩
  change siblings _ ((signal j x k r n t).side (!r)).toCell _
  rw [eq]
  exact bond

/-- A nontip position sees its paired predecessor on every read. -/
theorem fore (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) :
    Thirteen.paired (rows (signal j x k r (n+1) t)) r ∧
    (signal j x k r (n+1) t).side r = j.markAt (pointAt j x k r n) t := by
  obtain ⟨pos,bond⟩ := q.arm (n:=n) r (by omega) h
  have rev : Gap15.near j.A (pointAt j x k r (n+1)) r = pointAt j x k r n := by
    rw [←pos]
    simpa using j.opposite_pitch (pointAt j x k r n) (!r)
  have run := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2)
  obtain ⟨adj,eq⟩ := q.observe r (by omega) h rev (run.live t h) (Eq.symm bond.2.2.2.1)
  refine ⟨⟨adj,?_⟩,eq⟩
  change siblings _ ((signal j x k r (n+1) t).side r).toCell _
  rw [eq]
  have back := Thirteen.swap _ _ _ bond
  rw [Bool.not_not] at back
  exact back

/-- A measurement always has a visible side, including right at
the join. No other site can invent a new discrepancy. -/
theorem view_sides (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) (side : Bool) :
    (signal j x k r n t).adjacent side ∧
      (n ≠ 0 → ¬discrepancy (rows (signal j x k r n t)) side) := by
  have both (p : Thirteen.paired (rows (signal j x k r n t)) side) :
      (signal j x k r n t).adjacent side ∧
        (n ≠ 0 → ¬discrepancy (rows (signal j x k r n t)) side) :=
    ⟨p.1,fun _ y => y.2 (link_facts _ _ _ p.2).1⟩
  rcases show side = (!r) ∨ side = r by cases side <;> cases r <;> decide with e|e
  · rw [e] at both ⊢
    exact both (q.rear r le h).1
  rw [e] at both ⊢
  cases n
  · exact ⟨(q.tip r h).1,fun p => False.elim (p rfl)⟩
  · exact both (q.fore r (by omega) h).1

/-- Build the tested strip on the actual trace, including the
required controller commitment on every allowed output. -/
def measured (r : Bool) :
    Seventeen.Patch j.s j.M j.h r (resolve j x k a r) a b where
  f := ⟨fun z => markedData (j.cell z).2,fun z => (j.cell z).2.thawWait⟩
  n := 126
  place := pointAt j x k r
  view := signal j x k r
  checks i on := (q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : i ≤ 128)).2)).run
  reads _ _ _ _ _ := rfl
  rule i on u au ub z out := by
    have w := j.physical (atTime j.h u) (pointAt j x k r i) z out
    have live := (q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : i ≤ 128)).2)).live u ⟨au,ub⟩
    refine ⟨_,(full_pulse w live).trans (congrArg _ (exposed_other _ _ ?_))⟩
    exact fun d p => p.2 (q.view_sides r on ⟨au,ub⟩ d).1
  onlyTip i on u l h := by
    cases i with
    | zero => exact (q.seed r ⟨l,h⟩).1
    | succ i => exact fun d test => False.elim ((q.view_sides r on ⟨l,h⟩ d).2 (by omega) test)
  donor i on u l h d hit := by
    rcases show d=(!r) ∨ d=r by cases r <;> cases d <;> decide with e|e
    · subst d
      exact ⟨i+1,le_rfl,(q.rear r on.le ⟨l,h⟩).2⟩
    subst d
    cases i with
    | zero =>
      have bad := (q.seed r ⟨l,h⟩).2
      exact False.elim (bad.2 (link_facts _ _ _ hit.1.2).1)
    | succ i => exact ⟨i,by omega,(q.fore r (by omega) ⟨l,h⟩).2⟩

/-- The discrepancy and every intervening link meet the
propagation hypotheses at all actual observation times. -/
theorem measured_front (r : Bool) :
    Seventeen.LongFront (q.measured r) 62 := by
  refine ⟨by change 62+1+62 ≤ 126; decide,by decide,
    fun u l h => (q.seed r ⟨l,h⟩).2,?_⟩
  exact fun n l u au ub =>
    ⟨(q.fore r (by omega : n ≤ 126) ⟨au,ub⟩).1,(q.fore r (by omega : n ≤ 126) ⟨au,ub⟩).2,
      fun d => (q.view_sides r (by omega : n+1 ≤ 126) ⟨au,ub⟩ d).2 (by omega)⟩

omit q in
theorem rank_after : a+46*j.s.high ≤ rankL j a n := by
  have r₀ : a+46*j.s.high ≤ sweepTime j.M a delta := by
    change a+46*j.s.high ≤ a+(↑(21:ℕ):Time)*((↑(coolTime+1:ℕ)+1:Time)*j.s.high)
    rw [←mul_assoc,show coolTime=128 by decide]
    norm_num
    gcongr
    norm_num
  exact r₀.trans (le_self_add.trans le_self_add)

omit q in
theorem rank_succ : rankL j a (n+1) = rankL j a n + 2*j.s.high := by
  unfold rankL longPin
  rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]; rfl

omit q in
theorem short_arms (h : n ≤ 62) : rankL j a n + 129*j.s.high ≤ a+3070*j.s.high := by
  have w : (n:Time) ≤ 62 := by exact_mod_cast h
  change a+(↑(21:ℕ):Time)*((↑(128+1:ℕ)+1:Time)*j.s.high)+(↑(41:ℕ):Time)*(2*j.s.high)+
    (n+1:Time)*(2*j.s.high)+129*j.s.high ≤ _
  calc
    _ ≤ a+(↑(21:ℕ):Time)*((↑(128+1:ℕ)+1:Time)*j.s.high)+(↑(41:ℕ):Time)*(2*j.s.high)+
      ((62:Time)+1)*(2*j.s.high)+129*j.s.high := by gcongr
    _ = a+3067*j.s.high := by norm_num;ring
    _ ≤ _ := by gcongr; norm_num

/-- The actual sign and rank at a reading once all transmissible
wrong signs expired. -/
theorem earlier_sign (r : Bool) (l : n ≤ 62)
    (when₀ : rankL j a n ≤ t) (z : t ≤ b) :
    let m := (signal j x k r n t).center
    (points m.frozen r ∧ m.raise = resolve j x k a r) ∧
      Fourteen.height m.frozen = n+1 :=
  long_arrival (q.measured_front r) _ l t when₀ z

/-- In the two visible lanes there are no blind signals. -/
theorem emitter (r : Bool) (l : n ≤ 62) (z : t ∈ Set.Icc a b) :
    freezeStep (eye j x k r n t) = propped (lackSide (eye j x k r n t)) (emit (signal j x k r n t)
      (eye j x k r n t).center.2.thawWait) := by
  rw [freezeStep,pinWrite_eq]
  refine congrArg _ ?_
  exact exposed_other _ _ fun d e => e.2 (q.view_sides r (by omega : n ≤ 126) z d).1

/-- A previously authorized origin remains in the same direction
with the same sign after the actual blind-signal priority test. -/
theorem trigger (r : Bool) (v : Ten.Input Control.Gate.Timer)
    (l : rankL j a 0 ≤ t) (z : t+266*j.s.high ≤ b) :
    Control.Gate.eligible (eye j x k r 0 t) v := by
  have time : t ∈ Set.Icc a b := ⟨(le_self_add.trans rank_after).trans l,le_self_add.trans z⟩
  have now := q.earlier_sign r (by decide : 0 ≤ 62) l time.2
  have see := q.seed r time
  have life := q.life _ (Nat.lt_of_succ_lt (q.inside r (by decide : 0 ≤ 128)).2)
  have again : freezeStep (eye j x k r 0 t) = freshPulse r (resolve j x k a r) := by
    rw [q.emitter r (by decide : 0 ≤ 62) time,Seventeen.starts _ _ see.1 see.2,propped_ne]
    cases r <;> simp [freshPulse,mark,sign]
  refine ⟨life.live t time,?_,?_,r,now.1.1,.inl ⟨now.2,?_,q.supported_tip r (rank_after.trans l) z⟩⟩
  · rw [again]
    apply pin_equal now.1.1
    · cases r <;> norm_num [freshPulse,points,mark,sign]
    · rw [now.2]
      cases r <;> norm_num [freshPulse,Fourteen.height,mark,sign]
  · rw [again]
    exact now.1.2
  exact now.1.2.trans (see.1 r see.2).2.symm

/-- Every following position can read the actual positive timer from
its completed predecessor when the other signals have settled. -/
theorem relay (r : Bool) (l : n+1 ≤ 62)
    (v : Ten.Input Control.Gate.Timer) (armed : 0 < (v.side r).val)
    (late : rankL j a (n+1) ≤ t) (z : t ≤ b) :
    Control.Gate.eligible (eye j x k r (n+1) t) v := by
  have old : rankL j a n ≤ t := by rw [rank_succ] at late; exact le_self_add.trans late
  have time : t ∈ Set.Icc a b := ⟨(le_self_add.trans rank_after).trans old,z⟩
  have now := q.earlier_sign r l late z
  have prev := q.earlier_sign r (by omega : n ≤ 62) old z
  have edge := q.fore r (by omega : n ≤ 126) time
  have from₀ : receives (rows (signal j x k r (n+1) t)) r := by
    refine ⟨edge.1,?_,?_⟩
    · change running ((signal j x k r (n+1) t).side r).frozen
      rw [edge.2]
      change running (signal j x k r n t).center.frozen
      have mag := prev.2
      unfold running
      rw [← Int.natCast_natAbs]
      unfold Fourteen.height at mag
      have : Twelve.reach = 63 := rfl
      omega
    change points ((signal j x k r (n+1) t).side r).frozen r
    rw [edge.2]
    exact prev.1.1
  have way (d) (e : receives (rows (signal j x k r (n+1) t)) d) : d = r ∨
      Fourteen.height ((signal j x k r (n+1) t).side r).frozen <
        Fourteen.height ((signal j x k r (n+1) t).side d).frozen :=
    (long_transmissible (p:=q.measured r) (i:=n+1) (by change n+1+1+62 ≤ 126; omega)
      (le_self_add.trans (show longPin j.M a n ≤ t from old)) z d e).imp_right
      fun far => lt_of_le_of_lt (by rw [edge.2]; exact prev.2.le.trans (by omega)) far
  have again := (q.emitter r l time).trans ((congrArg _ (Seventeen.forward _ _
    (fun d => (q.view_sides r (by omega : n+1 ≤ 126) time d).2 (by omega)) from₀ way)).trans
      (propped_ne _ (send_ne _ from₀.2.2)))
  have msg := directed _ _ from₀.2.1 from₀.2.2
  have mag : Fourteen.height ((signal j x k r (n+1) t).side r).frozen = n+1 := by
    rw [edge.2];exact prev.2
  have sig : ((signal j x k r (n+1) t).side r).raise = resolve j x k a r := by
    rw [edge.2];exact prev.1.2
  have live := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2)
  refine ⟨live.live t time,?_,?_,r,now.1.1,.inr ⟨from₀,?_,now.1.2.trans sig.symm,armed⟩⟩
  · rw [again]
    apply pin_equal now.1.1 msg.2
    exact now.2.trans (msg.1.trans (congrArg (·+1) mag)).symm
  · rw [again]
    exact now.1.2.trans sig.symm
  exact now.2.trans (congrArg (·+1) mag).symm

/-- Equality of the whole rear-facing port, including the tested depth. -/
theorem facing_rear (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) :
    (eye j x k r n t).side (!r) = (eye j x k r (n+1) t).center := by
  have pos := (q.arm r (by omega : n < 128) h).1
  have live := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2)
  have run := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2)
  have peer : member j.A (Gap15.near j.A (pointAt j x k r n) (!r)) t :=
    pos.symm ▸ run.live t h
  have l : member j.A (pointAt j x k r n) t := live.live t h
  have e := (j.contact_at l peer (live.tests _ h)).2
  rw [pos] at e
  exact e

variable {v : j.L.S → Control.Gate.Timer}

/-- Charging begins at the rank deadline, irrespective of the
initial meter values. A paid contact has to remain present through
the 266-dwell tail for the nondecaying test. -/
theorem begins (r : Bool) (l : n ≤ 62) (flow : followsMeter j v)
    (after : rankL j a n ≤ t) (paid : t+266*j.s.high ≤ b) :
    authorizes j x k r n t v := by
  induction n generalizing t with
  | zero => exact q.trigger r _ after paid
  | succ n ih =>
    have end₀ : t ≤ b := le_self_add.trans paid
    have early : a ≤ rankL j a n := le_self_add.trans rank_after
    rw [rank_succ] at after
    have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
    have run := (q.life _ on).during early (le_self_add.trans after) end₀
    obtain ⟨u,au,ut,_,out⟩ := run.latest after
    have prev := ih (by omega) au ((add_le_add_left ut.le _).trans paid)
    have time : u ∈ Set.Icc a b := ⟨early.trans au,ut.le.trans end₀⟩
    have eq := flow (pointAt j x k r n) u _ out
      (run.live u ⟨au,ut.le⟩) (run.live t ⟨le_self_add.trans after,le_rfl⟩)
      (fun d => (q.view_sides r (by omega : n ≤ 126) time d).1)
    have nonzero : 0 < (v (j.h (pointAt j x k r n) t)).val := by
      change 0 < (v (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).val
      rw [eq]
      unfold authorizes eye at prev
      simp only [Control.Gate.clock,Control.Gate.charge,prev,decide_true,ite_true]
      unfold Control.Gate.limit
      omega
    refine q.relay r l _ ?_ (rank_succ.trans_le after) end₀
    have pos := (q.arm r (by omega : n < 128) time).1
    have rev := j.opposite_pitch (pointAt j x k r n) (!r)
    rw [pos,Bool.not_not] at rev
    change 0 < (v (j.h (Gap15.near j.A (pointAt j x k r (n+1)) r) t)).val
    rwa [rev]

/-- Every successful opposite delivery gives an eligible timer that
saturates by the charged date, including an arbitrary first partial call. -/
theorem saturated (r : Bool) (l : n ≤ 62) (flow : followsMeter j v)
    (after : a+3070*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    (v (j.h (pointAt j x k r n) t)).val = Control.Gate.limit := by
  have paid₀ := (short_arms (j:=j) l).trans after
  have early : a ≤ rankL j a n := le_self_add.trans rank_after
  have end₀ : t ≤ b := le_self_add.trans paid
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have run : MemberRun j.A (pointAt j x k r n) (rankL j a n) t :=
    (q.life _ on).during early (le_self_add.trans paid₀) end₀
  let debt := fun z => if (j.cell z).2.kind = .member then 128-(v z).val else 0
  have paidStep : Fourteen.acts j.M j.h (pointAt j x k r n) (rankL j a n) t debt := by
    intro u z l₀ r₀ fz
    have w := q.begins r l flow l₀ ((add_le_add_left r₀ _).trans paid)
    have start : (j.cell (j.h (pointAt j x k r n) u)).2.kind = .member :=
      run.live u ⟨l₀,r₀⟩
    by_cases live : (j.cell z).2.kind = .member
    · have shift := flow _ _ _ fz (run.live u ⟨l₀,r₀⟩) live
        (fun d => (q.view_sides r (by omega : n ≤ 126) ⟨early.trans l₀,r₀.trans end₀⟩ d).1)
      unfold authorizes eye at w
      have e : (v z).val = min 128 ((v (j.h (pointAt j x k r n) u)).val + 1) := by
        rw [shift,Control.Gate.clock,decide_eq_true w]
        rfl
      simp only [debt,start,live,ite_true,e]
      omega
    exact Or.inl (ite_eq_right live)
  have l0 := Fourteen.ready run.run (N:=128) (work:=debt)
    (fun z => by unfold debt;split <;> omega) paidStep (by rw [tau];norm_num;exact paid₀)
  have live : (j.cell (j.A.h (pointAt j x k r n) t)).2.kind = .member :=
    run.live t ⟨run.first,le_rfl⟩
  simp only [debt,live,ite_true] at l0
  change (v (j.A.h (pointAt j x k r n) t)).val = 128
  have cap : (v (j.A.h (pointAt j x k r n) t)).val < 129 :=
    (v _).isLt
  omega

/-- The actuator and the far rear are both charged. This preserves
the exact existing first minimum date. -/
theorem actuator_ready (r : Bool) (l : n < 62) (flow : followsMeter j v)
    (after : a+3075*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    Control.Gate.ready (eye j x k r n t) (slot j v (pointAt j x k r n) t) := by
  have now : a+3070*j.s.high ≤ t := le_trans (by gcongr;norm_num) after
  have late : rankL j a n ≤ t := le_self_add.trans ((short_arms l.le).trans now)
  have range : t ∈ Set.Icc a b := ⟨le_self_add.trans now,le_self_add.trans paid⟩
  refine ⟨q.begins r l.le flow late paid,q.saturated r l.le flow now paid,r,
    (q.earlier_sign r l.le late range.2).1.1,?_⟩
  have e := (q.arm r (by omega : n < 128) range).1
  change (v (j.h (Gap15.near j.A (pointAt j x k r n) (!r)) t)).val = _
  rw [e]
  exact q.saturated r l flow now paid

/-- In a surviving disagreement the gate authorizes every required
minimum-height move, including at the farthest used site. -/
theorem actuator (r : Bool) (l : n < 62)
    (after : a+3075*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    Control.permitted (eye j x k r n t) := by
  have range : t ∈ Set.Icc a b := ⟨le_self_add.trans after,le_self_add.trans paid⟩
  have adj : ∀ w, (eye j x k r n t).adjacent w = true :=
    fun w => (q.view_sides r (by omega : n ≤ 126) range w).1
  unfold Control.permitted eye
  rw [slot_eq (j:=j) (x:=pointAt j x k r n) (u:=t) adj]
  exact q.actuator_ready r l (meter_dense j) after paid

/-- A true marked arm has the controller's requested sign at
each of its first 63 positions once the old marks have expired. -/
theorem marked_at (r : Bool) (le : n ≤ 62) (late : a+3075*j.s.high ≤ t) (stop : t ≤ b) :
    let z := (signal j x k r n t).center
    points z.frozen r ∧ z.raise = resolve j x k a r := by
  have due : longPin j.M a n ≤ t :=
    le_self_add.trans ((short_arms (j:=j) (a:=a) le).trans (le_trans (by gcongr; norm_num) late))
  exact (long_arrival (q.measured_front r) _ le t due stop).1

/-- All interior sibling links satisfy the full frame needed
to observe the rear, in either direction. -/
theorem paired_back (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) :
    Matched (signal j x k r n t).center.toCell
      ((signal j x k r n t).side (!r)).toCell (!r) := by
  rw [(q.rear r le h).2]
  have first := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have second := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2
  exact j.open_match ((q.life _ first).live t h) ((q.life _ second).live t h)
    (q.arm r (by omega : n < 128) h).2

/-- Every arm member past the first is tested and braced on both sides. -/
theorem arm_braced (r : Bool) (le : n ≤ 126) (h : t ∈ Set.Icc a b) :
    member j.A (pointAt j x k r (n+1)) t ∧ guard j.A.M j.A.h (pointAt j x k r (n+1)) t true ∧
      Seventeen.braced (neighborsAt j.A (pointAt j x k r (n+1)) t) := by
  have on := (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2)
  have far := (Nat.lt_of_succ_lt (q.inside r (by omega : n+2 ≤ 128)).2)
  have near₀ := (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2)
  have run := q.life _ on
  obtain ⟨eq,link⟩ := q.arm (n:=n) r (by omega) h
  obtain ⟨eq₁,link₁⟩ := q.arm (n:=n+1) r (by omega) h
  have back : Gap15.near j.A (pointAt j x k r (n+1)) (!(!r)) = pointAt j x k r n := by
    have z := Gap15.back_site j.A (pointAt j x k r n) (!r)
    rw [eq] at z
    exact z
  have test := run.tests t h
  refine ⟨run.live t h,test,braced_of_links j.ground test ?_⟩
  intro side
  by_cases way : side = !r
  · rw [way]
    refine .inl ⟨?_,by rw [eq₁]; exact (q.life _ far).live t h⟩
    unfold Gap15.neighborsAt
    rw [eq₁]
    exact link₁
  have way' : side = !(!r) := by cases side <;> cases r <;> simp_all
  rw [way']
  refine .inl ⟨?_,by rw [back]; exact (q.life _ near₀).live t h⟩
  unfold Gap15.neighborsAt
  rw [back]
  exact Thirteen.swap _ _ _ link

/-- From the second upper period on, no such arm member announces its own death. -/
theorem arm_awake (r : Bool) (le : n ≤ 126) (late : a+2*j.s.high ≤ t) (stop : t ≤ b) :
    (j.A.F (j.A.h (pointAt j x k r (n+1)) t)).dying.self = false :=
  awake_of_braced (actualLives j) j.ground
    (fun _ lo hi => q.arm_braced r le ⟨lo,hi.trans stop⟩) late le_rfl

/-- Watch-depth has seen its actual neighboring member, even if
both neighboring counters started from their damaged minima. -/
theorem back_depth (r : Bool) (le : n ≤ 126)
    (late : a+4*j.s.high ≤ t) (stop : t ≤ b) :
    1 < ((j.readControl (pointAt j x k r n) t).center.2.depth (!r)).val := by
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have late' : a+2*j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]
    norm_num
    exact late
  have run := (q.life _ on).during le_self_add (le_self_add.trans late') stop
  obtain ⟨u,au,ut,_,out⟩ := run.latest late'
  have time : u ∈ Set.Icc a b := ⟨le_self_add.trans au,ut.le.trans stop⟩
  have w := j.physical (atTime j.h u) (pointAt j x k r n) _ out
  have live : (j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.kind = .member :=
    run.live t ⟨le_self_add.trans late',le_rfl⟩
  have awake := q.arm_awake r le au (ut.le.trans stop)
  change 1 < ((j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.repair.depth (!r)).val
  refine lt_of_lt_of_le ?_ (w.atLeast (by rw [live]; decide) (!r))
  refine depth_recovers _ _ ⟨⟨(q.rear r le time).1,not_end (q.paired_back r le time)⟩,?_⟩
  have next := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2
  have eq := (q.arm (n:=n) r (by omega) time).1
  have peer : member j.A (Gap15.near j.A (pointAt j x k r n) (!r)) u := by
    rw [eq]
    exact (q.life _ next).live u time
  obtain ⟨_,seen⟩ := j.contact_at (x:=pointAt j x k r n) (r:= !r) ((q.life _ on).live u time)
    peer ((q.life _ on).tests u time)
  change ((j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h u)
    (pointAt j x k r n)))).side (!r)).2.death.dying = false
  rw [seen,eq]
  exact awake

/-- Every measured pair has a true signed height step.
The result concerns ordinary ages, so there is no hidden wrap. -/
theorem pitch (r : Bool) (le : n ≤ 125) (h : t ∈ Set.Icc a b) :
    let z := signal j x k r n t
    let v := up j x k a r t
    (v (n+1) = v n + 1 ∨ v n = v (n+1)+1) ∧
    ∀ d, jump d z.center.toCell (z.side (!r)).toCell =
      signed d (axis (plate j x t (tooth k r (n+1)))) -
      signed d (axis (plate j x t (tooth k r n))) := by
  have left := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have right := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2
  have paired := (q.arm r (by omega : n < 128) h).2
  have budget := age_span (sibling_offset paired) (q.low _ h _ left) (q.low _ h _ right)
  have m : Matched (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) (!r) :=
    j.open_match ((q.life _ left).live t h) ((q.life _ right).live t h) paired
  have range := q.range
  constructor
  · have dist := joined_heightOn (s:=j.s) m (represents_self _) (represents_self _)
      (by omega) (by omega) paired
    simp only [up,signed,axis]
    split <;> omega
  intro d
  rw [(q.rear r (by omega : n ≤ 126) h).2]
  change jump d (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) = _
  exact jump_liftOn (s:=j.s) (represents_self _) (represents_self _) (by omega) (by omega)

/-- Both physical arms have the unit slopes of the §17.2
local correction argument. -/
theorem incline (r : Bool) (h : t ∈ Set.Icc a b) :
    slope (up j x k a r t) 62 :=
  fun _ le => (q.pitch r (by omega) h).1

/-- A predecessor inside the shoulder has the reverse height difference. -/
theorem forward_pitch (r : Bool) (le : n ≤ 125) (h : t ∈ Set.Icc a b) :
    let z := signal j x k r (n+1) t
    let v := up j x k a r t
    jump (resolve j x k a r) z.center.toCell (z.side r).toCell = v n - v (n+1) := by
  have left := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have right := Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 128)).2
  have paired := (q.arm r (by omega : n < 128) h).2
  have budget := age_span (sibling_offset paired) (q.low _ h _ left) (q.low _ h _ right)
  have range := q.range
  dsimp only
  rw [(q.fore r (by omega : n ≤ 126) h).2]
  change jump _ (plate j x t (tooth k r (n+1))) (plate j x t (tooth k r n)) = _
  exact jump_liftOn (s:=j.s) (represents_self _) (represents_self _) (by omega) (by omega)

/-- At any actual service read yielding a height minimum,
the forward side supplies both a positive height difference
and the remaining mark or the genuine strict discrepancy. -/
theorem fore_ready (r : Bool) (le : n < 62)
    (late : a+3075*j.s.high ≤ t) (stop : t ≤ b)
    (ready : Seventeen.fits (up j x k a r t) n) :
    let z := signal j x k r n t
    Matched z.center.toCell (z.side r).toCell r ∧
    0 < jump z.center.raise z.center.toCell (z.side r).toCell ∧
    (1 < jump z.center.raise z.center.toCell (z.side r).toCell ∨ agreesAt z.center (z.side r)) := by
  have h : t ∈ Set.Icc a b := ⟨le_self_add.trans late,stop⟩
  dsimp only
  rw [(q.marked_at r le.le late stop).2]
  cases n with
  | zero =>
    rw [(q.tip r h).2]
    have jump := q.inclined h r
    exact ⟨(q.face r h).2.1,lt_of_lt_of_le (by decide : (0:ℤ)<3) jump,
      Or.inl (lt_of_lt_of_le (by decide : (1:ℤ)<3) jump)⟩
  | succ n =>
    rw [q.forward_pitch r (by omega : n ≤ 125) h]
    obtain ⟨_,above⟩ := ready
    have higher : up j x k a r t (n+1) < up j x k a r t n := by simpa using above
    refine ⟨?_,sub_pos.mpr higher,Or.inr ?_⟩
    · have pair := Seventeen.reversed (q.paired_back r (by omega : n ≤ 126) h)
      rw [Bool.not_not,(q.rear r (by omega : n ≤ 126) h).2] at pair
      rw [(q.fore r (by omega : n ≤ 126) h).2]
      exact pair
    rw [(q.fore r (by omega : n ≤ 126) h).2]
    have marked := q.marked_at r (by omega : n ≤ 62) late stop
    refine ⟨?_,marked.2.trans (q.marked_at r le.le late stop).2.symm⟩
    change ((signal j x k r n t).center.frozen.val) ≠ 0
    have p := marked.1
    unfold points at p
    split at p <;> omega

/-- No abstract fairness or precomputed clock action is needed
at a strict minimum on either surviving arm. -/
theorem minimum_acts (r : Bool) (le : n < 62)
    (late : a+3075*j.s.high ≤ t) (stop : t ≤ b)
    (ready : Seventeen.fits (up j x k a r t) n) :
    moves (signal j x k r n t) (j.readControl (pointAt j x k r n) t).center.2.depth := by
  have h : t ∈ Set.Icc a b := ⟨le_self_add.trans late,stop⟩
  have mr := q.marked_at r le.le late stop
  have ms := q.marked_at r (n:=n+1) le late stop
  obtain ⟨front,z,l⟩ := q.fore_ready r le late stop ready
  have lag : a+4*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late
  refine ⟨r,mr.1,?_,q.back_depth r (by omega) lag stop,?_,?_,?_,z,l⟩
  · rw [(q.rear r (by omega : n ≤ 126) h).2]
    exact ms.1
  · intro w
    refine ⟨(q.view_sides r (by omega : n ≤ 126) h w).1,?_⟩
    rcases show w = r ∨ w = (!r) by cases w <;> cases r <;> decide with e|e
    · rw [e]; exact front
    · rw [e]; exact q.paired_back r (by omega) h
  · rw [(q.rear r (by omega : n ≤ 126) h).2]
    refine ⟨?_,ms.2.trans mr.2.symm⟩
    change (signal j x k r (n+1) t).center.frozen.val ≠ 0
    have p := ms.1
    unfold points at p
    split at p <;> omega
  · rw [mr.2]
    have slope := q.incline r h n le
    rw [(q.pitch r (by omega : n ≤ 125) h).2]
    change up j x k a r t (n+1) - up j x k a r t n = 1
    have := ready.1
    omega

/-- Exact integer-height output of one real write. There is no
remaining March term once the existing mark is visible. -/
theorem produced (r : Bool) (le : n ≤ 62) (late : a+3075*j.s.high ≤ u)
    (time : u ≤ t) (stop : t ≤ b)
    (op : producedAt j.A (pointAt j x k r n) u t) :
    let active := moves (signal j x k r n u) (j.readControl (pointAt j x k r n) u).center.2.depth ∧
      Control.permitted (j.readControl (pointAt j x k r n) u)
    (active → up j x k a r t n = up j x k a r u n+2) ∧
    (¬active → up j x k a r t n = up j x k a r u n) := by
  let y := pointAt j x k r n
  have w := j.physical (atTime j.h u) y _ op
  have l : a ≤ u := le_self_add.trans late
  have first : u ∈ Set.Icc a b := ⟨l,time.trans stop⟩
  have last : t ∈ Set.Icc a b := ⟨l.trans time,stop⟩
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have run := q.life _ on
  have exposed := q.marked_at r le late first.2
  have lock : (signal j x k r n u).center.frozen.val ≠ 0 := by
    have := exposed.1
    unfold points at this
    split at this <;> omega
  have eq : (plate j x t (tooth k r n)).age = Control.rephase (j.readControl y u) :=
    frozen_age w (run.live u first) (run.live t last) lock
  rw [Control.rephase,split_updateL] at eq
  change (plate j x t (tooth k r n)).age =
    if moves (signal j x k r n u) (j.readControl y u).center.2.depth ∧ Control.permitted (j.readControl y u) then
      adjust (plate j x u (tooth k r n)).age (sign (signal j x k r n u).center.raise)
    else (plate j x u (tooth k r n)).age at eq
  dsimp only
  unfold up
  rw [q.placed _ on last,q.placed _ on first]
  constructor
  · intro active
    rw [ite_eq_left active,exposed.2] at eq
    have jump := age_move q.range (q.low u first _ on) (q.low t last _ on) _ eq
    cases e : resolve j x k a r <;> rw [e] at jump <;> simp [signed,sign] at jump ⊢ <;> omega
  intro off
  rw [ite_eq_right off] at eq
  rw [eq]

/-- An actual observation in a correction arm cannot have
fallen, once the last stale write has cleared. -/
theorem grows (r : Bool) (le : n ≤ 62)
    (settled : a+3075*j.s.high+j.s.high ≤ u) (first : u ≤ t) (last : t ≤ b) :
    up j x k a r u n ≤ up j x k a r t n := by
  let y := pointAt j x k r n
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 128)).2
  have start : a ≤ u := le_self_add.trans (le_self_add.trans settled)
  have run := (q.life _ on).during start first last
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have same (s w : Time) (eq : j.A.h y s = j.A.h y w) :
      up j x k a r s n = up j x k a r w n := by
    have h := congrArg (fun z => (j.A.F z).toCell) eq
    change plate j x s (tooth k r n) = plate j x w (tooth k r n) at h
    rw [up,up,h]
  have all (m : ℕ) (lim : m ≤ g.n) :
      up j x k a r u n ≤ up j x k a r (g.date m) n := by
    induction m with
    | zero => rw [g.first]
    | succ m ih =>
      refine (ih (Nat.le_of_succ_le lim)).trans ?_
      by_cases e : j.A.h y (g.date (m+1)) = j.A.h y (g.date m)
      · exact (same _ _ e).symm.le
      obtain ⟨w,hit,agree⟩ := PairGrid.active (A:=j.A) g run lim e
      have late : a+3075*j.s.high ≤ w := le_of_add_le_add_right
        (settled.trans ((g.point lim).1.trans hit.short.le))
      have p := q.produced r le late hit.before.le ((g.point lim).2.1.trans last) hit.called
      rw [←same _ _ agree]
      by_cases change : moves (signal j x k r n w)
          (j.readControl (pointAt j x k r n) w).center.2.depth ∧
          Control.permitted (j.readControl (pointAt j x k r n) w)
      · rw [p.1 change]
        omega
      · exact (p.2 change).symm.le
  have h := all g.n le_rfl
  rwa [g.last] at h

/-- Each pair of upper periods gives one unit of progress
unless the computed cap has already been reached. -/
theorem floor_at (r : Bool) (settled : a+3075*j.s.high+j.s.high ≤ u)
    (m : ℕ) (done : reachTick j u m ≤ t) (tail : t+266*j.s.high ≤ b) :
    let far := up j x k a r u 62
    ∀ i : ℕ, i ≤ 62 → min (far - 62 + m) (far + 62 - i) ≤ up j x k a r t i := by
  have start : a ≤ u := le_self_add.trans (le_self_add.trans settled)
  dsimp only
  induction m generalizing t with
  | zero =>
    have last : t ≤ b := le_self_add.trans tail
    have ut : u ≤ t := le_self_add.trans done
    have f := q.grows r (n:=62) le_rfl settled ut last
    intro i il
    have z := floor_height (q.incline r ⟨start.trans ut,last⟩) il
    omega
  | succ m ih =>
    have last : t ≤ b := le_self_add.trans tail
    intro i il
    have ut : u ≤ t := le_self_add.trans done
    have far := q.grows r (n:=62) le_rfl settled ut last
    by_cases top : i=62
    · subst i; omega
    have ir : i < 62 := by omega
    have advance : reachTick j u m + 2*j.s.high ≤ t := by
      simpa only [reachTick,Nat.cast_succ,add_mul,one_mul,←add_assoc] using done
    have next : u ≤ reachTick j u m := le_self_add
    have line := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : i ≤ 128)).2)
    have run := line.during (start.trans next) (le_self_add.trans advance) last
    obtain ⟨w,go,before,_,op⟩ := run.latest advance
    have paid := (add_le_add_left before.le _).trans tail
    have low := ih go paid
    have ow := next.trans go
    have later : a+3075*j.s.high ≤ w := (le_self_add.trans settled).trans ow
    have eq := q.produced r il later before.le last op
    have law := q.grows r il (settled.trans ow) before.le last
    by_contra! breach
    have short : up j x k a r w i < min
        (up j x k a r u 62-62+(m:ℤ)+1) (up j x k a r u 62+62-i) := by omega
    have fit := obligatedL (q.incline r ⟨start.trans ow,before.le.trans last⟩) ir low short
    have act := eq.1 ⟨q.minimum_acts r ir later (before.le.trans last) fit,
      q.actuator r ir later paid⟩
    have := low i il
    omega

/-- A 124-step correction budget after stabilization forces
the low signed end to its full cap from the paid anchor at
any selected date with enough subsequent opportunity. -/
theorem raised (r : Bool) (settled : a+3075*j.s.high+j.s.high ≤ u)
    (last : u+248*j.s.high+266*j.s.high ≤ b) :
    up j x k a r u 62 + 62 ≤ up j x k a r b 0 := by
  have fit : reachTick j u 124 ≤ u+248*j.s.high := by
    rw [reachTick]
    norm_num
    exact le_of_eq (by ring)
  have h := q.floor_at r settled 124 fit last 0 (by decide)
  have keep := q.grows r (n:=0) (by decide)
    (settled.trans (le_self_add : u ≤ u+248*j.s.high)) (le_self_add.trans last) le_rfl
  omega

/-- The two tips cannot both advance that far if the outer
clocks have compatible ages. No join in the previous dwell
or prescribed sequence of corrections is assumed. -/
theorem cannot_fit (settled : a+3075*j.s.high+j.s.high ≤ u)
    (last : u+248*j.s.high+266*j.s.high ≤ b) :
    up j x k a true u 62 + up j x k a false u 62 < -125 := by
  have l := q.raised true settled last
  have r := q.raised false settled last
  have full : b ∈ Set.Icc a b := ⟨le_self_add.trans q.span,le_rfl⟩
  have gap := q.separate full
  have h := q.stable full
  dsimp only at h gap
  have end₀ : up j x k a true b 0 + up j x k a false b 0 ≤ -3 := by
    by_cases c : axis (plate j x a k) < axis (plate j x a (k+1)) <;>
      simp [up,signed,resolve,c,tooth] <;> omega
  omega

/-- At every time left after the stale read and allowing the
last 248 H for correction plus 266 H for the two non-decay guards, the two shoulders must violate the
ordinary 125-step height bound. -/
theorem excessive (settled : a+3076*j.s.high ≤ u)
    (last : u+248*j.s.high+266*j.s.high ≤ b) :
    125 < |axis (plate j x u (k-62))-axis (plate j x u (k+63))| := by
  have now := q.cannot_fit (u:=u) (le_trans (le_of_eq (by ring)) settled) last
  rw [abs_eq_max_neg]
  by_cases e : axis (plate j x a k) < axis (plate j x a (k+1)) <;>
    simp [up,signed,resolve,e,tooth,add_assoc] at now <;> omega

/-- Any actual disagreement that survives the whole charged
correction interval violates interpolation at one particular
observation, with no guessed orientation or mark values. -/
theorem sample :
    let u := a+3076*j.s.high
    125 < |axis (plate j x u (k-62))-axis (plate j x u (k+63))| := by
  refine q.excessive le_rfl (le_trans ?_ q.span)
  exact le_of_eq (by ring)

end Long
end
end Gacs.Paper.Frontier.Stage.Chain
#print axioms Gacs.Paper.Frontier.Stage.Chain.Long.sample
