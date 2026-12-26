module

public import Wait.Reach

/-! CLAUDE_1, 22 December 2026. §17.5. The flank lemmas of Span22 (Flank, Temperature, Rate), for a
single patch of three hundred pitches: only the columns of the patch have to be clean. The rest of
the row may be hit meanwhile. The proofs are those of Span22, with the row data replaced by patch data. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

namespace Flank
open Impact Spine Stage.RecoveryWindow Spread
variable {w s p : Time} {d : Bool}

/-- A patch around the i-th pitch from the end d, clean on [a,t], with its members at t. -/
structure Side (j : MachineStage g) (o : ℤ) (d : Bool) (i : ℕ) (a t : Time) : Prop where
  left : 1000 ≤ i
  right : i+1000 ≤ j.s.Q/2
  floor : 4*j.s.high ≤ a
  slices : ∀ k, Stage.around i 300 k → Slices j.A o (P j o d k) d a t
  tests : ∀ k, Stage.around i 300 k → ∀ u v, a ≤ u → u ≤ v → v ≤ t → FrontTests j.A (P j o d k) u v
  seen : ∀ k, Stage.around i 300 k → belonging j.A o (P j o d k) t
  safe : ∀ k, Stage.around i 300 k → ∀ z ∈ Set.Icc a t,
    Fourteen.guard j.M j.h (P j o d k) z true

namespace Side
variable (ed : Side j o d i a t)
include ed

theorem geom (loc : Stage.around i 300 k) : k < j.s.Q ∧ sector j.s o (P j o d k) d := by
  have mid := ed.right
  unfold Stage.around at loc
  have bound : k < j.s.Q := by omega
  refine ⟨bound, (sectorIndex bound).mpr ?_⟩
  cases d <;> simp [Twelve.center] <;> omega

theorem strips (loc : Stage.around i 300 k) : Slices j.A o (P j o d k) d a t := ed.slices k loc

theorem guarded (loc : Stage.around (Spine.edge j.s d i) 64 m) (date : c ∈ Set.Icc a t) :
    Fourteen.guard j.M j.h (pitch j o m) c true := by
  have l := ed.left
  have r := ed.right
  unfold Stage.around at loc
  cases d
  · simp only [Spine.edge,Bool.false_eq_true,↓reduceIte] at loc
    have h := ed.safe (j.s.Q-1-m) (by unfold Stage.around; omega) c date
    simpa only [P,Spine.edge,Bool.false_eq_true,↓reduceIte,
      show j.s.Q-1-(j.s.Q-1-m)=m by omega] using h
  simp only [Spine.edge,ite_true] at loc
  exact ed.safe m (by unfold Stage.around; omega) c date

theorem later (loc : Stage.around i 300 k) (start : a ≤ v) (done : v ≤ t) :
    ∃ p ≤ t, v ≤ p ∧ p ≤ v+4000000000*j.s.high ∧ belonging j.A o (P j o d k) p := by
  have yes := ed.seen k loc
  rcases le_total t (v+4000000000*j.s.high) with h|h
  · exact ⟨t,le_rfl,done,h,yes⟩
  obtain ⟨u,l,r,mem⟩ := Slices.earlier (strips ed loc) (j.slice_bound (Sprout.funds j)) yes start h
  exact ⟨u,r.trans h,l.le,r,mem⟩

theorem front (loc : Stage.around i 300 k) (start : a ≤ u) (length : u ≤ v) (done : v ≤ t) :
    FrontTests j.A (P j o d k) u v := ed.tests k loc u v start length done

theorem actual (floor : a+20000000000*j.s.high ≤ s)
    (hot : cost j o d i s t)
    (early : s ≤ v+132000000*j.s.high) (late : v ≤ s+131000000*j.s.high)
    (done : v ≤ t) (loc : Stage.around i 65 m) :
    belonging j.A o (P j o d m) v ∧ j.contact (P j o d m) d v := by
  have pos := Damage.positive j.s
  have mid := ed.right
  have i0 := ed.left
  have room : a + 3320000000*j.s.high ≤ v := by
    rify at floor early pos ⊢;linarith only [floor,early,pos]
  have av := le_self_add.trans room
  obtain ⟨delay,eq⟩ := exists_add_of_le room
  let c := a + delay
  have cut : c+3320000000*j.s.high = v := by unfold c;rw [add_right_comm _ delay,←eq]
  have start : a ≤ c := le_self_add
  have cv : c ≤ v := le_self_add.trans cut.le
  have zone (k : ℕ) (left : i ≤ k+110) (right : k ≤ i+65) (p : Time)
      (stop : p ≤ t) (vp : v ≤ p) (short : p ≤ v+4000000000*j.s.high) :
      Spine.Zone (g:=g) j o (P j o d k) d c p := by
    have span : p ≤ c+11000000000*j.s.high := by
      apply short.trans
      rw [←cut,add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    refine ⟨strips ed (by unfold Stage.around; omega) start (cv.trans vp) stop span,?_,?_⟩
    · intro l lim;rw [step _ _ _ _ _ (by omega)];exact front ed (by unfold Stage.around;omega) start (cv.trans vp) stop
    intro l lim z date
    rw [step _ _ _ _ _ (by omega)]
    have zc := date.1
    have zp := date.2
    apply hot _ (by unfold Stage.around;omega) z _ _ (zp.trans stop)
    · rify at cut pos early zc ⊢;linarith only [cut,pos,early,zc]
    · rify at pos short late zp ⊢;linarith only [pos,short,late,zp]
  unfold Stage.around at loc
  obtain ⟨p,stop,vp,short,present⟩ := later ed (k:=i-110) (by unfold Stage.around;omega) av done
  have stand := zone (i-110) (by omega) (by omega) p stop vp short
  have warm : beginRim j.s c ≤ v :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 3320000000) zero_le) _).trans cut.le
  have mem : belonging j.A o (Spine.site j (P j o d (i-110)) d 0) p := by
    rw [step _ _ _ _ _ (by omega),Nat.add_zero];exact present
  obtain ⟨n,proof⟩ := stand.tests.classify (j.protocol (Sprout.funds j)) j.clearClock j.orders
    (i:=0) (by decide) ((geared j.s c).trans_le (warm.trans vp)) le_rfl mem
  have cnt : n ≤ 43 := proof.limited
  obtain ⟨l,_,endAt,there⟩ := alongLine stand.tests stand.safe proof (by omega) le_rfl warm vp
  have lim := proof.distance.1
  rw [step _ _ _ _ _ (by omega)] at there
  have forward (k : ℕ) (left : i ≤ k+110) (right : k ≤ i+65)
      (member : belonging j.A o (P j o d k) v) :
      belonging j.A o (P j o d (k+1)) v ∧ j.contact (P j o d k) d v := by
    obtain ⟨r,endR,vr,shortR,act⟩ := later ed (k:=k+1) (by unfold Stage.around;omega) av done
    have Z := zone k left right r endR vr shortR
    have low := (warmCharge j.s c 44).trans ((paidBefore j.s c le_rfl).trans cut.le)
    rw [←step j o d k 1 (by omega)] at act
    obtain ⟨q,claim⟩ := Z.tests.classify (j.protocol (Sprout.funds j)) j.clearClock
      j.orders (i:=1) (by decide) ((geared j.s c).trans_le (low.trans vr)) le_rfl act
    have bound : q ≤ 1+43 := claim.limited
    have use := inwardPaid (i:=0) Z (by omega) le_rfl claim v
      ⟨(paidBefore _ _ (by omega)).trans cut.le,vr⟩
    rw [step _ _ _ _ _ (by omega),step _ _ _ _ _ (by omega),Nat.add_zero] at use
    exact use member
  have upto : ∀ k, i-110+l ≤ k → k ≤ m → belonging j.A o (P j o d k) v := by
    intro k lo
    induction k,lo using Nat.le_induction with
    | base => exact fun _ => there
    | succ k hk ih =>
      intro km
      exact (forward k (by omega) (by omega) (ih (by omega))).1
  have here := upto m (by omega) le_rfl
  exact ⟨here,(forward m (by omega) (by omega) here).2⟩


theorem ordinary (floor : a+20000000000*j.s.high ≤ s)
    (hot : cost j o d i s t)
    (early : s ≤ v+132000000*j.s.high) (late : v ≤ s+131000000*j.s.high)
    (done : v ≤ t) (loc : Stage.around (Spine.edge j.s d i) 64 m) :
    belonging j.A o (pitch j o m) v ∧ j.contact (pitch j o m) true v := by
  have l := ed.left
  have r := ed.right
  cases d
  · unfold Stage.around Spine.edge at loc
    simp only [Bool.false_eq_true,↓reduceIte] at loc
    have reverse (k) (atK : Stage.around i 65 k) :=
      actual ed floor hot early late done atK
    have me := reverse (j.s.Q-1-m) (by unfold Stage.around;omega)
    have peer := reverse (j.s.Q-1-(m+1)) (by unfold Stage.around;omega)
    simp only [P,Spine.edge,Bool.false_eq_true,↓reduceIte,
      show j.s.Q-1-(j.s.Q-1-m)=m by omega] at me
    simp only [P,Spine.edge,Bool.false_eq_true,↓reduceIte,
      show j.s.Q-1-(j.s.Q-1-(m+1))=m+1 by omega] at peer
    exact ⟨me.1, opposite_contact.mp (by rw [show Gap15.near j.A (pitch j o m) true = pitch j o (m+1) from forward_site _ _ _];exact peer.2)⟩
  simp only [Spine.edge,ite_true] at loc
  exact actual ed floor hot early late done (m:=m) (by unfold Stage.around at *;omega)

end Side

namespace Side

theorem adjacent (ed : Side j o d i a t) (loc : Stage.around i 300 k)
    (start : a ≤ u) (span : v = u+11000000000*j.s.high) (stop : v ≤ t)
    (left : m ≤ 1) (right : n ≤ 1)
    (first : u+6600000000*j.s.high ≤ s) (last : s ≤ v)
    (first' : u+6600000000*j.s.high ≤ z) (last' : z ≤ v)
    (here : belonging j.A o (P j o d (k+m)) s)
    (there : belonging j.A o (P j o d (k+n)) z) :
    Phase.phase j (P j o d (k+m)) s ≤ Phase.phase j (P j o d (k+n)) z + 270000000000000 := by
  have fit := (geom ed loc).1
  have rightSide := ed.right
  have bounds := loc
  unfold Stage.around at bounds
  have eq₁ : (ray j.s (P j o d k) d).place m = P j o d (k+m) := step j o d k m (by omega)
  have eq₂ : (ray j.s (P j o d k) d).place n = P j o d (k+n) := step j o d k n (by omega)
  rw [←eq₁] at here
  rw [←eq₂] at there
  rw [←eq₁,←eq₂]
  exact RimPair.actual (ed.slices k loc start (le_self_add.trans span.ge) stop span.le) left right
    first last first' last' here there

private theorem add_step {A B C n : ℕ} (a : A ≤ B+(n+1)*270000000000000)
    (b : B ≤ C+270000000000000) : A ≤ C+(n+1+1)*270000000000000 := by omega

/-- Compare observations at distinct pitches and possibly distinct dates.
Each intermediate pitch needs a single real member in the same interval. -/
theorem traverse (ed : Side j o d i a t)
    (start : a ≤ u) (span : v = u+11000000000*j.s.high) (stop : v ≤ t)
    (first : u+6600000000*j.s.high ≤ s) (last : s ≤ v)
    (here : belonging j.A o (P j o d i) s)
    (limit : n ≤ 200) (loc : Stage.around i n k)
    (first' : u+6600000000*j.s.high ≤ z) (last' : z ≤ v)
    (there : belonging j.A o (P j o d k) z) :
    Phase.phase j (P j o d i) s ≤ Phase.phase j (P j o d k) z + (n+1)*270000000000000 := by
  have middle (m : ℕ) (range : Stage.around i 300 m) :
      ∃ p, u+6600000000*j.s.high ≤ p ∧ p ≤ v ∧ belonging j.A o (P j o d m) p := by
    obtain ⟨p,_,beginAt,done,mem⟩ := later ed range (start.trans le_self_add) (first.trans (last.trans stop))
    refine ⟨p,beginAt,?_,mem⟩
    have h := Damage.positive j.s
    rify at done h span ⊢
    linarith only [done,h,span]
  unfold Stage.around at loc
  induction n generalizing k z with
  | zero =>
    have l : k = i := by omega
    subst k
    exact adjacent ed (k:=i) (by unfold Stage.around; omega) start span stop
      (m:=0) (n:=0) (by decide) (by decide) first last first' last' here there
  | succ n ih =>
    rcases lt_trichotomy k i with lt|eq|gt
    · obtain ⟨p,beg,fin,mem⟩ := middle (k+1) (by unfold Stage.around;omega)
      have one := ih (k:=k+1) (by omega) (by omega) beg fin mem
      have two := adjacent ed (k:=k) (by unfold Stage.around;omega) start span stop
        (m:=1) (n:=0) le_rfl (by decide) beg fin first' last' mem there
      exact add_step one two
    · have one := ih (k:=k) (by omega) (by omega) first' last' there
      exact add_step one (Nat.le_add_right _ _)
    obtain ⟨p,beg,fin,mem⟩ := middle (k-1) (by unfold Stage.around;omega)
    have one := ih (k:=k-1) (by omega) (by omega) beg fin mem
    have succ : k-1+1 = k := by omega
    have two := adjacent ed (k:=k-1) (by unfold Stage.around;omega) start span stop
      (m:=0) (n:=1) (by decide) le_rfl beg fin first' last' mem (by rw [succ]; exact there)
    rw [succ] at two
    exact add_step one two

theorem young (ed : Side j o d i a t)
    (floor : a+20000000000*j.s.high ≤ s) (done : s ≤ t)
    (here : belonging j.A o (P j o d i) s)
    (hot : j.s.Q ≤ 8*Phase.phase j (P j o d i) s)
    (loc : Stage.around i 200 k) (early : s ≤ z+4200000000*j.s.high)
    (late : z ≤ s+4200000000*j.s.high) (endAt : z ≤ t)
    (there : belonging j.A o (P j o d k) z) :
    posAge j (P j o d k) z < j.s.U-1 := by
  let v := max s z
  have sv : s ≤ v := le_max_left _ _
  have zv : z ≤ v := le_max_right _ _
  have stop : v ≤ t := max_le done endAt
  have vs : v ≤ s+4200000000*j.s.high := max_le le_self_add late
  have vz : v ≤ z+4200000000*j.s.high := max_le early le_self_add
  have h := Damage.positive j.s
  have base : 11000000000*j.s.high ≤ v :=
    (mul_le_mul_of_nonneg_right (by norm_num : (11000000000:Time) ≤ 20000000000) zero_le).trans
      (le_add_self.trans (floor.trans sv))
  obtain ⟨u,span⟩ := exists_add_of_le base
  rw [add_comm] at span
  have start : a ≤ u := by rify at h floor sv span ⊢;linarith only [h,floor,sv,span]
  have first : u+6600000000*j.s.high ≤ s := by rify at h vs span ⊢;linarith only [h,vs,span]
  have first' : u+6600000000*j.s.high ≤ z := by rify at h vz span ⊢;linarith only [h,vz,span]
  have price := traverse ed start span stop first sv here le_rfl loc first' zv there
  have bound := scale_room j
  change _ ≤ min (posAge j (P j o d k) z) (j.s.U-posAge j (P j o d k) z)+_ at price
  omega

theorem paid (ed : Side j o d i a t)
    (floor : a+20000000000*j.s.high ≤ s) (done : s ≤ t)
    (here : belonging j.A o (P j o d i) s)
    (hot : j.s.Q ≤ 8*Phase.phase j (P j o d i) s) :
    cost j o d i s t := by
  intro k loc z early late endAt there
  exact Stage.paid_young there.2 (young ed floor done here hot loc early late endAt there)

open Pace

theorem allowed (ed : Side j o d i a t) :
    Stage.inside j.s (Spine.edge j.s d i) Twelve.reach := by
  have l := ed.left
  have r := ed.right
  cases d <;> simp only [Stage.inside,Spine.edge, Bool.false_eq_true, ↓reduceIte,Twelve.reach,delta] <;> omega

theorem thawed (ed : Side j o d i a t)
    (floor : a+20000000000*j.s.high ≤ s) (good : cost j o d i s t)
    (early : s ≤ v+131000000*j.s.high) (late : v ≤ s+131000000*j.s.high) (done : v ≤ t) :
    (j.A.F (j.A.h (P j o d i) v)).frozen.val = 0 := by
  have pos := Damage.positive j.s
  have origin : a+3000*j.s.high ≤ v := by
    rify at floor early pos ⊢; linarith only [floor,early,pos]
  have base : 3000*j.s.high ≤ v := le_add_self.trans origin
  obtain ⟨u,span⟩ := exists_add_of_le base
  rw [add_comm] at span
  have uv : u ≤ v := le_self_add.trans span.ge
  have au : a ≤ u := by rify at span origin ⊢;linarith only [span,origin]
  have long : j.pinTime u Twelve.reach ≤ v := by
    change u + (((21:ℕ):Time)*tau (128+1) j.s.high+((42:ℕ):Time)*tau 1 j.s.high) ≤ v
    norm_num [tau]
    rify at span pos ⊢;linarith only [span,pos]
  have on := allowed ed
  have site (m) (loc : Stage.around (Spine.edge j.s d i) 64 m) : m < j.s.Q := by
    have l := ed.left
    have r := ed.right
    unfold Stage.around at loc
    cases d <;> simp only [Spine.edge, Bool.false_eq_true, ↓reduceIte] at loc <;> omega
  have row (m) (loc : Stage.around (Spine.edge j.s d i) 64 m) (z) (date : z ∈ Set.Icc u v) :=
    ordinary ed floor good (v:=z)
      (by have h := date.1; rify at h early span pos ⊢;linarith only [h,early,span,pos])
      (date.2.trans late) (date.2.trans done) loc
  have run (m) (loc : Stage.around (Spine.edge j.s d i) 64 m) : MemberRun j.A (pitch j o m) u v :=
    ⟨j.ground,uv,fun z date => (row m loc z date).1.2,
      fun _ date => guarded ed loc ⟨au.trans date.1,date.2.trans done⟩⟩
  have freed (r : Bool) :
      ¬shortPin r Twelve.reach (j.A.F (j.h (P j o d i) v)).frozen := by
    have no := j.rear_empty (r:=r) (fun m => pitch j o (pitchSide (Spine.edge j.s d i) r m))
      long (fun m l => run _ (pitchSide.around_center (k:=m) r (by unfold Twelve.reach delta at l;omega)))
      (fun _ l => pitchSide.reach on r l)
      (fun _ l _ d => reverseLinks on (fun m loc => (row m loc _ d).2) r l)
    simpa only [pitchSide,Nat.sub_zero,Nat.add_zero,ite_self] using no
  exact Stage.thaw (freed false) (freed true)

theorem localRate (ed : Side j o d i a t)
    (floor : a+20000000000*j.s.high ≤ s) (done : s ≤ t)
    (here : belonging j.A o (P j o d i) s)
    (hot : j.s.Q ≤ 8*Phase.phase j (P j o d i) s) :
    LocalRate j o (P j o d i) s t := by
  intro u v uv vt su vs vu
  unfold Pace.block at su vs vu
  have pos := Damage.positive j.s
  have good := paid ed floor done here hot
  have loc : Stage.around (Spine.edge j.s d i) 64 (Spine.edge j.s d i) := by unfold Stage.around;omega
  have early (z) (date : z ∈ Set.Icc u v) : s ≤ z+131000000*j.s.high :=
    su.trans (add_le_add_left date.1 _)
  have late (z) (date : z ∈ Set.Icc u v) : z ≤ s+131000000*j.s.high := date.2.trans vs
  have inTime (z) (date : z ∈ Set.Icc u v) := date.2.trans vt
  have seen (z) (date : z ∈ Set.Icc u v) :=
    (ordinary ed floor good (v:=z) (by have h := early z date;rify at h pos ⊢;linarith only [h,pos])
      (late z date) (inTime z date) loc).1
  have run : MemberRun j.A (P j o d i) u v := by
    refine ⟨j.ground,uv,fun z date => (seen z date).2,?_⟩
    intro z date
    refine guarded ed loc ⟨?_,inTime z date⟩
    have h := early z date
    rify at h floor pos ⊢;linarith only [h,floor,pos]
  have free (z) (date : z ∈ Set.Icc u v) :=
    thawed ed floor good (early z date) (late z date) (inTime z date)
  refine ⟨seen u ⟨le_rfl,uv⟩,seen v ⟨uv,le_rfl⟩,Pace.ordered run free ?_,
    MailTime.Coil.paceRate run free vu⟩
  intro z date
  exact young ed floor done here hot (by unfold Stage.around;omega)
    (by have h := early z date;rify at h pos ⊢;linarith only [h,pos])
    (by have h := late z date;rify at h pos ⊢;linarith only [h,pos])
    (inTime z date) (seen z date)


end Side
end Flank
end
end Gacs.Paper.Frontier.Cradle.Glass.Phase

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Phase.Flank.Side.localRate
