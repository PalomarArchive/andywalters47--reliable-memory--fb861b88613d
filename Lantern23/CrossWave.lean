module

public import Lantern23.HighSea

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage Stage.Doom Stage.Ballot
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {r : Row j e} {b d t a : Time} {X : ℤ}

namespace HighSea.ReadEnd
variable {p : Slot r init} {V u h w : Time} {i k n : ℕ}
abbrev pt (p : Slot r init) (i : ℕ) := Nineteen.place j.s p.p.y i
abbrev site (p : Slot r init) (i : ℕ) (t : Time) := j.data (pt p i) t

/-- Exactly the local evidence available for the update. -/
structure Late (j : MachineStage g) (l : Ten.Input (Control.S j.s))
    (d : Control.D j.s) (i : ℕ) : Prop where
  follows : Control.Follows l d
  was : l.center.2.kind = .member
  now : d.kind = .member
  addr : l.center.2.core.val.addr.val = i
  post : j.s.process + 21 ≤ l.center.2.core.val.age.val
  pre : l.center.2.core.val.age.val < j.s.U-1

variable (q : ReadEnd p h V)
include q
theorem call (on : i < j.s.Q) (earliest : h+2*j.s.high ≤ t) (stop : t ≤ V) :
    ∃ u, u ∈ Set.Ico h t ∧ t < u+2*j.s.high ∧
    Beacon.Contact j p.p.y u i ∧
    Late j (j.inputAt (pt p i) u) (site p i t) i := by
  obtain ⟨life,more⟩ := q.window i on
  have prev : h+j.M.P.upper ≤ t := by
    rw [two_mul,←add_assoc] at earliest
    exact le_self_add.trans earliest
  have up : Fourteen.up j.M j.h (pt p i) t := fun _ l k =>
    life.run.occupied _ (le_of_add_le_add_right (prev.trans k)) (l.trans stop)
  have ok : Fourteen.observed j.M j.h (pt p i) t := fun _ l k =>
    life.tests _ ⟨le_of_add_le_add_right (prev.trans k.le),l.trans stop⟩
  obtain ⟨u,before,near,call⟩ := Fourteen.last_read j.ground.tests j.ground.regular.right
    j.ground.regular.finite up ok (le_add_self.trans prev)
  have hu : h ≤ u := le_of_add_le_add_right (earliest.trans near.le)
  have ut : u < t := (lt_add_of_pos_right u (by
    have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le before
  have range : u ∈ Set.Icc h V := ⟨hu,ut.le.trans stop⟩
  obtain ⟨both,high,low⟩ := more u range
  have Q := stockWidth j
  have start := q.full _ ⟨le_rfl,hu.trans range.2⟩
  refine ⟨u,⟨hu,ut⟩,near,both,j.physical _ _ _ call,life.live _ range,
    life.live _ ⟨hu.trans ut.le,stop⟩,Beacon.registered life start on range,?_,low (ut.trans_le stop)⟩
  change j.s.process + 21 ≤ (stateRow j.r j.h p.p.y u i).age.val
  omega
#print axioms call

omit q in
def toward (i k : ℕ) (side : Bool) := if side then i < k else k < i
omit q in
def next (i m : ℕ) (side : Bool) := if side then i+1=m else m+1=i
omit q in
def Rule (j : MachineStage g) (Good Gate : Control.D j.s → Prop) (k : ℕ) : Prop :=
  ∀ i, i < j.s.Q → ∀ l d, Late j l d i → Gate l.center.2 →
    ∀ side, toward i k side → Control.fieldPort l side → Good (l.side side).2 → Good d
omit q in
def holds (p : Slot r init) (Good : Control.D j.s → Prop) (i : ℕ) (w V : Time) :=
  ∀ t ∈ Set.Icc w V, Good (site p i t)

/-- On the actual held physical outputs, a whole relay arrives in 2Q dwells. -/
theorem across (Good Gate : Control.D j.s → Prop) (on : k < j.s.Q) (hw : h ≤ w)
    (seed : holds p Good k w V)
    (prior : ∀ i, i < j.s.Q → holds p Gate i w V)
    (move : Rule j Good Gate k) :
    ∀ i, i < j.s.Q → holds p Good i (w+2*halfRead j.s) V := by
  have step (n : ℕ) (i : ℕ) (bound : i < j.s.Q) (left : i ≤ k+n) (right : k ≤ i+n) :
      holds p Good i (w+n*(2*j.s.high)) V := by
    induction n generalizing i with
    | zero =>
      have eq : i = k := by omega
      subst i
      simpa using seed
    | succ n ih =>
      intro t date
      have low : w+n*(2*j.s.high)+2*j.s.high ≤ t := by
        simpa only [Nat.cast_succ,add_mul,one_mul,add_assoc] using date.1
      have first : w ≤ w+n*(2*j.s.high) := le_self_add
      have later := (le_self_add.trans low : w+n*(2*j.s.high) ≤ t)
      by_cases here : i=k
      · subst i
        exact seed _ ⟨first.trans later,date.2⟩
      obtain ⟨m,side,inside,link,go,dl,dr⟩ :
          ∃ m side, m < j.s.Q ∧ next i m side ∧ toward i k side ∧ m ≤ k+n ∧ k ≤ m+n := by
        rcases lt_or_gt_of_ne here with l|r
        · exact ⟨i+1,true,by omega,rfl,l,by omega,by omega⟩
        exact ⟨i-1,false,by omega,show i-1+1=i by omega,r,by omega,by omega⟩
      obtain ⟨u,ut,recent,linked,read⟩ :=
        q.call bound ((add_le_add_left (hw.trans first) _).trans low) date.2
      have early : w+n*(2*j.s.high) ≤ u := le_of_add_le_add_right (low.trans recent.le)
      have endAt := ut.2.le.trans date.2
      obtain ⟨port,eq⟩ := linked m inside side link
      refine move i bound _ _ read (prior i bound u ⟨first.trans early,endAt⟩) side go port ?_
      rw [eq]
      exact ih m inside dl dr u ⟨early,endAt⟩
  intro i bound t ht
  apply step j.s.Q i bound (by omega) (by omega) t
  rwa [← mul_assoc,mul_comm (↑j.s.Q : Time),mul_assoc]
#print axioms across

/- Only one-call obligations and protected seeds; no relay arrival or
assumption about any position outside the protected sources. -/
omit q in
def Supplies (p : Slot r init) (h V : Time) (Good : Control.D j.s → Prop) :=
  ∃ (L : Fin 3 → Control.D j.s → Prop) (idx : Fin 3 → ℕ) (k : ℕ),
    (∀ a, idx a < j.s.Q) ∧ k < j.s.Q ∧
    (∀ a, holds p (L a) (idx a) h V) ∧ holds p Good k h V ∧
    (∀ a, Rule j (L a) (fun _ => True) (idx a)) ∧ Rule j Good (fun x => ∀ a, L a x) k

theorem crossing {Good : Control.D j.s → Prop} (supply : Supplies p h V Good)
    (near : V ≤ t+2*j.s.high) (last : t ≤ V) {x : ℤ} (live : belonging j.A p.p.y x t) :
    Good (j.data x t) := by
  obtain ⟨L,idx,k,sites,here,seeds,seed,wire,bit⟩ := supply
  have first := fun a => q.across (L a) (fun _ => True) (sites a) le_rfl
    (seeds a) (fun _ _ _ _ => trivial) (wire a)
  have paid : h+2*halfRead j.s+(2*halfRead j.s) ≤ t := by
    have span := q.length
    have H := Span.wide j
    have hi := Damage.positive j.s
    rify at near span H hi ⊢
    linarith only [near,span,H,hi]
  have lastWave := q.across Good (fun x => ∀ a, L a x) here
    (le_self_add : h ≤ h+2*halfRead j.s)
    (fun t ht => seed t ⟨le_self_add.trans ht.1,ht.2⟩)
    (fun i on t date a => first a i on t date) bit
  obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) live
  exact lastWave i on t ⟨paid,last⟩

#print axioms crossing

open Stage.SingleFlag Spine Spine.Passage.Chain
theorem paidValue (ends : V = min r.T p.s.summit)
    (after : r.z+2000*halfRead j.s ≤ p.s.summit)
    {P : Control.D j.s → Prop} (ok : safeValue P)
    (cross : ∀ ⦃t x⦄, V ≤ t+2*j.s.high → t ≤ V → belonging j.A p.p.y x t → P (j.data x t)) :
    P (j.data r.y r.T) := by
  have mem : belonging j.A p.p.y r.y r.T := by rw [p.home];exact r.mem
  rcases le_total r.T p.s.summit with before|late
  · rw [min_eq_left before] at ends
    exact cross (ends.le.trans le_self_add) ends.ge mem
  rw [min_eq_right late] at ends
  subst V
  have dry : j.clearBand p.p.y (r.z+18*j.s.high) r.T := by rw [p.home];exact r.dry
  have prev : ∀ c, r.z+21*j.s.high ≤ c → c+3*j.s.high ≤ r.T → ¬captures j.r j.h p.p.y c := by
    rw [p.home]
    exact fun c left right => r.last c left (le_self_add.trans right) (right.trans r.signal.1.le)
  have owners : ∀ X b, LastOwner (g:=g) j p.p.y X b r.T → b < r.z+2000018*j.s.high := by
    rw [p.home];exact r.owners
  have paid := Thrust.summitPrice init p.p p.s p.first after dry mem prev owners
  obtain ⟨Y,b,owner⟩ := FirstInk.latest (g:=g) (j:=j) mem
  have old := owners Y b owner
  obtain ⟨l,d⟩ := Thrust.readRoom j
  have H := Span.wide j
  have hi := Damage.positive j.s
  have warm : r.z+18*j.s.high+10*j.s.high ≤ p.s.summit := by
    rify at H hi after ⊢;linarith only [H,hi,after]
  obtain ⟨_,value⟩ := Wings.crossEnd P ok (fun t lo up x base late₁ => by
    apply Home.noLate mem owner dry (by omega) _ _ up up base late₁
    · rify at old lo H hi after ⊢;linarith only [old,lo,H,hi,after]
    · rify at lo H hi after ⊢;linarith only [lo,H,hi,after]) dry warm l d (by
    intro t x lo up here
    have age := Thrust.crestAge p.p p.s p.first after dry late lo up here
    exact ⟨Or.inr age,cross lo up here⟩) _ le_rfl r.T r.y le_rfl (late.trans le_self_add)
      (paid.trans_lt (add_lt_add_right (Thrust.crossPrice j) _)) mem
  exact value

/-- Every member of the row at the end of the read has the color of the result of the call. -/
theorem sameHue (yes : (j.U.Tr p.f.vote.arg).1.approval r.d = true) (near : V ≤ t+2*j.s.high) (last : t ≤ V)
    {x : ℤ} (live : belonging j.A p.p.y x t) :
    (j.data x t).core.val.color = (j.U.Tr p.f.vote.arg).1.core.val.color := by
  have act := Harbor.executedReal (j:=j) p.f.vote.arg
  have now := Harbor.bidLive act yes
  obtain ⟨active,_⟩ := Wings.dualVote act now yes
  have begin : h ≤ t := by
    have span := q.length
    have H := Span.wide j
    have hi := Damage.positive j.s
    rify at near span H hi ⊢
    linarith only [near,span,H,hi]
  have row := q.full t ⟨begin,last⟩
  have ink := ink_on (Ribbon.receiver305 g) j
  obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) live
  have line : rowHue j p.p.y t = rowHue j p.p.y p.f.vote.a :=
    (hue_from ink (Nat.lt_of_succ_lt p.s.above.core.inner.2) row.1 p.s.above.life
      ⟨q.lo.trans begin,last.trans q.summit⟩).trans (Duet.Any.vote_hue p.fits).symm
  exact (members_hue row ink on).trans (line.trans (act.live_hue active now).symm)

theorem noMismatch (ends : V = min r.T p.s.summit)
    (dark : (j.U.Tr p.f.vote.arg).1.approval r.d = false →
      Supplies p h V (fun x => x.core.val.growing r.d = false))
    :
    ¬ Mismatch r p := by
  rintro ⟨later,_,_,no|⟨yes,wrong⟩⟩
  · have defeat := q.paidValue ends later (darkPort r.d)
      (fun _ _ near last live => q.crossing (dark no) near last live)
    exact Bool.false_ne_true (defeat.symm.trans r.signal.2.2.2.2.1)
  exact wrong (q.paidValue ends later (tonePort _)
    (fun _ _ near last live => q.sameHue yes near last live))

#print axioms noMismatch
