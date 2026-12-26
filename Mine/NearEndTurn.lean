module

public import Mine.NearPast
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

/-! The two smaller conditions of `NearEndStill`, cut down to what the proofs use. The tick 48 of the lips goes: at an
opening that reaches an end every pair is joined, so the row is lit unless the struck end pitch itself still stands at the
finish of the previous period. An offer withdrawn by a right neighbour only counts while a latent letter stands inside the
body of our empty last pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x z o : ℤ} {i m n k : ℕ}
  {a b c g t u v w : Time} {r : Rims j.s}

/-- A waiting letter stands strictly inside the body of our last pitch while the disjoint neighbour's member next to it
withdraws an offer it has just shown. -/
def RimLate (j : Stage p d) (o : ℤ) (a b : Time) : Prop :=
  ∃ y z v t, o+((j.s.Q:ℤ)-1)*j.s.B < y ∧ y < o+(j.s.Q:ℤ)*j.s.B ∧
    o+((j.s.Q:ℤ)+1)*j.s.B ≤ z ∧ z < o+((j.s.Q:ℤ)+2)*j.s.B ∧ z < y+2*(j.s.B:ℤ) ∧ a ≤ v ∧ v < t ∧ t < v+2*j.s.high ∧ t ≤ b ∧
    awaiting j.portal (j.h y t) ∧ canGive (j.portal.repair (j.h z v)) true ∧
    (j.portal.repair (j.h z t)).wish false = .member ∧ ¬canGive (j.portal.repair (j.h z t)) true

theorem RimLate.lost (h : j.RimLate o a b) : j.RimLost o a b := by
  obtain ⟨_,z,v,t,_,_,lo,hi,_,rest⟩ := h
  exact ⟨z,v,t,lo,hi,rest.1,rest.2.1,rest.2.2.1,rest.2.2.2.1,rest.2.2.2.2.2⟩

/-- The struck end pitches are not in the last half colony of ticks of a period. -/
def EndTurned (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ t ∈ Set.Ico a b, ∀ k < j.s.Q, outer j.s k → r.L ≤ k → k < r.R →
    (Seventeen.row j.A o t k).age.on+j.s.Q/2+1 < j.s.U

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- A joined row is lit if its struck end pitches have turned. -/
theorem NearHeld.lit_of_turned (g : e.NearHeld r a u) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (turned : j.EndTurned e.y r (j.observeAt u r) (j.warmEnd u r))
    (joined : ∀ t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r), ∀ m, m+1 < j.s.Q → joint j.A e.y t m) :
    e.lit v := by
  have big := q.core.size
  have vu : v ≤ u := le_self_add.trans later
  have ready : purged j.A u ≤ j.observeAt u r :=
    le_self_add.trans (after_rounds.trans le_self_add)
  have after := observation_starts (j:=j) (r:=r) vu
  have ends := observe_end (j:=j) (a:=u) (r:=r)
  refine ⟨j.observeAt u r,after,ends.le.trans last,?_,
    .inl (q.framed (T:=j.warmEnd u r) r (fun k on o => cover k on o)
      (fun k on o w h => (g.outside k ⟨on,o⟩ w h).1) (le_self_add.trans ends.le))⟩
  intro t h
  have date : t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r) := ⟨h.1,h.2.le.trans ends.le⟩
  have bt := (q.land.drySide.le.trans le_self_add).trans (after.trans h.1)
  have at' := (le_self_add.trans q.land.near.le).trans bt
  have placed (m) (hm : m < j.s.Q) := g.placed (m:=m) ⟨ready.trans date.1,date.2⟩ hm
  refine q.land.one_period f q.core q.room ⟨bt,date.2.trans last⟩
    ⟨⟨⟨fun m hm => by simp [(placed m hm).1,Kind.live],joined t date⟩,fun m hm => by
      rw [Twelve.index,(placed m hm).2,Int.emod_eq_of_lt (by omega) (by exact_mod_cast hm)]⟩,placed⟩ ?_
  intro k on out _
  change (Seventeen.row j.A e.y t k).age.on + j.s.Q/2 + 1 < j.s.U
  by_cases ext : k < r.L ∨ r.R ≤ k
  · have : (Seventeen.row j.A e.y t k).age.on + 4*j.s.Q < j.s.U :=
      q.near_age cover (k:=k) ⟨on,ext⟩ ⟨at',date.2.trans (last.trans q.room.le)⟩ (date.2.trans last)
        (fun n g₁ z₁ d => g.outside n g₁ z₁ ⟨d.1,d.2.trans date.2⟩)
    omega
  exact turned t ⟨h.1,h.2.trans_le ends.le⟩ k on out (by omega) (by omega)

/-- At an opening of at most 21 pitches that reaches an end, a held slot joins every pair. -/
theorem NearHeld.end_lit (g : e.NearHeld r a u) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (len : 1 ≤ r.length) (short : r.length ≤ 21) (tip : r.L = 0 ∨ r.R = j.s.Q)
    (later : v+45490*j.s.high ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (turned : j.EndTurned e.y r (j.observeAt u r) (j.warmEnd u r)) : e.lit v := by
  rcases g.joined_or_seam q f cover len (le_self_add.trans later) last with done|⟨k,lo,hi,kl,kr,_⟩
  · exact g.lit_of_turned q f cover later last turned done
  exfalso
  have := r.le
  unfold Rims.length at short
  omega

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- `verge_rival` from the smaller condition. -/
theorem verge_rival_late (f : funded j.s) (shape : e.Verge r) (clean : j.Swept e.y r g c) (rim : ¬j.RimLate e.y g c)
    (l : r.L ≤ n) (h : n < r.R) (at₀ : x = Seventeen.baseAt j.A e.y n ∨
      Seventeen.strip (Seventeen.baseAt j.A e.y n) j.A.M.B r.rightward x)
    (warm : v+20*j.s.high ≤ g) (last : c ≤ v+60000000*j.s.high) (late : g+2*j.s.high ≤ t) (stop : t ≤ c)
    (here : awaiting j.portal (j.h x t)) : validRival j.portal j.h x r.rightward t := by
  have size := q.core.size
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have on : n < j.s.Q := h.trans_le r.inside
  dsimp only [validRival]
  intro way occ wish
  rw [way] at occ wish at₀ ⊢
  by_contra gone
  obtain ⟨z,lt,ht,read,bid,lostNow⟩ := changed_rival here.1 occ wish gone
  change z < x+2*(j.s.B:ℤ) at ht
  have spot : e.y+(n:ℤ)*j.s.B < z ∧ z < e.y+(n:ℤ)*j.s.B+3*j.s.B := by
    rcases at₀ with rfl|st
    · change e.y+(n:ℤ)*j.s.B < z at lt
      change z < e.y+(n:ℤ)*j.s.B+2*(j.s.B:ℤ) at ht
      omega
    simp only [Seventeen.strip,ite_true] at st
    change e.y+(n:ℤ)*j.s.B < x ∧ x < e.y+(n:ℤ)*j.s.B+j.s.B at st
    omega
  have low : 0 ≤ (n:ℤ)*j.s.B := by positivity
  have top : ((n:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have rad : |z-Seventeen.baseAt j.A e.y n| < 3*(j.s.B:ℤ) := by
    change |z-(e.y+(n:ℤ)*j.s.B)| < _
    rw [abs_lt]
    omega
  obtain ⟨lo,hi⟩ := near_reach (e:=e) (x:=z) on rad
  have gt : g ≤ t := le_self_add.trans late
  have day : j.s.high ≤ t := by
    rw [two_mul] at late
    exact le_add_self.trans (le_add_self.trans late)
  obtain ⟨w,wt,lateW,paid⟩ := dated_rival read (q.near_viewed (by omega) hi.le ⟨warm.trans gt,stop.trans last⟩) day bid
  have gw : g ≤ w := le_of_add_le_add_right (late.trans lateW.le)
  have wc : w ≤ c := wt.le.trans stop
  have mem : member j.A z w := paid.1
  have real := q.near_address f (by omega) hi.le ⟨warm.trans gw,wc.trans last⟩ mem
  have near := clean w ⟨gw,wc⟩ n l h z rad.le mem
  have cap : (j.A.F (j.h z w)).addr.val ≤ center j.s+(delta:ℤ) := right_limit paid
  have no : ¬endCell false (j.A.F (j.h z w)).toHead := fun tip => paid.2.1 (.inl ⟨mem,tip⟩)
  unfold endCell index at no
  change z-(j.A.F (j.h z w)).addr.val*j.s.B = e.y ∨ z-(j.A.F (j.h z w)).addr.val*j.s.B+(j.s.Q:ℤ)*j.s.B ≤ e.y ∨
    e.y+(j.s.Q:ℤ)*j.s.B ≤ z-(j.A.F (j.h z w)).addr.val*j.s.B at near
  generalize (j.A.F (j.h z w)).addr.val = G at real near no cap
  rw [Int.emod_eq_of_lt real.1 real.2] at no
  have no' : ¬G = 0 := no
  have real₀ : 0 ≤ G := real.1
  have far : center j.s+(delta:ℤ) < n := by
    rcases shape.near with left|right
    · unfold Rims.rightward delta at way
      rw [ite_eq_right (by omega)] at way
      exact absurd way (by decide)
    unfold delta; omega
  rw [add_mul] at top
  rcases near with ours|left|right
  · have : (n:ℤ) < G := lt_of_mul_lt_mul_right (by omega : (n:ℤ)*j.s.B < G*j.s.B) pos.le
    omega
  · have : (G+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by have := real.2; omega) pos.le
    rw [add_mul] at this
    omega
  have one : 1*(j.s.B:ℤ) ≤ G*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have last : (e.y+((j.s.Q:ℤ)-1)*j.s.B < x ∧ x < e.y+(j.s.Q:ℤ)*j.s.B) := by
    rcases at₀ with rfl|st
    · change z < e.y+(n:ℤ)*j.s.B+2*(j.s.B:ℤ) at ht
      omega
    simp only [Seventeen.strip,ite_true] at st
    change e.y+(n:ℤ)*j.s.B < x ∧ x < e.y+(n:ℤ)*j.s.B+j.s.B at st
    rw [sub_mul]
    omega
  exact rim ⟨x,z,w,t,last.1,last.2,by rw [add_mul]; omega,hi,ht,gw,wt,lateW,stop,here,paid,bid,lostNow⟩

/-- `verge_held` from the smaller condition. -/
theorem verge_held_late (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (shape : e.Verge r)
    (later : v+45490*j.s.high ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (held : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (purged j.A u) (j.warmEnd u r))
    (same : ¬e.arrival r (purged j.A u) (j.warmEnd u r))
    (clear : j.Swept e.y r (u+4700*j.s.high) (j.warmEnd u r))
    (rim : ¬j.RimLate e.y (purged j.A u) (j.warmEnd u r)) : e.NearHeld r a u := by
  have back : u+4700*j.s.high ≤ purged j.A u := by
    change _ ≤ u+5700*j.s.high
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have clean : j.Swept e.y r (purged j.A u) (j.warmEnd u r) := clear.shorter back le_rfl
  have size := q.core.size
  have vu : v ≤ u := le_self_add.trans later
  have warm : v+20*j.s.high ≤ purged j.A u := by
    change v+20*j.s.high ≤ u+5700*j.s.high
    exact add_le_add vu (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (vu.trans le_self_add)))
  have spend : rounds j.A (purged j.A u) r.length ≤ j.warmEnd u r := after_rounds.trans le_self_add
  have kept := q.verge_kept f shape.clear vu last seen clean
    (fun n l h c uc _ live g cg gt => stays_member (held n l h) uc cg gt live)
  have fixed := fixedBand q f init big later last seen kept same
  have owners := fixed.inherited f spend
  have watch := watch_attempt q.hit q.room vu last
  have outside : ∀ k, k+1 < j.s.Q → k+1 < r.L ∨ r.R ≤ k →
      ∀ t ∈ Set.Icc (purged j.A u) (j.warmEnd u r), j.heldPair e.y t k := by
    intro k on out t date
    have at' : a ≤ t := lo.trans date.1
    have l : flank (j:=j) r k := ⟨by omega,by omega⟩
    have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
    exact ⟨(seen k l _ ⟨at',date.2⟩).1,(seen _ h _ ⟨at',date.2⟩).1,
      q.near_joint f shape.clear on out ⟨at',date.2.trans (last.trans q.room.le)⟩
        (fun i c w d => seen i c w ⟨d.1,d.2.trans date.2⟩)⟩
  have rear : j.backingAt e.y (purged j.A u) r :=
    near_paid_backing f watch kept (q.paid_age f init big later last) (shape.way size) spend outside owners
  have far := near_far_backing (shape.way size) (show r.length ≤ delta from shape.short) spend outside
  have front : Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r) := by
    refine ⟨spend,kept,fun k h out => (seen k ⟨h,out⟩ _ ⟨lo,le_self_add.trans spend⟩).1,fun _ => rfl,?_,
      fun _ k m => q.band_wait f init big later last kept rear far k m,?_⟩
    · intro k h
      obtain ⟨start,paid⟩ := service_time (u:=u) h
      exact q.service_zone ((r.motion h).2.1.trans_le r.inside)
        (vu.trans (le_self_add.trans start)) (paid.trans last)
    intro k h hole
    obtain ⟨start,stop⟩ := service_time (u:=u) h
    have ok := r.motion h
    refine ⟨?_,?_,fun t first stop' _ => ?_,?_⟩
    · intro y at₀ t first end' wait
      exact q.verge_rival_late f shape clean rim ok.1 ok.2.1 at₀ warm last
        ((add_le_add (le_self_add : purged j.A u ≤ rounds j.A (purged j.A u) k)
          (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le)).trans first)
        (end'.trans stop) wait
    · intro right t first end' wait _ _ _ paid
      exact q.verge_other f clean ok.1 ok.2.1 shape.near size rfl right warm last ⟨start.trans first,end'.trans stop⟩ wait.1 paid
    · have since : purged j.A u ≤ t := start.trans first
      refine q.edge_free f shape.near clear ok.1 ok.2.1 (add_le_add vu (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
        last (le_trans ?_ since) (back.trans since) (stop'.trans stop)
      change u+4700*j.s.high+200*j.s.high ≤ u+5700*j.s.high
      rw [add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    exact fun y at₀ t first end' => q.swept_weak f clean ok.1 ok.2.1 at₀ warm last ⟨start.trans first,end'.trans stop⟩
  exact ⟨seen,kept,full_slot f fixed front⟩
end Urgent

/-- `Still.verge_slot` from the smaller condition. -/
theorem Still.verge_slot_late (z : e.Still r a v n) (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (shape : e.Verge r) (room : n < 1000)
    (clean : j.Swept e.y r (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high))
    (rim : ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high)) :
    e.NearHeld r a (slot j v n) := by
  have low : slot j v n+3700*j.s.high ≤ purged j.A (slot j v n) := by
    change _ ≤ slot j v n+5700*j.s.high
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have top : j.warmEnd (slot j v n) r ≤ slot j v (n+1)+3700*j.s.high :=
    (near_slot_closed shape.short n).trans le_self_add
  have later : v+45490*j.s.high ≤ slot j v n := by unfold slot; exact le_self_add
  have last : j.warmEnd (slot j v n) r ≤ v+60000000*j.s.high := by
    refine (near_slot_closed shape.short n).trans ((slot_mono j v (show n+1 ≤ 1000 by omega)).trans ?_)
    unfold slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)=v+54520490*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have open' : purged j.A (slot j v n) ≤ j.warmEnd (slot j v n) r :=
    le_self_add.trans (after_rounds.trans le_self_add)
  refine q.verge_held_late f init big shape later last (fun k o w y => z.outside k o w ⟨y.1,y.2.trans top⟩)
    (fun k lk kr bad => z.held k lk kr (fell_mono low top bad)) ?_ (clean.shorter (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) top) ?_
  · rintro ⟨k,lk,kr,missing,w,date,live⟩
    refine z.same ⟨k,lk,kr,fun old => missing ?_,w,⟨low.trans_lt date.1,date.2.trans top⟩,live⟩
    exact stays_member (z.held k lk kr) le_rfl low (open'.trans top) old
  rintro ⟨y,x,w,t,l₀,h₀,lo,hi,near,start,wt,close,stop,rest⟩
  exact rim ⟨y,x,w,t,l₀,h₀,lo,hi,near,low.trans start,wt,close,stop.trans top,rest⟩

end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Stage Stage.RecoveryWindow Fifteen
open scoped Classical ENNReal
noncomputable section

/-- `NearEndStill` with its two smaller conditions cut down. -/
def NearEndCalm : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offRim e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        j.EndClear e.y r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        (r'.L = 0 ∨ r'.R = j.s.Q →
          j.EndTurned e.y r' (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'))

theorem near_edge_slots_of_calm (band : NearBandLate) (rim : NearEndCalm) : NearEdgeSlots := by
  intro g j init e req i v a b r rem tip dark edge
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have some' (r' : Rims j.s) (cover : e.nearClear r') : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact cover m on (by omega) hit
  by_cases off : offRim e
  · obtain ⟨r',shape,out,G,blame⟩ := band g j init e req rem tip dark edge off
    obtain ⟨c,hc,still⟩ := still_of_stretch (m:=3) shape.pos shape.top out blame.quiet
    have calm := still.near_calm q paid init large shape (by omega) (by omega)
    refine ⟨r',shape.clear,some' r' shape.clear,3+c,by omega,
      near_calm_held q paid init large shape (by omega) calm,fun bad => ?_⟩
    have l := shape.pos
    have h := shape.top
    omega
  obtain ⟨r',shape,n,idx,still,clear,lost,turned⟩ := rim g j init e req rem tip dark off
  have start : v+5654*j.s.high ≤ Stage.RecoveryWindow.slot j v n+3700*j.s.high := by
    unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc]
    refine add_le_add_right (le_trans ?_ le_self_add) _
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have stop : Stage.RecoveryWindow.slot j v (n+1)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have clean := q.near_swept paid shape.short shape.clear start stop still.outside clear
  have held := still.verge_slot_late q paid init large shape idx clean lost
  refine ⟨r',shape.clear,some' r' shape.clear,n,idx,held,fun bad => (dark ?_).elim⟩
  obtain ⟨later,last⟩ := near_dates (j:=j) (r:=r') v idx
  exact held.end_lit q paid shape.clear (some' r' shape.clear) shape.short bad later last (turned bad)

/-- relight's exact statement with the two smaller conditions cut down. -/
theorem actual_of_end_calm (one : LateL) (two : LongClocks) (a : NearLate) (b : NearBandLate)
    (b' : NearEndCalm) (c : NearGaps) (d : NearEndSeams) (four : WideStrike) : actualOn ‹_› :=
  actual_of_near_parts one two a (near_edge_slots_of_calm b b') c d four
end
end Gacs.Paper.Frontier.GTargets
