module

public import Mine.NearLeeInput
public import Mine.ShoreBay
public import Mine.Sticky
public import Mine.EdgeFree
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

/-! Strikes within 22 pitches of an end whose scar does not lie wholly in the last 21 pitches. The pitches between the
end and the scar are cut off and may fall, so the opening runs from the end to the far edge of the scar. It has up to 42
pitches, needs two slots, and may keep a seam. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x z o O : ℤ} {i m n k : ℕ}
  {a b c g s t u v w : Time} {r : Rims j.s}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- An opening within 43 pitches of an end, of any length the library allows. -/
structure Brim (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  near : r.R ≤ 43 ∨ j.s.Q ≤ r.L+43
  clear : e.nearClear r

theorem Brim.way (h : e.Brim r) (size : 100000000000 ≤ j.s.Q) : r.rightward = false ∨ 2 ≤ r.L := by
  have c : center j.s = (j.s.Q:ℤ)/2 := rfl
  rcases h.near with left|right
  · left
    unfold Rims.rightward delta
    rw [ite_eq_right (by omega)]
  right; omega

theorem brim_of_end (clear : e.nearClear r) (tip : r.L = 0 ∨ r.R = j.s.Q) : e.Brim r := by
  have := r.ends
  have := r.le
  unfold delta at *
  exact ⟨by omega,clear⟩

/-- No member of a colony that overlaps ours stands in the opening, or beyond an end within three pitches of it. -/
def Sole (e : j.RecoveryWindow) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ n, r.L ≤ n → n < r.R → ∀ x, |x-Seventeen.baseAt j.A e.y n| ≤ 3*(j.s.B:ℤ) →
    (x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.s.B) → x ∈ e.opening r) →
    member j.A x t → Fifteen.baseAt j.A ⟨x,t⟩ = e.y ∨ Fifteen.baseAt j.A ⟨x,t⟩+(j.s.Q:ℤ)*j.s.B ≤ e.y ∨
      e.y+(j.s.Q:ℤ)*j.s.B ≤ Fifteen.baseAt j.A ⟨x,t⟩

/-- Losses over two adjoining stretches. -/
theorem fell_split (old : fell j x k a c) : fell j x k a b ∨ fell j x k b c := by
  obtain ⟨w,date,sw,gone,s,from',before,stood⟩ := old
  rcases le_or_gt w b with early|late
  · exact .inl ⟨w,⟨date.1,early⟩,sw,gone,s,from',before,stood⟩
  exact .inr ⟨w,⟨late,date.2⟩,sw,gone,max s b,le_max_right _ _,max_lt before late,
    fun u h => stood u ⟨(le_max_left _ _).trans h.1,h.2⟩⟩

theorem arrival_split (old : e.arrival r a c) (ab : a < b) : e.arrival r a b ∨ e.arrival r b c := by
  obtain ⟨k,lk,kr,gone,w,date,live⟩ := old
  rcases le_or_gt w b with early|late
  · exact .inl ⟨k,lk,kr,gone,w,⟨date.1,early⟩,live⟩
  by_cases mid : member j.A (Seventeen.baseAt j.A e.y k) b
  · exact .inl ⟨k,lk,kr,gone,b,⟨ab,le_rfl⟩,mid⟩
  exact .inr ⟨k,lk,kr,mid,w,⟨late,date.2⟩,live⟩

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Foreign members beside the opening, over standing pitches of ours, are already excluded. -/
theorem sole_swept (f : funded j.s) (cover : e.nearClear r) (first : v+5654*j.s.high ≤ s)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) (sole : e.Sole r s t) : j.Swept e.y r s t := by
  intro u date n l h x near mem
  by_cases side : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.s.B) → x ∈ e.opening r
  · exact sole u date n l h x near side mem
  push Not at side
  obtain ⟨row,loc⟩ := side
  have on : n < j.s.Q := h.trans_le r.inside
  have warm : v+22*j.s.high ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (first.trans date.1)
  have day : u ∈ Set.Icc (v+20*j.s.high) (v+60000000*j.s.high) :=
    ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans warm,date.2.trans last⟩
  have live : (atCell j.A ⟨x,u⟩).kind.live := by
    rw [show (atCell j.A ⟨x,u⟩).kind = .member from mem]; trivial
  change |x-(e.y+(n:ℤ)*j.s.B)| ≤ _ at near
  rw [abs_le] at near
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have low : 0 ≤ (n:ℤ)*j.s.B := by positivity
  have high : ((n:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at high
  have after : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have view : viewed j.A x u := (near_area (by have := q.core.size; omega) q.hit q.room).viewAt after (by
    change x ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
    rw [Set.mem_Icc,add_mul]
    omega) day
  have hosts : hosted j.A (Fifteen.baseAt j.A ⟨x,u⟩) x u := by
    obtain ⟨_,_,_,act⟩ := recent_input j.ground view live
      ((le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 20)).trans (le_add_self.trans day.1))
    exact ⟨live,(Twelve.placed x _ ((j.protocol f).table.place _ _ act live)).1 mem⟩
  left
  by_contra ne
  exact q.near_none f cover last seen row loc u ⟨warm,date.2⟩ ⟨hosts.1,fun h => ne (hosts.2.symm.trans h)⟩

/-- Near an end no recipient waits for its far side: 43 marked pitches do not fit between it and the end. -/
theorem brim_free (f : funded j.s) (shape : e.Brim r) (clean : j.Swept e.y r g c)
    (l : r.L ≤ n) (h : n < r.R) (warm : v+20*j.s.high ≤ g) (last : c ≤ v+60000000*j.s.high)
    (late : g+200*j.s.high ≤ t) (gt : g ≤ t) (stop : t ≤ c) :
    ¬barred (localView j.portal j.h (Seventeen.baseAt j.A e.y n) t) (!r.rightward) :=
  q.edge_free f shape.near clean l h warm last late gt stop

/-- `verge_rival_late` with no bound on the length but the library's 42. -/
theorem brim_rival (f : funded j.s) (shape : e.Brim r) (clean : j.Swept e.y r g c) (rim : ¬j.RimLate e.y g c)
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

/-- `verge_held_late` with no bound on the length but the library's 42. -/
theorem brim_held (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (shape : e.Brim r)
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
    near_paid_backing f watch kept (q.paid_age f init big later last) (shape.way size) spend
      outside owners
  have far : ∀ k, k < r.length → workingAt j.A e.y r (purged j.A u) k →
      missingAt j.A e.y r (purged j.A u) k →
      (∀ t, rounds j.A (purged j.A u) k ≤ t → t ≤ rounds j.A (purged j.A u) (k+1) →
        (r.behind k delta:ℤ) ≠ endAddr j.s (!r.rightward) → rearRow j.A e.y r k delta t) ∨
      ∀ t, rounds j.A (purged j.A u) k ≤ t → t ≤ rounds j.A (purged j.A u) (k+1) →
        delta < ((j.portal.repair (j.h (r.point j.A e.y k) t)).depth (!r.rightward)).val := by
    intro k turn live missing
    rcases Nat.eq_zero_or_pos k with zero|pos
    · left
      intro t start stop inner
      have end' := stop.trans ((earlier _ _ turn).trans spend)
      have first : purged j.A u ≤ t := le_self_add.trans start
      exact heldPair.rear_far turn inner (outside _ (rear_index_far (j:=j) turn inner)
        (near_outside_rear (shape.way size) (zero ▸ Nat.zero_le delta)) _ ⟨first,end'⟩)
    right
    intro t start stop
    have end' := stop.trans ((earlier _ _ turn).trans spend)
    exact fixed.deep_kept f turn end' (fixed.source f turn pos live missing start end') t
      le_rfl end'
  have front : Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r) := by
    refine ⟨spend,kept,fun k h out => (seen k ⟨h,out⟩ _ ⟨lo,le_self_add.trans spend⟩).1,fun _ => rfl,?_,
      fun _ k m => q.band_wait_gen f init big later last kept rear far k m,?_⟩
    · intro k h
      obtain ⟨start,paid⟩ := service_time (u:=u) h
      exact q.service_zone ((r.motion h).2.1.trans_le r.inside)
        (vu.trans (le_self_add.trans start)) (paid.trans last)
    intro k h hole
    obtain ⟨start,stop⟩ := service_time (u:=u) h
    have ok := r.motion h
    refine ⟨?_,?_,fun t first stop' _ => ?_,?_⟩
    · intro y at₀ t first end' wait
      exact q.brim_rival f shape clean rim ok.1 ok.2.1 at₀ warm last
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

/-- Two still windows in a row hold one slot at an opening of up to 42 pitches at an end. -/
theorem Still.brim_slot (one : e.Still r a v n) (two : e.Still r a v (n+1)) (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (room : n < 1000)
    (sole : e.Sole r (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high))
    (rim : ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high)) :
    e.NearHeld r a (slot j v n) := by
  have low : slot j v n+3700*j.s.high ≤ purged j.A (slot j v n) := by
    change _ ≤ slot j v n+5700*j.s.high
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have wide : slot j v (n+2) = slot j v n+108950*j.s.high := by
    unfold slot; push_cast; ring
  have top : j.warmEnd (slot j v n) r ≤ slot j v (n+2)+3700*j.s.high := by
    refine paid_observation.trans (le_trans ?_ le_self_add)
    rw [wide]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨later,last⟩ := near_dates (j:=j) (r:=r) v room
  have open' : purged j.A (slot j v n) ≤ j.warmEnd (slot j v n) r :=
    le_self_add.trans (after_rounds.trans le_self_add)
  have ab : slot j v n+3700*j.s.high < slot j v (n+1)+3700*j.s.high := by
    rw [slot_step]
    refine add_lt_add_left (lt_add_of_pos_right _ ?_) _
    exact mul_pos (by norm_num) (j.M.P.pos.trans_le j.M.P.ordered)
  have cap : slot j v (n+2)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (slot_mono j v (show n+2 ≤ 1001 by omega)) _).trans ?_
    unfold slot
    rw [show v+45490*j.s.high+((1001:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54578665*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have start : v+5654*j.s.high ≤ slot j v n+3700*j.s.high :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (later.trans le_self_add)
  have held (k) (lk : r.L ≤ k) (kr : k < r.R) :
      ¬fell j e.y k (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high) := fun bad =>
    (fell_split bad).elim (one.held k lk kr) (two.held k lk kr)
  have clean := q.sole_swept f shape.clear start cap two.outside sole
  refine q.brim_held f init big shape later last (fun k o w y => two.outside k o w ⟨y.1,y.2.trans top⟩)
    (fun k lk kr bad => held k lk kr (fell_mono low top bad)) ?_ (clean.shorter (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) top) ?_
  · rintro ⟨k,lk,kr,missing,w,date,live⟩
    have all : e.arrival r (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high) :=
      ⟨k,lk,kr,fun old => missing (stays_member (held k lk kr) le_rfl low (open'.trans top) old),
        w,⟨low.trans_lt date.1,date.2.trans top⟩,live⟩
    exact (arrival_split all ab).elim one.same two.same
  rintro ⟨y,x,w,t,l₀,h₀,lo,hi,near,start,wt,close,stop,rest⟩
  exact rim ⟨y,x,w,t,l₀,h₀,lo,hi,near,low.trans start,wt,close,stop.trans top,rest⟩

end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- Every struck pitch is one of the last 21 at the same end. -/
def brink {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.RecoveryWindow) : Prop :=
  (∀ k < j.s.Q, e.scar k → k < 21) ∨ ∀ k < j.s.Q, e.scar k → j.s.Q ≤ k+21

/-- `NearEndLee` for strikes wholly in the last 21 pitches at an end, whether or not they touch the last three. -/
def NearBrinkLee : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      brink e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        e.EndNear r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        e.EndFresh r' (v+30000*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        (r'.L = 0 ∨ r'.R = j.s.Q →
          j.EndTurned e.y r' (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'))

/-- The other strikes within 22 pitches of an end: an opening from that end, two still windows in a row, no foreign
member of an overlapping colony in it, and end pitches that have turned if every pair is joined. -/
def NearReachStill : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offEnds e → ¬brink e → ∃ r' : Rims j.s, e.nearClear r' ∧ (r'.L = 0 ∨ r'.R = j.s.Q) ∧
        ∃ n < 1000, e.Still r' a v n ∧ e.Still r' a v (n+1) ∧
          e.Sole r' (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high) ∧
          ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high) ∧
          ((∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'), ∀ m, m+1 < j.s.Q → joint j.A e.y t m) →
            j.EndTurned e.y r' (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'))

/-- `NearHeldSlots` with the lip condition replaced by turned end pitches, which also serves openings with a seam. -/
def NearTurnedSlots : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∃ r' : Rims j.s, e.nearClear r' ∧ 1 ≤ r'.length ∧ ∃ n < 1000, e.NearHeld r' a (slot j v n) ∧
        (r'.L = 0 ∨ r'.R = j.s.Q →
          (∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'), ∀ m, m+1 < j.s.Q → joint j.A e.y t m) →
          j.EndTurned e.y r' (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'))

theorem near_tip_of_turned (one : NearTurnedSlots) (two : NearSeams) : NearTipL := by
  intro g j init e req i v a b r rem tip
  by_contra dark
  obtain ⟨r',cover,len,n,idx,held,turned⟩ := one g j init e req rem tip dark
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r') v idx
  rcases held.joined_or_seam q paid cover len (le_self_add.trans start) last with joined|⟨k,lo,hi,kl,kr,cut,row⟩
  · by_cases edge : r'.L = 0 ∨ r'.R = j.s.Q
    · exact dark (held.lit_of_turned q paid cover start last (turned edge joined) joined)
    exact dark (held.lit_of_joined q paid cover start last (fun bad => (edge bad).elim) joined)
  obtain ⟨t,ht,meet⟩ := two g j init e req rem tip dark r' cover n idx held k lo hi kl kr row
  exact cut t ht meet

/-- Strikes near an end that are not wholly in its last 21 pitches. -/
theorem near_turned_of_far (mid : NearStill) (reach : NearReachStill) :
    ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v → ¬brink e →
      ∃ r' : Rims j.s, e.nearClear r' ∧ 1 ≤ r'.length ∧ ∃ n < 1000, e.NearHeld r' a (slot j v n) ∧
        (r'.L = 0 ∨ r'.R = j.s.Q →
          (∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'), ∀ m, m+1 < j.s.Q → joint j.A e.y t m) →
          j.EndTurned e.y r' (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r')) := by
  intro g j init e req i v a b r rem tip dark near
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have some' (r' : Rims j.s) (cover : e.nearClear r') : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact cover m on (by omega) hit
  by_cases off : offEnds e
  · obtain ⟨r',shape,n,first,idx,still⟩ := mid g j init e req rem tip dark off
    have calm := still.near_calm q paid init large shape first (by omega)
    refine ⟨r',shape.clear,some' r' shape.clear,n,idx,near_calm_held q paid init large shape (by omega) calm,
      fun bad => ?_⟩
    have l := shape.pos
    have h := shape.top
    omega
  obtain ⟨r',clear,edge,n,idx,one,two,sole,lost,turned⟩ := reach g j init e req rem tip dark off near
  exact ⟨r',clear,some' r' clear,n,idx,
    one.brim_slot two q paid init large (brim_of_end clear edge) idx sole lost,fun _ => turned⟩

/-- All strikes near an end: 22 pitches or more from it, wholly in the last 21, and the rest. -/
theorem near_turned_of (mid : NearStill) (tight : NearBrinkLee) (reach : NearReachStill) : NearTurnedSlots := by
  intro g j init e req i v a b r rem tip dark
  by_cases near : brink e
  swap
  · exact near_turned_of_far mid reach g j init e req rem tip dark near
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have some' (r' : Rims j.s) (cover : e.nearClear r') : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact cover m on (by omega) hit
  obtain ⟨r',shape,n,idx,still,close,fresh,lost,turned⟩ := tight g j init e req rem tip dark near
  have start : v+35632*j.s.high ≤ Stage.RecoveryWindow.slot j v n+3700*j.s.high := by
    unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc]
    refine add_le_add_right (le_trans ?_ le_self_add) _
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have stop : Stage.RecoveryWindow.slot j v (n+1)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have clear := q.near_end_clear paid init large shape.short (some' r' shape.clear) shape.clear start stop
    still.outside fresh close
  have clean := q.near_swept paid shape.short shape.clear
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start) stop still.outside clear
  exact ⟨r',shape.clear,some' r' shape.clear,n,idx,
    still.verge_slot_late q paid init large shape idx clean lost,fun bad _ => turned bad⟩

/-- `actual_of_bay` with the inputs for strikes within 22 pitches of an end in their corrected shapes. -/
theorem actual_of_reach (work : BayTied) (duel : EndDuel) (tight : NearBrinkLee) (reach : NearReachStill)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_tied (tied_of_bay work) (near_tip_of_turned (near_turned_of (near_still_of_bay duel work) tight reach)
    (near_seams_of (near_clocks_of_gaps c) d))
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_reach
