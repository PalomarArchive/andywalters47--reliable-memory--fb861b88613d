module

public import Mine.NearEdge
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

/-! One held slot at an opening that touches or nearly touches an end, from one still window in which only our own
members and members of disjoint colonies stand near the opening. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {x z o : ℤ} {i m n k : ℕ}
  {a b c g t u v w : Time} {r : Rims j.s}

/-- An opening of at most 21 pitches within 43 pitches of an end. -/
structure Verge (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  short : r.length ≤ 21
  near : r.R ≤ 43 ∨ j.s.Q ≤ r.L+43
  clear : e.nearClear r

theorem Verge.way (h : e.Verge r) (size : 100000000000 ≤ j.s.Q) : r.rightward = false ∨ 2 ≤ r.L := by
  have c : center j.s = (j.s.Q:ℤ)/2 := rfl
  rcases h.near with left|right
  · left
    unfold Rims.rightward delta
    rw [ite_eq_right (by omega)]
  right; omega

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Our member that offers to the left cannot be near the right end, and a disjoint neighbour's is a `RimLost`. -/
theorem verge_rival (f : funded j.s) (shape : e.Verge r) (clean : j.Swept e.y r g c) (rim : ¬j.RimLost e.y g c)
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
  exact rim ⟨z,w,t,by rw [add_mul]; omega,hi,gw,wt,lateW,stop,paid,bid,lostNow⟩

/-- An actual offer from the losing side is adjacent. -/
theorem verge_other (f : funded j.s) (clean : j.Swept e.y r g c) (l : r.L ≤ n) (h : n < r.R)
    (near : r.R ≤ 43 ∨ j.s.Q ≤ r.L+43) (size : 100000000000 ≤ j.s.Q)
    {side : Bool} (way : r.rightward = side) (right : side = true) (warm : v+20*j.s.high ≤ g) (last : c ≤ v+60000000*j.s.high) (date : t ∈ Set.Icc g c)
    (present : j.A.M.L.present (j.A.h (Seventeen.baseAt j.A e.y n) t))
    (paid : offer (localView j.portal j.A.h (Seventeen.baseAt j.A e.y n) t) side) :
    (localView j.portal j.A.h (Seventeen.baseAt j.A e.y n) t).adjacent side = true := by
  let y := Seventeen.baseAt j.A e.y n
  let view := Ten.neighborhood j.M.L j.M.B (atTime j.h t) y
  have seen : seenLetter j.M.L (view.side side) := by
    by_contra off
    have vacant : (j.portal.repair j.M.L.vacancy.vac).kind = .vac := by
      by_contra fail
      rw [←j.portal.kind] at fail
      exact (j.portal.visible _).mpr fail j.M.L.vacancy.empty
    have h := paid.1.1
    change (j.portal.repair ((ports j.M.L view).side side)).kind = .member at h
    simp [ports,off,vacant] at h
  have act : ∃ z, Ten.neighbor j.M.L j.M.B (atTime j.h t) y side z := by
    by_contra off
    have off' : view.side side = j.M.L.vacancy.vac :=
      congrArg Prod.fst (Ten.port_of_absent j.M.L off)
    rw [off'] at seen
    exact seen.1 j.M.L.vacancy.empty
  obtain ⟨z,h'⟩ := act
  have eq := Ten.port_of_neighbor j.M.L (j.ground.regular.legal t) h'
  obtain ⟨side',adj⟩ := unchanged j.M.L view side present seen
  have can := paid.1
  change canGive (j.portal.repair ((ports j.M.L view).side side)) side at can
  have s₀ : view.side side = j.h z t := congrArg Prod.fst eq
  rw [side',s₀] at can
  have exact₀ := q.swept_next f clean l h h'.2.2.1 warm last date can.1 can
  -- a donor on the right bids only up to the center, and an opening at the left end is served from the right
  exfalso
  subst right
  have mid : center j.s = (j.s.Q:ℤ)/2 := rfl
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have on : n < j.s.Q := h.trans_le r.inside
  have past : center j.s+(delta:ℤ) < r.R := by
    by_contra no
    unfold Rims.rightward at way
    rw [ite_eq_right no] at way
    exact Bool.noConfusion way
  unfold delta at past
  have cap := right_limit can
  unfold delta at cap
  have spot : z-e.y = ((n:ℤ)+1)*j.s.B := by
    rw [exact₀]
    change e.y+(n:ℤ)*j.s.B+(j.s.B:ℤ)-e.y = _
    ring
  have rad : |z-Seventeen.baseAt j.A e.y n| ≤ 3*(j.s.B:ℤ) := by
    rw [show z-Seventeen.baseAt j.A e.y n = (j.s.B:ℤ) by
      change z-(e.y+(n:ℤ)*j.s.B) = _
      rw [add_one_mul] at spot
      omega,abs_of_pos pos]
    omega
  have low : 0 ≤ ((n:ℤ)+1)*j.s.B := by positivity
  have top : ((n:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have real := q.near_address f (x:=z) (by omega) (by rw [add_mul]; omega) ⟨warm.trans date.1,date.2.trans last⟩ can.1
  have near' := clean t date n l h z rad can.1
  have no : ¬endCell (!true) (j.A.F (j.h z t)).toHead := fun tip => can.2.1 (.inl ⟨can.1,tip⟩)
  unfold endCell index at no
  change z-(j.A.F (j.h z t)).addr.val*j.s.B = e.y ∨ z-(j.A.F (j.h z t)).addr.val*j.s.B+(j.s.Q:ℤ)*j.s.B ≤ e.y ∨
    e.y+(j.s.Q:ℤ)*j.s.B ≤ z-(j.A.F (j.h z t)).addr.val*j.s.B at near'
  change (j.A.F (j.h z t)).addr.val ≤ _ at cap
  generalize (j.A.F (j.h z t)).addr.val = G at real near' no cap
  rw [Int.emod_eq_of_lt real.1 real.2] at no
  have no' : ¬G = 0 := no
  rcases near' with ours|left|right'
  · have e₀ : G = (n:ℤ)+1 := mul_right_cancel₀ pos.ne' (by omega : G*(j.s.B:ℤ) = ((n:ℤ)+1)*j.s.B)
    omega
  · have : G*j.s.B < (j.s.Q:ℤ)*j.s.B := mul_lt_mul_of_pos_right real.2 pos
    omega
  have one : 1*(j.s.B:ℤ) ≤ G*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  omega

/-- The held row of a slot around a swept opening without loss. -/
theorem verge_kept (f : funded j.s) (cover : e.nearClear r) (later : v ≤ u)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) (clean : j.Swept e.y r (purged j.A u) t)
    (inside : ∀ n, r.L ≤ n → n < r.R →
      ∀ c, purged j.A u ≤ c → c ≤ t → member j.A (Seventeen.baseAt j.A e.y n) c →
      ∀ h, c ≤ h → h ≤ t → member j.A (Seventeen.baseAt j.A e.y n) h) :
    Retained j.A e.y (purged j.A u) t := by
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (later.trans le_self_add)))
  have warm : v+20*j.s.high ≤ purged j.A u := by
    change v+20*j.s.high ≤ u+5700*j.s.high
    exact add_le_add later (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  constructor
  · intro n on c start stop live h ch ht
    by_cases out : n < r.L ∨ r.R ≤ n
    · exact (seen _ ⟨on,out⟩ h ⟨lo.trans (start.trans ch),ht⟩).1
    exact inside n (by omega) (by omega) c start stop live h ch ht
  intro n on z start ht live
  by_cases out : n < r.L ∨ r.R ≤ n
  · exact q.still_at f on (q.near_standing cover ⟨on,out⟩
      ⟨lo.trans start,ht.trans (last.trans q.room.le)⟩
      (fun k g c d => seen k g c ⟨d.1,d.2.trans ht⟩))
  exact q.swept_aligned f clean (by omega) (by omega) warm last ⟨start,ht⟩ live

/-- A calm slot around an opening at an end, swept of foreign members that overlap our row, is a held slot. -/
theorem verge_held (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (shape : e.Verge r)
    (later : v+45490*j.s.high ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (held : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (purged j.A u) (j.warmEnd u r))
    (same : ¬e.arrival r (purged j.A u) (j.warmEnd u r))
    (clear : j.Swept e.y r (u+4700*j.s.high) (j.warmEnd u r))
    (rim : ¬j.RimLost e.y (purged j.A u) (j.warmEnd u r)) : e.NearHeld r a u := by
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
      exact q.verge_rival f shape clean rim ok.1 ok.2.1 at₀ warm last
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
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
