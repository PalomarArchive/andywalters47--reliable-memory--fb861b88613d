module

public import Mine.ShoreDeep
public import Mine.NearLane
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

/-! A still slot from the count of losses, for an opening 22 pitches or more from both ends. Ported from
`Mine/TracesSeed`, `Mine/TracesFill`, `Mine/TracesWorn`, `Mine/TracesTide` and `Mine/TracesTally`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k l m n E : ℕ} {a b c g o s t u v w z T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {q₀ : ℕ} {side : Bool}

/-- An opening that holds every struck pitch and lies 22 pitches or more from both ends. -/
structure Bay (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  l : 22 ≤ r.L
  h : r.R+22 ≤ j.s.Q
  cover : e.contained r

theorem Bay.shoal (g : e.Bay r) : e.Shoal r :=
  ⟨by have := g.l; omega,by have := g.h; omega,g.cover⟩

/-- A band member seen after the first purge carries the address of its pitch. -/
theorem Urgent.bay_placed_at (q : e.Urgent i v a b) (f : funded j.s) (lane : e.Bay r)
    (lk : r.L ≤ k) (kr : k < r.R) (start : v+5654*j.s.high ≤ t) (last : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) (live : member j.A (Seventeen.baseAt j.A e.y k) t) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).addr.val = (k:ℤ) := by
  have w := q.broad f lane.shoal last seen
  have eq := near_donor_column w ⟨_,in_opening lk kr,by rw [sub_self,abs_zero]; positivity⟩ (by
    rw [show v+5654*j.s.high = v+22*j.s.high+5632*j.s.high by ring] at start
    exact start) le_rfl live
  have pos : (0:ℤ) < j.A.M.B := by exact_mod_cast j.A.M.width
  have same : (k:ℤ)*j.A.M.B = (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).addr.val*j.A.M.B := by
    have : e.y+(k:ℤ)*j.A.M.B =
      e.y+(j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).addr.val*j.A.M.B := eq
    omega
  exact (mul_right_cancel₀ pos.ne' same).symm

theorem Urgent.bay_placed_inner (q : e.Urgent i v a b) (f : funded j.s) (lane : e.Bay r)
    (lk : r.L ≤ k) (kr : k < r.R) (start : v+5654*j.s.high ≤ t) (last : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) (live : member j.A (Seventeen.baseAt j.A e.y k) t) (dir : Bool) :
    ¬endCell dir (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).toHead := by
  have addr := q.bay_placed_at f lane lk kr start last seen live
  have := lane.l
  have := lane.h
  unfold endCell index
  change ¬((j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).addr.val % (j.s.Q:ℤ) = _)
  rw [addr,Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega)]
  cases dir
  · change ¬((k:ℤ) = 0)
    omega
  change ¬((k:ℤ) = (j.s.Q:ℤ)-1)
  omega

/-- For 308 dwells, two pitches of the band are not both members open on the same side. -/
theorem Urgent.bay_one_open (q : e.Urgent i v a b) (f : funded j.s) (lane : e.Bay r)
    (lk : r.L ≤ k) (kl : k < l) (lr : l < r.R)
    (start : v+51190*j.s.high ≤ s) (last : s+308*j.s.high ≤ v+60000000*j.s.high)
    (seen : e.planted r a (s+308*j.s.high))
    (one : ∀ t ∈ Set.Icc s (s+308*j.s.high), member j.A (Seventeen.baseAt j.A e.y k) t ∧
      ¬j.contact (Seventeen.baseAt j.A e.y k) side t)
    (two : ∀ t ∈ Set.Icc s (s+308*j.s.high), member j.A (Seventeen.baseAt j.A e.y l) t ∧
      ¬j.contact (Seventeen.baseAt j.A e.y l) side t) : False := by
  have width := r.middle (by have := lane.l; omega) (by have := lane.h; omega)
  unfold delta at width
  have top := lane.h
  have ps : purged j.A (v+45490*j.s.high) ≤ s := by
    refine le_trans (le_of_eq ?_) start
    change v+45490*j.s.high+5700*j.s.high = _
    ring
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add last
  have order : s ≤ s+308*j.s.high := le_self_add
  have view (m) (on : m < j.s.Q) (u) (lo : s+j.A.M.P.upper ≤ u) (hi : u ≤ s+308*j.s.high) :
      viewed j.A (Seventeen.baseAt j.A e.y m) u :=
    Support.inspect (rows m on) (ps.trans (le_self_add.trans lo)) hi
  have run (m) (on : m < j.s.Q)
      (live : ∀ t ∈ Set.Icc s (s+308*j.s.high), member j.A (Seventeen.baseAt j.A e.y m) t) :
      MemberRun j.A (Seventeen.baseAt j.A e.y m) s (s+308*j.s.high) :=
    ⟨j.ground,order,live,fun t ht => rows.checks _ on _ ⟨ps.trans ht.1,ht.2⟩⟩
  have mid : s+42*j.s.high ≤ s+308*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have early (t) (ht : s ≤ t) : v+5654*j.s.high ≤ t := by
    refine le_trans ?_ (start.trans ht)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have inner (m) (lm : r.L ≤ m) (mr : m < r.R) (dir : Bool)
      (live : ∀ t ∈ Set.Icc s (s+308*j.s.high), member j.A (Seventeen.baseAt j.A e.y m) t)
      (t) (lo : s ≤ t) (hi : t ≤ s+308*j.s.high) :
      ¬endCell dir (atCell j.A ⟨Seventeen.baseAt j.A e.y m,t⟩).toHead :=
    q.bay_placed_inner f lane lm mr (early t lo) (hi.trans last)
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hi⟩) (live t ⟨lo,hi⟩) dir
  obtain ⟨n,rfl⟩ : ∃ n, l = k+n+1 := ⟨l-k-1,by omega⟩
  cases side
  · refine lt_irrefl _ (island_recent (A:=j.A) (x:=Seventeen.baseAt j.A e.y k) (j:=true) (n:=n)
      (a:=s) (t:=s+308*j.s.high) (actualPurge j) j.ground (actualStrict j).watch
      (by unfold delta; omega)
      ((run k (by omega) (fun t h => (one t h).1)).during le_self_add mid le_rfl).run
      (fun m hm z lo hi => by
        rw [Support.stepTo_base]
        exact view (k+m) (by omega) z lo hi)
      (fun z lo hi => ?_) (fun z lo hi => (one z ⟨lo,hi⟩).2)
      (fun z lo hi => inner k lk (by omega) false (fun t h => (one t h).1) z lo hi)
      (fun z lo hi => (one z ⟨lo,hi⟩).1))
    rw [Support.stepTo_base]
    intro meet
    have back := opposite_contact.mpr (show j.contact (Seventeen.baseAt j.A e.y (k+n)) true z from meet)
    rw [forward_site] at back
    exact (two z ⟨lo,hi⟩).2 back
  refine lt_irrefl _ (island_recent (A:=j.A) (x:=Seventeen.baseAt j.A e.y (k+n+1)) (j:=false) (n:=n)
    (a:=s) (t:=s+308*j.s.high) (actualPurge j) j.ground (actualStrict j).watch
    (by unfold delta; omega)
    ((run (k+n+1) (by omega) (fun t h => (two t h).1)).during le_self_add mid le_rfl).run
    (fun m hm z lo hi => by
      rw [show k+n+1 = k+n+1-m+m by omega,Support.stepTo_back]
      exact view (k+n+1-m) (by omega) z lo hi)
    (fun z lo hi => ?_) (fun z lo hi => (two z ⟨lo,hi⟩).2)
    (fun z lo hi => inner (k+n+1) (by omega) lr true (fun t h => (two t h).1) z lo hi)
    (fun z lo hi => (two z ⟨lo,hi⟩).1))
  rw [show k+n+1 = k+1+n by omega,Support.stepTo_back]
  intro meet
  have back := opposite_contact.mpr (show j.contact (Seventeen.baseAt j.A e.y (k+1)) false z from meet)
  rw [prior_site] at back
  exact (one z ⟨lo,hi⟩).2 back

/-- No pitch is missing in a stretch of 2600 dwells with constant membership. -/
theorem Urgent.bay_no_hole (q : e.Urgent i v a b) (f : funded j.s)
    (lane : e.Bay r) (h : Support.Fixed j e.y r c g)
    (later : v+5654*j.s.high ≤ c) (long : c+2600*j.s.high ≤ g)
    (last : g ≤ v+60000000*j.s.high) (seen : e.planted r a g) :
    ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) c := by
  by_contra! hole
  obtain ⟨k₀,on₀,gone₀⟩ := hole
  have l : 0 < r.L := by have := lane.l; omega
  have rr : r.R < j.s.Q := by have := lane.h; omega
  have inside : r.L ≤ k₀ ∧ k₀ < r.R := by
    by_contra out
    exact gone₀ (h.outside k₀ on₀ (by omega))
  obtain ⟨n₀,hn₀,at₀⟩ := r.covers inside.1 inside.2
  have some₀ : ∃ n, n < r.length ∧ ¬member j.A (r.point j.A e.y (n+1)) c :=
    ⟨n₀,hn₀,by unfold Rims.point; rw [at₀]; exact gone₀⟩
  obtain ⟨n,⟨turn,empty⟩,least⟩ : ∃ n, (n < r.length ∧ ¬member j.A (r.point j.A e.y (n+1)) c) ∧
      ∀ m < n, ¬(m < r.length ∧ ¬member j.A (r.point j.A e.y (m+1)) c) :=
    ⟨Nat.find some₀,Nat.find_spec some₀,fun m hm => Nat.find_min some₀ hm⟩
  have donor : member j.A (r.point j.A e.y n) c := by
    cases n with
    | zero => exact h.outside _ r.donor.1 r.donor.2.1
    | succ n =>
      by_contra no
      exact least n (Nat.lt_succ_self n) ⟨by omega,no⟩
  have big {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have far : ∀ t ∈ Set.Icc (c+426*j.s.high) (c+426*j.s.high+2174*j.s.high),
      (r.behind n delta:ℤ) ≠ endAddr j.s (!r.rightward) → rearRow j.A e.y r n delta t := by
    intro t ht inner
    have tg : t ≤ g := ht.2.trans (by
      rw [add_assoc,←add_mul]
      exact (big (by norm_num)).trans long)
    have at' : a ≤ t := (le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      (le_self_add.trans later)))).trans (le_self_add.trans ht.1)
    exact q.far_row f l rr lane.cover turn ⟨at',tg.trans (last.trans q.room.le)⟩
      (fun m o z y => seen m o z ⟨y.1,y.2.trans tg⟩) inner
  have solo := h.solo f turn donor empty (c:=c+426*j.s.high) (big (by norm_num)) (by
    rw [add_assoc,←add_mul]
    exact (big (by norm_num)).trans long) (.inl far)
  let u : Time := c+426*j.s.high+4*j.s.high
  have ue : u = c+430*j.s.high := by change c+426*j.s.high+4*j.s.high = _; ring
  have fin : stepEnd j.A u = c+2332*j.s.high := by
    change c+426*j.s.high+4*j.s.high+1902*j.s.high = _; ring
  have cg : stepEnd j.A u+267*j.s.high ≤ g := by
    rw [fin,add_assoc,←add_mul]
    exact (big (by norm_num)).trans long
  have ug : stepEnd j.A u ≤ g := le_self_add.trans cg
  have vu : v ≤ u := by
    rw [ue]
    exact (le_self_add.trans later).trans le_self_add
  have aim := r.motion turn
  have shoulder := solo.shoulder j.fills (actualFast j) (actualStrict j).watch (actualReset j)
    j.writesFace (fun _ => rfl)
  have gap (t : Time) (ht : t ∈ Set.Icc c g) : ¬member j.A (r.point j.A e.y (n+1)) t :=
    fun m => empty (h.early _ (aim.2.1.trans_le r.inside) t ht m)
  have w := q.broad f lane.shoal (ug.trans last) (fun n o z y => seen n o z ⟨y.1,y.2.trans ug⟩)
  have early : v+22*j.s.high+5632*j.s.high ≤ c := by
    rw [add_assoc,←add_mul]
    exact le_trans (le_of_eq (by norm_num)) later
  have cu : c ≤ u := by rw [ue]; exact le_self_add
  have young : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc c g,
      (stateRow j.r j.h e.y w k).age.on+4*j.s.Q < j.s.U := by
    intro k on rk w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans hw.1)))
    exact q.long_young lane.cover ⟨on,.inr rk⟩ ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (hw.2.trans last) (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  have clean : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc c g, serene (stateRow j.r j.h e.y w k) := by
    intro k on rk w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans hw.1)))
    exact q.exterior_calm lane.cover ⟨on,.inr rk⟩ ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  have bond : ∀ k, r.R ≤ k → k+1 < j.s.Q → ∀ w ∈ Set.Icc c g, joint j.A e.y w k := by
    intro k rk on w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans hw.1)))
    exact q.near_joint f lane.cover.near_clear on (.inr rk) ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  have stable (t : Time) (ut : u ≤ t) := h.no_bid_at (c:=c+428*j.A.M.P.upper) (g:=stepEnd j.A u) (t:=t) f
    (by have := q.core.size; omega) l rr young clean bond le_self_add
    (le_trans (by
      change c+429*j.s.high ≤ c+426*j.s.high+4*j.s.high
      rw [add_assoc,←add_mul]
      exact big (by norm_num)) ut) cg
  have rivals : Rivals j.A j.portal (r.point j.A e.y (n+1)) r.rightward u (stepEnd j.A u) := by
    refine w.rivals (actualPurge j) (in_opening aim.1 aim.2.1)
      (early.trans cu) le_rfl j.fills.kind ?_ (fun t first stop _ => q.lip_free lane.cover l rr aim.1 aim.2.1
        (T:=stepEnd j.A u) (fun n o z y => seen n o z ⟨y.1,y.2.trans ug⟩) ((add_le_add_right
          (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (later.trans (cu.trans first))) stop (ug.trans last))
      (fun _ => rfl) j.fast_hue
      (q.rim_tone lane.cover (fun n o z y => seen n o z ⟨y.1,y.2.trans ug⟩) ((ug.trans last).trans q.room.le)
        (le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans le_self_add)))) j.joins
    intro y near t first stop wait way occ wish
    rw [way] at near occ wish
    by_contra gone
    rw [way] at gone
    obtain ⟨z,lt,ht,read,bid,lostNow⟩ := changed_rival wait.1 occ wish gone
    refine stable t first (Chain.near_locate_at w (early.trans le_self_add) way aim.1 aim.2.1
      (gap t ⟨cu.trans first,stop.trans ug⟩) ?_ stop ?_ ?_ read bid lostNow)
    · refine le_trans ?_ first
      change c+428*j.s.high+2*j.s.high ≤ c+426*j.s.high+4*j.s.high
      rw [add_assoc,add_assoc,←add_mul,←add_mul]
      exact big (by norm_num)
    · simp only [Seventeen.strip,ite_true] at near
      change y = Seventeen.baseAt j.A e.y (r.addr (n+1)) ∨ _ at near
      change _ ∨ Seventeen.baseAt j.A e.y (r.addr (n+1)) < y ∧ _ at near
      omega
    simp only [Seventeen.strip,ite_true] at near
    change y = Seventeen.baseAt j.A e.y (r.addr (n+1)) ∨
      _ ∧ y < Seventeen.baseAt j.A e.y (r.addr (n+1))+j.M.B at near
    omega
  obtain ⟨t,ut,tu,done⟩ := Seventeen.turn (j:=r.rightward) (x:=r.point j.A e.y (n+1)) (a:=u)
    (j.protocol f) j.fills j.writesFace (fun _ => ⟨q.service_zone (aim.2.1.trans_le r.inside) vu
      (ug.trans last),by rw [r.neighbor j.A e.y turn]; exact shoulder,rivals⟩)
  exact gap t ⟨cu.trans ut,tu.trans ug⟩ done

/-- Three different pitches of the band cannot all have been read open near the end of one constant
stretch. -/
theorem Urgent.bay_no_three (q : e.Urgent q₀ v a b) (f : funded j.s) (lane : e.Bay r)
    (h : Support.Fixed j e.y r c t) (long : c+351*j.s.high ≤ t)
    (start : v+51190*j.s.high ≤ c) (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (P : Fin 3 → ℕ) (inj : Function.Injective P) (lo : ∀ n, r.L ≤ P n) (hi : ∀ n, P n < r.R)
    (run : ∀ n, MemberRun j.A (Seventeen.baseAt j.A e.y (P n)) c t)
    (ex : ∀ n, ∃ i, i < t ∧ t < i+2*j.s.high ∧
      anyExposed (readAt j.fields (Seventeen.baseAt j.A e.y (P n)) i)) : False := by
  have big {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have way (n) : ∃ side, ∀ v ∈ Set.Icc (c+41*j.s.high) (c+41*j.s.high+308*j.s.high),
      ¬j.contact (Seventeen.baseAt j.A e.y (P n)) side v := by
    obtain ⟨i,it,ti,open'⟩ := ex n
    have late : c+349*j.s.high ≤ i := by
      refine (lt_of_add_lt_add_right (a:=2*j.s.high) ?_).le
      rw [add_assoc,←add_mul]
      exact (le_of_eq (by norm_num)).trans_lt (long.trans_lt ti)
    obtain ⟨side,cut⟩ := h.bay_side f lane.l lane.h (lo n) (hi n) (run n)
      ⟨le_self_add.trans late,it.le⟩ open'
    refine ⟨side,fun v hv => cut v ⟨hv.1,hv.2.trans (le_trans (le_of_eq ?_) late)⟩⟩
    ring
  choose S cut using way
  have top : c+41*j.s.high+308*j.s.high ≤ t := by
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans ((big (by norm_num : (349:Time) ≤ 351)).trans long)
  have pair (m n : Fin 3) (ne : P m < P n) (same : S m = S n) : False := by
    refine q.bay_one_open f lane (side:=S m) (lo m) ne (hi n) (s:=c+41*j.s.high)
      (start.trans le_self_add) (top.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans top⟩)
      (fun z hz => ⟨(run m).live z ⟨le_self_add.trans hz.1,hz.2.trans top⟩,cut m z hz⟩)
      (fun z hz => ⟨(run n).live z ⟨le_self_add.trans hz.1,hz.2.trans top⟩,?_⟩)
    rw [same]; exact cut n z hz
  obtain ⟨m,n,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt S (by simp)
  rcases lt_trichotomy (P m) (P n) with lt|eq|gt
  · exact pair m n lt same
  · exact ne (inj eq)
  exact pair n m gt same.symm

theorem Urgent.bay_full_from (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (last : t ≤ v+60000000*j.s.high)
    (out : e.planted r a t) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (long : pace j s (E+1) ≤ t) (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s t) :
    ∀ w ∈ Set.Icc (pace j s (E+1)) t, ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) w := by
  have first : pace j s 0 = s := by simp [pace]
  have low (n : ℕ) : s ≤ pace j s n := le_self_add
  have fin (n : ℕ) (hn : n ≤ E+1) : pace j s n ≤ t := (pace_mono j s hn).trans long
  obtain ⟨c,hc,same⟩ := still_count (e:=e) (r:=r) (E:=E) (pace_mono j s) (by rwa [first])
    (fun k lk kr bad => none k lk kr (fell_mono (low 0) long bad))
  have seen : e.planted r a (pace j s (c+1)) := fun k o z y =>
    out k o z ⟨y.1,y.2.trans (fin (c+1) (by omega))⟩
  obtain ⟨D,hD⟩ := exists_add_of_le (base.trans (low c))
  have pu : purged j.A (v+45490*j.s.high+D) = pace j s c := by
    rw [hD]; change v+45490*j.s.high+D+5700*j.s.high = _; ring
  have ord : pace j s c ≤ pace j s (c+1) := pace_mono j s (Nat.le_succ c)
  have fixed : Support.Fixed j e.y r (pace j s c) (pace j s (c+1)) := by
    have := q.near_fixed (u:=v+45490*j.s.high+D) (t:=pace j s (c+1)) f init big lane.shoal le_self_add
      (by rw [pu]; exact ord) ((fin (c+1) (by omega)).trans last) seen
      (fun k lk kr bad => none k lk kr (fell_mono (by rw [pu]; exact low c)
        (fin (c+1) (by omega)) bad)) (by rw [pu]; exact same)
    rwa [pu] at this
  have date : v+5654*j.s.high ≤ pace j s c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (base.trans (low c))
  have full := q.bay_no_hole f lane fixed date (le_of_eq (by unfold pace; push_cast; ring))
    ((fin (c+1) (by omega)).trans last) seen
  have start : pace j s c ≤ pace j s (E+1) := pace_mono j s (by omega)
  intro w hw k on
  by_cases band : r.L ≤ k ∧ k < r.R
  · exact stays_member (none k band.1 band.2) (low c) (start.trans hw.1) hw.2 (full k on)
  exact (out k ⟨on,by omega⟩ w ⟨le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    ((le_self_add.trans base).trans ((low _).trans hw.1)))),hw.2⟩).1

/-- The first loss after s, when it comes late, is that of a worn member. -/
theorem Urgent.bay_worn_from (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (last : w ≤ v+60000000*j.s.high)
    (out : e.planted r a w) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (lk : r.L ≤ k) (kr : k < r.R) (bad : e.falls k s w)
    (least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z)
    (dry : e.settledDry r s w)
    (long : pace j s (E+1)+4001*j.s.high ≤ w) : ∃ g c b', e.Worn r s g c b' w k ∧
      ∀ z ∈ Set.Icc c g, ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z := by
  obtain ⟨sw,gone,c₀,sc₀,cw₀,old⟩ := bad
  have none (T : Time) (Tw : T < w) (n) (ln : r.L ≤ n) (nr : n < r.R) : ¬fell j e.y n s T := by
    rintro ⟨z,hz,h⟩
    exact absurd (least n z ln nr h) (not_le.mpr (hz.2.trans_lt Tw))
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add last
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  have on : k < j.s.Q := by have := lane.h; omega
  have safe := rows k on
  rw [ps] at safe
  have sw' : s ≤ w := sc₀.trans cw₀.le
  obtain ⟨b',act,mem⟩ := outgoing cw₀ (safe.check (.inl rfl) (base.trans sw') le_rfl) sw old
  have late : pace j s (E+1)+2600*j.s.high+1400*j.s.high ≤ b' := by
    have h : pace j s (E+1)+2600*j.s.high+1400*j.s.high+j.s.high < b'+j.s.high := by
      refine lt_of_le_of_lt (le_trans (le_of_eq ?_) long) act.short
      ring
    exact (lt_of_add_lt_add_right h).le
  obtain ⟨D,hD⟩ := exists_add_of_le late
  let C : Time := pace j s (E+1)+2600*j.s.high+D
  have cb : C+1400*j.s.high = b' := by rw [hD]; change pace j s (E+1)+2600*j.s.high+D+_ = _; ring
  have pc : pace j s (E+1) ≤ C := le_self_add.trans le_self_add
  have sc : s ≤ C := le_self_add.trans pc
  have cbl : C ≤ b' := cb ▸ le_self_add
  have seen : e.planted r a b' := fun n o z y => out n o z ⟨y.1,y.2.trans act.before.le⟩
  have lb := act.before.le.trans last
  have whole := q.bay_full_from f init big lane lb seen base few (pc.trans cbl) (none b' act.before)
  let A : Time := pace j s (E+1)
  have sA : s ≤ A := le_self_add
  have Ab : A ≤ b' := pc.trans cbl
  obtain ⟨D',hD'⟩ := exists_add_of_le (base.trans sA)
  have pu : purged j.A (v+45490*j.s.high+D') = A := by
    rw [hD']; change v+45490*j.s.high+D'+5700*j.s.high = _; ring
  have fixed₀ : Support.Fixed j e.y r A b' := by
    have := q.near_fixed (u:=v+45490*j.s.high+D') (t:=b') f init big lane.shoal le_self_add
      (by rw [pu]; exact Ab) lb seen
      (fun n ln nr hurt => none b' act.before n ln nr (fell_mono (by rw [pu]; exact sA) le_rfl hurt))
      (by
        rw [pu]
        exact fun ⟨n,_,nr,gone',_⟩ => gone' (whole _ ⟨le_rfl,Ab⟩ n (by have := lane.h; omega)))
    rwa [pu] at this
  have clean := dry A b' sA act.before.le (le_trans (le_of_eq (by
    change pace j s (E+1)+_ = _; ring)) late) fixed₀ (whole A ⟨le_rfl,Ab⟩)
  have warm : A+390*j.s.high ≤ C :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans le_self_add
  have fixed : Support.Fixed j e.y r C b' := fixed₀.cut pc cbl le_rfl
  let z : Time := C+1133*j.s.high
  have zb : z+267*j.s.high = b' := by
    rw [←cb]; change C+1133*j.s.high+267*j.s.high = _; ring
  have g₀ : z+j.s.high+266*j.s.high = b' := by rw [←zb]; ring
  obtain ⟨spent,_⟩ := fixed.bay_loss f lane.l lane.h lk kr
    (fun t ht fray bad => clean t ⟨warm.trans ht.1,ht.2⟩ k lk kr
      ⟨fixed.run on ⟨cbl,le_rfl⟩ mem |>.live t ht,bad,fray⟩) (u:=z)
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) zb mem act gone
    (q.tied f lane.cover (((le_self_add.trans q.land.near.le).trans q.land.drySide.le).trans
      (le_self_add.trans (base.trans sc))) lb seen)
  exact ⟨z+j.s.high,C,b',⟨lk,kr,fixed,sc,cb,g₀,act.before,act.short,mem,gone,spent⟩,
    fun t ht => clean t ⟨warm.trans ht.1,ht.2.trans (g₀ ▸ le_self_add)⟩⟩

/-- Three worn losses, one after another, are impossible within 1,549,000 dwells. -/
theorem Urgent.bay_no_three_worn (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) {S P : Fin 3 → _} {G C B W : Fin 3 → Time}
    (worn : ∀ n, e.Worn r (S n) (G n) (C n) (B n) (W n) (P n))
    (step₁ : W 0 ≤ C 1) (step₂ : W 1 ≤ C 2) (start : v+51190*j.s.high ≤ C 0)
    (last : W 2 ≤ t) (budget : t ≤ v+60000000*j.s.high)
    (span : t ≤ v+1600190*j.s.high) (out : e.planted r a t)
    (dry : ∀ z ∈ Set.Icc (C 0) (G 0), ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z) : False := by
  have GB (n) : G n ≤ B n := by rw [←(worn n).mark]; exact le_self_add
  have BW (n) : B n ≤ W n := (worn n).read.le
  have CG (n) : C n+1134*j.s.high = G n := by
    have h : C n+1134*j.s.high+266*j.s.high = G n+266*j.s.high := by
      rw [(worn n).mark,←(worn n).long]; ring
    exact add_right_cancel h
  have CW (n) : C n ≤ W n := (le_self_add.trans (CG n).le).trans ((GB n).trans (BW n))
  have order (n n' : Fin 3) (h : n < n') : W n ≤ C n' := by
    fin_cases n <;> fin_cases n' <;> simp at h ⊢
    · exact step₁
    · exact step₁.trans ((CW 1).trans step₂)
    · exact step₂
  have WT (n) : W n ≤ t := by
    fin_cases n
    · exact (order 0 2 (by decide)).trans ((CW 2).trans last)
    · exact step₂.trans ((CW 2).trans last)
    exact last
  have GT (n) : G n ≤ t := (GB n).trans ((BW n).trans (WT n))
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add budget
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  rw [ps] at rows
  have after (n) : C 0 ≤ C n := by
    rcases eq_or_ne n 0 with rfl|ne
    · exact le_rfl
    exact (CW 0).trans (order 0 n (Fin.pos_of_ne_zero ne))
  have tops (n) : G 0 ≤ G n := by rw [←CG 0,←CG n]; exact add_le_add_left (after n) _
  have near (n) : G n ≤ C 0+((1549000:ℕ):Time)*j.s.high := by
    refine (GT n).trans (span.trans ?_)
    refine le_trans (le_of_eq ?_) (add_le_add_left start _)
    push_cast; ring
  have run (n) : MemberRun j.A (Seventeen.baseAt j.A e.y (P n)) (C 0) (G n) := by
    have on : P n < j.s.Q := by have := (worn n).hi; have := lane.h; omega
    refine spent_resident f ((rows _ on).narrow start (GT n))
      (q.band_young f init big (worn n).hi start ((GT n).trans budget))
      ((after n).trans (le_self_add.trans (CG n).le)) (near n) ?_ (worn n).spent
    have on' := (worn n).fixed
    refine (on'.run on ⟨on'.order,le_rfl⟩ (worn n).live).live _ ⟨le_self_add.trans (CG n).le,GB n⟩
  have differ (n n' : Fin 3) (h : n < n') : P n ≠ P n' := by
    intro eq
    refine (worn n).gone ?_
    rw [eq]
    exact (run n').live _ ⟨(after n).trans (CW n),(order n n' h).trans (le_self_add.trans (CG n').le)⟩
  have inj : Function.Injective P := by
    intro n n' eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact differ n n' h eq
    exact differ n' n h eq.symm
  have big {s t : Time} (st : s ≤ t) : C 0+s*j.s.high ≤ C 0+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have first := (worn 0).fixed.cut le_rfl (le_self_add.trans (CG 0).le) (GB 0)
  have mid : C 0+440*j.s.high ≤ G 0 := (big (by norm_num)).trans (CG 0).le
  have ac : a ≤ C 0 := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans start)))
  have dry₀ : ∀ n < j.s.Q, ∀ z ∈ Set.Icc (C 0) (G 0), member j.A (Seventeen.baseAt j.A e.y n) z →
      Support.frayed j e.y n z →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).doomed = true ∧
        j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).age.val) := by
    intro n on z hz live fray old
    have top := hz.2.trans (GT 0)
    by_cases band : r.L ≤ n ∧ n < r.R
    · exact dry z hz n band.1 band.2 ⟨live,old,fray⟩
    exact q.near_dry lane.cover.near_clear ⟨on,by omega⟩
      ⟨ac.trans hz.1,(top.trans budget).trans q.room.le⟩ (top.trans budget)
      (fun n o z' y => out n o z' ⟨y.1,y.2.trans top⟩) old
  refine q.bay_no_three f lane (first.cut le_rfl le_self_add mid)
    (big (by norm_num)) start ((mid.trans (GT 0)).trans budget)
    (fun k o z y => out k o z ⟨y.1,y.2.trans (mid.trans (GT 0))⟩) P inj
    (fun n => (worn n).lo) (fun n => (worn n).hi)
    (fun n => (run n).until le_self_add (mid.trans (tops n))) (fun n => ?_)
  refine first.bay_exposed_late f lane.l lane.h (worn n).lo (worn n).hi
    ((run n).until (le_self_add.trans (CG 0).le) (tops n)) dry₀ (fun z hz => ?_)
    (q.tied f lane.cover ac ((GT 0).trans budget) (fun k o z y => out k o z ⟨y.1,y.2.trans (GT 0)⟩))
    (big (by norm_num)) ?_
  · obtain ⟨i,_,lt,gt,open'⟩ := spent_open (run n) (near n) (worn n).spent
      ((big (by norm_num)).trans hz.1) (hz.2.trans (tops n))
    exact ⟨i,lt,gt,open'⟩
  rw [add_assoc,←add_mul]
  exact (big (by norm_num)).trans (CG 0).le

/-- A stretch of 166,150 dwells without a loss. -/
theorem Urgent.bay_free_stretch (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r a (GTargets.lastDate j v))
    (dry : e.settledDry r (dawn j v) (dusk j v))
    (tied : e.Tied r v) :
    ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk j v ∧
      ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have width : r.R ≤ r.L+21 := by
    have := r.middle (by have := lane.l; omega) (by have := lane.h; omega)
    unfold delta at this
    omega
  have dl : dusk j v ≤ GTargets.lastDate j v := (dusk_last j v) ▸ le_self_add
  have budget : dusk j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have seen : e.planted r a (dusk j v) := fun k o z y => out k o z ⟨y.1,y.2.trans dl⟩
  let O : Finset ℕ := (Finset.Ico r.L r.R).filter
    (fun k => ∃ o, o ≤ GTargets.lastDate j v ∧ e.original v k o)
  have pick : ∀ k, ∃ o, (k ∈ O → e.original v k o) := by
    intro k
    by_cases h : k ∈ O
    · obtain ⟨o,_,ho⟩ := (Finset.mem_filter.mp h).2
      exact ⟨o,fun _ => ho⟩
    exact ⟨0,fun h' => absurd h' h⟩
  choose D hD using pick
  let F (s : Time) : Finset ℕ := O.filter (fun k => s < D k+6500*j.s.high)
  have tie (s : Time) (ds : dawn j v ≤ s) (k w) (lk : r.L ≤ k) (kr : k < r.R) (hw : w ≤ dusk j v)
      (h : e.falls k s w) : ∃ k' ∈ F s, D k' ≤ w+6500*j.s.high := by
    obtain ⟨k',o,l',r',org,ol,wo,ow⟩ := tied k w lk kr hw (h.back ds)
    have mem : k' ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l',r'⟩,o,ol,org⟩
    have eq := (hD k' mem).once org
    exact ⟨k',Finset.mem_filter.mpr ⟨mem,by rw [eq]; exact h.after.trans_le wo⟩,by rwa [eq]⟩
  have main : ∀ n, ∀ s J, n ≤ 21 → dawn j v ≤ s → (F s).card = n →
      ¬e.wornRow r (dusk j v) (J+1) s →
      s+((tally n+(J+1)*166150:ℕ):Time)*j.s.high ≤ dusk j v →
      ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk j v ∧
        ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s J hn ds card chain room
    have free : s+((166150:ℕ):Time)*j.s.high ≤ dusk j v := spare (by omega) room
    rcases (F s).eq_empty_or_nonempty with none|some'
    · refine ⟨s,ds,free,fun k w lk kr hw h => ?_⟩
      obtain ⟨k',mem,_⟩ := tie s ds k w lk kr (hw.trans free) h
      rw [none] at mem
      exact absurd mem (Finset.notMem_empty _)
    obtain ⟨k₀,mem₀,least⟩ := Finset.exists_min_image (F s) D some'
    obtain ⟨on₀,near₀⟩ := Finset.mem_filter.mp mem₀
    have org := hD k₀ on₀
    obtain ⟨band₀,-⟩ := Finset.mem_filter.mp on₀
    obtain ⟨l₀,r₀⟩ := Finset.mem_Ico.mp band₀
    let s' : Time := D k₀+6500*j.s.high
    have fewer : (F s').card < n := by
      rw [←card]
      refine Finset.card_lt_card ⟨fun k hk => ?_,fun sub => ?_⟩
      · obtain ⟨x,y⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨x,near₀.trans y⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (sub mem₀)).2
    have step := tally_step fewer
    have ds' : dawn j v ≤ s' := ds.trans near₀.le
    by_cases far : s+((172650:ℕ):Time)*j.s.high < D k₀
    · refine ⟨s,ds,free,fun k w lk kr hw h => ?_⟩
      obtain ⟨k',mem,le⟩ := tie s ds k w lk kr (hw.trans free) h
      refine absurd (((least k' mem).trans le).trans (add_le_add_left hw _)) (not_le.mpr ?_)
      refine lt_of_le_of_lt (le_of_eq ?_) far
      push_cast; ring
    by_cases soon : D k₀ ≤ s+((((22-n)*2600+10501:ℕ)):Time)*j.s.high
    · refine ih _ fewer s' J (by omega) ds' rfl (fun h => chain (h.back near₀.le)) ?_
      refine spend (A:=(22-n)*2600+17001) ?_ (by omega) room
      refine (add_le_add_left soon _).trans (le_of_eq ?_)
      push_cast; ring
    push Not at far soon
    have sD : s < D k₀ := le_self_add.trans_lt soon
    have fits : 172650 ≤ tally n+(J+1)*166150 := tally_fits step
    have reach' : s+((172650:ℕ):Time)*j.s.high ≤ dusk j v := spare (c:=172650) fits room
    have top₀ : D k₀ ≤ dusk j v := le_trans far reach'
    obtain ⟨k,w,lk,kr,wt,bad,first⟩ := first_fall (e:=e) (s:=s) (t:=D k₀) r
      ⟨k₀,D k₀,l₀,r₀,le_rfl,org.2.1,org.2.2.1,s,le_rfl,sD,
        fun u hu => org.2.2.2 u ⟨ds.trans hu.1,hu.2⟩⟩
    have wd := wt.trans top₀
    obtain ⟨k',mem',le'⟩ := tie s ds k w lk kr wd bad
    have late : D k₀ ≤ w+6500*j.s.high := (least k' mem').trans le'
    have few : (e.bare r s).card ≤ 21-n := by
      have disj : Disjoint (e.bare r s) (F s) := by
        refine Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_filter.mp hx).2 ?_)
        exact (hD x (Finset.mem_filter.mp hx').1).2.2.2 s ⟨ds,sD.trans_le (least x hx')⟩
      have sub : e.bare r s ∪ F s ⊆ Finset.Ico r.L r.R := by
        refine Finset.union_subset (Finset.filter_subset _ _) ?_
        exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint disj,Nat.card_Ico] at this
      omega
    have long : pace j s (21-n+1)+4001*j.s.high ≤ w := by
      refine le_of_add_le_add_right (a:=6500*j.s.high) (le_trans (le_of_eq ?_) (soon.le.trans late))
      rw [show 22-n = 21-n+1 by omega]
      unfold pace
      push_cast; ring
    obtain ⟨g,c,b',worn,clean⟩ := q.bay_worn_from f init big lane (wd.trans budget)
      (fun n o z y => seen n o z ⟨y.1,y.2.trans wd⟩) ((dawn_late j v).trans ds) few lk kr bad first
      (fun c b sc bw => dry c b (ds.trans sc) (bw.trans wd)) long
    have ws : w ≤ s' := wt.trans le_self_add
    cases J with
    | zero => exact absurd ⟨s,g,c,b',w,k,le_rfl,wd,worn,clean,trivial⟩ chain
    | succ J =>
      refine ih _ fewer s' J (by omega) ds' rfl
        (fun h => chain ⟨s,g,c,b',w,k,le_rfl,wd,worn,clean,h.back ws⟩) ?_
      refine spend (A:=179150) ?_ (by omega) room
      refine (add_le_add_left far _).trans (le_of_eq ?_)
      push_cast; ring
  have size : (F (dawn j v)).card ≤ 21 := by
    have := Finset.card_le_card ((Finset.filter_subset (fun k => dawn j v < D k+6500*j.s.high) O).trans
      (Finset.filter_subset _ _))
    rw [Nat.card_Ico] at this
    exact this.trans (by omega)
  refine main _ (dawn j v) 2 size le_rfl rfl ?_ ?_
  · rintro ⟨s₀,g₀,c₀,b₀,w₀,k₀,h₀,t₀,W₀,D₀,s₁,g₁,c₁,b₁,w₁,k₁,h₁,t₁,W₁,-,s₂,g₂,c₂,b₂,w₂,k₂,h₂,t₂,W₂,-,-⟩
    refine q.bay_no_three_worn f init big lane (S:=![s₀,s₁,s₂]) (P:=![k₀,k₁,k₂]) (G:=![g₀,g₁,g₂])
      (C:=![c₀,c₁,c₂]) (B:=![b₀,b₁,b₂]) (W:=![w₀,w₁,w₂]) (t:=dusk j v) ?_
      (h₁.trans W₁.after) (h₂.trans W₂.after) (((dawn_late j v).trans h₀).trans W₀.after) t₂ budget ?_ seen D₀
    · intro n; fin_cases n <;> assumption
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have := tally_mono size
  rw [tally_top] at this
  refine (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show _ ≤ 1462315 by omega)) zero_le) _).trans (le_of_eq ?_)
  unfold dawn dusk
  push_cast; ring

/-- A stretch of 166,150 dwells without a loss holds a still slot. -/
theorem Urgent.bay_still_of_free (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r a (GTargets.lastDate j v))
    (some₀ : ∃ x, dawn j v ≤ x ∧ x+((166150:ℕ):Time)*j.s.high ≤ dusk j v ∧
      ∀ k w, r.L ≤ k → k < r.R → w ≤ x+((166150:ℕ):Time)*j.s.high → ¬e.falls k x w) :
    ∃ n, 1 ≤ n ∧ n ≤ 26 ∧ e.Still r a v n := by
  obtain ⟨x,dx,xd,free⟩ := some₀
  have dl : dusk j v ≤ GTargets.lastDate j v := (dusk_last j v) ▸ le_self_add
  have budget : dusk j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have some' : ∃ n, x+57200*j.s.high ≤ slot j v n+3700*j.s.high := by
    refine ⟨27,le_trans ?_ dl⟩
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _) xd
    norm_num
  obtain ⟨n,lo,min⟩ : ∃ n, x+57200*j.s.high ≤ slot j v n+3700*j.s.high ∧
      ∀ m < n, ¬x+57200*j.s.high ≤ slot j v m+3700*j.s.high :=
    ⟨Nat.find some',Nat.find_spec some',fun _ h => Nat.find_min some' h⟩
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have one : 1 ≤ n := by
    by_contra! no
    obtain rfl : n = 0 := by omega
    refine absurd ((add_le_add_left dx _).trans lo) (not_le.mpr ?_)
    unfold dawn slot
    rw [show v+45490*j.s.high+((0:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+49190*j.s.high by
      push_cast; ring,show v+51200*j.s.high+57200*j.s.high = v+108400*j.s.high by ring]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' one
  have before := not_le.mp (min m (by omega))
  have hi : slot j v (m+1+1)+3700*j.s.high ≤ x+((166150:ℕ):Time)*j.s.high := by
    rw [slot_step,slot_step]
    refine le_trans (le_of_eq ?_) ((add_le_add_left before.le (108950*j.s.high)).trans (le_of_eq ?_))
    · ring
    push_cast; ring
  have fin := hi.trans xd
  have small : m+1 ≤ 26 := by
    by_contra! no
    refine absurd (fin.trans_lt (?_ : dusk j v < GTargets.lastDate j v)) (not_lt.mpr
      (add_le_add_left (slot_mono j v (show 27 ≤ m+1+1 by omega)) _))
    rw [←dusk_last]
    exact lt_add_of_pos_right _ (mul_pos (by norm_num) pos)
  have none (k) (lk : r.L ≤ k) (kr : k < r.R) : ¬fell j e.y k x (slot j v (m+1+1)+3700*j.s.high) := by
    rintro ⟨w,hw,h⟩
    exact free k w lk kr (hw.2.trans hi) h
  have xs : x ≤ slot j v (m+1)+3700*j.s.high := le_self_add.trans lo
  have ss : slot j v (m+1)+3700*j.s.high ≤ slot j v (m+1+1)+3700*j.s.high :=
    add_le_add_left (slot_mono j v (Nat.le_succ _)) _
  have few : (e.bare r x).card ≤ 21 := by
    have := Finset.card_le_card (Finset.filter_subset
      (fun k => ¬member j.A (Seventeen.baseAt j.A e.y k) x) (Finset.Ico r.L r.R))
    rw [Nat.card_Ico] at this
    have width := r.middle (by have := lane.l; omega) (by have := lane.h; omega)
    unfold delta at width
    exact this.trans (by omega)
  have beat : pace j x (21+1) = x+57200*j.s.high := by unfold pace; push_cast; ring
  have full := q.bay_full_from f init big lane (fin.trans budget)
    (fun k o z y => out k o z ⟨y.1,y.2.trans (fin.trans dl)⟩) ((dawn_late j v).trans dx) few
    (by rw [beat]; exact lo.trans ss) none
  refine ⟨m+1,one,small,fun k o z y => out k o z ⟨y.1,y.2.trans (fin.trans dl)⟩,
    fun k lk kr bad => none k lk kr (fell_mono xs le_rfl bad),?_⟩
  rintro ⟨k,lk,kr,missing,_⟩
  exact missing (full _ ⟨by rw [beat]; exact lo,ss⟩ k (by have := lane.h; omega))

/-- A still slot between slot 1 and slot 26. -/
theorem Urgent.bay_still_of_tied (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r a (GTargets.lastDate j v))
    (dry : e.settledDry r (dawn j v) (dusk j v))
    (tied : e.Tied r v) : ∃ n, 1 ≤ n ∧ n ≤ 26 ∧ e.Still r a v n :=
  q.bay_still_of_free f init big lane out (q.bay_free_stretch f init big lane out dry tied)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.bay_still_of_tied
