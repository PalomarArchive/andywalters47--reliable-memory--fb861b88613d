module

public import Mine.WideGoal
public import Mine.NearFull
public import Gacs.Paper.S17.Relight.BandOutside
public import Mine.ShoreFace
public import Mine.NearThaw
public import Gacs.Paper.S17.ScarSurvey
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

/- A paid outward pulse cannot be supported inside the first 21 pitches after
a strike. A reading tracing the pulse crosses one pitch or starts a witness.
The depth behind that witness crosses only the pitches still ahead of it. -/
namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen NearTurn
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b s t u v : Time}
  {e : j.RecoveryWindow} {c : Bool}

namespace DepthTip
def after (j : Stage p d) (v : Time) (n : ℕ) := v+20*j.s.high+((n:Time)+1)*(2*j.s.high)

theorem inspect (q : e.Urgent i v a b) (on : n < j.s.Q) (lo : after j v n ≤ t)
    (hi : t ≤ v+60000000*j.s.high) :
    viewed j.A (seatAt j e.y c n) t ∧ j.A.M.P.upper ≤ t := by
  have long : v+20*j.s.high ≤ t := le_self_add.trans lo
  have warm : j.s.high ≤ t :=
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 20)).trans (le_add_self.trans long)
  refine ⟨(q.search_area (l:=e.y) (h:=e.y+(j.s.Q:ℤ)*j.M.B) le_rfl le_rfl
    (x:=seatAt j e.y c n) ?_).2 t ⟨long,hi⟩,warm⟩
  have on' : (NearTurn.seat j c n:ℤ) < j.s.Q := by exact_mod_cast seat_lt (c:=c) on
  have pos : 0 < j.M.B := (limits j.s).2.1
  have h := mul_lt_mul_of_pos_right on' (show (0:ℤ) < j.M.B by positivity)
  have h' : (0:ℤ) ≤ (NearTurn.seat j c n : ℤ)*j.M.B := by positivity
  change e.y-j.M.B ≤ e.y+(NearTurn.seat j c n:ℤ)*j.M.B ∧
    e.y+(NearTurn.seat j c n:ℤ)*j.M.B < e.y+(j.s.Q:ℤ)*j.M.B+j.M.B
  omega

theorem next_index (on : n+1 < j.s.Q) :
    (NearTurn.seat j c (n+1):ℤ)+sign (!c) = NearTurn.seat j c n := by
  cases c <;> simp [NearTurn.seat,sign]; omega

theorem tip_index (c : Bool) (pos : 0 < j.s.Q) :
    (NearTurn.seat j c 0:ℤ) = endAddr j.s (!c) := by
  cases c <;> simp only [NearTurn.seat,endAddr,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_true,ite_false] <;> omega

theorem earlier (lo : after j v (n+1) ≤ t) (span : t < u+2*j.s.high) :
    after j v n ≤ u := by
  apply le_of_add_le_add_right (a:=2*j.s.high)
  exact (le_of_eq (by unfold after; push_cast; ring : after j v n + 2*j.s.high = after j v (n+1))).trans
    (lo.trans span.le)

theorem no_depth (q : e.Urgent i v a b) (f : funded j.s) :
    ∀ n, n < j.s.Q → ∀ t, after j v n ≤ t → t ≤ v+60000000*j.s.high →
    (spot j (seatAt j e.y c n) t).kind.live →
    index (spot j (seatAt j e.y c n) t).toHead = NearTurn.seat j c n →
    depthAt j.A (seatAt j e.y c n) t (!c) ≤ n+1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro on t lo hi alive idx
    by_contra! deep
    obtain ⟨view,warm⟩ := inspect (c:=c) q on lo hi
    obtain ⟨u,ut,span,made,far,sib,ne⟩ := Seventeen.watched j.ground (actualStrict j).watch
      view alive warm deep
    have old : index (atCell j.A ⟨seatAt j e.y c n,u⟩).toHead = NearTurn.seat j c n :=
      (Locus.live_index ((j.protocol f).table.switch _ _
      (Gap15.Table.vertical made sib.1 alive)) alive).trans idx
    cases n with
    | zero =>
      exact ne (old.trans (tip_index c on))
    | succ m =>
      have there := (Thirteen.same_colony sib).mpr ne
      rw [old, next_index on,seat_back on] at there
      have peer := sib.2.1
      rw [seat_back on] at peer far
      exact (ih m (by omega) (by omega) u (earlier lo span) (ut.le.trans hi) peer there).not_gt far

def ticket (z : Control.D j.s) (dir : Bool) :=
  0 < (Control.meter z).val ∧ points z.repair.frozen dir

theorem source {I : Ten.Input (Control.S j.s)} {z : Control.D j.s} (step : Control.Follows I z)
    (here : z.kind = .member) (paid : ticket (j:=j) z c) :
    I.center.2.kind = .member ∧ Control.Gate.bears I (Control.slots I) c := by
  obtain ⟨pay,pt⟩ := paid
  have good : Control.Gate.eligible I (Control.slots I) := by
    by_contra bad
    rw [Control.meter_write step here,Control.syncClock,Control.Gate.clock,
      Control.Gate.charge,ite_eq_right (by simpa using bad)] at pay
    exact absurd pay (by decide)
  obtain ⟨old,same,_,v,aim,why⟩ := good
  have pin : z.repair.frozen = (Control.cells I).center.frozen :=
    ((step.freeze old (by rw [here]; trivial)).trans (by rw [←Control.pinWrite_eq]; rfl)).trans same.symm
  rw [pin] at pt
  have e : v = c := by
    unfold points at pt aim
    cases v <;> cases c <;> simp at pt aim ⊢ <;> omega
  subst v
  exact ⟨old,pt,why⟩

theorem member_paid {z : Control.D j.s} (paid : 0 < (Control.meter z).val) :
    z.kind = .member := by
  by_contra bad
  have eq : Control.meter z = 0 := ite_eq_right bad
  rw [eq] at paid
  exact absurd paid (by decide)

theorem demand {I : Ten.Input (Control.S j.s)}
    (h : Control.Gate.bears I (Control.slots I) c)
    (old : I.center.2.kind = .member)
    (lx : Twelve.legal (Control.cells I).center.toHead)
    (ly : I.adjacent c = true → Twelve.legal ((Control.cells I).side c).toHead) :
    I.adjacent c = true ∧ (I.side c).2.kind = .member ∧
    ¬endCell c (Control.cells I).center.toHead ∧
    index ((Control.cells I).side c).toHead = index (Control.cells I).center.toHead + sign c ∧
    (delta < ((I.side c).2.depth c).val ∨ ticket (j:=j) (I.side c).2 c) := by
  rcases h.2 with ⟨_,_,adj,_,fit,_,_,_,_,_,dep⟩|⟨got,_,_,more⟩
  · have ix := fit.this.2
    have iy := fit.that.2
    have next := fit.next
    refine ⟨adj,fit.that.1,?_,?_,.inl dep⟩
    · unfold endCell index
      rw [Int.emod_eq_of_lt ix.1 ix.2]
      intro endp
      rw [next,endp] at iy
      cases c <;> simp [endAddr,sign] at iy
    · unfold index
      rw [Int.emod_eq_of_lt ix.1 ix.2,Int.emod_eq_of_lt iy.1 iy.2,next]
  have m := member_paid (j:=j) (z:=(I.side c).2) more
  have notend := fun tip => end_apart (j:=j) old tip lx (ly got.1.1) got.1.2 m
  exact ⟨got.1.1,m,notend,(Thirteen.same_colony got.1.2).mpr notend,.inr ⟨more,got.2.2⟩⟩

/-- After the time needed to read back through the first n+1 pitches a paid pulse
pointing at the strike is impossible. The transmitted pulse needs one earlier pitch
per hop. At emission the remaining support has to fit between that pitch and the end. -/
theorem no_ticket (q : e.Urgent i v a b) (f : funded j.s) :
    ∀ n, n < j.s.Q → n ≤ 21 → ∀ t, after j v n ≤ t → t ≤ v+60000000*j.s.high →
    index (spot j (seatAt j e.y c n) t).toHead = NearTurn.seat j c n →
    ¬ticket (j:=j) (j.data (seatAt j e.y c n) t) (!c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro on short t lo hi idx pay
    have now := member_paid (j:=j) pay.1
    have alive : (atCell j.A ⟨seatAt j e.y c n,t⟩).kind.live := by
      change (j.data (seatAt j e.y c n) t).kind.live
      rw [now]; trivial
    obtain ⟨view,warm⟩ := inspect (c:=c) q on lo hi
    obtain ⟨u,ut,span,made,_⟩ := Seventeen.reads_back j.ground view alive warm
    let x := seatAt j e.y c n
    have step : Control.Follows (j.inputAt x u) (j.data x t) := j.physical (atTime j.h u) x _ made
    obtain ⟨old,bears⟩ := source (j:=j) step now pay
    have live : (atCell j.A ⟨x,u⟩).kind.live := by
      change (j.inputAt x u).center.2.kind.live
      rw [old]; trivial
    have prev : index (Control.cells (j.inputAt x u)).center.toHead = NearTurn.seat j c n :=
      (Locus.live_index ((j.protocol f).table.switch _ _
        (Gap15.Table.vertical made live alive)) alive).trans idx
    have legal (adj : (j.inputAt x u).adjacent (!c) = true) :
        Twelve.legal ((Control.cells (j.inputAt x u)).side (!c)).toHead := by
      change Twelve.legal ((j.inputAt x u).side (!c)).2.repair.toHead
      rw [side_at adj]
      exact legal_spot j _ _
    obtain ⟨adj,mem,ne,place,or⟩ := demand (j:=j) bears old (legal_spot j x u) legal
    cases n with
    | zero =>
      exact ne (prev.trans (tip_index c on))
    | succ m =>
      have atnext : (j.inputAt x u).side (!c) = j.cell (j.A.h (seatAt j e.y c m) u) := by
        rw [side_at adj]
        unfold x
        rw [seat_back on]
      rw [prev,next_index on] at place
      change index ((j.inputAt x u).side (!c)).2.repair.toHead = _ at place
      rw [atnext] at place or mem
      have inside : m < j.s.Q := by omega
      have t₀ := earlier lo span
      rcases or with deep | next
      · have good : (spot j (seatAt j e.y c m) u).kind.live := by
          change (j.cell (j.A.h (seatAt j e.y c m) u)).2.kind.live
          rw [mem]; trivial
        have bound := no_depth (c:=c) q f m inside u t₀ (ut.le.trans hi) good place
        exact deep.not_ge (bound.trans (by unfold delta; omega))
      exact ih m (by omega) inside (by omega) u t₀ (ut.le.trans hi) place next
#print axioms no_ticket

end DepthTip

open Chain LipCount
variable {k : ℕ} {X T : Time} {r : Rims j.s}

/-- Calendar and port access under just nearClear, including a genuine end. -/
theorem Urgent.verge_kept_at (q : e.Urgent i v a b) (f : funded j.s) (cover : e.nearClear r)
    (c : Calendar e v b X) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (fl : flank (j:=j) r k) (from₀ : X ≤ t+2*j.s.high) (stop : t ≤ T) : Kept e k t := by
  have ev : t ≤ e.v := stop.trans (last.trans q.room.le)
  rcases le_or_gt a t with now|early
  · have run := q.near_standing cover fl ⟨now,ev⟩ (fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩)
    exact ⟨run.live t ⟨now,le_rfl⟩,run.tests t ⟨now,le_rfl⟩,q.still_at f fl.1 run,
      q.near_age cover fl ⟨now,ev⟩ (stop.trans last) (fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩),
      q.quiet k fl.1 (cover k fl.1 fl.2) t ⟨now,ev⟩ run⟩
  obtain ⟨old,back⟩ := q.early_date c from₀ early
  obtain ⟨row,low⟩ := q.settled_back (back.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num [calendarWait]) zero_le) _)) old
  refine ⟨(row.2.2 k fl.1).2,?_,placed_of_members row fl.1,low k fl.1,(row.2.2 k fl.1).1.2⟩
  refine early_test f q.core.size q.first q.hit fl.1 (back.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) ev fun y u hit side _ _ _ => ?_
  exact (cover k fl.1 fl.2) ⟨y,u,hit,side⟩

theorem Urgent.verge_kept_at_joint (q : e.Urgent i v a b) (f : funded j.s) (cover : e.nearClear r)
    (c : Calendar e v b X) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (on : k+1 < j.s.Q) (out : k+1 < r.L ∨ r.R ≤ k) (from₀ : X ≤ t+2*j.s.high) (stop : t ≤ T) :
    joint j.A e.y t k := by
  rcases le_or_gt a t with now|early
  · exact q.near_joint f cover on out ⟨now,stop.trans (last.trans q.room.le)⟩
      (fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩)
  obtain ⟨old,back⟩ := q.early_date c from₀ early
  exact (q.settled_back (back.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num [calendarWait]) zero_le) _)) old).1.1.1.2 k on


/-- The outward face of the long flank is never adjusted across the work-period
boundary. There may be no short flank at all. No assumptions on struck pitches. -/
theorem Urgent.brink_no_back (q : e.Urgent i v a b) (f : funded j.s) (cover : e.nearClear r)
    (short : (r.L = 0 ∧ r.R ≤ 21) ∨ (r.R = j.s.Q ∧ j.s.Q ≤ r.L+21)) (size : 900000000000 ≤ j.s.Q) (late : 300000000002*j.s.high < b)
    (kin₀ : k < j.s.Q) {dir : Bool} (at' : if dir then k+1 = r.L else k = r.R) (au : a ≤ u) (last : u ≤ v+60000000*j.s.high)
    (seen : e.planted r a u)
    (_zero : (spot j (baseAt j.A e.y k) u).age.on = 0)
    (sync : Seventeen.moves (Control.pulseRead (j.inputAt (baseAt j.A e.y k) u))
      (j.data (baseAt j.A e.y k) u).depth)
    (paid : Control.permitted (j.inputAt (baseAt j.A e.y k) u)) :
    (j.data (baseAt j.A e.y k) u).raise = true := by
  exfalso
  obtain ⟨X,c⟩ := q.calendar late
  have kin : k < j.s.Q ∧ (k < r.L ∨ r.R ≤ k) := by
    cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at at' <;> omega
  obtain ⟨on,ext⟩ := kin
  have two : 2*j.s.high ≤ X := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans c.old
  have eq : X-2*j.s.high+2*j.s.high = X := tsub_add_cancel_of_le two
  have back {t : Time} (ht : X-2*j.s.high ≤ t) : X ≤ t+2*j.s.high := eq.ge.trans (add_le_add_left ht _)
  have date {t : Time} (ht : X-2*j.s.high ≤ t) : e.u ≤ t+6*j.s.high := by
    refine c.seen.trans ((add_le_add_left (back ht) _).trans ?_)
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by rw [←NNReal.coe_le_coe]; norm_num) zero_le) _
  obtain ⟨g,pg,_⟩ := sync
  have pg : points (spot j (baseAt j.A e.y k) u).frozen g := pg
  have marked := marked_of pg
  have Xu : X < u := by
    by_contra! no
    refine marked (q.row_cold f c size on ?_ no)
    refine q.land.starts.trans (q.land.near.ge.trans ((add_le_add_left au _).trans ?_))
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have kept (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) u) :
      Kept e n t := q.verge_kept_at f cover c last seen ⟨on,out⟩ (back ht.1) ht.2
  have order : X-2*j.s.high ≤ u := tsub_le_self.trans Xu.le
  have run (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) :
      MemberRun j.A (baseAt j.A e.y n) (X-2*j.s.high) u :=
    ⟨j.ground,order,fun t ht => (kept n on out t ht).live,fun t ht => (kept n on out t ht).test⟩
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) (t)
      (ht : t ∈ Set.Icc (X-2*j.s.high) u) : joint j.A e.y t n :=
    q.verge_kept_at_joint f cover c last seen on out (back ht.1) ht.2
  have cold (n) (on : n < j.s.Q) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) X) :
      (plate j e.y t n).frozen.val = 0 := q.row_cold f c size on (date ht.1) ht.2
  have here : (j.data (baseAt j.A e.y k) u).kind = .member := (run k on ext).live u ⟨order,le_rfl⟩
  have full : (j.data (baseAt j.A e.y k) u).syncWait.val = 128 := LipCount.permitted_full here paid
  have room : X+83*j.M.P.upper ≤ u := by
    have hX : X ∈ Set.Icc (X-2*j.s.high) u := ⟨tsub_le_self,Xu.le⟩
    have zero := cold_sync ((run k on ext).until hX.1 hX.2) eq.le
      (cold k on X ⟨tsub_le_self,le_rfl⟩)
    obtain ⟨n,cost,low⟩ := meter_paid (Side.sub k (run k on ext) hX.1 Xu.le le_rfl) zero
    have big : (128:Time) ≤ n := by exact_mod_cast full.symm.trans_le low
    have h : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
    have q := mul_le_mul_of_nonneg_right big (zero_le : 0 ≤ j.M.P.lower)
    rw [←NNReal.coe_le_coe] at h q cost ⊢
    push_cast at h q cost ⊢
    linarith [j.M.P.upper.coe_nonneg]
  have hu : u ∈ Set.Icc (X-2*j.s.high) u := ⟨order,le_rfl⟩
  have home : g = dir := by
    by_contra ne
    have ge : g = !dir := by cases g <;> cases dir <;> simp_all
    rw [ge] at pg
    cases dir
    · simp only [Bool.false_eq_true,ite_false] at at'
      refine paid_shore (j:=j) (c:=fun n => baseAt j.A e.y (k+n)) (N:=j.s.Q-1-k) (dir:=true) (X:=X)
        ?_ eq.le ?_ ?_ ?_ ?_ (j.s.Q-1-k) 0 (by omega)
        u hu (by change 0 < (j.data (baseAt j.A e.y k) u).syncWait.val; omega) pg
      · exact fun n hn => (j.pitch_next e.y (k+n)).1
      · exact fun n hn => run _ (by omega) (by omega)
      · exact fun n hn t ht => tied (k+n) (by omega) (by omega) t ht
      · intro t ht
        exact end_seat true (by omega) (kept _ (by omega) (by omega) t ht).seat (by simp; omega)
      · exact fun n hn t ht _ => cold _ (by omega) t ht
    simp only [ite_true] at at'
    refine paid_shore (j:=j) (c:=fun n => baseAt j.A e.y (k-n)) (N:=k) (dir:=false) (X:=X)
      ?_ eq.le ?_ ?_ ?_ ?_ k 0 (by omega)
      u hu (by change 0 < (j.data (baseAt j.A e.y k) u).syncWait.val; omega) pg
    · intro n hn
      have := (j.pitch_next e.y (k-(n+1))).2
      rw [show k-(n+1)+1 = k-n by omega] at this
      exact this
    · exact fun n hn => run _ (by omega) (by omega)
    · intro n hn t ht
      have := tied (k-(n+1)) (by omega) (by omega) t ht
      unfold joint at this
      rw [show k-(n+1)+1 = k-n by omega] at this
      exact Thirteen.swap _ _ _ this
    · intro t ht
      exact end_seat false (by omega) (kept _ (by omega) (by omega) t ht).seat (by simp)
    · exact fun n hn t ht _ => cold _ (by omega) t ht

  subst g
  let n := if dir then j.s.Q-1-k else k
  have sd : n ≤ 21 := by
    cases dir <;> simp only [n,Bool.false_eq_true,ite_true,ite_false] at * <;> omega
  have atn : NearTurn.seat j (!dir) n = k := by
    cases dir <;> simp [NearTurn.seat,n]; omega
  have stamp : DepthTip.after j v n ≤ u := by
    change X+83*j.s.high ≤ u at room
    apply le_trans _ room
    have le : (n:Time) ≤ 21 := by exact_mod_cast sd
    have bound := mul_le_mul_of_nonneg_right le (zero_le : 0 ≤ j.s.high)
    have close := c.close
    unfold DepthTip.after
    rw [←NNReal.coe_le_coe] at bound close ⊢
    push_cast at bound close ⊢
    linarith [j.s.high.coe_nonneg]
  have ban := DepthTip.no_ticket (c:= !dir) q f n (by omega) sd u stamp last
  unfold seatAt at ban
  rw [atn,Bool.not_not] at ban
  apply ban
  · have addr := (kept k on ext u hu).seat
    change (spot j (baseAt j.A e.y k) u).addr.val = (k:ℤ) at addr
    rw [index,addr,Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨?_,pg⟩
  have eq : Control.meter (j.data (baseAt j.A e.y k) u) =
      (j.data (baseAt j.A e.y k) u).syncWait := ite_eq_left here
  rw [eq,full]; decide

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.brink_no_back

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- Away from the two facing pitches all true inward ports see
ordinary siblings while the old pieces have survived. -/
theorem tip_near_ports (f : funded j.s) (cover : e.nearClear r)
    (g : flank (j:=j) r k) (fixed : ¬lip (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (seen : e.planted r a t) :
    innerPortsOn (j.readControl (Nineteen.place j.s e.y k) t) := by
  let y := Nineteen.place j.s e.y k
  have main := q.near_standing cover g date seen
  refine ⟨q.quiet k g.1 (cover k g.1 g.2) t date main,?_⟩
  intro d
  by_cases inside : endCell d (j.occupant y t).toHead
  · exact Or.inl inside
  have ne : (k:ℤ) ≠ endAddr j.s d := by
    change ¬ index (j.markAt (Nineteen.place j.s e.y k) t).toHead = _ at inside
    rw [index,q.still_at f g.1 main,Int.emod_eq_of_lt (by omega)
      (by change (k:ℤ) < j.s.Q; have := g.1; omega)] at inside
    exact inside
  obtain ⟨l,s,eq⟩ := companion (e:=e) g fixed ne
  have peer : MemberRun j.A (near j.A y d) a t := by
    rw [show near j.A y d = _ from eq]
    exact q.near_standing cover s date seen
  have bond := q.bond f g.1 main peer inside
  have one := seen k g t ⟨date.1,le_rfl⟩
  have two := peer.live _ ⟨date.1,le_rfl⟩
  have link := j.contact_on bond.2.2.2.1 one.1 two (main.tests t ⟨date.1,le_rfl⟩)
  have same : (j.readControl y t).side d = j.cell (j.h (near j.A y d) t) := link.2
  refine Or.inr ⟨⟨link.1,?_⟩,?_,?_,?_⟩
  · change siblings _ ((Control.actor ((j.readControl y t).side d)).toCell) d
    rw [same]
    exact bond
  · change ((j.readControl y t).side d).2.kind = _
    rw [same]
    exact two
  · change commonOn (j.occupant y t) ((j.readControl y t).side d).2.repair.toCell
    rw [same]
    refine common_on (Thirteen.link_facts _ _ _ bond).1 one.2 ?_
    change (j.occupant (near j.A y d) t).age.on < j.s.U-1
    rw [show near j.A y d = _ from eq]
    exact (seen _ s t ⟨date.1,le_rfl⟩).2
  change serene ((j.readControl y t).side d).2.repair.toCell
  rw [same]
  have rest := q.quiet l s.1 (cover l s.1 s.2) t date (q.near_standing cover s date seen)
  rw [← eq] at rest
  exact rest
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain Gap15
open scoped Classical ENNReal
noncomputable section
namespace GTargets
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
  {i k : ℕ} {a b t v : Time} {r : Rims j.s}

/-- At the first terminal visit the only possible backwards move would be on a lip.
The same patient stamp as for the membership test rules out a downwards correction. -/
theorem verge_retain_age (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (small : (r.L = 0 ∧ r.R ≤ 21) ∨ (r.R = j.s.Q ∧ j.s.Q ≤ r.L+21)) (ext : flank (j:=j) r k) (later : b < t)
    (stop : t ≤ e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : ∀ n, flank (j:=j) r n → ∀ w ∈ Set.Ico a t, e.durable n w)
    (hold : ∀ w ∈ Set.Icc a t, member j.A (Nineteen.place j.s e.y k) w) : e.durable k t := by
  let y := Nineteen.place j.s e.y k
  have inside := cover _ ext.1 ext.2
  have lag : a+j.s.high ≤ b := by
    have paid := q.land.near
    rw [two_mul] at paid
    exact (add_le_add_right le_self_add _).trans paid.le
  have ab : a ≤ b := le_self_add.trans lag
  by_contra lost
  obtain ⟨w,bw,wt,sw,bad,_⟩ := firstExit (x:=y)
    (P:=fun z => (j.A.F z).kind = .member ∧ (j.A.F z).age.on < j.s.U-1)
    j.ground.regular.right j.ground.regular.finite later.le
    (q.start_row ext.1 ⟨ab,le_rfl⟩) lost
  have safe := q.tested ext.1 inside (ab.trans bw.le) (wt.trans stop)
  obtain ⟨u,read,mem⟩ := outgoing (x:=y) bw safe sw
    (fun _ h => (seen k ext _ ⟨ab.trans h.1,h.2.trans_le wt⟩).1)
  have au := (lt_of_add_lt_add_right ((lag.trans bw.le).trans_lt read.short)).le
  have ut := read.before.trans_le wt
  have past : e.planted r a u := fun n side z d => seen n side z ⟨d.1,d.2.trans_lt ut⟩
  have age := q.near_age cover ext ⟨au,ut.le.trans stop⟩ (ut.le.trans short) past
  by_cases tip : lip (j:=j) r k
  case neg =>
    have ports := q.tip_near_ports f cover ext tip ⟨au,ut.le.trans stop⟩ past
    have step := j.whole_writeOn (j.physical (atTime j.h u) y _ read.called) mem ports
      (seen k ext u ⟨au,ut⟩).2
    have price : (j.A.F (j.A.h y w)).age.on ≤ (stateRow j.r j.h e.y u k).age.on+1 := step.2
    have := q.core.size
    exact bad ⟨step.1,by omega⟩
  have live := hold w ⟨ab.trans bw.le,wt⟩
  obtain ⟨dir,edge⟩ : ∃ dir : Bool, if dir then k+1 = r.L else k = r.R := by
    rcases tip.2 with yes|no
    · exact ⟨true,yes⟩
    exact ⟨false,no⟩
  have aim := q.brink_no_back f cover small (Stage.settled_width j big)
    (q.late_start f init big) ext.1 edge au (ut.le.trans short) past
  have price : (j.A.F (j.A.h y w)).age.on ≤ (stateRow j.r j.h e.y u k).age.on+1 :=
    forward_price (j:=j) (j.physical (atTime j.h u) y _ read.called) mem live aim
  have := q.core.size
  exact bad ⟨live, by omega⟩

/-- On a true end opening of length at most 21, membership buys the complete age conclusion on its whole interval. -/
theorem verge_age_of_hold (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (small : (r.L = 0 ∧ r.R ≤ 21) ∨ (r.R = j.s.Q ∧ j.s.Q ≤ r.L+21))
    {T : Time} (time : T ≤ v+60000000*j.s.high)
    (hold : ∀ k, flank (j:=j) r k → ∀ t ∈ Set.Icc a T, member j.A (Nineteen.place j.s e.y k) t) :
    e.planted r a T := by
  intro k side c date
  have stop := time.trans q.room.le
  let P := fun c : Config ℤ j.L.S => ∀ l, flank (j:=j) r l →
    let z := j.A.F (c (Nineteen.place j.s e.y l))
    z.kind = .member ∧ z.age.on < j.s.U-1
  suffices h : P (atTime j.h c) from h k side
  refine row_induction (g:=j.h) (a:=a) (b:=c) (grid p.qread j.w j.n)
    P ?_ ⟨date.1,le_rfl⟩
  intro w h old l pos
  rcases le_or_gt w b with early|later
  · exact q.start_row pos.1 ⟨h.1,early⟩
  have present := h.2.trans date.2
  have last := present.trans stop
  have short := present.trans time
  have seen (n : ℕ) (z : flank (j:=j) r n) (u : Time) (p : u ∈ Set.Ico a w) :
      e.durable n u := old u p n z
  exact verge_retain_age q f init big cover small pos later last short seen
    (fun u d => hold _ pos _ ⟨d.1,d.2.trans present⟩)
#print axioms verge_age_of_hold
end GTargets
end
end Gacs.Paper.Frontier
