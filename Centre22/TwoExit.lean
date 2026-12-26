module

public import Centre22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Damage
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New}

theorem long_span (j : MachineStage g) : 9000000000*j.s.high ≤ reachSpan j.s := by
  unfold reachSpan
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 9000000000 ≤ 10000000*j.s.Q by have := Debit.broadWidth j;omega)) zero_le
/-- Back up on the clean pitch past the cluster. The age bound at
the end of the transverse bank is precisely lossJ. -/
theorem long_no_stock (checked : Coverage (g:=g) j o (d+10*j.s.high) v)
    (columns : FarColumns j o X l v) (floor : 2*j.s.high ≤ l) (eq : l+2*j.s.high = z)
    (zd : z ≤ d) (near : d ≤ z+8000000000*j.s.high) (body : Nineteen.cohort j.r j.h o z)
    (lo : traceStart j.s d ≤ t) (tv : t ≤ v) (horizon : t ≤ traceEnd j.s d)
    (old : Stock j o x t (stepCost j.s)) : False := by
  obtain ⟨i,on,far,stock⟩ := (old.at_start checked lo tv horizon).cross checked (lo.trans tv) X
  have endAt : bridgeDate j.s d ≤ v :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (1000:Time) ≤ 200000) zero_le) _) (lo.trans tv)
  have quiet := (columns i on far).inside le_rfl endAt
  have col := j.quiet_column quiet floor
  have past : l+j.s.high < z := by
    rw [←eq,two_mul]
    exact add_lt_add_right (lt_add_of_pos_right _ (positive _)) _
  have thru : z ≤ bridgeDate j.s d := zd.trans le_self_add
  have seen := j.quiet_see quiet floor (le_self_add.trans past.le) thru
  have span : bridgeDate j.s d ≤ l+reachSpan j.s := by
    refine le_trans ?_ (add_le_add_right (long_span j) _)
    unfold bridgeDate
    have pos := positive j.s
    rify at eq near pos ⊢
    linarith only [eq,near,pos]
  have old := col.old_role (j.table (funds j)) j.orders span stock le_rfl past thru seen
  exact old.2 (body.2 i on).2


theorem long_spent_from (dry : j.clearBand o d v) (later : SpentAfter j o v)
    (columns : FarColumns j o X l v) (floor : 2*j.s.high ≤ l) (eq : l+2*j.s.high = z)
    (zd : z ≤ d) (near : d ≤ z+8000000000*j.s.high) (body : Nineteen.cohort j.r j.h o z) :
    Spent (g:=g) j o (traceStart j.s d) v := by
  have short {x : ℤ} {t : Time} (lo : traceStart j.s d ≤ t) (tv : t ≤ v)
      (horizon : t ≤ traceEnd j.s d) (old : Stock j o x t (stepCost j.s)) : False :=
    long_no_stock (checked_from dry) columns floor eq zd near body lo tv horizon old
  intro t date x base old
  rcases le_or_gt t (traceEnd j.s d) with h|h
  · exact short date.1 date.2 h ⟨base,old⟩
  have due := band_fee j d
  have broken : BrokenRow j o d (bandStart j d) v := by
    refine ⟨dry,le_rfl,?_⟩
    intro dye mark
    obtain ⟨m,home,_⟩ := mark 0 (by have := (stages j.s).1;omega)
    have horizon : bandStart j d ≤ traceEnd j.s d := le_self_add.trans due
    have lo : traceStart j.s d ≤ bandStart j d :=
      add_le_add le_self_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
    refine short lo (horizon.trans (h.le.trans date.2)) horizon ⟨home,m.live,m.former,?_⟩
    exact m.age.trans (Nat.add_le_add_left (show 12000*j.s.Q ≤ stepCost j.s by unfold stepCost;omega) _)
  exact later _ _ broken t ⟨due.trans h.le,date.2⟩ x base old

end
end Gacs.Paper.Frontier.Cradle.Glass.Damage


namespace Gacs.Paper.Frontier.Cradle.Glass.Centre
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
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

variable {T : Time}

structure Paid (j : MachineStage g) (o : ℤ) (c r d T : Time) : Prop where
  gap : FirstGap j o c r T
  starts : r ≤ d
  dry : j.clearBand o d T
  stock : Spent (g:=g) j o (traceStart j.s d) T
  terminal : cohort j.r j.h o T

namespace Paid
variable (f : Paid j o c r d T)
include f
theorem missing (from₀ : d+60000000*j.s.high ≤ t) (within : t ≤ r+halfRead j.s)
    (row : Nineteen.cohort j.r j.h o t) : False := by
  have endAt := Damage.half_end f.gap.toGapDates
  have ready : d+56000001*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans from₀
  obtain ⟨u,ut,near,stamp⟩ :=
    Nineteen.cohort.latest (M:=j.M) row j.ground.regular rfl rfl rfl j.ground.tests
      (Recall.reserve f.dry ready (within.trans endAt))
  have prior : r+j.s.high ≤ t := (add_le_add f.starts
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 60000000))).trans from₀
  have strict : r+halfRead j.s < r+Nineteen.lookback j.s := by
    rw [two_halves,←add_assoc];exact lt_add_of_pos_right _ (Thrust.positive j)
  exact f.gap.gap u (lt_of_add_lt_add_right (prior.trans_lt near))
    ((ut.trans within).trans_lt strict) stamp

theorem exit (start : d+60000000*j.s.high ≤ t)
    (room : t+terminalSpan j.s ≤ r+halfRead j.s) : ExitIn j o t := by
  by_contra none
  have floor : 4*j.s.high ≤ t :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 60000000) zero_le).trans
      (le_add_self.trans start)
  have dry : d+10*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start
  have ready : traceStart j.s d ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start
  have band : PaidBand (g:=g) j o t T :=
    ⟨(Damage.checked_from f.dry).later dry,f.terminal,floor,
      fun _ date => f.stock _ ⟨ready.trans date.1,date.2⟩,
      room.trans (Damage.half_end f.gap.toGapDates),
      fun _ date _ mem => paid_if_no_exit none date mem⟩
  obtain ⟨a,first,last,row⟩ := band.cohort
  have cap : a ≤ t+terminalSpan j.s := le_self_add.trans
    (last.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  exact f.missing (start.trans (le_self_add.trans first)) (cap.trans room) (row a ⟨le_rfl,le_self_add⟩)

end Paid

/-- A member that leaves under a mark stands on one of two sites. -/
theorem central (event : ExceptionalExit j o x u v) :
    ∃ i, Debit.Loss j o i u v ∧
      i ∈ ({j.s.Q/2,j.s.Q/2+400} : Finset ℕ) := by
  obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot event.here
  have eq := event.ending.near event.here.2 event.doomed
  change Control.midway j.s (stateRow j.r j.h o u i).addr.val at eq
  rw [Stage.Doom.raw event.here] at eq
  refine ⟨i,⟨on,event.called,event.here,event.gone,event.ending,event.doomed⟩,?_⟩
  unfold Control.midway Twelve.center at eq
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

/-- Four separate dates for an exit, but only two sites. One site would be used twice. -/
theorem two_exit (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (last : LastStamp j e.x c e.v) (young : j.s.next.high < c+3*j.s.high)
    (gap : FirstGap j e.x c r e.v) (strike : EarlyStrike j e.x c r) : False := by
  obtain ⟨X,z,loc,lo,hi,bad⟩ := strike
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have endAt := Damage.half_end gap.toGapDates
  have now := e.cap.1.2.2
  have clk : z ≤ e.v+3*j.s.high := by
    rify at wide pos hi endAt ⊢;linarith only [wide,pos,hi,endAt]
  have cluster := Damage.cluster_of last (X:=X) (h:=z) ⟨loc,lo,clk,bad⟩
  let d := r+8000000000*j.s.high
  let w := d+60000000*j.s.high
  let slot (n : ℕ) : Time := w+(n:Time)*(4000000000000*j.s.high)
  have floor : 4*j.s.high ≤ r := by
    have low : 56000001*j.s.high ≤ j.s.next.high := le_add_self.trans (loss_room j)
    have cr := gap.after
    rify at pos cr low young ⊢;linarith only [pos,cr,low,young]
  obtain ⟨l,date⟩ := exists_add_of_le (show 2*j.s.high ≤ r from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor)
  rw [add_comm] at date
  have ready : 2*j.s.high ≤ l := by
    rify at floor date ⊢;linarith only [floor,date]
  have dry : j.clearBand e.x d e.v := by
    have hw : z+40*j.s.high ≤ d := by unfold d;rify at pos hi ⊢;linarith only [pos,hi]
    exact fun y on p a b => cluster.dry y on p (hw.trans_lt a) b
  have stock := Damage.long_spent_from dry spent (cluster.columns date.symm gap.after)
    ready date.symm le_self_add le_rfl (Hinge.hinge last gap).2.2
  have late : Paid j e.x c r d e.v := ⟨gap,le_self_add,dry,stock,now⟩
  have mono {m n : ℕ} (h : m ≤ n) : slot m ≤ slot n :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero_le) _
  have next (n : ℕ) : slot (n+1) = slot n+4000000000000*j.s.high := by unfold slot; push_cast; ring
  have top : slot 3 = w+12000000000000*j.s.high := by unfold slot; push_cast; ring
  have room {n : ℕ} (small : n < 4) : slot n+terminalSpan j.s ≤ r+halfRead j.s := by
    refine (add_le_add_left (mono (show n ≤ 3 by omega)) _).trans ?_
    rw [top]
    unfold w d terminalSpan
    rify at wide pos ⊢;linarith only [wide,pos]
  have hits (n : Fin 4) : ∃ i, i ∈ ({j.s.Q/2,j.s.Q/2+400} : Finset ℕ) ∧
      ∃ u v, Debit.Loss j e.x i u v ∧ u ∈ Set.Icc (slot n.val) (slot n.val+terminalSpan j.s) ∧
        u < v ∧ v < u+j.s.high := by
    obtain ⟨x,u,v,first,event⟩ := late.exit (t:=slot n.val) le_self_add (room n.isLt)
    obtain ⟨i,loss,mem⟩ := central event
    exact ⟨i,mem,u,v,loss,first,event.before,event.after⟩
  have clash {m n : ℕ} (mn : m < n) (small : n < 4) {i : ℕ} {a b u v : Time}
      (one : Debit.Loss j e.x i a b) (two : Debit.Loss j e.x i u v)
      (first : a ∈ Set.Icc (slot m) (slot m+terminalSpan j.s)) (ab : a < b) (out : b < a+j.s.high)
      (second : u ∈ Set.Icc (slot n) (slot n+terminalSpan j.s)) : False := by
    have last₁ := first.2
    have first₂ := (next m).symm.le.trans ((mono (show m+1 ≤ n from mn)).trans second.1)
    have last₂ := second.2
    have cap := last₂.trans (add_le_add_left (mono (show n ≤ 3 by omega)) _)
    rw [top] at cap
    have base : w ≤ a := (show w ≤ slot m from le_self_add).trans first.1
    have order : b ≤ u := by
      unfold terminalSpan at last₁
      rify at last₁ out first₂ pos ⊢;linarith only [last₁,out,first₂,pos]
    have within : u ≤ w+100000000000000*j.s.high := by
      unfold terminalSpan at cap
      rify at cap pos ⊢;linarith only [cap,pos]
    have early : 8*u ≤ 8*w+halfRead j.s := by
      rify at within wide pos ⊢;linarith only [within,wide,pos]
    have warm : d+10*j.s.high ≤ b := (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (10:Time) ≤ 60000000) zero_le) d).trans
      (base.trans ab.le)
    exact Recall.no_duplicate init (Dawn.no_reverse j e.x w w) one two le_rfl base order
      early within (Break.pitch_guard dry warm (last₂.trans ((room small).trans endAt)) _ one.site)
  choose f on using hits
  obtain ⟨m,-,n,-,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=(Finset.univ : Finset (Fin 4))) (t:=({j.s.Q/2,j.s.Q/2+400} : Finset ℕ)) (f:=f)
    (by rw [Finset.card_univ,Fintype.card_fin]; exact Finset.card_le_two.trans_lt (by decide)) (fun n _ => (on n).1)
  obtain ⟨a,b,one,first,ab,out⟩ := (on m).2
  obtain ⟨u,v,two,second,uv,out'⟩ := (on n).2
  rcases Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with h|h
  · exact clash h n.isLt one (eq ▸ two) first ab out second
  exact clash h m.isLt two (eq ▸ one) second uv out' first

end
end Gacs.Paper.Frontier.Cradle.Glass.Centre
