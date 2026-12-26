module

public import Gacs.Paper.Frontier.ReceiptTapCross
public import Ports.Filled
public import Result24

/-! commonLatch on the joint tree, 24 Dec. **From the kept sample to the port equation of the joint tree.**
The latches of a clear task close at one date `W` (`KeptAt`), every column off the edge lives through, and the
kept sample is truthful for each side off that side's own mask. Then the machine's input, read at Compute
(`atMachine`), has the ports of the logical input at the sample's date: `MailTime.ViewAt`.
The joint tree's `stopped` asks for every used column; the two edge symbols are never certified, so the side is
read through `Duet.readScar` instead (`read_scarred`), with the mask of that side.
The receipt boundary (latch date → Compute row) uses only the retention of a surviving column (`Column.digits`,
`Column.latch`), so it holds for the installed receiver as well as the earlier one.
COLOUR VERSION (#7010): `ViewAt` is `j.sees (atMachine) = j.sees (momentInput)`; the stored view is `bareMachine`,
the sample is truthful up to paint (`j.paints`), and the last step is `Stage.sees_read`. Not compiled. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open Cradle.Glass Duet Duet.Any Loading Live.Recover Gap15
open scoped Classical
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
  {q : Six.Schedule (completed e).window} {scar : Fin 2 → ℕ} {a b c d t v₀ T : Time} {k : Bool} {z : ℕ → Take} {w : j.U.S}
  {o y : ℤ} {lo hi : ℕ → Time} {m : ℕ} {lost : Finset ℕ}


/-- **The side read at Compute, off a mask.** Twin of `Arrive23.readStands` for a word that stands off a mask only. -/
theorem read_scarred {o : ℤ} {lo' top : Time} {d : Bool} {ink : Ribbon.Ink}
    (code : Duet.conforms (s:=j.s) (Ribbon.receiver305 g).scale scar ink)
    (stands : ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
      ∀ m : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
        rawAt (Ribbon.receiver305 g) j o lo' top (posAt j.s (Ribbon.receiver305 g).degree p m) (Slot.box (Slot.retrieved d) (laneAt j.s p)) =
          ink (posAt j.s (Ribbon.receiver305 g).degree p m) (Slot.box Slot.util (laneAt j.s p))) :
    (bareMachine (Ribbon.receiver305 g) j o lo' top).side d = Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util ink := by
  let z₀ : Take := ⟨fun i _ lane => rawAt (Ribbon.receiver305 g) j o lo' top i (Slot.box (Slot.retrieved d) lane),fun _ _ => false⟩
  have one : (bareMachine (Ribbon.receiver305 g) j o lo' top).side d = Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util (z₀.lanes d) := by
    apply Ribbon.shifted
    apply Post.packed (s:=j.s) (Ribbon.receiver305 g).scale
    intro i lane _
    exact (z₀.lanes_at i lane).symm
  rw [one]
  refine Duet.readScar (Ribbon.receiver305 g).scale ((Ribbon.receiver305 g).headerWidth j.n) code fun p out => ?_
  funext m
  rw [Duet.digit,Duet.digit,z₀.lanes_at]
  exact stands p out m

/-- A date of the stretch at which a column is no older than just past Compute lies before the summit. -/
theorem before_summit {lo' top : Time} {pivot i : ℕ} (b : Stretch j e.x lo' top pivot)
    (q : Six.Schedule (completed e).window) (on : i < j.s.Q) (start : lo' ≤ e.u) (date : t ∈ Set.Icc lo' top)
    (age : heightAt j e.x i t ≤ j.s.compute+1) : t < q.summit := by
  by_contra! past
  obtain ⟨_,big,_,comp,_,twice⟩ := Shelter.slot_sizes j
  have ip : q.pivot < j.s.Q := Nat.lt_of_succ_lt q.above.core.inner.2
  have sd : q.summit ∈ Set.Icc lo' top := ⟨start.trans q.above.date.1,past.trans date.2⟩
  have row := b.strip.rows q.summit sd
  have high : j.s.U ≤ heightAt j e.x q.pivot q.summit+6*j.s.Q := not_lt.mp q.above.summit
  have near : heightAt j e.x q.pivot q.summit ≤ heightAt j e.x i q.summit+j.s.Q :=
    pitch_distance (n:=j.s.Q) row.2.1 on q.pivot ip (by omega) (by omega)
  have hot := b.heated on sd.1 sd.2 (show j.s.compute ≤ heightAt j e.x i q.summit by omega)
  have up : heightAt j e.x i q.summit ≤ heightAt j e.x i t := b.strip.monotone on hot.le past date.2
  omega

/-- **A closed column still holds its digits when it reaches Compute.** The receipt boundary, from the retention of a
surviving column (`Column.digits`): no gate, lock or old-receiver step is used. -/
theorem digits_kept {lo' top W : Time} {pivot i : ℕ} (b : Stretch j e.x lo' top pivot)
    (c : Duet.Any.Column (completed e).window q i) (z : Duet.Any.Closed (completed e).window q i W)
    (start : lo' ≤ e.u) (Wtop : W ≤ top) (arr : Caller.Field.Arrived (Ribbon.receiver305 g) j e.x lo' top i j.s.compute t)
    (d lane : Bool) : Post.digit j e.x i t d lane = Post.digit j e.x i W d lane := by
  have on := c.on
  have age : heightAt j e.x i t = j.s.compute := arr.atAge
  have young : heightAt j e.x i W < j.s.compute := z.young
  have lW : lo' ≤ W := start.trans z.date.1
  have late : W < t := by
    by_contra! past
    have h1 : heightAt j e.x i t < j.s.compute := Post.earlier (Ribbon.receiver305 g) j b on arr.date.1 past Wtop young
    omega
  obtain ⟨r,_,call,old⟩ := arr.rose
  have under : heightAt j e.x i r < j.s.compute := Nat.lt_of_succ_le old.le
  refine c.digits z late.le (before_summit b q on start arr.date (by omega)) (fun w hw => ?_) d lane
  have small : heightAt j e.x i w < j.s.compute := by
    rcases le_total w r with le|le
    · exact Post.earlier (Ribbon.receiver305 g) j b on (lW.trans hw.1) le (call.before.le.trans arr.date.2) under
    · have same : j.h (Nineteen.place j.s e.x i) w = j.h (Nineteen.place j.s e.x i) r := call.held w le hw.2
      have eq : heightAt j e.x i w = heightAt j e.x i r := congrArg (fun y => (j.A.F y).age.val) same
      omega
  exact small.trans_le (Nat.le_add_right _ _)

/-- **A closed column still has its latch one age past Compute**, where the pins are read. -/
theorem latch_kept {lo' top W : Time} {pivot i : ℕ} (b : Stretch j e.x lo' top pivot)
    (c : Duet.Any.Column (completed e).window q i) (z : Duet.Any.Closed (completed e).window q i W)
    (start : lo' ≤ e.u) (Wtop : W ≤ top) (arr : Caller.Field.Arrived (Ribbon.receiver305 g) j e.x lo' top i (j.s.compute+1) t) :
    (Post.memory j e.x i t).latch = (Post.memory j e.x i W).latch := by
  have on := c.on
  have age : heightAt j e.x i t = j.s.compute+1 := arr.atAge
  have young : heightAt j e.x i W < j.s.compute := z.young
  have late : W ≤ t := by
    by_contra! past
    have h1 : heightAt j e.x i t < j.s.compute := Post.earlier (Ribbon.receiver305 g) j b on arr.date.1 past.le Wtop young
    omega
  exact c.latch z late (before_summit b q on start arr.date (by omega))

/-- The three control sites of a clear task live through. -/
theorem control_columns (init : j.startBirth) (cold : e.clearWork) (q : Six.Schedule (completed e).window) :
    Duet.Any.Column (completed e).window q (RelayVote.left j.s.Q) ∧
      Duet.Any.Column (completed e).window q (RelayVote.mid j.s.Q) ∧
      Duet.Any.Column (completed e).window q (RelayVote.right j.s.Q) := by
  have cap := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  obtain ⟨l,m,h⟩ := Adj.locations (s:=j.s)
  have big := q.above.core.size
  have rad : Curtain.radius = 1000000063 := rfl
  have clean : ∀ i, Stage.inside j.s i Curtain.radius →
      j.cleanStrip (completed e).window.y i Curtain.radius (completed e).window.u (completed e).window.v := by
    intro i mid n near w date
    by_contra badAt
    obtain ⟨X,w',hX,_⟩ := Curtain.hit_of (completed e).window
      ⟨(Stage.around.inner mid near).2.trans' (Nat.lt_succ_self n),w,date,badAt⟩
    exact cold w' ⟨X,hX⟩
  have il : Stage.inside j.s (RelayVote.left j.s.Q) Curtain.radius := by
    unfold Stage.inside RelayVote.left; omega
  have im : Stage.inside j.s (RelayVote.mid j.s.Q) Curtain.radius := by
    unfold Stage.inside RelayVote.mid; omega
  have ir : Stage.inside j.s (RelayVote.right j.s.Q) Curtain.radius := by
    unfold Stage.inside RelayVote.right; omega
  exact ⟨Duet.Any.column_of q cap l il (clean _ il),Duet.Any.column_of q cap m im (clean _ im),
    Duet.Any.column_of q cap h ir (clean _ ir)⟩

/-- **The port equation of a clear task, from the kept sample.** -/
theorem view_of_kept (init : j.startBirth) (cold : e.clearWork) {top W : Time} {zz : Take} {sc : Bool → Fin 2 → ℕ}
    (span : Sunrise23.early e top) (soon : MailTime.soon g j e t)
    (zero : ∀ k, sc k 0 = 0) (keep : Shelter.KeptAt zz e q W)
    (truth : ∀ k, zz.truthful e q (sc k) k t) : MailTime.ViewAt g j e top t := by
  obtain ⟨b,date,_,_⟩ := span
  have cap := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  have kept := Nineteen.retained_at j.gridline cap.self
  have mid := e.before.2.2.trans kept
  have old : (content j.r.tracks (block j.s j.L j.h e.x e.u)).2.1.kind ≠ .vac := by
    exact Eq.mp (congrArg j.U.L.present mid) e.event.2.1
  have home := (machineHome (Ribbon.receiver305 g) j b date cap old).trans kept.symm
  have epoch := MailTime.earlyTime g j e init cold soon
  have time : t ∈ Set.Ico e.u e.v := ⟨soon.1.le,epoch.2⟩
  have cols := home_columns init cold q (scar := fun _ => 0) rfl
  obtain ⟨cl,cm,cr⟩ := control_columns init cold q
  obtain ⟨lL,_,_⟩ := Adj.locations (s:=j.s)
  obtain ⟨_,big,_,comp,_,twice⟩ := Shelter.slot_sizes j
  have fl := keep _ cl
  have low : heightAt j e.x (RelayVote.left j.s.Q) W+3*j.s.Q < j.s.compute := fl.2.1
  have half : j.s.Q/2 < j.s.Q := by omega
  -- the common date lies in the stretch
  have Wtop : W ≤ top := by
    by_contra! late
    have rowT := b.strip.rows top ⟨date.1.trans date.2,le_rfl⟩
    have high : ¬j.belowAt e.x (j.s.Q/2) top := by simpa using b.late
    have h0 : j.s.U ≤ heightAt j e.x (j.s.Q/2) top+j.s.Q := not_lt.mp high
    have d1 : heightAt j e.x (j.s.Q/2) top ≤ heightAt j e.x (RelayVote.left j.s.Q) top+j.s.Q :=
      pitch_distance (n:=j.s.Q) rowT.2.1 lL (j.s.Q/2) half (by omega) (by omega)
    have up : heightAt j e.x (RelayVote.left j.s.Q) top ≤ heightAt j e.x (RelayVote.left j.s.Q) W :=
      cl.up ⟨date.2,late.trans fl.1.date.2⟩
        (show 3*j.s.Q+5642 < heightAt j e.x (RelayVote.left j.s.Q) top by omega) late.le fl.1.date.2.le
    omega
  -- what stands at Compute in a column that lives through
  have stand (i : ℕ) (c : Duet.Any.Column (completed e).window q i) (d lane : Bool) :
      rawAt (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) top i (Slot.box (Slot.retrieved d) lane) = Post.digit j e.x i W d lane := by
    have r : rawAt (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) top i =
        (Post.memory j e.x i (Caller.Field.moment (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) top i j.s.compute)).narrow :=
      ite_eq_left c.on
    exact (congrFun r _).trans
      (digits_kept b c (keep i c).1 date.1 Wtop (Loading.Recheck.cross (Ribbon.receiver305 g) j b c.on le_rfl le_self_add) d lane)
  have tag (i : ℕ) (c : Duet.Any.Column (completed e).window q i) (d : Bool) :
      siteTag (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) top d i = ((Post.memory j e.x i W).latch.port d).adj :=
    congrArg (fun L => (L.port d).adj) (latch_kept b c (keep i c).1 date.1 Wtop (Loading.Recheck.tagCross (Ribbon.receiver305 g) j b c.on))
  have maj (x : Bool) : Live.majority x x x = x := by cases x <;> rfl
  have center : (MailTime.momentInput g j e t).center =
      Upper.dye (rowHue j e.x (seedAt j.s e.u)) (bareMachine (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) top).center :=
    ((beforeNext j e time).trans e.before.2.2).trans home.symm
  unfold MailTime.ViewAt
  -- `sees_read` asks for the colour of a side only where the bit is true (`fit`); a non-adjacent side enters unpainted
  refine j.sees_read (Eq.mpr (congrArg j.U.L.present (beforeNext j e time)) e.event.2.1) center (fun d => ?_)
    (fun d touch => (j.contact_hue touch).trans (congrArg j.hueOf center))
  obtain ⟨ink,code,same,seen⟩ := truth d
  have out' : ∀ p : ℕ, Twenty.outside (sc d) p → Twenty.outside (fun _ : Fin 2 => 0) p := fun p out n h => by
    have := out 0
    rw [zero d] at this
    exact this h
  have side : (bareMachine (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) top).side d = Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util ink :=
    read_scarred code fun p out m =>
      (stand _ (cols p (out' _ out) m) d _).trans
        ((((keep _ (cols p (out' _ out) m)).2.2 d).1 _).trans (same p out m))
  rw [side]
  refine seen.imp (fun h => ⟨?_,h.1⟩) And.symm
  have t1 := (tag _ cl d).trans (((keep _ cl).2.2 d).2.trans (h.2 _ cl))
  have t2 := (tag _ cm d).trans (((keep _ cm).2.2 d).2.trans (h.2 _ cm))
  have t3 := (tag _ cr d).trans (((keep _ cr).2.2 d).2.trans (h.2 _ cr))
  show (MailTime.momentInput g j e t).adjacent d =
    Live.majority (siteTag (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) top d (RelayVote.left j.s.Q))
      (siteTag (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) top d (RelayVote.mid j.s.Q))
      (siteTag (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) top d (RelayVote.right j.s.Q))
  rw [t1,t2,t3]
  exact (maj _).symm

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.read_scarred
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.digits_kept
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.latch_kept
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.control_columns
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.view_of_kept
