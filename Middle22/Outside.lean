module

public import Middle22.Bay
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

/-! The outside of a strike up to the end of slot 55, with the machine as it is. The first pitch outside the scar may
be marked once its timer has run for 1,549,000 dwells. The pitch behind it reads a covered neighbour of load 0 until
then, so its own timer is loaded in full at that late date and pays for another 1,549,000 dwells. One pitch more on
each side of the scar therefore gives an outside that stands twice as long, and so on: one timer for each pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i k m : ℕ} {a b s t u v w z T X : Time}

/-- A call that reads neither an open side nor a higher load loads the timer and clears the mark. -/
theorem quiet_reload (run : MemberRun j.A x s z) (lo : s+2*j.s.high ≤ z)
    (calm : ∀ i ∈ Set.Icc s z, ¬anyExposed (readAt j.fields x i) ∧ ¬Fourteen.higher (readAt j.fields x i)) :
    (j.fields.repair (j.h x z)).decaying = false ∧ j.fields.delay (j.h x z) = loaded markDelay := by
  obtain ⟨i,si,iz,_,auth⟩ := run.latest lo
  obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ auth
    (by rw [j.fields.actor]; exact run.active ⟨si,iz.le⟩)
    (by rw [j.fields.actor]; exact run.active ⟨run.first,le_rfl⟩)
  rw [real ⟨atTime j.h i,x,rfl⟩] at q
  have write := congrArg (fun z => (z.2.1,z.2.2.1)) q
  change (repairControl (readAt j.fields x i) (j.fields.delay (j.h x i))).2 =
    ((j.fields.repair (j.h x z)).decaying,j.fields.delay (j.h x z)) at write
  rw [clear_mark _ _ (calm i ⟨si,iz.le⟩).1 (calm i ⟨si,iz.le⟩).2] at write
  exact ⟨(congrArg Prod.fst write).symm,(congrArg Prod.snd write).symm⟩

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r r' : Rims j.s}

/-- The outside of r' lies one pitch inside the outside of r: its pitches and their neighbours in the row are there.
For an opening that reaches an end only the other side moves. -/
def Around (r r' : Rims j.s) : Prop :=
  ∀ k, flank (j:=j) r' k → flank (j:=j) r k ∧ ∀ m < j.s.Q, m+1 = k ∨ m = k+1 → flank (j:=j) r m

theorem Around.flank (g : Around r r') (o : flank (j:=j) r' k) : flank (j:=j) r k := (g k o).1

theorem Around.clear (g : Around r r') (cover : e.nearClear r) : e.nearClear r' :=
  fun k on out => cover k on (g k ⟨on,out⟩).1.2

/-- One pitch more on each side. -/
theorem around_both (l : r'.L+1 = r.L) (h : r'.R = r.R+1) : Around r r' := by
  intro k o
  have := r.le
  unfold RecoveryWindow.flank at o ⊢
  exact ⟨by omega,fun m on next => by omega⟩

/-- One pitch more on the right of an opening that starts at the left end. -/
theorem around_right (l' : r'.L = 0) (h : r'.R = r.R+1) : Around r r' := by
  intro k o
  unfold RecoveryWindow.flank at o ⊢
  exact ⟨by omega,fun m on next => by omega⟩

/-- One pitch more on the left of an opening that stops at the right end. -/
theorem around_left (h' : r'.R = j.s.Q) (l : r'.L+1 = r.L) : Around r r' := by
  intro k o
  unfold RecoveryWindow.flank at o ⊢
  exact ⟨by omega,fun m on next => by omega⟩

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- An exterior column is a run of tested members from the calendar date on. -/
theorem calendar_run (f : funded j.s) (c : Calendar e v b X) (on : k < j.s.Q) (free : ¬e.scar k)
    (run : MemberRun j.A (Nineteen.place j.s e.y k) a u) (Xu : X ≤ u) (short : u ≤ v+60000000*j.s.high) :
    MemberRun j.A (Nineteen.place j.s e.y k) X u := by
  have all (w) (hw : w ∈ Set.Icc X u) :
      member j.A (Nineteen.place j.s e.y k) w ∧ guard j.M j.h (Nineteen.place j.s e.y k) w true := by
    rcases le_or_gt a w with after|early
    · exact ⟨run.live _ ⟨after,hw.2⟩,run.tests _ ⟨after,hw.2⟩⟩
    obtain ⟨old,back⟩ := q.early_date c (hw.1.trans le_self_add) early
    obtain ⟨row,_⟩ := q.settled_back (back.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num [calendarWait]) zero_le) _)) old
    refine ⟨(row.2.2 k on).2,?_⟩
    refine early_test f q.core.size q.first q.hit on (back.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) (hw.2.trans (short.trans q.room.le))
      fun z t hit side _ _ _ => ?_
    exact free ⟨z,t,hit,side⟩
  exact ⟨j.ground,Xu,fun w hw => (all w hw).1,fun w hw => (all w hw).2⟩

/-- The load of an exterior member stays 0. -/
theorem flank_zero (f : funded j.s) (c : Calendar e v b X) (wide : 900000000000 ≤ j.s.Q) (on : k < j.s.Q)
    (free : ¬e.scar k) (run : MemberRun j.A (Nineteen.place j.s e.y k) a u) (Xu : X ≤ u)
    (short : u ≤ v+60000000*j.s.high) :
    (j.fields.repair (j.h (Nineteen.place j.s e.y k) u)).healing.val = 0 := by
  have down := (q.calendar_run f c on free run Xu short).falls j.clearClock
  obtain ⟨load,_,_⟩ := q.tidy f c wide on (t:=X) le_self_add le_rfl
  change (j.fields.repair (j.h (Nineteen.place j.s e.y k) u)).healing.val ≤
    (j.fields.repair (j.h (Nineteen.place j.s e.y k) X)).healing.val at down
  omega

omit q in
/-- The site beyond a pitch that is not the last one on that side. -/
theorem beside (on : k < j.s.Q) (dir : Bool) : (k:ℤ) = endAddr j.s dir ∨
    ∃ m < j.s.Q, near j.A (Nineteen.place j.s e.y k) dir = Nineteen.place j.s e.y m ∧
      if dir then m = k+1 else m+1 = k := by
  cases dir
  · cases k with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨k,by omega,(j.pitch_next _ k).2,by simp⟩
  by_cases top : k+1 = j.s.Q
  · left
    change (k:ℤ) = (j.s.Q:ℤ)-1
    omega
  exact .inr ⟨k+1,by omega,(j.pitch_next _ k).1,by simp⟩

/-- While the outside of r stands, the pitches one step further out read no open side and no higher load. -/
theorem flank_quiet (f : funded j.s) (c : Calendar e v b X) (wide : 900000000000 ≤ j.s.Q)
    (cover : e.nearClear r) (g : Around r r') (o : flank (j:=j) r' k) (seen : e.heldFlanks r a t)
    (at' : a ≤ t) (Xt : X ≤ t) (short : t ≤ v+60000000*j.s.high) :
    ¬anyExposed (readAt j.fields (Nineteen.place j.s e.y k) t) ∧
      ¬Fourteen.higher (readAt j.fields (Nineteen.place j.s e.y k) t) := by
  have date : t ∈ Set.Icc a e.v := ⟨at',short.trans q.room.le⟩
  have ext := g.flank o
  have main := q.flank_run cover ext date seen
  have mem : (j.A.F (j.h (Nineteen.place j.s e.y k) t)).kind = .member := main.live t ⟨at',le_rfl⟩
  have still := q.still_at f ext.1 main
  have side (dir) : endCell dir (j.occupant (Nineteen.place j.s e.y k) t).toHead ∨
      (paired (repairCells (readAt j.fields (Nineteen.place j.s e.y k) t)) dir ∧
        ((readAt j.fields (Nineteen.place j.s e.y k) t).side dir).healing.val = 0) := by
    by_cases last : (k:ℤ) = endAddr j.s dir
    · left
      change index (j.markAt (Nineteen.place j.s e.y k) t).toHead = _
      rw [index,still,Int.emod_eq_of_lt (by omega) (by change (k:ℤ) < j.s.Q; have := ext.1; omega)]
      exact last
    obtain ⟨m,on,eq,next⟩ := (beside (e:=e) ext.1 dir).resolve_left last
    have peer : flank (j:=j) r m := (g k o).2 m on (by cases dir <;> simp at next <;> omega)
    have peerRun := q.flank_run cover peer date seen
    have link := q.bond f ext.1 main (eq ▸ peerRun) fun h => last (by
      change index (j.markAt (Nineteen.place j.s e.y k) t).toHead = _ at h
      rwa [index,still,Int.emod_eq_of_lt (by omega) (by change (k:ℤ) < j.s.Q; have := ext.1; omega)] at h)
    obtain ⟨pair,view⟩ := link_port (main.tests t ⟨at',le_rfl⟩) link
    refine .inr ⟨pair,?_⟩
    rw [view,eq]
    exact q.flank_zero f c wide on (cover m peer.1 peer.2) peerRun Xt short
  constructor
  · rintro ⟨dir,ex⟩
    obtain ⟨bare,inner⟩ := (member_exposed _ _ mem).mp ex
    rcases side dir with done|⟨pair,_⟩
    · exact inner done
    exact bare pair
  rintro ⟨dir,inner,more⟩
  rcases side dir with done|⟨_,zero⟩
  · exact inner ⟨mem,done⟩
  omega

/-- The next timer: while the outside of r stands to c+2 dwells after v, no mark comes on the outside of r' in the
1,549,000 dwells after that. -/
theorem clear_next {n : Time} (f : funded j.s) (c : Calendar e v b X) (wide : 900000000000 ≤ j.s.Q)
    (cover : e.nearClear r) (g : Around r r') (o : flank (j:=j) r' k)
    (seen : e.heldFlanks r a (v+n*j.s.high+2*j.s.high))
    (run : MemberRun j.A (Nineteen.place j.s e.y k) a u) (late : v+n*j.s.high+2*j.s.high ≤ u)
    (bound : u ≤ v+n*j.s.high+2*j.s.high+1549000*j.s.high) (short : u ≤ v+60000000*j.s.high) :
    (j.fields.repair (j.h (Nineteen.place j.s e.y k) u)).decaying = false := by
  have av : a ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
  have Xv := c.before.le
  have ext := g.flank o
  have free := cover k ext.1 ext.2
  have low : v ≤ v+n*j.s.high := le_self_add
  have order : v+n*j.s.high ≤ v+n*j.s.high+2*j.s.high := le_self_add
  have before : MemberRun j.A (Nineteen.place j.s e.y k) (v+n*j.s.high) (v+n*j.s.high+2*j.s.high) :=
    run.during (av.trans low) order late
  obtain ⟨old,timer⟩ := quiet_reload before le_rfl (fun i hi =>
    q.flank_quiet f c wide cover g o (fun n fl z hz => seen n fl z ⟨hz.1,hz.2.trans hi.2⟩)
      (av.trans (low.trans hi.1)) (Xv.trans (low.trans hi.1)) (hi.2.trans (late.trans short)))
  have start : a ≤ v+n*j.s.high+2*j.s.high := av.trans (low.trans order)
  have load := q.flank_zero f c wide ext.1 free (run.until start late) (Xv.trans (low.trans order)) (late.trans short)
  exact unmarked_zero (run.during start late le_rfl) bound load old timer
    fun w hw => q.cold_rim ext.1 (run.until (start.trans hw.1) hw.2) (hw.2.trans short)

/-- A read of an exterior member that is not marked writes a member again. -/
theorem flank_keep (f : funded j.s) (cover : e.nearClear r) (room : rearRoom (j:=j) r)
    (g : flank (j:=j) r k) (seen : e.heldFlanks r a t) (late : v+44*j.s.high ≤ t)
    (short : t ≤ v+60000000*j.s.high)
    (off : (j.fields.repair (j.h (Nineteen.place j.s e.y k) t)).decaying = false)
    (read : PhysicalRead j.A (Nineteen.place j.s e.y k) t w) :
    member j.A (Nineteen.place j.s e.y k) w := by
  let y := Nineteen.place j.s e.y k
  have av : a ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
  have ready : a+2*j.s.high+42*j.s.high ≤ t := by
    refine le_trans (le_of_eq ?_) ((add_le_add_left av _).trans late)
    ring
  have date : t ∈ Set.Icc a e.v := ⟨(le_self_add.trans le_self_add).trans ready,short.trans q.room.le⟩
  have run := q.flank_run cover g date seen
  have cold := q.cold_rim g.1 run short
  have mem := run.live t ⟨date.1,le_rfl⟩
  by_contra gone
  rcases departure (j.physical (atTime j.h t) y _ read.called) mem gone with
    ⟨done,marked⟩|⟨_,_,why⟩
  · apply cold
    refine ⟨marked,?_⟩
    have cut : (stateRow j.r j.h e.y t k).age.val = j.s.U-1 := done.1
    rw [cut]
    have := g.1
    unfold Level.U Level.stop
    omega
  rcases why with ⟨side,blocked,exposed,thin|old|hot⟩|⟨decay,_⟩
  · have edge := q.faces_opening f cover room g date seen blocked (Control.purge_member _
      (show (j.readControl (Nineteen.place j.s e.y k) t).center.2.kind = .member from mem) exposed)
    have deep := (q.flank_back f cover edge date.2 seen).deep j.writesFace ready le_rfl
    exact deep.not_ge thin
  · exact old mem
  · exact cold hot
  exact Bool.noConfusion (off.symm.trans decay)

/-- One pitch further out the outside stands for 1,541,000 dwells more. -/
theorem held_next {n : Time} (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (cover : e.nearClear r) (g : Around r r') (room' : rearRoom (j:=j) r')
    (long : 44 ≤ n) (first : e.heldFlanks r a (v+n*j.s.high+1002*j.s.high))
    (bound : T ≤ v+n*j.s.high+1541002*j.s.high) (short : T ≤ v+60000000*j.s.high) : e.heldFlanks r' a T := by
  have wide := Stage.settled_width j big
  obtain ⟨X,c⟩ := q.calendar (q.late_start f init big)
  have cover' := g.clear cover
  have av : a ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
  have vn : v ≤ v+n*j.s.high := le_self_add
  have step₁ : v+n*j.s.high+2*j.s.high+j.s.high ≤ v+n*j.s.high+1002*j.s.high := by
    rw [add_assoc]
    refine add_le_add_right (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (by norm_num : (3:Time) ≤ 1002) zero_le)) _
    ring
  have two₀ : v+n*j.s.high+2*j.s.high ≤ v+n*j.s.high+1002*j.s.high := le_self_add.trans step₁
  have stop : T ≤ e.v := short.trans q.room.le
  let P := fun row : Config ℤ j.L.S => ∀ n, flank (j:=j) r' n →
    (j.A.F (row (Nineteen.place j.s e.y n))).kind = .member
  intro k side z date
  suffices h : P (atTime j.h z) from h k side
  refine row_induction (g:=j.h) (a:=a) (b:=z) (grid p.qread j.w j.n)
    P ?_ ⟨date.1,le_rfl⟩
  intro t ht old m pos
  let y := Nineteen.place j.s e.y m
  have ext := g.flank pos
  have free := cover m ext.1 ext.2
  rcases le_or_gt t (v+n*j.s.high+1002*j.s.high) with early|later
  · exact first m ext t ⟨ht.1,early⟩
  by_contra lost
  obtain ⟨w,late,wt,sw,bad,alive⟩ := firstExit (x:=y)
    (P:=fun row => (j.A.F row).kind = .member)
    j.ground.regular.right j.ground.regular.finite later.le
    (first m ext _ ⟨av.trans (vn.trans le_self_add),le_rfl⟩) lost
  have tT := ht.2.trans date.2
  have safe := q.tested ext.1 free ((av.trans (vn.trans le_self_add)).trans late.le) (wt.trans (tT.trans stop))
  obtain ⟨u,read,_⟩ := outgoing (x:=y) late safe sw (fun _ h => alive _ h.1 h.2)
  have ready : v+n*j.s.high+2*j.s.high ≤ u := by
    apply le_of_add_le_add_right (a:=j.s.high)
    exact step₁.trans (late.le.trans read.short.le)
  have ut := read.before.trans_le wt
  have uT := ut.le.trans tT
  have au : a ≤ u := (av.trans (vn.trans le_self_add)).trans ready
  have seen : e.heldFlanks r' a u := fun k fl l hl => old l ⟨hl.1,hl.2.trans_lt ut⟩ k fl
  have off := q.clear_next f c wide cover g pos
    (fun k fl l hl => first k fl l ⟨hl.1,hl.2.trans two₀⟩)
    (q.flank_run cover' pos ⟨au,uT.trans stop⟩ seen) ready (uT.trans (bound.trans (by
      rw [add_assoc (v+n*j.s.high),←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))) (uT.trans short)
  exact bad (q.flank_keep f cover' room' pos seen ((add_le_add_right
    (mul_le_mul_of_nonneg_right long zero_le) _).trans (le_self_add.trans ready)) (uT.trans short) off read)

/-- n pitches further out than the first pitch outside the scar, the outside stands to 1,528,000+1,540,000n dwells after
v, as long as the budget lasts. -/
theorem held_layers (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {ρ : ℕ → Rims j.s}
    (cover : e.nearClear (ρ 0)) (room : ∀ n, rearRoom (j:=j) (ρ n)) (N : ℕ) (small : N ≤ 30)
    (step : ∀ n < N, Around (ρ n) (ρ (n+1))) :
    e.nearClear (ρ N) ∧ e.heldFlanks (ρ N) a (v+(1528000+(N:Time)*1540000)*j.s.high) := by
  induction N with
  | zero => exact ⟨cover,q.held_exterior f init big cover (room 0) (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)⟩
  | succ N ih =>
    obtain ⟨clear,held⟩ := ih (by omega) (fun n h => step n (by omega))
    have go := step N (by omega)
    have small' : (N:Time) ≤ 29 := by exact_mod_cast (show N ≤ 29 by omega)
    refine ⟨go.clear clear,q.held_next (n:=1526998+(N:Time)*1540000) f init big clear go (room (N+1))
      (le_trans (by norm_num) le_self_add) ?_ (le_of_eq ?_) ?_⟩
    · convert held using 1
      ring
    · push_cast; ring
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    calc (1528000:Time)+((N+1:ℕ):Time)*1540000 = 3068000+(N:Time)*1540000 := by push_cast; ring
      _ ≤ 3068000+29*1540000 := by gcongr
      _ ≤ 60000000 := by norm_num

end Urgent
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

/-- The outside of every strike of at most 19 pitches with 23 or more on both sides stands to the end of slot 55. -/
theorem bay_stands : BayStands := by
  intro g j init e req i v a b r rem off loose
  have side {k} (on : k < j.s.Q) (hit : e.scar k) : 23 ≤ k ∧ k+23 < j.s.Q := by
    by_contra o
    exact off (.inr ⟨loose,k,on,hit,by omega⟩)
  replace off : offEnds e := not_not.mp fun no => off (.inl no)
  have q := rem.toUrgent
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  obtain ⟨r₀,shape⟩ := locate_inlet rem.hitSite off
  have gap := shape.gap
  have L := shape.bay.l
  have R := shape.bay.h
  have low : 23 ≤ r₀.L := (side (by omega) shape.first).1
  have high := (side (by omega) shape.last).2
  have short : r₀.R ≤ r₀.L+19 := by
    by_contra! o
    exact loose ⟨r₀.L,r₀.R-1,by omega,shape.first,shape.last,by omega⟩
  let r' : Rims j.s := ⟨r₀.L-1,r₀.R+1,by omega,by omega,by unfold delta; omega,
    fun _ _ => by unfold delta; omega⟩
  have l' : r'.L = r₀.L-1 := rfl
  have h' : r'.R = r₀.R+1 := rfl
  have wider : Around r₀ r' := around_both (by omega) (by omega)
  have bay : e.Bay r' := ⟨by omega,by omega,fun k on out => shape.bay.cover k on (by omega)⟩
  have gap' : r'.L < r'.R := by omega
  have held := q.held_layers f init big (ρ:=fun n => if n = 0 then r₀ else r') (by simpa using shape.bay.cover.near_clear)
    (fun n => by
      by_cases h : n = 0
      · rw [ite_eq_left h]; exact ⟨.inr L,.inr R⟩
      · rw [ite_eq_right h]; exact ⟨.inr bay.l,.inr bay.h⟩) 1 (by omega)
    (fun n h => by obtain rfl : n = 0 := by omega
                   simpa using wider)
  simp only [one_ne_zero,ite_false] at held
  have top : lastDate55 j v ≤ v+(1528000+((1:ℕ):Time)*1540000)*j.s.high := by
    unfold lastDate55 RecoveryWindow.slot
    rw [show v+45490*j.s.high+((55:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+3045315*j.s.high by
      push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  refine ⟨r',⟨bay,gap',⟨r₀.L,by omega,shape.first,by omega⟩,⟨r₀.R-1,by omega,shape.last,by omega⟩⟩,?_⟩
  exact two_age_of_hold q f init big bay.shoal.clear (by have := bay.l; have := bay.h; omega) ((last_date55 j v).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
    (fun k side z date => held.2 k side z ⟨date.1,date.2.trans top⟩)
end
end Gacs.Paper.Frontier.GTargets
