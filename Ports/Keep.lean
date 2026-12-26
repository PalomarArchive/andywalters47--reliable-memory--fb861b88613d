module

public import Ports.Slots
public import Ports.Echoes
public import Ports.Judge
public import Ports.Flag
public import Ports.Moment

/-! CLAUDE_1, 24 December 2026. §§8.6, 17.2, 19.4, 20.2. **An accepted group is kept.** From the receiver's rule for one call
of one member: if the latches of a struck row close at the end of a group of sixteen samples, then every column that lives
through holds each of the sixteen samples it read. Whatever the mail delivered, and wherever the strike fell. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Cradle.Glass
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
section
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow} {i k n : ℕ} {σ a b t u v lo hi : Time}

theorem row_place (row : members j.r j.h e.y t) (on : k < j.s.Q) :
    (j.cell (j.h (point j e.y k) t)).2.kind = .member ∧ (j.cell (j.h (point j e.y k) t)).2.core.val.addr.val = k := by
  have kind : (j.cell (j.h (point j e.y k) t)).2.kind = .member := (row.2.2 _ on).2
  let y := (stateRow j.r j.h e.y t k).toHead
  have g : Twelve.legal y := (j.cell (j.h (point j e.y k) t)).2.core.property
  have l := (inner_iff 0 y).mp ((Twelve.placed 0 y g).1 kind)
  exact ⟨kind,(Int.emod_eq_of_lt l.1 l.2).symm.trans (row.1.2 k on)⟩

/-- Both ends of a sound call are the member with its own address. -/
theorem Site.sound {M : j.L.S → Memory} (S : Site e σ i M lo hi) (room : 400000000 ≤ j.s.plan.R)
    (first : members j.r j.h e.y e.u) (top : hi < σ) (warm : e.u+62000000*j.s.high ≤ lo) (c : S.call k u v) :
    ((j.cell (j.h (point j e.y k) u)).2.kind = .member ∧ (j.cell (j.h (point j e.y k) u)).2.core.val.addr.val = k) ∧
      (j.cell (j.h (point j e.y k) v)).2.kind = .member := by
  obtain ⟨on,call,dv,lv,out⟩ := c
  have short : v < u+j.s.high := call.short
  have pos : 0 < (j.s.high:ℝ) := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  have eu : e.u ≤ u := by rify at warm short lv ⊢; linarith only [warm,short,lv,pos]
  have uv := call.before.le
  rcases out with c|h|h
  · have r := c.1
    exact ⟨⟨r.live u ⟨eu,uv.trans (dv.2.trans top.le)⟩,Curtain.atPitch (Gap15.affordable room) c first on
      ⟨eu,uv.trans (dv.2.trans top.le)⟩⟩,r.live v ⟨eu.trans uv,dv.2.trans top.le⟩⟩
  · have s := S.past v dv h
    exact ⟨row_place (s.rows u ⟨eu,uv⟩) on,(row_place (s.rows v ⟨eu.trans uv,le_rfl⟩) on).1⟩
  have s := S.next v dv h
  have bu : S.base ≤ u := by
    have := S.begun.2
    rify at this short h ⊢; linarith only [this,short,h,pos]
  exact ⟨row_place (s.rows u ⟨bu,uv⟩) on,(row_place (s.rows v ⟨bu.trans uv,le_rfl⟩) on).1⟩

/-- When the pivot reaches an age, the other columns that live are near it. -/
theorem Gate.near (g : Gate e i σ n t) (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R)
    (big : 1000000000 ≤ j.s.Q) (warm : e.u+62000000*j.s.high ≤ t) (on : k < j.s.Q) (c : Curtain.carries e k e.u σ) :
    n ≤ heightAt j e.y k t+2*j.s.Q ∧ heightAt j e.y k t ≤ n+2*j.s.Q := by
  have pos : 0 < (j.s.high:ℝ) := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  have start : 0 ≤ (e.u:ℝ) := NNReal.coe_nonneg _
  have ip : i < j.s.Q := Nat.lt_of_succ_lt z.core.inner.2
  have dist {s : Time} (row : members j.r j.h e.y s) :
      heightAt j e.y k s ≤ heightAt j e.y i s+j.s.Q ∧ heightAt j e.y i s ≤ heightAt j e.y k s+j.s.Q :=
    ⟨pitch_distance (n:=j.s.Q) row.2.1 ip k on (by omega) (by omega),
      pitch_distance (n:=j.s.Q) row.2.1 on i ip (by omega) (by omega)⟩
  by_cases h : risk e t t
  swap
  · have row := (z.calm room g.lo.le g.hi.le h).2 t ⟨le_rfl,le_rfl⟩
    have := dist row
    rw [g.age] at this
    omega
  obtain ⟨v,hit,soon,recent⟩ := h
  have near {w : Time} (h : smudge j.s j.L j.h e.y e.a w) : v < w+15*j.s.high := by
    have x := abs_lt.mp (Twenty.brief j.r j.h e.guarded h hit)
    rify; linarith only [x.1,x.2]
  obtain ⟨a,eq⟩ : ∃ a, a+21*j.s.high = v := ⟨v-21*j.s.high,tsub_add_cancel_of_le (by
    rify at warm recent ⊢; linarith only [warm,recent,pos,start])⟩
  have hot : e.u+3000*j.s.high ≤ a := by rify at warm recent eq ⊢; linarith only [warm,recent,eq,pos]
  have ua : e.u ≤ a := le_self_add.trans hot
  have at' : a ≤ t := by rify at soon eq ⊢; linarith only [soon,eq,pos]
  have row := (z.calm room ua (at'.trans g.hi.le) (b:=a) (a:=a) (by
    rintro ⟨w,h,p,_⟩
    have := near h
    rify at this p eq; linarith only [this,p,eq,pos])).2 a ⟨le_rfl,le_rfl⟩
  have len : t ≤ a+((60000022:ℕ):Time)*j.s.high := by
    push_cast; rify at recent eq ⊢; linarith only [recent,eq,pos]
  have up := j.body_drift (n:=60000022) (c.1.during ua at' g.hi.le) len
    (fun w d => c.2.1 w ⟨ua.trans d.1,d.2.trans_lt g.hi⟩)
  have up' := j.body_drift (n:=60000022) (z.life.during ua at' g.hi.le) len
    (fun w d => (z.measured w ⟨ua.trans d.1,(d.2.trans_lt g.hi).le⟩).2.1)
  change heightAt j e.y k t ≤ heightAt j e.y k a+_+_ at up
  change heightAt j e.y i t ≤ heightAt j e.y i a+_+_ at up'
  have pin : j.pinTime e.u Twelve.reach ≤ a := by
    rw [j.pin_cost]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hot
  have mono := Curtain.clock c pin at' g.hi.le
  have d := dist row
  have below : heightAt j e.y i a ≤ n := by
    rcases at'.eq_or_lt with h|h
    · rw [h]; exact g.age.le
    exact (g.earlier a ua h).le
  rw [g.age] at up'
  omega

end
section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}

/-- **The receiver's rule for one call** of a member before Compute: it applies `FiveEcho.select` to its own memory, to the bits it sees of its
neighbours, and to some input `tap` of the mail. Nothing is said about the mail. -/
def Rule (j : Stage (Assembly.receiver.design g) g.val) : Prop :=
  ∀ x u, (j.cell (j.h x u)).2.kind = .member → ageAt j x u < j.s.compute →
    ∃ (view : Ten.Input View) (tap : FiveEcho.Tap),
      view.center.old = Caller.bank (Ribbon.receiver305 g).frame j.n (j.h x u) ∧
      (∀ d, (j.cell ((Caller.Field.readAt (Ribbon.receiver305 g) j x u).side d)).2.kind = .member →
        (view.side d).old.narrow = (Caller.bank (Ribbon.receiver305 g).frame j.n
          ((Caller.Field.readAt (Ribbon.receiver305 g) j x u).side d)).narrow) ∧
      ∀ t, PhysicalRead j.A x u t → (j.cell (j.h x t)).2.kind = .member →
        ∃ raw, Caller.bank (Ribbon.receiver305 g).frame j.n (j.h x t) =
          FiveEcho.select j.s.Q (FiveEcho.spacing j.s) (j.cell (j.h x u)).2.core.val.addr.val.toNat (ageAt j x u) view tap raw

variable {e : j.Task} {q : Six.Schedule (completed e).window} {b i k m : ℕ} {lo hi : ℕ → Time} {T t : Time}

/-- The bits a member sees of its neighbours. -/
def Rule.sight (R : Rule j) (e : j.RecoveryWindow) (k : ℕ) (u : Time) (d : Bool) : Thread :=
  if h : (j.cell (j.h (point j e.y k) u)).2.kind = .member ∧ ageAt j (point j e.y k) u < j.s.compute then
    ((R _ _ h.1 h.2).choose.side d).old.narrow
  else (Caller.bank (Ribbon.receiver305 g).frame j.n ((portsAt j e.y k u).side d)).narrow

theorem Rule.honest (R : Rule j) (e : j.RecoveryWindow) :
    Honest e (fun x => Caller.bank (Ribbon.receiver305 g).frame j.n x) (R.sight e) := by
  intro k u d live
  unfold Rule.sight
  split
  · next h => exact (R _ _ h.1 h.2).choose_spec.choose_spec.2.1 d live
  rfl

/-- What a sound call before Compute does. -/
theorem Rule.at_call (R : Rule j) {e : j.RecoveryWindow} {σ u v a c : Time}
    (S : Site e σ i (fun x => Caller.bank (Ribbon.receiver305 g).frame j.n x) a c) (room : 400000000 ≤ j.s.plan.R)
    (first : members j.r j.h e.y e.u) (top : c < σ) (warm : e.u+62000000*j.s.high ≤ a) (s : S.call k u v)
    (young : heightAt j e.y k u < j.s.compute) :
    ∃ (view : Ten.Input View) (tap : FiveEcho.Tap) (raw : Memory),
      view.center.old = Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (point j e.y k) u) ∧
      (∀ d, (view.side d).old.narrow = R.sight e k u d) ∧
      Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (point j e.y k) v) =
        FiveEcho.select j.s.Q (FiveEcho.spacing j.s) k (heightAt j e.y k u) view tap raw := by
  obtain ⟨⟨mu,au⟩,mv⟩ := S.sound room first top warm s
  have ok := R (point j e.y k) u mu young
  obtain ⟨old,_,step⟩ := ok.choose_spec.choose_spec
  obtain ⟨raw,new⟩ := step v s.2.1 mv
  refine ⟨ok.choose,ok.choose_spec.choose,raw,old,fun d => ?_,?_⟩
  · unfold Rule.sight
    rw [dite_eq_left ⟨mu,young⟩]
  exact new.trans (congrArg (fun n : ℤ => FiveEcho.select j.s.Q (FiveEcho.spacing j.s) n.toNat
    (ageAt j (point j e.y k) u) ok.choose ok.choose_spec.choose raw) au)

/-- What the open registers of the row hold at the end of sample `m`. -/
def reading (e : j.Task) (hi : ℕ → Time) (m : ℕ) : Deposit.Take where
  digit := fun i k lane => Post.digit j e.x i (hi m) k lane
  tag := fun i k => ((Post.memory j e.x i (hi m)).latch.port k).adj

/-- All columns that live through are open at date `t`. -/
def AllOpen (e : j.Task) (q : Six.Schedule (completed e).window) (t : Time) : Prop :=
  ∀ i, Duet.Any.Column (completed e).window q i → (Post.memory j e.x i t).latch.receiving = true

/-- The age at which group `b` has decided, with four row lengths to spare. -/
def closing (s : Level) (b : ℕ) : ℕ := (16*b+16)*FiveEcho.spacing s+(4096*s.Q+s.Q)+88*s.Q

/-- An early date with a whole young row. -/
theorem opening_date (z : Ascent (completed e).window i t) (room : 400000000 ≤ j.s.plan.R)
    (long : (completed e).window.u+1000000000*j.s.high ≤ t) :
    ∃ a, (completed e).window.u+62000000*j.s.high ≤ a ∧ a ≤ (completed e).window.u+1000000000*j.s.high ∧
      members j.r j.h e.x a ∧ ∀ k < j.s.Q, heightAt j e.x k a ≤ 2*j.s.Q+2000000002 := by
  have pos : 0 < (j.s.high:ℝ) := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  have pick : ∃ a, (completed e).window.u+62000000*j.s.high ≤ a ∧ a ≤ (completed e).window.u+1000000000*j.s.high ∧
      ¬risk (completed e).window a a := by
    by_cases h : risk (completed e).window ((completed e).window.u+62000000*j.s.high) ((completed e).window.u+62000000*j.s.high)
    swap
    · exact ⟨_,le_rfl,by rify; linarith only [pos],h⟩
    refine ⟨_,by rify; linarith only [pos],le_rfl,?_⟩
    rintro ⟨w,hw,_,p⟩
    obtain ⟨v,hv,r,_⟩ := h
    have x := abs_lt.mp (Twenty.brief j.r j.h (completed e).window.guarded hv hw)
    have x1 := x.1
    have x2 := x.2
    rify at p r; linarith only [x1,x2,p,r,pos]
  obtain ⟨a,la,ha,no⟩ := pick
  have ua : (completed e).window.u ≤ a := le_self_add.trans la
  have row := (z.calm room ua (ha.trans long) no).2 a ⟨le_rfl,le_rfl⟩
  refine ⟨a,la,ha,row,fun k on => ?_⟩
  have ip : i < j.s.Q := Nat.lt_of_succ_lt z.core.inner.2
  have up := j.body_drift (n:=1000000000) (z.life.during le_rfl ua (ha.trans long)) (by push_cast; exact ha)
    (fun w d => (z.measured w ⟨d.1,d.2.trans (ha.trans long)⟩).2.1)
  have s := z.start
  change heightAt j e.x i a ≤ heightAt j e.x i (completed e).window.u+_+_ at up
  change heightAt j e.x i (completed e).window.u+4223 ≤ _ at s
  have d₂ : heightAt j e.x k a ≤ heightAt j e.x i a+j.s.Q :=
    pitch_distance (n:=j.s.Q) row.2.1 ip k on (by omega) (by omega)
  omega

/-- **The decision of one group.** If all living columns are open when group `b` starts, then after its vote either all
are still open, or all are closed and each holds all sixteen samples it read. -/
theorem Rule.decides (R : Rule j) (on : b < 32) (cap : captures j.r j.h e.x e.u) (row : members j.r j.h e.x e.u)
    (s : Slots e q b lo hi) (early : (completed e).window.u+1000000000*j.s.high ≤ lo 0)
    (end' : Gate (completed e).window q.pivot q.summit (closing j.s b) T) (start : AllOpen e q (hi 0)) :
    AllOpen e q T ∨ ∀ m < 16, (reading e hi m).kept e q := by
  have room : 400000000 ≤ j.s.plan.R := le_trans (by decide) (Assembly.receiver.room g)
  obtain ⟨sp,big,bl,comp,_,_⟩ := slot_sizes j
  have step : 100000*j.s.Q ≤ FiveEcho.spacing j.s := by omega
  have z := q.above
  have order (m) (hm : m < 16) : lo m ≤ hi m := ((s m hm).1.ordered (s m hm).2 (by omega)).le
  have loT : ∀ m < 16, hi m < T := fun m hm => (s m hm).2.ordered end' (by
    unfold slotAge closing
    have := Nat.mul_le_mul_right (FiveEcho.spacing j.s) (show 16*b+m+1 ≤ 16*b+16 by omega)
    omega)
  obtain ⟨a,warm,al,_,small⟩ := opening_date z room (early.trans ((order 0 (by omega)).trans ((loT 0 (by omega)).le.trans end'.hi.le)))
  have wide := roomy j
  have aT : a ≤ T := al.trans (early.trans ((order 0 (by omega)).trans (loT 0 (by omega)).le))
  obtain ⟨S⟩ := z.site room cap wide (fun x => Caller.bank (Ribbon.receiver305 g).frame j.n x) aT end'.hi warm
  have pin : j.pinTime (completed e).window.u Twelve.reach ≤ a := by
    rw [j.pin_cost]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans warm
  have low : 16*(FiveEcho.spacing j.s) ≤ (16*b+16)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (Nat.le_add_left 16 (16*b))
  have top : (16*b+17)*FiveEcho.spacing j.s ≤ 513*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have s16 : (16*b+17)*FiveEcho.spacing j.s = (16*b+16)*FiveEcho.spacing j.s+FiveEcho.spacing j.s := Nat.succ_mul _ _
  have zeroAt : FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1) = (16*b+16)*FiveEcho.spacing j.s+(4096*j.s.Q+j.s.Q) := by
    unfold FiveEcho.zero; ring
  have gate7 : Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7 =
      (16*b+16)*FiveEcho.spacing j.s+(4096*j.s.Q+j.s.Q)+84*j.s.Q := by
    rw [zeroAt]; unfold Verdict.gate; ring
  have law : S.Law (R.sight (completed e).window) (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) := by
    intro k u v c l h
    obtain ⟨view,tap,raw,old,side,new⟩ := R.at_call S room row end'.hi warm c (by omega)
    have key := FiveEcho.obeys (q:=j.s.Q) (step:=FiveEcho.spacing j.s) (b:=b+1) (i:=k) view tap raw (by omega) (by omega)
      ⟨by omega,by omega⟩ l h
    rw [old,← new] at key
    exact ⟨key.mark,fun d n seven lo hi => by rw [key.wave d n seven lo hi,side],key.keep,key.echo,key.shut⟩
  obtain ⟨no,verdict,veto⟩ := z.judged room cap wide S aT end'.hi warm (fun k hk => by
    have := small k hk
    change heightAt j e.x k a < _
    have := zeroAt
    omega) (R.honest (completed e).window) law
  have follows (i) (c : Duet.Any.Column (completed e).window q i) : FiveEcho.Follows j.s.Q (FiveEcho.spacing j.s) i
      ((16*b+17)*FiveEcho.spacing j.s) (heightAt j (completed e).window.y i)
      (fun t => Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (point j (completed e).window.y i) t)) (S.call i) := by
    intro u v c h
    obtain ⟨view,tap,raw,old,_,new⟩ := R.at_call S room row end'.hi warm c (by omega)
    exact ⟨view,tap,raw,old,new⟩
  have strand (i) (c : Duet.Any.Column (completed e).window q i) := S.own pin end'.hi c.on c.run
  have inside (m) (hm : m < 16) : hi m ∈ Set.Icc a T :=
    ⟨al.trans (early.trans (by
      have : lo 0 ≤ hi m := by
        rcases Nat.eq_zero_or_pos m with rfl|p
        · exact order 0 (by omega)
        refine ((s 0 (by omega)).1.ordered (s m hm).2 ?_).le
        have : slotAge j.s b 0 ≤ slotAge j.s b m := Nat.mul_le_mul_right _ (by omega)
        omega
      exact this)),(loT m hm).le⟩
  have ages (i) (c : Duet.Any.Column (completed e).window q i) (m) (hm : m < 16) :=
    (s m hm).2.near z room (by omega) (warm.trans (inside m hm).1) c.on c.run
  have ageT (i) (c : Duet.Any.Column (completed e).window q i) := end'.near z room (by omega) (warm.trans aT) c.on c.run
  have slot (m : ℕ) : slotAge j.s b m = (16*b+m+1)*FiveEcho.spacing j.s := rfl
  have next (m : ℕ) : (16*b+m+2)*FiveEcho.spacing j.s = (16*b+m+1)*FiveEcho.spacing j.s+FiveEcho.spacing j.s := Nat.succ_mul _ _
  have cl : closing j.s b = (16*b+16)*FiveEcho.spacing j.s+(4096*j.s.Q+j.s.Q)+88*j.s.Q := rfl
  have away {n : ℕ} (l : (16*b+1)*FiveEcho.spacing j.s ≤ n) (h : n < (16*b+17)*FiveEcho.spacing j.s) :
      16*b+1 ≤ n/FiveEcho.spacing j.s ∧ n/FiveEcho.spacing j.s < 16*b+17 ∧
        n = (n/FiveEcho.spacing j.s)*FiveEcho.spacing j.s+n%FiveEcho.spacing j.s :=
    ⟨(Nat.le_div_iff_mul_le (by omega)).mpr l,(Nat.div_lt_iff_lt_mul (by omega)).mpr h,(Nat.div_add_mod' _ _).symm⟩
  have first1 : FiveEcho.spacing j.s ≤ (16*b+1)*FiveEcho.spacing j.s := Nat.le_mul_of_pos_left _ (by omega)
  have low1 : (16*b+1)*FiveEcho.spacing j.s ≤ (16*b+16)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have inU {i : ℕ} {u : Time} (on : i < j.s.Q) (l : (16*b+1)*FiveEcho.spacing j.s ≤ heightAt j (completed e).window.y i u)
      (hu : u ∈ Set.Icc a T ∨ ∀ r ∈ Set.Icc a T, heightAt j (completed e).window.y i u ≤ heightAt j (completed e).window.y i r) : u ∈ Set.Icc a T :=
    hu.resolve_right fun early => by
      have x := early a ⟨le_rfl,aT⟩
      have y := small i on
      change heightAt j (completed e).window.y i a ≤ _ at y
      omega
  by_cases yes : no
  · -- the row stays open
    left
    intro i c
    have R' := strand i c
    have P := R'.induct (fun n x => (16*b+1)*FiveEcho.spacing j.s ≤ n ∧
        (n < (16*b+17)*FiveEcho.spacing j.s → x.latch.receiving = true))
      (hi 0) T (inside 0 (by omega)) ⟨aT,le_rfl⟩ (loT 0 (by omega)).le ⟨?_,fun _ => start i c⟩ ?_
    · refine P.2 ?_
      have := ageT i c
      omega
    · have x := ages i c 0 (by omega)
      have y := slot 0
      rw [Nat.add_zero] at y
      omega
    rintro u v hu hv call le up ⟨l,ih⟩
    refine ⟨l.trans le,fun h => ?_⟩
    have r := ih (by omega)
    have hu' := inU c.on l hu
    by_cases cut : heightAt j (completed e).window.y i u = Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7
    · exact (verdict i c.on c.run u hu' v call cut).mpr ⟨r,yes⟩
    obtain ⟨view,tap,raw,old,new⟩ := follows i c u v call (by omega)
    dsimp only at new old ⊢
    rw [new,FiveEcho.select_open view tap raw (first1.trans l),old]
    · exact r
    by_contra bad
    push Not at bad
    obtain ⟨x,y,z⟩ := away l (le.trans_lt h)
    have w : heightAt j (completed e).window.y i u/FiveEcho.spacing j.s = 16*b+16 := by
      have := bad.1
      omega
    rw [w,bad.2] at z
    exact cut (by rw [gate7,z]; ring)
  -- the row closes
  right
  intro m hm i c
  have R' := strand i c
  have near := ageT i c
  have shut := R'.induct (fun n x => Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7 < n →
      x.latch.receiving = false) a T ⟨le_rfl,aT⟩ ⟨aT,le_rfl⟩ aT (fun h => by
        have y := small i c.on
        change heightAt j (completed e).window.y i a ≤ _ at y
        omega) (by
    intro u v hu hv call le up ih h
    have hu' := inU c.on (by omega) hu
    by_cases cut : heightAt j (completed e).window.y i u = Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7
    · by_contra bad
      exact yes ((verdict i c.on c.run u hu' v call cut).mp (Bool.eq_true_of_not_eq_false bad)).2
    have before := ih (by omega)
    by_cases top' : heightAt j (completed e).window.y i u < (16*b+17)*FiveEcho.spacing j.s
    · obtain ⟨view,tap,raw,old,new⟩ := follows i c u v call top'
      dsimp only at new old before ⊢
      rw [new]
      exact FiveEcho.select_shut view tap raw (by omega) (by rw [old]; exact before)
    have := R'.mono u hu' T ⟨aT,le_rfl⟩ hu'.2
    omega) (by omega)
  have clean := R'.induct (fun n x => FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1) ≤ n → x.narrow 18 = false)
      a T ⟨le_rfl,aT⟩ ⟨aT,le_rfl⟩ aT (fun h => by
        have y := small i c.on
        change heightAt j (completed e).window.y i a ≤ _ at y
        omega) (by
    intro u v hu hv call le up ih h
    by_cases early : heightAt j (completed e).window.y i v ≤ Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7
    · by_contra bad
      exact yes (veto ⟨i,c.on,c.run,v,hv,h,early,Bool.eq_true_of_not_eq_false bad⟩)
    have hu' := inU c.on (by omega) hu
    have before := ih (by omega)
    have := R'.mono u hu' T ⟨aT,le_rfl⟩ hu'.2
    have top' : heightAt j (completed e).window.y i u < (16*b+17)*FiveEcho.spacing j.s := by omega
    obtain ⟨view,tap,raw,old,new⟩ := follows i c u v call top'
    dsimp only at new old before ⊢
    rw [new,FiveEcho.select_mark view tap raw,old]
    · exact before
    intro bad
    obtain ⟨x,y,z⟩ := away (by omega) top'
    have w : heightAt j (completed e).window.y i u/FiveEcho.spacing j.s = 16*b+16 := by
      have := Nat.mul_le_mul_right (FiveEcho.spacing j.s) (show heightAt j (completed e).window.y i u/FiveEcho.spacing j.s ≤ 16*b+16 by omega)
      by_contra ne
      have := Nat.mul_le_mul_right (FiveEcho.spacing j.s) (show heightAt j (completed e).window.y i u/FiveEcho.spacing j.s+1 ≤ 16*b+16 by omega)
      have := Nat.succ_mul (heightAt j (completed e).window.y i u/FiveEcho.spacing j.s) (FiveEcho.spacing j.s)
      omega
    rw [w,bad] at z
    omega) (by omega)
  have all := FiveEcho.repeated R' (follows i c) (by omega) (by omega) on (t:=hi) (s:=a) (T:=T) ⟨le_rfl,aT⟩ inside
    ⟨aT,le_rfl⟩ (by
      have y := small i c.on
      change heightAt j (completed e).window.y i a ≤ _ at y
      omega) (fun m hm => by
      have x := ages i c m hm
      have y := slot m
      have z := next m
      omega) ⟨by omega,by omega⟩ clean m hm
  have paid : FiveEcho.spacing j.s ≤ heightAt j (completed e).window.y i T := by
    have z : FiveEcho.spacing j.s ≤ (16*b+16)*FiveEcho.spacing j.s := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have low : heightAt j (completed e).window.y i T < j.s.compute := by omega
  refine ⟨T,⟨⟨(le_self_add.trans warm).trans aT,end'.hi⟩,low,shut,paid⟩,fun k => ⟨fun lane => ?_,?_⟩⟩
  · have x := all (2*k.toNat+lane.toNat) (by cases k <;> cases lane <;> decide)
    cases k <;> cases lane <;> exact x.symm
  have x := all (4+k.toNat) (by cases k <;> decide)
  cases k <;> exact x.symm

end
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Rule.decides
