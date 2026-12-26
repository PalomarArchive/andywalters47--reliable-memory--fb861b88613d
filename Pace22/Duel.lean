module

public import Pace22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}
namespace DuelStrip
def survivors (j : MachineStage g) (o y : ℤ) (a b u : Time) : Finset ℕ :=
  (Finset.range 45).filter fun q => ∃ i t, u ≤ t ∧ t ≤ b ∧ Line j o y a i t q

def atN (s : Level) (a : Time) (n : ℕ) : Time :=
  beginRim s a + (n:Time)*(145000000*s.high)

theorem stable (seen : q ≤ 44) (one : Line j o y a i t q)
    (early : a+6600000000*j.s.high ≤ t) (done : t ≤ b) :
    ∃ n < 45, survivors j o y a b (atN j.s a n) ⊆
      survivors j o y a b (atN j.s a (n+1)) := by
  let S := fun n => survivors j o y a b (atN j.s a n)
  have late : atN j.s a 45 ≤ t := by
    apply le_trans _ early
    unfold atN beginRim
    rify
    linarith [j.s.high.coe_nonneg]
  have live : (S 45).Nonempty := by
    refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),i,t,late,done,one⟩⟩
  by_contra! all
  have bound (n : ℕ) (h : n ≤ 45) : (S n).card + n ≤ 45 := by
    induction n with
    | zero => simpa using Finset.card_le_card (show S 0 ⊆ Finset.range 45 from Finset.filter_subset _ _)
    | succ n ih =>
      have sub : S (n+1) ⊆ S n := by
        intro k hk
        obtain ⟨cap,i',s,lo,hi,here⟩ := Finset.mem_filter.mp hk
        have less : atN j.s a n ≤ atN j.s a (n+1) :=
          add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) zero_le) _
        exact Finset.mem_filter.mpr ⟨cap,i',s,less.trans lo,hi,here⟩
      have sz := Finset.card_lt_card (show S (n+1) ⊂ S n from ⟨sub,all n h⟩)
      have ih' := ih (by omega)
      omega
  have := bound 45 le_rfl
  have := Finset.card_pos.mpr live
  omega

abbrev anomaly (j : MachineStage g) (y : ℤ) (v : Time) (i : ℕ) (h : Time) :=
  (depth j y i h - depth j y 0 v) + (depth j y 0 v - depth j y i h)

def Separated (j : MachineStage g) (o y : ℤ) (a b v : Time) (q : ℕ) :=
  ∃ i t, t ≤ b ∧ Line j o y a i t q ∧
    2000000000000+q*3000000000000 < anomaly j y v i t

/-- The named input under test. Mark.recedes with a distance in place of
    absolute phase, giving absence at index zero by self-distance zero. -/
def Rec (j : MachineStage g) (o y : ℤ) (a b : Time) :=
  ∀ u v, beginRim j.s a ≤ u → u+markTime j.s 45 ≤ v →
    ∀ q ≤ 44, Separated j o y a b v q →
     (∀ k < q, Separated j o y a b v k → ∀ i t, u ≤ t → t ≤ b → ¬Line j o y a i t k) →
       ∀ i t, v+killTime j.s i ≤ t → t ≤ b → ¬Line j o y a i t q

theorem uniform (step : Rec j o y a b) (keep : survivors j o y a b (atN j.s a n) ⊆
    survivors j o y a b (atN j.s a (n+1))) :
    ∀ k ≤ 44, Separated j o y a b (atN j.s a n + markTime j.s 45) k →
      ∀ m r, atN j.s a n ≤ r → r ≤ b → ¬Line j o y a m r k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro cap bad m r lo hi here
    have prior : k ∈ survivors j o y a b (atN j.s a n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),m,r,lo,hi,here⟩
    obtain ⟨_,i',t',after,stop,alive⟩ := Finset.mem_filter.mp (keep prior)
    refine step (atN j.s a n) _ le_self_add le_rfl k cap bad
      (fun p lt => ih p lt (by omega)) i' t' ?_ stop alive
    have width := alive.distance.1.trans cap
    have cheaper : killTime j.s i' ≤ killTime j.s 44 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr width) zero_le
    apply le_trans (add_le_add_right cheaper _)
    apply le_trans _ after
    unfold atN markTime killTime
    rify
    linarith [j.s.high.coe_nonneg]

theorem agreement (w : RimTests j.A o y true a b) (step : Rec j o y a b)
    (one : i ≤ 1) (two : m ≤ 1)
    (early : a+6600000000*j.s.high ≤ t) (done : t ≤ b)
    (early' : a+6600000000*j.s.high ≤ h) (done' : h ≤ b)
    (here : belonging j.A o ((ray j.s y true).place i) t)
    (there : belonging j.A o ((ray j.s y true).place m) h) :
    depth j y i t ≤ depth j y m h + 270000000000000 := by
  have start : startRim j.s a < a+6600000000*j.s.high :=
    add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) (Damage.positive j.s)) _
  obtain ⟨p,left⟩ := w.classify (j.protocol (Sprout.funds j)) j.clearClock j.orders
    (by omega : i ≤ 75) (start.trans_le early) done here
  obtain ⟨q,right⟩ := w.classify (j.protocol (Sprout.funds j)) j.clearClock j.orders
    (by omega : m ≤ 75) (start.trans_le early') done' there
  have pc := left.limited
  have qc := right.limited
  rw [show healSpan = 43 by decide] at pc qc
  obtain ⟨n,small,both⟩ := stable (by omega : p ≤ 44) left early done
  have bound : atN j.s a n ≤ a+6600000000*j.s.high := by
    have lt : (n:Time) ≤ 45 := by exact_mod_cast small.le
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right lt zero_le) _) ?_
    unfold beginRim
    rify
    linarith [j.s.high.coe_nonneg]
  have uni := uniform step both
  let v := atN j.s a n + markTime j.s 45
  have l : anomaly j y v i t ≤ 2000000000000+p*3000000000000 :=
    le_of_not_gt fun hn => uni p (by omega) ⟨i,t,done,left,hn⟩ i t (bound.trans early) done left
  have r : anomaly j y v m h ≤ 2000000000000+q*3000000000000 :=
    le_of_not_gt fun hn => uni q (by omega) ⟨m,h,done',right,hn⟩ m h (bound.trans early') done' right
  unfold anomaly at l r
  omega

theorem duelPiece (run : MemberRun j.A x a b) (span : b ≤ a+11000000000*j.s.high) :
    phase j x b ≤ phase j x a + 22000000002 := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid (n:=11000000000) (by simpa using span)
  let p (i : ℕ) := phase j x (grid.date i)
  have up (i : ℕ) (l : i ≤ grid.n) : p i ≤ p 0 + i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have next : p (i+1) ≤ p i + 1 := charge (j.pin_step run grid l)
      omega
  have fin := up grid.n le_rfl
  simp only [p,grid.first,grid.last] at fin
  omega


theorem duelPrior (run : MemberRun j.A x a b) (span : b ≤ a+11000000000*j.s.high) :
    phase j x a ≤ phase j x b + 22000000002 := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid (n:=11000000000) (by simpa using span)
  let p (i : ℕ) := phase j x (grid.date i)
  have back (i : ℕ) (l : i ≤ grid.n) : p 0 ≤ p i + i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have next : p i ≤ p (i+1) + 1 := backwards (j.pin_step run grid l)
      omega
  have fin := back grid.n le_rfl
  simp only [p,grid.first,grid.last] at fin
  omega

variable (w : RimTests j.A o y true a b) (span : b ≤ a+11000000000*j.s.high)
include w span

theorem duelTrack (h : Line j o y a i t q) (last : t ≤ b) (cap : q ≤ 44) :
    ∃ r, Root j o y a b q r ∧
      depth j y i t ≤ depth j y q r + (q-i)*22000000002 ∧
      depth j y q r ≤ depth j y i t + (q-i)*22000000002 := by
  induction h with
  | old date now intact =>
    exact ⟨_,⟨date,last,now,intact⟩,by simp,by simp⟩
  | @child i k t u v grant _ _ _ prev ih =>
    have ht := grant.prior.le.trans grant.latest
    obtain ⟨r,old,toR,fromR⟩ := ih (ht.trans last) cap
    have d := prev.distance.1
    have au : a ≤ u := le_self_add.trans grant.first.le
    have av : a ≤ v := au.trans grant.prior.le
    have col := w.columns i (by omega)
    have run := testRun w (i:=i) (by omega) av grant.latest last
      (fun z date => (grant.kept z date).2)
    have price := last.trans (span.trans (add_le_add_left av _))
    have fwd : depth j y i t ≤ depth j y i v + 22000000002 := duelPiece run price
    have rev : depth j y i v ≤ depth j y i t + 22000000002 := duelPrior run price
    have eq : depth j y (i+1) u = depth j y i v := by
      have copy : phase j (Gap15.near j.A ((ray j.s y true).place i) true) u =
          depth j y i v :=
        congrArg dist (grant.grant.copy (j.table (Sprout.funds j)) col.width).2.2.2
      rw [w.back] at copy
      exact copy
    exact ⟨r,old,by omega,by omega⟩

theorem duelCompare (left : Root j o y a b q u) (right : Root j o y a b q v)
    (ord : u ≤ v) (cap : q ≤ 44) :
    depth j y q u ≤ depth j y q v + 22000000002 ∧
    depth j y q v ≤ depth j y q u + 22000000002 := by
  have on : q ≤ 120 := by omega
  have start : a ≤ u := le_self_add.trans left.date.le
  have run := testRun w on start ord right.stop
    (through (w.columns q on) left.date right.stop left.now.2 right.intact)
  have price := right.stop.trans (span.trans (add_le_add_left start _))
  exact ⟨duelPrior run price,duelPiece run price⟩

/-- Grant distances, the intervening old lifetime, then the grants in
    reverse. The time order of the two old observations is immaterial. -/
theorem duelSpread (cap : q ≤ 44) (first : Line j o y a i u q) (early : u ≤ b)
    (second : Line j o y a k v q) (late : v ≤ b) :
    depth j y i u ≤ depth j y k v + 2000000000000 := by
  obtain ⟨r,one,go,_⟩ := duelTrack w span first early cap
  obtain ⟨t,two,_,back⟩ := duelTrack w span second late cap
  have old : depth j y q r ≤ depth j y q t + 22000000002 := by
    rcases le_total r t with d|d
    · exact (duelCompare w span one two d cap).1
    exact (duelCompare w span two one d cap).2
  omega

variable {v₀ : Time}
def Free (j : MachineStage g) (o y : ℤ) (a b u v₀ : Time) (q : ℕ) :=
  ∀ k < q, Separated j o y a b v₀ k → ∀ i t, u ≤ t → t ≤ b → ¬Line j o y a i t k

theorem separatedLower (hot : Separated j o y a b v₀ q) (cap : q ≤ 44)
    (here : Line j o y a i t q) (done : t ≤ b) :
    q*3000000000000 < anomaly j y v₀ i t := by
  obtain ⟨k,v,stop,other,large⟩ := hot
  have up := duelSpread w span cap other stop here done
  have dn := duelSpread w span cap here done other stop
  unfold anomaly at large ⊢
  omega
/-- With adjacent members an earlier outward root would itself be hot. -/
theorem duelLeast (clear : Free j o y a b u v₀ q) (hot : Separated j o y a b v₀ q)
    (limit : q ≤ 44) (warm : beginRim j.s a ≤ u) (now : t ∈ Set.Icc u b)
    (here : Line j o y a (i+1) t q) :
    anyExposed (rimRead j.fields (ray j.s y true) (i+1) t) ∨
      (Line j o y a i t q ∧ Fourteen.higher (rimRead j.fields (ray j.s y true) (i+1) t)) := by
  have d := j.protocol (Sprout.funds j)
  have at₀ := here.current.2
  have cap : q ≤ 75 := by omega
  have h := here.distance.1.trans cap
  have start := warm.trans now.1
  have eligible := (w.geometry.inner (by omega) at₀).2 (Nat.succ_pos i)
  rcases pressure_or_bond j.fields at₀ eligible with e|⟨bond,read⟩
  · exact Or.inl e
  rw [w.aheadAt] at bond read
  have act := w.outer d.table h start now.2 at₀ bond
  obtain ⟨m,same⟩ := w.classify d j.clearClock j.orders (by omega)
    ((geared j.s a).trans_le start) now.2 act
  have no : ¬m < q := by
    intro lt
    have fee : depth j y (i+1) t ≤ depth j y i t + 1 := backwards (sibling_offset bond)
    have fee₂ : depth j y i t ≤ depth j y (i+1) t + 1 := charge (sibling_offset bond)
    have high := separatedLower w span hot limit here now.2
    have other : Separated j o y a b v₀ m := ⟨i,t,now.2,same,by unfold anomaly at high ⊢; omega⟩
    exact clear m lt other i t now.1 now.2 same
  obtain ⟨eq,high⟩ := (stacked d (w.nonrise j.clearClock) here same cap now.2).resolve_left no
  subst m
  refine Or.inr ⟨same,!true,fun q => eligible (by
    have h := q.2
    rwa [show ((rimRead j.fields (ray j.s y true) (i+1) t).center).toHead =
      (atCell j.A ⟨(ray j.s y true).place (i+1),t⟩).toHead from
      congrArg (fun z => z.toCell.toHead) (j.fields.actor _)] at h),?_⟩
  unfold rimRead
  rw [read]
  exact high
theorem duelMarked (clear : Free j o y a b u v₀ q) (hot : Separated j o y a b v₀ q) (limit : q ≤ 44)
    (warm : beginRim j.s a ≤ u) (done : t ≤ b)
    (here : Line j o y a (i+1) t q)
    {n : ℕ} (left : i+1+n = q) (late : u+markTime j.s (n+1) ≤ t) :
    (j.fields.repair (j.A.h ((ray j.s y true).place (i+1)) t)).decaying = true := by
  induction n generalizing i t with
  | _ =>
    have cnt := here.distance.1.trans (limit.trans (by decide : 44 ≤ 75))
    have allowance := (markStep j.s u _).trans late
    have step (d : Time) (_cost : u+d+j.s.high+3200007*j.s.high ≤ t) :
        family j.fields (ray j.s y true) o (startRim j.s a) (i+1) q (u+d+j.s.high) t ∨
        ∃ v, v < t ∧ u+d+j.s.high < v+j.s.high ∧
          Line j o y a (i+1+1) v q ∧
          (j.fields.repair (j.A.h ((ray j.s y true).place (i+1+1)) v)).decaying = false :=
      w.priorOrGift (j.protocol (Sprout.funds j)) j.clearClock cnt ((warm.trans le_self_add).trans le_self_add) done here
    rcases step _ allowance with run|raised
    · apply (w.service j.writes j.clearClock cnt ((warm.trans le_self_add).trans le_self_add)
        done run).marked _ allowance
      intro z h
      have now : z ∈ Set.Icc u b :=
        ⟨(le_self_add.trans le_self_add).trans h.1,h.2.trans done⟩
      exact (duelLeast w span clear hot limit warm now (run _ h)).imp_right And.right
    obtain ⟨v,early,long,prior,open'⟩ := raised
    have time := (lt_of_add_lt_add_right long).le
    first
    | have := prior.distance.1; omega
    | rename_i ih
      exact False.elim <| Bool.false_ne_true (open'.symm.trans
        (ih (early.le.trans done) prior (by omega) time))

theorem duelSettled (clear : Free j o y a b u v₀ q) (hot : Separated j o y a b v₀ q) (limit : q ≤ 44)
    (warm : beginRim j.s a ≤ u) (cut : u+markTime j.s (q+1) ≤ v)
    (done : t ≤ b) (here : Line j o y a i t q) :
    family j.fields (ray j.s y true) o (startRim j.s a) i q v t := by
  have paid : beginRim j.s a ≤ v := warm.trans (le_self_add.trans cut)
  refine (w.priorOrGift (j.protocol (Sprout.funds j)) j.clearClock (here.distance.1.trans (limit.trans (by decide : 44 ≤ 75))) paid done here).resolve_right ?_
  rintro ⟨z,late,reach,older,notYet⟩
  have now : u+markTime j.s q ≤ z :=
    le_of_add_le_add_right ((le_self_add.trans ((markStep j.s u q).trans cut)).trans reach.le)
  have width := older.distance.1
  have ready := (add_le_add_right (markMono j.s (show q-(i+1)+1 ≤ q by omega)) u).trans now
  exact Bool.false_ne_true (notYet.symm.trans
    (duelMarked w span clear hot limit warm (late.le.trans done) older
      (show i+1+(q-(i+1)) = q by omega) ready))

/-- Absence of this hot class after the grant deadline propagates one
coordinate per marked Die budget toward the center.
Exposure follows from absence on the outward side alone. -/
theorem duelRecedes (clear : Free j o y a b u v₀ q) (hot : Separated j o y a b v₀ q) (limit : q ≤ 44)
    (warm : beginRim j.s a ≤ u) (cut : u+markTime j.s (q+1) ≤ v)
    (miss : ¬Line j o y a 0 v q)
    (late : v+killTime j.s i ≤ t) (done : t ≤ b) :
    ¬Line j o y a i t q := by
  have uv := (le_self_add.trans cut : u ≤ v)
  induction i generalizing t with
  | zero =>
    intro h
    have g := duelSettled w span clear hot limit warm cut done h
    exact miss (g v ⟨le_rfl,le_self_add.trans late⟩)
  | succ i ih =>
    intro h
    have pos := h.distance.1
    have g := duelSettled w span clear hot limit warm cut done h
    rw [killStep] at late
    have sub : v ≤ v+killTime j.s i := le_self_add
    apply (w.service j.writes j.clearClock (pos.trans (limit.trans (by decide : 44 ≤ 75))) ((warm.trans uv).trans sub) done
      (q:=q) (fun z k => g z ⟨sub.trans k.1,k.2⟩)).dies _ _ late
    · intro z h
      have time : u+markTime j.s (q-(i+1)+1) ≤ z :=
        (add_le_add_right (markMono j.s (by omega : q-(i+1)+1 ≤ q+1)) _).trans
          (cut.trans (sub.trans h.1))
      exact duelMarked w span clear hot limit warm (h.2.trans done)
        (g z ⟨sub.trans h.1,h.2⟩) (by omega : i+1+(q-(i+1)) = q) time
    intro z k
    have zz := sub.trans k.1
    have seen := duelLeast w span clear hot limit warm
      ⟨uv.trans zz,k.2.trans done⟩ (g z ⟨zz,k.2⟩)
    exact seen.resolve_right (fun l => ih k.1 (k.2.trans done) l.1)

theorem single : Rec j o y a b := by
  intro u v warm late q cap high gone i t date done
  have cut := (add_le_add_right (markMono j.s (by omega : q+1 ≤ 45)) _).trans late
  refine duelRecedes w span gone high cap warm cut ?_ date done
  intro seen
  have vt := le_self_add.trans (date.trans done)
  have bad := separatedLower w span high cap seen vt
  simp [anomaly] at bad

omit span in
theorem actual
    (one : i ≤ 1) (two : m ≤ 1)
    (early : a+6600000000*j.s.high ≤ t) (done : t ≤ b)
    (early' : a+6600000000*j.s.high ≤ h) (done' : h ≤ b)
    (here : belonging j.A o ((ray j.s y true).place i) t)
    (there : belonging j.A o ((ray j.s y true).place m) h) :
    depth j y i t ≤ depth j y m h + 270000000000000 :=
  agreement w (single w w.span) one two early done early' done' here there

end DuelStrip
end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
