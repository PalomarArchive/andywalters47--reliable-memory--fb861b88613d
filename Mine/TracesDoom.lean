module

public import Mine.TracesTally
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

/-! A forged member: one under an order to retire at an age above U-2Q. No call raises that order at such an
age, and at age 0 the order is dropped, so it is as old as the constant stretch it is seen in. It puts a lip
at age 21 or less, which a dark full row with its lone seam does not allow for 3590 dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {i k m n : ℕ} {a b c s t u v w z : Time}
  {r : Rims j.s}

/-- Ages one step apart on the circle. -/
theorem near_age {s : Level} {x y : Age s} (h : |offset x y| ≤ 1) :
    y.val = x.val ∨ y.val = x.val+1 ∨ x.val = y.val+1 ∨ (x.val+1 = s.U ∧ y.val = 0) ∨
      (x.val = 0 ∧ y.val+1 = s.U) := by
  have hx := x.isLt
  have hy := y.isLt
  have big := long_age s
  have eq : ((x.val:ℤ)+offset x y : ZMod s.U) = ((y.val:ℤ) : ZMod s.U) := by
    unfold Fourteen.offset Eight.amod
    simp
  have eq' : (((x.val:ℤ)+offset x y : ℤ) : ZMod s.U) = ((y.val:ℤ) : ZMod s.U) := by
    push_cast at eq ⊢
    exact eq
  obtain ⟨c,hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq'
  rw [abs_le] at h
  have c₁ : c < 2 := by
    by_contra! no
    nlinarith
  have c₂ : -2 < c := by
    by_contra! no
    nlinarith
  have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases this with rfl|rfl|rfl <;> omega

/-- The same with the clocks read in the present window. -/
theorem near_on {s : Level} {x y : Age s} (h : |offset x y| ≤ 1) :
    y.on = x.on ∨ y.on = x.on+1 ∨ x.on = y.on+1 ∨ (x.on+1 = s.U ∧ y.on = 0) ∨
      (x.on = 0 ∧ y.on+1 = s.U) :=
  near_age (x:=x.shown) (y:=y.shown) (by rwa [shown_offset])

open Control in
/-- One call back: a forged survivor was under the same order, at age U-2Q or more. -/
theorem doom_back {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (m : i.center.2.kind = .member) (m' : z.kind = .member) (doom : z.core.val.doomed = true)
    (high : j.s.U-2*j.s.Q < z.core.val.age.val) :
    (Control.cells i).center.doomed = true ∧
      j.s.U-2*j.s.Q ≤ (Control.cells i).center.age.val := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  have near₀ := near_age (j.unit_on f m m')
  change z.core.val.age.val = (Control.cells i).center.age.val ∨
    z.core.val.age.val = (Control.cells i).center.age.val+1 ∨
    (Control.cells i).center.age.val = z.core.val.age.val+1 ∨
    ((Control.cells i).center.age.val+1 = j.s.U ∧ z.core.val.age.val = 0) ∨
    ((Control.cells i).center.age.val = 0 ∧ z.core.val.age.val+1 = j.s.U) at near₀
  have st := stages j.s
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at eq
    have dd : z.core.val.doomed =
        if Control.decision i then i.center.2.result.doomed else Control.headDoom i :=
      congrArg Head.doomed eq
    by_cases zero : (Control.cells i).center.age.val = 0
    · exfalso
      have no : ¬Control.decision i := fun h => by
        have := h.1
        omega
      rw [ite_eq_right no,Control.headDoom_zero i m zero] at dd
      exact Bool.noConfusion (dd.symm.trans doom)
    have old : j.s.U-2*j.s.Q ≤ (Control.cells i).center.age.val := by omega
    have no : ¬Control.decision i := fun h => by
      have := h.1
      omega
    rw [ite_eq_right no] at dd
    exact ⟨(Control.end_retained i (by omega)).symm.trans (Control.headDoom_true i (dd.symm.trans doom)),old⟩
  rw [e] at eq
  have : z.core.val.age.val = 0 := congrArg (fun h => h.age.val) eq
  omega

/-- A member forged at t was forged all the time, if it was never at age U-2Q exactly. -/
theorem doom_run (run : MemberRun j.A y a t)
    (off : ∀ w ∈ Set.Icc a t, (j.A.F (j.h y w)).age.val ≠ j.s.U-2*j.s.Q)
    (doom : (j.A.F (j.h y t)).doomed = true) (high : j.s.U-2*j.s.Q < (j.A.F (j.h y t)).age.val) :
    (j.A.F (j.h y a)).doomed = true ∧ j.s.U-2*j.s.Q < (j.A.F (j.h y a)).age.val := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have all : ∀ c ≤ g.n, (j.A.F (j.h y (g.date (g.n-c)))).doomed = true ∧
      j.s.U-2*j.s.Q < (j.A.F (j.h y (g.date (g.n-c)))).age.val := by
    intro c
    induction c with
    | zero => intro _; rw [Nat.sub_zero,g.last]; exact ⟨doom,high⟩
    | succ c ih =>
      intro hc
      have prev := ih (by omega)
      obtain ⟨i,hi⟩ : ∃ i, g.n-(c+1) = i := ⟨_,rfl⟩
      have hs : g.n-c = i+1 := by omega
      rw [hs] at prev
      rw [hi]
      have ki : i < g.n := by omega
      by_cases change : j.h y (g.date (i+1)) = j.h y (g.date i)
      · rwa [change] at prev
      obtain ⟨w,called,eq⟩ := PairGrid.active (A:=j.A) g run ki change
      have di : g.date i ∈ Set.Icc a t := ⟨(g.point ki.le).1,(g.point ki.le).2.1⟩
      have came := run.live _ di
      unfold member at came
      rw [←eq] at came
      have back := doom_back (j.physical (atTime j.h w) y _ called.called) came
        (run.live _ ⟨(g.point ki).1,(g.point ki).2.1⟩) prev.1 prev.2
      change (j.A.F (j.A.h y w)).doomed = true ∧ j.s.U-2*j.s.Q ≤ (j.A.F (j.A.h y w)).age.val at back
      rw [eq] at back
      exact ⟨back.1,lt_of_le_of_ne back.2 (off _ di).symm⟩
  have := all g.n le_rfl
  rwa [Nat.sub_self,g.first] at this

/-- Along links from age U-2Q the ages stay near U-2Q. -/
theorem clock_mid {f : ℕ → Cell j.s} {dir : Bool} (size : 1000 ≤ j.s.Q) (few : n ≤ 21)
    (links : ∀ i < n, siblings (f i) (f (i+1)) dir) (mid : (f 0).age.val = j.s.U-2*j.s.Q) :
    (f n).age.val ≤ j.s.U-2*j.s.Q+n ∧ j.s.U-2*j.s.Q ≤ (f n).age.val+n := by
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  induction n with
  | zero => exact ⟨mid.le,mid.ge⟩
  | succ n ih =>
    have near₀ := (links n (by omega)).2.2.1
    have before := ih (by omega) (fun i hi => links i (by omega))
    have cells : common (f n) (f (n+1)) ∨ straddle (f n) (f (n+1)) :=
      near₀.elim (fun h => .inl h.1) (fun h => .inr h.crossing)
    rcases cells with same|⟨_,c⟩|⟨_,c⟩
    · rcases same with ⟨_,l⟩|⟨_,l⟩ <;> (have := l.1; have := l.2; omega)
    · have := c.1; have := c.2
      omega
    have := c.1; have := c.2
    omega

namespace Support
/-- No band member is at age U-2Q, next to an outside that is younger than U-4Q. -/
theorem Fixed.off_mid (h : Fixed j x r a b) (f : funded j.s) (size : 1000 ≤ j.s.Q) (left : 45 ≤ r.L)
    (right : r.R+45 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
    (still : Gacs.Paper.Frontier.Shift.back = 0) (early : a+390*j.s.high ≤ w) (wb : w ≤ b)
    (young : ∀ m < j.s.Q, (m < r.L ∨ r.R ≤ m) →
      (j.A.F (j.A.h (Seventeen.baseAt j.A x m) w)).age.on+4*j.s.Q < j.s.U)
    (live : member j.A (Seventeen.baseAt j.A x k) w) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A x k) w)).age.val ≠ j.s.U-2*j.s.Q := by
  simp only [on_still still] at young
  intro bad
  obtain ⟨dir,n,hn,out,on,links⟩ := h.reach f left right lk kr early wb live
  have start : walk dir k 0 = k := by cases dir <;> simp [walk]
  have go := clock_mid (j:=j) (dir:=dir) (n:=n)
    (f:=fun i => j.occupant (Seventeen.baseAt j.A x (walk dir k i)) w) size hn
    (fun i hi => by
      have := links i hi
      unfold contact at this
      rw [walk_near dir (by omega)] at this
      exact this)
    (by rw [start]; exact bad)
  have cap := young _ on out
  change (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k n)) w)).age.val ≤ _ ∧
    _ ≤ (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k n)) w)).age.val+n at go
  omega

/-- A band member above age U-2Q puts one of the two lips at age 21 or less. -/
theorem Fixed.old_lip (h : Fixed j x r a b) (f : funded j.s) (size : 1000 ≤ j.s.Q) (left : 45 ≤ r.L)
    (right : r.R+45 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
    (still : Gacs.Paper.Frontier.Shift.back = 0) (early : a+390*j.s.high ≤ w) (wb : w ≤ b)
    (young : ∀ m < j.s.Q, (m < r.L ∨ r.R ≤ m) →
      (j.A.F (j.A.h (Seventeen.baseAt j.A x m) w)).age.on+4*j.s.Q < j.s.U)
    (live : member j.A (Seventeen.baseAt j.A x k) w)
    (old : j.s.U-2*j.s.Q < (j.A.F (j.A.h (Seventeen.baseAt j.A x k) w)).age.val) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A x (r.L-1)) w)).age.on ≤ 21 ∨
      (j.A.F (j.A.h (Seventeen.baseAt j.A x r.R) w)).age.on ≤ 21 := by
  simp only [on_still still] at young ⊢
  obtain ⟨dir,n,hn,out,on,links⟩ := h.reach f left right lk kr early wb live
  have ex : ∃ n, walk dir k n < r.L ∨ r.R ≤ walk dir k n := ⟨n,out⟩
  obtain ⟨N,hN,least⟩ : ∃ N, (walk dir k N < r.L ∨ r.R ≤ walk dir k N) ∧
      ∀ m < N, ¬(walk dir k m < r.L ∨ r.R ≤ walk dir k m) :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min ex h⟩
  have Nn : N ≤ n := by
    by_contra! lt
    exact least n lt out
  have start : walk dir k 0 = k := by cases dir <;> simp [walk]
  have pos : 1 ≤ N := by
    by_contra! no
    obtain rfl : N = 0 := by omega
    rw [start] at hN
    omega
  have lip : walk dir k N = r.L-1 ∨ walk dir k N = r.R := by
    have := least (N-1) (by omega)
    cases dir
    · simp only [walk,Bool.false_eq_true,ite_false] at this hN ⊢; omega
    simp only [walk,ite_true] at this hN ⊢; omega
  have go := clock_walk (j:=j) (dir:=dir) (n:=N)
    (f:=fun i => j.occupant (Seventeen.baseAt j.A x (walk dir k i)) w) size
    (fun i hi => by
      have := links i (by omega)
      unfold contact at this
      rw [walk_near dir (by omega)] at this
      exact this)
    (by
      rw [start]
      change j.s.U < (j.A.F (j.A.h (Seventeen.baseAt j.A x k) w)).age.val+2*j.s.Q
      omega)
  have inside : walk dir k N < j.s.Q := by
    rcases lip with e|e
    · rw [e]; omega
    rw [e]; omega
  have cap := young _ inside hN
  change j.s.U < (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k N)) w)).age.val+2*j.s.Q+N ∨
    (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k N)) w)).age.val ≤ N at go
  rcases lip with e|e
  · rw [e] at go cap
    left; omega
  rw [e] at go cap
  right; omega

/-- In a constant stretch no member is open on one side and marked above age U-2Q for 266 dwells. -/
theorem Fixed.no_open_mark (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b) {side : Bool}
    (mid : ∀ w ∈ Set.Icc a b, (j.A.F (j.A.h (Seventeen.baseAt j.A x k) w)).age.val ≠ j.s.U-2*j.s.Q)
    (early : a+308*j.s.high ≤ z) (zb : z ≤ b) (way : onward j.s k side)
    (cut : ¬j.contact (Seventeen.baseAt j.A x k) side z) :
    ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x k) z)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) z)).age.val) := by
  rintro ⟨doom,old⟩
  have big {s t : Time} (st : s ≤ t) : a+s*j.s.high ≤ a+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have az : a+42*j.s.high ≤ z := (big (by norm_num)).trans early
  have actor (w) := j.fields.actor (j.h (Seventeen.baseAt j.A x k) w)
  have a₀ : a ≤ a+42*j.s.high := le_self_add
  obtain ⟨i,ci,iz,no⟩ := (actualPurge j).interrupt (run.during a₀ az zb).run (by
    refine le_trans (le_of_eq ?_) early
    change a+42*j.s.high+266*j.s.high = _
    ring)
  have ib := iz.trans zb
  have back := doom_run (run.during (a₀.trans ci) iz zb)
    (fun w hw => mid w ⟨(a₀.trans ci).trans hw.1,hw.2.trans zb⟩)
    ((congrArg (fun c => c.doomed) (actor z)).symm.trans doom)
    (by rw [←congrArg (fun c => c.age.val) (actor z)]; exact old)
  have di : i ∈ Set.Icc a b := ⟨a₀.trans ci,ib⟩
  have m : (atCell j.A ⟨Seventeen.baseAt j.A x k,i⟩).kind = .member := run.live i di
  have live : (atCell j.A ⟨Seventeen.baseAt j.A x k,i⟩).kind.live := by rw [m]; trivial
  refine no ⟨side,⟨live,fun g => ?_,?_⟩,.inr (.inr back)⟩
  · exact cut (h.keep f on way run ((big (by norm_num)).trans ci) iz zb (paired_sibling g.1))
  intro g
  change protectedNow (atCell j.A ⟨Seventeen.baseAt j.A x k,i⟩) side at g
  rcases g with ⟨_,tip'⟩|⟨ext,_⟩|⟨⟨n,g⟩,_⟩|⟨g,_⟩
  · exact h.inner side on di m (by cases side <;> simpa [onward] using way) tip'
  · simp [m,Kind.extension] at ext
  · exact Kind.noConfusion (m.symm.trans g)
  exact Kind.noConfusion (m.symm.trans g)
end Support

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- Two dwells of a full joined row light the strike. -/
theorem Urgent.lit_at (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (_ : 0 < r.L) (_ : r.R < j.s.Q)
    (lo : v+200*j.s.high ≤ s) (hi : s+2*j.s.high ≤ v+60000000*j.s.high) (as : a ≤ s)
    (seen : e.planted r a (s+2*j.s.high))
    (row : ∀ t ∈ Set.Icc s (s+2*j.s.high), addressed j.A e.y t) : e.lit v := by
  refine ⟨s,lo,hi,?_,
    .inl (q.framed (T:=s+2*j.s.high) r (fun k on o => (cover k on o).2.1)
      (fun k on o w h => (seen k ⟨on,o⟩ w h).1) le_self_add)⟩
  intro t h
  have date : t ∈ Set.Icc s (s+2*j.s.high) := ⟨h.1,h.2.le⟩
  have bt := (q.land.drySide.le.trans le_self_add).trans (lo.trans h.1)
  refine q.land.one_period f q.core q.room ⟨bt,date.2.trans hi⟩ (row t date) ?_
  intro k on out _
  have ext : flank (j:=j) r k := by
    unfold outer at out
    exact ⟨on,by omega⟩
  have young := q.age_through_budget cover ext ⟨as.trans h.1,date.2.trans (hi.trans q.room.le)⟩
    (date.2.trans hi) (fun n g z d => seen n g z ⟨d.1,d.2.trans date.2⟩)
  have := q.core.size
  omega

/-- A full constant stretch of a dark strike has one open pair; every other pair is joined. -/
theorem Urgent.lone_seam (q : e.Urgent i v a b) (f : funded j.s) (lane : e.Lane r)
    (l : 46 ≤ r.L) (hr : r.R+46 ≤ j.s.Q) (h : Support.Fixed j e.y r c g) (start : dawn j v ≤ c)
    (last : g ≤ v+60000000*j.s.high) (seen : e.planted r a g)
    (full : ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) c)
    (cs : c+349*j.s.high ≤ s) (st : s ≤ t) (tg : t+2*j.s.high ≤ g) (dark : ¬e.lit v) :
    ∃ k, r.L ≤ k+1 ∧ k < r.R ∧ Lone j e.y k s t := by
  have l₀ : 0 < r.L := by omega
  have h₀ : r.R < j.s.Q := by omega
  have ct : c ≤ t := (le_self_add.trans cs).trans st
  have tg' : t ≤ g := le_self_add.trans tg
  have vc : v+200*j.s.high ≤ c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start
  have ac : a ≤ c := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans start)))
  obtain ⟨D,hD⟩ := exists_add_of_le ((dawn_late j v).trans start)
  have pu : purged j.A (v+45490*j.s.high+D) = c := by
    rw [hD]; change v+45490*j.s.high+D+5700*j.s.high = _; ring
  have row : e.occupied c g := fun k on => h.run on ⟨le_rfl,h.order⟩ (full k on)
  have placed (t) (ht : t ∈ Set.Icc c g) (m) (hm : m < j.s.Q) :
      (Seventeen.row j.A e.y t m).kind = .member ∧
        (Seventeen.row j.A e.y t m).addr.val = (m:ℤ) := by
    have live := (row m hm).live t ht
    exact ⟨live,h.stay.aligned m hm t ht.1 ht.2 live⟩
  have flanks (m) (hm : m+1 < j.s.Q) (o : m+1 < r.L ∨ r.R ≤ m) (w) (hw : w ∈ Set.Icc c g) :
      joint j.A e.y w m :=
    q.ridge_joint f lane.cover hm o ⟨ac.trans hw.1,hw.2.trans (last.trans q.room.le)⟩
      (fun n o w' y => seen n o w' ⟨y.1,y.2.trans hw.2⟩)
  obtain ⟨z,hz,k,on,cut⟩ : ∃ z ∈ Set.Icc t (t+2*j.s.high), ∃ k, k+1 < j.s.Q ∧
      ¬joint j.A e.y z k := by
    by_contra! all
    refine dark (q.lit_at f lane.cover l₀ h₀ (vc.trans ct) (tg.trans last) (ac.trans ct)
      (fun n o w y => seen n o w ⟨y.1,y.2.trans tg⟩) fun z hz => ?_)
    have date : z ∈ Set.Icc c g := ⟨ct.trans hz.1,hz.2.trans tg⟩
    refine ⟨⟨⟨fun m hm => by simp [(placed z date m hm).1,Kind.live],fun m hm => all z hz m hm⟩,
      fun m hm => ?_⟩,placed z date⟩
    rw [Twelve.index,(placed z date m hm).2,Int.emod_eq_of_lt (by omega) (by omega)]
  have zg : z ≤ g := hz.2.trans tg
  have cz : c ≤ z := ct.trans hz.1
  have kl : r.L ≤ k+1 := by
    by_contra! o
    exact cut (flanks k on (.inl o) z ⟨cz,zg⟩)
  have kr : k < r.R := by
    by_contra! o
    exact cut (flanks k on (.inr o) z ⟨cz,zg⟩)
  have apart (w) (lo : c+41*j.s.high ≤ w) (hi : w ≤ z) : ¬joint j.A e.y w k :=
    fun meet => cut (row.lock f on lo hi zg meet)
  have early : c+41*j.s.high ≤ c+349*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have cg : c+349*j.s.high ≤ g := cs.trans (st.trans tg')
  have all (w) (hw : w ∈ Set.Icc s t) (m) (hm : m+1 < j.s.Q) (ne : m ≠ k) : joint j.A e.y w m := by
    have cw : c ≤ w := (le_self_add.trans cs).trans hw.1
    by_cases o : m+1 < r.L ∨ r.R ≤ m
    · exact flanks m hm o w ⟨cw,hw.2.trans tg'⟩
    have solo := RecoveryWindow.occupied.single_early (e:=e) (r:=r) (u:=v+45490*j.s.high+D) (z:=g)
      (k:=k) (n:=m) (by rw [pu]; exact row) f l₀ h₀ (by rw [pu]; exact h.safe) (by rw [pu]; exact h.stay)
      (by rw [pu]; exact cg) kl kr
      (fun w hw => by
        rw [pu] at hw
        exact apart w hw.1 (hw.2.trans (cs.trans (st.trans hz.1)))) (by omega) (by omega) ne
    rw [pu] at solo
    exact solo w ⟨cs.trans hw.1,hw.2.trans tg'⟩
  refine ⟨k,kl,kr,by omega,by omega,
    fun m hm => (row m hm).during (le_self_add.trans cs) st tg',
    fun w hw m hm => (placed w ⟨(le_self_add.trans cs).trans hw.1,hw.2.trans tg'⟩ m hm).2,all,
    fun w hw => apart w (early.trans (cs.trans hw.1)) (hw.2.trans hz.1),fun w hw => ?_⟩
  exact q.seam_hue lane.cover seen l₀ h₀ on
    ⟨ac.trans ((le_self_add.trans cs).trans hw.1),hw.2.trans tg'⟩ (last.trans q.room.le) (all w hw)

/-- `dry` for a dark strike: there is no full constant stretch of 4000 dwells at all. It would have one open pair, and
with the rim bound the two sides of that pair would meet. -/
theorem Urgent.settled_dry (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (l : 130 ≤ r.L) (hr : r.R+130 ≤ j.s.Q)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) (dark : ¬e.lit v) :
    e.settledDry r (dawn j v) t := by
  intro c g dc gt long h full z hz k _ _ _
  have seen' : e.planted r a g := fun n o w y => seen n o w ⟨y.1,y.2.trans gt⟩
  have last' := gt.trans last
  have ac : a ≤ c := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans dc)))
  have c₀ : c ≤ c+390*j.s.high := le_self_add
  have cg : c+390*j.s.high ≤ g := hz.1.trans hz.2
  have far {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have e₁ : c+390*j.s.high+3590*j.s.high = c+3980*j.s.high := by ring
  have e₂ : c+390*j.s.high+3076*j.s.high = c+3466*j.s.high := by ring
  have end₁ : c+390*j.s.high+3590*j.s.high ≤ g := by rw [e₁]; exact (far (by norm_num)).trans long
  obtain ⟨n,nl,nr,lone⟩ := q.lone_seam f lane (by omega) (by omega) h dc last' seen' full
    (s:=c+390*j.s.high) (t:=c+390*j.s.high+3590*j.s.high) (far (by norm_num)) le_self_add (by
      rw [e₁,add_assoc,←add_mul]
      exact (far (by norm_num)).trans long) dark
  have late := q.late_start f init big
  have gap (w) (hw : w ∈ Set.Icc c g) :=
    q.gap_of rim_bound f lane.cover (by omega) l hr late nl nr (hw.2.trans last')
      (fun n o z y => seen' n o z ⟨y.1,y.2.trans hw.2⟩)
      ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (dc.trans hw.1))
  have seen₁ : e.planted r a (c+390*j.s.high+3590*j.s.high) := fun n o z y => seen' n o z ⟨y.1,y.2.trans end₁⟩
  have gap₁ := gap (c+390*j.s.high+3076*j.s.high)
    ⟨c₀.trans le_self_add,by rw [e₂]; exact (far (by norm_num)).trans long⟩
  by_cases lip : (Chain.plate j e.y (c+390*j.s.high) (r.L-1)).age.on ≤ 28 ∨ (Chain.plate j e.y (c+390*j.s.high) r.R).age.on ≤ 28
  · exact q.no_young_lip lane.cover l hr nl nr lone (ac.trans c₀) (end₁.trans last') seen₁ lip (gap _ ⟨c₀,cg⟩) gap₁
  push Not at lip
  exact q.no_long_clock lane.cover l hr nl nr lone (ac.trans c₀) (end₁.trans last') seen₁
    ⟨q.long_young_of_lips lane.cover (by omega) (by omega) nl nr lone (ac.trans c₀) (end₁.trans last') seen₁ lip.1 lip.2,
      gap₁⟩
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- What is left: a lane with a standing outside whose losses are all tied to original members. -/
def TiedInput : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬e.lit v →
        ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧ e.planted r' a (lastDate j v) ∧ e.Tied r' v

theorem tide_of_tied (h : TiedInput) : TideInput := by
  intro g j init e req i v a b r rem tip dark
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have paid := Stage.paid (Assembly.receiver.room g) j
  obtain ⟨r',shape,l,hr,out,tied⟩ := h g j init e req rem tip dark
  have dl : dusk j v ≤ lastDate j v := (dusk_last j v) ▸ le_self_add
  exact ⟨r',shape,l,hr,out,rem.toUrgent.settled_dry paid init large shape l hr
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    (fun k o z y => out k o z ⟨y.1,y.2.trans dl⟩) dark,tied⟩

theorem actual_of_tied (work : TiedInput) (three : NearTipL) : actualOn ‹_› :=
  actual_of_tide (tide_of_tied work) three
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.settled_dry
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_tied
