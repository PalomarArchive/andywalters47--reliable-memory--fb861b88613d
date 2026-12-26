module

public import Short22.Result
public import Bind22.EndBind
public import Bind22.RimSolo
public import Short22.AgeOwnA
public import Middle22.Span
public import Anchor22.DeepAnchor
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

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {r : Rims j.s} {i k : ℕ} {v a b t w X T : Time}

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Both innermost exterior pitches held, thus so did all those behind. -/
theorem lips_hold (f : funded j.s) (cover : e.nearClear r)
    (bound : T ≤ v+60000000*j.s.high)
    (lips : ∀ n, lip (j:=j) r n → ∀ t ∈ Set.Icc a T, member j.A (Nineteen.place j.s e.y n) t) :
    e.heldFlanks r a T := by
  have stop : T ≤ e.v := bound.trans q.room.le
  let P := fun row : Config ℤ j.L.S => ∀ n, flank (j:=j) r n →
    (j.A.F (row (Nineteen.place j.s e.y n))).kind = .member
  intro k side z date
  suffices h : P (atTime j.h z) from h k side
  refine row_induction (g:=j.h) (a:=a) (b:=z) (grid p.qread j.w j.n)
    P ?_ ⟨date.1,le_rfl⟩
  intro t ht old n pos
  let y := Nineteen.place j.s e.y n
  have free := cover n pos.1 pos.2
  have start := q.holdsOutside pos.1 free
  rcases le_or_gt t (v+109*j.s.high) with early|later
  · exact start.live _ ⟨ht.1,early⟩
  by_contra lost
  obtain ⟨w,late,wt,sw,bad,alive⟩ := firstExit (x:=y)
    (P:=fun row => (j.A.F row).kind = .member)
    j.ground.regular.right j.ground.regular.finite later.le
    (start.live _ ⟨start.first,le_rfl⟩) lost
  have tT := ht.2.trans date.2
  have safe := q.tested pos.1 free (start.first.trans late.le) (wt.trans (tT.trans stop))
  obtain ⟨u,read,_⟩ := outgoing (x:=y) late safe sw
    (fun _ h => alive _ h.1 h.2)
  have ready : v+42*j.s.high ≤ u := by
    apply le_of_add_le_add_right (a:=j.s.high)
    rw [add_assoc,show 42*j.s.high+j.s.high=43*j.s.high by ring]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
      (late.le.trans read.short.le)
  have ut := read.before.trans_le wt
  have seen : e.heldFlanks r a u := fun m fl l hl => old l ⟨hl.1,hl.2.trans_lt ut⟩ m fl

  have fixed : ¬lip (j:=j) r n := fun dn => lost (lips n dn t ⟨ht.1,tT⟩)
  have uq := ut.le.trans tT
  have day : u ∈ Set.Icc a e.v := ⟨le_trans (le_self_add.trans
    (q.land.near.le.trans q.land.drySide.le)) (le_self_add.trans ready),uq.trans stop⟩
  have run := q.flank_run cover pos day seen
  have one := run.live u ⟨day.1,le_rfl⟩
  have ports (d : Bool) : endCell d (Control.cells (j.readControl y u)).center.toHead ∨
      supportsAt (Control.cells (j.readControl y u)) d := by
    by_cases inside : endCell d (j.occupant y u).toHead
    · exact Or.inl inside
    have ne : (n:ℤ) ≠ endAddr j.s d := by
      change ¬ index (j.markAt (Nineteen.place j.s e.y n) u).toHead = _ at inside
      rw [index,q.still_at f pos.1 run,Int.emod_eq_of_lt (by omega)
        (by change (n:ℤ) < j.s.Q; have := pos.1; omega)] at inside
      exact inside
    obtain ⟨l,m,eq⟩ := companion (e:=e) pos fixed ne
    exact .inr (q.flank_link f cover pos m ne eq day seen).2.2
  rcases departure (j.physical (atTime j.h u) y _ read.called) one bad with
    ⟨done,marked⟩|⟨_,_,why⟩
  · apply q.cold_rim pos.1 run (uq.trans bound)
    refine ⟨marked,?_⟩
    have cut : (stateRow j.r j.h e.y u n).age.val = j.s.U-1 := done.1
    rw [cut]
    have := pos.1
    unfold Level.U Level.stop
    omega
  rcases why with ⟨r,no,miss,_⟩|⟨_,r,g⟩
  · exact no ((ports r).resolve_left (fun h => Control.purge_member _
      (show (j.readControl y u).center.2.kind = .member from one) miss (Or.inl ⟨one,h⟩)))
  rcases ports r with endc|ok
  · exact g.2.2 (Or.inl ⟨one,endc⟩)
  exact g.2.1 ok.1

variable {s : Time}
theorem broken_lip (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (wide : r.L+1 ≤ r.R) (l : 2 ≤ r.L) (hr : r.R+2 ≤ j.s.Q)
    (lo : 21 ≤ k) (hi : k+23 ≤ j.s.Q)
    (as : a ≤ s) (early : v+23*j.s.high ≤ s) (last : s+3590*j.s.high ≤ v+60000000*j.s.high)
    (life : ∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A e.y n) s (s+3590*j.s.high))
    (pos : ∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ n < j.s.Q, (Seventeen.row j.A e.y w n).addr.val = (n:ℤ))
    (row : ∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y w m)

    (split : ∀ t ∈ Set.Icc s (s+3590*j.s.high), ¬joint j.A e.y t k) :
    ∃ m, lip (j:=j) r m ∧ ¬∀ t ∈ Set.Icc a (s+3590*j.s.high), member j.A (Nineteen.place j.s e.y m) t := by
  by_contra! no
  have held := q.lips_hold f cover last no
  have d : s+3590*j.s.high ∈ Set.Icc s (s+3590*j.s.high) := ⟨le_self_add,le_rfl⟩
  have on : k+1 < j.s.Q := by omega
  have outside : ¬(k+1 < r.L ∨ r.R ≤ k) := fun out =>
    split _ d (q.anchor_joint f cover on out ⟨as.trans d.1,last.trans q.room.le⟩ held)
  obtain ⟨t,ht,ok⟩ := q.rim_solo f init big cover wide l hr lo hi (by omega) (by omega)
    as early last held life pos row
  exact split t ht ok

theorem broken_grant (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (wide : r.L+1 ≤ r.R) (l : 2 ≤ r.L) (hr : r.R+2 ≤ j.s.Q)
    (lo : 21 ≤ k) (hi : k+23 ≤ j.s.Q)
    (as : a ≤ s) (early : v+23*j.s.high ≤ s) (last : s+3590*j.s.high ≤ v+60000000*j.s.high)
    (life : ∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A e.y n) s (s+3590*j.s.high))
    (pos : ∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ n < j.s.Q, (Seventeen.row j.A e.y w n).addr.val = (n:ℤ))
    (row : ∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y w m)

    {dir : Bool} (side : if dir then r.L ≤ 21 else j.s.Q ≤ r.R+21)
    (away : ∀ m, lip (j:=j) r m → (if dir then m=r.R else m+1=r.L) →
      ∀ t ∈ Set.Icc a (s+3590*j.s.high), member j.A (Nineteen.place j.s e.y m) t)
    (split : ∀ t ∈ Set.Icc s (s+3590*j.s.high), ¬joint j.A e.y t k) :
    let T := s+3590*j.s.high
    ∃ m u v' z, (if dir then m+1=r.L else m=r.R) ∧
      let y := Nineteen.place j.s e.y m
      Locus.Taken j.A y (v+180*j.s.high) T e.y u v' dir ∧
      belonging j.A e.y (Gap15.near j.A y dir) u ∧
      v+178*j.s.high ≤ z ∧ z < u ∧ u < z+2*j.s.high ∧
      member j.A (Gap15.near j.A y dir) z ∧ 21 < depthAt j.A (Gap15.near j.A y dir) z dir := by
  obtain ⟨m,y,off⟩ := q.broken_lip f init big cover wide l hr lo hi as early last life pos row split
  have here : if dir then m+1=r.L else m=r.R := by
    have h : ¬(if dir then m=r.R else m+1=r.L) := fun j => off (away m y j)
    rcases y.2 with left|right <;> cases dir <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,not_true]
  let T := s+3590*j.s.high
  have hereAt : T ∈ Set.Icc s T := ⟨le_self_add,le_rfl⟩
  have size := q.core.size
  have way : if dir then (m:ℤ)+22 ≤ center j.s else center j.s+22 ≤ (m:ℤ) := by
    cases dir <;> simp only [Bool.false_eq_true,ite_true,ite_false,center] at here side ⊢ <;> omega
  have order : belonging j.A e.y (Nineteen.place j.s e.y m) T := by
    refine ⟨?_,(life m y.1.1).live _ hereAt⟩
    change e.y+(m:ℤ)*j.s.B-(Seventeen.row j.A e.y T m).addr.val*j.s.B = e.y
    rw [pos _ hereAt m y.1.1,add_sub_cancel_right]
  obtain ⟨u,v',z,all⟩ :=
    (q.first_seat f y.1.1 (cover _ y.1.1 y.1.2) way last order).resolve_left off
  exact ⟨m,u,v',z,here,all⟩
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {r : Rims j.s} {i k : ℕ} {v a b s t w X T : Time}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

set_option maxHeartbeats 1800000 in
theorem trim_bind (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (law : SeatWrites j) (edge : BoundWish j)
    (clear : e.nearClear r) (long : r.L + 23 ≤ r.R) (short : r.R ≤ r.L + 42)
    (ends : (r.L = 0 ∧ r.R+22 ≤ j.s.Q ∧ ∀ n, n+22 ≤ r.R → ¬ e.scar n) ∨
      (r.R = j.s.Q ∧ 22 ≤ r.L ∧ ∀ n, r.L+21 ≤ n → n < j.s.Q → ¬ e.scar n))
    (lo : 21 ≤ k) (hi : k+23 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (as : a ≤ s) (early : v+23*j.s.high ≤ s) (last : s+3590*j.s.high ≤ v+60000000*j.s.high)
    (seen : e.heldFlanks r a (s+3590*j.s.high))
    (life : ∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A e.y n) s (s+3590*j.s.high))
    (pos : ∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ n < j.s.Q, (Seventeen.row j.A e.y w n).addr.val = (n:ℤ))
    (row : ∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y w m)
    (split : ∀ t ∈ Set.Icc s (s+3590*j.s.high), ¬joint j.A e.y t k) : False := by
  have inside := r.inside
  have goal : s+3590*j.s.high ∈ Set.Icc s (s+3590*j.s.high) := ⟨le_self_add,le_rfl⟩
  rcases ends with ⟨left,room,out⟩ | ⟨right,room,out⟩
  · let w : Rims j.s := ⟨r.R-21,r.R,by omega,inside,by unfold delta; omega,
        fun _ _ => by unfold delta; omega⟩
    have cv : e.nearClear w := by
      intro n on gap
      change n < r.R-21 ∨ r.R ≤ n at gap
      rcases gap with l|g
      · exact out n (by omega)
      · exact clear n on (.inr g)
    have hold := seen r.R ⟨by omega,.inr le_rfl⟩
    obtain ⟨m,u,t,z,hm,take,parent,_⟩ :=
      q.broken_grant (dir:=true) f init big cv (by change r.R-21+1 ≤ r.R; omega)
        (by change 2 ≤ r.R-21; omega) (by change r.R+2 ≤ j.s.Q; omega) lo hi as early last
        life pos row (by change r.R-21 ≤ 21; omega)
        (by intro h _ eq; change h = r.R at eq; subst h; exact hold) split
    change m+1=r.R-21 at hm
    let K (x : ℕ) := m+x
    have ties := q.end_bind (n:=21) (dir:=true) f law edge K (by decide) (by decide)
      (by intro x hx; dsimp [K]; omega)
      (by intro x hx; simp only [K,sign,ite_true]; omega)
      (by change m+0 ≤ 21; omega) last take parent
      (by rw [show K (21+1) = r.R by dsimp [K]; omega]; exact hold)
    have tie := ties (k-m) (by omega)
    change e.tied (m+(k-m)) _ at tie
    rw [show m+(k-m)=k by omega] at tie
    exact split _ goal tie.2.2
  · let w : Rims j.s := ⟨r.L,r.L+21,by omega,by omega,by unfold delta; omega,
        fun _ _ => by unfold delta; omega⟩
    have cv : e.nearClear w := by
      intro n on gap
      change n < r.L ∨ r.L+21 ≤ n at gap
      rcases gap with l|g
      · exact clear n on (.inl l)
      · exact out n g on
    have hold := seen (r.L-1) ⟨by omega,.inl (by omega)⟩
    obtain ⟨m,u,t,z,hm,take,parent,_⟩ :=
      q.broken_grant (dir:=false) f init big cv (by change r.L+1 ≤ r.L+21; omega)
        (by change 2 ≤ r.L; omega) (by change r.L+21+2 ≤ j.s.Q; omega) lo hi as early last
        life pos row (by change j.s.Q ≤ r.L+21+21; omega)
        (by intro h _ eq; change h+1 = r.L at eq; rw [show h = r.L-1 by omega]; exact hold) split
    change m=r.L+21 at hm
    let K (x : ℕ) := m-x
    have ties := q.end_bind (n:=21) (dir:=false) f law edge K (by decide) (by decide)
      (by intro x hx; dsimp [K]; omega)
      (by intro x hx; simp only [K,sign,Bool.false_eq_true,ite_false]; omega)
      (by change j.s.Q ≤ m-0+22; omega) last take parent
      (by rw [show K (21+1) = r.L-1 by dsimp [K]; omega]; exact hold)
    have tie := ties (m-1-k) (by omega)
    change e.tied (m-(m-1-k+1)) _ at tie
    rw [show m-(m-1-k+1)=k by omega] at tie
    exact split _ goal tie.2.2

end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
