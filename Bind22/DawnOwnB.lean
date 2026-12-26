module

public import Bind22.DawnOwnA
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

/-! A stretch of own pitches of the row whose neighbouring pairs are tied over two dwells, and whose two ends stand
or are ends of the row, keeps all its ties. An own member off the centre of the row is under no order to retire. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n lo hi : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- An own member off the centre of the row is under no order to retire. -/
theorem own_calm (own : e.Own_w k t) (ne : ¬Control.midway j.s (k:ℤ)) : ¬e.centreOrder k t := by
  intro order
  have site := order.near
  have ad := own_addr own
  change (j.fields.repair (j.A.h (Seventeen.baseAt j.A e.y k) t)).toCell.addr.val = _ at ad
  apply ne
  rw [← ad]
  exact site

/-- Along the ties of a stretch all its members are own when one is. -/
theorem own_spread (hiQ : hi < j.s.Q) (ties : ∀ k, lo ≤ k → k < hi → e.tied k z) (ml : lo ≤ m) (mh : m ≤ hi)
    (own : e.Own_w m z) : ∀ k, lo ≤ k → k ≤ hi → e.Own_w k z := by
  have down : ∀ d k, k+d = m → lo ≤ k → e.Own_w k z := by
    intro d
    induction d with
    | zero =>
      intro k h _
      obtain rfl : k = m := h
      exact own
    | succ d ih =>
      intro k h kl
      exact own_down (ties k kl (by omega)) (ih (k+1) (by omega) (by omega))
  have up : ∀ d, m+d ≤ hi → e.Own_w (m+d) z := by
    intro d
    induction d with
    | zero => intro _; exact own
    | succ d ih =>
      intro h
      exact own_up (k:=m+d) (by omega) (ties (m+d) (by omega) (by omega)) (ih (by omega))
  intro k kl kh
  rcases le_total k m with l|l
  · exact down (m-k) k (by omega) kl
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  exact up d kh

section
variable (q : e.Urgent i v c b) (f : funded j.s)
include q f

/-- A stretch lo..hi of the row with an own pitch, tied throughout over its first two dwells, whose ends stand or are
ends of the row, and which misses the centre, keeps all its ties. -/
theorem Urgent.row_holds (lh : lo < hi) (hiQ : hi < j.s.Q) (ls : v+23*j.s.high ≤ s)
    (hE : E ≤ v+60000000*j.s.high)
    (endL : lo = 0 ∨ ∀ y ∈ Set.Icc s E, member j.A (Seventeen.baseAt j.A e.y lo) y)
    (endR : hi+1 = j.s.Q ∨ ∀ y ∈ Set.Icc s E, member j.A (Seventeen.baseAt j.A e.y hi) y)
    (own : ∃ m, lo ≤ m ∧ m ≤ hi ∧ e.Own_w m s)
    (start : ∀ t ∈ Set.Icc s E, t ≤ s+2*j.s.high → ∀ k, lo ≤ k → k < hi → e.tied k t)
    (calm : ∀ k, lo ≤ k → k ≤ hi → ¬Control.midway j.s (k:ℤ)) :
    ∀ t ∈ Set.Icc s E, ∀ k, lo ≤ k → k < hi → e.tied k t := by
  let P (w : Config ℤ (SelfOrg.layer p.orbit j.n).S) : Prop := ∀ k, lo ≤ k → k < hi →
    (j.A.F (w (Seventeen.baseAt j.A e.y k))).kind = .member ∧
    (j.A.F (w (Seventeen.baseAt j.A e.y (k+1)))).kind = .member ∧
    siblings (j.A.F (w (Seventeen.baseAt j.A e.y k))).toCell
      (j.A.F (w (Gap15.near j.A (Seventeen.baseAt j.A e.y k) true))).toCell true
  have conv : ∀ t, P (atTime j.h t) ↔ ∀ k, lo ≤ k → k < hi → e.tied k t := fun t =>
    ⟨fun h k kl kh => ⟨(h k kl kh).1,(h k kl kh).2.1,joint_contact.mpr (h k kl kh).2.2⟩,
      fun h k kl kh => ⟨(h k kl kh).1,(h k kl kh).2.1,joint_contact.mp (h k kl kh).2.2⟩⟩
  intro t ht
  refine (conv t).mp (row_induction (g:=j.h) (grid p.qread j.w j.n) P ?_ (t:=t) ht)
  intro t ht old
  rw [conv]
  have old' : ∀ w ∈ Set.Ico s t, ∀ k, lo ≤ k → k < hi → e.tied k w := fun w hw => (conv w).mp (old w hw)
  rcases le_or_gt t (s+2*j.s.high) with early|late
  · exact start t ht early
  have st : s < t := lt_of_le_of_lt le_self_add late
  have t6 := ht.2.trans hE
  have before : ∀ k, lo ≤ k → k ≤ hi → ∀ w ∈ Set.Ico s t, member j.A (Seventeen.baseAt j.A e.y k) w := by
    intro k kl kh w hw
    rcases Nat.lt_or_ge k hi with l|l
    · exact (old' w hw k kl l).1
    have := (old' w hw (k-1) (by omega) (by omega)).2.1
    rwa [show k-1+1 = k by omega] at this
  have owns : ∀ k, lo ≤ k → k ≤ hi → e.Own_w k s := by
    obtain ⟨m,ml,mh,om⟩ := own
    exact own_spread hiQ (start s ⟨le_rfl,ht.1.trans ht.2⟩ le_self_add) ml mh om
  have now : ∀ k, lo ≤ k → k ≤ hi → member j.A (Seventeen.baseAt j.A e.y k) t := by
    intro k kl kh
    by_contra gone
    have on : k < j.s.Q := by omega
    have live := before k kl kh
    obtain ⟨w,sw,wt,swi,dead,-⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
      (P:=fun z => (j.A.F z).kind = .member) j.ground.regular.right j.ground.regular.finite st.le
      (live s ⟨le_rfl,st⟩) gone
    have wt' : w = t := by
      by_contra ne
      exact dead (live w ⟨sw.le,lt_of_le_of_ne wt ne⟩)
    rw [wt'] at swi
    obtain ⟨u,act,-⟩ := outgoing st (q.row_guard on (ls.trans st.le) t6) swi live
    have su : s ≤ u := by
      have : s+j.s.high+j.s.high < u+j.s.high := by
        calc s+j.s.high+j.s.high = s+2*j.s.high := by ring
          _ < t := late
          _ < _ := act.short
      exact le_self_add.trans (lt_of_add_lt_add_right this).le
    have u6 := act.before.le.trans t6
    have run := q.row_life on ls su u6 (fun y hy => live y ⟨hy.1,hy.2.trans_lt act.before⟩)
    have ownu : e.Own_w k u := (RecoveryWindow.own_run_w f run).mp (owns k kl kh)
    obtain ⟨-,cut|cut⟩ := q.open_tie on (ls.trans su) u6 act ownu gone (own_calm ownu (calm k kl kh))
    · rcases Nat.lt_or_ge lo k with l|l
      · exact cut.2 (old' u ⟨su,act.before⟩ (k-1) (by omega) (by omega))
      rcases endL with z|stand
      · omega
      have same : k = lo := by omega
      rw [same] at gone
      exact gone (stand t ht)
    rcases Nat.lt_or_ge k hi with l|l
    · exact cut.2 (old' u ⟨su,act.before⟩ k kl l)
    rcases endR with z|stand
    · omega
    have same : k = hi := by omega
    rw [same] at gone
    exact gone (stand t ht)
  intro k kl kh
  have all : ∀ n, lo ≤ n → n ≤ hi → ∀ w ∈ Set.Icc s t, member j.A (Seventeen.baseAt j.A e.y n) w := by
    intro n nl nh w hw
    rcases hw.2.eq_or_lt with eq|lt
    · rw [eq]; exact now n nl nh
    exact before n nl nh w ⟨hw.1,lt⟩
  have left := q.row_life (k:=k) (by omega) ls st.le t6 (all k kl kh.le)
  have right := q.row_life (k:=k+1) (by omega) ls st.le t6 (all (k+1) (by omega) kh)
  rw [←forward_site] at right
  exact ⟨now k kl kh.le,now (k+1) (by omega) kh,joint_contact.mpr
    (j.glue_at f left right late.le (fun w hw => joint_contact.mp (old' w hw k kl kh).2.2))⟩
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
