module

public import Cut22.Result
public import Gacs.Paper.S17.TicketCover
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

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {T : Time} {N : ℕ} {dir : Bool}

def seatedTo (j : Stage p d) (x : ℤ) (a t : Time) :=
  ∀ w ∈ Set.Icc a t, member j.A x w

/-- Every pair has its own sample. The contact guarantee is conditional on
continued residence as far as the requested read, even if that read was
earlier than one or both samples. The birth edge only starts at birth. -/
structure SeenBand (j : Stage p d) (x : ℕ → ℤ) (z : ℕ → Time) (dir : Bool) (N : ℕ) (T : Time) : Prop where
  size : 1 < N
  back : ∀ i < N, near j.A (x i) dir = x (i+1)
  earlier : ∀ i < N, z (i+1) ≤ z i
  birth : z 1 = z 0
  endtime : z 0 ≤ T
  head : seatedTo j (x 0) (z 0) T
  foot : seatedTo j (x N) (z N) T
  live : ∀ i, 0 < i → i < N → member j.A (x i) (z i)
  test : ∀ i, 0 < i → i < N → ∀ w, z i ≤ w+j.M.P.upper → w ≤ T → guard j.M j.A.h (x i) w true
  off : ∀ i, 0 < i → i < N → ¬Control.midway j.s (index (j.A.F (j.A.h (x i) (z i))).toHead)
  grant : 1 < j.dieLeft (x 1) (z 1)
  lock : ∀ i < N, ∀ w, w ≤ T → z (i+1) ≤ w+j.M.P.upper → (i=0 → z 0 ≤ w) →
    seatedTo j (x i) (z i) w → seatedTo j (x (i+1)) (z (i+1)) w →
    member j.A (x i) w ∧ member j.A (x (i+1)) w ∧ j.contact (x i) dir w

variable {x : ℕ → ℤ} {z : ℕ → Time} (g : SeenBand j x z dir N T)
include g

set_option maxHeartbeats 1400000 in
/-- The first loss need not be unique. Only strictly earlier reads are used. -/
theorem SeenBand.closed (f : funded j.s) :
    (∀ i ≤ N, seatedTo j (x i) (z i) T) ∧ ∀ i < N, j.contact (x i) dir T := by
  have through (m : ℕ) : ∀ i ≤ N, ∀ w ∈ Set.Icc (z i) T, ⌊w⌋₊ ≤ m → member j.A (x i) w := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i imax w hw floor
      by_cases base : i=0
      · subst i; exact g.head _ hw
      by_cases far : i=N
      · subst i; exact g.foot _ hw
      have pos : 0 < i := Nat.pos_of_ne_zero base
      have lim : i < N := lt_of_le_of_ne imax far
      by_contra no
      obtain ⟨b,lb,bw,sw,bad,alive⟩ := firstExit (x:=x i)
        (P:=fun cell => (j.A.F cell).kind = .member) j.ground.regular.right
        j.ground.regular.finite hw.1 (g.live _ pos lim) no
      have past (k) (hk : k ≤ N) (q) (l : z k ≤ q) (r : q < b) : member j.A (x k) q := by
        have lt : ⌊q⌋₊ < m := by
          obtain ⟨a,ba⟩ := switches_integer (grid p.qread j.w j.n) sw
          rw [ba] at r bw
          exact lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr r) (((Nat.le_floor_iff zero_le).mpr bw).trans floor)
        exact ih _ lt k hk q ⟨l,r.le.trans (bw.trans hw.2)⟩ le_rfl
      have bT := bw.trans hw.2
      obtain ⟨u,read,here⟩ := outgoing lb (g.test i pos lim b (lb.le.trans le_self_add) bT) sw
        (fun _ h => alive _ h.1 h.2)
      have uT := read.before.le.trans bT
      let q := max u (z i)
      have qb : q < b := max_lt read.before lb
      have run : MemberRun j.A (x i) (z i) q :=
        ⟨j.ground,le_max_right _ _,fun t ht => alive _ ht.1 (ht.2.trans_lt qb),
        fun t ht => g.test _ pos lim t (ht.1.trans le_self_add) (ht.2.trans (qb.le.trans bT))⟩
      have same := read.held q (le_max_left _ _) qb
      rcases departure (j.physical (atTime j.h u) _ _ read.called) here bad with
        ⟨done,doom⟩|⟨die,wait,why⟩
      · apply g.off i pos lim
        rw [←run.fixed (j.protocol f).table,same]
        have c : Control.midway j.s (j.A.F (j.A.h (x i) u)).addr.val := done.near here doom
        have := (stages j.s).1
        have place : 0 ≤ (j.A.F (j.A.h (x i) u)).addr.val ∧ (j.A.F (j.A.h (x i) u)).addr.val < (j.s.Q:ℤ) := by
          have c' := c
          unfold Control.midway center at c'
          constructor <;> omega
        rw [show index (j.A.F (j.A.h (x i) u)).toHead = (j.A.F (j.A.h (x i) u)).addr.val from
          Int.emod_eq_of_lt place.1 place.2]
        exact c
      have ready : i = 1 → z 0 ≤ u := by
        intro eq
        subst i
        by_contra! before
        have early : u < z 1 := before.trans_eq g.birth.symm
        have held := read.held (z 1) early.le lb
        apply (g.grant).ne'
        change Fourteen.left (j.cell (j.A.h _ _)).2.death = 1
        rw [held]
        exact final_bill die wait
      have due : z i ≤ u+j.M.P.upper := (lb.trans read.short).le
      have now (k) (h : k ≤ N) : seatedTo j (x k) (z k) u :=
        fun w hw => past _ h _ hw.1 (hw.2.trans_lt read.before)
      have links (r : Bool) : member j.A (near j.A (x i) r) u ∧ j.contact (x i) r u := by
        by_cases yes : r = dir
        · subst r
          have h := g.lock i lim u uT ((g.earlier i lim).trans due) (fun h => (base h).elim)
            (now _ imax) (now _ lim)
          exact ⟨by rw [g.back i lim]; exact h.2.1,h.2.2⟩
        have rne : r = !dir := by cases r <;> cases dir <;> simp_all only [Bool.not_false,Bool.not_true,not_true]
        rw [rne]
        have back : near j.A (x (i-1)) dir = x i := by
          rw [g.back _ (by omega),Nat.sub_add_cancel pos]
        have h := g.lock (i-1) (by omega) u uT (by rwa [Nat.sub_add_cancel pos]) (fun hh => ready (by omega))
          (now _ (by omega)) (now _ (by omega))
        rw [←back,opposite_pitch,opposite_contact]
        exact ⟨h.1,h.2.2⟩
      have support (r : Bool) : supportsAt (Control.cells (j.readControl (x i) u)) r := by
        obtain ⟨other,meet⟩ := links r
        have h := j.contact_on meet.2.2.2.1 here other (g.test i pos lim u due uT)
        have side : (j.readControl (x i) u).side r = j.cell (j.h (near j.A (x i) r) u) := h.2
        refine ⟨⟨h.1,?_⟩,fun _ => ?_⟩
        · change siblings _ ((Control.actor ((j.readControl (x i) u).side r)).toCell) r
          rw [side]
          exact meet
        change ((j.readControl (x i) u).side r).2.kind = _
        rw [side]
        exact other
      rcases why with ⟨r,unlinked,_⟩|⟨_,r,dead⟩
      · exact unlinked (support r)
      exact dead.2.1 (support r).1
  have lived (i) (hi : i ≤ N) : seatedTo j (x i) (z i) T :=
    fun w hw => through _ i hi w hw le_rfl
  have end₀ (i) (hi : i ≤ N) : z i ≤ T := by
    induction i with
    | zero => exact g.endtime
    | succ i ih => exact (g.earlier i hi).trans (ih (by omega))
  exact ⟨lived,fun i hi => (g.lock i hi T le_rfl ((end₀ _ hi).trans le_self_add)
    (fun _ => g.endtime) (lived _ hi.le) (lived _ hi)).2.2⟩
end
end Gacs.Paper.Frontier.Stage
