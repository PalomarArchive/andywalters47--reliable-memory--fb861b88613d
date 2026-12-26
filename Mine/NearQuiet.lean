module

public import Mine.NearClock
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

/-! The end cell of the row never takes a mark from outside. Its outer neighbour could only be its sibling as
an arm of the same colony, and a cell that is not a member writes no mark. -/

@[expose] public section

namespace Gacs.Paper.Control
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven Twelve Thirteen Fourteen Seventeen Fifteen
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Ten.Input (S s)} {z : D s}

/-- An edit that installs an arm installs it without a mark. -/
def plain (e : Edit s) : Prop :=
  e.core.val.kind.live → e.core.val.kind ≠ .member → e.core.val.kind ≠ .germ → e.core.val.frozen.val = 0

private theorem plain_seed (i : Ten.Input (S s)) : plain (germStart i) := fun _ _ g => (g rfl).elim
private theorem plain_vac : plain (disappear s) := fun l _ _ => (l.1 rfl).elim
private theorem plain_wait (old : i.center.2.kind = .latent) : plain (waiting i) := fun l _ _ => (l.2 old).elim

private theorem plain_take (old : i.center.2.kind = .latent) (r : Bool) (q : Seventeen.offer (read i) r) :
    plain (takeMember i r q) := by
  unfold takeMember
  split_ifs
  · exact plain_seed i
  · exact fun _ m _ => (m rfl).elim
  · exact plain_wait old
  exact plain_vac

private theorem plain_receive (r : Bool) (k : Kind) (e : Edit s) (h : plain e)
    (arm : k = .germ ∨ armSeed k) : plain (receive i r k e) := by
  unfold receive
  split_ifs with near slotted
  · dsimp only
    split_ifs
    · intro _ _ g
      rcases arm with germ|seed
      · exact (g germ).elim
      change (if armSeed k then (⟨0,by decide⟩ : Pin) else _).val = 0
      rw [ite_eq_left seed]
    exact h
  · exact h
  exact plain_vac

private theorem plain_yield (old : i.center.2.kind = .latent) (j : Bool) {e : Edit s} (h : plain e) :
    plain (growYield i j e) := by
  unfold growYield
  split_ifs
  · exact h
  · exact fun l _ _ => (l.2 old).elim
  · exact plain_vac
  exact h

private theorem plain_other (old : i.center.2.kind = .latent) : plain (other i) := by
  refine plain_yield old false (plain_yield old true ?_)
  unfold plainOther
  split_ifs
  all_goals first
    | exact plain_receive _ _ _ (plain_seed i) (by simp [armSeed])
    | exact plain_seed i
    | exact fun l _ _ => (l.2 old).elim

private theorem plain_prefer (old : i.center.2.kind = .latent) : plain (prefer i) := by
  unfold prefer
  split_ifs
  · exact plain_take old _ _
  · exact plain_take old _ _
  exact plain_other old

/-- A live cell that is neither a member nor a germ carries no mark after its own step. -/
theorem arm_unmarked (h : Follows i z) (live : z.kind.live) (m : z.kind ≠ .member) (g : z.kind ≠ .germ) :
    z.repair.frozen.val = 0 := by
  by_cases old : i.center.2.kind.live
  · have nm : i.center.2.kind ≠ .member := by
      intro was
      apply m
      rw [h.kind]
      rcases (h.survivor old live).2 with ⟨_,e⟩|⟨_,_,e⟩
      · rw [e]; exact was
      rw [e]; rfl
    obtain ⟨x,rfl⟩ := h.on live.1
    rw [put_repair]
    change (if i.center.2.kind = .member then (freezeStep i).pin
      else if i.center.2.kind.live then Fourteen.blank else _).val = 0
    rw [ite_eq_right nm,ite_eq_left old]
    exact blank_val
  have cell := h.activation old live.1
  have kind : z.kind = (change i).core.val.kind := congrArg Head.kind (h.head live.1)
  change z.repair.toCell.frozen.val = 0
  rw [cell]
  have p : plain (change i) := by
    unfold change
    split_ifs with v l
    · unfold birthEdit
      split_ifs
      · exact fun w _ _ => (w.2 rfl).elim
      exact plain_vac
    · unfold dormant
      split_ifs
      · exact plain_seed i
      · exact plain_prefer l
      · exact plain_seed i
      · exact plain_wait l
      exact plain_prefer l
    exact (old ⟨v,l⟩).elim
  exact p (kind ▸ live) (kind ▸ m) (kind ▸ g)
end
end Gacs.Paper.Control

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i n : ℕ} {v a b w : Time}
  {r : Rims j.s}

/-- An outer sibling of a member on a true end is live, no member and no germ. -/
theorem outer_arm {x y : Cell j.s} {c : Bool} (m : x.kind = .member) (tip : endCell c x.toHead)
    (lx : Twelve.legal x.toHead) (ly : Twelve.legal y.toHead) (k : siblings x y c) :
    y.kind.live ∧ y.kind ≠ .member ∧ y.kind ≠ .germ := by
  have ix := (inner_iff 0 _).mp ((placed 0 _ lx).1 m)
  have ex : index x.toHead = x.addr.val := Int.emod_eq_of_lt ix.1 ix.2
  unfold endCell at tip
  have iy := (located 0 y.toHead).1
  unfold innerAddr at iy
  rcases k.2.2.1 with same|split₀
  · refine ⟨k.2.1,fun ym => ?_,fun g => ?_⟩
    · have im := (inner_iff 0 _).mp ((placed 0 _ ly).1 ym)
      have next := same.2.1
      unfold innerAddr at im
      rw [ex] at tip
      rw [next,tip] at im
      cases c <;> simp [endAddr,sign] at im
    have := same.2.2.1.mpr g
    rw [m] at this
    exact Kind.noConfusion this
  have next := split₀.address
  rw [next,tip] at iy
  cases c <;> simp [endAddr,sign] at iy

/-- `quietEnd` holds throughout the healing window wherever the end cell is a member with its own address. -/
theorem Urgent.quiet_end (q : e.Urgent i v a b) (f : funded j.s) (c : Bool)
    (date : w ∈ Set.Icc (v+22*j.s.high) (v+60000000*j.s.high))
    (mem : member j.A (Seventeen.baseAt j.A e.y (if c then 0 else j.s.Q-1)) w)
    (addr : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (if c then 0 else j.s.Q-1)) w)).addr.val =
      ((if c then 0 else j.s.Q-1 : ℕ):ℤ)) : quietEnd j e.y c w := by
  have size := q.core.size
  unfold quietEnd
  dsimp only
  generalize hy : Seventeen.baseAt j.A e.y (if c then 0 else j.s.Q-1) = y at mem addr ⊢
  rintro ⟨kin,run,_⟩
  have pos : 0 < (j.M.B:ℤ) := by exact_mod_cast j.M.width
  have top : ((j.s.Q-1:ℕ):ℤ)*(j.M.B:ℤ) = (j.s.Q:ℤ)*j.M.B-j.M.B := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have wide : (j.M.B:ℤ) ≤ (j.s.Q:ℤ)*j.M.B := le_mul_of_one_le_left pos.le (by omega)
  have area (z : ℤ) (g : z ∈ Set.Ico (e.y-j.M.B) (e.y+(j.s.Q:ℤ)*j.M.B+j.M.B)) :=
    (q.search_area (l:=e.y) (h:=e.y+(j.s.Q:ℤ)*j.M.B) le_rfl le_rfl g).2 w
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans date.1,date.2⟩
  have day : j.A.M.P.upper ≤ w := by
    refine le_trans ?_ date.1
    exact (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 22)).trans le_add_self
  have vy := area y (by
    rw [←hy]
    unfold Seventeen.baseAt
    rw [show j.A.M.B = j.M.B from rfl,Set.mem_Ico]
    cases c
    · simp only [Bool.false_eq_true,ite_false]; omega
    simp only [ite_true]; push_cast; omega)
  have vz := area (Gap15.near j.A y (!c)) (by
    rw [←hy]
    unfold Seventeen.baseAt Gap15.near Ten.shift
    rw [show j.A.M.B = j.M.B from rfl,Set.mem_Ico]
    cases c
    · simp only [Bool.false_eq_true,ite_false,Bool.not_false,ite_true]; omega
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true]; push_cast; omega)
  have table := (j.protocol f).table
  have live : (atCell j.A ⟨y,w⟩).kind.live := by
    rw [show (atCell j.A ⟨y,w⟩).kind = .member from mem]; trivial
  obtain ⟨_,_,_,py⟩ := Gap15.recent_input j.ground vy live day
  obtain ⟨_,_,_,pz⟩ := Gap15.recent_input j.ground vz kin.2.1 day
  have tip : endCell (!c) (atCell j.A ⟨y,w⟩).toHead := by
    change (j.A.F (j.A.h y w)).addr.val % (j.s.Q:ℤ) = _
    rw [addr]
    cases c
    · simp only [Bool.false_eq_true,ite_false,Bool.not_false,endAddr,ite_true]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      change ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1
      omega
    simp [endAddr]
  obtain ⟨lz,nm,ng⟩ := outer_arm mem tip (table.place _ _ py live) (table.place _ _ pz kin.2.1) kin
  have zero := Control.arm_unmarked (j.physical _ _ _ pz) lz nm ng
  have big := run.1
  change 1 ≤ |((j.cell (j.A.h (Gap15.near j.A y (!c)) w)).2.repair.frozen).val| at big
  rw [show ((j.cell (j.A.h (Gap15.near j.A y (!c)) w)).2.repair.frozen).val = 0 from zero] at big
  norm_num at big

/-- In a held slot both ends are quiet. -/
theorem NearHeld.quiet_end (g : e.NearHeld r a (slot j v n)) (q : e.Urgent i v a b) (f : funded j.s)
    (index : n < 1000) (c : Bool)
    (date : w ∈ Set.Icc (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r)) : quietEnd j e.y c w := by
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r) v index
  have size := q.core.size
  have on : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have mem := (g.full _ on).live w date
  refine q.quiet_end f c ⟨?_,date.2.trans last⟩ mem (g.kept.aligned _ on w date.1 date.2 mem)
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
    (start.trans (le_self_add.trans date.1))
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- `NearClocks` without its clause on the ends. -/
def NearGaps : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∀ r' : Rims j.s, e.nearClear r' → 2 ≤ r'.L → r'.R+2 ≤ j.s.Q → ∀ n < 1000, e.NearHeld r' a (slot j v n) →
      ∀ k, 21 ≤ k → k+23 ≤ j.s.Q → r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      ∃ s, purged j.A (slot j v n)+349*j.s.high ≤ s ∧
        s+3590*j.s.high ≤ j.observeAt (slot j v n) r' ∧
        ((28 < (plate j e.y s (r'.L-1)).age.on ∧ 28 < (plate j e.y s r'.R).age.on) ∨
          ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ m < j.s.Q, (plate j e.y w m).age.on < j.s.U-1) ∧
        |axis (plate j e.y (s+3076*j.s.high) (k-armLen j k true))-
          axis (plate j e.y (s+3076*j.s.high) (k+1+armLen j k false))| ≤
            ((armLen j k true+armLen j k false+1:ℕ):ℤ)

theorem near_clocks_of_gaps (h : NearGaps) : NearClocks := by
  intro g j init e req i v a b r rem tip dark r' cover l hr n idx held k lo hi kl kr row
  obtain ⟨s,first,stop,start,gap⟩ := h g j init e req rem tip dark r' cover l hr n idx held k lo hi kl kr row
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  exact ⟨s,first,stop,start,fun w hw c _ => held.quiet_end rem.toUrgent
    (Stage.paid (Assembly.receiver.room g) j) idx c
    ⟨le_self_add.trans (first.trans hw.1),hw.2.trans (stop.trans clip)⟩,gap⟩
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.quiet_end
#print axioms Gacs.Paper.Frontier.GTargets.near_clocks_of_gaps
