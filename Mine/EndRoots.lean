module

public import Mine.EndTense
public import Mine.EndCount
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

/-! The rare roots at an end are worn losses. A worn date is the date of a first loss after 2000 dwells, by a member
that had waited out its settled wait. By `brim_no_five_worn` there are at most four in any 28 slots. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i k m n : ℕ}
  {a b c g o s t u v w : Time}

structure WornAt (e : j.RecoveryWindow) (r : Rims j.s) (v s g c b o : Time) (k : ℕ) : Prop where
  base : v+51190*j.s.high ≤ s
  long : s+2000*j.s.high ≤ o
  worn : e.Worn r s g c b o k
  falls : e.falls k s o
  least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → o ≤ z
  dry : ∀ z ∈ Set.Icc c g, ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z
  free : Support.tipsFree j e.y c g

def wornDate (e : j.RecoveryWindow) (r : Rims j.s) (v o : Time) : Prop := ∃ s g c b k, e.WornAt r v s g c b o k

theorem WornAt.near (h : e.WornAt r v s g c b o k) : o ≤ c+1401*j.s.high :=
  h.worn.short.le.trans (le_of_eq (by rw [←h.worn.long]; ring))

theorem WornAt.order {s' g' c' b' o' : Time} {k' : ℕ} (h : e.WornAt r v s g c b o k)
    (h' : e.WornAt r v s' g' c' b' o' k') (lt : o < o') : o ≤ c' := by
  rcases le_or_gt o s' with early|late
  · exact early.trans h'.worn.after
  obtain ⟨sw,gone,z,_,zo,old⟩ := h.falls
  exact absurd (h'.least k o h.worn.lo h.worn.hi ⟨sw,gone,max z s',le_max_right _ _,max_lt zo late,
    fun u hu => old u ⟨(le_max_left _ _).trans hu.1,hu.2⟩⟩) (not_le.mpr lt)

theorem Urgent.worn_four (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (out : e.planted r a t) (budget : t ≤ v+60000000*j.s.high)
    {S : Finset Time} (all : ∀ o ∈ S, e.wornDate r v o ∧ u < o ∧ o ≤ u+1525300*j.s.high ∧ o ≤ t) : S.card ≤ 4 := by
  by_contra! many
  obtain ⟨S',sub,five⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  let O := S'.orderEmbOfFin five
  have mem (n : Fin 5) : O n ∈ S := sub (Finset.orderEmbOfFin_mem S' five n)
  have data (n : Fin 5) := (all _ (mem n)).1
  choose s g c b k h using data
  have low : u ≤ c 0+1401*j.s.high := (all _ (mem 0)).2.1.le.trans (h 0).near
  have order (n n' : Fin 5) (lt : n < n') : O n ≤ c n' := (h n).order (h n') (O.strictMono lt)
  have last (n : Fin 5) : O n ≤ O 4 := O.monotone (Fin.le_last n)
  refine q.brim_no_five_worn f init big clear (t:=O 4) (fun n => (h n).worn) order
    ((h 0).base.trans (h 0).worn.after) last ((all _ (mem 4)).2.2.2.trans budget) ?_
    (fun k o z y => out k o z ⟨y.1,y.2.trans (all _ (mem 4)).2.2.2⟩) (h 0).dry (h 0).free
  refine (all _ (mem 4)).2.2.1.trans ((add_le_add_left low _).trans ?_)
  rw [add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- The worn dates up to slot 995 are finitely many, at most four in any 28 slots. -/
theorem Urgent.worn_sparse (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (out : e.planted r a (slot j v 994+3700*j.s.high)) :
    ∃ T : Finset Time, (∀ o, e.wornDate r v o → o ≤ slot j v 994+3700*j.s.high → o ∈ T) ∧ Sparse j v T := by
  have top₀ : slot j v 994+3700*j.s.high ≤ slot j v 995 := by
    rw [show 995 = 994+1 by rfl,slot_step j v 994]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3700:Time) ≤ 54475) zero_le) _
  have budget : slot j v 994+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine top₀.trans ?_
    unfold slot
    rw [show v+45490*j.s.high+((995:ℕ):Time)*(54475*j.s.high) = v+54248115*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have span (n : ℕ) : slot j v (n+28) = slot j v n+1525300*j.s.high := by unfold slot; push_cast; ring
  let Z (n : ℕ) : Set Time := {o | e.wornDate r v o ∧ slot j v n < o ∧ o ≤ slot j v (n+28) ∧ o ≤ slot j v 994+3700*j.s.high}
  have few (n : ℕ) (S : Finset Time) (sub : ∀ o ∈ S, o ∈ Z n) : S.card ≤ 4 :=
    q.worn_four f init big clear out budget (u:=slot j v n) (fun o ho => by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := sub o ho
      exact ⟨h₁,h₂,span n ▸ h₃,h₄⟩)
  have fin (n : ℕ) : (Z n).Finite := by
    by_contra inf
    obtain ⟨S,sub,card⟩ := Set.Infinite.exists_subset_card_eq inf 5
    have := few n S (fun o ho => sub ho)
    omega
  let T := (Finset.range 36).biUnion fun l => (fin (28*l)).toFinset
  have worn (o) (ho : o ∈ T) : e.wornDate r v o ∧ o ≤ slot j v 994+3700*j.s.high := by
    obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp ho
    have h := (fin (28*l)).mem_toFinset.mp hl
    exact ⟨h.1,h.2.2.2⟩
  refine ⟨T,fun o ho top => ?_,fun n => few n _ (fun o ho => ?_)⟩
  · have low : slot j v 0 < o := by
      obtain ⟨s,g,c,b,k,h⟩ := ho
      have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
      refine lt_of_lt_of_le ?_ (h.base.trans (le_self_add.trans h.long))
      rw [show slot j v 0 = v+45490*j.s.high by simp [slot]]
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
    have ex : ∃ n, o ≤ slot j v n := ⟨_,top.trans top₀⟩
    have some₁ : Nat.find ex ≠ 0 := fun h => absurd (h ▸ Nat.find_spec ex) (not_le.mpr low)
    have small : Nat.find ex ≤ 995 := Nat.find_min' ex (top.trans top₀)
    have before := not_le.mp (Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega))
    refine Finset.mem_biUnion.mpr ⟨(Nat.find ex-1)/28,Finset.mem_range.mpr (by omega),(fin _).mem_toFinset.mpr
      ⟨ho,(slot_mono j v (by omega)).trans_lt before,(Nat.find_spec ex).trans (slot_mono j v (by omega)),top⟩⟩
  obtain ⟨mem,h₁,h₂⟩ := Finset.mem_filter.mp ho
  exact ⟨(worn o mem).1,h₁,h₂,(worn o mem).2⟩

/-- No loss from slot m until 3700 dwells into slot m+4, and none of these slots is exceptional. -/
def quietAt (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (X : Finset ℕ) (m : ℕ) : Prop :=
  (∀ i < 5, m+i ∉ X) ∧ ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (slot j v m) (slot j v (m+4)+3700*j.s.high)

/-- The first quiet date is m. -/
def quietFirst (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (X : Finset ℕ) (m : ℕ) : Prop :=
  ∀ m', 1 ≤ m' → m' < m → ¬e.quietAt r v X m'

/-- What is asked of an opening that reaches an end. The outside has to stand only for as long as no quiet date has
passed, and the losses need roots only if there is no quiet date at all. -/
structure ReachWorn (e : j.RecoveryWindow) (r : Rims j.s) (v a : Time) (X : Finset ℕ) : Prop where
  ten : X.card ≤ 10
  stand : ∀ m, 1 ≤ m → m ≤ 990 → e.quietFirst r v X m → e.planted r a (slot j v (m+4)+3700*j.s.high)
  root : (∀ m, 1 ≤ m → m ≤ 990 → ¬e.quietAt r v X m) → e.EndRooted r v {o | e.wornDate r v o} X
  core : ∀ m, 1 ≤ m → m ≤ 990 → e.quietAt r v X m → e.quietFirst r v X m →
    e.EndCore r (slot j v m) (slot j v (m+4)+3700*j.s.high)
  rim : ∀ m, 1 ≤ m → m ≤ 990 → e.quietAt r v X m → e.quietFirst r v X m →
    ¬j.RimLate e.y (slot j v m) (slot j v (m+4)+3700*j.s.high)
  turned : ∀ m, 1 ≤ m → m ≤ 990 → e.quietAt r v X m → e.quietFirst r v X m →
    (∀ t ∈ Set.Icc (j.observeAt (slot j v (m+2)) r) (j.warmEnd (slot j v (m+2)) r), ∀ k, k+1 < j.s.Q →
      joint j.A e.y t k) → j.EndTurned e.y r (j.observeAt (slot j v (m+2)) r) (j.warmEnd (slot j v (m+2)) r)

theorem ReachWorn.short {X : Finset ℕ} (h : e.ReachWorn r v a X) (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) :
    ∃ m, e.planted r a (slot j v (m+4)+3700*j.s.high) ∧ e.ReachShort r v m := by
  have ex : ∃ m, 1 ≤ m ∧ m ≤ 990 ∧ e.quietAt r v X m := by
    by_contra! none
    obtain ⟨T,all,sparse⟩ := q.worn_sparse f init big clear
      (h.stand 990 (by norm_num) le_rfl (fun m one lt => none m one (by omega)))
    have root : e.EndRooted r v T X := fun n k w one top free lk kr lo hi stop bad => by
      obtain ⟨o,ow,wo,src⟩ := h.root none n k w one top free lk kr lo hi stop bad
      exact ⟨o,ow,wo,src.imp (fun x => all o x (ow.trans stop)) id⟩
    obtain ⟨m,one,room,good⟩ := quiet_run root sparse h.ten
    exact none m one room good
  obtain ⟨one,room,good⟩ := Nat.find_spec ex
  have first : e.quietFirst r v X (Nat.find ex) := fun m one' lt bad => Nat.find_min ex lt ⟨one',by omega,bad⟩
  exact ⟨_,h.stand _ one room first,one,room,good.2,h.core _ one room good first,h.rim _ one room good first,
    h.turned _ one room good first⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical
noncomputable section

/-- NOT PROVED. `NearReachShort` without a quiet run to be found, and with the outside standing no longer than until the
first one. -/
def NearReachWorn : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offEnds e → ¬brink e → ∃ r' : Seventeen.Rims j.s, e.nearClear r' ∧ (r'.L = 0 ∨ r'.R = j.s.Q) ∧ e.Snug r' ∧
        ∃ X, e.ReachWorn r' v a X

theorem near_short_of_worn (h : NearReachWorn) : NearReachShort := by
  intro g j init e req i v a b r rem tip dark off near
  obtain ⟨r',clear,edge,snug,X,facts⟩ := h g j init e req rem tip dark off near
  obtain ⟨m,seen,run⟩ := facts.short rem.toUrgent (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) clear
  exact ⟨r',clear,edge,snug,m,seen,run⟩
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.near_short_of_worn
