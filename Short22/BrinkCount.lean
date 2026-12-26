module

public import Short22.BrinkStill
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
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {r : Rims j.s} {i k m n : ℕ} {a b v s t T F : Time}

def first_lost (e : j.RecoveryWindow) (v : Time) (k : ℕ) (o : Time) : Prop :=
  ¬member j.A (Seventeen.baseAt j.A e.y k) o ∧
    ∀ u ∈ Set.Ico (v+76534*j.s.high) o, member j.A (Seventeen.baseAt j.A e.y k) u

theorem first_lost.unique {x y} (h : e.first_lost v k x) (g : e.first_lost v k y)
    (a : v+76534*j.s.high ≤ x) (b : v+76534*j.s.high ≤ y) : x = y := by
  rcases lt_trichotomy x y with l|eq|l
  · exact (h.1 (g.2 _ ⟨a,l⟩)).elim
  · exact eq
  exact (g.1 (h.2 _ ⟨b,l⟩)).elim

def dated_end (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) : Prop :=
  ∀ k w, r.L ≤ k → k < r.R → w ≤ v+1450000*j.s.high →
    e.falls k (v+82734*j.s.high) w →
    ∃ m o, r.L ≤ m ∧ m < r.R ∧ v+76534*j.s.high ≤ o ∧ e.first_lost v m o ∧
      w ≤ o+6200*j.s.high ∧ o ≤ w+11300*j.s.high

def short_tally : ℕ → ℕ
  | 0 => 72549
  | n+1 => short_tally n+((21-n)*2600+32849)

theorem short_mono : Monotone short_tally := monotone_nat_of_le_succ (fun n => by
  change short_tally n ≤ short_tally n+_
  omega)

theorem short_step (h : m < n) : short_tally m+((22-n)*2600+32849) ≤ short_tally n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have := short_mono (show m ≤ n by omega)
  change _ ≤ short_tally n+((21-n)*2600+32849)
  rw [show 22-(n+1) = 21-n by omega]
  omega

set_option maxHeartbeats 2800000 in
theorem Urgent.brink_lit (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r)
    (tip : r.L = 0 ∨ r.R = j.s.Q) (short : r.length ≤ 21)
    (seen : e.planted r a (v+1450000*j.s.high))
    (clean : j.Swept e.y r (v+82734*j.s.high) (v+1450000*j.s.high))
    (dated : e.dated_end r v) : e.lit v := by
  let S := v+82734*j.s.high
  let T := v+1450000*j.s.high
  have seed : v+76534*j.s.high ≤ S :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have start : v+51190*j.s.high ≤ S :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have last : T ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have width : r.R-r.L ≤ 21 := short
  let O : Finset ℕ := (Finset.Ico r.L r.R).filter
    (fun k => ∃ o, v+76534*j.s.high ≤ o ∧ e.first_lost v k o)
  have pick : ∀ k, ∃ o, (k ∈ O → v+76534*j.s.high ≤ o ∧ e.first_lost v k o) := by
    intro k
    by_cases h : k ∈ O
    · obtain ⟨o,ho⟩ := (Finset.mem_filter.mp h).2
      exact ⟨o,fun _ => ho⟩
    exact ⟨0,fun h' => absurd h' h⟩
  choose D hD using pick
  let F (s : Time) : Finset ℕ := O.filter (fun k => s < D k+6200*j.s.high)
  have main : ∀ n, ∀ s, n ≤ 21 → S ≤ s → (F s).card = n →
      s+(short_tally n:Time)*j.s.high ≤ T → e.lit v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s hn ds card room
    have base : 72549 ≤ short_tally n := short_mono (Nat.zero_le n)
    let P := pace j s (21-n+1)+15349*j.s.high
    have form : P = s+(((22-n)*2600+15349:ℕ):Time)*j.s.high := by
      unfold P pace
      rw [show 22-n = 21-n+1 by omega]
      push_cast; ring
    have cap : P ≤ T := by rw [form]; exact spare (by omega) room
    by_cases soon : ∃ k ∈ F s, D k ≤ P+11300*j.s.high
    · obtain ⟨k,hk,paid⟩ := soon
      let s' := D k+6200*j.s.high
      have ss : s < s' := (Finset.mem_filter.mp hk).2
      have fewer : (F s').card < n := by
        rw [←card]
        refine Finset.card_lt_card ⟨fun l hl => ?_,fun sub => ?_⟩
        · obtain ⟨x,y⟩ := Finset.mem_filter.mp hl
          exact Finset.mem_filter.mpr ⟨x,ss.trans y⟩
        exact lt_irrefl _ (Finset.mem_filter.mp (sub hk)).2
      have step := short_step fewer
      refine ih _ fewer s' (by omega) (ds.trans ss.le) rfl ?_
      refine spend (A:=(22-n)*2600+32849) ?_ (by omega) room
      refine (add_le_add_left paid _).trans (le_of_eq ?_)
      rw [form]
      push_cast; ring
    have few : (e.bare r s).card ≤ 21-n := by
      have disj : Disjoint (e.bare r s) (F s) := by
        refine Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_filter.mp hx).2 ?_)
        have late : s < D x := by
          by_contra! g
          exact soon ⟨x,hx',g.trans ((le_self_add.trans le_self_add).trans le_self_add)⟩
        exact (hD x (Finset.mem_filter.mp hx').1).2.2 s ⟨seed.trans ds,late⟩
      have sub : e.bare r s ∪ F s ⊆ Finset.Ico r.L r.R :=
        Finset.union_subset (Finset.filter_subset _ _) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      have := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint disj,Nat.card_Ico] at this
      omega
    refine q.brink_still f init big shape tip short (start.trans ds) few (T:=P) le_rfl
      (cap.trans last) (fun k o z y => seen k o z ⟨y.1,y.2.trans cap⟩) ?_ (clean.shorter ds cap)
    rintro k lk kr ⟨w,hw,fall⟩
    have h : e.falls k s w := fall
    obtain ⟨m,o,lm,mr,lo,g,wo,ow⟩ := dated k w lk kr (hw.2.trans cap) (h.back ds)
    have mem : m ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lm,mr⟩,o,lo,g⟩
    have eq := (hD m mem).2.unique g (hD m mem).1 lo
    exact soon ⟨m,Finset.mem_filter.mpr ⟨mem,by rw [eq]; exact hw.1.trans_le wo⟩,
      eq.le.trans (ow.trans (add_le_add_left hw.2 _))⟩
  have few : (F S).card ≤ 21 := by
    have sub : F S ⊆ Finset.Ico r.L r.R :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have := Finset.card_le_card sub
    rw [Nat.card_Ico] at this
    omega
  refine main _ S few le_rfl rfl ?_
  refine spare (short_mono few) ?_
  rw [show short_tally 21 = 1362978 by decide]
  unfold S T
  rw [show v+82734*j.s.high+((1362978:ℕ):Time)*j.s.high = v+1445712*j.s.high by push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
