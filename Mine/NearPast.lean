module

public import Mine.NearEndParts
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

/-! Two further pieces for a strike on the last pitches: the loss count of `NearLate` at an end, and the colony pen
over a range of sites that may reach past the end, with its outer wall as an explicit condition. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x z o O : ℤ} {i m n k : ℕ} {a b c g s t u v w : Time} {r : Rims j.s}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- `still_among` from the length alone, so that it also holds at an end. -/
theorem near_still_among (short : r.length ≤ 21) {s : ℕ → Time} (mono : Monotone s)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (s 0) (s 22)) :
    ∃ i ≤ 21, ¬e.arrival r (s i) (s (i+1)) := by
  by_contra! all
  choose! K lo hi off t date on using all
  have apart {i q : ℕ} (lt : i < q) (hq : q ≤ 21) : K i ≠ K q := by
    intro same
    have il : i ≤ 21 := by omega
    apply off q hq
    rw [←same]
    exact stays_member (none _ (lo i il) (hi i il))
      ((mono (Nat.zero_le i)).trans (date i il).1.le)
      ((date i il).2.trans (mono (by omega))) (mono (by omega)) (on i il)
  have inj : Set.InjOn K (Finset.range 22 : Finset ℕ) := by
    intro i hi q hq eq
    have a := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have b := Finset.mem_range.mp (Finset.mem_coe.mp hq)
    rcases lt_trichotomy i q with c|c|c
    · exact absurd eq (apart c (by omega))
    · exact c
    exact absurd eq.symm (apart c (by omega))
  have size := Finset.card_le_card_of_injOn (t:=Finset.Ico r.L r.R) K
    (fun i hi' => by
      have a := Finset.mem_range.mp (Finset.mem_coe.mp hi')
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨lo i (by omega),hi i (by omega)⟩)) inj
  rw [Finset.card_range,Nat.card_Ico] at size
  unfold Rims.length at short
  omega

/-- Local blame for the losses gives a still window at an end as well. -/
theorem near_edge_still (short : r.length ≤ 21) (out : e.planted r a (j.warmEnd (slot j v 25) r))
    {G : ℕ → ℕ → Time → Prop} (blame : e.LateBlame r v G) : ∃ n, 3 ≤ n ∧ n ≤ 24 ∧ e.Still r a v n := by
  have wide (n : ℕ) : slot j v n+3700*j.s.high ≤ slot j v (n+1) := by
    rw [slot_step]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have quiet (k : ℕ) (lk : r.L ≤ k) (kr : k < r.R) : ¬fell j e.y k (slot j v 3) (slot j v (3+23)) :=
    unhit (fun i hi => blame.quiet i (by omega)) lk kr
  obtain ⟨c,hc,still⟩ := near_still_among (e:=e) (r:=r) short
    (s:=fun n => slot j v (3+n)+3700*j.s.high)
    (fun _ _ g => add_le_add_left (slot_mono j v (Nat.add_le_add_left g 3)) _)
    (fun k lk kr bad => quiet k lk kr (fell_mono le_self_add (wide _) bad))
  refine ⟨3+c,by omega,by omega,fun k o z y => out k o z ⟨y.1,y.2.trans ?_⟩,fun k lk kr bad => ?_,still⟩
  · refine le_trans ?_ (show purged j.A (slot j v 25) ≤ _ from
      le_self_add.trans (after_rounds.trans le_self_add))
    change _ ≤ slot j v 25+5700*j.s.high
    exact add_le_add (slot_mono j v (by omega)) (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  exact quiet k lk kr (fell_mono ((slot_mono j v (Nat.le_add_right 3 c)).trans le_self_add)
    ((wide _).trans (slot_mono j v (by omega))) bad)

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- The colony pen on any 21 pitches of sites within 20 of our row. If no live letter one step outside is on the
lattice of O from s on, no member of O is inside from 5632 dwells later. -/
theorem near_range_cleared (f : funded j.s) {lo hi : ℤ} (low : e.y-20*(j.s.B:ℤ) ≤ lo)
    (high : hi ≤ e.y+((j.s.Q:ℤ)+20)*j.s.B) (small : hi ≤ lo+21*(j.s.B:ℤ))
    (warm : v+22*j.s.high ≤ s) (last : t ≤ v+60000000*j.s.high)
    (wall : ∀ x ∈ Set.Ico lo hi, ∀ c, Gap15.near j.A x c ∉ Set.Ico lo hi → ∀ u ∈ Set.Icc s t,
      ¬hosted j.A O (Gap15.near j.A x c) u)
    (loc : x ∈ Set.Ico lo hi) (late : s+5632*j.s.high ≤ t) : ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have area := near_area (by omega : 4000 ≤ j.s.Q) q.hit q.room
  have ready : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have zone (y : ℤ) (h : y ∈ Set.Ico (lo-2*j.s.B) (hi+2*j.s.B)) :
      y ∈ Set.Icc (e.y-40*j.M.B) (e.y+((j.s.Q:ℤ)+40)*j.M.B) := by
    change y ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
    rw [add_mul] at high
    rw [Set.mem_Ico] at h
    rw [Set.mem_Icc,add_mul]
    omega
  have by₁ (y : ℤ) (h : y ∈ Set.Ico lo hi) (c : Bool) : Gap15.near j.A y c ∈ Set.Ico (lo-j.s.B) (hi+j.s.B) := by
    rw [Set.mem_Ico] at h ⊢
    have step : Gap15.near j.A y c = if c then y+j.s.B else y-j.s.B := rfl
    rw [step]
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have grow (y : ℤ) (h : y ∈ Set.Ico (lo-j.s.B) (hi+j.s.B)) : y ∈ Set.Ico (lo-2*j.s.B) (hi+2*j.s.B) := by
    rw [Set.mem_Ico] at h ⊢; omega
  have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have seen (y : ℤ) (h : y ∈ Set.Ico (lo-j.s.B) (hi+j.s.B)) (z : Time) (l : v+20*j.s.high < z+j.s.high)
      (r₀ : z ≤ t) : Fifteen.tested j.A ⟨y,z⟩ ∧ guard j.A.M j.A.h y z true :=
    area.testedAt ready (zone y (grow y h)) l (r₀.trans last)
  have inner (y : ℤ) (h : y ∈ Set.Ico lo hi) : y ∈ Set.Ico (lo-j.s.B) (hi+j.s.B) := by
    rw [Set.mem_Ico] at h ⊢; omega
  have col (y : ℤ) (h : y ∈ Set.Ico lo hi) : Locus.Column j.A y (v+20*j.s.high) t := by
    refine ⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩
    · rw [two_mul] at ready
      exact le_self_add.trans ready
    · exact fun u k _ => (seen y (inner y h) u (k.1.trans_le le_self_add) k.2)
    intro c u k z l r₀
    exact seen _ (by₁ y h c) z (k.1.trans_lt r₀) (l.trans k.2)
  have lag : 3*j.A.M.P.upper ≤ 46*j.A.M.P.upper := by gcongr; norm_num
  have pen : HostPen j.fields (Set.Ico lo hi) O (v+20*j.s.high) s t := by
    refine ⟨⟨⟨⟨j.ground,?_,fun y h z l r₀ => seen y (inner y h) z (l.trans_lt (lt_add_of_pos_right _ up)) r₀⟩,
      fun y h => ⟨lag.trans le_add_self,?_⟩⟩,j.protocol f,actualStrict j,j.orders,rfl,
      (limits j.s).2.2.2.2,(show 100000 ≤ 100000000000 by decide).trans size⟩,?_,?_,col,?_,wall⟩
    · rintro y ⟨r₀,r₁⟩ z ⟨u₀,u₁⟩
      change |y-z| < 21*(j.s.B:ℤ)
      rw [abs_lt]
      omega
    · intro z touch w prev stop
      have after : v+20*j.s.high < w := lt_of_add_lt_add_right ((add_le_add_right lag _).trans_lt prev)
      refine seen z ?_ w (after.trans_le le_self_add) stop
      rcases touch with rfl|⟨c,rfl⟩
      · exact inner _ h
      exact by₁ y h c
    · change v+20*j.s.high+j.s.high < s
      refine lt_of_lt_of_le ?_ warm
      rw [add_assoc,←add_one_mul]
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) up) _
    · refine last.trans (add_le_add le_self_add ?_)
      unfold Locus.reachSpan
      exact mul_le_mul_of_nonneg_right (by
        have s₀ : (6:Time) ≤ j.s.Q := by exact_mod_cast (show 6 ≤ j.s.Q by omega)
        exact le_trans (by norm_num : (60000000:Time) ≤ 10000000*6)
          (mul_le_mul_of_nonneg_left s₀ (by norm_num))) zero_le
    intro y h c z k
    exact area.viewAt ready (zone _ (grow _ (by₁ y h c))) ⟨k.1,k.2.trans last⟩
  intro mem
  have live : (atCell j.A ⟨x,t⟩).kind.live := by rw [mem.2]; trivial
  have legal := pen.toScan.head_ok (pen.surveyed loc (pen.warm.le.trans (le_self_add.trans late)) le_rfl)
    (le_add_self.trans (pen.warm.le.trans (le_self_add.trans late))) live
  exact pen.cleared (actualPurge j) loc late le_rfl live (.inl mem.2) (((Twelve.placed _ _ legal).1 mem.2).trans mem.1)
end Urgent
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
