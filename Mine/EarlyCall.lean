module

public import Mine.LipFrame
public import Mine.LipChain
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

/-! §17.2. Facts about one call and one column used for the outer columns of a frame. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal Control
noncomputable section

namespace LipCount
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- A countdown of 64 or less was written by a cell that was free to step, by march or across the turnover. -/
theorem low_free (step : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member) (low : z.marchWait.val ≤ 64) :
    mayMarch (Control.cells i) ∨ Control.paidCut i := by
  have clock := march_form step here now
  have top : (loaded p₁).val = 132 := rfl
  have no : ¬Control.ending i := fun h => by rw [ite_eq_left h] at clock; rw [clock] at low; omega
  by_cases paid : Control.paidCut i
  · exact .inr paid
  left
  rw [ite_eq_right no,Control.march_member i here,ite_eq_right paid,
    Control.movement,Control.marchStep_eq] at clock
  by_contra h
  have := (bypass (Control.cells i) i.center.2.marchWait h).2
  have mid : pause = 65 := rfl
  rw [clock] at low
  omega

/-- The mark timer grows by at most one a call. -/
theorem sync_step (step : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member) : z.syncWait.val ≤ i.center.2.syncWait.val+1 := by
  rcases Nat.eq_zero_or_pos z.syncWait.val with h|h
  · omega
  exact (meter_call step here now h).2.1

theorem permitted_full (here : i.center.2.kind = .member) (paid : Control.permitted i) :
    i.center.2.syncWait.val = 128 := by
  have c : (Control.slots i).center = i.center.2.syncWait := ite_eq_left here
  have h := paid.2.1
  rw [c] at h
  exact h

/-- Ages away from the end of the work period move without a wrap. -/
theorem val_shift {x y : Cell s} {n : ℤ} (h : shifts x y n) (hx : x.age.on+4*s.Q < s.U)
    (hy : y.age.on+4*s.Q < s.U) (lo : -210 ≤ n) (hi : n ≤ 210) :
    (y.age.on:ℤ) = x.age.on+n := by
  have big : 210 ≤ s.Q := (stages s).1
  obtain ⟨m,e⟩ := lifts_differ (lift_self y) (h _ (lift_self x))
  have m₀ : m = 0 := by
    by_contra no
    rcases lt_or_gt_of_ne no with g|g
    · have : m*s.U ≤ -1*(s.U:ℤ) := by nlinarith
      omega
    · have : 1*(s.U:ℤ) ≤ m*s.U := by nlinarith
      omega
  rw [m₀] at e
  linarith
end LipCount

/-- Lifts of two cells at most k apart in height. -/
def Far {s : Level} (k : ℤ) (x y : Cell s) :=
  ∀ a, representsOn x a → ∃ b, representsOn y b ∧ |Seventeen.height x a-Seventeen.height y b| ≤ k

section
variable {s : Level} {x y z : Cell s} {k m a b : ℤ} {r : Bool}

theorem Far.symm (h : Far k x y) : Far k y x := by
  intro b hb
  obtain ⟨b₀,hb₀,d⟩ := h _ (lift_self x)
  obtain ⟨m,e⟩ := lifts_differ hb₀ hb
  refine ⟨_,(lift_self x).shift m,?_⟩
  rw [abs_sub_comm]
  have : Seventeen.height x (x.age.on+m*s.U)-Seventeen.height y b =
      Seventeen.height x x.age.on-Seventeen.height y b₀ := by
    unfold Seventeen.height; rw [e]; ring
  rwa [this]

theorem Far.trans (h : Far k x y) (g : Far m y z) : Far (k+m) x z := by
  intro a ha
  obtain ⟨b,hb,d⟩ := h a ha
  obtain ⟨c,hc,e⟩ := g b hb
  refine ⟨c,hc,?_⟩
  have := abs_sub_le (Seventeen.height x a) (Seventeen.height y b) (Seventeen.height z c)
  linarith

theorem Far.refl : Far 0 x x := fun a ha => ⟨a,ha,by simp⟩

/-- Free to step past a linked neighbour: that neighbour is exactly one ahead. -/
theorem one_ahead (h : Matched x y r) (link : siblings x y r) (more : siblings (plus x) y r)
    (young : x.age.val < s.U-1) (ha : representsOn x a) :
    ∃ b, representsOn y b ∧ Seventeen.height y b = Seventeen.height x a+1 := by
  have h' : Matched (plus x) y r := ⟨h.this,h.that,h.next,h.fit⟩
  have big : 210 ≤ s.Q ∧ 4*s.Q ≤ s.U := ⟨(stages s).1,le_add_self⟩
  have up : representsOn (plus x) (a+1) := by
    refine LipCount.shifts_of (fun a ha => ?_) a ha
    have v : (plus x).age.val = x.age.val+1 := by
      unfold plus
      simp only
      rw [dite_eq_left (show x.age.val+1 < s.U by omega)]
    unfold represents at *
    rw [v,Int.cast_add,ha]
    push_cast; rfl
  obtain ⟨b,hb,d⟩ := close_of_link h link a ha
  obtain ⟨c,hc,e⟩ := close_of_link h' more _ up
  have cd : centerDist (plus x) = centerDist x := rfl
  obtain ⟨m,eq⟩ := lifts_differ hb hc
  unfold Seventeen.height at *
  rw [cd] at e
  rw [abs_le] at d e
  have m₀ : m = 0 := by
    by_contra no
    rcases lt_or_gt_of_ne no with g|g
    · have : m*s.U ≤ -1*(s.U:ℤ) := by nlinarith
      omega
    · have : 1*(s.U:ℤ) ≤ m*s.U := by nlinarith
      omega
  rw [m₀,zero_mul,add_zero] at eq
  exact ⟨b,hb,by rw [eq] at e; linarith [d.1,d.2,e.1,e.2]⟩

/-- At the turnover a cell whose linked neighbour accepts it sees that neighbour exactly one ahead. -/
theorem cut_ahead (h : Matched x y r) (last : x.age.val = s.U-1) (ok : Control.acceptsCut x y)
    (ha : representsOn x a) :
    ∃ b, representsOn y b ∧ Seventeen.height y b = Seventeen.height x a+1 := by
  have nb := neighbours h
  have big := Fifteen.long_age s
  rcases ok with ⟨g,zero⟩|⟨g,same⟩
  · refine ⟨a+1,LipCount.shifts_of (fun a ha => ?_) a ha,?_⟩
    · unfold represents at *
      have wrap : ((s.U-1+1:ℕ):ZMod s.U) = 0 := by rw [show s.U-1+1 = s.U by omega,ZMod.natCast_self]
      rw [Int.cast_add,ha,zero,last]
      push_cast at wrap ⊢
      exact wrap
    unfold Thirteen.ahead at g
    unfold Seventeen.height
    omega
  have e : y.age = x.age := Fin.ext (same.trans last.symm)
  refine ⟨a,by unfold representsOn at *; rw [e]; exact ha,?_⟩
  unfold Thirteen.ahead at g
  unfold Seventeen.height
  omega

/-- Close lifts of cells away from the end of the period are the stored ages. -/
theorem near_val (hx : x.age.on+4*s.Q < s.U) (hy : y.age.on+4*s.Q < s.U)
    (rx : regularMember x) (ry : regularMember y) (hb : representsOn y b)
    (d : |Seventeen.height x x.age.on-Seventeen.height y b| ≤ 200) : b = y.age.on := by
  obtain ⟨m,e⟩ := lifts_differ (lift_self y) hb
  have big : 210 ≤ s.Q := (stages s).1
  have c₁ : 0 ≤ centerDist x ∧ centerDist x ≤ s.Q := by
    unfold centerDist center; have := rx.2; rw [abs_le]; refine ⟨abs_nonneg _,?_,?_⟩ <;> omega
  have c₂ : 0 ≤ centerDist y ∧ centerDist y ≤ s.Q := by
    unfold centerDist center; have := ry.2; rw [abs_le]; refine ⟨abs_nonneg _,?_,?_⟩ <;> omega
  unfold Seventeen.height at d
  rw [abs_le] at d
  have m₀ : m = 0 := by
    by_contra no
    rcases lt_or_gt_of_ne no with g|g
    · have : m*s.U ≤ -1*(s.U:ℤ) := by nlinarith
      omega
    · have : 1*(s.U:ℤ) ≤ m*s.U := by nlinarith
      omega
  rw [m₀] at e
  linarith
end
end
end Gacs.Paper.Frontier.Stage
