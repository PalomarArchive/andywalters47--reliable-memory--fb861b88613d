module

public import Reset21.Wide
public import Barrier21.Spread

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reset
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage Barrier
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New} {D : Bool}

open Stage.RecoveryWindow
/-- In the actual span there has been no reentry. Take a front
subwindow just long enough for the inward marking deadline. -/
theorem LongCollapse.meeting (h₀ : LongCollapse j o c r v l b)
    (site : k < j.s.Q) (grid : m < j.s.Q)
    (inside : if D then k+1 < j.s.Q else 0 < k)
    (step : (m:ℤ) = (k:ℤ)+sign D)
    (early : b ≤ u) (room : u+3200300*j.s.high ≤ t)
    (stop : t ≤ longEnd j.s b)
    (now : belonging j.A o (Nineteen.place j.s o k) t) :
    ∃ z ∈ Set.Icc u (u+3200300*j.s.high), belonging j.A o (Nineteen.place j.s o m) z := by
  obtain ⟨row,dry⟩ := h₀.paid
  have past : ∀ w ∈ Set.Ico b t, closedRow j o (atTime j.h w) :=
    fun w g => row.holds ⟨g.1,g.2.le.trans stop⟩
  have trace := row.traced ⟨early.trans (le_self_add.trans room),stop⟩ now past
  have close := room.trans stop
  have paid := (checked_from h₀.wide).front (le_self_add.trans (h₀.toCollapse.warmup.trans early))
    close (h₀.toCollapse.floor.trans early)
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have all (z : Time) (d : z ∈ Set.Icc u (u+3200300*j.s.high)) : Spread.here j o k z := by
    have mem := (trace z ⟨early.trans d.1,d.2.trans room⟩).1
    exact ⟨mem.2,Doom.raw (j:=j) (k:=k) mem⟩
  have source : MemberRun j.A (Seventeen.baseAt j.A o k) u (u+3200300*j.s.high) :=
    ⟨j.ground,le_self_add,fun z date => (all z date).1,fun z date => paid.checks k site z date⟩
  obtain ⟨z,d,meet⟩ := Slow.contact_in (dir:=D) (paid k site) source le_rfl le_rfl
    (fun t date => (all t date).facing (dir:=D) site inside)
  have next := next_pitch j o step
  have back : near j.A (Seventeen.baseAt j.A o m) (!D) =
      Seventeen.baseAt j.A o k := by rw [←next,opposite_pitch]
  have young : Seventeen.young j.A (Seventeen.baseAt j.A o m) u (u+3200300*j.s.high) :=
    fun _ low high => h₀.young grid _ (early.trans low) (high.trans close)
  have claim := actual_peer (j:= !D) (paid m grid) j.ground (j.protocol (funds j)).table d.1 d.2 young
  rw [back,Bool.not_not] at claim
  unfold Stage.contact at meet
  rw [next] at meet
  have here₀ := all z d
  have member₀ := claim here₀.1 (here₀.facing (dir:=D) site inside) meet
  exact ⟨z,d,here_home (here₀.transmit member₀ meet step)⟩

theorem LongCollapse.missing (h₀ : LongCollapse j o c r v l b)
    (D : Bool) (n : ℕ) (bound : n ≤ j.s.Q)
    (site : k < j.s.Q) (place : (k:ℤ) = Twelve.center j.s-(n:ℤ)*sign D)
    (low : stepDay j.s b n ≤ t) (high : t ≤ longEnd j.s b) :
    ¬belonging j.A o (Nineteen.place j.s o k) t := by
  induction n generalizing k t with
  | zero =>
    have center : k = j.s.Q/2 := by simp only [Nat.cast_zero,zero_mul,sub_zero,Twelve.center] at place;omega
    subst k
    intro now
    have start : b+100*j.s.high ≤ t := le_self_add.trans low
    have time : b+j.s.high ≤ b+100*j.s.high :=
      add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _
    have soon : b+100*j.s.high ≤ spreadEnd j.s b :=
      add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    obtain ⟨short,dry⟩ := h₀.toCollapse.paid
    have row := h₀.paid.1
    have history := row.traced ⟨le_self_add.trans start,high⟩ now
      (fun _ g => row.holds ⟨g.1,g.2.le.trans high⟩)
    exact short.hole time soon dry (history _ ⟨le_self_add,start⟩).1
  | succ n ih =>
    intro here
    have size := stockWidth j
    let m := (Twelve.center j.s-(n:ℤ)*sign D).toNat
    have shape : (m:ℤ) = Twelve.center j.s-(n:ℤ)*sign D ∧ m < j.s.Q ∧
        (if D then k+1 < j.s.Q else 0 < k) ∧ (m:ℤ) = (k:ℤ)+sign D := by
      unfold m
      cases D <;> simp [Twelve.center,sign] at place ⊢ <;> omega
    have room : stepDay j.s b n + 3200300*j.s.high ≤ t := by
      unfold stepDay at low ⊢
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at low
      exact low
    obtain ⟨z,date,mem⟩ := h₀.meeting site shape.2.1 shape.2.2.1 shape.2.2.2
      (le_self_add.trans le_self_add) room high here
    exact ih (by omega) shape.2.1 shape.1 date.1 (date.2.trans (room.trans high)) mem


end
end Gacs.Paper.Frontier.Cradle.Glass.Reset
