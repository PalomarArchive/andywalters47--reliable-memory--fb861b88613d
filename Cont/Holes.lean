module

public import Cont.Onepause
public import Cont.Rootrise
public import Cont.Weakland

/-! **Outside one pause no late cell stands in the way** of a left sender. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o : ℤ} {a N n m₁ : ℕ} {lo : Time}

/-- The length of the pause. -/
def pauseN (j : Stage p d) : ℕ := lateN j+533*(j.s.Q*highN j.s)

/-- The far side of the target, over which a rival row can stand: its arms are watched, and it is dry. -/
def farSide (j : Stage p d) (o : ℤ) (a N : ℕ) (lo : Time) : Prop :=
  ∀ b, o+2*((j.s.Q:ℤ)*j.s.B) ≤ b → b < o+3*((j.s.Q:ℤ)*j.s.B) → armSites j b a N ∧ j.rimClear b lo (date a N)

theorem pause_hole (C : ∀ z, o < z → z < o+3*((j.s.Q:ℤ)*j.s.B) → Clean j z a N) (F : farSide j o a N lo) (early : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (st : ∀ i, i ≤ N → upright j o (date a i))
    (late : 533*(j.s.Q*highN j.s) ≤ m₁) (near : n ≤ m₁+1290000000000*(j.s.Q*highN j.s)) (nN : n ≤ N) :
    ∃ s₁ : Time, ∀ y, o+(j.s.Q:ℤ)*j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ q, date a m₁ ≤ q → q ≤ date a n →
      (q < s₁ ∨ s₁+(pauseN j:Time) ≤ q) → ¬shielded (j.data y q) := by
  let P : ℕ → Prop := fun i => m₁ ≤ i ∧ ∃ y, o+(j.s.Q:ℤ)*j.s.B ≤ y ∧ y < o+2*((j.s.Q:ℤ)*j.s.B) ∧ shielded (j.data y (date a i))
  have at' (y : ℤ) (q : Time) (l : date a m₁ ≤ q) (h : q ≤ date a n) (sh : shielded (j.data y q)) :
      ∃ i, m₁ ≤ i ∧ i ≤ n ∧ date a i ≤ q ∧ q < date a (i+1) ∧ shielded (j.data y (date a i)) := by
    obtain ⟨i,i1,i2,e⟩ := floor_date (j := j) ((date_le.mpr (Nat.zero_le m₁)).trans l)
    have a1 := date_lt.mp (l.trans_lt i2)
    have a2 := date_le.mp (i1.trans h)
    refine ⟨i,by omega,a2,i1,i2,?_⟩
    have : j.data y q = j.data y (date a i) := by unfold Stage.data; rw [e y]
    rwa [← this]
  by_cases ex : ∃ i, P i
  swap
  · push Not at ex
    refine ⟨0,fun y y0 y1 q l h _ sh => ?_⟩
    obtain ⟨i,i0,_,_,_,s⟩ := at' y q l h sh
    exact ex i ⟨i0,y,y0,y1,s⟩
  obtain ⟨f0,y₁,x0,x1,sh₁⟩ := Nat.find_spec ex
  have least := fun i (h : i < Nat.find ex) => Nat.find_min ex h
  generalize Nat.find ex = f at f0 sh₁ least
  refine ⟨date a f,fun y y0 y1 q l h off sh => ?_⟩
  obtain ⟨i,i0,iN,i1,i2,s⟩ := at' y q l h sh
  rcases off with h1|h1
  · exact least i (date_lt.mp (i1.trans_lt h1)) ⟨i0,y,y0,y1,s⟩
  · have g := date_lt.mp ((date_add a f (pauseN j) ▸ h1).trans_lt i2)
    unfold pauseN at g
    exact one_pause C (fun b b0 b1 => (F b b0 b1).1) (fun b b0 b1 => (F b b0 b1).2) early K wide (st _ (by omega)) (by omega)
      (s := f) (n := i) (by omega) (by omega) (by omega) x0 x1 sh₁ y0 y1 s

/-- **The growth window pays for the arm**, with a pause of `pauseN` dates twice and five upper dwells to spare. -/
theorem fill_paid {c v : Time} {W : ℕ} (small : W ≤ pauseN j) (vc : v ≤ c+j.s.high) (n1 : c+(growN j:Time)*j.s.high < date a (n+1)) :
    v+((j.s.Q+2:ℕ):Time)*pace j.M 1+(W:Time)+(W:Time)+5*j.s.high ≤ date a n := by
  have hN := highN_pos j
  have hc : ((highN j.s:ℕ):Time) = j.s.high := high_cast j.s
  have q := (stages j.s).1
  have pe : pace j.M 1 = ((3*growDelay+1440+1:ℕ):Time)*j.s.high := rfl
  have ps := pace_small (c := 1) (by norm_num)
  generalize 3*growDelay+1440+1 = p' at pe ps
  have g : growN j = 300000000000*j.s.Q := rfl
  have w : pauseN j = 102010000533*(j.s.Q*highN j.s) := by
    change 102010000000*(j.s.Q*highN j.s)+533*(j.s.Q*highN j.s) = _
    ring
  have main : (1+(j.s.Q+2)*p'+5)*highN j.s+W+W+1 ≤ growN j*highN j.s := by
    have a1 := Nat.mul_le_mul_left (j.s.Q+2) ps
    have a2 : 1+(j.s.Q+2)*p'+5+204020001066*j.s.Q+1 ≤ growN j := by rw [g]; omega
    have a3 := Nat.mul_le_mul_right (highN j.s) a2
    have e : (1+(j.s.Q+2)*p'+5+204020001066*j.s.Q+1)*highN j.s =
        (1+(j.s.Q+2)*p'+5)*highN j.s+204020001066*(j.s.Q*highN j.s)+highN j.s := by ring
    rw [e] at a3
    omega
  have e : date a (n+1) = date a n+1 := by rw [date_add]; norm_num
  rw [e] at n1
  refine le_of_add_le_add_right (a := 1) (le_trans ?_ n1.le)
  have cast : (((1+(j.s.Q+2)*p'+5)*highN j.s+W+W+1:ℕ):Time) ≤ ((growN j*highN j.s:ℕ):Time) := by exact_mod_cast main
  rw [Nat.cast_mul (growN j),hc] at cast
  refine le_trans ?_ (add_le_add_right cast c)
  rw [pe]
  calc _ ≤ c+j.s.high+((j.s.Q+2:ℕ):Time)*((p':Time)*j.s.high)+(W:Time)+(W:Time)+5*j.s.high+1 := by gcongr
    _ = _ := by push_cast; rw [hc]; ring

end
end Gacs.Paper.SteadyBirth
