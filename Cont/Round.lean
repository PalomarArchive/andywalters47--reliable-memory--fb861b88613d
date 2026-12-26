module

public import Cont.Heals

/-! **One round of a whole row.** Whatever its ages and retire bits are, it is whole and young within `roundN`, or it is bare from then on. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N w₀ : ℕ}

/-- The dates of one round. -/
def roundN (j : Stage p d) : ℕ := 2819*highN j.s+rollN j+(cutN j+mendN j)

theorem Window.round (W : Window j z a (warmup j+N)) (T : Thaws j z a (warmup j+N)) (sites : armSites j z a (warmup j+N))
    (S : ∀ x, Ext.Site j (pt j z (exitSite j x)) a (warmup j+N)) (wide : 160000000000000000 ≤ j.s.Q) (late : j.s.Q*(266*highN j.s) ≤ w₀)
    (row : ∀ i, w₀ ≤ i → i ≤ w₀+2819*highN j.s → whole j z a i) (room : w₀+roundN j ≤ warmup j+N) :
    (∃ i, w₀+2819*highN j.s ≤ i ∧ i ≤ w₀+roundN j ∧ young j z a i ∧ ∀ i', i ≤ i'+2819*highN j.s → i' ≤ i → whole j z a i') ∨
      ∀ m, w₀+roundN j ≤ m → m ≤ warmup j+N → bare j z (date a m) := by
  have H := highN_pos j
  have hc := heal_cut (j := j) wide
  have h43 : 43*highN j.s ≤ w₀ := (by nlinarith : 43*highN j.s ≤ j.s.Q*(266*highN j.s)).trans late
  obtain ⟨m₀,hm⟩ : ∃ m₀, m₀ = w₀+2819*highN j.s := ⟨_,rfl⟩
  unfold roundN at *
  by_cases all : ∀ i, w₀ ≤ i → i ≤ m₀+rollN j → whole j z a i
  · left
    obtain ⟨i,x,y,h⟩ := rolls (W.trunc (N' := m₀+rollN j) (by omega)) (m₀ := m₀) (by omega) (by omega) (fun i mi => all i (by omega))
      (fun i mi iN => T w₀ i (by omega) (by omega) fun i' x y => all i' x (by omega))
      (fun b k kQ => site_trunc (sites b k kQ) (by omega)) le_rfl
    exact ⟨i,by omega,by omega,h,fun i' x' y' => all i' (by omega) (by omega)⟩
  push Not at all
  have ex : ∃ i, w₀ ≤ i ∧ i ≤ m₀+rollN j ∧ ¬whole j z a i := all
  obtain ⟨x,y,h⟩ := Nat.find_spec ex
  have before := fun i h => Nat.find_min ex (m := i) h
  generalize Nat.find ex = c at *
  have mc : m₀ < c := by
    by_contra! q
    exact h (row c x (by omega))
  obtain ⟨b,rfl⟩ : ∃ b, c = b+1 := ⟨c-1,by omega⟩
  have rows : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i := fun i wi iN => by
    by_contra q
    exact before i (by omega) ⟨wi,by omega,q⟩
  obtain ⟨x',off⟩ := W.breaks h43 (by omega) (by omega) rows (by omega) h
  rcases W.heals T sites S wide h43 (by omega) (by omega) rows off (by omega) with ⟨i,x,y,yg,wh⟩|bare
  · exact .inl ⟨i,by omega,by omega,yg,fun i' x' y' => wh i' x' y'⟩
  · exact .inr fun m x y => bare m (by omega) y

end
end Gacs.Paper.SteadyBirth
