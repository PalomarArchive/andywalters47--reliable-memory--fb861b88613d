module

public import Cont32.Color

@[expose] public section

#carry Gacs.Paper.SelfOrg.Transfer Gacs.Paper.SelfOrg.cutoff

/-! The last estimate of §21.4 on a ground. Time is counted in dwell periods. -/
namespace Moved.Gacs.Paper.SelfOrg
open MeasureTheory Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Eleven
open _root_.Gacs.Paper.SelfOrg hiding Image Trial Sample starts wrong Cutoff time_bound power_fit color_power Transfer accuracy LastEstimates remembers WideTarget wide_of_last cutoff
open Carried.Gacs.Paper.SelfOrg
open _root_.Gacs.Strong (Word read line)
open scoped Classical ENNReal
noncomputable section
variable (G : Ground)

section
variable (c : ℝ) (f : Layout) (n : ℕ)
theorem power_fit {t : ℕ} (hc : 1 < c) (hf : Ready f) (h : Cutoff G f n t) :
    Real.log (2*toll f n) + c*Real.log ((t:ℝ)/G.up) < rate c f * (↑(n+1:ℕ)+2)^2 := by
  have k := hf.large
  have b := time_bound G f n hf.funds ((by decide : 2*(C₂+stay) ≤ 2*cost).trans k) h
  have pt : 0 < t := lt_of_le_of_lt (Nat.zero_le _) h.before
  have pu : (0:ℝ) < G.up := by exact_mod_cast G.pos.trans_le G.ordered
  have u := Real.log_le_log (by positivity : 0 < (t:ℝ)/G.up) (show (t:ℝ)/G.up ≤
    (f.R:ℝ)^((n+1)*(n+6)+1) by
      rw [div_le_iff₀ pu,mul_comm]
      exact_mod_cast b)
  rw [Real.log_pow] at u
  have a := area_ge f.large n
  have w : 0 < (cost:ℝ) := by norm_num [cost]
  have z : Real.log (2*toll f n) ≤ rate c f * ↑(n+1:ℕ) := by
    apply (Real.log_le_iff_le_exp (by unfold toll; positivity)).mpr
    rw [toll,← mul_assoc]
    exact overhead_rate c f n hc hf (by exact_mod_cast k)
  have p := (rate_bounds c f hc).1
  apply (add_le_add z (mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ c))).trans_lt
  unfold rate
  push_cast
  have e : 0 < Real.log f.R := by linarith
  have pc : 0 < c := by linarith
  linarith [show 0 < Real.log f.R *
    (c*((n:ℝ)^2+3*n+9) + 17*((n:ℝ)^2+5*n+8)) by positivity]

theorem color_power {t : ℕ} (hc : 1 < c) (hf : Ready f) (h : Cutoff G f n t) :
    toll f n * _root_.Gacs.Adaptive.sigma (rate c f) (n+1) < ((t:ℝ)/G.up)^(-c) := by
  have pt : 0 < t := lt_of_le_of_lt (Nat.zero_le _) h.before
  have pu : (0:ℝ) < G.up := by exact_mod_cast G.pos.trans_le G.ordered
  have a := area_ge f.large n
  have w : 0 < (cost:ℝ) := by norm_num [cost]
  exact _root_.Gacs.Adaptive.time_power (by positivity) (by unfold toll; positivity) (power_fit G c f n hc hf h)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (η q : ℝ)

theorem accuracy {bad : Set Ω} {F : ℕ → Set Ω} {Y : Set Ω} {t : ℕ}
    (hc : 1 < c) (hf : Ready f) {ε : ℝ} (p : 0 < ε) (e : ε ≤ (limit c f)^2)
    (b : Cutoff G f n t) (u : _root_.Gacs.Paper.SelfOrg.Transfer μ f c (limit c f) (ε/(limit c f)^2) n bad F Y) :
    μ.real bad < ((t:ℝ)/G.up)^(-c) + (2*constant c f/limit c f)*ε := by
  have low : bad ⊆ (F 0)ᶜ ∪ (bad ∩ F 0) :=
    fun w h => (em (w ∈ F 0)).elim (fun l => Or.inr ⟨h,l⟩) Or.inl
  have high : (F n)ᶜ ⊆ Yᶜ ∪ (Y \ F n) :=
    fun w h => (em (w ∈ Y)).elim (fun l => Or.inr ⟨l,h⟩) Or.inl
  have a := (measureReal_mono (μ := μ) low).trans (measureReal_union_le _ _)
  have j := (measureReal_mono (μ := μ) high).trans (measureReal_union_le _ _)
  have charges := (startupExit c f hc hf ε p e).2.2.2 n
  linarith [cascade μ f (limit c f) (ε/(limit c f)^2) n F u.steps,u.read,u.persist,
    u.cover.trans_lt (color_power G c f n hc hf b)]
end

variable (b : Bottom) (c : ℝ)

def LastEstimates := ∀ (s : Word 1) (η : ℝ), 0 < η → η ≤ limit c b.plan →
  ∀ q : ℝ, 0 < q → q ≤ 1 →
  ∀ P : _root_.Gacs.Paper.Seven.Wide.Noise (G.raw b.q), Seven.Nearby G b.tr P (q*η^2) →
    ∀ μ : Measure (Seven.Paths (G.raw b.q)), _root_.Gacs.Strong.Rectangles line P.table (G.init (b.init s)) P.rate μ →
      ∀ x t n, Cutoff G b.plan n t →
        ∃ F Y, _root_.Gacs.Paper.SelfOrg.Transfer μ b.plan c η q n (wrong G b s x t) F Y

/-- What Theorem 3.1 says of this rule run on the ground: time is counted in dwell
periods, and the two constants depend on neither the ground nor the noise. -/
def Lasts : Prop :=
  ∀ (s : Word 1) (ε : ℝ), 0 < ε → ε ≤ (limit c b.plan)^2 →
  ∀ P : _root_.Gacs.Paper.Seven.Wide.Noise (G.raw b.q), G.near b.tr P ε →
    ∀ μ : Measure (Seven.Paths (G.raw b.q)), _root_.Gacs.Strong.Rectangles line P.table (G.init (b.init s)) P.rate μ →
      ∀ (x : ℤ) (t : ℕ), 0 < t →
        μ.real {w | read b.color (G.out (w t x)) ≠ s} < ((t:ℝ)/G.up)^(-c) + (2*constant c b.plan/limit c b.plan)*ε

theorem remembers (hc : 1 < c) (hf : Ready b.plan) (h : LastEstimates G b c) : Lasts G b c := by
  obtain ⟨p,l,u,_⟩ := limit_bounds c b.plan
  intro s ε e r P near μ m x t v
  have := m.1
  obtain ⟨n,k⟩ := cutoff G b.plan t v
  obtain ⟨pos,unit,amount,_⟩ := startupExit c b.plan hc hf ε e r
  obtain ⟨F,Y,a⟩ := h s (limit c b.plan) l le_rfl _ pos unit P (G.near_mono near amount.ge) μ m x t n k
  exact accuracy G c b.plan n μ hc hf e r k a

def WideTarget : Prop := ∀ c : ℝ, 1 < c → ∃ b : Bottom, Lasts G b c

theorem wide_of_last (h : ∀ c : ℝ, 1 < c → ∃ B : Bottom, Ready B.plan ∧ LastEstimates G B c) : WideTarget G := by
  intro x p
  obtain ⟨B,hf,m⟩ := h x p
  exact ⟨B,remembers G B x p hf m⟩

end
end Moved.Gacs.Paper.SelfOrg
