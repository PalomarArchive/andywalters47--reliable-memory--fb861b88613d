module

public import Race.Rules

/-! §21.11. A round has only few wants, whatever the scale. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
open Race.Dates (many spent)
variable {g : Goal}

namespace Spot
variable {p : Spot g} {J C : ℕ} {x : ℝ} {w : Sample (installed g).base} {hw : w ∈ p.waits} {κ l ρ a : ℕ} {y o : ℤ}

/-- All calls of one size in a box, as a finite set. -/
theorem box_calls (seed : Seeded) (X T S κ : ℕ) (z : ℤ) : ∃ I : Finset (ℤ × ℕ), I.card ≤ (24*X+4)*(8000*T+3) ∧
    ∀ y l, p.call w hw κ y l → (l:Time) ≤ p.stop → |y-z| ≤ X*(4^κ*p.body':ℕ) → S ≤ l → l ≤ S+T*((installed g).plan.R*4^κ*p.hi) → (y,l) ∈ I := by
  let A : Set (ℤ × ℕ) := {i | p.call w hw κ i.1 i.2 ∧ (i.2:Time) ≤ p.stop ∧ |i.1-z| ≤ X*(4^κ*p.body':ℕ) ∧ S ≤ i.2 ∧ i.2 ≤ S+T*((installed g).plan.R*4^κ*p.hi)}
  have bound (I : Finset (ℤ × ℕ)) (h : ∀ i ∈ I, i ∈ A) : I.card ≤ (24*X+4)*(8000*T+3) :=
    few_calls seed I X T S z (fun i k => (h i k).1) (fun i k => (h i k).2.1) (fun i k => (h i k).2.2.1) (fun i k => (h i k).2.2.2)
  have fin : A.Finite := by
    by_contra inf
    obtain ⟨I,h1,h2⟩ := Set.Infinite.exists_subset_card_eq inf ((24*X+4)*(8000*T+3)+1)
    have := bound I fun i k => h1 k
    omega
  exact ⟨fin.toFinset,bound _ fun i k => fin.mem_toFinset.mp k,fun y l h1 h2 h3 h4 h5 => fin.mem_toFinset.mpr ⟨h1,h2,h3,h4,h5⟩⟩

/-- Requests at such places. -/
def asks (I : Finset (ℤ × ℕ)) : Finset Lift21.Request :=
  (Finset.univ ×ˢ I).image fun i : Bool × (ℤ × ℕ) => (i.1,i.2.1,((i.2.2:ℕ):Time))

theorem asks_card (I : Finset (ℤ × ℕ)) : (asks I).card ≤ 2*I.card := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]; simp

theorem asks_mem {I : Finset (ℤ × ℕ)} (h : (y,l) ∈ I) (b : Bool) : (b,y,((l:ℕ):Time)) ∈ asks I :=
  Finset.mem_image.mpr ⟨(b,y,l),Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

def f₂ : ℕ := (24*96400+4)*(8000*6804+3)
def f₁ : ℕ := (24*(6*4^24)+4)*(8000*(70201*4^24)+3)

theorem clk_floor {s d : ℝ} (s0 : 0 ≤ s) (d0 : 0 ≤ d) {T N : ℕ} (hT : d*(installed g).plan.R*p.hi/8+1 ≤ (T*N:ℕ)) (h : (l:Time) ≤ p.clk (s+d)) :
    l ≤ ⌊p.clk s⌋₊+T*N := by
  have h1 : (l:ℝ) ≤ (s+d)*p.beat := by
    rw [←clk_coe (by positivity)]; exact_mod_cast h
  have h2 : ((p.clk s:Time):ℝ) < ⌊p.clk s⌋₊+1 := by exact_mod_cast Nat.lt_floor_add_one (p.clk s)
  rw [clk_coe s0] at h2
  have h3 : d*p.beat = d*(installed g).plan.R*p.hi/8 := by unfold beat; ring
  have : (l:ℝ) ≤ (⌊p.clk s⌋₊+T*N:ℕ)+1 - 1 := by
    push_cast at hT ⊢; linarith
  rw [add_sub_cancel_right] at this
  exact_mod_cast this

/-- The calls of an attempt are few. -/
theorem few_tolls (seed : Seeded) (o : ℤ) (J : Job) (t0 : 0 ≤ J.t) (cap : p.clk (J.t+13602*4^J.ρ) ≤ p.stop) :
    ∃ S : Finset Lift21.Request, S.card ≤ 4*f₂ ∧ ∀ κ y l b, p.toll w hw o J κ y l → (b,y,((l:ℕ):Time)) ∈ S := by
  have R := Rbig g
  have H := hiR (p:=p)
  obtain ⟨I₁,c₁,m₁⟩ := box_calls (w:=w) (hw:=hw) seed 96400 6804 ⌊p.clk J.t⌋₊ J.ρ (p.star w hw o J)
  obtain ⟨I₂,c₂,m₂⟩ := box_calls (w:=w) (hw:=hw) seed 96400 6804 ⌊p.clk J.t⌋₊ (J.ρ-1) (p.star w hw o J)
  refine ⟨asks I₁ ∪ asks I₂,?_,fun κ y l b G => ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := asks_card I₁
    have h2 := asks_card I₂
    unfold f₂; omega
  have lStop : (l:Time) ≤ p.stop := ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans G.hi).trans cap
  have S : ⌊p.clk J.t⌋₊ ≤ l := Nat.floor_le_of_le ((clk_mono (by have := four1 J.ρ; linarith)).trans G.lo)
  have near : |(y:ℝ)-p.star w hw o J| ≤ 24100*4^J.ρ*p.body' := G.close
  have body : (0:ℝ) ≤ p.body' := Nat.cast_nonneg _
  have late {κ : ℕ} (hκ : (4:ℝ)^J.ρ ≤ 4*4^κ) : l ≤ ⌊p.clk J.t⌋₊+6804*((installed g).plan.R*4^κ*p.hi) := by
    refine clk_floor (p:=p) t0 (by positivity) ?_ ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans G.hi)
    push_cast
    have h1 : (4:ℝ)^J.ρ*((installed g).plan.R*p.hi) ≤ 4*4^κ*((installed g).plan.R*p.hi) := mul_le_mul_of_nonneg_right hκ (by positivity)
    have h2 : (1:ℝ) ≤ 4^κ*((installed g).plan.R*p.hi) := by
      have a1 : (1:ℝ) ≤ (installed g).plan.R*p.hi := by nlinarith
      nlinarith [four1 κ]
    linarith
  have place {κ : ℕ} (hκ : (4:ℝ)^J.ρ ≤ 4*4^κ) : |y-p.star w hw o J| ≤ (96400:ℕ)*(4^κ*p.body':ℕ) := by
    have h1 := mul_le_mul_of_nonneg_right hκ body
    have : |(y:ℝ)-p.star w hw o J| ≤ 96400*(4^κ*p.body') := by linarith
    exact_mod_cast this
  rcases G.size with e|e
  · subst e
    have k : (4:ℝ)^J.ρ ≤ 4*4^J.ρ := by have := four1 J.ρ; linarith
    exact Finset.mem_union_left _ (asks_mem (m₁ y l G.call lStop (place k) S (late k)) b)
  · obtain rfl : κ = J.ρ-1 := by omega
    have k : (4:ℝ)^J.ρ ≤ 4*4^(J.ρ-1) := by rw [←pow_succ',e]
    exact Finset.mem_union_right _ (asks_mem (m₂ y l G.call lStop (place k) S (late k)) b)

variable (F : p.Fits J C x)
include F

theorem job_cap (h : ρ < p.low) (ha : a < many (p.quick J) C (2*ρ)) :
    0 ≤ (p.job J C x ρ a).t ∧ p.clk ((p.job J C x ρ a).t+13602*4^(p.job J C x ρ a).ρ) ≤ p.stop := by
  refine ⟨F.t₁0.trans (F.from₁ ρ a),((clk_mono ?_).trans (tJ_end F)).trans F.endStop⟩
  have := F.till h (a:=a+1) ha
  rw [F.next] at this
  exact this

theorem few_climb (seed : Seeded) (i : ℕ × ℕ) :
    ∃ S : Finset Lift21.Request, S.card ≤ 4*f₂ ∧ ∀ r, p.plan J C x w hw (some i) r → r ∈ S := by
  obtain ⟨ρ,a⟩ := i
  by_cases ok : ρ ≤ p.quick J ∧ a < many (p.quick J) C (2*ρ)
  · have c := job_cap F (lt_of_le_of_lt ok.1 F.quickLow) ok.2
    obtain ⟨S,h1,h2⟩ := few_tolls (w:=w) (hw:=hw) seed (p.base x w hw) (p.job J C x ρ a) c.1 c.2
    refine ⟨S,h1,fun ⟨b,y,t⟩ h => ?_⟩
    obtain ⟨κ,l,rfl,_,_,G,_⟩ := h
    exact h2 κ y l b G
  · refine ⟨∅,by simp,fun ⟨b,y,t⟩ h => ?_⟩
    obtain ⟨κ,l,rfl,h1,h2,_⟩ := h
    exact (ok ⟨h1,h2⟩).elim

theorem few_large (seed : Seeded) (κ : ℕ) :
    ∃ S : Finset Lift21.Request, S.card ≤ 2*f₁ ∧ ∀ y l b, p.large x w hw κ y l → (b,y,((l:ℕ):Time)) ∈ S := by
  obtain ⟨I,c,m⟩ := box_calls (w:=w) (hw:=hw) seed (6*4^24) (70201*4^24) ⌊p.clk x⌋₊ κ (p.post w)
  refine ⟨asks I,(asks_card I).trans (Nat.mul_le_mul_left 2 c),fun y l b G => asks_mem (m y l G.call ?_ ?_ (Nat.floor_le_of_le G.lo) ?_) b⟩
  · exact ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans G.hi).trans F.endStop
  · have h1 : 5*((installed g).lev p.n).Q < 4^p.top := sizeRank_le.mp le_rfl
    have h2 : 4^p.top ≤ 4^24*4^κ := by rw [F.lowEq,pow_add,mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) G.size)
    refine G.close.trans ?_
    rw [big_eq]
    have : 30*(((installed g).lev p.n).Q*p.body') ≤ 6*4^24*(4^κ*p.body') := by
      calc _ = 6*(5*((installed g).lev p.n).Q)*p.body' := by ring
        _ ≤ 6*(4^24*4^κ)*p.body' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h1.le.trans h2))
        _ = _ := by ring
    exact_mod_cast this
  · refine clk_floor (p:=p) (d:=351*p.lagU) F.x0 (by unfold lagU; positivity) ?_ ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans G.hi)
    have R := Rbig g
    have H := hiR (p:=p)
    have h1 : (4:ℝ)^p.low ≤ 4^κ := pow_le_pow_right₀ (by norm_num) G.size
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ (installed g).plan.R*p.hi)
    have h3 : (1:ℝ) ≤ 4^κ*((installed g).plan.R*p.hi) := by
      have a1 : (1:ℝ) ≤ (installed g).plan.R*p.hi := by nlinarith
      nlinarith [four1 κ]
    rw [F.lagEq]
    push_cast
    linarith

/-- The finish has few wants. -/
theorem few_ends (seed : Seeded) : ∃ S : Finset Lift21.Request, S.card ≤ 4*J*f₂+50*f₁ ∧ ∀ r, p.plan J C x w hw none r → r ∈ S := by
  have pos ρ : 0 < many (p.quick J) C (2*ρ) := Race.Dates.many_pos F.many' _
  have ql := F.quickLow
  have p4 := four1 p.low
  have mid : ∀ ρ, ∃ S : Finset Lift21.Request, S.card ≤ 4*f₂ ∧ (ρ < p.low → ∀ κ y l b, p.toll w hw (p.base x w hw) (p.job J C x ρ 0) κ y l → (b,y,((l:ℕ):Time)) ∈ S) := by
    intro ρ
    by_cases h : ρ < p.low
    · have c := job_cap F h (pos ρ)
      obtain ⟨S,h1,h2⟩ := few_tolls (w:=w) (hw:=hw) seed (p.base x w hw) (p.job J C x ρ 0) c.1 c.2
      exact ⟨S,h1,fun _ => h2⟩
    · exact ⟨∅,by simp,fun k => (h k).elim⟩
  choose A a1 a2 using mid
  obtain ⟨S,s1,s2⟩ := few_tolls (w:=w) (hw:=hw) seed (p.base x w hw) (p.bridge x)
    (by have := F.t₁0; change 0 ≤ p.t₁ x+_; linarith) ((clk_mono F.jump).trans F.endStop)
  choose D d1 d2 using fun κ => few_large (w:=w) (hw:=hw) F seed κ
  refine ⟨((Finset.Ioo (p.quick J) p.low).biUnion A ∪ S) ∪ (Finset.Icc p.low p.top).biUnion D,?_,fun ⟨b,y,t⟩ h => ?_⟩
  · have b1 : ((Finset.Ioo (p.quick J) p.low).biUnion A).card ≤ (J-25)*(4*f₂) := by
      refine (Finset.card_biUnion_le_card_mul _ _ (4*f₂) fun ρ _ => a1 ρ).trans (Nat.mul_le_mul_right _ ?_)
      rw [Nat.card_Ioo]; have := F.lowEq; have := F.deep; unfold quick; omega
    have b2 : ((Finset.Icc p.low p.top).biUnion D).card ≤ 25*(2*f₁) := by
      refine (Finset.card_biUnion_le_card_mul _ _ (2*f₁) fun κ _ => d1 κ).trans (Nat.mul_le_mul_right _ ?_)
      rw [Nat.card_Icc]; have := F.lowEq; omega
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_)
    have : (J-25)*(4*f₂)+4*f₂ ≤ 4*J*f₂ := by
      have : J-25+1 ≤ J := by have := F.steep; omega
      calc _ = (J-25+1)*(4*f₂) := by ring
        _ ≤ J*(4*f₂) := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    omega
  · obtain ⟨κ,l,rfl,h⟩ := h
    cases h with
    | middle ρ h1 h2 h3 =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ρ,Finset.mem_Ioo.mpr ⟨h1,h2⟩,a2 ρ h2 κ y l _ h3⟩))
    | bridge h1 h2 => exact Finset.mem_union_left _ (Finset.mem_union_right _ (s2 κ y l _ h2))
    | large h1 =>
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨κ,Finset.mem_Icc.mpr ⟨h1.size,?_⟩,d2 κ y l _ h1⟩)
      obtain ⟨s,_,L,_,_,_,rk⟩ := h1.call.shown
      rw [←rk]
      exact sizeRank_mono (tag_width_le (L:=L) s)
end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.few_ends
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.few_climb
