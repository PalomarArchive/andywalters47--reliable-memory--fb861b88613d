module

public import Cont.Dirtygap
public import Cont.Bankedgap
public import Cont.Dirtystate
public import Cont.Bankedstate

/-! **A window of five periods has a birth**, when it starts after two periods (`Fullwin.late`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {l : Bool} {s u v q q' W B : ℕ}

namespace Fullwin
variable (O : Fullwin j x o l s)
include O

/-- **From a hit with known bases**: the target is born, or there is another hit in the next two periods, and it has known bases, or it comes early. -/
theorem known_step (c1 : calmOn j x u q) (sq : s ≤ q) (hB : B = 0 ∨ B = bandB j) (k : O.known u q B)
    (last : q+2*ripeN j+132*(B*highN j.s)+13000000000000000*(j.s.Q*highN j.s) ≤ s+5*highN j.s.next-1) :
    ∃ q', q+16*highN j.s ≤ q' ∧ q' < q+2*ripeN j+132*(B*highN j.s)+13000000000000000*(j.s.Q*highN j.s) ∧ struckAt j x q' ∧
      calmOn j x (q+16*highN j.s) q' ∧
      (q' < q+ripeN j+132*(B*highN j.s)+7000000000000000*(j.s.Q*highN j.s) ∨ O.known (q+16*highN j.s) q' 0) := by
  obtain ⟨s1,s2,-,-,-,-,-,-,-⟩ := spans O.fund O.K O.wide
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := bulk O.fund O.K O.R O.wide
  have big := (period_size O.fund O.K).1
  have me : mendsN j = 79*highN j.s+1000000000*(j.s.Q*highN j.s) := rfl
  have bb : 400*bandB j ≤ j.s.U := Nat.mul_div_le _ _
  have e : 132*((B+24000000000000*j.s.Q)*highN j.s) = 132*(B*highN j.s)+3168000000000000*(j.s.Q*highN j.s) := by ring
  have hW : 300*(132*(B*highN j.s)) ≤ ripeN j := by
    rcases hB with rfl|rfl
    · simp
    · exact k5
  have old : 4*(B+24000000030000*j.s.Q) ≤ j.s.U := by rcases hB with rfl|rfl <;> omega
  generalize 132*(B*highN j.s) = W at *
  rcases next_hit j x (q+16*highN j.s) (q+2*ripeN j+W+13000000000000000*(j.s.Q*highN j.s)) with c|⟨q',a1,a2,st,c⟩
  · exact (O.banked_gap c sq (O.banks c1 c (by omega) (by omega) (by omega) old k) e.le hW le_rfl last).elim
  · refine ⟨q',a1,a2,st,c,?_⟩
    rcases Nat.lt_or_ge q' (q+ripeN j+W+7000000000000000*(j.s.Q*highN j.s)) with h|h
    · exact .inl h
    · exact .inr (O.banked_state c sq (O.banks c1 c (by omega) (by omega) (by omega) old k) e.le hW h a2.le (by omega))

/-- **Five periods suffice.** -/
theorem late (l2 : 2*highN j.s.next ≤ s) : False := by
  obtain ⟨s1,s2,-,-,-,-,-,-,-⟩ := spans O.fund O.K O.wide
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := bulk O.fund O.K O.R O.wide
  have nx := high_cast j.s.next
  obtain ⟨u,hu⟩ : ∃ u, u = s-2*highN j.s.next+1 := ⟨_,rfl⟩
  have zero : 132*(0*highN j.s) = 0 := by simp
  have three {q₁ q₂ q₃ : ℕ} (h1 : struckAt j x q₁) (h2 : struckAt j x q₂) (h3 : struckAt j x q₃) (a1 : u ≤ q₁) (d1 : q₁+16*highN j.s ≤ q₂)
      (d2 : q₂+16*highN j.s ≤ q₃) (last : q₃+1 ≤ s+5*highN j.s.next) : q₁+5*highN j.s.next ≤ q₃ :=
    hits_far O.tests h1 h2 h3 (by rw [← nx]; exact_mod_cast (by omega : s < q₁+2*highN j.s.next)) d1 d2 (by rw [← nx]; exact_mod_cast last)
  -- the second hit
  have second {q₁ q₂ B : ℕ} (h1 : struckAt j x q₁) (h2 : struckAt j x q₂) (a1 : u ≤ q₁) (d1 : q₁+16*highN j.s ≤ q₂)
      (c : calmOn j x (q₁+16*highN j.s) q₂) (sq : s ≤ q₂) (hB : B = 0 ∨ B = bandB j) (k : O.known (q₁+16*highN j.s) q₂ B)
      (l1 : q₂+2*ripeN j+132*(B*highN j.s)+13000000000000000*(j.s.Q*highN j.s) ≤ s+5*highN j.s.next-1)
      (l2 : q₂+2*ripeN j+132*(B*highN j.s)+13000000000000000*(j.s.Q*highN j.s) ≤ q₁+5*highN j.s.next) : False := by
    obtain ⟨q₃,d2,b,h3,_,_⟩ := O.known_step c sq hB k l1
    have := three h1 h2 h3 a1 d1 d2 (by omega)
    omega
  have dirty {q₁ q₂ : ℕ} (h1 : struckAt j x q₁) (h2 : struckAt j x q₂) (a1 : u ≤ q₁) (d1 : q₁+16*highN j.s ≤ q₂)
      (l1 : q₂+3*ripeN j+8100000000000000*(j.s.Q*highN j.s) ≤ s+5*highN j.s.next-1)
      (l2 : q₂+3*ripeN j+8100000000000000*(j.s.Q*highN j.s) ≤ q₁+5*highN j.s.next) : False := by
    obtain ⟨v,v1,v2,v3⟩ := most2 (q₂+16*highN j.s+3*ripeN j+8000000000000000*(j.s.Q*highN j.s)) (s+ripeN j+8000000000000000*(j.s.Q*highN j.s))
    rcases next_hit j x (q₂+16*highN j.s) v with c|⟨q₃,d2,b,h3,_⟩
    · exact O.dirty_gap c v1 v2 (by rcases v3 with h|h <;> omega)
    · have := three h1 h2 h3 a1 d1 d2 (by rcases v3 with h|h <;> omega)
      rcases v3 with h|h <;> omega
  -- the first hit
  rcases next_hit j x u (s+ripeN j+8000000000000000*(j.s.Q*highN j.s)) with c|⟨q₁,a1,b1,h1,c1⟩
  · exact O.dirty_gap c (by omega) le_rfl (by omega)
  rcases Nat.lt_or_ge q₁ (s+5000000000000000*(j.s.Q*highN j.s)) with early|mid
  swap
  · -- it comes after the state is known
    have st := O.dirty_state c1 (by omega) mid (.inl (by omega)) (by omega)
    have go (B : ℕ) (hB : B = 0 ∨ B = bandB j) (k : O.known u q₁ B) (l : q₁+4*ripeN j+132*(B*highN j.s)+26100000000000000*(j.s.Q*highN j.s) ≤ s+5*highN j.s.next-1)
        (hW : 300*(132*(B*highN j.s)) ≤ ripeN j) : False := by
      generalize hw : 132*(B*highN j.s) = W at *
      obtain ⟨q₂,d1,b2,h2,c2,h|h⟩ := O.known_step c1 (by omega) hB k (by omega)
      · exact dirty h1 h2 a1 d1 (by omega) (by omega)
      · exact second (B := 0) h1 h2 a1 d1 c2 (by omega) (.inl rfl) h (by omega) (by omega)
    rcases Nat.lt_or_ge (q₁+lowN j.s.next) (s+ripeN j+7000000000000000*(j.s.Q*highN j.s)) with h|h
    · exact go _ (.inr rfl) st.1 (by change _+bandW j+_ ≤ _; omega) k5
    · exact go 0 (.inl rfl) (st.2 h) (by omega) (by omega)
  · -- it comes early
    obtain ⟨v,v1,v2,v3⟩ := most2 (q₁+16*highN j.s+3*ripeN j+8000000000000000*(j.s.Q*highN j.s)) (s+ripeN j+8000000000000000*(j.s.Q*highN j.s))
    rcases next_hit j x (q₁+16*highN j.s) v with c|⟨q₂,d1,b2,h2,c2⟩
    · exact O.dirty_gap c v1 v2 (by rcases v3 with h|h <;> omega)
    by_cases known : q₁+16*highN j.s+2*ripeN j+5000000000000000*(j.s.Q*highN j.s) ≤ q₂ ∧ s+5000000000000000*(j.s.Q*highN j.s) ≤ q₂
    · have st := O.dirty_state c2 known.1 known.2 (by rcases v3 with h|h <;> omega) (by rcases v3 with h|h <;> omega)
      rcases Nat.lt_or_ge (q₂+lowN j.s.next) (s+ripeN j+7000000000000000*(j.s.Q*highN j.s)) with h|h
      · exact second h1 h2 a1 d1 c2 (by omega) (.inr rfl) st.1 (by change _+bandW j+_ ≤ _; omega) (by change _+bandW j+_ ≤ _; omega)
      · exact second (B := 0) h1 h2 a1 d1 c2 (by omega) (.inl rfl) (st.2 h) (by rcases v3 with h|h <;> omega) (by rcases v3 with h|h <;> omega)
    · exact dirty h1 h2 a1 d1 (by omega) (by omega)

end Fullwin
end
end Gacs.Paper.SteadyBirth
