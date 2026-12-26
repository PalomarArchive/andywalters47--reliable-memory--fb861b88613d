module

public import Channel.Filled

/-! §21.4. **The three cases together.** Two bodies stand with a short gap between them for a little more than two periods.
Then for some time the arm of one of them covers the gap. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

/-- One period, with room for the arms to end. -/
def turnV {p : Design} {d : ℝ} (j : Stage p d) : ℕ := (132*j.s.U+10000000000000000*j.s.Q)*highN j.s

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e r : ℤ} {a N K m w₀ : ℕ} {lo lo' lc lc' : Time}

theorem Gap.filled (L : Law j.s j.M) (cell : L.cell = j.cell) (G : Gap j e r a N) (E : Upstand j e lo a w₀ N) (R : Upstand j r lo' a w₀ N)
    (inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r) (full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B)
    (cE : j.clearBand e lc (splitEnd j.s (date a N))) (c0 : lc ≤ date a 0)
    (cR : j.clearBand r lc' (splitEnd j.s (date a N))) (c0' : lc' ≤ date a 0)
    (h : w₀+2819*highN j.s ≤ m) (late : j.s.Q*(266*highN j.s) ≤ m) (room : m+2*turnV j+3000000000000000000*(j.s.Q*highN j.s) ≤ N) :
    ∃ t u, date a m ≤ t ∧ t+fillT j ≤ u ∧ u ≤ date a N ∧ ((∀ q, t ≤ q → q ≤ u → coversLeft j e K q) ∨ ∀ q, t ≤ q → q ≤ u → coversRight j r K q) := by
  have two := two_le j
  have H := highN_pos j
  have L0 := E.late
  have wide := E.wide
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have ⟨v1,v2⟩ := vast E.C.fund E.R E.K
  have gp := grow_place E.C.fund
  have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have rat := ratio j.s
  have bare := bare_le E.C.fund wide
  have cl := clear_le E.C.fund
  have KQ : K+1 ≤ j.s.Q := by
    have := G.short
    have : ((K:ℤ))*j.s.B < (j.s.Q:ℤ)*j.s.B := by linarith
    have := lt_of_mul_lt_mul_right this B0.le
    omega
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  have hX : 160000000000000000*highN j.s ≤ X := by rw [eX]; exact Nat.mul_le_mul_right _ wide
  have XL : 2*X ≤ 3*(j.s.Q*lowN j.s) := by
    have := Nat.mul_le_mul_left j.s.Q (show 2*highN j.s ≤ 3*lowN j.s by omega)
    have e1 : j.s.Q*(2*highN j.s) = 2*X := by rw [eX]; ring
    have e2 : j.s.Q*(3*lowN j.s) = 3*(j.s.Q*lowN j.s) := by ring
    omega
  rw [← eX] at room bare cl
  have V1 : rollN j ≤ turnV j := by
    obtain ⟨u,hu⟩ : ∃ u, j.s.U = u+1402*j.s.Q := ⟨j.s.U-1402*j.s.Q,by omega⟩
    have e1 : rollN j = 132*(u*highN j.s)+1550*X+1300*highN j.s+passN j := by
      unfold rollN; rw [hu,Nat.add_sub_cancel,eX]; ring
    have e2 : turnV j = 132*(u*highN j.s)+185064*X+10000000000000000*X := by unfold turnV; rw [hu,eX]; ring
    have e3 : passN j ≤ 3000000000000*X := by
      have t : topN j ≤ 2000000000000*X+2*highN j.s := by
        unfold topN
        have : 132*(j.s.U-2-(growAt j.s-j.s.Q))+737*j.s.Q+2 ≤ 2000000000000*j.s.Q+2 := by omega
        calc _ ≤ (2000000000000*j.s.Q+2)*highN j.s := Nat.mul_le_mul_right _ this
          _ = _ := by rw [eX]; ring
      have t2 : (j.s.Q+1)*(136*highN j.s) = 136*X+136*highN j.s := by rw [eX]; ring
      unfold passN
      omega
    omega
  -- the bald date of r, then the one of e
  obtain ⟨n₂,p1,p2,bald₂,_⟩ := R.bald_ages (m := m) (by omega) late (by change m+turnV j ≤ N; omega)
  change n₂ ≤ m+turnV j at p2
  obtain ⟨n₁,q1,q2,bald₁,q3,ages⟩ := E.bald_ages (m := m+turnV j) (by omega) (by omega) (by change m+turnV j+turnV j ≤ N; omega)
  change n₁ ≤ m+turnV j+turnV j at q2
  have e0 : 0 ≤ endAddr j.s true ∧ endAddr j.s true < j.s.Q := by simp [endAddr]; omega
  obtain ⟨s,hs⟩ : ∃ s, s+3*highN j.s = n₁ := ⟨n₁-3*highN j.s,by omega⟩
  have a1 := ages s (by omega) (by omega) _ e0.1 e0.2
  have a2 := ages n₁ (by omega) (by omega) _ e0.1 e0.2
  -- the turn of e
  have pm : passM j (21000000000000000*j.s.Q+j.s.Q) = 2772000000000001005*X+138*highN j.s := by unfold passM topM; rw [eX]; ring
  obtain ⟨i₀,b1,b2,y₀⟩ := E.turns (m := s) (M := 21000000000000000*j.s.Q) (by omega) (by omega) (by omega) (by omega) (by omega) e0.1 e0.2 a1.1
    (by rw [pm]; omega)
  rw [pm] at b2
  obtain ⟨t,st,ti₀,old,zero⟩ := E.turn (m := s) (i := i₀) (by omega) b1 (by omega) y₀ (by omega) e0.1 e0.2 (by omega)
  have n₁t : n₁ < t := by
    by_contra! no
    have := ages t (by omega) (by omega) _ e0.1 e0.2
    omega
  obtain ⟨t',c1,c2,c3,c4⟩ := E.reset (m := n₁) (n := t) (by omega) n₁t.le (by omega) e0.1 e0.2 (by omega)
  have tt : t'+1 = t := by
    by_contra! ne
    have := old (t'+1) (by omega) (by omega)
    omega
  have far : n₁+9000000000000000*X ≤ t' := by
    by_contra! no
    have e3 : 14000000000000000*j.s.Q*lowN j.s = 14000000000000000*(j.s.Q*lowN j.s) := by ring
    have := E.slow (m := n₁) (n := t') (r := 14000000000000000*j.s.Q) (by omega) c1 (by omega) e0.1 e0.2 (by omega)
    omega
  have pm' : passM j (14000000000*j.s.Q+j.s.Q) = 1848000001005*X+138*highN j.s := by unfold passM topM; rw [eX]; ring
  obtain ⟨i,d1,d2,y⟩ := E.turns (m := t') (M := 14000000000*j.s.Q) (by omega) (by omega) le_rfl (by omega) (by omega) e0.1 e0.2 (by omega)
    (by omega)
  rw [pm'] at d2
  have ti : t ≤ i := by
    by_contra! no
    obtain rfl : i = t' := by omega
    have := y.1 _ e0.1 e0.2
    omega
  obtain ⟨F,hF⟩ : ∃ F, F = i+3000000000000*X := ⟨_,rfl⟩
  by_cases A : ∃ q, s ≤ q ∧ q ≤ F ∧ ripeFlag j e a true q
  · obtain ⟨q,x1,x2,f⟩ := A
    obtain ⟨m',i',z1,yy,_,z2,z3,z4,S,last⟩ := E.flag_stretch cE c0 h late f (by omega) (by rw [← eX]; omega)
    rw [← eX] at z4
    obtain ⟨t,u,w1,w2,w3,w4⟩ := fill_a L cell G E R inside full KQ (by omega) (by omega) yy last z2 z3 (by omega) S f
    exact ⟨t,u,(date_le.mpr z1).trans w1,w2,w3,.inl w4⟩
  push Not at A
  by_cases B : ∃ q, n₁+3000000000000000*X ≤ q ∧ q ≤ i+900000000000*X ∧ ripeFlag j r a false q
  · obtain ⟨q,x1,x2,f⟩ := B
    obtain ⟨m',i',z1,yy,_,z2,z3,z4,S,last⟩ := R.flag_stretch cR c0' h late f (by omega) (by rw [← eX]; omega)
    rw [← eX] at z4
    obtain ⟨t,u,w1,w2,w3,w4⟩ := fill_b L cell G E R inside full KQ (by omega) (by omega) yy last z2 z3 (by omega) S f
      (n₁ := n₁) (by omega) (by omega) (bald₁ n₁ le_rfl (by omega) true) (by rw [← eX]; omega) (fun q' o o' => A q' (by omega) (by omega))
    exact ⟨t,u,(date_le.mpr z1).trans w1,w2,w3,.inr w4⟩
  push Not at B
  have P := pace_le j (K := K+1) (by omega) (by omega)
  have P1 := pace_le j (K := 1) (by omega) (by omega)
  rw [← eX] at P P1
  have ex : (1550*j.s.Q+1302)*highN j.s = 1550*X+1302*highN j.s := by rw [eX]; ring
  obtain ⟨b,bu,cover⟩ := gap_channel L cell G E R inside full (m := s) (n := i+900000000000*X) (n₂ := n₂) (s := n₁+3000000000000000*X)
    (rr := 5000000000000*j.s.Q) (by omega) (fun q o o' => bald₁ q (by omega) (by omega) true) y ti old zero (by omega)
    (by
      have e3 : 5000000000000*j.s.Q*lowN j.s = 5000000000000*(j.s.Q*lowN j.s) := by ring
      omega) (by omega) (by omega) (by omega) (by omega) (bald₂ n₂ le_rfl (by omega) false) (by omega) (by omega) (by omega)
    (fun q o o' => A q o (by omega)) (fun q o o' => B q o o')
    (by
      have e2 : ((K+2:ℕ):Time)*pace j.M 1 = ((K+1:ℕ):Time)*pace j.M 1+((1:ℕ):Time)*pace j.M 1 := by push_cast; ring
      rw [e2,ex]
      refine (add_le_add le_rfl (add_le_add P P1)).trans ?_
      rw [← Nat.cast_add,← date_add]
      exact date_le.mpr (by omega))
  rw [ex] at bu
  refine ⟨max (date a m) b,date a (i+900000000000*X),le_max_left _ _,?_,date_le.mpr (by omega),.inl fun q l u k kK => ?_⟩
  · have b' : max (date a m) b ≤ date a (i+(1550*X+1302*highN j.s)+1300000000*X) := by
      refine max_le (date_le.mpr (by omega)) (bu.trans ?_)
      have := add_le_add (le_refl (date a (i+(1550*X+1302*highN j.s)))) P
      rwa [← date_add (n := 1300000000*X)] at this
    refine (add_le_add b' le_rfl).trans ?_
    unfold fillT
    rw [← date_add,← eX]
    exact date_le.mpr (by omega)
  · obtain ⟨x,_,z⟩ := cover q ((le_max_right _ _).trans l) u k kK
    exact ⟨x,z⟩

end
end Gacs.Paper.SteadyBirth

#print axioms Gacs.Paper.SteadyBirth.Gap.filled
