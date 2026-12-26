module

public import Channel.Hushed
public import Cont.Bandrow
public import Cont.Machinery
public import Cont.Commonflag

/-! §21.4. **The stretch around a date at which the end cell is ripe for growth.** It starts at the last young date before. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i w₀ : ℕ} {lo : Time}

/-- If an age falls, then the cell passed its last age. -/
theorem Upstand.reset (S : Upstand j z lo a w₀ N) (h : w₀+2818*highN j.s ≤ m) (mn : m ≤ n) (nN : n ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (drop : rowAge j z a k n < rowAge j z a k m) : ∃ t, m ≤ t ∧ t < n ∧ rowAge j z a k t+1 = j.s.U ∧ rowAge j z a k (t+1) = 0 := by
  have L := S.late
  induction n, mn using Nat.le_induction with
  | base => exact absurd drop (lt_irrefl _)
  | succ n mn ih =>
    by_cases f : rowAge j z a k n < rowAge j z a k m
    · obtain ⟨t,x,y,w⟩ := ih (by omega) f
      exact ⟨t,x,by omega,w⟩
    · rcases S.W.age_walk (by omega) nN k0 kQ ((S.row n (by omega) (by omega)).claims k0 kQ) ((S.row (n+1) (by omega) nN).claims k0 kQ)
        (S.cold (by omega) (by omega) k k0 kQ) with e|e|e
      · omega
      · omega
      · exact ⟨n,mn,by omega,e.2,e.1⟩

end any

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {a N m q w₀ : ℕ} {lo lc : Time} {D : Bool}

theorem Upstand.flag_stretch (S : Upstand j z lo a w₀ N) (clear : j.clearBand z lc (splitEnd j.s (date a N))) (lc0 : lc ≤ date a 0)
    (h : w₀+2819*highN j.s ≤ m) (late : j.s.Q*(266*highN j.s) ≤ m) (f : ripeFlag j z a D q) (mq : m+rollN j ≤ q)
    (qN : q+2000000000000*(j.s.Q*highN j.s) ≤ N) :
    ∃ m' i, m ≤ m' ∧ young j z a m' ∧ m'+2*highN j.s ≤ i ∧ m' ≤ q ∧ q ≤ i ∧ i ≤ q+2000000000000*(j.s.Q*highN j.s) ∧
      Stretch j z (date a m') (date a i) (j.s.Q/2) ∧ ∀ i', i' ≤ q → young j z a i' → i' ≤ m' := by
  have two := two_le j
  have Q3 := (stages j.s).1
  have H := highN_pos j
  have L := S.late
  have ⟨v1,v2⟩ := vast S.C.fund S.R S.K
  have gp := grow_place S.C.fund
  have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have rat := ratio j.s
  have wide := S.wide
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  have hX : 160000000000000000*highN j.s ≤ X := by rw [eX]; exact Nat.mul_le_mul_right _ wide
  have XL : 2*X ≤ 3*(j.s.Q*lowN j.s) := by
    have := Nat.mul_le_mul_left j.s.Q (show 2*highN j.s ≤ 3*lowN j.s by omega)
    have e1 : j.s.Q*(2*highN j.s) = 2*X := by rw [eX]; ring
    have e2 : j.s.Q*(3*lowN j.s) = 3*(j.s.Q*lowN j.s) := by ring
    omega
  rw [← eX] at qN ⊢
  -- the last young date
  obtain ⟨i₀,z1,z2,y0⟩ := rolls (S.W.trunc (N' := m+rollN j) (by omega)) (m₀ := m) (by omega) late (fun i x y => S.row i (by omega) (by omega))
    (fun i x y => S.cold (by omega) (by omega)) (fun b k kQ => site_trunc (S.A b k kQ) (by omega)) le_rfl
  obtain ⟨m',hm'⟩ : ∃ m', m' = Nat.findGreatest (fun i => young j z a i) q := ⟨_,rfl⟩
  have y : young j z a m' := by rw [hm']; exact Nat.findGreatest_spec (P := fun i => young j z a i) (m := i₀) (by omega) y0
  have mm : m ≤ m' := z1.trans (by rw [hm']; exact Nat.le_findGreatest (by omega) y0)
  have m'q : m' ≤ q := by rw [hm']; exact Nat.findGreatest_le q
  have last : ∀ i, i ≤ q → young j z a i → i ≤ m' := fun i x yi => by rw [hm']; exact Nat.le_findGreatest x yi
  clear hm'
  -- the middle cell at q
  have e0 : 0 ≤ endAddr j.s D ∧ endAddr j.s D < j.s.Q := by cases D <;> simp [endAddr] <;> omega
  obtain ⟨c,hc⟩ : ∃ c : ℤ, c = ((j.s.Q/2:ℕ):ℤ) := ⟨_,rfl⟩
  have c0 : 0 ≤ c ∧ c < j.s.Q := by omega
  have mid (i : ℕ) : (stateRow j.r j.h z (date a i) (j.s.Q/2)).age.val = rowAge j z a c i := by rw [hc]; rfl
  have fl := profile_flat (S.row q (by omega) (by omega)) e0.1 e0.2 (by have := f.1; omega) (by have := f.2.1; omega) j.s.Q le_rfl c c0.1 c0.2
    (abs_le.mpr ⟨by omega,by omega⟩)
  have f1 := f.1
  have f2 := f.2.1
  have pm : passM j (14000000000*j.s.Q+j.s.Q) = 1848000001005*X+138*highN j.s := by unfold passM topM; rw [eX]; ring
  have eL : 3000000000000*j.s.Q*lowN j.s = 1000000000000*(3*(j.s.Q*lowN j.s)) := by ring
  -- the next young date
  obtain ⟨i₁,x1,x2,y1⟩ := S.turns (m := q) (M := 14000000000*j.s.Q) (by omega) (by omega) le_rfl (by omega) (by omega) e0.1 e0.2 (by omega) (by omega)
  rw [pm] at x2
  have qi : q < i₁ := by
    rcases Nat.eq_or_lt_of_le x1 with e|e
    · subst e
      have := y1.1 _ e0.1 e0.2
      omega
    · exact e
  obtain ⟨t,t1,t2,t3,t4⟩ := S.reset (m := q) (n := i₁) (by omega) x1 (by omega) c0.1 c0.2 (by have := y1.1 c c0.1 c0.2; omega)
  -- the stretch
  have ages : ∀ i, m' ≤ i → i ≤ m'+2*highN j.s → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i ≤ j.s.Q+3 := fun i a1 a2 k k0 kQ =>
    S.after (by omega) y (r := 3) (by omega) a1 (by omega) (by
      rcases Nat.lt_or_ge N i with b|b
      · exfalso
        have : m' ≤ q := m'q
        omega
      · exact b) k0 kQ
  have room' : m'+2*highN j.s ≤ N := by omega
  have open' : openingAge j.r j.h z (date a m') := open_loose j _ _ (by
    rw [mid]
    have := y.1 c c0.1 c0.2
    unfold turnN
    omega)
  obtain ⟨hi,s,hi1,_,hi2⟩ := open_ripe (Pending.room_of_width j.s (Assembly.receiver.room g)) S.C (m := m') (by omega)
    (members_of_whole fun i a1 a2 => ⟨S.row i (by omega) (by omega),fun k k0 kQ => by have := ages i a1 a2 k k0 kQ; omega⟩) open'
    (clearBand_mono clear (lc0.trans (lead_date g (by omega))) (FinishSpan.end_later j.s (date a N))) room'
    ⟨date a t,⟨date_le.mpr (by omega),date_le.mpr (by omega)⟩,by unfold belowAt; rw [mid]; omega⟩
  obtain ⟨i',hn⟩ := stretch_date s
  obtain ⟨i,rfl⟩ : ∃ i, i' = a+i := by
    refine ⟨i'-a,?_⟩
    have : a+(m'+2*highN j.s) ≤ i' := by rw [hn] at hi1; unfold date at hi1; exact_mod_cast hi1
    omega
  obtain rfl : hi = date a i := hn
  have i1 := date_le.mp hi1
  have i2 := date_le.mp hi2
  have lateI : j.s.U ≤ rowAge j z a c i+j.s.Q := by
    have : ¬rowAge j z a c i+j.s.Q < j.s.U := by rw [← mid]; exact s.late
    omega
  refine ⟨m',i,mm,y,i1,m'q,?_,?_,s,last⟩
  · by_contra! iq
    obtain ⟨t,a1,a2,a3,a4⟩ := S.reset (m := i) (n := q) (by omega) iq.le (by omega) c0.1 c0.2 (by omega)
    obtain ⟨i₂,b1,b2,yb⟩ := S.turns (m := i) (M := 14000000000*j.s.Q) (by omega) (by omega) le_rfl (by omega) (by omega) c0.1 c0.2 (by omega)
      (by omega)
    rw [pm] at b2
    rcases Nat.lt_or_ge q i₂ with c1|c1
    · have := S.slow (m := t+1) (n := q) (r := 3000000000000*j.s.Q) (by omega) (by omega) (by omega) c0.1 c0.2 (by omega)
      omega
    · have := last i₂ c1 yb
      omega
  · by_contra! iq
    have : rowAge j z a c t+j.s.Q < j.s.U := by
      rw [← mid]; exact s.strip.low (date a t) ⟨date_le.mpr (by omega),date_lt.mpr (by omega)⟩
    omega

end
end Gacs.Paper.SteadyBirth
