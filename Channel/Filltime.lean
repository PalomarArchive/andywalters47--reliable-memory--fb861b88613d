module

public import Channel.Plot

/-! CLAUDE_1, 24 December 2026. §21.4. **The filled gap in the real dates.** Two rows stand from S to H on a dry zone, with K pitches and a rest
between them. From L on, a fixed multiple of Q upper dwells after S, one arm covers the K pitches. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000

variable {p : Design} {d : ℝ} {j : Stage p d} {x y e r : ℤ} {a n s m K : ℕ} {lo S L H t : Time}

/-- Two rows on a dry zone with K pitches between them. -/
structure Rowpair (j : Stage p d) (x e r : ℤ) (K : ℕ) (lo S L H : Time) : Prop where
  fund : funded j.s
  K4 : 4096 ≤ j.s.plan.K
  R : 10000000000000000 ≤ j.s.plan.R
  wide : 160000000000000000 ≤ j.s.Q
  start : lo+57000000*j.s.high ≤ S
  dry : ∀ w, 10*x-31*(j.s.next.B:ℤ) ≤ 10*w → 10*w < 10*x+41*(j.s.next.B:ℤ) → ∀ t, lo < t+3*j.s.high →
    t ≤ H+3*j.s.high → j.h w t ∉ j.L.L.bad
  left : x-2*(j.s.next.B:ℤ) ≤ e
  right : r ≤ x+2*(j.s.next.B:ℤ)
  inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r
  full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B
  few : K < j.s.Q
  rowE : ∀ t, S ≤ t → t ≤ H → Nineteen.cohort j.r j.h e t
  rowR : ∀ t, S ≤ t → t ≤ H → Nineteen.cohort j.r j.h r t
  lead : S+3000000000000000*((j.s.Q*highN j.s:ℕ):Time) ≤ L
  LH : L ≤ H
  lowE : ∀ t, S ≤ t → t ≤ H → heightAt j e (j.s.Q-1) t ≤ growAt j.s
  lowR : ∀ t, S ≤ t → t ≤ H → heightAt j r 0 t ≤ growAt j.s

theorem heal_size : Chan.healN ≤ 3000000000 := by decide

/-- The state stays from one lower dwell to the next. -/
theorem data_floor (j : Stage p d) (y : ℤ) (t : Time) : j.data y t = j.data y ((⌊t⌋₊:ℕ):Time) :=
  congrArg (fun s => (j.cell s).2) (floor_state (j := j) y t)

/-- **The strip of dates** on which the theorems about the gap work. -/
theorem Rowpair.strip (G : Rowpair j x e r K lo S L H) : ∃ a n s, Gap j e r a n ∧ Upstand j e lo a (43*highN j.s) n ∧
    Upstand j r lo a (43*highN j.s) n ∧ Ext.clearN j ≤ s ∧ bareN j ≤ s ∧ 43*highN j.s+2818*highN j.s ≤ s ∧
    (∀ i, i ≤ n → S ≤ date a i ∧ date a i ≤ H) ∧ (∀ i, s ≤ i → L ≤ date a i+4000000000*((j.s.Q*highN j.s:ℕ):Time)) ∧
    date a (s+4*highN j.s)+((K+1:ℕ):Time)*((Chan.healN:ℕ)*j.M.P.upper) ≤ ((⌊L⌋₊:ℕ):Time) ∧ ((⌊H⌋₊:ℕ):Time) = date a n := by
  have B := wide_body j
  have h1 := highN_pos j
  have F := G.fund
  have few := G.few
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  have hX : 160000000000000000*highN j.s ≤ X := by rw [eX]; exact Nat.mul_le_mul_right _ G.wide
  have cl : Ext.clearN j ≤ 4000000000000*X := by rw [eX]; exact clear_size F (by rw [← eX]; omega)
  have ba : bareN j ≤ 2000000000000000*X := by rw [eX]; exact bare_le F G.wide
  have wu : warmup j = 50*highN j.s := rfl
  obtain ⟨V,eV⟩ : ∃ V, V = (K+1)*(Chan.healN*highN j.s) := ⟨_,rfl⟩
  have hV : V ≤ 3000000000*X := by
    rw [eV,eX]
    calc (K+1)*(Chan.healN*highN j.s) ≤ j.s.Q*(3000000000*highN j.s) :=
          Nat.mul_le_mul few (Nat.mul_le_mul_right _ heal_size)
      _ = 3000000000*(j.s.Q*highN j.s) := by ring
  have lead := G.lead
  rw [← eX] at lead ⊢
  obtain ⟨b,hb⟩ : ∃ b, b = ⌈S⌉₊ := ⟨_,rfl⟩
  have b0 : S ≤ (b:Time) := by rw [hb]; exact Nat.le_ceil S
  have b1 : (b:Time) < S+1 := by rw [hb]; exact Nat.ceil_lt_add_one zero_le
  have lh : ⌊L⌋₊ ≤ ⌊H⌋₊ := Nat.floor_le_floor G.LH
  have Lf : L < ((⌊L⌋₊:ℕ):Time)+1 := Nat.lt_floor_add_one L
  have Hf : ((⌊H⌋₊:ℕ):Time) ≤ H := Nat.floor_le zero_le
  generalize ⌊L⌋₊ = l at *
  generalize ⌊H⌋₊ = h at *
  have big : b+3000000000000000*X < l+2 := by
    have : ((b+3000000000000000*X:ℕ):Time) < ((l+2:ℕ):Time) := by
      push_cast
      rify at b1 lead Lf ⊢
      linarith only [b1,lead,Lf]
    exact_mod_cast this
  have warm : 6*highN j.s ≤ b := by
    have h2 : ((57000000*highN j.s:ℕ):Time) ≤ b := by
      refine le_trans (le_trans (le_of_eq ?_) (le_add_self (a := 57000000*j.s.high) (b := lo))) (G.start.trans b0)
      push_cast; rw [high_cast]
    have h3 : 57000000*highN j.s ≤ b := by exact_mod_cast h2
    omega
  obtain ⟨M,hM⟩ : ∃ M, h = b+M := ⟨h-b,by omega⟩
  have dM : date b M = (h:Time) := by unfold date; rw [hM]
  have P : Plot j x b M lo := by
    refine ⟨F,warm,G.start.trans (by unfold date; simpa using b0),fun w w1 w2 t t1 t2 => G.dry w w1 w2 t t1 (t2.trans (add_le_add_left ?_ _))⟩
    rw [dM]; exact Hf
  have inS (i : ℕ) (iM : i ≤ M) : S ≤ date b i ∧ date b i ≤ H := by
    refine ⟨b0.trans ?_,le_trans ?_ (dM.le.trans Hf)⟩
    · unfold date; exact_mod_cast Nat.le_add_right b i
    · exact date_le.mpr iM
  have Kn : (0:ℤ) ≤ (K:ℤ)*j.s.B := mul_nonneg (by positivity) B.1.le
  have KQ : ((K:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast few) B.1.le
  have g1 := G.left
  have g2 := G.right
  have g3 := G.inside
  have g4 := G.full
  have b3 := B.2.2
  obtain ⟨n,hn⟩ : ∃ n, M = highN j.s+n := ⟨M-highN j.s,by omega⟩
  have upE (i : ℕ) (iM : i ≤ M) : whole j e b i := whole_of_cohort (G.rowE _ (inS i iM).1 (inS i iM).2)
  have upR (i : ℕ) (iM : i ≤ M) : whole j r b i := whole_of_cohort (G.rowR _ (inS i iM).1 (inS i iM).2)
  have E := P.upstand G.K4 G.R G.wide (z := e) (n := n) g1 (by omega) upE hn.ge
  have R := P.upstand G.K4 G.R G.wide (z := r) (n := n) (by omega) g2 upR hn.ge
  have P' := P.part (m := highN j.s) (n := n) hn.ge
  obtain ⟨s,hs⟩ : ∃ s, l = b+highN j.s+s+4*highN j.s+V := ⟨l-(b+highN j.s+4*highN j.s+V),by omega⟩
  refine ⟨b+highN j.s,n,s,⟨G.wide,by omega,by linarith,by linarith,fun z z1 z2 => P'.clean (by linarith) (by linarith),?_,?_⟩,E,R,by omega,by omega,by omega,
    ?_,?_,?_,?_⟩
  · intro i iN; rw [date_shift]; exact (upE _ (by omega)).upright
  · intro i iN; rw [date_shift]; exact (upR _ (by omega)).upright
  · intro i iN; rw [date_shift]; exact inS _ (by omega)
  · intro i si
    refine Lf.le.trans ?_
    have : l+1 ≤ (b+highN j.s+i)+4000000000*X := by omega
    unfold date
    exact_mod_cast this
  · refine le_of_eq ?_
    rw [show j.M.P.upper = ((highN j.s:ℕ):Time) from (high_cast j.s).symm,hs,eV]
    unfold date
    push_cast; ring
  · unfold date; rw [hM,hn]; congr 1; omega

/-- **From any start the gap is filled by the left row**, if its end cell is in the work ages. -/
theorem Rowpair.right_arm (G : Rowpair j x e r K lo S L H)
    (work : ∀ t, L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time) → t ≤ H → K+2 ≤ heightAt j e (j.s.Q-1) t ∧ heightAt j e (j.s.Q-1) t ≤ j.s.compute)
    (Lt : L ≤ t) (tH : t ≤ H) (m : ℕ) (mK : m < K) :
    j.M.L.present (j.h (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) t) ∧ (j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) t).kind = .channel true ∧
      siblings (j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) t).core.val (j.data (rootAt j e+(m:ℤ)*j.s.B) t).core.val false ∧
      ((j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) t).core.val.addr.val:ℤ) = j.s.Q+m := by
  obtain ⟨a,n,s,g,E,R,cl,ca,h0,inS,late,room,top⟩ := G.strip
  have Q1 := (stages j.s).1
  have eQ : endAddr j.s true = ((j.s.Q-1:ℕ):ℤ) := by unfold endAddr; simp only [ite_true]; omega
  have low := fun i iN => G.lowE _ (inS i iN).1 (inS i iN).2
  have lowr := fun i iN => G.lowR _ (inS i iN).1 (inS i iN).2
  have tl : ((⌊L⌋₊:ℕ):Time) ≤ ((⌊t⌋₊:ℕ):Time) := by exact_mod_cast Nat.floor_le_floor Lt
  have th : ((⌊t⌋₊:ℕ):Time) ≤ date a n := by rw [← top]; exact_mod_cast Nat.floor_le_floor tH
  have w := g.fills_right (stageLaw j) rfl E R G.inside G.full cl ca h0 (by omega) le_rfl (by rw [eQ]; exact low) lowr
    (by rw [eQ]; exact fun i si iN => work _ (late i si) (inS i iN).2) (room.trans (tl.trans th)) _ (room.trans tl) th m mK
  have hf := floor_state (j := j) (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) t
  change j.h _ _ = j.h _ _ at hf
  rw [data_floor,data_floor j (rootAt j e+(m:ℤ)*j.s.B),hf]
  exact w

/-- **From any start the gap is filled by the right row**, if its first cell is in the work ages and the left row is past them. -/
theorem Rowpair.left_arm (G : Rowpair j x e r K lo S L H)
    (work : ∀ t, L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time) → t ≤ H → K+2 ≤ heightAt j r 0 t ∧ heightAt j r 0 t ≤ j.s.compute)
    (past : ∀ t, S ≤ t → t ≤ H → ∀ k < j.s.Q, j.s.compute+269*j.s.Q < heightAt j e k t)
    (Lt : L ≤ t) (tH : t ≤ H) (m : ℕ) (mK : m < K) :
    j.M.L.present (j.h (r-((m+1:ℕ):ℤ)*j.s.B) t) ∧ (j.data (r-((m+1:ℕ):ℤ)*j.s.B) t).kind = .channel false ∧
      siblings (j.data (r-((m+1:ℕ):ℤ)*j.s.B) t).core.val (j.data (r-(m:ℤ)*j.s.B) t).core.val true ∧
      ((j.data (r-((m+1:ℕ):ℤ)*j.s.B) t).core.val.addr.val:ℤ) = -((m:ℤ)+1) := by
  obtain ⟨a,n,s,g,E,R,cl,ca,h0,inS,late,room,top⟩ := G.strip
  have Q1 := (stages j.s).1
  have eQ : endAddr j.s true = ((j.s.Q-1:ℕ):ℤ) := by unfold endAddr; simp only [ite_true]; omega
  have low := fun i iN => G.lowE _ (inS i iN).1 (inS i iN).2
  have lowr := fun i iN => G.lowR _ (inS i iN).1 (inS i iN).2
  have tl : ((⌊L⌋₊:ℕ):Time) ≤ ((⌊t⌋₊:ℕ):Time) := by exact_mod_cast Nat.floor_le_floor Lt
  have th : ((⌊t⌋₊:ℕ):Time) ≤ date a n := by rw [← top]; exact_mod_cast Nat.floor_le_floor tH
  have w := g.fills_left (stageLaw j) rfl E R G.inside G.full cl ca h0 (by omega) le_rfl (by rw [eQ]; exact low) lowr
    (fun i si iN => work _ (late i si) (inS i iN).2) (fun i _ iN k k0 kQ => by
      obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le k0
      exact past _ (inS i iN).1 (inS i iN).2 k (by exact_mod_cast kQ)) (room.trans (tl.trans th)) _ (room.trans tl) th m mK
  have hf := floor_state (j := j) (r-((m+1:ℕ):ℤ)*j.s.B) t
  change j.h _ _ = j.h _ _ at hf
  rw [data_floor,data_floor j (r-(m:ℤ)*j.s.B),hf]
  exact w

end
end Gacs.Paper.SteadyBirth
#print axioms Gacs.Paper.SteadyBirth.Rowpair.right_arm
#print axioms Gacs.Paper.SteadyBirth.Rowpair.left_arm
