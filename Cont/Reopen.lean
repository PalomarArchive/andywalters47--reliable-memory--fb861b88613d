module

public import Cont.Few
public import Cont.Short

/-! **After a bounded time a row is empty or complete for a long stretch**, although its two special sites may be retired again and
again. A row which closes after a retirement closes early, so there is time before the next retirement. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion.Life
open scoped Classical
noncomputable section

variable {Q : ℤ} {G L H M D N : ℕ} {l : Life Q G L H M D N} {i : ℤ} {n m v : ℕ}

theorem bare_iff : Bare (l.row n).field ↔ ∀ i, ¬l.here n i :=
  ⟨fun h i o => Shape.cell_none.mp (h i) o,fun h i => Shape.cell_none.mpr (h i)⟩

/-- A complete row with a retired site has few gaps. -/
theorem reopened {b : Bool} (q2 : 2 ≤ Q) (s : 4*H ≤ n) (k : n < N) (h : l.full n) (r : l.ret b (n+1)) :
    ¬l.full (n+1) ∧ gaps Q (l.row (n+1)).field ≤ 7 := by
  have po := l.pos; have wi := l.wide
  obtain ⟨u,c,on,off⟩ := l.gone (by omega) r
  have dm : l.died (n+1) (l.mid b) := ⟨u,c,on,off⟩
  have rm := here_range (l := l) (n := n) (.inl (died_on dm))
  have no : ¬l.here (n+1) (l.mid b) := by
    rw [here_next (by omega) k]
    rintro (⟨_,q⟩|⟨w,b⟩)
    · exact q dm
    · exact (l.born b.1 b.2.1 b.2.2).2.1 n (by omega) (by omega) (died_on dm)
  refine ⟨fun f => ?_,?_⟩
  · by_cases e : l.mid b < Q-1
    · exact no (link_here (by omega) (f _ rm.1 e)).1
    · have := (link_here (by omega) (f (l.mid b-1) (by omega) (by omega))).2
      rw [show l.mid b-1+1 = l.mid b by ring] at this
      exact no this
  have alive (i : ℤ) (a : 0 ≤ i) (b : i < Q) (ne : ∀ x, i ≠ l.mid x) : ¬l.died (n+1) i := fun d => by
    rcases died_open d (fun ⟨x,c⟩ => ne x c.1) with ⟨x,y⟩|⟨x,y⟩
    · exact y (h i a x)
    · exact y (h (i-1) (by omega) (by omega))
  have sub : (((((Finset.Ico 0 (Q-1)).erase (l.mid true)).erase (l.mid true-1)).erase (l.mid false)).erase (l.mid false-1)) ⊆
      links Q (l.row (n+1)).field := fun i hi => by
    simp only [Finset.mem_erase,Finset.mem_Ico] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),?_⟩
    exact link_next (by omega) k (h i (by omega) (by omega)) (alive i (by omega) (by omega) fun x => by cases x <;> omega)
      (alive (i+1) (by omega) (by omega) fun x => by cases x <;> omega)
  have c1 := Finset.card_le_card sub
  have c2 := Finset.pred_card_le_card_erase (s := (((Finset.Ico 0 (Q-1)).erase (l.mid true)).erase (l.mid true-1)).erase (l.mid false))
    (a := l.mid false-1)
  have c3 := Finset.pred_card_le_card_erase (s := ((Finset.Ico 0 (Q-1)).erase (l.mid true)).erase (l.mid true-1)) (a := l.mid false)
  have c4 := Finset.pred_card_le_card_erase (s := (Finset.Ico 0 (Q-1)).erase (l.mid true)) (a := l.mid true-1)
  have c5 := Finset.pred_card_le_card_erase (s := Finset.Ico 0 (Q-1)) (a := l.mid true)
  have c6 : (Finset.Ico 0 (Q-1)).card = (Q-1).toNat := by simp
  have c7 : (cells Q (l.row (n+1)).field).card ≤ Q.toNat := by
    have := Finset.card_filter_le (Finset.Ico 0 Q) (fun i => (l.row (n+1)).field.cell i ≠ none)
    simpa [cells] using this
  have e : ends Q (l.row (n+1)).field ≤ 2 := by unfold ends; split <;> split <;> omega
  unfold gaps; omega

/-- **A complete row which loses a special site is complete again after a constant time, or it becomes empty.** The constant
does not depend on the width of the row: a gap which has grown wider than the healing span does not close. -/
theorem refill (q2 : 2 ≤ Q) {P B b₀ V : ℕ} {b : Bool} (hV : V = 221*(M+4*H+2+(D+4*H+2))) (s : 4*H ≤ n) (nN : n+1+B ≤ N) (p0 : 0 < P)
    (gap : ∀ b v v', 0 < v → v' ≤ N → l.ret b v → l.ret b v' → v < v' → v+P ≤ v')
    (few' : B+2*H+1 ≤ b₀*P) (late' : (Q.toNat+price 10 (12*b₀))*V+1 < B) (thin : 8640*V ≤ P) (fn : l.full n) (rv : l.ret b (n+1)) :
    ∃ k, 0 < k ∧ k ≤ B ∧ ((k ≤ 11504*V+2+2*H ∧ l.full (n+1+k)) ∨ ∀ i, ¬l.here (n+1+k) i) := by
  have po := l.pos; have wi := l.wide
  obtain ⟨nf,g7⟩ := reopened q2 s (by omega) fn rv
  -- the odd events after this retirement
  have odd {J q : ℕ} (JN : n+1+J ≤ N) (h : J+2*H+1 ≤ q*P) : l.oddsum (n+1) J ≤ 12*q := by
    let R (x : Bool) := (Finset.Icc (n+1-2*H) (n+1+J)).filter (l.ret x)
    have mem {x v} (h : v ∈ R x) : n+1-2*H ≤ v ∧ v ≤ n+1+J ∧ l.ret x v := by
      have := Finset.mem_filter.mp h
      have q := Finset.mem_Icc.mp this.1
      exact ⟨q.1,q.2,this.2⟩
    have c (x) : (R x).card ≤ q := spaced_card (A := n+1-2*H) p0
      (fun a ha b hb lt => gap x a b (by have := (mem ha).1; omega) (by have := (mem hb).2.1; omega) (mem ha).2.2 (mem hb).2.2 lt)
      (fun a ha => (mem ha).1) fun a ha => by have := (mem ha).2.1; omega
    have := oddsum_le (l := l) (S := n+1) (K := J) (R := R) fun x v a _ c =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,c⟩,a⟩
    have := c true; have := c false
    omega
  have run {J q : ℕ} (J0 : 0 < J) (JN : n+1+J ≤ N) (h : J+2*H+1 ≤ q*P)
      (torn : ∀ k < J, ¬l.full (n+1+k) ∧ ¬∀ i, ¬l.here (n+1+k) i) :
      J ≤ (Q.toNat+price 10 (12*q))*V+1 ∧ (l.full (n+1+J) → J ≤ price 10 (12*q)*V+1) := by
    obtain ⟨p,_,_,_,_,t⟩ := l.tape (by omega) (S := n+1) (K := J) (by omega) JN fun k h => (torn k h).1
    have g10 : gaps Q (l.row (n+1)).field ≤ 10 := by omega
    have main := dates_short (F := fun k => (l.row (n+1+k)).field) p J0 (by omega) t.path t.ne t.bendR t.hitR t.bendL t.hitL
      t.right t.left (t.few.trans (odd JN h)) (fun k h => ⟨(torn k h).1,fun q => (torn k h).2 (bare_iff.mp q)⟩) (g := 10) (by simpa using g10)
    rw [← hV] at main
    exact ⟨main.1,fun f => main.2 f fun q => bare_iff.mp q 0 (link_here JN (f 0 le_rfl (by omega))).1⟩
  have ex2 : ∃ k, k ≤ B ∧ (l.full (n+1+k) ∨ ∀ i, ¬l.here (n+1+k) i) := by
    by_contra! no
    have := (run (J := B) (q := b₀) (by omega) (by omega) few' fun k h => by
      have := no k h.le
      exact ⟨this.1,by push Not; exact this.2⟩).1
    omega
  obtain ⟨kB,dec⟩ := Nat.find_spec ex2
  have before := fun w h => Nat.find_min ex2 (m := w) h
  generalize Nat.find ex2 = k at *
  rcases Nat.eq_zero_or_pos k with rfl|k0
  · rcases dec with f|e
    · exact (nf f).elim
    · exact ⟨1,one_pos,by omega,.inr (empty_next (by omega) (by omega) e)⟩
  refine ⟨k,k0,kB,dec.imp_left fun f => ⟨?_,f⟩⟩
  have short := (run k0 (by omega) (q := (k+2*H)/P+1) (by
      have : k+2*H < ((k+2*H)/P+1)*P := by rw [Nat.mul_comm (_/P+1) P]; exact Nat.lt_mul_div_succ _ p0
      omega) fun w h => by
    have := before w h
    push Not at this
    exact ⟨(this (by omega)).1,by push Not; exact (this (by omega)).2⟩).2 f
  have a := Nat.div_mul_le_self (k+2*H) P
  have c := Nat.mul_le_mul_left ((k+2*H)/P) thin
  unfold price at short
  generalize (k+2*H)/P = q at *
  have : (134*10+92+360*(12*(q+1)))*V = 5752*V+4320*(q*V) := by ring
  have : q*(8640*V) = 8640*(q*V) := by ring
  omega

/-- From a complete row: complete for W dates, or empty soon, or complete again soon after a retirement. -/
theorem again (q2 : 2 ≤ Q) {P W B b₀ V a : ℕ} (hV : V = 221*(M+4*H+2+(D+4*H+2))) (s : 4*H ≤ a) (aN : a+W+B ≤ N) (p0 : 0 < P)
    (gap : ∀ b v v', 0 < v → v' ≤ N → l.ret b v → l.ret b v' → v < v' → v+P ≤ v')
    (few' : B+2*H+1 ≤ b₀*P) (late' : (Q.toNat+price 10 (12*b₀))*V+1 < B) (thin : 8640*V ≤ P) (fa : l.full a) :
    (∀ r, a ≤ r → r ≤ a+W → l.full r) ∨ (∃ n, a ≤ n ∧ n ≤ a+W+B ∧ ∀ i, ¬l.here n i) ∨
      ∃ b v a', l.ret b v ∧ a < v ∧ v ≤ a+W ∧ v ≤ a' ∧ a' ≤ v+(11504*V+2+2*H) ∧ a' ≤ a+W+B ∧ l.full a' := by
  have po := l.pos; have wi := l.wide
  by_cases ex : ∃ v, a < v ∧ v ≤ a+W ∧ ∃ b, l.ret b v
  swap
  · exact .inl fun r x y => full_on (by omega) fa x (by omega) fun b v x' y' z => ex ⟨v,x',by omega,b,z⟩
  obtain ⟨v1,v2,b,rv⟩ := Nat.find_spec ex
  have least := fun w h => Nat.find_min ex (m := w) h
  generalize Nat.find ex = v at *
  obtain ⟨n,rfl⟩ : ∃ n, v = n+1 := ⟨v-1,by omega⟩
  have fn : l.full n := full_on (n := a) (by omega) fa (by omega) (by omega) fun x w p q z => least w (by omega) ⟨p,by omega,x,z⟩
  obtain ⟨k,k0,kB,h⟩ := refill q2 hV (by omega) (by omega) p0 gap few' late' thin fn rv
  rcases h with ⟨ks,f⟩|e
  · exact .inr (.inr ⟨b,n+1,n+1+k,rv,v1,v2,by omega,by omega,by omega,f⟩)
  · exact .inr (.inl ⟨n+1+k,by omega,by omega,e⟩)

/-- **Empty, or complete for W dates.** K is the time to the first decision, B the time to the next one after a
retirement, and P the least distance of two retirements of one site. Three retirements in a row are too close for two sites. -/
theorem long_window (q2 : 2 ≤ Q) {S K P W B m b₀ V : ℕ} (hV : V = 221*(M+4*H+2+(D+4*H+2))) (s : 4*H < S)
    (nN : S+K+3*(W+B)+W ≤ N) (p0 : 0 < P)
    (gap : ∀ b v v', 0 < v → v' ≤ N → l.ret b v → l.ret b v' → v < v' → v+P ≤ v') (few : K+2*H+1 ≤ m*P)
    (late : (135*Q.toNat+181+4320*m)*V < K) (few' : B+2*H+1 ≤ b₀*P) (late' : (Q.toNat+price 10 (12*b₀))*V+1 < B)
    (thin : 8640*V ≤ P) (room : 3*(11504*V+2+2*H+W) < P) :
    ∃ n, S ≤ n ∧ n ≤ S+K+3*(W+B) ∧ ((∀ r, n ≤ r → r ≤ n+W → l.full r) ∨ ∀ i, ¬l.here n i) := by
  obtain ⟨n₀,a0,b0,c0⟩ := l.settles (by omega) (S := S) (K := K) (P := P) (m := m) (by omega) (by omega) p0
    (fun b v v' x y => gap b v v' (by omega) (by omega)) few (by rwa [← hV])
  rcases c0 with c0|c0
  swap
  · exact ⟨n₀,a0,by omega,.inr c0⟩
  rcases again q2 hV (a := n₀) (W := W) (by omega) (by omega) p0 gap few' late' thin c0 with
    h|⟨n,x,y,e⟩|⟨x1,v1,a1,r1,p1,w1,s1,t1,u1,f1⟩
  · exact ⟨n₀,a0,by omega,.inl h⟩
  · exact ⟨n,by omega,by omega,.inr e⟩
  rcases again q2 hV (a := a1) (W := W) (by omega) (by omega) p0 gap few' late' thin f1 with
    h|⟨n,x,y,e⟩|⟨x2,v2,a2,r2,p2,w2,s2,t2,u2,f2⟩
  · exact ⟨a1,by omega,by omega,.inl h⟩
  · exact ⟨n,by omega,by omega,.inr e⟩
  rcases again q2 hV (a := a2) (W := W) (by omega) (by omega) p0 gap few' late' thin f2 with
    h|⟨n,x,y,e⟩|⟨x3,v3,a3,r3,p3,w3,s3,t3,u3,f3⟩
  · exact ⟨a2,by omega,by omega,.inl h⟩
  · exact ⟨n,by omega,by omega,.inr e⟩
  exfalso
  have far {x v v'} (r : l.ret x v) (r' : l.ret x v') (lt : v < v') (v0 : 0 < v) (vN : v' ≤ N) : v+P ≤ v' := gap x v v' v0 vN r r' lt
  cases x1 <;> cases x2 <;> cases x3 <;> first
    | (have := far r1 r2 (by omega) (by omega) (by omega); omega)
    | (have := far r2 r3 (by omega) (by omega) (by omega); omega)
    | (have := far r1 r3 (by omega) (by omega) (by omega); omega)

end
end Gacs.Paper.SteadyBirth.Erosion.Life
