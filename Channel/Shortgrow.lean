module

public import Cont.Weakland
public import Cont.Leftland
public import Channel.Gap

/-! **The growth arm of the left row fills a short gap.** As `Cont.Leftland`, but the body beyond the end cell of e is cut short by the row r: only the K
pitches of the gap count. Nothing in the gap is as strong as a growth cell to the right. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {e r y : ℤ} {a N m₀ m₁ n K : ℕ} {t v₀ s₁ W : Time}

/-- Two occupied sites are a body apart. -/
theorem two_bodies {x y : ℤ} {t : Time} (px : j.M.L.present (j.h x t)) (py : j.M.L.present (j.h y t)) (l : x < y) : x+(j.s.B:ℤ) ≤ y :=
  j.ground.regular.legal t _ _ px py l

theorem short_grow (L : Law j.s j.M) (cell : L.cell = j.cell) (G : Gap j e r a N)
    (inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r) (late : Ext.clearN j ≤ m₀) (gap : m₀+4*highN j.s ≤ m₁) (nN : n ≤ N)
    (warm : j.M.P.upper < date a m₀)
    (east : ∀ y, e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ y → y < e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B+2*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a n →
      j.M.L.present (j.h y q) → ¬announces (L.look j.h y q) false)
    (idle : ∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ q, date a m₁ ≤ q → q ≤ date a m₁+j.s.high →
      (j.data (rootAt j e+k*j.s.B) q).kind ≠ .growth true)
    (av : date a m₁ ≤ v₀) (before : ∀ q, date a m₁ ≤ q → q < v₀ → (Control.actor (j.cell (j.h (rootAt j e) q))).wish true ≠ .growth true)
    (ready : ∀ q, v₀ ≤ q → q ≤ date a n → Ready (j.cell (j.h (rootAt j e) q)) true)
    (word : ∀ q, v₀ ≤ q → q ≤ date a n → ∀ d, Control.Follows (seenAt j e (endIx j.s true) q) d → d.wish true = .growth true)
    (handed : ∀ q, v₀ ≤ q → q ≤ date a n → j.M.L.present (j.h (rootAt j e+j.s.B) q) → SteadyBirth.fits (L.look j.h (rootAt j e+j.s.B) q) true)
    (cool : ∃ w, ∀ q, v₀ ≤ q → q ≤ date a n → (j.data (rootAt j e) q).core.val.frozen.val = 0 ∧
      (j.data (rootAt j e) q).core.val.dominant = w)
    (hole : ∀ y, e+(j.s.Q:ℤ)*j.s.B ≤ y → y < r → ∀ q, date a m₁ ≤ q → q ≤ date a n → (q < s₁ ∨ s₁+W ≤ q) → ¬shielded (j.data y q))
    (safeold : ∀ m, m+1 ≤ K → ∀ q, date a m₀ ≤ q → q ≤ date a n → (j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) q).kind = .channel true →
      ¬((j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) q).core.val.growing true = true ∧
        growAt j.s < (j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) q).core.val.age.val ∧
        (j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) q).core.val.age.val ≤ stopAt j.s))
    (room : v₀+((K+2:ℕ):Time)*pace j.M 1+W+W ≤ date a n) :
    ∃ b, v₀ ≤ b ∧ b ≤ v₀+((K+1:ℕ):Time)*pace j.M 1+W ∧ ∀ q, b ≤ q → q ≤ date a n → ∀ k, k < K →
      j.M.L.present (j.h (rootAt j e+((k+1:ℕ):ℤ)*j.s.B) q) ∧ (j.data (rootAt j e+((k+1:ℕ):ℤ)*j.s.B) q).kind = .growth true ∧
        siblings (j.data (rootAt j e+((k+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (rootAt j e+(k:ℤ)*j.s.B) q).core.val false := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q210 := (stages j.s).1
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast q210
  have QB : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have KQ : K < j.s.Q := by
    have h : (K:ℤ)*j.s.B < (j.s.Q:ℤ)*j.s.B := by have := G.short; linarith
    exact_mod_cast lt_of_mul_lt_mul_right h B0.le
  have ap := G.apart
  have P : Clean j e a N := G.clean e (by linarith) (by linarith)
  have rt := rootAt_eq (j := j) (o := e)
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have up : j.M.P.upper = j.s.high := rfl
  have pa : ∀ m : ℕ, pitchAt j.M (rootAt j e) true m = rootAt j e+(m:ℤ)*j.s.B := fun m => rfl
  have e1 : ((K:ℤ)+1)*j.s.B = (K:ℤ)*j.s.B+j.s.B := by ring
  have e3 : ((K:ℤ)+3)*j.s.B = (K:ℤ)*j.s.B+3*j.s.B := by ring
  have K0 : (0:ℤ) ≤ (K:ℤ)*j.s.B := by positivity
  have mm : date a m₀ ≤ date a m₁ := date_le.mpr (by omega)
  have lead4 : date a m₀+4*j.M.P.upper ≤ date a m₁ := by
    have h := date_le (a := a).mpr gap
    rw [date_add] at h
    refine le_trans (le_of_eq ?_) h
    rw [up,← high_cast]; push_cast; ring
  have lead2 : date a m₀+2*j.M.P.upper ≤ date a m₁ := le_trans (by gcongr; norm_num) lead4
  -- the two rows stand
  have rowE : ∀ q, date a m₀ ≤ q → q ≤ date a n → claim j e ((j.s.Q:ℤ)-1) q ∧ claim j r 0 q := fun q l u => by
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
    have c := G.left i (by omega) ((j.s.Q:ℤ)-1) (by omega) (by omega)
    have c' := G.right i (by omega) 0 le_rfl (by omega)
    unfold claim member Stage.markAt at c c' ⊢
    rw [show j.A.h (pt j e ((j.s.Q:ℤ)-1)) q = j.A.h (pt j e ((j.s.Q:ℤ)-1)) (date a i) from eq _,
      show j.A.h (pt j r 0) q = j.A.h (pt j r 0) (date a i) from eq _]
    exact ⟨c,c'⟩
  have on_of : ∀ {z k q}, claim j z k q → j.M.L.present (j.h (pt j z k) q) := fun c =>
    (p.present j.n _).mpr fun v => Kind.noConfusion ((show Kind.member = _ from c.1.symm).trans v)
  have between : ∀ {y q}, date a m₀ ≤ q → q ≤ date a n → rootAt j e < y → y < r → j.M.L.present (j.h y q) →
      e+(j.s.Q:ℤ)*j.s.B ≤ y ∧ y+(j.s.B:ℤ) ≤ r := fun {y q} l u l1 l2 on => by
    have ⟨c,c'⟩ := rowE q l u
    have b1 := two_bodies (on_of c) on l1
    have b2 := two_bodies on (on_of c') (by unfold pt; linarith)
    change rootAt j e+(j.s.B:ℤ) ≤ y at b1
    unfold pt at b2
    rw [rt] at b1
    constructor <;> linarith
  -- the kinds
  have kinds : ∀ y, landIn j.M.B (rootAt j e) true K y → ∀ q, date a m₀ ≤ q → q ≤ date a n → j.M.L.present (j.h y q) →
      mild true (L.at' j.h y q).kind ∨ ((j.M.B:ℤ) ∣ y-rootAt j e ∧ (L.at' j.h y q).kind = .growth true) := by
    intro y g q l u on
    simp only [landIn,ite_true,mb] at g
    rw [e1] at g
    have ⟨y0,y1⟩ := between l u g.1 (by have := g.2; rw [rt] at this; linarith) on
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
    have same : j.data y q = j.data y (date a i) := by unfold Stage.data; rw [eq y]
    rw [data_eq,same]
    rcases G.kinds y0 y1 (n := i) (by omega) (by omega) with h|h|h
    · exact .inl (h.trans (by decide))
    · rcases h with c|c
      · left; unfold mild; rw [c]; decide
      · obtain ⟨k,_,_,yk,_⟩ := G.arm_left y0 (by linarith) (n := i) (by omega) (by omega) (.inr c)
        refine .inr ⟨⟨k+1,?_⟩,c⟩
        rw [yk,rt,mb]; unfold pt; ring
    · rcases h with c|c <;> (left; unfold mild; rw [c]; decide)
  have zoned : ∀ y, zone j.M.B (rootAt j e) true K y → rootAt j e < y ∧ y < e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B+2*j.s.B := by
    intro y g
    simp only [zone,ite_true,mb] at g
    exact ⟨g.1,by rw [rt] at g; linarith [g.2]⟩
  have inz : ∀ {y}, landIn j.M.B (rootAt j e) true K y → zone j.M.B (rootAt j e) true K y := inner_zone
  have safe : ∀ y, e ≤ y → y ≤ r+(j.s.Q:ℤ)*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a n → guard j.M j.h y q true := by
    intro y y0 y1 q l u
    exact ((G.clean y (by linarith) (by linarith)).site0.tests y (.inl rfl) q
      ((date_le.mpr (Nat.zero_le _)).trans (l.trans le_self_add)) (u.trans (date_le.mpr nN))).2
  have clear : ∀ y, (y = rootAt j e ∨ zone j.M.B (rootAt j e) true K y) → ∀ q, date a m₀ ≤ q → q ≤ date a n → guard j.M j.h y q true := by
    rintro y (rfl|g) q l u
    · exact safe _ (by rw [rt]; linarith) (by rw [rt]; linarith) q l u
    · have := zoned y g
      exact safe y (by rw [rt] at this; linarith [this.1]) (by linarith [this.2]) q l u
  have rear : ∀ y, |y-rootAt j e| ≤ (j.M.B:ℤ) → ∀ q, date a m₀ ≤ q → q ≤ date a n → guard j.M j.h y q true := by
    intro y h q l u
    rw [abs_le,mb,rt] at h
    exact safe y (by linarith [h.1]) (by linarith [h.2]) q l u
  have new : ∀ y, zone j.M.B (rootAt j e) true K y → ∀ σ, date a m₀ < σ → σ ≤ date a n → Ten.birth j.M.L j.h y σ →
      plainWord (L.at' j.h y σ) := fun y g σ l u b => by
    rw [data_eq]
    exact stage_word (warm.trans l) (clear y (.inr g) σ l.le u) b
  have pin : ∀ m, m+1 ≤ K → landIn j.M.B (rootAt j e) true K (pitchAt j.M (rootAt j e) true (m+1)) := by
    intro m h
    have h1 : ((m+1:ℕ):ℤ)*j.s.B ≤ (K:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast h) B0.le
    have h0 : (1:ℤ)*j.s.B ≤ ((m+1:ℕ):ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by push_cast; omega) B0.le
    simp only [landIn,ite_true,mb,pa]
    rw [e1]
    constructor <;> linarith
  have F : Land' L j.h (rootAt j e) true K (date a m₁) (date a n) :=
    Land'.of_kinds (a₀ := date a m₀) j.ok.2 j.ground.regular (limits j.s).2.2.2.2 j.fills.vacancy
      (by have := j.fills.rule; rwa [show (fun v => Control.raw (L.cell v)) = j.issuer.fields by rw [cell]; rfl])
      lead4 clear rear kinds
      (fun y g q l u b => by
        have g' := inz (inner1_inner g)
        exact stage_source L cell (warm.trans_le (mm.trans l.le)) (clear y (.inr g') q (mm.trans l.le) u) b)
      new
      (fun y g q l u _ germ wk => by
        rw [data_eq] at germ ⊢
        have c := clear y (.inr (zone1_zone g))
        have m := germ_mute (j := j) warm (le_trans (by gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)) (lead2.trans l))
          (fun τ l' u' => c τ l' (u'.trans u)) germ (by rw [← cell]; exact wk)
        have cut := P.fund.fit.2
        have cs : shrinkAges = 10200000000 := rfl
        rw [cs] at cut
        omega)
      (fun h => Bool.noConfusion h)
      (fun y g ng q l u on _ => by
        have z := zoned y g
        have far : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ y := by
          simp only [zone,landIn,ite_true,mb] at g ng
          by_contra! c
          exact ng ⟨g.1,by rw [rt,e1]; linarith⟩
        have := east y far z.2 q l u on
        exact ⟨this,fun h => Bool.noConfusion h⟩)
  have G' : Ground' L j.h (rootAt j e) true (endAddr j.s true) K j.s.Q (date a m₁) (date a n) :=
    Ground'.of_kinds (a₀ := date a m₀) j.ok.2 j.ground.regular lead2 (span_end j.s true)
      (fun k k1 kQ q l u => by rw [data_eq,pa]; exact idle k k1 kQ q l u)
      (fun m h τ l u => clear _ (.inr (inz (pin m h))) τ l u) kinds
      (fun m h σ l u b => (new _ (inz (pin m h)) σ l u b).1.1)
      (fun m h q l u => by rw [data_eq,pa]; exact safeold m h q l u)
  have R0 : pitchAt j.M (rootAt j e) true 0 = rootAt j e := by rw [pa]; push_cast; ring
  have R1 : pitchAt j.M (rootAt j e) true (0+1) = rootAt j e+j.s.B := by rw [pa]; push_cast; ring
  have root : Leads' L j.h (rootAt j e) true (endAddr j.s true) (date a m₁) 0 v₀ (date a n) := by
    have claimed : ∀ q, date a m₁ ≤ q → q ≤ date a n → claim j e ((j.s.Q:ℤ)-1) q := fun q l u => (rowE q (mm.trans l) u).1
    refine {
      ready := fun q l u => by rw [R0,cell]; exact ready q l u
      wish := fun q l u v on made => by
        rw [R0,rootAt_place] at made
        rw [cell]
        exact word q l u _ (j.physical _ _ _ made)
      fits := fun q l u on => by rw [R1] at on ⊢; exact handed q l u on
      body := fun q l u g => by
        rw [R0,data_eq] at g
        exact Kind.noConfusion (g.symm.trans (claimed q (av.trans l) u).1)
      still := cool.imp fun w f q l u _ => by rw [R0,data_eq]; exact f q l u
      addr := fun q l u => by
        rw [R0,data_eq]
        have c := (claimed q (av.trans l) u).2
        have ea : endAddr j.s true = (j.s.Q:ℤ)-1 := rfl
        rw [ea]
        push_cast
        have c' : (((j.data (rootAt j e) q).core.val.addr.val:ℤ)) = (j.s.Q:ℤ)-1 := c
        rw [c']; ring
      early := fun q l u _ => by rw [R0,cell]; exact before q l u
      chain := fun k k0 => absurd k0 (Nat.not_lt_zero _) }
  have H₀ : Hole L j.h (rootAt j e) true K s₁ W (date a m₁) (date a n) := fun y g q l u off _ => by
    simp only [inner1,ite_true,mb] at g
    rw [data_eq]
    exact hole y (by rw [rt] at g; linarith [g.1]) (by rw [rt] at g; linarith [g.2]) q l u off
  obtain ⟨b,vb,bv,arm⟩ := F.arm G' le_rfl av root H₀ KQ.le room
  refine ⟨b,vb,bv,fun q l u k kK => ?_⟩
  have h := arm q l u k kK
  rw [data_eq,data_eq,pa,pa] at h
  exact h

end
end Gacs.Paper.SteadyBirth
