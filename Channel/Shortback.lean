module

public import Cont.Rightpart
public import Channel.Shortgrow

/-! **The growth arm of the right row fills a short gap**, from r down to the row e. Growth to the right is stronger, so in the gap no cell may grow
to the right (`still`), and the row e may not ask for it (`west`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {e r y : ℤ} {a N m₀ m₁ n K : ℕ} {t v₀ s₁ W : Time}

theorem short_back (L : Law j.s j.M) (cell : L.cell = j.cell) (G : Gap j e r a N)
    (inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r) (late : Ext.clearN j ≤ m₀) (gap : m₀+4*highN j.s ≤ m₁) (nN : n ≤ N)
    (warm : j.M.P.upper < date a m₀)
    (still : ∀ y, e+(j.s.Q:ℤ)*j.s.B ≤ y → y < r → ∀ q, date a m₀ ≤ q → q ≤ date a n → Meek j y q)
    (west : ∀ y, r-((K:ℤ)+3)*j.s.B < y → y ≤ r-((K:ℤ)+1)*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a n →
      j.M.L.present (j.h y q) → ¬announces (L.look j.h y q) true ∧ ¬growingTo (L.look j.h y q) true)
    (idle : ∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ q, date a m₁ ≤ q → q ≤ date a m₁+j.s.high →
      (j.data (r-k*j.s.B) q).kind ≠ .growth false)
    (av : date a m₁ ≤ v₀) (before : ∀ q, date a m₁ ≤ q → q < v₀ → (Control.actor (j.cell (j.h r q))).wish false ≠ .growth false)
    (ready : ∀ q, v₀ ≤ q → q ≤ date a n → Ready (j.cell (j.h r q)) false)
    (word : ∀ q, v₀ ≤ q → q ≤ date a n → ∀ d, Control.Follows (seenAt j r (endIx j.s false) q) d → d.wish false = .growth false)
    (handed : ∀ q, v₀ ≤ q → q ≤ date a n → j.M.L.present (j.h (r-j.s.B) q) → SteadyBirth.fits (L.look j.h (r-j.s.B) q) false)
    (cool : ∃ w, ∀ q, v₀ ≤ q → q ≤ date a n → (j.data r q).core.val.frozen.val = 0 ∧
      (j.data r q).core.val.dominant = w)
    (safeold : ∀ m, m+1 ≤ K → ∀ q, date a m₀ ≤ q → q ≤ date a n → (j.data (r-((m+1:ℕ):ℤ)*j.s.B) q).kind = .channel false →
      ¬((j.data (r-((m+1:ℕ):ℤ)*j.s.B) q).core.val.growing false = true ∧
        growAt j.s < (j.data (r-((m+1:ℕ):ℤ)*j.s.B) q).core.val.age.val ∧
        (j.data (r-((m+1:ℕ):ℤ)*j.s.B) q).core.val.age.val ≤ stopAt j.s))
    (room : v₀+((K+2:ℕ):Time)*pace j.M 1 ≤ date a n) :
    ∃ b, v₀ ≤ b ∧ b ≤ v₀+((K+1:ℕ):Time)*pace j.M 1 ∧ ∀ q, b ≤ q → q ≤ date a n → ∀ k, k < K →
      j.M.L.present (j.h (r-((k+1:ℕ):ℤ)*j.s.B) q) ∧ (j.data (r-((k+1:ℕ):ℤ)*j.s.B) q).kind = .growth false ∧
        siblings (j.data (r-((k+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (r-(k:ℤ)*j.s.B) q).core.val true := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q210 := (stages j.s).1
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast q210
  have QB : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have KQ : K < j.s.Q := by
    have h : (K:ℤ)*j.s.B < (j.s.Q:ℤ)*j.s.B := by have := G.short; linarith
    exact_mod_cast lt_of_mul_lt_mul_right h B0.le
  have ap := G.apart
  have P : Clean j r a N := G.clean r (by linarith) (by linarith)
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have up : j.M.P.upper = j.s.high := rfl
  have pa : ∀ m : ℕ, pitchAt j.M r false m = r-(m:ℤ)*j.s.B := fun m => rfl
  have p0 : pt j r 0 = r := by unfold pt; ring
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
  have between : ∀ {y q}, date a m₀ ≤ q → q ≤ date a n → e+(j.s.Q:ℤ)*j.s.B-j.s.B < y → y < r → j.M.L.present (j.h y q) →
      e+(j.s.Q:ℤ)*j.s.B ≤ y ∧ y+(j.s.B:ℤ) ≤ r := fun {y q} l u l1 l2 on => by
    have ⟨c,c'⟩ := rowE q l u
    have b1 := two_bodies (on_of c) on (by unfold pt; linarith)
    have b2 := two_bodies on (on_of c') (by unfold pt; linarith)
    unfold pt at b1 b2
    constructor <;> linarith
  -- the kinds
  have kinds : ∀ y, landIn j.M.B r false K y → ∀ q, date a m₀ ≤ q → q ≤ date a n → j.M.L.present (j.h y q) →
      mild false (L.at' j.h y q).kind ∨ ((j.M.B:ℤ) ∣ y-r ∧ (L.at' j.h y q).kind = .growth false) := by
    intro y g q l u on
    simp only [landIn,Bool.false_eq_true,ite_false,mb] at g
    rw [e1] at g
    have ⟨y0,y1⟩ := between l u (by linarith [g.1]) g.2 on
    have sq := (still y y0 g.2 q l u).1
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
    have same : j.data y q = j.data y (date a i) := by unfold Stage.data; rw [eq y]
    rw [same] at sq
    rw [data_eq,same]
    rcases G.kinds y0 y1 (n := i) (by omega) (by omega) with h|h|h
    · exact .inl (h.trans (by decide))
    · rcases h with c|c
      · left; unfold mild; rw [c]; decide
      · exact absurd c sq
    · rcases h with c|c
      · left; unfold mild; rw [c]; decide
      · obtain ⟨k,_,_,yk,_⟩ := G.arm_right y0 g.2 (n := i) (by omega) (by omega) (.inr c)
        refine .inr ⟨⟨k-j.s.Q,?_⟩,c⟩
        rw [yk,mb]; unfold pt; ring
  have zoned : ∀ y, zone j.M.B r false K y → r-(K:ℤ)*j.s.B-3*j.s.B < y ∧ y < r := by
    intro y g
    simp only [zone,Bool.false_eq_true,ite_false,mb] at g
    exact ⟨by linarith [g.1],g.2⟩
  have inz : ∀ {y}, landIn j.M.B r false K y → zone j.M.B r false K y := inner_zone
  have safe : ∀ y, e ≤ y → y ≤ r+(j.s.Q:ℤ)*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a n → guard j.M j.h y q true := by
    intro y y0 y1 q l u
    exact ((G.clean y (by linarith) (by linarith)).site0.tests y (.inl rfl) q
      ((date_le.mpr (Nat.zero_le _)).trans (l.trans le_self_add)) (u.trans (date_le.mpr nN))).2
  have clear : ∀ y, (y = r ∨ zone j.M.B r false K y) → ∀ q, date a m₀ ≤ q → q ≤ date a n → guard j.M j.h y q true := by
    rintro y (rfl|g) q l u
    · exact safe _ (by linarith) (by linarith) q l u
    · have := zoned y g
      exact safe y (by linarith [this.1]) (by linarith [this.2]) q l u
  have rear : ∀ y, |y-r| ≤ (j.M.B:ℤ) → ∀ q, date a m₀ ≤ q → q ≤ date a n → guard j.M j.h y q true := by
    intro y h q l u
    rw [abs_le,mb] at h
    exact safe y (by linarith [h.1]) (by linarith [h.2]) q l u
  have new : ∀ y, zone j.M.B r false K y → ∀ σ, date a m₀ < σ → σ ≤ date a n → Ten.birth j.M.L j.h y σ →
      plainWord (L.at' j.h y σ) := fun y g σ l u b => by
    rw [data_eq]
    exact stage_word (warm.trans l) (clear y (.inr g) σ l.le u) b
  have pin : ∀ m, m+1 ≤ K → landIn j.M.B r false K (pitchAt j.M r false (m+1)) := by
    intro m h
    have h1 : ((m+1:ℕ):ℤ)*j.s.B ≤ (K:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast h) B0.le
    have h0 : (1:ℤ)*j.s.B ≤ ((m+1:ℕ):ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by push_cast; omega) B0.le
    simp only [landIn,Bool.false_eq_true,ite_false,mb,pa]
    rw [e1]
    constructor <;> linarith
  have F : Land' L j.h r false K (date a m₁) (date a n) :=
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
      (fun _ y g q l u c => by
        rw [data_eq] at c ⊢
        have g0 := g
        simp only [landIn,Bool.false_eq_true,ite_false,mb] at g
        rw [e1] at g
        have on : j.M.L.present (j.h y q) := (p.present j.n _).mpr fun v => Kind.noConfusion (c.symm.trans v)
        have ⟨y0,_⟩ := between l u (by linarith [g.1]) g.2 on
        exact (still y y0 g.2 q l u).2 c)
      (fun y g ng q l u on _ => by
        simp only [zone,landIn,Bool.false_eq_true,ite_false,mb] at g ng
        have := west y g.1 (by by_contra! c; exact ng ⟨c,g.2⟩) q l u on
        exact ⟨this.1,fun _ => this.2⟩)
  have G' : Ground' L j.h r false (endAddr j.s false) K j.s.Q (date a m₁) (date a n) :=
    Ground'.of_kinds (a₀ := date a m₀) j.ok.2 j.ground.regular lead2 (span_end j.s false)
      (fun k k1 kQ q l u => by rw [data_eq,pa]; exact idle k k1 kQ q l u)
      (fun m h τ l u => clear _ (.inr (inz (pin m h))) τ l u) kinds
      (fun m h σ l u b => (new _ (inz (pin m h)) σ l u b).1.1)
      (fun m h q l u => by rw [data_eq,pa]; exact safeold m h q l u)
  have R0 : pitchAt j.M r false 0 = r := by rw [pa]; push_cast; ring
  have R1 : pitchAt j.M r false (0+1) = r-j.s.B := by rw [pa]; push_cast; ring
  have root : Leads' L j.h r false (endAddr j.s false) (date a m₁) 0 v₀ (date a n) := by
    have claimed : ∀ q, date a m₁ ≤ q → q ≤ date a n → claim j r 0 q := fun q l u => (rowE q (mm.trans l) u).2
    have pl := left_place (j := j) (o := r)
    refine {
      ready := fun q l u => by rw [R0,cell]; exact ready q l u
      wish := fun q l u v on made => by
        rw [R0] at made
        rw [pl] at made
        rw [cell]
        exact word q l u _ (j.physical _ _ _ made)
      fits := fun q l u on => by rw [R1] at on ⊢; exact handed q l u on
      body := fun q l u g => by
        rw [R0,data_eq] at g
        have c := (claimed q (av.trans l) u).1
        rw [p0] at c
        exact Kind.noConfusion (g.symm.trans c)
      still := cool.imp fun w f q l u _ => by rw [R0,data_eq]; exact f q l u
      addr := fun q l u => by
        rw [R0,data_eq]
        have c := (claimed q (av.trans l) u).2
        rw [p0] at c
        have ea : endAddr j.s false = 0 := rfl
        rw [ea]
        push_cast
        rw [zero_mul,add_zero]
        exact c
      early := fun q l u _ => by rw [R0,cell]; exact before q l u
      chain := fun k k0 => absurd k0 (Nat.not_lt_zero _) }
  have H₀ : Hole L j.h r false K 0 0 (date a m₁) (date a n) := fun _ _ _ _ _ _ => yields_left _
  obtain ⟨b,vb,bv,arm⟩ := F.arm G' le_rfl av root H₀ KQ.le (by rw [add_zero,add_zero]; exact room)
  rw [add_zero] at bv
  refine ⟨b,vb,bv,fun q l u k kK => ?_⟩
  have h := arm q l u k kK
  rw [data_eq,data_eq,pa,pa] at h
  exact h

end
end Gacs.Paper.SteadyBirth
