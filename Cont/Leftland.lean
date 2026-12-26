module

public import Cont.Stagelaw
public import Cont.Kinds
public import Cont.Channels
public import Cont.RootFits
public import Cont.Germmute

/-! **The arm of a left sender fills the empty body.** The row o stands, x = o+Q·B holds no claim. The land beyond the end cell
of o is read off the kinds (`kinds_right`), and the arm theorem gives all Q pitches.

WARNING, as in `Stagelaw`: `L : Law j.s j.M` contains the candidate rules R1-R3. On the present machine the hypothesis `L` with
`cell` is not expected to hold, so this theorem says nothing about the present machine. It is meant for a machine with the
rules, where `L` is a construction. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y : ℤ} {a N m₀ m₁ n : ℕ} {t v₀ lo s₁ W : Time}

/-- The end cell of the sender. -/
def rootAt (j : Stage p d) (o : ℤ) : ℤ := pt j o ((j.s.Q:ℤ)-1)

theorem rootAt_eq : rootAt j o = o+(j.s.Q:ℤ)*j.s.B-j.s.B := by unfold rootAt pt; ring

theorem rootAt_place : rootAt j o = Nineteen.place j.s o (endIx j.s true) := by
  have e := (end_on j.s true).2.2
  rw [pt_place,e]
  rfl

theorem left_arm (L : Law j.s j.M) (cell : L.cell = j.cell)
    (sites : ∀ y, o+(j.s.Q:ℤ)*j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ i : ℤ, |i| ≤ j.s.Q → Ext.Site j (pt j y i) a N)
    (clean : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → Clean j z a N)
    (wide : 160000000000000000 ≤ j.s.Q) (st : ∀ i, i ≤ N → upright j o (date a i))
    (late : Ext.clearN j ≤ m₀) (gap : m₀+4*highN j.s ≤ m₁) (nN : n ≤ N) (fit : Ext.clearN j+warmup j ≤ N)
    (warm : j.M.P.upper < date a m₀)
    (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l₀ : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (calm : bareN j ≤ m₀)
    (empty : ∀ i, m₀ ≤ i → i ≤ n → ∀ z, o+(j.s.Q:ℤ)*j.s.B ≤ z → z < o+2*((j.s.Q:ℤ)*j.s.B) → bare j z (date a i))
    (safe : ∀ y, rootAt j o ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a n → guard j.M j.h y q true)
    (rear : ∀ y, |y-rootAt j o| ≤ (j.s.B:ℤ) → ∀ q, date a m₀ ≤ q → q ≤ date a n → guard j.M j.h y q true)
    (east : ∀ y, o+2*((j.s.Q:ℤ)*j.s.B) ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a n →
      j.M.L.present (j.h y q) → glimpsed j.M j.h (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) true y q → ¬announces (L.look j.h y q) false)
    (idle : ∀ k : ℕ, 1 ≤ k → k ≤ j.s.Q → ∀ q, date a m₁ ≤ q → q ≤ date a m₁+j.s.high →
      (j.data (rootAt j o+k*j.s.B) q).kind ≠ .growth true)
    (av : date a m₁ ≤ v₀) (before : ∀ q, date a m₁ ≤ q → q < v₀ → (Control.actor (j.cell (j.h (rootAt j o) q))).wish true ≠ .growth true)
    (ready : ∀ q, v₀ ≤ q → q ≤ date a n → Ready (j.cell (j.h (rootAt j o) q)) true)
    (word : ∀ q, v₀ ≤ q → q ≤ date a n → ∀ d, Control.Follows (seenAt j o (endIx j.s true) q) d → d.wish true = .growth true)
    (handed : ∀ q, v₀ ≤ q → q ≤ date a n → j.M.L.present (j.h (rootAt j o+j.s.B) q) → SteadyBirth.fits (L.look j.h (rootAt j o+j.s.B) q) true)
    (cool : ∃ w, ∀ q, v₀ ≤ q → q ≤ date a n → (j.data (rootAt j o) q).core.val.frozen.val = 0 ∧
      (j.data (rootAt j o) q).core.val.dominant = w)
    (hole : ∀ y, o+(j.s.Q:ℤ)*j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ q, date a m₁ ≤ q → q ≤ date a n → (q < s₁ ∨ s₁+W ≤ q) →
      ¬shielded (j.data y q))
    (room : v₀+((j.s.Q+2:ℕ):Time)*pace j.M 1+W+W ≤ date a n) :
    ∃ b, v₀ ≤ b ∧ b ≤ v₀+((j.s.Q+1:ℕ):Time)*pace j.M 1+W ∧ ∀ q, b ≤ q → q ≤ date a n → ∀ k, k < j.s.Q →
      j.M.L.present (j.h (rootAt j o+((k+1:ℕ):ℤ)*j.s.B) q) ∧ (j.data (rootAt j o+((k+1:ℕ):ℤ)*j.s.B) q).kind = .growth true ∧
        siblings (j.data (rootAt j o+((k+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (rootAt j o+(k:ℤ)*j.s.B) q).core.val false := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have rt := rootAt_eq (j := j) (o := o)
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have up : j.M.P.upper = j.s.high := rfl
  have pa : ∀ m : ℕ, pitchAt j.M (rootAt j o) true m = rootAt j o+(m:ℤ)*j.s.B := fun m => rfl
  have e1 : ((j.s.Q:ℤ)+1)*j.s.B = (j.s.Q:ℤ)*j.s.B+j.s.B := by ring
  have e3 : ((j.s.Q:ℤ)+3)*j.s.B = (j.s.Q:ℤ)*j.s.B+3*j.s.B := by ring
  have mm : date a m₀ ≤ date a m₁ := date_le.mpr (by omega)
  have lead4 : date a m₀+4*j.M.P.upper ≤ date a m₁ := by
    have h := date_le (a := a).mpr gap
    rw [date_add] at h
    refine le_trans (le_of_eq ?_) h
    rw [up,← high_cast]; push_cast; ring
  have lead2 : date a m₀+2*j.M.P.upper ≤ date a m₁ := le_trans (by gcongr; norm_num) lead4
  -- the kinds
  have kinds : ∀ y, landIn j.M.B (rootAt j o) true j.s.Q y → ∀ q, date a m₀ ≤ q → q ≤ date a n → j.M.L.present (j.h y q) →
      mild true (L.at' j.h y q).kind ∨ ((j.M.B:ℤ) ∣ y-rootAt j o ∧ (L.at' j.h y q).kind = .growth true) := by
    intro y g q l u _
    simp only [landIn,ite_true,mb] at g
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
    rw [data_eq,show j.data y q = j.data y (date a i) by unfold Stage.data; rw [eq y]]
    rcases Ext.kinds_right sites clean wide st (n := i) (by omega) (by omega) fit (empty i i0 i1) (y := y)
      (by rw [rt] at g; linarith [g.1]) (by rw [rt] at g; linarith [g.2]) with h|⟨h,k,_,_,yk,_⟩
    · exact .inl h
    · refine .inr ⟨⟨k+1,?_⟩,h⟩
      rw [yk,rt,mb]; unfold pt; ring
  have zoned : ∀ y, zone j.M.B (rootAt j o) true j.s.Q y → rootAt j o ≤ y ∧ y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B := by
    intro y g
    simp only [zone,ite_true,mb] at g
    exact ⟨g.1.le,by rw [rt] at g; linarith [g.2]⟩
  have inz : ∀ {y}, landIn j.M.B (rootAt j o) true j.s.Q y → zone j.M.B (rootAt j o) true j.s.Q y := inner_zone
  have clear : ∀ y, (y = rootAt j o ∨ zone j.M.B (rootAt j o) true j.s.Q y) → ∀ q, date a m₀ ≤ q → q ≤ date a n →
      guard j.M j.h y q true := by
    rintro y (rfl|g) q l u
    · exact safe _ le_rfl (by rw [rt]; nlinarith) q l u
    · exact safe y (zoned y g).1 (zoned y g).2 q l u
  have new : ∀ y, zone j.M.B (rootAt j o) true j.s.Q y → ∀ σ, date a m₀ < σ → σ ≤ date a n → Ten.birth j.M.L j.h y σ →
      plainWord (L.at' j.h y σ) := fun y g σ l u b => by
    rw [data_eq]
    exact stage_word (warm.trans l) (clear y (.inr g) σ l.le u) b
  have pin : ∀ m, m+1 ≤ j.s.Q → landIn j.M.B (rootAt j o) true j.s.Q (pitchAt j.M (rootAt j o) true (m+1)) := by
    intro m h
    have h1 : ((m+1:ℕ):ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast h) B0.le
    have h0 : (1:ℤ)*j.s.B ≤ ((m+1:ℕ):ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by push_cast; omega) B0.le
    simp only [landIn,ite_true,mb,pa]
    constructor <;> linarith
  have F : Land' L j.h (rootAt j o) true j.s.Q (date a m₁) (date a n) :=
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
        have cut := (clean o (by nlinarith [(stages j.s).1]) (by nlinarith [(stages j.s).1])).fund.fit.2
        have cs : shrinkAges = 10200000000 := rfl
        rw [cs] at cut
        have q := (stages j.s).1
        omega)
      (fun h => Bool.noConfusion h)
      (fun y g ng q l u on see => ⟨east y (by
        simp only [zone,landIn,ite_true,mb] at g ng
        by_contra! c
        exact ng ⟨g.1,by rw [rt]; linarith⟩) (zoned y g).2 q l u on (by
          obtain ⟨q',q1,q2,_,w⟩ := see
          refine ⟨q',q1,q2,?_⟩
          rwa [pa,rt,show o+(j.s.Q:ℤ)*j.s.B-j.s.B+(j.s.Q:ℤ)*j.s.B = o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B by ring] at w),
        fun h => Bool.noConfusion h⟩)
  have G : Ground' L j.h (rootAt j o) true (endAddr j.s true) j.s.Q j.s.Q (date a m₁) (date a n) :=
    Ground'.of_kinds (a₀ := date a m₀) j.ok.2 j.ground.regular lead2 (span_end j.s true)
      (fun k k1 kQ q l u => by rw [data_eq,pa]; exact idle k k1 kQ q l u)
      (fun m h τ l u => clear _ (.inr (inz (pin m h))) τ l u) kinds
      (fun m h σ l u b => (new _ (inz (pin m h)) σ l u b).1.1)
      (fun m h e l u c => by
        rintro ⟨_,low,_⟩
        have g := inz (pin m h)
        obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
        have same : j.data (pitchAt j.M (rootAt j o) true (m+1)) e = j.data (pitchAt j.M (rootAt j o) true (m+1)) (date a i) := by
          unfold Stage.data; rw [eq]
        rw [data_eq,same] at c low
        have g' := zoned _ g
        have far : pitchAt j.M (rootAt j o) true (m+1) = o+(j.s.Q:ℤ)*j.s.B+(m:ℤ)*j.s.B := by rw [pa,rt]; push_cast; ring
        have mQ : (m:ℤ)*j.s.B+j.s.B ≤ (j.s.Q:ℤ)*j.s.B := by
          have : ((m+1:ℕ):ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast h) B0.le
          push_cast at this; linarith
        have m0 : 0 ≤ (m:ℤ)*j.s.B := by positivity
        have s1 : sign true = 1 := rfl
        obtain ⟨k,k0,kQ,yk,ad⟩ := Ext.arm_of_row (D := true) (sites _ (by rw [far]; linarith) (by rw [far]; linarith)) clean wide st
          (y := pitchAt j.M (rootAt j o) true (m+1)) (n := i) (by rw [s1,far]; linarith) (by rw [s1,far]; linarith) (by omega) (by omega) fit (.inl c)
        have km : k = m := by
          rw [far,s1] at yk
          unfold pt at yk
          have : (m:ℤ)*j.s.B = k*j.s.B := by linarith
          exact (mul_right_cancel₀ B0.ne' this).symm
        have sp : Ext.spot j (endOf j o true) true ((m+1:ℕ):ℤ) = pitchAt j.M (rootAt j o) true (m+1) := by
          rw [far]
          show pt j (pt j o ((j.s.Q:ℤ)-1)) (1*((m+1:ℕ):ℤ)) = _
          unfold pt; push_cast; ring
        have on : Ext.onAt j (endOf j o true) true a (m+1) i := by
          refine ⟨by rw [sp]; exact .inl c,?_⟩
          rw [sp]
          unfold away
          rw [ad,km,s1]
          have ea : endAddr j.s true = (j.s.Q:ℤ)-1 := rfl
          simp only [ite_true]
          push_cast
          omega
        have gr := P.channels A dry l₀ K wide (n := i) (by omega) (by omega) on (by
          unfold Ext.ageAt
          rw [sp]
          have w : growAt j.s < (j.data (pitchAt j.M (rootAt j o) true (m+1)) (date a i)).core.val.age.val := low
          have e2 : Ext.ageOf j (pitchAt j.M (rootAt j o) true (m+1)) (date a i) =
            (j.data (pitchAt j.M (rootAt j o) true (m+1)) (date a i)).core.val.age.val := rfl
          rw [e2]
          exact (Nat.sub_le _ _).trans_lt w)
        rw [sp] at gr
        exact Kind.noConfusion (c.symm.trans gr))
  have R0 : pitchAt j.M (rootAt j o) true 0 = rootAt j o := by rw [pa]; push_cast; ring
  have R1 : pitchAt j.M (rootAt j o) true (0+1) = rootAt j o+j.s.B := by rw [pa]; push_cast; ring
  have root : Leads' L j.h (rootAt j o) true (endAddr j.s true) (date a m₁) 0 v₀ (date a n) := by
    have claimed : ∀ q, date a m₁ ≤ q → q ≤ date a n → claim j o ((j.s.Q:ℤ)-1) q := fun q l u => by
      obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
      have c := st i (by omega) ((j.s.Q:ℤ)-1) (by have := two_le j; omega) (by omega)
      unfold claim member Stage.markAt at c ⊢
      rw [show j.A.h (pt j o ((j.s.Q:ℤ)-1)) q = j.A.h (pt j o ((j.s.Q:ℤ)-1)) (date a i) from eq _]
      exact c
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
        have := (claimed q (av.trans l) u).2
        have ea : endAddr j.s true = (j.s.Q:ℤ)-1 := rfl
        rw [ea]
        push_cast
        rw [zero_mul,add_zero]
        exact this
      early := fun q l u _ => by rw [R0,cell]; exact before q l u
      chain := fun k h => absurd h (Nat.not_lt_zero _) }
  have H₀ : Hole L j.h (rootAt j o) true j.s.Q s₁ W (date a m₁) (date a n) := fun y g q l u off _ => by
    simp only [inner1,ite_true,mb] at g
    rw [data_eq]
    exact hole y (by rw [rt] at g; linarith [g.1]) (by rw [rt] at g; linarith [g.2]) q l u off
  obtain ⟨b,l,u,H⟩ := F.arm G le_rfl av root H₀ le_rfl room
  refine ⟨b,l,u,fun q bq qn k kQ => ?_⟩
  have := H q bq qn k kQ
  rw [data_eq,data_eq,pa,pa] at this
  exact this

end
end Gacs.Paper.SteadyBirth
