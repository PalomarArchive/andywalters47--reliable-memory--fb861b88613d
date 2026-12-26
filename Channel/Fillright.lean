module

public import Channel.Casec
public import Chan.Young
public import Chan.Rowroot

/-! **From any start the left row fills the short gap.** Both rows stand and are not above `growAt`, and the end cell of e stays in the work ages.
Then the right arm of e stands on all the K pitches of the gap after a time in proportion to K, whatever stood there before. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z e r y : ℤ} {a N n m i t w₀ w₁ K s : ℕ} {lo lo' : Time} {D : Bool}

/-- The root of an arm carries the age of the end of the row. -/
theorem root_low (low : ∀ i, i ≤ n → rowAge j z a (endAddr j.s D) i ≤ growAt j.s) :
    ∀ i, i ≤ n → Ext.rootAt j (endOf j z D) D a i → Ext.ageAt j (endOf j z D) D a 0 i ≤ growAt j.s := by
  intro i h _
  have := low i h
  unfold rowAge at this
  unfold Ext.ageAt
  rw [low_spot]
  exact this

/-- **No growth cell in the gap.** -/
theorem Gap.tame (G : Gap j e r a N) (E : Upstand j e lo a w₀ N) (R : Upstand j r lo' a w₁ N) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (lowE : ∀ i, i ≤ n → rowAge j e a (endAddr j.s true) i ≤ growAt j.s) (lowR : ∀ i, i ≤ n → rowAge j r a (endAddr j.s false) i ≤ growAt j.s)
    (nN : n ≤ N) (cl : Ext.clearN j ≤ i) (ca : bareN j ≤ i) (iN : i ≤ n) (y0 : e+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < r) (b : Bool) :
    (j.data y (date a i)).kind ≠ .growth b := by
  intro gr
  cases b
  · obtain ⟨c,sp,on⟩ := G.on_right y0 y1 cl (iN.trans nN) (.inr gr)
    have h := R.C.growthless L cell R.A R.dry R.l R.K R.wide ca (iN.trans nN) (root_low fun i' x => lowR i' (x.trans iN)) on
    rw [sp,gr] at h
    exact Kind.noConfusion h
  · obtain ⟨c,sp,on⟩ := G.on_left y0 y1 cl (iN.trans nN) (.inr gr)
    have h := E.C.growthless L cell E.A E.dry E.l E.K E.wide ca (iN.trans nN) (root_low fun i' x => lowE i' (x.trans iN)) on
    rw [sp,gr] at h
    exact Kind.noConfusion h

theorem Gap.fills_right (L : Law j.s j.M) (cell : L.cell = j.cell) (G : Gap j e r a N) (E : Upstand j e lo a w₀ N) (R : Upstand j r lo' a w₁ N)
    (inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r) (full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B)
    (cl : Ext.clearN j ≤ s) (ca : bareN j ≤ s) (h₀ : w₀+2818*highN j.s ≤ s) (h₁ : w₁ ≤ s) (nN : n ≤ N)
    (lowE : ∀ i, i ≤ n → rowAge j e a (endAddr j.s true) i ≤ growAt j.s) (lowR : ∀ i, i ≤ n → rowAge j r a (endAddr j.s false) i ≤ growAt j.s)
    (work : ∀ i, s ≤ i → i ≤ n → K+2 ≤ rowAge j e a (endAddr j.s true) i ∧ rowAge j e a (endAddr j.s true) i ≤ j.s.compute)
    (room : date a (s+4*highN j.s)+((K+1:ℕ):Time)*((Chan.healN:ℕ)*j.M.P.upper) ≤ date a n) :
    ∀ q, date a (s+4*highN j.s)+((K+1:ℕ):Time)*((Chan.healN:ℕ)*j.M.P.upper) ≤ q → q ≤ date a n → ∀ m, m < K →
      j.M.L.present (j.h (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) q) ∧ (j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) q).kind = .channel true ∧
        siblings (j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (rootAt j e+(m:ℤ)*j.s.B) q).core.val false ∧
        ((j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) q).core.val.addr.val:ℤ) = j.s.Q+m := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q210 := (stages j.s).1
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast q210
  have QB : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have KQ : K < j.s.Q := by
    have h : (K:ℤ)*j.s.B < (j.s.Q:ℤ)*j.s.B := by have := G.short; linarith
    exact_mod_cast lt_of_mul_lt_mul_right h B0.le
  have ap := G.apart
  have P : Clean j e a N := G.clean e (by linarith) (by linarith)
  have : Chan.Wide j.s := Chan.wide_of P.fund
  have H := highN_pos j
  have hc : ((highN j.s:ℕ):Time) = j.s.high := high_cast j.s
  have rt := rootAt_eq (j := j) (o := e)
  have rp := rootAt_place (j := j) (o := e)
  obtain ⟨on₀,_,en⟩ := end_on j.s true
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have up : j.M.P.upper = j.s.high := rfl
  have pa : ∀ m : ℕ, Chan.pitchAt j.M (rootAt j e) true m = rootAt j e+(m:ℤ)*j.s.B := fun m => rfl
  have e1 : ((K:ℤ)+1)*j.s.B = (K:ℤ)*j.s.B+j.s.B := by ring
  have e3 : ((K:ℤ)+3)*j.s.B = (K:ℤ)*j.s.B+3*j.s.B := by ring
  have K0 : (0:ℤ) ≤ (K:ℤ)*j.s.B := by positivity
  have four : date a s+4*j.M.P.upper = date a (s+4*highN j.s) := by
    rw [date_add,up,← hc]; push_cast; ring
  have mm : date a s ≤ date a (s+4*highN j.s) := date_le.mpr (by omega)
  have bn : date a (s+4*highN j.s) ≤ date a n := le_self_add.trans room
  have sn : s ≤ n := by have := date_le.mp bn; omega
  have warm : j.M.P.upper < date a s := lt_of_le_of_lt le_add_self (E.l.trans_le (date_le.mpr (Nat.zero_le s)))
  -- the two rows stand
  have rowE : ∀ q, date a s ≤ q → q ≤ date a n → claim j e ((j.s.Q:ℤ)-1) q ∧ claim j r 0 q := fun q l u => by
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
    have c := G.left i (by omega) ((j.s.Q:ℤ)-1) (by omega) (by omega)
    have c' := G.right i (by omega) 0 le_rfl (by omega)
    unfold claim member Stage.markAt at c c' ⊢
    rw [show j.A.h (pt j e ((j.s.Q:ℤ)-1)) q = j.A.h (pt j e ((j.s.Q:ℤ)-1)) (date a i) from eq _,
      show j.A.h (pt j r 0) q = j.A.h (pt j r 0) (date a i) from eq _]
    exact ⟨c,c'⟩
  have on_of : ∀ {z k q}, claim j z k q → j.M.L.present (j.h (pt j z k) q) := fun c =>
    (p.present j.n _).mpr fun v => Kind.noConfusion ((show Kind.member = _ from c.1.symm).trans v)
  have between : ∀ {y q}, date a s ≤ q → q ≤ date a n → rootAt j e < y → y < r → j.M.L.present (j.h y q) →
      e+(j.s.Q:ℤ)*j.s.B ≤ y ∧ y+(j.s.B:ℤ) ≤ r := fun {y q} l u l1 l2 on => by
    have ⟨c,c'⟩ := rowE q l u
    have b1 := Chan.bodies (on_of c) on l1
    have b2 := Chan.bodies on (on_of c') (by unfold pt; linarith)
    change rootAt j e+(j.s.B:ℤ) ≤ y at b1
    unfold pt at b2
    rw [rt] at b1
    constructor <;> linarith
  -- the kinds
  have kinds : ∀ y, Chan.landIn j.M.B (rootAt j e) true K y → ∀ q, date a s ≤ q → q ≤ date a n → j.M.L.present (j.h y q) →
      Chan.mild true (L.at' j.h y q).kind ∨ ((j.M.B:ℤ) ∣ y-rootAt j e ∧ (L.at' j.h y q).kind = .channel true) := by
    intro y g q l u on
    simp only [Chan.landIn,ite_true,mb] at g
    rw [e1] at g
    have ⟨y0,y1⟩ := between l u g.1 (by have := g.2; rw [rt] at this; linarith) on
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
    have same : j.data y q = j.data y (date a i) := by unfold Stage.data; rw [eq y]
    rw [data_eq,same]
    have tm := fun b => G.tame E R L cell lowE lowR nN (i := i) (by omega) (by omega) i1 y0 (by linarith) b
    rcases G.kinds y0 y1 (n := i) (by omega) (by omega) with h|h|h
    · exact .inl (h.trans (by decide))
    · rcases h with c|c
      · obtain ⟨k,_,_,yk,_⟩ := G.arm_left y0 (by linarith) (n := i) (by omega) (by omega) (.inl c)
        refine .inr ⟨⟨k+1,?_⟩,c⟩
        rw [yk,rt,mb]; unfold pt; ring
      · exact absurd c (tm _)
    · rcases h with c|c
      · left; unfold Chan.mild; rw [c]; decide
      · exact absurd c (tm _)
  have zoned : ∀ y, Chan.zone j.M.B (rootAt j e) true K y → rootAt j e < y ∧ y < e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B+2*j.s.B := by
    intro y g
    simp only [Chan.zone,ite_true,mb] at g
    exact ⟨g.1,by rw [rt] at g; linarith [g.2]⟩
  have safe : ∀ y, e ≤ y → y ≤ r+(j.s.Q:ℤ)*j.s.B → ∀ q, date a s ≤ q → q ≤ date a n → guard j.M j.h y q true := by
    intro y y0 y1 q l u
    exact ((G.clean y (by linarith) (by linarith)).site0.tests y (.inl rfl) q
      ((date_le.mpr (Nat.zero_le _)).trans (l.trans le_self_add)) (u.trans (date_le.mpr nN))).2
  have clear : ∀ y, (y = rootAt j e ∨ Chan.zone j.M.B (rootAt j e) true K y) → ∀ q, date a s ≤ q → q ≤ date a n → guard j.M j.h y q true := by
    rintro y (rfl|g) q l u
    · exact safe _ (by rw [rt]; linarith) (by rw [rt]; linarith) q l u
    · have := zoned y g
      exact safe y (by rw [rt] at this; linarith [this.1]) (by linarith [this.2]) q l u
  have F : Chan.Land' L j.h (rootAt j e) true K (date a (s+4*highN j.s)) (date a n) :=
    Chan.Land'.of_kinds (a₀ := date a s) j.ok.2 j.ground.regular (limits j.s).2.2.2.2 j.fills.vacancy
      (by have := j.fills.rule; rwa [show (fun v => Control.raw (L.cell v)) = j.issuer.fields by rw [cell]; rfl])
      four.le clear
      (fun y h q l u => by
        rw [abs_le,mb,rt] at h
        exact safe y (by linarith [h.1]) (by linarith [h.2]) q l u) kinds
      (fun y g q l u b => by
        have g' := Chan.inner_zone (Chan.inner1_inner g)
        exact stage_source L cell (warm.trans_le (mm.trans l.le)) (clear y (.inr g') q (mm.trans l.le) u) b)
      (fun y g σ l u b => by
        rw [data_eq]
        exact stage_word (warm.trans l) (clear y (.inr g) σ l.le u) b)
      (fun y g q l u _ germ wk => by
        rw [data_eq] at germ ⊢
        have c := clear y (.inr (Chan.zone1_zone g))
        have m := germ_mute (j := j) warm (le_trans (by gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)) (four.le.trans l))
          (fun τ l' u' => c τ l' (u'.trans u)) germ (by rw [← cell]; exact wk)
        have cut := P.fund.fit.2
        have cs : shrinkAges = 10200000000 := rfl
        rw [cs] at cut
        omega)
      (fun y g ng q l u on _ => by
        have z := zoned y g
        have far : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ y := by
          simp only [Chan.zone,Chan.landIn,ite_true,mb] at g ng
          by_contra! c
          exact ng ⟨g.1,by rw [rt,e1]; linarith⟩
        obtain ⟨x,x'⟩ := G.east_quiet R L cell full (m := s) (n := n) h₁ nN far z.2 inside l u on
        refine ⟨x,fun g => ?_,fun h => Bool.noConfusion h⟩
        obtain ⟨q',z,z',_,f⟩ := x' g
        exact absurd (lowR q' z') (not_le.mpr f.1))
  -- the root
  have RR := E.run (m := s) (n := n) (by omega) nN
  have ages : ∀ q, date a s ≤ q → q ≤ date a n → K+2 ≤ Chan.endAge j e true q ∧ Chan.endAge j e true q ≤ j.s.compute := fun q l u => by
    obtain ⟨i',x,x1,_,_,e'⟩ := Upstand.endAge_date (j := j) (z := e) (b := true) l u
    rw [e',en]
    exact work i' x x1
  have gap : j.s.compute ≤ growAt j.s := by have := Ext.room P.fund; omega
  have pl : Chan.endPlace j e true = rootAt j e := rp.symm
  have root := RR.steers (k := true) (N := K) (b := date a (s+4*highN j.s)) (t := date a n) L cell gap four.le le_rfl (fun q l u => (ages q l u).1) (fun q l u => (ages q l u).2)
    (fun q l u => by
      obtain ⟨q',i0,i1,_,eq⟩ := at_date l u
      rw [pl,show j.data (rootAt j e) q = j.data (rootAt j e) (date a q') by unfold Stage.data; rw [eq]]
      exact E.cold (by omega) (by omega) ((j.s.Q:ℤ)-1) (by omega) (by omega))
    (fun q l u => by
      rw [pl,pa]
      exact safe _ (by rw [rt]; push_cast; linarith) (by rw [rt]; push_cast; linarith) q (mm.trans l) u)
  rw [pl] at root
  intro q l u m mK
  have h := F.healed (Chan.span_end j.s true) le_rfl root (by omega) room q l u m mK
  rw [data_eq,data_eq,pa,pa] at h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  have := h.2.2.2
  rw [this]
  have ea : endAddr j.s true = (j.s.Q:ℤ)-1 := rfl
  have s1 : sign true = 1 := rfl
  rw [ea,s1]; push_cast; ring

end
end Gacs.Paper.SteadyBirth
