module

public import Channel.Fillright

/-! **From any start the right row fills the short gap**, if the end cell of e is past the work part of its period, so that the right arms are gone
(`Clean.armless`) and e does not ask for them. The mirror image of `Gap.fills_right`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z e r y : ℤ} {a N n m i t w₀ w₁ K s : ℕ} {lo lo' : Time} {D : Bool}

/-- The last cells of e do not ask for a right arm when they are past the work part. -/
theorem Gap.west_still (_G : Gap j e r a N) (S : Upstand j e lo a w₀ N) (L : Law j.s j.M) (cell : L.cell = j.cell) {q : Time}
    (full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B) (h : w₀ ≤ m) (nN : n ≤ N) (in' : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r)
    (y0 : r-((K:ℤ)+3)*j.s.B < y) (y1 : y ≤ r-((K:ℤ)+1)*j.s.B)
    (l : date a m ≤ q) (u : q ≤ date a n) (on : j.M.L.present (j.h y q))
    (past : ∀ i, m ≤ i → i ≤ n → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → j.s.compute < rowAge j e a k i) :
    ¬extending (L.look j.h y q) true := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := two_le j
  have Q3 := (stages j.s).1
  have look : L.look j.h y q = j.readControl y q := by unfold Law.look; rw [cell]; rfl
  have e1 : ((K:ℤ)+1)*j.s.B = (K:ℤ)*j.s.B+j.s.B := by ring
  have e3 : ((K:ℤ)+3)*j.s.B = (K:ℤ)*j.s.B+3*j.s.B := by ring
  rw [e1] at full y1
  rw [e3] at y0
  obtain ⟨i,i0,i1,i2,same⟩ := at_date (j := j) l u
  rw [look,read_same same]
  rw [same] at on
  have live (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : j.M.L.present (j.h (pt j e k) (date a i)) :=
    (p.present j.n _).mpr fun v => Kind.noConfusion ((show Kind.member = _ from ((S.row i (by omega) (by omega)).claims k0 kQ).1.symm).trans v)
  have p0 : pt j e ((j.s.Q:ℤ)-1) = e+(j.s.Q:ℤ)*j.s.B-j.s.B := by unfold pt; ring
  have p1 : pt j e ((j.s.Q:ℤ)-2) = e+(j.s.Q:ℤ)*j.s.B-2*j.s.B := by unfold pt; ring
  have p2 : pt j e ((j.s.Q:ℤ)-3) = e+(j.s.Q:ℤ)*j.s.B-3*j.s.B := by unfold pt; ring
  have pick : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ y = pt j e k := by
    rcases le_or_gt (e+(j.s.Q:ℤ)*j.s.B-j.s.B) y with b|b
    · exact ⟨_,by omega,by omega,present_apart on (live ((j.s.Q:ℤ)-1) (by omega) (by omega)) (by rw [p0,abs_lt]; constructor <;> linarith)⟩
    rcases le_or_gt (e+(j.s.Q:ℤ)*j.s.B-2*j.s.B) y with b'|b'
    · exact ⟨_,by omega,by omega,present_apart on (live ((j.s.Q:ℤ)-2) (by omega) (by omega)) (by rw [p1,abs_lt]; constructor <;> linarith)⟩
    · exact ⟨_,by omega,by omega,present_apart on (live ((j.s.Q:ℤ)-3) (by omega) (by omega)) (by rw [p2,abs_lt]; constructor <;> linarith)⟩
  obtain ⟨k,k0,kQ,rfl⟩ := pick
  intro ex
  exact absurd ex.2.1.2 (not_le.mpr (past i i0 i1 k k0 kQ))

theorem Gap.fills_left (L : Law j.s j.M) (cell : L.cell = j.cell) (G : Gap j e r a N) (E : Upstand j e lo a w₀ N) (R : Upstand j r lo' a w₁ N)
    (inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r) (full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B)
    (cl : Ext.clearN j ≤ s) (ca : bareN j ≤ s) (h₀ : w₁+2818*highN j.s ≤ s) (h₁ : w₀ ≤ s) (nN : n ≤ N)
    (lowE : ∀ i, i ≤ n → rowAge j e a (endAddr j.s true) i ≤ growAt j.s) (lowR : ∀ i, i ≤ n → rowAge j r a (endAddr j.s false) i ≤ growAt j.s)
    (work : ∀ i, s ≤ i → i ≤ n → K+2 ≤ rowAge j r a (endAddr j.s false) i ∧ rowAge j r a (endAddr j.s false) i ≤ j.s.compute)
    (past : ∀ i, s ≤ i+j.s.Q*(801*highN j.s) → i ≤ n → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → j.s.compute+269*j.s.Q < rowAge j e a k i)
    (room : date a (s+4*highN j.s)+((K+1:ℕ):Time)*((Chan.healN:ℕ)*j.M.P.upper) ≤ date a n) :
    ∀ q, date a (s+4*highN j.s)+((K+1:ℕ):Time)*((Chan.healN:ℕ)*j.M.P.upper) ≤ q → q ≤ date a n → ∀ m, m < K →
      j.M.L.present (j.h (r-((m+1:ℕ):ℤ)*j.s.B) q) ∧ (j.data (r-((m+1:ℕ):ℤ)*j.s.B) q).kind = .channel false ∧
        siblings (j.data (r-((m+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (r-(m:ℤ)*j.s.B) q).core.val true ∧
        ((j.data (r-((m+1:ℕ):ℤ)*j.s.B) q).core.val.addr.val:ℤ) = -((m:ℤ)+1) := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q210 := (stages j.s).1
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast q210
  have QB : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have KQ : K < j.s.Q := by
    have h : (K:ℤ)*j.s.B < (j.s.Q:ℤ)*j.s.B := by have := G.short; linarith
    exact_mod_cast lt_of_mul_lt_mul_right h B0.le
  have ap := G.apart
  have P : Clean j r a N := G.clean r (by linarith) (by linarith)
  have : Chan.Wide j.s := Chan.wide_of P.fund
  have H := highN_pos j
  have hc : ((highN j.s:ℕ):Time) = j.s.high := high_cast j.s
  have p0 : pt j r 0 = r := by unfold pt; ring
  have rp := left_place (j := j) (o := r)
  obtain ⟨on₀,_,en⟩ := end_on j.s false
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have up : j.M.P.upper = j.s.high := rfl
  have pa : ∀ m : ℕ, Chan.pitchAt j.M r false m = r-(m:ℤ)*j.s.B := fun m => rfl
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
  have between : ∀ {y q}, date a s ≤ q → q ≤ date a n → e+(j.s.Q:ℤ)*j.s.B-j.s.B < y → y < r → j.M.L.present (j.h y q) →
      e+(j.s.Q:ℤ)*j.s.B ≤ y ∧ y+(j.s.B:ℤ) ≤ r := fun {y q} l u l1 l2 on => by
    have ⟨c,c'⟩ := rowE q l u
    have b1 := Chan.bodies (on_of c) on (by unfold pt; linarith)
    have b2 := Chan.bodies on (on_of c') (by unfold pt; linarith)
    unfold pt at b1 b2
    constructor <;> linarith
  -- the kinds
  have kinds : ∀ y, Chan.landIn j.M.B r false K y → ∀ q, date a s ≤ q → q ≤ date a n → j.M.L.present (j.h y q) →
      Chan.mild false (L.at' j.h y q).kind ∨ ((j.M.B:ℤ) ∣ y-r ∧ (L.at' j.h y q).kind = .channel false) := by
    intro y g q l u on
    simp only [Chan.landIn,Bool.false_eq_true,ite_false,mb] at g
    rw [e1] at g
    have ⟨y0,y1⟩ := between l u (by linarith [g.1]) g.2 on
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
    have same : j.data y q = j.data y (date a i) := by unfold Stage.data; rw [eq y]
    rw [data_eq,same]
    have tm := fun b => G.tame E R L cell lowE lowR nN (i := i) (by omega) (by omega) i1 y0 (by linarith) b
    rcases G.kinds y0 y1 (n := i) (by omega) (by omega) with h|h|h
    · exact .inl h
    · obtain ⟨c,_,on'⟩ := G.on_left y0 (by linarith) (i := i) (by omega) (by omega) h
      refine absurd on' (E.C.armless E.A E.dry E.l E.K E.wide (n := i) (by omega) (by omega) (root_low fun i' x => lowE i' (x.trans i1)) ?_ c)
      intro i' near x _
      have := past i' (by omega) (by omega) (endAddr j.s true) (by simp only [endAddr,ite_true]; omega) (by simp only [endAddr,ite_true]; omega)
      unfold rowAge at this
      unfold Ext.ageAt
      rw [low_spot]
      exact this
    · rcases h with c|c
      · obtain ⟨k,_,_,yk,_⟩ := G.arm_right y0 (by linarith) (n := i) (by omega) (by omega) (.inl c)
        refine .inr ⟨⟨k-j.s.Q,?_⟩,c⟩
        rw [yk,mb]; unfold pt; ring
      · exact absurd c (tm _)
  have zoned : ∀ y, Chan.zone j.M.B r false K y → r-((K:ℤ)+3)*j.s.B < y ∧ y < r := by
    intro y g
    simpa only [Chan.zone,Bool.false_eq_true,ite_false,mb] using g
  have safe : ∀ y, e ≤ y → y ≤ r+(j.s.Q:ℤ)*j.s.B → ∀ q, date a s ≤ q → q ≤ date a n → guard j.M j.h y q true := by
    intro y y0 y1 q l u
    exact ((G.clean y (by linarith) (by linarith)).site0.tests y (.inl rfl) q
      ((date_le.mpr (Nat.zero_le _)).trans (l.trans le_self_add)) (u.trans (date_le.mpr nN))).2
  have clear : ∀ y, (y = r ∨ Chan.zone j.M.B r false K y) → ∀ q, date a s ≤ q → q ≤ date a n → guard j.M j.h y q true := by
    rintro y (rfl|g) q l u
    · exact safe _ (by linarith) (by linarith) q l u
    · have := zoned y g
      rw [e3] at this
      exact safe y (by linarith [this.1]) (by linarith [this.2]) q l u
  have F : Chan.Land' L j.h r false K (date a (s+4*highN j.s)) (date a n) :=
    Chan.Land'.of_kinds (a₀ := date a s) j.ok.2 j.ground.regular (limits j.s).2.2.2.2 j.fills.vacancy
      (by have := j.fills.rule; rwa [show (fun v => Control.raw (L.cell v)) = j.issuer.fields by rw [cell]; rfl])
      four.le clear
      (fun y h q l u => by
        rw [abs_le,mb] at h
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
        have far : y ≤ r-((K:ℤ)+1)*j.s.B := by
          simp only [Chan.zone,Chan.landIn,Bool.false_eq_true,ite_false,mb] at g ng
          by_contra! c
          exact ng ⟨c,g.2⟩
        obtain ⟨x,x'⟩ := G.west_quiet E L cell full (m := s) (n := n) h₁ nN inside z.1 far l u on
        refine ⟨x,fun g => ?_,fun _ => ?_⟩
        · obtain ⟨q',z,z',_,f⟩ := x' g
          exact absurd (lowE q' z') (not_le.mpr f.1)
        · exact G.west_still E L cell full (m := s) (n := n) h₁ nN inside z.1 far l u on
            (fun i i0 i1 k k0 kQ => by have := past i (by omega) i1 k k0 kQ; omega))
  -- the root
  have RR := R.run (m := s) (n := n) (by omega) nN
  have ages : ∀ q, date a s ≤ q → q ≤ date a n → K+2 ≤ Chan.endAge j r false q ∧ Chan.endAge j r false q ≤ j.s.compute := fun q l u => by
    obtain ⟨i',x,x1,_,_,e'⟩ := Upstand.endAge_date (j := j) (z := r) (b := false) l u
    rw [e',en]
    exact work i' x x1
  have gap : j.s.compute ≤ growAt j.s := by have := Ext.room P.fund; omega
  have pl : Chan.endPlace j r false = r := rp.symm
  have root := RR.steers (k := false) (N := K) (b := date a (s+4*highN j.s)) (t := date a n) L cell gap four.le le_rfl (fun q l u => (ages q l u).1) (fun q l u => (ages q l u).2)
    (fun q l u => by
      obtain ⟨q',i0,i1,_,eq⟩ := at_date l u
      rw [pl,show j.data r q = j.data r (date a q') by unfold Stage.data; rw [eq]]
      have := R.cold (i := q') (by omega) (by omega) 0 le_rfl (by omega)
      rwa [p0] at this)
    (fun q l u => by
      rw [pl,pa]
      exact safe _ (by push_cast; linarith) (by push_cast; linarith) q (mm.trans l) u)
  rw [pl] at root
  intro q l u m mK
  have h := F.healed (Chan.span_end j.s false) le_rfl root (by omega) room q l u m mK
  rw [data_eq,data_eq,pa,pa] at h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  have := h.2.2.2
  rw [this]
  have ea : endAddr j.s false = 0 := rfl
  have s1 : sign false = -1 := rfl
  rw [ea,s1]; push_cast; ring

end
end Gacs.Paper.SteadyBirth
