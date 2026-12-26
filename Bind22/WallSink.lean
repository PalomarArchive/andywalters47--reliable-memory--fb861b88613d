module

public import Bind22.EndTies
public import Short22.WallSharp
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! The count once the last pitch is gone. From then on every member is linked through to the lip, so the row is one block
[L,a) of members that have stood since the start s, and refills to its right. A refill that is lost carries more load than
it has pitches behind it, so its donors fall one after the other, 268 dwells apart, down to an old member. So within the
time to fill the pitches outside the block, either the last pitch comes back and the row is closed for good, or the block
gets shorter. The block can only shrink R-L times, and what a step costs is a multiple of the pitches outside it. Nothing
is asked about the loads at the start. Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s s' s₁ E F P : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

theorem Frame.later (F : Frame L R h s E M J D A B C) (ss : s ≤ s') : Frame L R h s' E M J D A B C where
  band := F.band
  stay := F.stay
  gone := fun a b c d e f g => F.gone a b (ss.trans c) d e f g
  born := fun a b c d e f g => F.born a b (ss.trans c) d e f g
  cap := F.cap
  same := fun a b c d e f g i => F.same a b (ss.trans c) d e f g i
  lip := fun a b => F.lip (ss.trans a) b
  load := fun a b c d e f g => F.load a b (ss.trans_lt c) d e f g
  donor := fun a b c d e f g => F.donor a b (ss.trans_lt c) d e f g
  firm := fun a b c d e => F.firm a b (ss.trans_lt c) d e
  pass := fun a b c d e f g i j k l => F.pass a b (ss.trans_lt c) d e f g i j k l
  barren := fun a b c d e f g i j k l => F.barren a b (ss.trans_lt c) d e f g i j k l

/-- Every member that has stood since s is linked through to the lip. -/
def Held (L R : ℤ) (s E : ℝ) (M J : ℤ → ℝ → Prop) : Prop :=
  ∀ {n z}, L ≤ n → n < R → s ≤ z → z ≤ E → (∀ u, s ≤ u → u ≤ z → M n u) → ∀ u, s ≤ u → u ≤ z → left J L n u

section
variable (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (V : Wall L R s s E M J C)
  (H : Frame L R h s E M J D A B C) (X : EndCauses R h s E M J D A) (T : Held L R s E M J)
  (low : z₀ ≤ s) (top : E ≤ z₁) (size : R ≤ L+42)

include W G V H X T low top size in
/-- A lost refill carries more load than it has pitches behind it. -/
theorem heavy (i : ℕ) : ∀ {n : ℤ} {o t w : ℝ}, R ≤ n+i → D n t w → s ≤ o → o < w → ¬M n o → w+400*h ≤ E →
    (n-L).toNat+2 ≤ A n t := by
  have pos := W.pos
  induction i with
  | zero =>
    intro n o t w far d
    have := (H.band d).2
    push_cast at far
    omega
  | succ i ih =>
    intro n o t w far d so ow away room
    obtain ⟨Ln,nR⟩ := H.band d
    obtain ⟨tw,wt,-,-⟩ := W.short d
    have late := G.late so ow d away
    rcases Frame.saw_right W G V H X low top so ow (by linarith) d away (by linarith) with eq|⟨t₁,w₁,d₁,a,b,mid,why⟩
    · omega
    obtain ⟨-,mR⟩ := H.band d₁
    rcases why with old|⟨⟨o₁,so₁,ow₁,no⟩,-,-⟩
    · have ow₁ : o < w₁ := by
        by_contra! g
        exact away (mid o g ow)
      have := T (n:=n+1) (z:=o) (by omega) mR so (by linarith) (fun u p q => old.1 u p (q.trans_lt ow₁)) o so le_rfl
      have := (W.ends (this (n+1) (by omega) le_rfl)).1
      rw [add_sub_cancel_right] at this
      exact (away this).elim
    obtain ⟨tw₁,wt₁,-,-⟩ := W.short d₁
    have late₁ := G.late so₁ ow₁ d₁ no
    obtain ⟨c,sc,ct,age,side,here,lft,-⟩ := Frame.life_wall W G V H (by omega) mR d₁ so₁ ow₁ no (by linarith) (by linarith)
    have stands (u) (cu : c ≤ u) (uw : u < w) : M n u := by
      rcases lt_or_ge u w₁ with g|g
      · have := (W.ends (lft u cu g (n+1) (by omega) le_rfl)).1
        rwa [add_sub_cancel_right] at this
      exact mid u g uw
    have same (u) (cu : c ≤ u) (uw : u < w) : A n u = A n c := by
      have := H.donor (n:=n+1) (by omega) mR sc cu (by linarith) side
        (fun v p q => by rw [add_sub_cancel_right]; exact stands v p (q.trans_lt uw))
      rwa [add_sub_cancel_right] at this
    have load (u) (cu : c ≤ u) (uw : u < w₁) : A (n+1) u = A n c+1 := by
      have := H.load (n:=n+1) (by omega) mR sc cu (by linarith) side (fun v p q => here v p (q.trans_lt uw))
      rwa [add_sub_cancel_right] at this
    have now := same t (by linarith) tw
    have more := load t₁ ct tw₁
    have := ih (n:=n+1) (by push_cast at far ⊢; omega) d₁ so₁ ow₁ no (by linarith)
    omega

include W G V H low top in
/-- Then its donors fall down to an old member, 268 dwells a pitch. -/
theorem sink (i : ℕ) : ∀ {n : ℤ} {o t w : ℝ}, n = L+i → n < R → D n t w → s ≤ o → o < w → ¬M n o →
    i+2 ≤ A n t → w+(i+1)*(268*h)+60*h ≤ E →
    ∃ m t' w', D m t' w' ∧ m < n ∧ w ≤ w' ∧ w' ≤ w+((n:ℝ)-m)*(268*h) ∧ ∀ u, s ≤ u → u < w' → M m u := by
  have pos := W.pos
  induction i with
  | zero =>
    intro n o t w hn nR d so ow away full room
    obtain rfl : n = L := by simpa using hn
    push_cast at room
    obtain ⟨tw,wt,-,-⟩ := W.short d
    have late := G.late so ow d away
    obtain ⟨b,sb,bt,age,side,here,lft,-⟩ := Frame.life_wall W G V H le_rfl nR d so ow away (by linarith) (by linarith)
    have loads (u) (bu : b ≤ u) (uw : u < w) : 0 < A (n-1) u ∧ A (n-1) u < A n u := by
      have base := H.load le_rfl nR sb bt (by linarith) side (fun u p q => here u p (q.trans_lt tw))
      rw [H.donor le_rfl nR sb bu (by linarith) side (fun v p q => H.lip (by linarith) (by linarith)),
        H.load le_rfl nR sb bu (by linarith) side (fun v p q => here v p (q.trans_lt uw))]
      omega
    exact (Frame.stranded W G V H low top le_rfl nR d (by linarith) sb side age lft loads (by linarith)
      (fun u p q => H.lip (by linarith) (by linarith))).elim
  | succ i ih =>
    intro n o t w hn nR d so ow away full room
    have grow : (0:ℝ) ≤ (i+1)*(268*h) := by positivity
    have step : ((i+1:ℕ)+1:ℝ)*(268*h) = (i+1)*(268*h)+268*h := by push_cast; ring
    rw [step] at room
    have Lp : L < n := by push_cast at hn; omega
    have Ln := Lp.le
    have pR : n-1 < R := by omega
    have one : ((n:ℝ)-((n-1:ℤ):ℝ))*(268*h) = 268*h := by push_cast; ring
    obtain ⟨tw,wt,-,dead⟩ := W.short d
    have late := G.late so ow d away
    obtain ⟨b,sb,bt,age,side,here,lft,-⟩ := Frame.life_wall W G V H Ln nR d so ow away (by linarith) (by linarith)
    have base := H.load Ln nR sb bt (by linarith) side (fun u p q => here u p (q.trans_lt tw))
    have stands (u) (bu : b ≤ u) (uw : u < w) : M (n-1) u := (W.ends (lft u bu uw n Ln le_rfl)).1
    have loads (u) (bu : b ≤ u) (uw : u < w) : 0 < A (n-1) u ∧ A (n-1) u < A n u := by
      rw [H.donor Ln nR sb bu (by linarith) side (fun v p q => stands v p (q.trans_lt uw)),
        H.load Ln nR sb bu (by linarith) side (fun v p q => here v p (q.trans_lt uw))]
      omega
    by_cases all : ∀ u, b ≤ u → u ≤ w+268*h → M (n-1) u
    · exact (Frame.stranded W G V H low top Ln nR d (by linarith) sb side age lft loads (by linarith) all).elim
    push Not at all
    obtain ⟨u,bu,uw,no⟩ := all
    obtain ⟨t',w',d',bw',wu,keep⟩ := H.gone (by omega) pR sb.le bu (by linarith) (stands b le_rfl (by linarith)) no
    obtain ⟨tw',wt',-,dead'⟩ := W.short d'
    have ww : w ≤ w' := by
      by_contra! g
      exact dead' (stands w' bw'.le g)
    have tb : b ≤ t' := by linarith
    by_cases old : ∀ v, s ≤ v → v < w' → M (n-1) v
    · exact ⟨n-1,t',w',d',by omega,ww,by rw [one]; linarith,old⟩
    push Not at old
    obtain ⟨o',so',ow',away'⟩ := old
    have load' := H.donor Ln nR sb tb (by linarith) side (fun v p q => keep v p (q.trans_lt tw'))
    obtain ⟨m,t₂,w₂,d₂,mn,p,q,old⟩ := ih (n:=n-1) (by push_cast at hn; omega) pR d' so' ow' away' (by omega) (by linarith)
    refine ⟨m,t₂,w₂,d₂,by omega,ww.trans p,?_,old⟩
    have : ((n:ℝ)-m)*(268*h) = (((n-1:ℤ):ℝ)-m)*(268*h)+268*h := by push_cast; ring
    linarith

/-- The sum k+(k+1)+...+N. -/
def ladder (N k : ℕ) : ℕ := ∑ i ∈ Finset.Icc k N, i

theorem ladder_step {N k k' : ℕ} (lt : k < k') (le : k ≤ N) : k+ladder N k' ≤ ladder N k := by
  unfold ladder
  rw [←Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨le_rfl,le⟩),add_comm]
  refine Nat.add_le_add_right (Finset.sum_le_sum_of_subset fun i hi => ?_) _
  have := Finset.mem_Icc.mp hi
  exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,this.2⟩⟩

theorem ladder_anti {N k k' : ℕ} (le : k ≤ k') : ladder N k' ≤ ladder N k :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left le)

/-- What may pass before the row is closed, with k pitches outside the block and N in all: P dwells to fill each of them,
and 268 dwells a pitch for the fall. -/
def sinkPrice (P : ℝ) (N k : ℕ) : ℝ := P*ladder N k+268*ladder N (k+1)

theorem sinkPrice_anti (P0 : 0 ≤ P) {N k k' : ℕ} (le : k ≤ k') : sinkPrice P N k' ≤ sinkPrice P N k := by
  have a : (ladder N k':ℝ) ≤ ladder N k := by exact_mod_cast ladder_anti le
  have b : (ladder N (k'+1):ℝ) ≤ ladder N (k+1) := by exact_mod_cast ladder_anti (Nat.succ_le_succ le)
  unfold sinkPrice
  linarith [mul_le_mul_of_nonneg_left a P0]

theorem sinkPrice_step (P0 : 0 ≤ P) {N k k' : ℕ} (lt : k < k') (le : k' ≤ N) : P*k+268*k'+sinkPrice P N k' ≤ sinkPrice P N k := by
  have a : (k:ℝ)+ladder N k' ≤ ladder N k := by exact_mod_cast ladder_step lt (by omega)
  have b : (k':ℝ)+ladder N (k'+1) ≤ ladder N (k+1) := by
    exact_mod_cast (ladder_step (Nat.lt_succ_self k') le).trans (ladder_anti (by omega))
  unfold sinkPrice
  linarith [mul_le_mul_of_nonneg_left a P0]

theorem sinkPrice_pos (P0 : 0 ≤ P) (N k : ℕ) : 0 ≤ sinkPrice P N k := by unfold sinkPrice; positivity

theorem sinkPrice_fill (P0 : 0 ≤ P) {N k : ℕ} (le : k ≤ N) : P*k ≤ sinkPrice P N k := by
  have a : (k:ℝ) ≤ ladder N k := by exact_mod_cast (Nat.le_add_right _ _).trans (ladder_step (Nat.lt_succ_self k) le)
  have := mul_le_mul_of_nonneg_left a P0
  have b : (0:ℝ) ≤ 268*ladder N (k+1) := by positivity
  unfold sinkPrice
  linarith

theorem sinkPrice_42 : sinkPrice 2536 42 1 = 2531744 := by
  have a : ladder 42 1 = 903 := by decide
  have b : ladder 42 2 = 902 := by decide
  unfold sinkPrice
  rw [a,b]
  norm_num

include W G V H low in
/-- When the last pitch comes back, the row is closed for good. -/
theorem sink_shut (LR : L < R) (tip : ∀ z, J R z ↔ M (R-1) z) (dead : ¬M (R-1) s) {y : ℝ} (sy : s ≤ y) (yE : y+2*h ≤ E)
    (m : M (R-1) y) : ∃ b, s ≤ b ∧ b ≤ y ∧ ∀ n t w, D n t w → ¬b < w := by
  have pos := W.pos
  obtain ⟨b,sb,by',run,new,-⟩ := H.born (n:=R-1) (by omega) (by omega) le_rfl sy (by linarith) dead m
  have here (u) (bu : b ≤ u) (ub : u ≤ b+h) : M (R-1) u := by
    by_contra gone
    obtain ⟨t,w,d,bw,wu,-⟩ := H.gone (by omega) (by omega) sb.le bu (by linarith) (run b le_rfl by') gone
    obtain ⟨o,p,q,no⟩ := new (max s (b-h)) (max_lt sb (by linarith))
    have := G.late (o:=o) ((le_max_left _ _).trans p) (by linarith) d no
    have := (le_max_right s (b-h)).trans p
    linarith
  have lft := V.tied (n:=R-1) (o:=s) (y:=b) (z:=b+h) (by omega) (by omega) le_rfl sb.le (by linarith) (by linarith)
    (by linarith) dead here
  refine ⟨b,sb.le,by',W.shut H.band (by linarith) (fun m Lm mR => ?_) (fun x Lx xR u bu ub => ?_)⟩
  · rcases (show m ≤ R-1 ∨ m = R by omega) with a|rfl
    · exact lft b le_rfl (by linarith) m Lm a
    exact (tip b).mpr (run b le_rfl by')
  exact (W.ends (lft u bu.le ub.le x Lx (by omega))).2

include W G V H X T low top size in
/-- The count. -/
theorem sink_quiet (LR : L < R) (P0 : 0 ≤ P) (tip : ∀ z, J R z ↔ M (R-1) z) (dead : ¬M (R-1) s) (FE : F+12000*h ≤ E)
    (fill : ∀ x (k : ℕ), s ≤ x → x+P*k*h ≤ F → (∀ n, L ≤ n → n < R-k → M n x) →
      (∀ n t w, D n t w → x < w → ¬w ≤ x+P*k*h) → M (R-1) (x+P*k*h))
    (a : ℕ) : ∀ {x : ℝ}, s ≤ x → L+a ≤ R → (∀ n, L ≤ n → n < R → (∀ u, s ≤ u → u ≤ x → M n u) → n < L+a) →
      x+sinkPrice P (R-L).toNat (R-L-a).toNat*h ≤ F →
      ∃ y, s ≤ y ∧ y ≤ x+sinkPrice P (R-L).toNat (R-L-a).toNat*h ∧ ∀ n t w, D n t w → ¬y < w := by
  have pos := W.pos
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro x sx aR block room
  have p0 := mul_nonneg (sinkPrice_pos P0 (R-L).toNat (R-L-a).toNat) pos.le
  -- the block may be shorter than a
  by_cases tight : ∀ n, L ≤ n → n < L+a → ∀ u, s ≤ u → u ≤ x → M n u
  swap
  · push Not at tight
    obtain ⟨n,Ln,na,u,su,ux,no⟩ := tight
    have cheap := mul_le_mul_of_nonneg_right (sinkPrice_anti P0 (N:=(R-L).toNat)
      (show (R-L-a).toNat ≤ (R-L-((n-L).toNat:ℕ)).toNat by omega)) pos.le
    obtain ⟨y,sy,hy,none⟩ := ih (n-L).toNat (by omega) sx (by omega) (fun n' Ln' nR' old => by
      by_contra! g
      have := T Ln' nR' sx (by linarith) old u su ux
      exact no (W.ends (this n Ln (by omega))).2) (by linarith)
    exact ⟨y,sy,by linarith,none⟩
  let k := (R-L-a).toNat
  have kZ : (k:ℤ) = R-L-a := by simp only [k]; omega
  have kN : k ≤ (R-L).toNat := by omega
  have pay := mul_le_mul_of_nonneg_right (sinkPrice_fill P0 kN) pos.le
  have pk : 0 ≤ P*k*h := by positivity
  -- the block shrinks to [L,m) at w'
  have next {m : ℤ} {t' w' : ℝ} (d : D m t' w') (xw : x < w') (old : ∀ u, s ≤ u → u < w' → M m u)
      (soon : w' ≤ x+P*k*h+268*(R-m)*h) :
      ∃ y, s ≤ y ∧ y ≤ x+sinkPrice P (R-L).toNat k*h ∧ ∀ n t w, D n t w → ¬y < w := by
    obtain ⟨Lm,mR⟩ := H.band d
    have ma := block m Lm mR (fun u p q => old u p (q.trans_lt xw))
    have cast : (((R-L-((m-L).toNat:ℕ)).toNat:ℕ):ℝ) = R-m := by
      have : (((R-L-((m-L).toNat:ℕ)).toNat:ℕ):ℤ) = R-m := by omega
      exact_mod_cast this
    have cost := mul_le_mul_of_nonneg_right (sinkPrice_step P0 (N:=(R-L).toNat) (k:=k)
      (k':=(R-L-((m-L).toNat:ℕ)).toNat) (by omega) (by omega)) pos.le
    rw [cast] at cost
    have q0 := mul_nonneg (sinkPrice_pos P0 (R-L).toNat (R-L-((m-L).toNat:ℕ)).toNat) pos.le
    have room' : x+sinkPrice P (R-L).toNat k*h ≤ F := room
    have fits : w'+sinkPrice P (R-L).toNat (R-L-((m-L).toNat:ℕ)).toNat*h ≤ x+sinkPrice P (R-L).toNat k*h := by
      linear_combination soon+cost
    obtain ⟨y,sy,hy,none⟩ := ih (m-L).toNat (by omega) (x:=w') (by linarith) (by omega) (fun n' Ln' nR' old' => by
      by_contra! g
      have := T Ln' nR' (by linarith) (by linarith) old' w' (by linarith) le_rfl
      exact (W.short d).2.2.2 (W.ends (this m Lm (by omega))).2) (by linarith)
    exact ⟨y,sy,by linarith,none⟩
  by_cases calm : ∀ n t w, D n t w → x < w → ¬w ≤ x+P*k*h
  · have m := fill x k sx (by linarith) (fun n Ln nk => tight n Ln (by omega) x sx le_rfl) calm
    obtain ⟨b,sb,hb,none⟩ := sink_shut W G V H low LR tip dead (by linarith) (by linarith) m
    exact ⟨b,sb,by linarith,none⟩
  push Not at calm
  obtain ⟨n,t,w,d,xw,wx⟩ := calm
  obtain ⟨Ln,nR⟩ := H.band d
  have nR' : (n:ℝ) ≤ R := by exact_mod_cast nR.le
  by_cases old : ∀ u, s ≤ u → u < w → M n u
  · exact next d xw old (by linarith [mul_nonneg (show (0:ℝ) ≤ 268*(R-n) by linarith) pos.le])
  push Not at old
  obtain ⟨o,so,ow,away⟩ := old
  have many := heavy W G V H X T low top size (R-n).toNat (by omega) d so ow away (by linarith)
  have cap : ((n-L).toNat+1:ℝ)*(268*h) ≤ 42*(268*h) := by
    have : ((n-L).toNat:ℝ) ≤ 41 := by exact_mod_cast (show (n-L).toNat ≤ 41 by omega)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨m,t',w',d',mn,p,q,old'⟩ := sink W G V H low top (n-L).toNat (by omega) nR d so ow away many (by linarith)
  refine next d' (xw.trans_le p) old' ?_
  have : ((n:ℝ)-m)*(268*h) ≤ (R-m)*(268*h) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith
end
end
end Gacs.Paper.Frontier.Front
