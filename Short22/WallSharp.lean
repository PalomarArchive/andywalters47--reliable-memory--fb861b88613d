module

public import Short22.WallFront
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

/-! Once the last pitch at the wall is gone, the higher load that a lost refill saw stood one pitch to its right, and was
its own child. A member that carries more load than it has pitches behind it takes an old member with it, later. A member
that carries less follows its child within 268 dwells, and so on to the right up to an old member. So a loss comes at most
268 dwells a pitch after the loss of an old member further right. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s s₁ E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

/-- `Frame.saw` with the pitch named: the higher load stood on the right. -/
theorem Frame.saw_right (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (V : Wall L R s s₁ E M J C)
    (H : Frame L R h s E M J D A B C) (X : EndCauses R h s E M J D A) (low : z₀ ≤ s) (top : E ≤ z₁)
    {n : ℤ} {o t w : ℝ} (so : s ≤ o) (ow : o < w) (room : w+50*h ≤ E) (d : D n t w) (away : ¬M n o) (late : s₁+h ≤ w) :
    A n t = 43 ∨ ∃ t' w', D (n+1) t' w' ∧ w' ≤ w ∧ w ≤ w'+532*h ∧ (∀ u, w' ≤ u → u < w → M n u) ∧
      (Paid s M A (n+1) w' ∨ ((∃ o, s ≤ o ∧ o < w' ∧ ¬M (n+1) o) ∧ A n t < A (n+1) t' ∧ A (n+1) t' ≤ 43)) := by
  have pos := W.pos
  obtain ⟨Ln,nR⟩ := H.band d
  obtain ⟨tw,wt,-,-⟩ := W.short d
  have ot : o < t := by
    by_contra! g
    exact away (H.stay d o g ow)
  have lt := V.tied Ln nR so ot.le le_rfl (by linarith) (by linarith) away
    (fun u p q => by rw [le_antisymm q p]; exact H.stay d t le_rfl tw) t le_rfl le_rfl
  refine ((X d so ow (by linarith) away).resolve_left (fun thin => thin.1 (lt n Ln le_rfl))).imp_right ?_
  rintro ⟨i,oi,it,ti,mid,-,link,more⟩
  obtain ⟨b,sb,bt,-,side,here,lft,new⟩ := Frame.life_wall W G V H Ln nR d so ow away (by linarith) (by linarith)
  have bi : b ≤ i := by
    by_contra! g
    obtain ⟨y,p,q,no⟩ := new i g
    exact no (mid y p (q.le.trans bt))
  have iw : i < w := it.trans_lt tw
  have base := H.load Ln nR sb bt (by linarith) side (fun u p q => here u p (q.trans_lt tw))
  have mate := H.donor Ln nR sb bi (by linarith) side
    (fun u p q => (W.ends (lft u p (q.trans_lt iw) n Ln le_rfl)).1)
  have more : A n t < A (n+1) i := more.resolve_left (by omega)
  obtain ⟨n',t',w',hn,-,-,d',a,c⟩ := W.cut (m:=n+1) (by omega) (by omega) (show z₀ ≤ i by linarith) it (by linarith) link
    (fun g => W.last d ⟨lt n Ln le_rfl,g⟩)
  have here' : n' = n+1 := by
    rcases hn with rfl|rfl
    · rfl
    simp only [add_sub_cancel_right] at d'
    exact ((W.short d').2.2.2 (mid w' a.le c)).elim
  subst here'
  have mR := (H.band d').2
  obtain ⟨t₁,w₁,d₁,p,q,keep⟩ := H.gone (by omega) mR (show s ≤ i by linarith) a.le (by linarith) (W.ends link).2
    (W.short d').2.2.2
  obtain ⟨tw₁,-,-,-⟩ := W.short d₁
  refine ⟨t₁,w₁,d₁,by linarith,by linarith,fun u x y => ?_,?_⟩
  · rcases le_total u t with g|g
    · exact mid u (p.le.trans x) g
    exact H.stay d u g y
  by_cases old : ∀ u, s ≤ u → u < w₁ → M (n+1) u
  · exact .inl ⟨old,i,by linarith,p,by omega⟩
  push Not at old
  obtain ⟨o₁,so₁,ow₁,no⟩ := old
  have o₁i : o₁ < i := by
    by_contra! g
    exact no (keep o₁ g ow₁)
  have o₁t : o₁ < t₁ := by
    by_contra! g
    exact no (H.stay d₁ o₁ g ow₁)
  have eq : A (n+1) t₁ = A (n+1) i := by
    rcases le_total t₁ i with g|g
    · exact H.same (by omega) mR so₁ o₁t g (by linarith) no (fun u x y => H.stay d₁ u x (y.trans_lt p))
    exact (H.same (by omega) mR so₁ o₁i g (by linarith) no (fun u x y => keep u x (y.trans_lt tw₁))).symm
  exact .inr ⟨⟨o₁,so₁,ow₁,no⟩,by omega,H.cap _ _⟩

/-- A lost refill of the wall phase: an old member goes later, or one further right went a little earlier. -/
theorem toll_right (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (V : Wall L R s s₁ E M J C)
    (H : Frame L R h s E M J D A B C) (X : EndCauses R h s E M J D A) (low : z₀ ≤ s) (top : E ≤ z₁)
    (size : R ≤ L+42) (i : ℕ) : ∀ {n : ℤ} {o t w : ℝ}, R ≤ n+i → D n t w → s ≤ o → o < w → ¬M n o → w+11400*h ≤ E →
      w ≤ s₁+533*h+i*(268*h) ∨
      ((n-L).toNat+2 ≤ A n t ∧ ∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w ≤ w' ∧ w' ≤ w+11300*h) ∨
      ∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ n < m ∧ w' ≤ w ∧ w ≤ w'+((m:ℝ)-n)*(268*h)+264*h := by
  have pos := W.pos
  induction i with
  | zero =>
    intro n o t w far d
    have := (H.band d).2
    push_cast at far
    omega
  | succ i ih =>
    intro n o t w far d so ow away room
    have step : ((i+1:ℕ):ℝ)*(268*h) = i*(268*h)+268*h := by push_cast; ring
    have g₀ : (0:ℝ) ≤ i*(268*h) := by positivity
    rw [step]
    obtain ⟨Ln,nR⟩ := H.band d
    obtain ⟨tw,wt,-,-⟩ := W.short d
    rcases lt_or_ge w (s₁+h) with g|late
    · exact .inl (by linarith)
    by_cases full : (n-L).toNat+2 ≤ A n t
    · have cap : ((n-L).toNat+1:ℝ)*(268*h) ≤ 42*(268*h) := by
        have : ((n-L).toNat:ℝ) ≤ 41 := by exact_mod_cast (show (n-L).toNat ≤ 41 by omega)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      obtain ⟨m,t',w',d',p,q,old⟩ := Frame.fall W G V H low top (n-L).toNat (by omega) nR d late so ow away full (by linarith)
      exact .inr (.inl ⟨full,m,t',w',d',old,p,by linarith⟩)
    rcases Frame.saw_right W G V H X low top so ow (by linarith) d away late with eq|⟨t₁,w₁,d₁,a,b,mid,why⟩
    · omega
    rcases why with old|⟨⟨o₁,so₁,ow₁,no⟩,-,-⟩
    · refine .inr (.inr ⟨n+1,t₁,w₁,d₁,old,by omega,a,?_⟩)
      push_cast
      linarith
    rcases lt_or_ge w₁ (s₁+h) with g|late₁
    · exact .inl (by linarith)
    -- the neighbour was a child of n
    obtain ⟨-,mR⟩ := H.band d₁
    obtain ⟨tw₁,wt₁,-,-⟩ := W.short d₁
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
    obtain ⟨b',sb',bt',-,side',here',-,-⟩ := Frame.life_wall W G V H Ln nR d so ow away (by linarith) (by linarith)
    have base := H.load Ln nR sb' bt' (by linarith) side' (fun u p q => here' u p (q.trans_lt tw))
    have now := same t (by linarith) tw
    have soon : w ≤ w₁+268*h := by
      by_contra! slow
      refine Frame.stranded W G V H low top (n:=n+1) (by omega) mR d₁ (by linarith) sc side age lft (fun u p q => ?_) (by linarith)
        (fun u p q => ?_)
      · rw [add_sub_cancel_right,load u p q,same u p (by linarith)]
        omega
      rw [add_sub_cancel_right]
      exact stands u p (by linarith)
    have more := load t₁ ct tw₁
    rcases ih (n:=n+1) (by push_cast at far ⊢; omega) d₁ so₁ ow₁ no (by linarith) with e|⟨heavy,-⟩|⟨m,t',w',d',old,nm,p,q⟩
    · exact .inl (by linarith)
    · omega
    refine .inr (.inr ⟨m,t',w',d',old,by omega,p.trans a,?_⟩)
    push_cast at q
    linarith
end
end Gacs.Paper.Frontier.Front
