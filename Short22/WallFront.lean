module

public import Short22.EndFrame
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

/-! The band of `EndFrame` once the last pitch at the wall is gone. From the date s₁ on every refill is tied through to the
lip, and a refill that stands then was born from the lip's side. So a hole that a lost refill leaves cannot close behind
its donor, and the losses run down the chain of donors to an old member that carries a load. Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s s₁ E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

/-- From s₁ on: the stays of refills are tied through to the left lip, and no refill that stands then or later was born
from the right. -/
structure Wall (L R : ℤ) (s s₁ E : ℝ) (M J : ℤ → ℝ → Prop) (C : ℤ → ℝ → Prop) : Prop where
  tied : ∀ {n o y z}, L ≤ n → n < R → s ≤ o → o ≤ y → y ≤ z → s₁ ≤ z → z ≤ E → ¬M n o →
    (∀ u, y ≤ u → u ≤ z → M n u) → ∀ u, y ≤ u → u ≤ z → left J L n u
  side : ∀ {n b z}, L ≤ n → n < R → s < b → b ≤ z → s₁ ≤ z → z ≤ E → (∀ u, b ≤ u → u ≤ z → M n u) →
    (∀ u < b, ∃ y, u ≤ y ∧ y < b ∧ ¬M n y) → ¬C n b

section
variable (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (V : Wall L R s s₁ E M J C)
  (H : Frame L R h s E M J D A B C) (low : z₀ ≤ s) (top : E ≤ z₁)
include W G V H low top

omit low top in
/-- The life of a lost refill: it was born from its left neighbour. -/
theorem Frame.life_wall {n : ℤ} {o t w : ℝ} (Ln : L ≤ n) (nR : n < R) (d : D n t w) (so : s ≤ o) (ow : o < w)
    (away : ¬M n o) (late : s₁ ≤ t) (room : w ≤ E) :
    ∃ b, s < b ∧ b ≤ t ∧ b+254*h ≤ w ∧ B n b ∧ (∀ u, b ≤ u → u < w → M n u) ∧ (∀ u, b ≤ u → u < w → left J L n u) ∧
      ∀ u < b, ∃ y, u ≤ y ∧ y < b ∧ ¬M n y := by
  have pos := W.pos
  obtain ⟨tw,wt,-,dead⟩ := W.short d
  have ot : o < t := by
    by_contra! no
    exact away (H.stay d o no ow)
  obtain ⟨b,ob,bt,run,new,side⟩ := H.born Ln nR so ot.le (by linarith) away (H.stay d t le_rfl tw)
  have sb : s < b := so.trans_lt ob
  have here (u) (bu : b ≤ u) (uw : u < w) : M n u := by
    rcases le_total u t with g|g
    · exact run u bu g
    exact H.stay d u g uw
  have lft (u) (bu : b ≤ u) (uw : u < w) : left J L n u := by
    have cap : max u t < w := max_lt uw tw
    exact V.tied Ln nR so ob.le (bu.trans (le_max_left u t)) (late.trans (le_max_right u t)) (by linarith) away
      (fun v p q => here v p (q.trans_lt cap)) u bu (le_max_left u t)
  have age : b+254*h ≤ w := by
    obtain ⟨y,p,q,no⟩ := new (max o (b-h)) (max_lt ob (by linarith))
    have := G.late (so.trans ((le_max_left _ _).trans p)) (by linarith) d no
    have := (le_max_right o (b-h)).trans p
    linarith
  exact ⟨b,sb,bt,age,side.resolve_right (V.side Ln nR sb bt late (by linarith) run new),here,lft,new⟩

/-- The donor of a lost refill does not stand for 268 dwells more. -/
theorem Frame.stranded {n : ℤ} {b t w : ℝ} (Ln : L ≤ n) (nR : n < R) (d : D n t w) (late : s₁ ≤ w) (sb : s < b) (kid : B n b)
    (age : b+254*h ≤ w)
    (lft : ∀ u, b ≤ u → u < w → left J L n u) (loads : ∀ u, b ≤ u → u < w → 0 < A (n-1) u ∧ A (n-1) u < A n u)
    (room : w+320*h ≤ E) (all : ∀ u, b ≤ u → u ≤ w+268*h → M (n-1) u) : False := by
  have pos := W.pos
  obtain ⟨tw,wt,-,dead⟩ := W.short d
  have links (u) (bu : b ≤ u) (uw : u < w) : (L < n → J (n-1) u) ∧ J n u :=
    ⟨fun lt => lft u bu uw _ (by omega) (by omega),lft u bu uw n Ln le_rfl⟩
  obtain ⟨z,wz,zw,tie⟩ : ∃ z, w ≤ z ∧ z ≤ w+267*h ∧ J n z := by
    by_contra! none
    have := H.pass (z:=w+267*h) Ln nR sb kid (by linarith) (by linarith) (by linarith)
      (fun u p q => all u p (by linarith)) links loads none
    linarith
  have absent (u) (wu : w ≤ u) (uw : u < w+87*h) : ¬M n u := fun m => by
    have := W.back Ln nR (show z₀ ≤ t by linarith) tw.le wu (by linarith) (H.stay d t le_rfl tw) dead m
    linarith
  have old {t' w' : ℝ} (d' : D n t' w') (a : w+87*h ≤ w') : w+341*h ≤ w' := by
    have := G.late (o:=w+86*h) (by linarith) (by linarith) d' (absent _ (by linarith) (by linarith))
    linarith
  obtain ⟨c,wc,cz,run,new,side⟩ := H.born Ln nR (show s ≤ w by linarith) wz (by linarith) dead (W.ends tie).2
  have bare (u) (wu : w ≤ u) (uc : u < c) : ¬J n u := fun g => by
    have m := (W.ends g).2
    have wu' : w+87*h ≤ u := by
      by_contra! g
      exact absent u wu g m
    obtain ⟨y,uy,yc,no⟩ := new u uc
    obtain ⟨t',w',d',a,b',-⟩ := H.gone Ln nR (show s ≤ u by linarith) uy (by linarith) m no
    have := old d' (by linarith)
    linarith
  exact V.side Ln nR (by linarith) le_rfl (by linarith) (by linarith)
    (fun u p q => by rw [le_antisymm q p]; exact run c le_rfl cz) new (side.resolve_left (H.barren Ln nR sb kid (by linarith) wc
    (by linarith) (fun u p q => all u p (by linarith)) links loads bare))

/-- A refill that is lost with more load than pitches behind it takes a loaded old member with it. -/
theorem Frame.fall (i : ℕ) : ∀ {n : ℤ} {o t w : ℝ}, n = L+i → n < R → D n t w → s₁+h ≤ w → s ≤ o → o < w → ¬M n o →
    i+2 ≤ A n t → w+(i+1)*(268*h)+60*h ≤ E →
    ∃ m t' w', D m t' w' ∧ w ≤ w' ∧ w' ≤ w+(i+1)*(268*h) ∧ Paid s M A m w' := by
  have pos := W.pos
  induction i with
  | zero =>
    intro n o t w hn nR d late so ow away full room
    obtain rfl : n = L := by simpa using hn
    push_cast at room
    obtain ⟨tw,wt,-,-⟩ := W.short d
    obtain ⟨b,sb,bt,age,side,here,lft,-⟩ := Frame.life_wall W G V H le_rfl nR d so ow away (by linarith) (by linarith)
    have base := H.load le_rfl nR sb bt (by linarith) side (fun u p q => here u p (q.trans_lt tw))
    have loads (u) (bu : b ≤ u) (uw : u < w) : 0 < A (n-1) u ∧ A (n-1) u < A n u := by
      rw [H.donor le_rfl nR sb bu (by linarith) side (fun v p q => H.lip (by linarith) (by linarith)),
        H.load le_rfl nR sb bu (by linarith) side (fun v p q => here v p (q.trans_lt uw))]
      omega
    exact (Frame.stranded W G V H low top le_rfl nR d (by linarith) sb side age lft loads (by linarith)
      (fun u p q => H.lip (by linarith) (by linarith))).elim
  | succ i ih =>
    intro n o t w hn nR d late so ow away full room
    have grow : (0:ℝ) ≤ (i+1)*(268*h) := by positivity
    have step : ((i+1:ℕ)+1:ℝ)*(268*h) = (i+1)*(268*h)+268*h := by push_cast; ring
    rw [step] at room ⊢
    have Lp : L < n := by push_cast at hn; omega
    have Ln := Lp.le
    have pR : n-1 < R := by omega
    obtain ⟨tw,wt,-,dead⟩ := W.short d
    obtain ⟨b,sb,bt,age,side,here,lft,-⟩ := Frame.life_wall W G V H Ln nR d so ow away (by linarith) (by linarith)
    have base := H.load Ln nR sb bt (by linarith) side (fun u p q => here u p (q.trans_lt tw))
    have stands (u) (bu : b ≤ u) (uw : u < w) : M (n-1) u := (W.ends (lft u bu uw n Ln le_rfl)).1
    have loads (u) (bu : b ≤ u) (uw : u < w) : 0 < A (n-1) u ∧ A (n-1) u < A n u := by
      rw [H.donor Ln nR sb bu (by linarith) side (fun v p q => stands v p (q.trans_lt uw)),
        H.load Ln nR sb bu (by linarith) side (fun v p q => here v p (q.trans_lt uw))]
      omega
    have more : (0:ℝ) ≤ i*(268*h) := by positivity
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
    · exact ⟨n-1,t',w',d',ww,by linarith,old,b,sb.le,bw',(loads b le_rfl (by linarith)).1⟩
    push Not at old
    obtain ⟨o',so',ow',away'⟩ := old
    have load' := H.donor Ln nR sb tb (by linarith) side (fun v p q => keep v p (q.trans_lt tw'))
    obtain ⟨m,t₂,w₂,d₂,p,q,old⟩ := ih (n:=n-1) (by push_cast at hn; omega) pR d' (by linarith) so' ow' away' (by omega) (by linarith)
    exact ⟨m,t₂,w₂,d₂,ww.trans p,by linarith,old⟩

end

/-- What the loss of a refill from s₁ on says. -/
theorem Frame.saw (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (V : Wall L R s s₁ E M J C)
    (H : Frame L R h s E M J D A B C) (X : EndCauses R h s E M J D A) (low : z₀ ≤ s) (top : E ≤ z₁)
    {n : ℤ} {o t w : ℝ} (so : s ≤ o) (ow : o < w) (room : w+50*h ≤ E) (d : D n t w) (away : ¬M n o) (late : s₁+h ≤ w) :
    A n t = 43 ∨ ∃ m t' w', D m t' w' ∧ w' ≤ w ∧ w ≤ w'+532*h ∧
      (Paid s M A m w' ∨ ((∃ o, s ≤ o ∧ o < w' ∧ ¬M m o) ∧ A n t < A m t' ∧ A m t' ≤ 43)) := by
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
  refine ⟨n+1,t₁,w₁,d₁,by linarith,by linarith,?_⟩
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

/-- From s₁ on a refill is lost shortly before or after the loss of a loaded old member, or shortly after s₁. -/
theorem wall_toll (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (V : Wall L R s s₁ E M J C)
    (H : Frame L R h s E M J D A B C) (X : EndCauses R h s E M J D A) (low : z₀ ≤ s) (top : E ≤ z₁)
    (size : R ≤ L+42) {n : ℤ} {o t w : ℝ} (d : D n t w) (so : s ≤ o) (ow : o < w) (away : ¬M n o)
    (room : w+11400*h ≤ E) : w ≤ s₁+22900*h ∨
      ∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h := by
  have pos := W.pos
  obtain ⟨m,t',w',d',a,b,early|old|⟨full,o,so,ow,no⟩⟩ := back_to_source (S:=fun w => w < s₁+h) (s:=s) (E:=E) (M:=M) (A:=A)
    pos (fun {n o t w} so ow room d away => by
      rcases lt_or_ge w (s₁+h) with g|g
      · exact .inl g
      exact .inr (Frame.saw W G V H X low top so ow room d away g)) 43 d so ow away (by omega) (by linarith)
  · push_cast at b
    exact .inl (by linarith [show w' < s₁+h from early])
  · exact .inr ⟨m,t',w',d',old,by linarith,by push_cast at b; linarith⟩
  push_cast at b
  rcases lt_or_ge w' (s₁+h) with g|g
  · exact .inl (by linarith)
  obtain ⟨Lm,mR⟩ := H.band d'
  have hi : (m-L).toNat ≤ 41 := by omega
  have cap : ((m-L).toNat+1:ℝ)*(268*h) ≤ 42*(268*h) := by
    have : ((m-L).toNat:ℝ) ≤ 41 := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨m₂,t₂,w₂,d₂,p,q,old⟩ := Frame.fall W G V H low top (m-L).toNat (by omega) mR d' g so ow no (by omega) (by linarith)
  exact .inr ⟨m₂,t₂,w₂,d₂,old,by linarith,by linarith⟩
end
end Gacs.Paper.Frontier.Front
