module

public import Middle22.ElderFall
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

/-! A band between a standing lip on the left and the wall of an end on the right, up to 42 pitches wide. The link R stands
for "the last pitch is there". Every member is tied through to the lip or to the wall. A loss is paid for by an old member
that carries a load, as in a middle band, with one exception. A row of at most 22 pitches at the wall that is open on its
left falls to pieces within 5800 dwells, unless the hole closes and then nothing is lost any more. Once the last pitch is
gone nothing is ever tied to the wall alone again. So this happens once in the whole history. Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s s₁ E E' : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

/-- `Half` without the cause of a loss. -/
structure Frame (L R : ℤ) (h s E : ℝ) (M J : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) (A : ℤ → ℝ → ℕ)
    (B C : ℤ → ℝ → Prop) : Prop where
  band : ∀ {n t w}, D n t w → L ≤ n ∧ n < R
  stay : ∀ {n t w}, D n t w → ∀ u, t ≤ u → u < w → M n u
  gone : ∀ {n y z}, L ≤ n → n < R → s ≤ y → y ≤ z → z ≤ E → M n y → ¬M n z →
    ∃ t w, D n t w ∧ y < w ∧ w ≤ z ∧ ∀ u, y ≤ u → u < w → M n u
  born : ∀ {n o z}, L ≤ n → n < R → s ≤ o → o ≤ z → z ≤ E → ¬M n o → M n z →
    ∃ b, o < b ∧ b ≤ z ∧ (∀ u, b ≤ u → u ≤ z → M n u) ∧ (∀ u < b, ∃ y, u ≤ y ∧ y < b ∧ ¬M n y) ∧ (B n b ∨ C n b)
  cap : ∀ n z, A n z ≤ 43
  /-- the load of a refill never changes -/
  same : ∀ {n o y z}, L ≤ n → n < R → s ≤ o → o < y → y ≤ z → z ≤ E → ¬M n o → (∀ u, y ≤ u → u ≤ z → M n u) →
    A n y = A n z
  lip : ∀ {z}, s ≤ z → z ≤ E → M (L-1) z
  load : ∀ {n b z}, L ≤ n → n < R → s < b → b ≤ z → z ≤ E → B n b → (∀ u, b ≤ u → u ≤ z → M n u) → A n z = A (n-1) b+1
  donor : ∀ {n b z}, L ≤ n → n < R → s < b → b ≤ z → z ≤ E → B n b → (∀ u, b ≤ u → u ≤ z → M (n-1) u) →
    A (n-1) z = A (n-1) b
  /-- a donor on the right stands for a while after the birth -/
  firm : ∀ {n b}, L ≤ n → n < R → s < b → b+30*h ≤ E → C n b →
    J (n+1) b ∧ (n+1 < R → ∃ u < b, ∀ z, u ≤ z → z ≤ b+30*h → M (n+1) z)
  /-- a loaded member that loses a child it gave to on its right, and stays open there, is lost -/
  pass : ∀ {n a w z}, L ≤ n → n < R → s < a → B n a → a+3*h ≤ w → w ≤ z → z ≤ E → (∀ u, a ≤ u → u ≤ z → M (n-1) u) →
    (∀ u, a ≤ u → u < w → (L < n → J (n-1) u) ∧ J n u) → (∀ u, a ≤ u → u < w → 0 < A (n-1) u ∧ A (n-1) u < A n u) →
    (∀ u, w ≤ u → u ≤ z → ¬J n u) → z < w+267*h
  /-- and it does not give again -/
  barren : ∀ {n a w b}, L ≤ n → n < R → s < a → B n a → a+3*h ≤ w → w < b → b ≤ E → (∀ u, a ≤ u → u ≤ b → M (n-1) u) →
    (∀ u, a ≤ u → u < w → (L < n → J (n-1) u) ∧ J n u) → (∀ u, a ≤ u → u < w → 0 < A (n-1) u ∧ A (n-1) u < A n u) →
    (∀ u, w ≤ u → u < b → ¬J n u) → ¬B n b

/-- The cause of the loss of a refill, when no row at the wall is too short. -/
def Causes (h s E : ℝ) (M J : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) (A : ℤ → ℝ → ℕ) : Prop :=
  ∀ {n o t w}, D n t w → s ≤ o → o < w → w ≤ E → ¬M n o → A n t = 43 ∨ ∃ i, o < i ∧ i ≤ t ∧ t ≤ i+531*h ∧
    (∀ u, i ≤ u → u ≤ t → M n u) ∧ J n i ∧ J (n+1) i ∧ (A n t < A (n-1) i ∨ A n t < A (n+1) i)

/-- The cause in general: the member may also be open on the left with at most 21 pitches on its right. -/
def EndCauses (R : ℤ) (h s E : ℝ) (M J : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) (A : ℤ → ℝ → ℕ) : Prop :=
  ∀ {n o t w}, D n t w → s ≤ o → o < w → w ≤ E → ¬M n o → (¬J n t ∧ R ≤ n+22) ∨ A n t = 43 ∨
    ∃ i, o < i ∧ i ≤ t ∧ t ≤ i+531*h ∧
    (∀ u, i ≤ u → u ≤ t → M n u) ∧ J n i ∧ J (n+1) i ∧ (A n t < A (n-1) i ∨ A n t < A (n+1) i)

theorem Frame.half (F : Frame L R h s E M J D A B C) (EE : E' ≤ E) (X : Causes h s E' M J D A) :
    Half L R h s E' M J D A B C where
  band := F.band
  stay := F.stay
  gone := fun a b c d e f g => F.gone a b c d (e.trans EE) f g
  born := fun a b c d e f g => F.born a b c d (e.trans EE) f g
  cap := F.cap
  same := fun a b c d e f g i => F.same a b c d e (f.trans EE) g i
  cause := X
  lip := fun a b => F.lip a (b.trans EE)
  load := fun a b c d e f g => F.load a b c d (e.trans EE) f g
  donor := fun a b c d e f g => F.donor a b c d (e.trans EE) f g
  firm := fun a b c d e => F.firm a b c (d.trans EE) e
  pass := fun a b c d e f g i j k l => F.pass a b c d e f (g.trans EE) i j k l
  barren := fun a b c d e f g i j k l => F.barren a b c d e f (g.trans EE) i j k l

theorem Frame.shorter (F : Frame L R h s E M J D A B C) (EE : E' ≤ E) : Frame L R h s E' M J D A B C where
  band := F.band
  stay := F.stay
  gone := fun a b c d e f g => F.gone a b c d (e.trans EE) f g
  born := fun a b c d e f g => F.born a b c d (e.trans EE) f g
  cap := F.cap
  same := fun a b c d e f g i => F.same a b c d e (f.trans EE) g i
  lip := fun a b => F.lip a (b.trans EE)
  load := fun a b c d e f g => F.load a b c d (e.trans EE) f g
  donor := fun a b c d e f g => F.donor a b c d (e.trans EE) f g
  firm := fun a b c d e => F.firm a b c (d.trans EE) e
  pass := fun a b c d e f g i j k l => F.pass a b c d e f (g.trans EE) i j k l
  barren := fun a b c d e f g i j k l => F.barren a b c d e f (g.trans EE) i j k l

theorem Ties.shorter (T : Ties L R s E M J) (EE : E' ≤ E) : Ties L R s E' M J :=
  fun a b c d e f => T a b c d (e.trans EE) f

/-- A row that is closed at z and whose members stand for the next dwell loses nothing any more. -/
theorem World.shut (W : World L R h z₀ z₁ M J D Ev) (band : ∀ {n t w}, D n t w → L ≤ n ∧ n < R) {z : ℝ}
    (low : z₀ ≤ z) (all : ∀ m, L ≤ m → m ≤ R → J m z) (alive : ∀ y, L ≤ y → y < R → ∀ u, z < u → u < z+h → M y u) :
    ∀ y t w, D y t w → ¬z < w :=
  W.sealed band low all fun y _ w d a b => (W.short d).2.2.2 (alive y (band d).1 (band d).2 w a b)

/-- And its links stay. -/
theorem World.shut_ties (W : World L R h z₀ z₁ M J D Ev) {z u : ℝ} (low : z₀ ≤ z) (zu : z ≤ u) (top : u ≤ z₁)
    (all : ∀ m, L ≤ m → m ≤ R → J m z) (none : ∀ y t w, D y t w → ¬z < w) : ∀ m, L ≤ m → m ≤ R → J m u := by
  intro m a b
  by_contra no
  obtain ⟨y,t,w,-,-,-,d,p,-⟩ := W.cut a b low zu top (all m a b) no
  exact none _ _ _ d p

/-- The loss of an old member that carries a load. -/
def Paid (s : ℝ) (M : ℤ → ℝ → Prop) (A : ℤ → ℝ → ℕ) (m : ℤ) (w : ℝ) : Prop :=
  (∀ u, s ≤ u → u < w → M m u) ∧ ∃ u, s ≤ u ∧ u < w ∧ 0 < A m u

/-- Behind every loss of a refill there is, a while before, the loss of a loaded old member or of a full refill. -/
theorem back_to_source {S : ℝ → Prop} (pos : 0 < h) (X : ∀ {n o t w}, s ≤ o → o < w → w+50*h ≤ E → D n t w → ¬M n o →
      S w ∨ A n t = 43 ∨ ∃ m t' w', D m t' w' ∧ w' ≤ w ∧ w ≤ w'+532*h ∧
        (Paid s M A m w' ∨ ((∃ o, s ≤ o ∧ o < w' ∧ ¬M m o) ∧ A n t < A m t' ∧ A m t' ≤ 43)))
    (i : ℕ) : ∀ {n : ℤ} {o t w : ℝ}, D n t w → s ≤ o → o < w → ¬M n o → 43 ≤ A n t+i →
    w+50*h ≤ E → ∃ m t' w', D m t' w' ∧ w' ≤ w ∧ w ≤ w'+i*(532*h) ∧
      (S w' ∨ Paid s M A m w' ∨ (43 ≤ A m t' ∧ ∃ o, s ≤ o ∧ o < w' ∧ ¬M m o)) := by
  induction i with
  | zero =>
    intro n o t w d so ow no full room
    exact ⟨n,t,w,d,le_rfl,by simp,.inr (.inr ⟨by simpa using full,o,so,ow,no⟩)⟩
  | succ i ih =>
    intro n o t w d so ow no full room
    have step : ((i+1:ℕ):ℝ)*(532*h) = i*(532*h)+532*h := by push_cast; ring
    have g₀ : (0:ℝ) ≤ i*(532*h) := by positivity
    rw [step]
    rcases X so ow room d no with hS|eq|⟨m,t',w',d',a,b,old|⟨⟨o',so',ow',no'⟩,more,-⟩⟩
    · exact ⟨n,t,w,d,le_rfl,by linarith,.inl hS⟩
    · exact ⟨n,t,w,d,le_rfl,by linarith,.inr (.inr ⟨eq.ge,o,so,ow,no⟩)⟩
    · exact ⟨m,t',w',d',a,by linarith,.inr (.inl old)⟩
    obtain ⟨m₂,t₂,w₂,d₂,p,q,why⟩ := ih d' so' ow' no' (by omega) (by linarith)
    exact ⟨m₂,t₂,w₂,d₂,p.trans a,by linarith,why⟩

section
variable (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
  (H : Half L R h s E M J D A B C) (low : z₀ ≤ s) (top : E ≤ z₁)
include W G T H low

include top in
/-- A refill tied to the left end that is lost with more load than pitches behind it takes an old member with it,
or the hole closes for good. -/
theorem Half.descend_paid (i : ℕ) : ∀ {n : ℤ} {o t w : ℝ}, n = L+i → n < R → D n t w → s ≤ o → o < w → ¬M n o →
    left J L n t → i+2 ≤ A n t → w+(i+1)*(268*h)+60*h ≤ E →
    (∃ m t' w', D m t' w' ∧ w ≤ w' ∧ w' ≤ w+(i+1)*(268*h) ∧ Paid s M A m w') ∨
      ∃ z, w ≤ z ∧ z ≤ w+(i+1)*(268*h) ∧ ∀ y t' w', D y t' w' → ¬z < w' := by
  have pos := W.pos
  induction i with
  | zero =>
    intro n o t w hn nR d so ow away lt full room
    obtain rfl : n = L := by simpa using hn
    push_cast at room ⊢
    obtain ⟨tw,wt,-,-⟩ := W.short d
    obtain ⟨b,sb,bt,age,side,here,lft,-⟩ := Half.life W G T H low le_rfl nR d so ow away lt (by linarith)
    have base := H.load le_rfl nR sb bt (by linarith) side (fun u p q => here u p (q.trans_lt tw))
    have loads (u) (bu : b ≤ u) (uw : u < w) : 0 < A (n-1) u ∧ A (n-1) u < A n u := by
      rw [H.donor le_rfl nR sb bu (by linarith) side (fun v p q => H.lip (by linarith) (by linarith)),
        H.load le_rfl nR sb bu (by linarith) side (fun v p q => here v p (q.trans_lt uw))]
      omega
    obtain ⟨z,p,q,rest⟩ := Half.closes W G T H low top le_rfl nR d sb side age lft loads (by linarith)
      (fun u p q => H.lip (by linarith) (by linarith))
    exact .inr ⟨z,p,by linarith,rest⟩
  | succ i ih =>
    intro n o t w hn nR d so ow away lt full room
    have grow : (0:ℝ) ≤ (i+1)*(268*h) := by positivity
    have step : ((i+1:ℕ)+1:ℝ)*(268*h) = (i+1)*(268*h)+268*h := by push_cast; ring
    rw [step] at room ⊢
    have Lp : L < n := by push_cast at hn; omega
    have Ln := Lp.le
    have pR : n-1 < R := by omega
    obtain ⟨tw,wt,-,dead⟩ := W.short d
    obtain ⟨b,sb,bt,age,side,here,lft,-⟩ := Half.life W G T H low Ln nR d so ow away lt (by linarith)
    have base := H.load Ln nR sb bt (by linarith) side (fun u p q => here u p (q.trans_lt tw))
    have stands (u) (bu : b ≤ u) (uw : u < w) : M (n-1) u := (W.ends (lft u bu uw n Ln le_rfl)).1
    have loads (u) (bu : b ≤ u) (uw : u < w) : 0 < A (n-1) u ∧ A (n-1) u < A n u := by
      rw [H.donor Ln nR sb bu (by linarith) side (fun v p q => stands v p (q.trans_lt uw)),
        H.load Ln nR sb bu (by linarith) side (fun v p q => here v p (q.trans_lt uw))]
      omega
    by_cases all : ∀ u, b ≤ u → u ≤ w+268*h → M (n-1) u
    · by_cases big : w+320*h ≤ E
      · obtain ⟨z,p,q,rest⟩ := Half.closes W G T H low top Ln nR d sb side age lft loads big all
        exact .inr ⟨z,p,by linarith,rest⟩
      have : (268*h:ℝ) ≤ (i+1)*(268*h) := by
        have : (0:ℝ) ≤ i*(268*h) := by positivity
        linarith
      linarith
    have nT : ¬J n w := fun g => dead (W.ends g).2
    push Not at all
    obtain ⟨u,bu,uw,no⟩ := all
    obtain ⟨t',w',d',bw',wu,keep⟩ := H.gone (by omega) pR sb.le bu (by linarith) (stands b le_rfl (by linarith)) no
    obtain ⟨tw',wt',-,dead'⟩ := W.short d'
    have ww : w ≤ w' := by
      by_contra! g
      exact dead' (stands w' bw'.le g)
    have tb : b ≤ t' := by linarith
    have wt₁ : w ≤ t' := by
      by_contra! g
      refine W.last d' ⟨lft t' tb g _ (by omega) (by omega),?_⟩
      rw [show n-1+1 = n by ring]
      exact lft t' tb g n Ln le_rfl
    by_cases old : ∀ v, s ≤ v → v < w' → M (n-1) v
    · exact .inl ⟨n-1,t',w',d',ww,by linarith,old,b,sb.le,bw',(loads b le_rfl (by linarith)).1⟩
    push Not at old
    obtain ⟨o',so',ow',away'⟩ := old
    have lft' : left J L (n-1) t' := by
      rcases T (y:=b) (z:=t') (n:=n-1) (by omega) pR sb.le tb (by linarith)
        (fun v p q => keep v p (q.trans_lt tw')) with g|g
      · exact (nT (g w (by linarith) wt₁ n (by omega) nR.le)).elim
      exact g t' tb le_rfl
    have load' := H.donor Ln nR sb tb (by linarith) side (fun v p q => keep v p (q.trans_lt tw'))
    rcases ih (n:=n-1) (by push_cast at hn; omega) pR d' so' ow' away' lft' (by omega) (by linarith) with
      ⟨m,t₂,w₂,d₂,p,q,old⟩|⟨z,p,q,rest⟩
    · exact .inl ⟨m,t₂,w₂,d₂,ww.trans p,by linarith,old⟩
    exact .inr ⟨z,ww.trans p,by linarith,rest⟩
end

/-- The blame for a refill tied to the left end. -/
theorem Half.blame_paid (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
    (H : Half L R h s E M J D A B C) (low : z₀ ≤ s) (top : E ≤ z₁)
    {n : ℤ} {o t w : ℝ} (so : s ≤ o) (ow : o < w) (room : w+50*h ≤ E) (d : D n t w) (away : ¬M n o)
    (lt : left J L n t) : A n t = 43 ∨ ∃ m t' w', D m t' w' ∧ w' ≤ w ∧ w ≤ w'+532*h ∧
      (Paid s M A m w' ∨ ((∃ o, s ≤ o ∧ o < w' ∧ ¬M m o) ∧ A n t < A m t' ∧ A m t' ≤ 43)) := by
  have pos := W.pos
  obtain ⟨Ln,nR⟩ := H.band d
  obtain ⟨tw,wt,-,-⟩ := W.short d
  refine (H.cause d so ow (by linarith) away).imp_right ?_
  rintro ⟨i,oi,it,ti,mid,-,link,more⟩
  obtain ⟨b,sb,bt,-,side,here,lft,new⟩ := Half.life W G T H low Ln nR d so ow away lt room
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
  have lost : ¬M (n+1) w' := by
    rcases hn with rfl|rfl
    · exact (W.short d').2.2.2
    simp only [add_sub_cancel_right] at d'
    exact ((W.short d').2.2.2 (mid w' a.le c)).elim
  have peer := (W.ends link).2
  have mR : n+1 < R := by
    rcases hn with rfl|rfl
    · exact (H.band d').2
    simp only [add_sub_cancel_right] at d'
    exact ((W.short d').2.2.2 (mid w' a.le c)).elim
  obtain ⟨t₁,w₁,d₁,p,q,keep⟩ := H.gone (by omega) mR (show s ≤ i by linarith) a.le (by linarith) peer lost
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

/-- `toll` for a band of 42 pitches, keeping the load of the old member. -/
theorem toll_paid (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
    (H : Half L R h s E M J D A B C)
    (H' : Half (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
    (size : R ≤ L+42) (low : z₀ ≤ s) (top : E ≤ z₁) {n : ℤ} {o t w : ℝ}
    (d : D n t w) (so : s ≤ o) (ow : o < w) (away : ¬M n o) (room : w+11400*h ≤ E) :
    (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
      ∃ z, w ≤ z+22900*h ∧ z ≤ w+11300*h ∧ ∀ y t' w', D y t' w' → ¬z < w' := by
  have pos := W.pos
  have late {n : ℤ} {o t w : ℝ} (d : D n t w) (ow : o < w) (away : ¬M n o) : o < t := by
    by_contra! g
    exact away (H.stay d o g ow)
  obtain ⟨m,t',w',d',a,b,bad|old|⟨full,o,so,ow,no⟩⟩ := back_to_source (S:=fun _ => False) (s:=s) (E:=E) (M:=M) (A:=A) pos
      (fun {n o t w} so ow room d away => .inr (by
    have ot := late d ow away
    have tw := (W.short d).1
    rcases T.at H.toCore W d (by linarith) (by linarith) with g|g
    · exact Half.blame_paid W G T H low top so ow room d away g
    obtain eq|⟨m,t',w',d',x⟩ := Half.blame_paid W.flip G.flip T.flip H' low top (n:=-n) (o:=o) (t:=t) (w:=w)
      so ow room (by simpa using d) (by simpa using away) (flip_left.mpr (by simpa using g))
    · exact .inl (by simpa using eq)
    refine .inr ⟨-m,t',w',d',?_⟩
    simpa [Paid] using x)) 43 d so ow away (by omega) (by linarith)
  · exact bad.elim
  · exact .inl ⟨m,t',w',d',old,by linarith,by push_cast at b; linarith⟩
  push_cast at b
  obtain ⟨Lm,mR⟩ := H.band d'
  obtain ⟨tw,wt,-,-⟩ := W.short d'
  have cap (i : ℕ) (hi : i ≤ 41) : (i+1:ℝ)*(268*h) ≤ 42*(268*h) := by
    have : (i:ℝ) ≤ 41 := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ot := late d' ow no
  rcases T.at H.toCore W d' (by linarith) (by linarith) with g|g
  · have hi : (m-L).toNat ≤ 41 := by omega
    have := cap _ hi
    rcases Half.descend_paid W G T H low top (m-L).toNat (by omega) mR d' so ow no g (by omega) (by linarith) with
      ⟨m₂,t₂,w₂,d₂,p,q,old⟩|⟨z,p,q,rest⟩
    · exact .inl ⟨m₂,t₂,w₂,d₂,old,by linarith,by linarith⟩
    exact .inr ⟨z,by linarith,by linarith,rest⟩
  have hi : (-m-(1-R)).toNat ≤ 41 := by omega
  have := cap _ hi
  rcases Half.descend_paid W.flip G.flip T.flip H' low top (-m-(1-R)).toNat (n:=-m) (by omega) (by omega)
      (by simpa using d') so ow (by simpa using no) (flip_left.mpr (by simpa using g)) (by simp only [neg_neg]; omega)
      (by linarith) with
    ⟨m₂,t₂,w₂,d₂,p,q,old⟩|⟨z,p,q,rest⟩
  · exact .inl ⟨-m₂,t₂,w₂,d₂,old,by linarith,by linarith⟩
  exact .inr ⟨z,by linarith,by linarith,fun y t' w' d => rest (-y) t' w' (by simpa using d)⟩
end
end Gacs.Paper.Frontier.Front
