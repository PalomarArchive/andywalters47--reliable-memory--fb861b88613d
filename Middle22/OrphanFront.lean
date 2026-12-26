module

public import Mine.TracesFirm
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

/-! A member that is tied to neither end of the band does not last. Every newborn is tied through to one end until it is
lost, so it never joins such a member for long; what is left of its run on the left only loses pitches or closes old
gaps, and the pitch at its open end is purged. Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}

/-- What the band adds to `World` when no member retires from s on. -/
structure Settled (L R : ℤ) (h s E : ℝ) (M J : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) : Prop where
  /-- a member away at o is tied through to one end as long as it lives -/
  born : ∀ {n o y z}, L ≤ n → n < R → s ≤ o → o ≤ y → y ≤ z → z ≤ E → ¬M n o → (∀ u, y ≤ u → u ≤ z → M n u) →
    (∀ u, y ≤ u → u ≤ z → right J R n u) ∨ ∀ u, y ≤ u → u ≤ z → left J L n u
  /-- a member away at o is not lost before 255 dwells -/
  late : ∀ {n o t w}, s ≤ o → o < w → D n t w → ¬M n o → o+255*h ≤ w
  /-- a member open on the left for 267 dwells has a deep row on its right -/
  bare : ∀ {n c}, L ≤ n → n < R → s ≤ c → c+271*h ≤ E → (∀ u, c ≤ u → u ≤ c+271*h → M n u) →
    (∀ u, c ≤ u → u ≤ c+267*h → ¬J n u) →
    ∃ z, c ≤ z ∧ z ≤ c+267*h ∧ ∀ u, z ≤ u → u ≤ z+4*h → right J R n u

theorem run_top (Q : ℕ → Prop) (zero : Q 0) (N : ℕ) : ∃ d ≤ N, Q d ∧ (d = N ∨ ¬Q (d+1)) := by
  induction N with
  | zero => exact ⟨0,le_rfl,zero,.inl rfl⟩
  | succ N ih =>
    obtain ⟨d,dN,q,rfl|no⟩ := ih
    · by_cases more : Q (d+1)
      · exact ⟨d+1,le_rfl,more,.inl rfl⟩
      exact ⟨d,by omega,q,.inr more⟩
    exact ⟨d,by omega,q,.inr no⟩

theorem World.orphan (W : World L R h z₀ z₁ M J D Ev) {k : ℤ} {s E : ℝ} (G : Settled L R h s E M J D)
    (thin : R ≤ L+21) (lk : L ≤ k) (kR : k < R) (low : z₀ ≤ s) (top : E ≤ z₁) (long : s+25200*h ≤ E)
    (stay : ∀ z, s ≤ z → z ≤ E → M k z) :
    ∃ g, s ≤ g ∧ g+4*h ≤ E ∧
      ((∀ z, g ≤ z → z ≤ g+4*h → right J R k z) ∨ ∀ z, g ≤ z → z ≤ g+4*h → left J L k z) := by
  have pos := W.pos
  by_contra! none
  have noR {g : ℝ} (a : s ≤ g) (b : g+4*h ≤ E) (all : ∀ z, g ≤ z → z ≤ g+4*h → right J R k z) : False := by
    obtain ⟨⟨z,p,q,no⟩,-⟩ := none g a b
    exact no (all z p q)
  have noL {g : ℝ} (a : s ≤ g) (b : g+4*h ≤ E) (all : ∀ z, g ≤ z → z ≤ g+4*h → left J L k z) : False := by
    obtain ⟨-,⟨z,p,q,no⟩⟩ := none g a b
    exact no (all z p q)
  let Old (n : ℤ) (z : ℝ) : Prop := ∀ y, s ≤ y → y ≤ z → M n y
  let Shut (m : ℤ) (z : ℝ) : Prop := ∃ y, s ≤ y ∧ y ≤ z ∧ J m y ∧ Old m y ∧ (m = L ∨ Old (m-1) y)
  let P (z : ℝ) : Finset ℤ := (Finset.Ico L k).filter fun n => Old n z
  let C (z : ℝ) : Finset ℤ := (Finset.Icc L k).filter fun m => ¬Shut m z
  have Pdown {c T : ℝ} (cT : c ≤ T) : P T ⊆ P c := by
    intro n hn
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨a,fun y p q => b y p (q.trans cT)⟩
  have Cdown {c T : ℝ} (cT : c ≤ T) : C T ⊆ C c := by
    intro n hn
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨a,fun ⟨y,p,q,g⟩ => b ⟨y,p,q.trans cT,g⟩⟩
  -- a tie between two standing pitches lasts
  have lasts {m : ℤ} {y T : ℝ} (Lm : L ≤ m) (mR : m ≤ R) (sy : s ≤ y) (TE : T ≤ E) (tie : J m y)
      (one : ∀ u, y ≤ u → u ≤ T → m < R → M m u) (two : ∀ u, y ≤ u → u ≤ T → L < m → M (m-1) u) :
      ∀ z, y ≤ z → z ≤ T → J m z := by
    intro z yz zT
    by_contra gone
    obtain ⟨n,t,w,hn,Ln,nR,d,a,b⟩ := W.cut Lm mR (low.trans sy) yz ((zT.trans TE).trans top) tie gone
    have away := (W.short d).2.2.2
    rcases hn with rfl|rfl
    · exact away (one w a.le (b.trans zT) nR)
    exact away (two w a.le (b.trans zT) (by omega))
  have drop {c : ℝ} (sc : s ≤ c) (cE : c+600*h ≤ E) :
      (P (c+600*h)).card+(C (c+600*h)).card < (P c).card+(C c).card := by
    have cT : c ≤ c+600*h := by linarith
    by_contra! flat
    have p₁ := Finset.card_le_card (Pdown cT)
    have p₂ := Finset.card_le_card (Cdown cT)
    have Peq := Finset.eq_of_subset_of_card_le (Pdown cT) (by omega)
    have Ceq := Finset.eq_of_subset_of_card_le (Cdown cT) (by omega)
    have oldT {n : ℤ} (Ln : L ≤ n) (nk : n ≤ k) (o : Old n c) : Old n (c+600*h) := by
      rcases nk.eq_or_lt with rfl|lt
      · exact fun y p q => stay y p (q.trans cE)
      have : n ∈ P c := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Ln,lt⟩,o⟩
      rw [←Peq] at this
      exact (Finset.mem_filter.mp this).2
    have shutC {m : ℤ} (Lm : L ≤ m) (mk : m ≤ k) (o : Shut m (c+600*h)) : Shut m c := by
      by_contra no
      have : m ∈ C c := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Lm,mk⟩,no⟩
      rw [←Ceq] at this
      exact (Finset.mem_filter.mp this).2 o
    let Q (d : ℕ) : Prop := (∀ n, k-d ≤ n → n ≤ k → Old n c) ∧ ∀ n, k-d < n → n ≤ k → J n c
    have zero : Q 0 := by
      refine ⟨fun n a b => ?_,fun n a b => by push_cast at a; omega⟩
      obtain rfl : n = k := by push_cast at a; omega
      exact fun y p q => stay y p (q.trans (cT.trans cE))
    obtain ⟨d,dN,⟨olds,ties⟩,stop⟩ := run_top Q zero (k-L).toNat
    obtain ⟨e,he⟩ : ∃ e : ℤ, k-d = e := ⟨_,rfl⟩
    rw [he] at olds ties
    have Le : L ≤ e := by omega
    have ek : e ≤ k := by omega
    have oldsT (n) (a : e ≤ n) (b : n ≤ k) : Old n (c+600*h) := oldT (by omega) b (olds n a b)
    have rowT (n) (a : e < n) (b : n ≤ k) : ∀ z, c ≤ z → z ≤ c+600*h → J n z :=
      lasts (by omega) (by omega) sc cE (ties n a b)
        (fun u p q _ => oldsT n a.le b u (sc.trans p) q)
        (fun u p q _ => oldsT (n-1) (by omega) (by omega) u (sc.trans p) q)
    have rightOf {z : ℝ} (g : right J R e z) : right J R k z := fun m a b => g m (by omega) b
    have leftOf {z : ℝ} (a : c ≤ z) (b : z ≤ c+600*h) (g : left J L e z) : left J L k z := by
      intro m Lm mk
      by_cases me : m ≤ e
      · exact g m Lm me
      exact rowT m (by omega) mk z a b
    -- a stretch of 267 dwells in which the end pitch is open
    have openAt : ∃ c₁, c ≤ c₁ ∧ c₁ ≤ c+271*h ∧ ∀ u, c₁ ≤ u → u ≤ c₁+267*h → ¬J e u := by
      -- a pair of old pitches that is open at c
      have oldCase (side : e = L ∨ Old (e-1) c) (gap : e ≠ L → ¬J e c) :
          ∃ c₁, c ≤ c₁ ∧ c₁ ≤ c+271*h ∧ ∀ u, c₁ ≤ u → u ≤ c₁+267*h → ¬J e u := by
        refine ⟨c,le_rfl,by linarith,fun u cu uT tie => ?_⟩
        have uT' : u ≤ c+600*h := by linarith
        have sideT : e = L ∨ Old (e-1) (c+600*h) := by
          by_cases eq : e = L
          · exact .inl eq
          exact .inr (oldT (by omega) (by omega) (side.resolve_left eq))
        obtain ⟨y,sy,yc,on,o₁,o₂⟩ := shutC Le ek ⟨u,sc.trans cu,uT',tie,
          fun y p q => oldsT e le_rfl ek y p (q.trans uT'),
          sideT.imp id fun g y p q => g y p (q.trans uT')⟩
        have on' : ∀ z, y ≤ z → z ≤ c+600*h → J e z := lasts Le (by omega) sy cE on
          (fun u p q _ => oldsT e le_rfl ek u (sy.trans p) q)
          (fun u p q lt => (sideT.resolve_left (by omega)) u (sy.trans p) q)
        by_cases eq : e = L
        · refine noL sc (by linarith) fun z p q => leftOf p (by linarith) fun m Lm me => ?_
          obtain rfl : m = e := by omega
          exact on' z (yc.trans p) (by linarith)
        exact gap eq (on' c yc cT)
      by_cases eq : e = L
      · exact oldCase (.inl eq) (fun ne => absurd eq ne)
      by_cases old : Old (e-1) c
      · refine oldCase (.inr old) fun _ tie => ?_
        refine (stop.resolve_left (by omega)) ⟨fun n a b => ?_,fun n a b => ?_⟩
        · push_cast at a
          rcases eq_or_lt_of_le (show e-1 ≤ n by omega) with rfl|lt
          · exact old
          exact olds n (by omega) b
        push_cast at a
        rcases eq_or_lt_of_le (show e ≤ n by omega) with rfl|lt
        · exact tie
        exact ties n lt b
      -- the neighbour was born since s
      obtain ⟨o,so,oc,away⟩ : ∃ o, s ≤ o ∧ o ≤ c ∧ ¬M (e-1) o := by
        by_contra! all
        exact old fun y p q => all y p q
      have brief {y : ℝ} (cy : c ≤ y) (yT : y+4*h ≤ c+600*h) (tie : J e y) :
          ∃ z, y ≤ z ∧ z ≤ y+4*h ∧ ¬M (e-1) z := by
        by_contra! alive
        rcases G.born (n:=e-1) (by omega) (by omega) so (oc.trans cy) (show y ≤ y+4*h by linarith)
          (yT.trans cE) away alive with g|g
        · exact noR (sc.trans cy) (yT.trans cE) fun z p q m a b => g z p q m (by omega) b
        have on := lasts (T:=y+4*h) Le (by omega) (sc.trans cy) (yT.trans cE) tie
          (fun u p q _ => oldsT e le_rfl ek u (by linarith) (by linarith)) (fun u p q _ => alive u p q)
        refine noL (sc.trans cy) (yT.trans cE) fun z p q => leftOf (cy.trans p) (q.trans yT) fun m Lm me => ?_
        rcases me.eq_or_lt with rfl|lt
        · exact on z p q
        exact g z p q m Lm (by omega)
      by_cases calm : ∀ u, c ≤ u → u ≤ c+267*h → ¬J e u
      · exact ⟨c,le_rfl,by linarith,calm⟩
      push Not at calm
      obtain ⟨y₁,cy₁,yc₁,tie₁⟩ := calm
      obtain ⟨o₁,yo₁,oy₁,no₁⟩ := brief cy₁ (by linarith) tie₁
      refine ⟨o₁,cy₁.trans yo₁,by linarith,fun y₂ oy₂ yo₂ tie₂ => ?_⟩
      have back := W.back (y:=e-1) (by omega) (by omega) (show z₀ ≤ y₁ by linarith) yo₁ oy₂ (by linarith)
        (W.ends tie₁).1 no₁ (W.ends tie₂).1
      have no₂ : ¬M (e-1) (y₁+87*h) := fun m => by
        have := W.back (y:=e-1) (by omega) (by omega) (show z₀ ≤ y₁ by linarith) yo₁
          (show o₁ ≤ y₁+87*h by linarith) (by linarith) (W.ends tie₁).1 no₁ m
        linarith
      obtain ⟨o₂,yo₂',oy₂',no₃⟩ := brief (y:=y₂) (by linarith) (by linarith) tie₂
      obtain ⟨n,t,w,hn,-,-,d,a,b⟩ := W.cut (m:=e) Le (by omega) (show z₀ ≤ y₂ by linarith) yo₂' (by linarith) tie₂
        (fun g => no₃ (W.ends g).1)
      have hn : n = e-1 := hn.resolve_left (by
        rintro rfl
        exact (W.short d).2.2.2 (oldsT n le_rfl ek w (by linarith) (by linarith)))
      subst hn
      have := G.late (o:=y₁+87*h) (by linarith) (by linarith) d no₂
      linarith
    obtain ⟨c₁,cc,c₁',bare⟩ := openAt
    obtain ⟨z,cz,zc,g⟩ := G.bare Le (by omega) (sc.trans cc) (by linarith)
      (fun u p q => oldsT e le_rfl ek u (by linarith) (by linarith)) bare
    exact noR (by linarith) (by linarith) fun u p q => rightOf (g u p q)
  have steps (n : ℕ) (hn : n ≤ 42) : (P (s+n*(600*h))).card+(C (s+n*(600*h))).card+n ≤ 41 := by
    induction n with
    | zero =>
      have p₁ : (P (s+(0:ℕ)*(600*h))).card ≤ (Finset.Ico L k).card := Finset.card_filter_le _ _
      have p₂ : (C (s+(0:ℕ)*(600*h))).card ≤ (Finset.Icc L k).card := Finset.card_filter_le _ _
      rw [Int.card_Ico] at p₁
      rw [Int.card_Icc] at p₂
      omega
    | succ n ih =>
      have prev := ih (by omega)
      have n₀ : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have n₁ : (n:ℝ) ≤ 41 := by exact_mod_cast (show n ≤ 41 by omega)
      have a : 0 ≤ (n:ℝ)*(600*h) := by positivity
      have b : (n:ℝ)*(600*h) ≤ 41*(600*h) := mul_le_mul_of_nonneg_right n₁ (by positivity)
      have := drop (c:=s+n*(600*h)) (by linarith) (by linarith)
      have eq : s+((n+1:ℕ):ℝ)*(600*h) = s+n*(600*h)+600*h := by push_cast; ring
      rw [eq]
      omega
  have := steps 42 le_rfl
  omega
end
end Gacs.Paper.Frontier.Front
#print axioms Gacs.Paper.Frontier.Front.World.orphan
