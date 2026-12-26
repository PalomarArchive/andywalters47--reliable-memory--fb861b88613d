module

public import Bind22.BandTiesA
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

/-! The ties of an end band at the start. All births come from the left neighbour. A member that has stood since the
start more than 20 pitches from the lip is tied to an end, and stays so. So the donor of a refill further out is a refill
itself, tied through to the lip, or it is tied through to the wall over the pitch that is empty, which cannot be. Hence
every refill is tied through to the lip for life, and the band settles. No row in the middle has to be excluded by hand.
Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}

/-- Births from the left neighbour, which stands from before the birth until 30 dwells after it. -/
structure LeftKids (L R : ℤ) (h s E : ℝ) (M J : ℤ → ℝ → Prop) : Prop where
  born : ∀ {n o z}, L ≤ n → n < R → s ≤ o → o ≤ z → z ≤ E → ¬M n o → M n z →
    ∃ b, o < b ∧ b ≤ z ∧ (∀ u, b ≤ u → u ≤ z → M n u) ∧ (∀ u < b, ∃ y, u ≤ y ∧ y < b ∧ ¬M n y) ∧ J n b ∧
      (L < n → ∃ u < b, ∀ v, u ≤ v → v ≤ b+30*h → v ≤ E → M (n-1) v)
  /-- close to the lip the deep row of the donor reaches the lip -/
  near : ∀ {n o y z}, L ≤ n → n < R → n ≤ L+21 → s ≤ o → o ≤ y → y ≤ z → z ≤ E → ¬M n o →
    (∀ u, y ≤ u → u ≤ z → M n u) → ∀ u, y ≤ u → u ≤ z → left J L n u

/-- Members that stood more than 20 pitches from the lip at the start are tied to an end there. -/
def Rooted (L R : ℤ) (h s : ℝ) (M J : ℤ → ℝ → Prop) : Prop :=
  ∀ {n}, L+21 ≤ n → n < R → (∀ u, s ≤ u → u ≤ s+3*h → M n u) →
    (∀ u, s ≤ u → u ≤ s+3*h → right J R n u) ∨ ∀ u, s ≤ u → u ≤ s+3*h → left J L n u

section
variable (W : World L R h z₀ z₁ M J D Ev) (K : LeftKids L R h s E M J) (A : Rooted L R h s M J)
  (low : z₀ ≤ s) (top : E ≤ z₁) (room : s+3*h ≤ E)
include W K A low top room

/-- Every refill is tied through to the lip as long as it lives. -/
theorem left_tied : ∀ (N : ℕ) {n : ℤ} {o y z : ℝ}, (Ev.filter (· ≤ y)).card = N → L ≤ n → n < R → s ≤ o → o ≤ y → y ≤ z →
    z ≤ E → ¬M n o → (∀ u, y ≤ u → u ≤ z → M n u) → ∀ u, y ≤ u → u ≤ z → left J L n u := by
  have pos := W.pos
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n o y z hN Ln nR so oy yz zE away stay
  rcases le_or_gt n (L+21) with close|far
  · exact K.near Ln nR close so oy yz zE away stay
  obtain ⟨b,ob,by',run,new,tie,peer⟩ := K.born Ln nR so oy (yz.trans zE) away (stay y le_rfl yz)
  obtain ⟨u₀,ub,all⟩ := peer (by omega)
  have here (u) (bu : b ≤ u) (uz : u ≤ z) : M n u := by
    rcases le_total u y with g|g
    · exact run u bu g
    exact stay u g uz
  obtain ⟨v,p,vb,no⟩ := new (max u₀ o) (max_lt ub ob)
  have uv := (le_max_left u₀ o).trans p
  have ov := (le_max_right u₀ o).trans p
  have donor (u) (vu : v ≤ u) (hu : u ≤ b+30*h) (uE : u ≤ E) : M (n-1) u := all u (uv.trans vu) hu uE
  -- the donor is tied through to the lip around the birth
  have lft : ∀ u, v ≤ u → u ≤ min (b+30*h) E → left J L (n-1) u := by
    have cap₁ := min_le_left (b+30*h) E
    have cap₂ := min_le_right (b+30*h) E
    have vm : v ≤ min (b+30*h) E := le_min (by linarith) (by linarith)
    by_cases old : ∀ u, s ≤ u → u ≤ v → M (n-1) u
    · have whole (u) (su : s ≤ u) (hu : u ≤ min (b+30*h) E) : M (n-1) u := by
        rcases le_total u v with g|g
        · exact old u su g
        exact donor u g (by linarith) (by linarith)
      have long : s+3*h ≤ min (b+30*h) E := le_min (by linarith) room
      rcases A (n:=n-1) (by omega) (by omega) (fun u a c => whole u a (by linarith)) with g|g
      · have := W.firm_right (x:=n-1) (s:=s) (E:=min (b+30*h) E) (by omega) low (by linarith) whole g v (by linarith) vm n
          (by omega) nR.le
        exact (no (W.ends this).2).elim
      exact fun u a c => W.firm_left (x:=n-1) (s:=s) (E:=min (b+30*h) E) (by omega) low (by linarith) whole g u (by linarith) c
    push Not at old
    obtain ⟨o',so',ov',no'⟩ := old
    obtain ⟨β,βE,q,r⟩ := W.come (x:=n) (e:=v) (E:=b) Ln nR (by linarith) vb.le (by linarith) (run b le_rfl by') no
    refine ih _ ?_ rfl (by omega) (by omega) so' ov' vm (by linarith) no' (fun u a c => donor u a (by linarith) (by linarith))
    rw [←hN]
    refine Finset.card_lt_card ⟨fun x hx => ?_,fun sub => ?_⟩
    · obtain ⟨a,c⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨a,by linarith⟩
    have := (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨βE,by linarith⟩))).2
    linarith
  -- so is the refill for its first dwells
  have first (u) (bu : b ≤ u) (u₃ : u ≤ b+3*h) (uz : u ≤ z) : left J L n u := by
    intro m Lm mn
    rcases (show m ≤ n-1 ∨ m = n by omega) with g|rfl
    · exact lft u (by linarith) (le_min (by linarith) (by linarith)) m Lm g
    by_contra off
    obtain ⟨y',t',w',hy,-,-,d,a,c⟩ := W.cut Lm nR.le (by linarith) bu (by linarith) tie off
    have dead := (W.short d).2.2.2
    rcases hy with rfl|rfl
    · exact dead (here w' (by linarith) (by linarith))
    exact dead (donor w' (by linarith) (by linarith) (by linarith))
  intro u yu uz
  by_cases short : z ≤ b+3*h
  · exact first u (by linarith) (by linarith) uz
  push Not at short
  exact W.firm_left (x:=n) (s:=b) (E:=z) nR (by linarith) (by linarith) here (fun u a c => first u a c (by linarith)) u
    (by linarith) uz

/-- The whole band settles. -/
theorem band_settled (G : Slow h s M D)
    /- a member open on the left for 267 dwells has a linked row of 21 pitches on its right, or up to the wall -/
    (deep : ∀ {n c}, L ≤ n → n < R → s ≤ c → c+271*h ≤ E → (∀ u, c ≤ u → u ≤ c+271*h → M n u) →
      (∀ u, c ≤ u → u ≤ c+267*h → ¬J n u) →
      ∃ z, c ≤ z ∧ z ≤ c+267*h ∧ ∀ u, z ≤ u → u ≤ z+4*h → ∀ m, n < m → m ≤ n+21 → m ≤ R → J m u) :
    Settled L R h s E M J D := by
  have pos := W.pos
  constructor
  · exact fun a b c d e f g i => .inr (left_tied W K A low top room _ rfl a b c d e f g i)
  · exact G.late
  intro n c Ln nR sc cE stay bare
  obtain ⟨z,cz,zc,row⟩ := deep Ln nR sc cE stay bare
  refine ⟨z,cz,zc,?_⟩
  rcases le_or_gt R (n+21) with short|long
  · exact fun u a b m p q => row u a b m p (by omega) q
  have here (u) (a : z ≤ u) (b : u ≤ z+4*h) : M (n+21) u := (W.ends (row u a b (n+21) (by omega) le_rfl long.le)).2
  have cut (g : left J L (n+21) z) : False := bare z cz zc (g n Ln (by omega))
  by_cases old : ∀ u, s ≤ u → u ≤ z → M (n+21) u
  swap
  · push Not at old
    obtain ⟨o,so,oz,no⟩ := old
    exact (cut (left_tied W K A low top room _ rfl (by omega) long so oz (show z ≤ z+4*h by linarith) (by linarith) no here
      z le_rfl (by linarith))).elim
  have whole (u) (a : s ≤ u) (b : u ≤ z+4*h) : M (n+21) u := by
    rcases le_total u z with g|g
    · exact old u a g
    exact here u g b
  rcases A (n:=n+21) (by omega) long (fun u a b => whole u a (by linarith)) with g|g
  · intro u a b m p q
    rcases le_or_gt m (n+21) with i|i
    · exact row u a b m p i q
    exact W.firm_right (x:=n+21) (s:=s) (E:=z+4*h) (by omega) low (by linarith) whole g u (by linarith) b m i q
  exact (cut (W.firm_left (x:=n+21) (s:=s) (E:=z+4*h) long low (by linarith) whole g z (by linarith) (by linarith))).elim

/-- So every stay is tied to an end from 50400 dwells on. -/
theorem band_ties (size : R ≤ L+42) (G : Slow h s M D)
    (deep : ∀ {n c}, L ≤ n → n < R → s ≤ c → c+271*h ≤ E → (∀ u, c ≤ u → u ≤ c+271*h → M n u) →
      (∀ u, c ≤ u → u ≤ c+267*h → ¬J n u) →
      ∃ z, c ≤ z ∧ z ≤ c+267*h ∧ ∀ u, z ≤ u → u ≤ z+4*h → ∀ m, n < m → m ≤ n+21 → m ≤ R → J m u) :
    Ties L R (s+50400*h) E M J :=
  (band_settled W K A low top room G deep).ties_wide W size low top

/-- The roots at a later date, for the same argument from there on. -/
theorem Rooted.later {s' : ℝ} (ss : s+3*h ≤ s') (room' : s'+3*h ≤ E) : Rooted L R h s' M J := by
  have pos := W.pos
  intro n far nR stay
  by_cases old : ∀ u, s ≤ u → u ≤ s' → M n u
  swap
  · push Not at old
    obtain ⟨o,so,os,no⟩ := old
    exact .inr (left_tied W K A low top room _ rfl (by omega) nR so os (by linarith) room' no stay)
  have whole (u) (a : s ≤ u) (b : u ≤ s'+3*h) : M n u := by
    rcases le_total u s' with g|g
    · exact old u a g
    exact stay u g b
  refine (A far nR fun u a b => whole u a (by linarith)).imp (fun g u a b => ?_) (fun g u a b => ?_)
  · exact W.firm_right (x:=n) (s:=s) (E:=s'+3*h) (by omega) low (by linarith) whole g u (by linarith) b
  exact W.firm_left (x:=n) (s:=s) (E:=s'+3*h) nR low (by linarith) whole g u (by linarith) b
end
end
end Gacs.Paper.Frontier.Front
