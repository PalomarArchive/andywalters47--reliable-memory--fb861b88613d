module

public import Gacs.Paper.S17.NoRetry

/-! Lemma 14.7 in 17.2. Isolate the precise geometric,
program and canonical-birth hypotheses to be supplied on
one active front. All costs use the original medium clock. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y : ℤ} {a b t : Time} {j : Bool} {z : Issuer s M} {p : Portal s M}

def giver (M : Rob S D) (x : ℤ) (j : Bool) := Ten.shift x (!j) M.B
def needed (M : Rob S D) (h : History ℤ S) (x : ℤ) (a t : Time) :=
  ∀ q, a ≤ q → q ≤ t → ¬M.L.present (h x q)

/-- No cell of the color c stands at the target. -/
def plain (z : Issuer s M) (c : Bool) (h : History ℤ S) (x : ℤ) (a t : Time) :=
  ∀ q, a ≤ q → q ≤ t → M.L.present (h x q) → ¬fair z c (h x q)

/-- One-sided service while the requested target stays empty or holds the other color.
A member obstruction would invalidate this premise, as in
17.2(2). Other live cells require an actual qualifying offer.
The birth projection is charged even at off-grid sites. -/
structure Aperture (z : Issuer s M) (p : Portal s M) (h : History ℤ S)
    (c : Bool) (x : ℤ) (j : Bool) (a t : Time) : Prop where
  pass : passed M h
  legal : Regular M.L.vacancy M.B h
  ratio : 402*M.P.upper ≤ 403*M.P.lower
  /-- Required only at levels admitting a clean hole. The physical
  bottom has no such hole and its distinguished vacancy is bad. -/
  vacancy : ∀ v, ¬M.L.present v → v ∉ M.L.bad → M.L.vacancy.vac ∉ M.L.bad
  rule : vacantRule z.fields M
  bids : FirstBids p
  live : ∀ v, (p.station v).kind.live → v ∉ M.L.latent
  keep : keeps z
  full : s.n = 0 → M.L.vacancy.vac ∈ M.L.bad
  tone : ∀ q, a ≤ q → q ≤ t → fair z c (h (giver M x j) q)
  still : z.still h (giver M x j) j a t
  donor : ∀ q, a ≤ q → q ≤ t → seenLetter M.L (h (giver M x j) q)
  clear : ∀ q, a ≤ q → q ≤ t → guard M h (giver M x j) q true
  region : ∀ y, |y-x| ≤ 2*(M.B:ℤ) → ∀ q, a ≤ q → q ≤ t → guard M h y q true
  eager : z.free h (giver M x j) j a t
  blocker : ∀ y, site x M.B j y → ∀ q, a ≤ q → q ≤ t → guard M h y q true
  service : ∀ y, site x M.B j y → pursuing p h y (a+612*M.P.upper) t
  weak : ∀ y, site x M.B j y → ∀ q, a ≤ q → q ≤ t → (p.repair (h y q)).kind ≠ .member
  arms : ∀ y, site x M.B j y → ∀ q, a < q → q ≤ t → Ten.birth M.L h y q →
    unused p (h y q) ∧ sourced z h y q
  across : ∀ y, site x M.B j y → ∀ q, a ≤ q → q ≤ t →
    guard M h (Ten.shift y j M.B) q true
  unloaded : ∀ y, site x M.B j y → ∀ q, a < q → q ≤ t →
    Ten.birth M.L h (Ten.shift y j M.B) q →
      (p.station (h (Ten.shift y j M.B) q)).kind = .latent ∧
      (p.station (h (Ten.shift y j M.B) q)).passive.val ≠ 1 ∧
      cooldown z (h (Ten.shift y j M.B) q) (!j) = creatingDelay

namespace Aperture
variable {c : Bool} (w : Aperture z p h c x j a t)
include w

/-- At the bottom no clean site is empty and every color will do. So a target without a fair cell is above it. -/
theorem up (n : plain z c h x a t) (l : a ≤ t) : s.n ≠ 0 := by
  intro low
  have c : Ten.clear M.L M.B M.P.upper h x a true := w.region _ (by simp) _ le_rfl l a le_rfl le_self_add
  have pos := M.P.pos.trans_le M.P.ordered
  have clean := c.good (Ten.center_in M.width x true)
    (show Ten.active M.P.upper a a from ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩)
  exact w.vacancy _ (fun o => n a le_rfl l o (.inl low)) clean (w.full low)

/-- A vacant target and a clean continuously visible donor
force an actual blocking site in every attempted five-period
window starting after the request's maturation. -/
theorem attempt (l : a+612*M.P.upper ≤ b)
    (k : b+5*M.P.upper ≤ t) :
    ∃ v, b ≤ v ∧ v ≤ b+5*M.P.upper ∧
      ∃ y, site x M.B j y ∧ M.L.present (h y v) := by
  have ab : a ≤ b := le_self_add.trans l
  have c : Ten.clear M.L M.B M.P.upper h x b true :=
    w.region _ (by simp) _ ab (le_self_add.trans k) b le_rfl le_self_add
  by_contra! fail
  have n : ∀ q, b ≤ q → q ≤ b+5*M.P.upper → ¬M.L.present (h x q) := fun q i d => fail q i d x (.inl rfl)
  apply w.pass _ _ .noBirth (by simp) c
  refine ⟨((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self).trans l,
    fun _ f g => n _ f g,?_,?_,fun y hy u bu ub =>
    w.region y hy u (ab.trans bu) (ub.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right (show (3:Time) ≤ 5 by norm_num) zero_le) _).trans k)) u le_rfl le_self_add⟩
  · refine ⟨!j,?_⟩
    intro v bv d
    have vt := d.trans k
    have r : IntervalChecks M h (giver M x j) a v :=
      ⟨w.pass,w.legal.right,w.legal.finite,fun _ p₀ p₁ => (w.donor _ p₀ (p₁.trans vt)).1,
        fun _ p₀ p₁ => w.clear _ p₀ (p₁.trans vt)⟩
    have g := (z.agrees _ j).trans (Seventeen.announced_still z (j := j) r
      (fun _ _ p₀ p₁ p₂ => w.still _ _ p₀ p₁ (p₂.trans vt))
      (fun _ _ p₀ p₁ p₂ => w.eager _ _ p₀ p₁ (p₂.trans vt)) (l.trans bv)).1
    have pos := M.P.pos.trans_le M.P.ordered
    have clean := c.good (Ten.center_in M.width x true)
      (show Ten.active M.P.upper b b from ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩)
    have vac := w.vacancy _ (n b le_rfl le_self_add) clean
    exact potential z.fields j vac z.occupied w.rule
      (w.donor v (ab.trans bv) vt) g
  intro v i d u d₀ d₁ e
  exact fail v i d u (.inr (opposite w.legal (w.donor v (ab.trans i) (d.trans k)).1 e d₀ d₁)) e

/-- With one actual offer on every relevant read, every
blocking position has a first erasure by period 399. -/
theorem release (u : site x M.B j y) (paid : a+612*M.P.upper ≤ b)
    (k : b+399*M.P.upper ≤ t) (g : M.L.present (h y b)) :
    ∃ v, b < v ∧ v ≤ b+399*M.P.upper ∧ ¬M.L.present (h y v) ∧
      ∀ i, b ≤ i → i < v → M.L.present (h y i) := by
  have b₀ : a ≤ b := le_self_add.trans paid
  obtain ⟨v,l,d,e⟩ := vanishes w.pass w.legal.right w.legal.finite
    (fun _ i f => w.blocker y u _ (b₀.trans i) (f.trans k))
    (fun _ i f => w.service y u _ (paid.trans i) (f.trans k)) le_rfl
    (fun _ i f => w.weak y u _ (b₀.trans i) (f.trans k))
  obtain ⟨i,hi,iv,_,f,p₀⟩ := firstExit w.legal.right w.legal.finite l g e
  exact ⟨i,hi,iv.trans d,f,p₀⟩

/-- A position which is born is erased one period sooner. -/
theorem release_born (u : site x M.B j y) (paid : a+612*M.P.upper ≤ b)
    (k : b+398*M.P.upper ≤ t) (g : M.L.present (h y b)) (first : switch h y b) :
    ∃ v, b < v ∧ v ≤ b+398*M.P.upper ∧ ¬M.L.present (h y v) ∧
      ∀ i, b ≤ i → i < v → M.L.present (h y i) := by
  have b₀ : a ≤ b := le_self_add.trans paid
  obtain ⟨v,l,d,e⟩ := vanishes_from w.pass w.legal.right w.legal.finite
    (fun _ i f => w.blocker y u _ (b₀.trans i) (f.trans k))
    (fun _ i f => w.service y u _ (paid.trans i) (f.trans k)) first le_rfl
    (fun _ i f => w.weak y u _ (b₀.trans i) (f.trans k))
  obtain ⟨i,hi,iv,_,f,p₀⟩ := firstExit w.legal.right w.legal.finite l g e
  exact ⟨i,hi,iv.trans d,f,p₀⟩
end Aperture

end
end Gacs.Paper.Seventeen
