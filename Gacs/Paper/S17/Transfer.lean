module

public import Gacs.Paper.S17.Zone

/-! Lemma 17.2(4–5) in 20.2. From raw local
observation, grantor and arrival conditions to an actual
sibling in one step of a recovering front. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell)
open Gap15 (Ingress Protocol near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ}
    {j : Bool} {a b t u : Time} {z : Issuer s A.M} {p : Portal s A.M}
    {f : Gap15.Fields A}

namespace Chance
variable (h : Chance A p x j a t) (r : Zone A z x a t) (g : Fills A z p)
include h r g

/-- A paid read for a receiver. A competing physical
obstruction precludes a member at the requested base simply
by separation, so the same donor guarantee works there. -/
theorem pay (k : y = x ∨ strip x A.M.B j y) (i : a < u+A.M.P.upper) (l : u ≤ t)
    (q : awaiting p (A.h y u))
    (auth : (p.repair (A.h y u)).kind = .latent →
      (y = x ∧ a ≤ u ∧ A.M.L.fits (A.h y u) (A.h (giver A.M x j) u)) ∨
      (¬(y = x ∧ A.M.L.fits (A.h y u) (A.h (giver A.M x j) u)) ∧ settled (z.req (A.h (giver A.M x j) u) j))) :
    actionAt p A.h y u := by
  have m : (A.F (A.h x u)).kind ≠ .member := by
    rcases k with rfl|k
    · rw [←g.kind]; exact q.2
    intro m
    have e := (r.ground.letters (A.h x u) (by simp [m,Kind.live])).1
    have m₀ := r.ground.regular.legal u _ _ q.1 e
    have m₁ := r.ground.regular.legal u _ _ e q.1
    cases j <;> simp [strip] at k <;> omega
  have d : |y-x| ≤ 2*(A.M.B:ℤ) := by
    rcases k with rfl|k
    · simp
    have := strip_radius k
    omega
  have warm : a < u+3*A.M.P.upper :=
    i.trans_le (by rw [show u+3*A.M.P.upper = u+A.M.P.upper+2*A.M.P.upper by ring]
                   exact le_self_add)
  refine bid_paid r.ground.regular k (r.check _ d _ warm l) q
    (h.donate _ i l m) (h.rival _ k _ i l q) (by rintro rfl; exact h.free _ i l q) g.act ?_
  intro lat
  rcases auth lat with ⟨rfl,hit,fit⟩|⟨off,paid⟩
  · exact Or.inl (bid_alignment r.ground.regular (r.during (by simp) hit l) q.1
      (h.donate _ i l m) fit q.2 (h.free _ i l q) fun e => h.other e _ hit l q lat (h.donate _ i l m) fit)
  exact Or.inr ⟨Bool.eq_false_iff.mpr fun on => off ((bid_seen (p := p) r.ground.regular k (r.check _ d _ warm l) q.1
    (h.donate _ i l m).1).2.mp on),paid⟩

set_option linter.unusedSectionVars false in
/-- While no member stands at the target the donor is complete and keeps its color. -/
theorem stands (dr : dry p A.h x a t) (i : a ≤ u) (l : u ≤ t) :
    complete p (A.h (giver A.M x j) u) (!j) := by
  have pos := A.M.P.pos.trans_le A.M.P.ordered
  exact h.donate _ (i.trans_lt (lt_add_of_pos_right _ pos)) l (by rw [←g.kind]; exact dr u i l)

theorem tone (dr : dry p A.h x a t) (i : a ≤ u) (l : u ≤ t) :
    fair z (z.fields (A.h (giver A.M x j) a)).color (A.h (giver A.M x j) u) :=
  fair_run g.keep ⟨r.ground.tests,r.ground.regular.right,r.ground.regular.finite,
    fun _ a₀ a₁ => (h.stands r g dr a₀ (a₁.trans l)).1.1,
    fun _ a₀ a₁ => r.during (by cases j <;> simp [giver,Ten.shift] <;> omega) a₀ (a₁.trans l)⟩ i (.inr rfl)

/-- Actual 14.7 service during an empty interval. All
blocking writes and competing births are included. -/
theorem opened (dr : dry p A.h x a t) (b₀ : a ≤ b) (k : b ≤ a+A.M.P.upper)
    (enough : a+1823*A.M.P.upper ≤ t)
    (n : plain z (z.fields (A.h (giver A.M x j) a)).color A.h x b (b+1424*A.M.P.upper)) :
    Aperture z p A.h (z.fields (A.h (giver A.M x j) a)).color x j b (b+1424*A.M.P.upper) := by
  have pos := A.M.P.pos.trans_le A.M.P.ordered
  have bt : b+1424*A.M.P.upper ≤ t := by
    have y₀ := add_le_add_left k (1424*A.M.P.upper)
    have y₁ : a+A.M.P.upper+1424*A.M.P.upper+398*A.M.P.upper = a+1823*A.M.P.upper :=
      by ring
    exact y₀.trans (le_self_add.trans (y₁.le.trans enough))
  have w₀ : |giver A.M x j-x| ≤ 2*(A.M.B:ℤ) := by
    cases j <;> simp [giver,Ten.shift] <;> omega
  have w₃ : ∀ y, site x A.M.B j y → |y-x| < A.M.B := by
    rintro y (e|e)
    · rw [e]; have := A.M.width; simp; omega
    exact strip_radius e
  have w₁ : ∀ y, site x A.M.B j y → |y-x| ≤ 2*(A.M.B:ℤ) := by
    intro y e
    have := w₃ y e
    omega
  have w₂ : ∀ y, site x A.M.B j y → |Ten.shift y j A.M.B-x| ≤ 2*(A.M.B:ℤ) := by
    intro y e
    have := A.M.width
    cases j <;> simp [Ten.shift,site,strip,abs_le] at e ⊢ <;> omega
  have eager : z.free A.h (giver A.M x j) j b (b+1424*A.M.P.upper) := by
    intro u v bu uv vt made
    have q := h.stands r g dr (b₀.trans (bu.trans uv)) (vt.trans bt)
    exact .inl (g.bold _ _ _ made q.2.1.1 j (by simpa using q.2.2))
  have still : z.still A.h (giver A.M x j) j b (b+1424*A.M.P.upper) := by
    intro u v bu uv vt made
    rw [Bool.eq_false_iff]
    intro ad
    have back : Ten.shift (giver A.M x j) j A.M.B = x := by cases j <;> simp [giver,Ten.shift]
    obtain ⟨_,there,_⟩ := location A.M.L z.fields ad
    have fit := location_fits A.M.L z.fields ad
    rw [back] at there fit
    have ut := uv.trans vt
    have wrong := n u bu ut there.1
    exact wrong (fits_back (fun low => wrong (.inl low)) fit (h.tone r g dr (b₀.trans bu) (ut.trans bt)))
  refine ⟨r.ground.tests,r.ground.regular,r.ratio,g.vacancy,g.rule,g.bids,?_,g.keep,g.full,
    fun _ i l => h.tone r g dr (b₀.trans i) (l.trans bt),still,
    fun _ i l => (h.stands r g dr (b₀.trans i) (l.trans bt)).1,
    fun _ i l => r.during w₀ (b₀.trans i) (l.trans bt),
    fun _ e _ i l => r.during e (b₀.trans i) (l.trans bt),eager,
    fun _ e _ i l => r.during (w₁ _ e) (b₀.trans i) (l.trans bt),?_,?_,?_,
    fun _ e _ i l => r.during (w₂ _ e) (b₀.trans i) (l.trans bt),
    fun _ e _ i l y₀ => by
      obtain ⟨a₀,p₀,k₀⟩ := r.load g (w₂ _ e) (b₀.trans_lt i) (l.trans bt) y₀
      exact ⟨a₀.1,p₀,k₀ _⟩⟩
  · intro v y₀
    rw [p.kind,g.kind] at y₀
    exact (r.ground.letters v y₀).2
  · intro y e v i l o m
    have bv : b ≤ v := le_self_add.trans i
    refine h.pay r g e ((b₀.trans bv).trans_lt (lt_add_of_pos_right _ pos))
      (l.trans bt) ⟨o,by rwa [←p.kind]⟩ (fun _ => Or.inr ⟨?_,?_⟩)
    · rintro ⟨yx,fit⟩
      rw [yx] at o fit
      have wrong := n v bv l o
      exact wrong (fits_fair (fun low => wrong (.inl low)) fit (h.tone r g dr (b₀.trans bv) (l.trans bt)))
    have g₀ : IntervalChecks A.M A.h (giver A.M x j) b v := by
      refine ⟨r.ground.tests,r.ground.regular.right,r.ground.regular.finite,?_,
        fun _ a₀ a₁ => r.during w₀ (b₀.trans a₀) (a₁.trans (l.trans bt))⟩
      intro u a₀ a₁
      exact (h.stands r g dr (b₀.trans a₀) (a₁.trans (l.trans bt))).1.1
    exact Seventeen.announced_still z (j := j) g₀
      (fun _ _ a₀ a₁ a₂ => still _ _ a₀ a₁ (a₂.trans l))
      (fun _ _ a₀ a₁ a₂ => eager _ _ a₀ a₁ (a₂.trans l)) i
  · intro y e u i l
    rcases e with e|e
    · rw [e]; exact dr u (b₀.trans i) (l.trans bt)
    rw [g.kind]
    exact h.weak y e _ (b₀.trans i) (l.trans bt)
  intro y e u i l o
  exact ⟨(r.load g (w₁ _ e) (b₀.trans_lt i) (l.trans bt) o).1,
    r.sources _ (w₃ _ e) _ (b₀.trans_lt i) (l.trans bt) o⟩

/-- The placement, prehistory and actual table tests suffice
for one chargeable advance on the physical front. -/
theorem advance (P : Protocol f) (l : a+1823*A.M.P.upper ≤ t) :
    ∃ b, a < b ∧ b ≤ t ∧ switch A.h x b ∧ (atCell A ⟨x,b⟩).kind = .member ∧
      ∃ u i, u+A.M.P.lower/4 ≤ b ∧ b < u+A.M.P.upper ∧ Ingress A x u b i ∧
        siblings (atCell A ⟨x,b⟩) (atCell A ⟨near A x i,b⟩) i ∧
        (f.repair (A.h x b)).healing.val = (f.repair (A.h (near A x i) u)).healing.val+1 := by
  have pos := A.M.P.pos.trans_le A.M.P.ordered
  have ready₀ : Ready A p z (z.fields (A.h (giver A.M x j) a)).color x j a t := by
    refine ⟨r.ground,⟨r.ground.tests,r.ground.regular,g.keep,
      fun _ i d => r.during (by simp) i d,fun dr _ i d => h.opened r g dr i d l,?_,?_⟩,
      g.kind,h.missing,fun _ d i q live => h.pay r g
        (Or.inl rfl) i d q (fun z => (live.2 z).elim),
      fun _ i d => (r.prior (by simp) (i.trans_le le_self_add) d).1⟩
    · intro dr u i d k f₀
      exact h.pay r g (Or.inl rfl) (i.trans_lt (lt_add_of_pos_right _ pos)) d
        k (fun lat => Or.inl ⟨rfl,i,fair_fits z k.1 (h.stands r g dr i d).1.1
          (fun _ => (g.own _).trans lat) f₀ (h.tone r g dr i d)⟩)
    intro dr u d i e y₀ f₀ lat
    have fit := fair_fits z y₀.1 (h.stands r g dr i e).1.1 (fun _ => (g.own _).trans lat) f₀ (h.tone r g dr i e)
    exact bid_alignment r.ground.regular (r.during (by simp) i e) y₀.1
      (h.stands r g dr i e) fit y₀.2 (h.free _ (i.trans_lt (lt_add_of_pos_right _ pos)) e y₀) (fun o => h.other o _ i e y₀ lat (h.stands r g dr i e) fit) d
  exact installed P ready₀ r.supports l
end Chance

end
end Gacs.Paper.Seventeen
