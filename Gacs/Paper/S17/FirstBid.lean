module

public import Gacs.Paper.S17.Issue

/-! §17.2 → no_retry. A newly occupied issuer cannot support a latent obstruction by an adjacent Member bid in its first two upper dwells. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Input)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y w : ℤ} {a b t u v : Time} {j : Bool} {z : Issuer s M} {p : Portal s M}

/-- Two physical receiver facts. A dormant passive timer must
be due to install a member. A visible member wish from a member
comes only from a member in the previous read. -/
structure FirstBids (p : Portal s M) : Prop where
  due : ∀ w x v, Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w x) v →
    (p.station (w x)).kind = .latent → (p.repair v).kind = .member →
      (p.station (w x)).passive.val = 1
  advert : ∀ w x v, Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w x) v →
    (p.repair v).kind = .member → ∀ j, (p.repair v).wish j = .member →
      (p.repair (w x)).kind = .member

def towardBid (p : Portal s M) (j : Bool) (o : S) : ℕ :=
  if (p.repair o).kind = .member then
    if (p.repair o).wish j = .member then 0 else 1
  else if (p.station o).kind = .latent ∧ (p.station o).passive.val ≠ 1 then 3 else 2

/-- An initial latent letter with a full passive timer takes
at least three occupied switches to emit a member bid as a member. -/
theorem bid_delay (m : FirstBids p) (r : IntervalChecks M h x a t)
    (start : switch h x a) (init : (p.station (h x a)).kind = .latent)
    (new : (p.station (h x a)).passive.val ≠ 1)
    (l : a ≤ t) (mem : (p.repair (h x t)).kind = .member)
    (wish : (p.repair (h x t)).wish j = .member) :
    a+3*M.P.lower ≤ t := by
  have f := debt_bound r.passed r.regular r.finite (fun _ k y => r.checks _ k.le y) l start
    r.occupied (towardBid p j) (by
      intro b _ _ _ d _ _ o
      by_cases e : (p.repair (h x b)).kind = .member
      · by_cases u : (p.repair (h x b)).wish j = .member
        · have w := m.advert _ _ _ o e _ u
          change (p.repair (h x d)).kind = .member at w
          simp [towardBid,e,u,w]
          split <;> decide
        have w : ¬((p.station (h x d)).kind = .latent ∧
            (p.station (h x d)).passive.val ≠ 1) :=
          fun k => k.2 (m.due _ _ _ o k.1 e)
        simp [towardBid,e,u,w]
        split_ifs <;> decide
      simp [towardBid,e]
      split_ifs <;> decide)
  simpa [towardBid,mem,wish,←p.kind,init,new,p.kind _ |>.trans mem] using f

/-- Choose the next actual commit after any date within a
continuously occupied interval. The read need only lie after
the preceding switch, which may predate that date. -/
theorem next_read (r : IntervalChecks M h x a t)
    (i : switch h x a) (l : a ≤ u) (k : u+M.P.upper ≤ t) :
    ∃ b, u < b ∧ b ≤ u+M.P.upper ∧ switch h x b ∧
      ∃ v, a < v ∧ v < b ∧ b < v+M.P.upper ∧ (switch h x u → u < v) ∧ h x v = h x u ∧
        Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h v) x) (h x b) := by
  have s₀ : up M h x (u+M.P.upper) := fun _ y e =>
    r.occupied _ (l.trans (le_of_add_le_add_right e)) (y.trans k)
  have s₁ : observed M h x (u+M.P.upper) := fun _ y e =>
    r.checks _ (l.trans (le_of_add_le_add_right e.le)) (y.trans k)
  obtain ⟨q,q₀,q₁,q₂⟩ := last_switch r.passed s₀ s₁ le_add_self
  let A := {b | u < b ∧ b ≤ u+M.P.upper ∧ switch h x b}
  have F : A.Finite := (r.finite x (u+M.P.upper)).subset fun _ e => e.2
  have Z : F.toFinset.Nonempty := ⟨q,F.mem_toFinset.mpr ⟨lt_of_add_lt_add_right q₁,q₀,q₂⟩⟩
  let b := F.toFinset.min' Z
  have h₀ : b ∈ A := F.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨ub,bt,sw⟩ := h₀
  obtain ⟨w,c,n,hi⟩ := prior r.finite (zero_le.trans_lt ub) sw
  have aw := hi _ (l.trans_lt ub) i
  have wu : w ≤ u := le_of_not_gt (fun f => n.1.not_ge
    (Finset.min'_le _ _ (F.mem_toFinset.mpr ⟨f,n.1.le.trans bt,c⟩)))
  obtain ⟨v,wv,vb,bv,e,p₀⟩ := observation r.passed r.regular r.finite c n
    (r.occupied _ aw (wu.trans (le_self_add.trans k))) (r.checks _ (l.trans ub.le) (bt.trans k))
  have pos := M.P.pos
  have lt := (lt_add_of_pos_right _ (by positivity : 0 < M.P.lower/4)).trans_le vb
  exact ⟨b,ub,bt,sw,v,aw.trans_lt wv,lt,bv,fun us => (hi _ ub us).trans_lt wv,e.trans (throughout r.regular n wu ub).symm,p₀⟩

/-- A final stretch of uninterrupted occupation starts in a
physical birth if a vacancy was observed after the first obstacle. -/
theorem last_birth (r : Regular M.L.vacancy M.B h) (l : a ≤ t)
    (e : ¬M.L.present (h x a)) (k : M.L.present (h x t)) :
    ∃ b, a < b ∧ b ≤ t ∧ Ten.birth M.L h x b ∧ switch h x b ∧
      ∀ u, b ≤ u → u ≤ t → M.L.present (h x u) := by
  let A := {u | a < u ∧ u ≤ t ∧ Ten.birth M.L h x u}
  have sw : ∀ u ∈ A, switch h x u := by
    rintro u ⟨_,_,d,v,g,q⟩
    exact Or.inr ⟨v,g,fun z => q (z ▸ d)⟩
  have F : A.Finite := (r.finite x t).subset fun u c => ⟨c.2.1,sw u c⟩
  obtain ⟨w,p,q,o,_⟩ := first_birth r l e k
  have Z : F.toFinset.Nonempty := ⟨w,F.mem_toFinset.mpr ⟨p,q,o⟩⟩
  let b := F.toFinset.max' Z
  have y₀ : b ∈ A := F.mem_toFinset.mp (Finset.max'_mem _ _)
  refine ⟨b,y₀.1,y₀.2.1,y₀.2.2,sw _ y₀,?_⟩
  intro u bu ut
  by_contra d
  obtain ⟨i,ui,it,h₀,_⟩ := first_birth r ut d k
  exact (bu.trans_lt ui).not_ge (Finset.le_max' _ _
    (F.mem_toFinset.mpr ⟨y₀.1.trans_le (bu.trans ui.le),it,h₀⟩))

end
end Gacs.Paper.Seventeen
