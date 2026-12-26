module

public import Gacs.Paper.S17.Continuity

/-! The obstruction to the no-growth step of 17.2(1) before
§20.2. Use the 14.3 priority when issuing a Member wish.
A new member then inherits actual exterior ancestry even when
both its timer and the sender's Depth started damaged. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell Ground)
open Gap15 (Protocol Ingress)
variable {s : Level} {S D : Type} {A : Scene s S D} {I : Set ℤ} {x : ℤ}
    {a T t u : Time} {j : Bool} {f : Gap15.Fields A}

/-- Only the new request gate is added to the ordinary
sender test. The view and the recipient writes belong to
the same history as in the 15.16 argument. -/
structure Strict (f : Gap15.Fields A) : Prop where
  watch : liveWatch A
  write : ∀ i z j, Ten.produced A.M.L A.M.Tr i z → (A.F z).kind = .member →
    (A.F z).wish j = .member → requestMember (f.input (ports A.M.L i)) j

/-- A detached Member cannot still advertise after the
depth measurement and the old request have both passed. -/
theorem Strict.no_wish (r : Strict f) (b : Interior A I a T)
    (g : Detached A I a ⟨x,t⟩) (m : (A.F (A.h x t)).kind = .member)
    (e : a+44*A.M.P.upper ≤ t) (d : t ≤ T) (j : Bool) :
    (A.F (A.h x t)).wish j ≠ .member := by
  intro send
  have y : a+A.M.P.upper ≤ t :=
    (add_le_add_right (show A.M.P.upper ≤ 44*A.M.P.upper by
      simpa using mul_le_mul_of_nonneg_right (show (1:Time) ≤ 44 by norm_num)
        (zero_le : 0 ≤ A.M.P.upper)) _).trans e
  obtain ⟨u,k,l,p₀,q⟩ := reads_back b.ground (b.surveyed g.here y d) g.live (le_add_self.trans y)
  obtain ⟨v,z⟩ := (priority _ _).mp (r.write _ _ _ p₀ m send)
  have live := v.2.1
  change (f.repair (A.h x u)).toActor.kind = .member at live
  rw [f.actor] at live
  have old : (atCell A ⟨x,u⟩).kind.live := by
    change (A.F (A.h x u)).kind.live
    simp [live,Kind.live]
  have m₀ : a+42*A.M.P.upper ≤ u := by
    rw [show a+44*A.M.P.upper = a+42*A.M.P.upper+2*A.M.P.upper by ring] at e
    exact le_of_add_le_add_right (e.trans l.le)
  have branch := g.back (le_self_add.trans m₀) old (q old)
  change delta < ((f.repair (A.h x u)).toActor.depth (!j)).val at z
  rw [f.actor] at z
  exact z.not_ge (b.shallow r.watch branch m₀ (k.le.trans d) (!j))

/-- Warm tests only at scanned columns and their immediate
neighbours. No clean state of a stored clock is presumed. -/
structure Clearing (A : Scene s S D) (I : Set ℤ) (a T : Time)  : Prop extends Interior A I a T where
  margin : ∀ x ∈ I, FrontTests A x (a+46*A.M.P.upper) T

/-- An actual installation after 46 upper periods in a
detached component is impossible. The horizontal link at
animation and the donor's vertical trace carry the earlier
Depth requirement through the birth lag. -/
theorem Clearing.no_grant (b : Clearing A I a T) (P : Protocol f) (r : Strict f)
    (g : Detached A I a ⟨x,t⟩) (m : (atCell A ⟨x,t⟩).kind = .member)
    (e : a+46*A.M.P.upper < t) (d : t ≤ T)
    (q : Ingress A x u t j) (l : u ≤ t) (h : t < u+A.M.P.upper) : False := by
  have c := b.margin x g.here
  obtain ⟨time,clean,y⟩ := past_ready c e d l h
  obtain ⟨latent,due,z,w,_⟩ := q.issued m P.heal
  have dim := preceding P.wait b.ground clean latent due q.2.2.2 P.ratio
  obtain ⟨life,kin⟩ := P.together_from_dim q m b.ground time dim (y j) l h
  have pos := A.M.P.pos.trans_le A.M.P.ordered
  have after₀ : a+44*A.M.P.upper ≤ u := by
    apply le_of_add_le_add_right (le_trans _ h.le)
    refine le_trans ?_ e.le
    rw [show a+44*A.M.P.upper+A.M.P.upper = a+45*A.M.P.upper by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have tested₀ := (b.survey _ g.here _ g.late d).2
  have horiz := from_peer tested₀ le_rfl (lt_add_of_pos_right _ (by positivity)) kin
  have column : Upright A (Gap15.near A x j) u t := by
    refine ⟨b.ground,fun _ l₀ k => life _ ⟨l₀,k⟩,?_⟩
    intro v k o
    refine (c.test _ (Or.inr ⟨j,rfl⟩) v ?_ (o.trans d)).2
    exact (e.trans h).trans_le (add_le_add k (by
      simpa using mul_le_mul_of_nonneg_right (show (1:Time) ≤ 3 by norm_num)
        (zero_le : 0 ≤ A.M.P.upper)))
  have back := g.back (le_self_add.trans after₀) (life _ ⟨le_rfl,l⟩)
    ((column.path l).then_step ⟨_,.step (Or.inr (Or.inl horiz)) (.nil _)⟩)
  exact r.no_wish b.toInterior back (by rw [←f.actor]; exact z.1) after₀ (l.trans d) (!j) w

end
end Gacs.Paper.Seventeen
