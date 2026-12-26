module

public import Gacs.Paper.S17.ScarBorder
public import Gacs.Paper.S17.NoFreshSide

/-! §17.2. The earlier live role makes two observed member sites an actual barrier to late nonmembers. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen Gap15
namespace Locus
variable {l h : ℤ} {m : ℕ} {u : Time}

/-- Any old surviving nonmember was already a live nonmember
at the earlier observation, before any service assumptions.
This only uses the original short-history bound on age gains. -/
theorem Column.old_role (c : Locus.Column A x a t) (law : Table A)
    (orders : germOrders A) (span : t ≤ a+reachSpan s)
    (stock : Mature (atCell A ⟨x,t⟩) m) (limit : m ≤ lossJ s)
    (past : a+A.M.P.upper < u) (l₀ : u ≤ t) (seen : viewed A x u) :
    (atCell A ⟨x,u⟩).kind.live ∧ (atCell A ⟨x,u⟩).kind ≠ .member := by
  have stays := c.old_unbroken law orders span stock limit
  obtain ⟨trace⟩ := c.lifetime (z':=⟨x,t⟩) l₀
    (fun v k => c.old_live stays (past.trans_le k.1) k.2 law stock.live)
    past le_rfl seen span
  have prior := trace.older_role law stock
  exact ⟨prior.live,prior.former⟩

/-- Separation at just one observation keeps the backward
search inside the opening. This includes off-grid bases. -/
theorem between_members (g : Ground A)
    (left : member A (l-A.M.B) u) (right : member A h u)
    (nearby : x ∈ Set.Ico (l-A.M.B) (h+A.M.B))
    (live : (atCell A ⟨x,u⟩).kind.live)
    (absent : (atCell A ⟨x,u⟩).kind ≠ .member) : x ∈ Set.Ico l h := by
  have real := (g.letters _ live).1
  have prev := (g.letters _ (show (A.F (A.h (l-A.M.B) u)).kind.live by
    change (A.F (A.h (l-A.M.B) u)).kind = .member at left
    rw [left]; trivial)).1
  have last := (g.letters _ (show (A.F (A.h h u)).kind.live by
    change (A.F (A.h h u)).kind = .member at right
    rw [right]; trivial)).1
  have low := g.regular.legal u (l-A.M.B) x prev real
  have high := g.regular.legal u h x last real
  have a₀ : x ≠ l-A.M.B := by rintro rfl; exact absent left
  have b₀ : x ≠ h := by rintro rfl; exact absent right
  rw [Set.mem_Ico] at nearby ⊢
  omega
end Locus

end
end Gacs.Paper.Seventeen
