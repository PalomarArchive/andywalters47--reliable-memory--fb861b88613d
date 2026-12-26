module

public import Gacs.Paper.Uniform.LiveRibbonCall

/-! §§19.1–11. The active physical step on every repeat at a
member in the funded computation. All reads use old memory. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} 
variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (r : Wave.inside s.next i) (age : LocalCopy.active s.next n)
    (job : installs (issuedAt v y i n) f) (spanAt : during s.next i n t)
include r age job spanAt

theorem railRest (kb : k < 30) (e : f k = .keep) :
    point v d x i (t+1) k = point v d x i t k := by
  obtain ⟨a,_,w⟩ := shown job cd d x t
  rw [observed _ _ _ _ _ room kb, observed _ _ _ _ _ room kb]
  exact oldBox h reads r age spanAt md cd.inner (lower room kb)
    (by simp [without,a]) ((w k kb (.inl (.inl e))).trans (by rw [e];rfl))

theorem railRead (kb : k < 30) (ab : a < 30) (e : f k = copyAct a)
    (simple : Simple p (issuedAt v y i n)) :
    point v d x i (t+1) k = point v d x i t a := by
  obtain ⟨l,_,w⟩ := shown job cd d x t
  rw [observed _ _ _ _ _ room kb, observed _ _ _ _ _ room ab]
  exact rowRead h reads r age spanAt md cd.inner (lower room kb)
    (lower room ab) none (by simp [without,l]) ((w k kb (.inr simple)).trans (by rw [e];rfl))

theorem railVote (kb : k < 30) (ab : a+2 < 30) (e : f k = voteAct a)
    (l : point v d x i t (a+1) = point v d x i t a)
    (g : point v d x i t (a+2) = point v d x i t a) :
    point v d x i (t+1) k = point v d x i t a := by
  obtain ⟨nil,_,w⟩ := shown job cd d x t
  have a₀ : a < 30 := by omega
  have a₁ : a+1 < 30 := by omega
  have c := (h.sound t (by have := spanAt.time r (by have := lengths s.next age;omega);omega) (spanAt.late age)).clock
  rw [observed _ _ _ _ _ room a₁,observed _ _ _ _ _ room a₀] at l
  rw [observed _ _ _ _ _ room ab,observed _ _ _ _ _ room a₀] at g
  rw [observed _ _ _ _ _ room kb,observed _ _ _ _ _ room a₀,
    Seed.next_mail c x i reads.cost _,(LocalCopy.broad h reads r age spanAt md cd.inner).1]
  exact packetVote _ _ _ _ (lower room kb) (lower room a₀) (lower room a₁) (lower room ab)
    nil ((w k kb (.inl (.inr ⟨_,_,_,e⟩))).trans (by rw [e];rfl)) l g

omit room in
theorem piecesFixed (ℓ : Piece s) :
    d.array v (x+i) (t+1) (payloadAt ℓ) = d.array v (x+i) t (payloadAt ℓ) :=
  keepRow h reads r age spanAt md cd.inner (shown job cd d x t).2.1 ℓ


end
end Gacs.Paper.Uniform.Live.Systematic.Repair
