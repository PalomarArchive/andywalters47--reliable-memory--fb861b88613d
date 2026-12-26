module

public import Gacs.Paper.Uniform.LiveRibbonStep

/-! §§19.1–11. A run of identical local pointwise actions
on all the real calls of the designated ages. Holding a vote
for multiple clocks cannot replace it by voting its own result. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act}

structure Series (v : Literal p m) (y : Wave.Triple s) (n N : ℕ) (f : ℕ → Act) : Prop where
  acts : ∀ ℓ < N, LocalCopy.active s.next (n+ℓ) ∧
    ∀ i, Wave.inside s.next i → installs (issuedAt v y i (n+ℓ)) f

theorem Series.pulse {y : Wave.Triple s} (run : Series v y n N f)
    (u : Wave.inside s.next i) (lo : date s.next i n ≤ t)
    (hi : t < date s.next i (n+N)) :
    ∃ e, LocalCopy.active s.next e ∧ installs (issuedAt v y i e) f ∧ LocalCopy.during s.next i e t := by
  let j := (t-date s.next i n)/132
  have b : j < N := by unfold j; unfold date at *; omega
  have h := run.acts j b
  exact ⟨_,h.1,h.2 i u,by unfold LocalCopy.during j;unfold date at *;omega⟩

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (run : Series v y n N f) (u : Wave.inside s.next i)
include run u

theorem unchanged (kb : k < 30) (e : f k = .keep)
    (lo : date s.next i n ≤ t) (hi : t ≤ date s.next i (n+N)) :
    point v d x i t k = atAge v d x i n k := by
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t l ih =>
    obtain ⟨_,age,job,moment⟩ := run.pulse u l hi
    exact (railRest h reads md cd room u age job moment kb e).trans (ih (by omega))

theorem endKeep (kb : k < 30) (e : f k = .keep) :
    atAge v d x i (n+N) k = atAge v d x i n k :=
  unchanged h reads md cd room run u kb e (by unfold date;omega) le_rfl

omit room in
theorem endStack (q : Piece s) :
    d.array v (x+i) (date s.next i (n+N)) (payloadAt q) =
    d.array v (x+i) (date s.next i n) (payloadAt q) := by
  suffices ∀ t, date s.next i n ≤ t → t ≤ date s.next i (n+N) →
      d.array v (x+i) t (payloadAt q) = d.array v (x+i) (date s.next i n) (payloadAt q)
    from this _ (by unfold date;omega) le_rfl
  intro t lo hi
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t l ih =>
    obtain ⟨_,age,job,moment⟩ := run.pulse u l hi
    exact (piecesFixed h reads md cd u age job moment q).trans (ih (by omega))

theorem endRead (pos : 0 < N) (kb : k < 30) (ab : a < 30)
    (write : f k = copyAct a) (kept : f a = .keep)
    (simple : ∀ i, Wave.inside s.next i → Simple p (issuedAt v y i (n+N-1))) :
    atAge v d x i (n+N) k = atAge v d x i n a := by
  let t := date s.next i (n+N)-1
  have lo : date s.next i n ≤ t := by unfold t date;omega
  have hi : t+1 = date s.next i (n+N) := by unfold t date;omega
  obtain ⟨e,age,job,moment⟩ := run.pulse u lo (show t < _ by omega)
  have last : e = n+N-1 := by unfold LocalCopy.during t date at moment;omega
  have step := railRead h reads md cd room u age job moment kb ab write (last.symm ▸ simple i u)
  rw [hi] at step
  exact step.trans (unchanged h reads md cd room run u ab kept lo (by omega))

theorem endVote (pos : 0 < N) (kb : k < 30) (ab : a+2 < 30)
    (write : f k = voteAct a) (kept : ∀ l, a ≤ l → l ≤ a+2 → f l = .keep)
    (one : atAge v d x i n (a+1) = atAge v d x i n a)
    (two : atAge v d x i n (a+2) = atAge v d x i n a) :
    atAge v d x i (n+N) k = atAge v d x i n a := by
  let t := date s.next i (n+N)-1
  have lo : date s.next i n ≤ t := by unfold t date;omega
  have hi : t+1 = date s.next i (n+N) := by unfold t date;omega
  obtain ⟨_,age,job,moment⟩ := run.pulse u lo (show t < _ by omega)
  have stayed (l : ℕ) (g : a ≤ l) (b : l ≤ a+2) :=
    unchanged h reads md cd room run u (k:=l) (by omega) (kept l g b) lo (by omega)
  have old := stayed a le_rfl (by omega)
  have step := railVote h reads md cd room u age job moment kb ab write
    ((stayed (a+1) (by omega) (by omega)).trans (one.trans old.symm))
    ((stayed (a+2) (by omega) le_rfl).trans (two.trans old.symm))
  rw [hi] at step
  exact step.trans old

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
