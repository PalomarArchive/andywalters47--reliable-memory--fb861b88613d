module

public import Gacs.Paper.Uniform.LiveRibbonSeries
public import Gacs.Paper.Uniform.LiveLoaded

/-! §19.3. Gather observations over the physical clock cut at
each member's own age, in precisely the address order used to
place the old upper payload. The decoded old mail drawers can be
at any fitting offset. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}

def tray (v : Literal p m) (d : Seed s) (x : ℤ) (n b z : ℕ) :=
  Fabric.gather s.next fun j => atAge v d x (z+j.val : ℕ) n b

def field (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (q : Piece s.next) :=
  packed v d x n q.val

def enough (s : Level) (z : ℕ) := z+Live.span s ≤ s.Q

theorem subcolumn (e : enough s.next z) (j : Fin (Fabric.span s.next)) :
    Wave.inside s.next (z+j.val : ℕ) :=
  ⟨by omega, Int.ofNat_lt.mpr ((Nat.add_lt_add_left j.isLt z).trans_le e)⟩

theorem tray_eq (v : Literal p m) (d : Seed s) (x : ℤ) (n z : ℕ)
    (a : b < Slot.buffer) (r : Slot.boxes ≤ mailCount s) :
    tray v d x n b z = spreadWord v d x n b z r a := by
  apply congrArg (Fabric.gather s.next)
  funext j
  exact observed v d x _ _ r (b:=b) (by unfold Slot.buffer at a;omega)

theorem tray_slice (v : Literal p m) (d : Seed s) (x : ℤ) (n b z k : ℕ) :
    atSlice v d x n (lane (low b) z) k = atAge v d x (z+k : ℕ) n b := by
  change atAge v d x (z+k/1 : ℕ) n b = _
  rw [Nat.div_one]

structure HeldOn (v : Literal p m) (d : Seed s) (x : ℤ) (n t : ℕ)
    (ok : ℕ → Prop) : Prop where
  pieces : ∀ q, field v d x t q = field v d x n q
  lanes : ∀ k, k < 29 → ok k → ∀ z, enough s.next z → tray v d x t k z = tray v d x n k z

theorem HeldOn.same (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (ok : ℕ → Prop) :
    HeldOn v d x n n ok := ⟨fun _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem HeldOn.next (a : HeldOn v d x n₀ n₁ ok) (b : HeldOn v d x n₁ n₂ ok) :
    HeldOn v d x n₀ n₂ ok :=
  ⟨fun q => (b.pieces q).trans (a.pieces q),
    fun k g e z t => (b.lanes k g e z t).trans (a.lanes k g e z t)⟩

theorem HeldOn.limit {w : ℕ → Prop} (a : HeldOn v d x n₀ n₁ ok)
    (l : ∀ k, k < 29 → w k → ok k) :
    HeldOn v d x n₀ n₁ w :=
  ⟨a.pieces,fun k g e => a.lanes k g (l k g e)⟩
variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (run : Series v y n N f)
include run

theorem rails (avoid : ∀ k, k < 29 → ok k → f k = .keep) :
    HeldOn v d x n (n+N) ok := by
  constructor
  · intro q
    unfold field LocalCopy.packed
    apply congrArg (Fabric.gather s.next)
    funext j
    exact endStack h reads md cd run (trueColumn q j) _
  intro b z₀ e z hi
  apply congrArg (Fabric.gather s.next)
  funext j
  exact endKeep h reads md cd room run (subcolumn hi j) (by omega) (avoid b z₀ e)

theorem recode (pos : 0 < N) (kb : k < 30) (ab : a < 30) (hi : enough s.next z)
    (write : f k = copyAct a) (kept : f a = .keep)
    (simple : ∀ i, Wave.inside s.next i → Simple p (issuedAt v y i (n+N-1))) :
    tray v d x (n+N) k z = tray v d x n a z := by
  apply congrArg (Fabric.gather s.next)
  funext j
  exact endRead h reads md cd room run (subcolumn hi j) pos kb ab write kept simple

theorem voted (pos : 0 < N) (kb : k < 30) (ab : a+2 < 30) (hi : enough s.next z)
    (write : f k = voteAct a) (kept : ∀ l, a ≤ l → l ≤ a+2 → f l = .keep)
    (one : tray v d x n (a+1) z = tray v d x n a z)
    (two : tray v d x n (a+2) z = tray v d x n a z) :
    tray v d x (n+N) k z = tray v d x n a z := by
  have old {l : ℕ} (e : tray v d x n l z = tray v d x n a z)
      (j : Fin (Fabric.span s.next)) :
      atAge v d x (z+j.val : ℕ) n l = atAge v d x (z+j.val : ℕ) n a := by
    have each (b : ℕ) :
        Fabric.read s.next (tray v d x n b z) j = atAge v d x (z+j.val : ℕ) n b :=
      congrFun (Fabric.unpack s.next (fun j => atAge v d x (z+j.val : ℕ) n b)) j
    exact (each l).symm.trans ((congrFun (congrArg (Fabric.read s.next) e) j).trans (each a))
  apply congrArg (Fabric.gather s.next)
  funext j
  exact endVote h reads md cd room run (subcolumn hi j) pos kb ab write kept
    (old one j) (old two j)

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
