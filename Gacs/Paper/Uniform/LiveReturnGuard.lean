module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveReturnZone

/-! §19.11. A local exclusion covers every physical repeat in
the requested segment. No simultaneous cut across the colony is
assumed. Both stack pieces and spread drawers are protected. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {g : TableAt} {ok : ℕ → Prop} {q : Task} {L : Place} {f : ℕ → Act}
    {r r₀ r₁ n₀ n₁ n₂ : ℕ} {y : Wave.Triple s}

theorem Excludes.visible (guard : Excludes s (issuedAt v y i n) ok)
    (cd : Writing p s) (d : Seed s) (x : ℤ) (t : ℕ) :
    Leaves (LocalCopy.outgoing v d x i t y n) ok s := by
  have m := Gacs.Paper.Uniform.Live.Deck23.mailOnly s.next (d.port v x t i)
  have old := guard _ m.1 m.2 (fun k u => Gacs.Paper.Uniform.Live.Deck23.spared _ _ k false (by omega))
    (d.oldInput v x t i) (decide (t = atEnd s.next i n))
  refine ⟨old.1,fun k b r => ⟨(old.2 k b r).1,?_⟩⟩
  exact Repair.port (q:=issuedAt v y i n) cd _ k false (by omega)
    (u:=.keep) (.inl (.inl rfl)) (old.2 k b r).2

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (run : SpanAt v y n N g) (skip : ∀ i t, t < N → Excludes s (g i t) ok)
include run skip

theorem safeAt (addr : Wave.inside s.next i) (size : Allocated s L) (position : k < L.w)
    (pass : ∀ o, Leaves o ok s → quietPort o L)
    (lo : date s.next i n ≤ t) (hi : t ≤ date s.next i (n+N)) :
    oldWord v d x i t L k = LocalCopy.word v d x i n L k := by
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t lo ih =>
    let j := (t-date s.next i n)/132
    have b : j < N := by unfold j;unfold date at *;omega
    have r : LocalCopy.during s.next i (n+j) t := by unfold LocalCopy.during j;unfold date at *;omega
    have z : Excludes s (issuedAt v y i (n+j)) ok := by rw [run.row _ b i addr];exact skip i j b
    exact (quietStep h reads addr (run.paid b.le) r md cd.inner room size position
      (pass _ (z.visible cd d x t))).trans (ih (by omega))

theorem safeOn : HeldOn v d x n (n+N) ok := by
  constructor
  · intro q
    unfold Repair.field LocalCopy.packed
    apply congrArg (Fabric.gather s.next)
    funext j
    let w := unitAt (s:=s) j.val
    have eq := safeAt h reads md cd room run skip (trueColumn q j)
      (L:=.stack s.next.P) rfl (k:=w.val) (show w.val < s.next.P from w.isLt)
      (fun _ g => g.1) (by unfold date;omega) le_rfl
    unfold LocalCopy.word oldWord at eq
    rw [part_piece _ w,part_piece _ w] at eq
    exact eq
  intro k b e z r
  apply congrArg (Fabric.gather s.next)
  funext j
  exact safeAt h reads md cd room run skip (subcolumn r j)
    (lowerAvailable _ b) (k:=0) (by change 0 < 1;decide) (fun _ g => g.2 _ b e)
    (by unfold date;omega) le_rfl


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
