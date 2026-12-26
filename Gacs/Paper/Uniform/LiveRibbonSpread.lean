module

public import Gacs.Paper.Uniform.LiveRibbonVote

/-! §§18.5–19.11. A spread transfer can touch only the named
packet and its two redundancy pieces, or only the destination
shelf on an unload. In particular, a reload cannot change an
adjacent packet or the immutable scalar-utility and input shelves. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}


def retainedLane (k : ℕ) := 0 < k ∧ stable k

theorem lowerAvailable (s : Level) (g : k < 29) : Allocated s (.bank (low k)) :=
  show 2*k+0 < 60 by omega

theorem free (g : k < 29) : Place.bank (low k) ≠ buffer := by
  unfold buffer low Slot.box Slot.buffer
  simp only [ne_eq,Place.bank.injEq];omega

theorem another (q : Piece s.next) (j : Fin (Fabric.span s.next)) (e : q.val ≠ a)
    (b z k : ℕ) (u : Bool) :
    offsite (partCopy s.next a b z k u) (sourceColumn s.next q.val j.val) (.stack s.next.P) := by
  have l : ¬ (a*columns s.next ≤ sourceColumn s.next q.val j.val ∧
      sourceColumn s.next q.val j.val < a*columns s.next + columns s.next) := by
    rintro ⟨l,r⟩
    apply e
    rw [← quot q j]
    exact Nat.div_eq_of_lt_le l (by rw [Nat.succ_mul];exact r)
  cases u <;> by_cases g : k = 0 <;>
    simp [partCopy,Copy.reverse,unload,g,lane,offsite,Copy.finish,Copy.into,Place.w]
  rw [show Live.span s.next / s.next.P = columns s.next from Fabric.block_size s.next]
  exact fun h => le_of_not_gt (fun b => l ⟨h,b⟩)

theorem unloading (q : Piece s.next) (j : Fin (Fabric.span s.next)) (a b z k : ℕ) :
    offsite (partCopy s.next a b z k false) (sourceColumn s.next q.val j.val) (.stack s.next.P) := by
  left
  by_cases g : k = 0 <;> simp [partCopy,unload,g,lane]

theorem awayLow (a b z j : ℕ) (u : Bool) (e : 0 < k) (l : u = false → k ≠ b) :
    offsite (partCopy s a b z j u) i (.bank (low k)) := by
  left
  have red : k ≠ Slot.redun := e.ne'
  cases u <;> by_cases g : j = 0 <;>
    simp [partCopy,Copy.reverse,unload,lane,low,high,g,Mail.equality,red] at l ⊢
  exact l

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (g : Fits s.next a b z)
    (run : Interval v y n (60*s.next.Q) (fun t => spread s.next a b z t u))
include g run

theorem restPacket (q : Piece s.next) (diff : u = true → q.val ≠ a) :
    field v d x (n+60*s.next.Q) q = field v d x n q := by
  unfold field LocalCopy.packed
  apply congrArg (Fabric.gather s.next)
  funext j
  let w := unitAt (s:=s) j.val
  have eq := preserved h reads md cd.inner room g run (trueColumn q j)
    (L:=.stack s.next.P) rfl (k:=w.val) (show w.val < s.next.P from w.isLt) (by simp [buffer])
    (by
      intro l _
      cases u
      · exact unloading q j _ _ _ _
      exact another q j (diff rfl) _ _ _ _)
  unfold LocalCopy.word oldWord at eq
  rw [part_piece _ w,part_piece _ w] at eq
  exact eq

theorem restLane (ab : k < 29) (pos : 0 < k) (diff : u = false → k ≠ b) (f : enough s.next c) :
    tray v d x (n+60*s.next.Q) k c = tray v d x n k c := by
  apply congrArg (Fabric.gather s.next)
  funext j
  exact preserved h reads md cd.inner room g run (subcolumn f j)
    (lowerAvailable _ ab) (k:=0) (by change 0 < 1;decide) (free ab)
    (fun l _ => awayLow _ _ _ l u pos diff)

omit run in
theorem packOut (sweep : Interval v y n (60*s.next.Q)
        (fun t => spread s.next a b z t false)) :
    HeldOn v d x n (n+60*s.next.Q) (fun k => 0 < k ∧ k ≠ b) ∧
    tray v d x (n+60*s.next.Q) b z = field v d x n ⟨a,g.valid⟩ := by
  refine ⟨⟨fun q => restPacket h reads md cd room g sweep q (by simp),
    fun _ l e _ f => restLane h reads md cd room g sweep l e.1 (fun _ => e.2) f⟩,?_⟩
  rw [tray_eq _ _ _ _ _ g.upper room]
  exact unloadPacket h reads md cd.inner room g sweep

omit run in
theorem packIn (sweep : Interval v y n (60*s.next.Q)
        (fun t => spread s.next a b z t true))
    (same : tray v d x n b z = field v d x n ⟨a,g.valid⟩) :
    HeldOn v d x n (n+60*s.next.Q) (fun k => 0 < k) := by
  refine ⟨?_,fun _ l e _ f => restLane h reads md cd room g sweep l e (by simp) f⟩
  intro q
  by_cases eq : q.val = a
  · rw [show q = ⟨a,g.valid⟩ from Fin.ext eq]
    rw [tray_eq _ _ _ _ _ g.upper room] at same
    exact (loadPacket h reads md cd.inner room g sweep).trans same
  exact restPacket h reads md cd room g sweep q (fun _ => eq)


end
end Gacs.Paper.Uniform.Live.Systematic.Repair
