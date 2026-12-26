module

public import Gacs.Paper.Uniform.LiveBandShelf

/-! §§18.5,19.11. Both parts of Pl-redun are written from the upper half of the selected tray, at their true physical pitch. Writing another packet cannot disturb those coordinates. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


theorem single (v : Literal p m) (d : Seed s) (x : ℤ) (t j n k : ℕ) (b : Bool) :
    atSlice v d x t (Live.lane (Slot.box k b) n) j = mark v d x (n+j:ℕ) t k b := by
  simp only [atSlice,LocalCopy.raw,lane,Place.w,Bands.mark,Nat.div_one,Nat.mod_one]

variable {A src : ℕ} {ok : Height.Scale s.plan r} {w : Body s.next}

theorem another (ok : Height.Scale s.plan r) (q : Piece s.next) (e : Label s.next r)
    (diff : q.val ≠ a) (b z j : ℕ) :
    offsite (partCopy s.next a b z j true) (q.val*columns s.next+e.col:ℕ)
      (.bank (Slot.box Slot.redun e.branch)) := by
  let m := columns s.next
  have l : ¬ (a*m ≤ q.val*m+e.col ∧ q.val*m+e.col < a*m + m) := by
    rintro ⟨l,r⟩
    have h : (q.val*m+e.col)/m = q.val :=
      Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (e.legal ok) _)
    apply diff
    rw [← h]
    exact Nat.div_eq_of_lt_le l (by rw [Nat.succ_mul];exact r)
  by_cases g : j = 0
  · left; simp [partCopy,Copy.reverse,unload,g]
  right
  simp only [partCopy,Copy.reverse,unload,beq_iff_eq,g,ite_false,lane,Copy.finish,Copy.into,
    Int.toNat_natCast,Place.w]
  simpa [m] using l

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s) (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (g : Fits s.next a src A)
    (run : Interval v y n (60*s.next.Q) (fun t => spread s.next a src A t true))
include g run

theorem reload (q : Piece s.next) (e : q.val = a) (i : ℕ) (b : i < columns s.next) (j : Bool) :
    mark v d x (q.val*columns s.next+i:ℕ) (n+60*s.next.Q) Slot.redun j =
      mark v d x (A+columns s.next*j.toNat+i:ℕ) n src true := by
  subst a
  cases j
  · have move := transferred h reads md cd.inner room g run (by decide : 1 < 3)
    have z := move i b
    change atSlice v d x _ (Live.lane (Slot.box Slot.redun false) (q.val*columns s.next)) i =
      atSlice v d x _ (Live.lane (Slot.box src true) (A+0)) i at z
    rw [single,single,Nat.add_zero] at z
    rw [Bool.toNat_false,Nat.mul_zero,Nat.add_zero];exact z
  have move := transferred h reads md cd.inner room g run (by decide : 2 < 3)
  have z := move i b
  change atSlice v d x _ (Live.lane (Slot.box Slot.redun true) (q.val*columns s.next)) i =
    atSlice v d x _ (Live.lane (Slot.box src true) (A+columns s.next)) i at z
  rw [single,single] at z
  rw [Bool.toNat_true,Nat.mul_one];exact z

theorem loaded (q : Piece s.next) (e : q.val = a) (copy : Coded v d x n A src ok w) :
    Placed v d x (n+60*s.next.Q) q ok w :=
  fun z => (congrFun (Bands.reload h reads md cd room g run q e z.col (z.legal ok) z.branch)
    z.bit).trans (copy z)

theorem leftOut (q : Piece s.next) (diff : q.val ≠ a) (old : Placed v d x n q ok w) :
    Placed v d x (n+60*s.next.Q) q ok w := by
  intro e
  have same := LocalCopy.preserved h reads md cd.inner room g run (occupied q e ok)
    (allocated s (k:=Slot.redun) (by decide) e.branch) (k:=0) (by change 0 < 1;decide)
    (freeBand (by decide : Slot.redun < 29) _) (fun j _ => Bands.another ok q e diff _ _ j)
  exact (congrFun same e.bit).trans (old e)

theorem protectedSlot (pos : 0 < k) (small : k < 29) :
    Stays v d x n (n+60*s.next.Q) k := by
  intro i addr b
  apply LocalCopy.preserved h reads md cd.inner room g run addr (allocated s (by omega : k < 30) b)
    (k:=0) (by change 0 < 1;decide) (freeBand small _)
  intro j _
  have e : k ≠ Slot.redun := pos.ne'
  left
  by_cases r : j = 0 <;> simp [partCopy,Copy.reverse,unload,lane,r,Mail.equality,e]


end
end Gacs.Paper.Uniform.Live.Parity.Bands

