module

public import Gacs.Paper.Uniform.LiveCleanCode

/-! §§19.3, 19.12. A single simultaneous physical observation.
Every bit is taken from a particular cell of the lower row.
No knowledge of the prepared upper line, history, time, chosen
coin or rule is an input to this reader. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Clean
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


def bit (z : Upper.Raw s (slots Access.fixed s)) : Bool :=
  (Access.current (Turn.Powered.view (s := s) (a := slots Access.fixed s) (fun _ => z) 0)).old.narrow 2

def wide (l : Lower s) (z : ℤ) :=
  (Upper.project s (slots Access.fixed s) (l z).2).2

def pieces (l : Lower s) (x : ℤ) (q : Piece s.next) :=
  Fabric.gather s.next fun j =>
    wide l (x + sourceColumn s.next q.val j.val) (payloadAt (unitAt j.val))

def drawers (room : Slot.boxes ≤ mailCount s) (l : Lower s) (x : ℤ) (q : Box s.next) :=
  Fabric.gather s.next fun j =>
    wide l (x + addressAt q j) (mailAt (lower room (b := Slot.util) (by decide)))

def scan (room : Slot.boxes ≤ mailCount s) (l : Lower s) (x : ℤ) : Reading s :=
  (fun j : Draw.Strip s => bit (l (x+j.val)),Fin.append (pieces l x) (drawers room l x))

theorem samples (room : Slot.boxes ≤ mailCount s) (v : Literal p m) (d : Seed s)
    (x : ℤ) (t : ℕ) :
    scan room (d.line v t) x =
      (fun j : Draw.Strip s => (d.memo v x t j.val).narrow 2,
        Fin.append (physical v d x t) (drawerNow v d x t)) := by
  refine Prod.ext rfl ?_
  have a : drawers room (d.line v t) x = drawerNow v d x t := by
    funext q
    unfold drawers drawerNow
    apply congrArg (Fabric.gather s.next)
    funext j
    rw [Repair.observed _ _ _ _ _ room (show Slot.util < 30 by decide)]
    rfl
  exact congrArg (Fin.append (physical v d x t)) a

theorem localRead {l l' : Lower s} (room : Slot.boxes ≤ mailCount s)
    {y : Wave.Triple s} (fee : Funded v (task y)) (x : ℤ)
    (h : ∀ i : ℤ, Wave.inside s.next i → l (x+i) = l' (x+i)) :
    scan room l x = scan room l' x := by
  have a : pieces l x = pieces l' x := by
    funext q
    unfold pieces
    apply congrArg (Fabric.gather s.next)
    funext j
    unfold wide
    rw [h _ (trueColumn q j)]
  have b : drawers room l x = drawers room l' x := by
    funext q
    unfold drawers
    apply congrArg (Fabric.gather s.next)
    funext j
    unfold wide
    rw [h (addressAt q j) (subcolumn (Recover.space q) j)]
  rw [scan,scan,a,b]
  refine Prod.ext ?_ rfl
  funext j
  exact congrArg bit (h _ (Proc.room fee j))


end
end Gacs.Paper.Uniform.Live.Systematic.Clean
