module

public import Gacs.Paper.Uniform.LiveBandCommon

/-! §19.3 → 19.5. Read the two actual Pl-redun boxes together with their systematic packet at the common date. The resulting vector is an encoding for every packet, whether refreshed, updated or overwritten by mail. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


open RS

def stored (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (q : Piece s.next) :
    Stripes.ArrayAt (Fabric.width s.next) :=
  fun i rail =>
    let site := (q.val*Live.columns s.next+i:ℕ)
    match rail with
    | .field j => oldWord v d x site t (.stack s.next.P) j
    | .redun b => here v d x site t Slot.redun b

theorem lowPhysical (q : Piece s.next) :
    Front s.next (stored v d x t q) (physical v d x t q) := by
  intro i _ j e b
  erw [physical,Fabric.unpack s.next]
  let u := s.next.P*i+j
  have a : sourceColumn s.next q.val u = q.val*Live.columns s.next+i := by
    rw [sourceColumn,Nat.mul_add_div (Height.pos _),Nat.div_eq_of_lt e,Nat.add_zero]
  have w : unitAt (s:=s) u = ⟨j,e⟩ := by
    apply Fin.ext
    exact (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt e)
  change oldWord v d x (q.val*Live.columns s.next+i:ℕ) t (.stack s.next.P) j =
    d.array v (x+sourceColumn s.next q.val u) t (payloadAt (unitAt u))
  rw [a,w]
  exact part_piece _ ⟨j,e⟩

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (room : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include h reads md setup room ok codec

theorem produced (q : Piece s.next) :
    image s.next r (stored v d x (Rest.common s.next) q) =
      canonical s.next ok (physical v d x (Rest.common s.next) q) := by
  have cd : Writing p s := .inr ⟨codec,setup,r,ok⟩
  apply assembled (s:=s.next) ok (lowPhysical (v:=v) (d:=d) (x:=x) (t:=Rest.common s.next) q)
  intro e
  rw [commonPiece h reads md cd room]
  have eq := (joined h reads md room (occupied q e ok)).1 e.branch
  exact (congrFun eq e.bit).trans (toGrow h reads md room setup ok codec q e)


end
end Gacs.Paper.Uniform.Live.Parity.Bands

