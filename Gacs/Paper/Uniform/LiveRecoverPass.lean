module

public import Gacs.Paper.Uniform.LiveRecoverLegal
public import Gacs.Paper.Uniform.Packed

/-! §19.5. Exact range-only control recognition, including kind and geometric consistency, from the received bits. All comparisons use the advertised prefix. The second result distinguishes a syntactically valid vacancy. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Eleven Twelve Thirteen Fourteen
open Frontier.Binary
set_option synthInstance.maxSize 1024

variable {s : Level} {w : Line}
def shape (s : Level) (c : Cell s) (g : Bool → Address s) (u : Fin (100*s.U+1)) (h : Control.Local) :=
  Fin.append ((Frontier.Binary.cell s).put c)
    (Fin.append ((both (Frontier.Binary.address s)).put g)
      (Fin.append ((number (100*s.U+1)).put u) (localData.put h)))

private theorem split {n m offset : ℕ} {u : Word n} {v : Word m}
    (q : Fin.append u v = extract w offset (n+m)) :
    u = extract w offset n ∧ v = extract w (offset+n) m := by
  rw [slices] at q
  exact ⟨funext fun i => by simpa only [Fin.append_left] using congrFun q (Fin.castAdd m i),
         funext fun i => by simpa only [Fin.append_right] using congrFun q (Fin.natAdd n i)⟩

set_option maxRecDepth 3800 in
theorem topSlices {c : Cell s} {g : Bool → Address s} {u : Fin (100*s.U+1)} {h : Control.Local}
    (q : shape s c g u h = extract w 0 (Frontier.Binary.width s)) :
    amount w 0 3 = c.kind.strength ∧
    amount w 3 (Nat.clog 2 (5*s.Q)) = (c.addr.val+2*s.Q).toNat := by
  unfold shape Frontier.Binary.width record at q
  have l := (split q).1
  unfold Frontier.Binary.cell at l
  have a := (split l).1
  unfold Frontier.Binary.head at a
  have k := (split a).1
  have b := (split (split a).2).1
  exact ⟨(congrArg Nat.ofBits k.symm).trans (Template.numberOf_kind c.kind),
    (congrArg Nat.ofBits b.symm).trans (Frontier.Binary.unpack (5*s.Q)
      ⟨(c.addr.val+2*s.Q).toNat,by have m := c.addr.property;rw [Set.mem_Ico] at m;omega⟩)⟩

def valid (s : Level) := Gate.both (shaped s) (allowed s)

theorem pass (s : Level) (w : Line) :
    Gate.apply w (valid s) = true ↔
      ∃ z : Control.D s, Frontier.Binary.code z = extract w 0 (Frontier.Binary.width s) := by
  rw [valid,Gate.both_ok,shapes]
  constructor
  · rintro ⟨⟨c,g,u,h,q⟩,k⟩
    have l := topSlices (s:=s) (w:=w) (c:=c) (g:=g) (u:=u) (h:=h) q
    exact ⟨⟨h,⟨c,(permitted c.toHead l.1 l.2).mp k⟩,g,u⟩,q⟩
  rintro ⟨⟨h,⟨c,b⟩,g,u⟩,q⟩
  have l := topSlices (s:=s) (w:=w) (c:=c) (g:=g) (u:=u) (h:=h) q
  exact ⟨⟨c,g,u,h,q⟩,(permitted c.toHead l.1 l.2).mpr b⟩

theorem validFits (s : Level) : Gate.fits (Frontier.Binary.width s) (valid s) :=
  ⟨(fields s).compact 0 _ (Nat.zero_add _).le,allowedFits s⟩

theorem vacantFits (s : Level) : Gate.fits (Frontier.Binary.width s) vacant := by
  exact ⟨by rw [Fabric.control_width];omega,by decide⟩

theorem vacancy {z : Control.D s} (e : Frontier.Binary.code z = extract w 0 (Frontier.Binary.width s)) :
    Gate.apply w vacant = true ↔ z.kind = .vac := by
  have l := topSlices (s:=s) (w:=w) (c:=z.core.val) (g:=z.ends) (u:=z.residence) (h:=z.toLocal) e
  rw [vacant,tag,Gate.upper_ok,l.1]
  change z.kind.strength < 1 ↔ z.kind = Kind.vac
  cases z.kind with
  | channel j | growth j => cases j <;> decide
  | _ => decide

end Gacs.Paper.Uniform.Live.Recover.Test

