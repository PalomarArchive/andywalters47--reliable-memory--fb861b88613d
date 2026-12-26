module

public import Gacs.Paper.Gap15.ClockDoomAge

/-! G · §16.4 → §20.2. A doomed center at its last age must retire on the next coupled call. Every surviving old member stays doomed and ineligible to issue a healing grant. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom


open Control
variable {i : Ten.Input (S s)} {z : D s}

def shut (x : Cell s) :=
  late x ∧ x.doomed = true ∧ (x.addr.val = center s →
    x.age.val = s.U-1 ∧ x.frozen.val = 0)

theorem sealed_call (f : Follows i z) (m : i.center.2.kind = .member)
    (after : z.kind.live) (closed : shut (cells i).center) (other : peers i)
    (stay : ¬relief i) (off : (cells i).center.addr.val ≠ center s → ¬cleared i) :
    (cells i).center.addr.val ≠ center s ∧
    z.core.val.addr = (cells i).center.addr ∧ z.kind = .member ∧ shut z.core.val := by
  have live : i.center.2.kind.live := by rw [m];trivial
  have dead : terminal i := .inl closed.2.1
  obtain ⟨ne,next⟩ := (f.survivor live after).2.resolve_right (fun g => g.2.1 dead)
  have out : (cells i).center.addr.val ≠ center s := by
    intro mid
    obtain ⟨last,cold⟩ := closed.2.2 mid
    have no : (cells i).center.doomed ≠ false := by rw [closed.2.1];decide
    apply ne
    have nc : ¬Control.channel i.center.2.kind := by
      rintro ⟨r,k⟩
      rw [m] at k
      cases k
    exact ⟨last,fun h => h.1 m,nc,.inl cold,fun _ q => (no q).elim,fun _ q => (no q).elim,fun _ _ => .inl mid⟩
  have eq := f.head after.1
  rw [next] at eq
  have loc := congrArg Head.addr eq
  have addr : z.core.val.addr = (cells i).center.addr := loc
  have mem : z.kind = .member := (congrArg Head.kind eq).trans m
  have different : ¬Control.decision i := by
    intro q
    have l := closed.1
    unfold late at l
    rw [q.1] at l
    unfold Level.U Level.stop Level.growing at l
    omega
  refine ⟨out,addr,mem,?_,?_,fun bad => (out (addr ▸ bad)).elim⟩
  · have h : z.core.val.age = ageOut i := congrArg Head.age eq
    unfold late
    rw [h]
    exact aged closed.1 other out
  have h : z.core.val.doomed =
      if Control.decision i then i.center.2.result.doomed else headDoom i :=
    congrArg Head.doomed eq
  have past := closed.1
  unfold late at past
  rw [h,ite_eq_right different,headDoom_end i (by omega) stay (off out)]
  exact closed.2.1

end Doom


end Stage

end
end Gacs.Paper.Frontier
