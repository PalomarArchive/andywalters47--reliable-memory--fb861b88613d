module

public import Gacs.Paper.Time19.PressureRipeRangePrice

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

variable {g : Goal} {e : Round g} {o c y : ℤ} {u t a b v : Time} {i k : ℕ} {d : Bool}
variable {s : Level}

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {q r : Time} {n : ℕ}
variable {z : D s} {w : Input (Control.S s)}

theorem tickPrice (step : Follows w z) (old : w.center.2.kind = .germ) (on : z.kind = .germ) :
    ticksAt z ≤ ticksAt w.center.2 + 1 := by
  obtain ⟨read,count⟩ := marchData step old on
  have budget := march_spent w
  rw [←count] at budget
  unfold ticksAt
  by_cases moved : (march (cells w) w.center.2.marchWait).1 = (cells w).center
  · rw [moved] at read
    rw [show z.core.val.age = w.center.2.core.val.age from read]
    omega
  have age := advance (i:=w) old
  rw [←(readout step old on).2.1] at age
  have fired := ((Thirteen.moves _ _).mp moved).1
  have reset : z.marchWait.val = p₁ := congrArg Fin.val (count.trans (marchPaid moved))
  have small := Nat.mul_le_mul_left p₁ age
  rw [Nat.mul_add,mul_one] at small
  omega

def germCost (j : Stage p δ) (c : ℤ) (t : Time) :=
  ∀ i : Address j.s, (col j c i.val t).kind = .germ →
    (col j c i.val t).core.val.addr = i → (ticksAt (col j c i.val t):Time)*j.s.low ≤ t

theorem germCost.step (early : q ≤ t) (delay : r+j.s.low ≤ t)
    (atQ : germCost j c q) (atR : germCost j c r) {i : Address j.s}
    (same : col j c i.val q = col j c i.val r) (on : j.present (body j c i.val) q)
    (act : Follows (atCol j c i.val q) (col j c i.val t))
    (live : (col j c i.val t).kind = .germ) (addr : (col j c i.val t).core.val.addr = i) :
    (ticksAt (col j c i.val t):Time)*j.s.low ≤ t := by
  rcases previousKind act ((p.present _ _).mp on) live with old|born
  · have label : (col j c i.val q).core.val.addr = i := (captured act old live).1.symm.trans addr
    have paid := atR i (same ▸ (show (col j c i.val q).kind = .germ from old)) (same ▸ label)
    rw [←same] at paid
    have charge : ticksAt (col j c i.val t) ≤ ticksAt (col j c i.val q) + 1 := tickPrice act old live
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr charge) zero_le).trans ?_
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (add_le_add_left paid _).trans delay
  have reset : (col j c i.val t).marchWait.val = p₁ := congrArg Fin.val (latentBoth act born live).2
  rw [ticksAt,reset,Nat.sub_self,Nat.add_zero]
  let u := atCol j c i.val q
  rcases act.germ born live with fresh|⟨d,b,terms,src,pos,copy⟩
  · have zero : (col j c i.val t).core.val.age.val = 0 := congrArg (fun x => x.age.val) fresh
    rw [zero,Nat.mul_zero,Nat.cast_zero,zero_mul]
    exact zero_le
  let k := (u.side d).2.core.val.addr
  have label : (col j c i.val t).core.val.addr = b := congrArg (fun x => x.addr) copy
  have place : k.val = i.val+sign d := by rw [←addr,label];exact pos
  have see := ((animate_iff _ _).mp terms.2).2.2
  have atK := sameRootSide (i:=i) (j:=j) (c:=c) (r:=d) (q:=q) see place
  change col j c k.val q = (u.side d).2 at atK
  have back := atQ k (by rw [atK];exact src) (by rw [atK])
  rw [atK,ticksAt] at back
  have age : (col j c i.val t).core.val.age = (u.side d).2.core.val.age :=
    congrArg (fun x => x.age) copy
  rw [age]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) zero_le).trans
    (back.trans early)

end
end Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
