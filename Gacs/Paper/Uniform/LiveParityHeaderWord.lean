module

public import Gacs.Paper.Uniform.LiveParityHeader

/-! §19.1 → §19.5. The complete header projection is
systematic up to the last drawer. Narrow and wide bits use the
same evaluation points and exactly the same check addresses. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


namespace Header
variable {N W lo hi b : ℕ}

def identity (n b : ℕ) : Stripes.Place n 4 b := fun _ => Equiv.refl _

def raw (n d W t : ℕ) (X : Layout.Pass b) : Block (Stripes.Row b d) n :=
  fun g => Stripes.bundle fun j k => X j t (W*g.val+k.val) prepared

def read (n d W lo hi t : ℕ) (X : Layout.Pass b) : Block (Stripes.Row b d) (n+2*4) :=
  fun g => Stripes.bundle fun j k =>
    X j t (W*g.val+k.val) (if g.val < n then lo else hi)

variable {X : Layout.Pass b}
    (bnd : Bounds N W n lo hi d)
    (run : ∀ j, (layout N W n hi).Phase lo (X j) t)
include bnd run

set_option maxHeartbeats 450000 in
theorem produced (j : Fin b) (z : Check) (q : Fin (RS.width d)) :
    let E := identity n b
    let a := layout N W n hi
    X j (t+a.duration) (address W n z q) hi =
      Stripes.lane E ((Stripes.code d E bnd.room).encode (raw n d W t X)) j
        (Fin.natAdd n z) q := by
  have l : q.val < W := q.isLt.trans_eq bnd.size.symm
  have h : n+z.val < n+8 := Nat.add_lt_add_left z.isLt _
  obtain ⟨u,v⟩ := directs (n:=n) z l
  have fit := bnd.fit
  intro E a
  rw [Shape.duration,← Nat.add_assoc]
  refine Shape.complete (z:=z) (i:=address W n z q) (a:=layout N W n hi)
    (x:=X j) (t:=t+1) (j:=0) E bnd.room (raw n d W t X) j (run j).rest bnd.size ?_
    (quiet bnd.slots.free.1) bnd.slots.safe (show 0 < 1 by decide) q (fun _ => rfl) ?_
    (inside h l fit) u ?_
  · change (n+8)*(1*W) ≤ N
    rwa [Nat.one_mul]
  · intro y k
    change Fin n at y
    have bound : W*y.val+k.val < N :=
      inside (show y.val < n+8 by omega) (k.isLt.trans_eq bnd.size.symm) fit
    change (0*W+k.val+y.val*(1*W)) < N ∧
      X j (t+1) (0*W+k.val+y.val*(1*W)) prepared = Stripes.split (raw n d W t X) j y k
    rw [zero_mul,zero_add,one_mul,Nat.mul_comm y.val,Nat.add_comm k.val,
      Stripes.split,raw,Stripes.stripe_bundle]
    exact ⟨bound,(run j).old bnd.slots bound⟩
  change (address W n z q)%W = 0*W+q.val
  rw [zero_mul,zero_add];exact v

theorem encoded :
    read n d W lo hi (t+(layout N W n hi).duration) X =
      (Stripes.code d (identity n b) bnd.room).encode (raw n d W t X) := by
  funext g
  apply Stripes.equal
  intro j
  funext k
  rw [read,Stripes.stripe_bundle]
  refine Fin.addCases (fun y => ?_) (fun z => ?_) g
  · rw [Fin.val_castAdd,ite_eq_left y.isLt]
    have v := inside (show y.val < n+8 by omega) (k.isLt.trans_eq bnd.size.symm) bnd.fit
    rw [(run j).sent bnd.slots v]
    have h := congrFun (congrFun (Stripes.systematic d (identity n b)
      bnd.room (raw n d W t X) j) y) k
    rw [Stripes.split,raw,Stripes.stripe_bundle] at h
    exact h.symm
  rw [Fin.val_natAdd,ite_eq_right (by omega)]
  exact produced bnd run j z k

end Header


end
end Gacs.Paper.Uniform.Live.Parity

