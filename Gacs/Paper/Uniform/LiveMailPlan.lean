module

public import Gacs.Paper.Uniform.LiveMailSeed

/-! §18.3. Stamp data are sampled from the real member at
its own posting call. These dates index a proof. The local
program sees neither the epoch index nor an arrival schedule. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}


def shot (s : Level) (r : ℕ) (j : ℤ) := r * Mail.period s + (s.Q-1-j.toNat)

namespace Seed

def cargo (v : Literal p m) (d : Seed s) (x : ℤ) (k : Bool) (f : Field) (r : ℕ) : Data :=
  fun j =>
    let a := Live.issued (d.node v x (shot s.next r j) k j).center.here f
    (a.posted,a.flag)

def older (v : Literal p m) (d : Seed s) (x : ℤ) (k : Bool) (f : Field) : ℕ → Option Data
  | 0 => none
  | r+1 => some (d.cargo v x k f r)

theorem enough (v : Literal p m) (d : Seed s) (x : ℤ) (k l : Bool) (f : Field)
    (r : ℕ) (a : within s.next i) :
    (Store.header s.next).optional.ok (some (mark s.next k l (d.cargo v x k f r) i)) := by
  have e := stages s.next
  have q : s.next.Q ≤ s.next.compute := Fabric.available _
  have b := Mail.onto s.next k a
  have w : (Mail.place s.next k i).toNat < s.next.U := by unfold within at b;omega
  apply Store.valid_stamp _ _ w w
  exact (d.site v x (shot s.next r i) (Mail.place s.next k i)).data.center.2.1.core.val.age.isLt

theorem stampedStream (v : Literal p m) (d : Seed s) (x : ℤ) (k : Bool) (f : Field) (r t : ℕ)
    (i : ℤ) : (Store.header s.next).optional.ok (stream s.next k (d.cargo v x k f r) t i) := by
  rw [stream]
  split
  next b => exact d.enough v x k _ f r ⟨b.1,b.2.2⟩
  intro _ e; contradiction

theorem stampedLand (v : Literal p m) (d : Seed s) (x : ℤ) (k : Bool) (f : Field) (r t : ℕ)
    (a : within s.next i) :
    (Store.header s.next).optional.ok
      (landed s.next k (d.older v x k f r) (d.cargo v x k f r) t i) := by
  rw [landed]
  split
  · cases r with
    | zero => intro _ e; contradiction
    | succ j => exact d.enough v x k true f j a
  next e =>
    split
    · intro _ l; contradiction
    next h =>
      apply d.enough
      unfold within Mail.index Mail.rank
      unfold within at a
      omega

end Seed

/-- On one physical sender and its receiving neighbor. -/
structure Sweep (v : Literal p m) (d : Seed s) (x : ℤ) (k : Bool) (f : Field) (r t : ℕ) : Prop where
  sent : ∀ i, within s.next i →
    (d.node v x (r*Mail.period s.next+t) k i).center.mail k false f =
      stream s.next k (d.cargo v x k f r) t i
  received : ∀ i, within s.next i →
    (d.node v (peer s.next x k) (r*Mail.period s.next+t) k i).center.mail k true f =
      landed s.next k (d.older v x k f r) (d.cargo v x k f r) t i

end
end Gacs.Paper.Uniform.Live.Desk.Wave

