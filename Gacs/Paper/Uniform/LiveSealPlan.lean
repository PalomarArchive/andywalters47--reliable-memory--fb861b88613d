module

public import Gacs.Paper.Uniform.LiveSeal
public import Gacs.Paper.Uniform.LiveMailPorts

/-! §18.3. Issuer at the named shot and the old receiver per sweep.
This charge only concerns the sending half. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}


theorem Seed.pricedStream {k : Bool} {f : Field} {r : ℕ} {z : Stamp}
    (a : r*Mail.period s.next+t < 132*s.next.process)
    (root : Turn.seat s.next x = 0) (l : t < Mail.period s.next)
    (b : within s.next i) (cold : d.base = 0)
    (seen : stream s.next k (d.cargo v x k f r) (t+1) i = some z) :
    ageBound s.next (d.node v x (r*Mail.period s.next+t) k i).center.here z := by
  unfold stream at seen
  dsimp only at seen
  split at seen
  next paid =>
    cases seen
    let j := Mail.rank s.next (t+1) i
    have pos := b.1
    have n := b.2
    have yes : within s.next j := ⟨paid.1,paid.2.2⟩
    have earlier : shot s.next r j ≤ r*Mail.period s.next + t := by
      unfold shot j Mail.rank
      have zz := paid.1
      have hh := paid.2.1
      unfold Mail.rank at zz hh
      omega
    have now := Seed.nodeHere (v:=v) (d:=d) a.le root b k
    have thenAt := Seed.nodeHere (v:=v) (d:=d) (earlier.trans a.le) root yes k
    have on := sides _ _ (Mail.onto _ k b)
    have there := sides _ _ (Mail.onto _ k yes)
    have cap := stages s.next
    have short : r*Mail.period s.next+t < 132*s.next.U := by omega
    change (d.node v x _ k i).center.here.age ≤
          (d.node v x (shot s.next r j) k j).center.here.age + 2*s.next.Q ∧
        (d.node v x (shot s.next r j) k j).center.here.age ≤
          (d.node v x _ k i).center.here.age + 2*s.next.Q
    rw [now.2.1,thenAt.2.1,cold,zero_add,zero_add,
      Nat.mod_eq_of_lt (count_lt _ _ short),Nat.mod_eq_of_lt (count_lt _ _ (earlier.trans_lt short))]
    have lower : r*Mail.period s.next ≤ shot s.next r j := Nat.le_add_right _ _
    have pt : t < 2*s.next.Q+1 := l
    unfold count
    omega
  contradiction

end
end Gacs.Paper.Uniform.Live.Desk.Wave
