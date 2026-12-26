module

public import Gacs.Paper.Uniform.LiveCmdUnit
public import Gacs.Paper.Uniform.LiveVoteArrival

/-! §§19.5–7. Read a local old bank or an adjacent old bank
directly from the initialized word line. Every write uses
the real literal interpreter and its own old masked triple. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x : ℤ} {root : Turn.seat s.next x = 0} {y : Triple s}

namespace Seed
variable {t η : ℕ} (clock : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) η)

include clock

theorem neighbor (x i : ℤ) (j : Bool) :
    (Access.side j (d.site v x t i).blur).old =
    (current (d.site v x t (i+sign j))).old := by
  have live : (((d.site v x t i).old.side j).2.kind.live) := by
    have a : ((d.site v x t i).old.side j).2.kind = .member := (clock _).here
    rw [a]; decide
  have showSide : Access.on j (d.site v x t i).blur := by
    rw [Access.on,Access.seen,Sample.seen,Control.masked]
    simp only [ite_eq_left live]
    exact live
  rw [Access.screened,ite_eq_left showSide]
  have same :
      Table.data (Access.direction j) (d.site v x t i).blur =
      Table.data .center (d.site v x t (i+sign j)) := by
    have a : (d.site v x t i).blur.data.side j =
        (d.site v x t (i+sign j)).data.center := by
      rw [Seed.seen clock]
      change d.line v t (x+i+sign j) = d.line v t (x+(i+sign j))
      rw [add_assoc]
    change Nat.ofBits (((slots Access.fixed s).bus s).utilityOfAux
      (Table.body (Access.direction j) (d.site v x t i).blur).2.2) = _
    have k : Table.body (Access.direction j) (d.site v x t i).blur =
        (d.site v x t i).blur.data.side j := by cases j <;> rfl
    rw [k,a]; rfl
  let u := d.site v x t (i+sign j)
  let r := d.site v x t i
  have he : Access.inner (Access.direction j) r.blur = Access.inner .center u := by
    unfold Access.inner
    rw [same]; rfl
  have hp : Access.panel (Access.direction j) r.blur = Access.panel .center u := by
    change (fun a b => (Table.low Access.Local (Table.data (Access.direction j) r.blur)).2.1 (a,b)) = _
    rw [same]; rfl
  change Store.load s.next (Access.panel _ r.blur) (Access.inner _ r.blur) =
    Store.load s.next (Access.panel .center u) (Access.inner .center u)
  rw [he,hp]

theorem returned (x i : ℤ) (b : Funded v (task y)) :
    Returned (current (d.site v x (t+1) i)).old
      (p.call (d.site v x t i).blur).effect.mail := by
  have active : Boot.live (d.site v x t i) := by
    unfold Boot.live
    rw [member clock]; decide
  have g := (Control.with_result (d.site v x t i).old
    (d.site v x t i).old.center.2.result).remains active
  rw [Control.put_kind] at g
  obtain ⟨a,e⟩ := d.previous v x t i
  rw [e]
  exact registers v _ _ (b.shape _ rfl) (clean clock _ _) g active.1 le_rfl

end Seed

end
end Gacs.Paper.Uniform.Live.Desk.Wave

