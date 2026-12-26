module

public import Gacs.Paper.S17.PairedCall

/-! §20.2. A joint physical reading protects the two real ends as well as the interior. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage
open Fifteen

def innerPorts (i : Ten.Input (Control.S s)) := ∀ r,
    endCell r (Control.cells i).center.toHead ∨
    (Thirteen.paired (Control.cells i) r ∧ (i.side r).2.kind = .member ∧
      common (Control.cells i).center ((Control.cells i).side r))

/-- The outward port of a full colony is covered even without a peer.
On each other side the sibling is present and satisfies Purge. -/
theorem covered_call {i : Ten.Input (Control.S s)} (m : i.center.2.kind = .member)
    (links : innerPorts i) : ¬Control.charged i := by
  rintro (q|⟨r,q⟩|⟨r,q,d,_⟩|⟨_,r,q⟩|⟨_,r,g,q⟩|⟨⟨r,q⟩,_⟩|timeout)
  · exact q.1 m
  · exact Kind.noConfusion (m.symm.trans q.1.1)
  · rcases links r with endc|ok
    · exact Control.purge_member i m d (Or.inl ⟨m,endc⟩)
    exact q ⟨ok.1,fun _ => ok.2.1⟩
  · rcases links r with endc|ok
    · exact q.2.2 (Or.inl ⟨m,endc⟩)
    exact q.2.1 ok.1
  · have l := q.1.2.2.1.1
    rw [Fourteen.intended,q.1.2.2.2.1] at l
    change stronger r (Fourteen.ext g (!r)) i.center.2.kind at l
    rw [m] at l
    cases g <;> cases r <;> simp [stronger,Fourteen.ext,Kind.strength] at l
  · exact Kind.noConfusion (m.symm.trans q)
  exact (timeout.1.2.1 m).elim

/-- A two-sided height move sees one strictly farther occupied address.
At a real endpoint, matching both addresses would be impossible. -/
theorem outer_port {x : Cell s} {y : Bool → Cell s} (fit : ∀ r, Matched x (y r) r) :
    ∃ r, ¬endCell r x.toHead ∧ Thirteen.ahead x (y r) := by
  have hx := (fit true).this.2
  have h : index x.toHead = x.addr.val := Int.emod_eq_of_lt hx.1 hx.2
  by_cases e : center s ≤ x.addr.val
  · refine ⟨true,?_⟩
    have b := (fit true).that.2
    have c := (fit true).next
    simp only [sign,ite_true] at c
    simp only [endCell,h,endAddr,ite_true,Thirteen.ahead,centerDist,abs_eq_max_neg]
    omega
  refine ⟨false,?_⟩
  have b := (fit false).that.2
  have c := (fit false).next
  simp only [sign,Bool.false_eq_true,ite_false] at c
  simp only [endCell,h,endAddr,Bool.false_eq_true,ite_false,Thirteen.ahead,centerDist,abs_eq_max_neg]
  omega

/-- At age zero the farther member is also at zero.
A downward correction would see a negative signed jump on that side. -/
theorem no_reverse {i : Ten.Input (Control.S s)} (links : innerPorts i)
    (start : (Control.cells i).center.age.val = 0)
    (sync : Seventeen.moves (Control.pulseRead i) i.center.2.depth) :
    i.center.2.raise = true := by
  obtain ⟨j,_,_,_,both,_,rear,front,_⟩ := sync
  obtain ⟨r,m,h⟩ := outer_port (x:=(Control.cells i).center) (y:=(Control.cells i).side)
    (fun k => (both k).2)
  have up : 0 < jump i.center.2.raise (Control.cells i).center ((Control.cells i).side r) := by
    by_cases eq : r = j
    · subst r; exact front
    have e : r = !j := by cases r <;> cases j <;> simp_all
    rw [e]; exact lt_of_lt_of_eq (by decide : (0:ℤ) < 1) rear.symm
  have eq : (Control.cells i).center.age = ((Control.cells i).side r).age := by
    apply Fin.ext
    rcases ((links r).resolve_left m).2.2 with ⟨_,l,_⟩|⟨b,_⟩
    · omega
    exact False.elim (lt_asymm h b)
  rw [jump,(offset_zero _ _).mpr eq,signed] at up
  split at up
  · assumption
  unfold Thirteen.ahead at h
  omega

/-- Before terminal age each physical member retains its role and meets
the ordinary upper age bound. This includes both outward endpoints. -/
theorem whole_write {p : Design} {d : ℝ} (j : Stage p d)
    {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (e : Control.Follows i z)
    (m : i.center.2.kind = .member) (links : innerPorts i)
    (early : (Control.cells i).center.age.val < j.s.U-1) :
    z.kind = .member ∧ z.repair.age.val ≤ (Control.cells i).center.age.val + 1 := by
  have l : i.center.2.kind.live := by rw [m]; trivial
  have no : ¬Control.ending i := fun k => early.ne k.1
  have k : z.kind = .member := by
    rw [e.kind,Control.change,ite_eq_right l.1,ite_eq_right l.2,
      Control.living,Control.timerOut,ite_eq_right (covered_call m links)]
    dsimp only
    rw [ite_eq_right no]
    exact m
  refine ⟨k,?_⟩
  rcases ordinary_upper (j.unit_on e m k) with done|rev
  · exact done
  have wrong := (cut_offset rev.2 rev.1).2
  change offset (Control.cells i).center.age z.repair.age = -1 at wrong
  have live : z.kind.live := by rw [k]; trivial
  have age := congrArg Head.age (e.head live.1)
  rcases (e.survivor l live).2 with ⟨_,f⟩|⟨cut,_,_⟩
  · rw [f] at age
    change z.repair.age = Control.ageOut i at age
    rw [age,Control.ageOut] at wrong
    split at wrong
    · rw [Control.rephase] at wrong
      split at wrong
      · rename_i sync
        split at wrong
        · rw [adjusted,no_reverse links rev.1 sync] at wrong
          exact False.elim (by revert wrong; decide)
        rw [(offset_zero _ _).mpr rfl] at wrong
        omega
      rw [(offset_zero _ _).mpr rfl] at wrong
      omega
    rw [Control.movement,Control.marchStep_eq] at wrong
    have inc := (march_amount (Control.cells i) i.center.2.marchWait).2.1
    exact False.elim ((not_le.mpr (show (-1:ℤ) < 0 by decide)) (wrong ▸ inc))
  exact False.elim (early.ne cut.1)

end Stage

end
end Gacs.Paper.Frontier

