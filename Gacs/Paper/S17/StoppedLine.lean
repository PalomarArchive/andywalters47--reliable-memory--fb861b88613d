module

public import Gacs.Paper.S17.EarlierDonor

/-! 17.2 → Watch-depth. The honest linear history behind a scheduled donor follows from the measured old edges and their stopped grant clocks, including when a grant was close to Finish. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

variable {pulse : S → Bool} {e : ℕ}

/-- Only the two old pieces, known interval of possible first entries,
and retained addresses. Current sibling links are conclusions. -/
structure OrdinaryRim (A : Scene s S D) (pulse : S → Bool) (o : ℤ) (rim : Rims s)
    (a d t : Time) : Prop where
  start : OldRow A o rim a
  remnant : Remnant A o rim a t
  kept : Retained A o a t
  enough : rounds A a rim.length ≤ d
  paid : d ≤ t
  clocks : PrefixClock A pulse o rim a d t

namespace OrdinaryRim
variable (r : OrdinaryRim A pulse o rim a d t) (P : Protocol f)
    (turn : i < rim.length) (ab : a ≤ b) (bd : b ≤ d)
include r P turn ab bd

/-- At the observation stop, a member ahead of its forward neighbor
is linked to a member behind it. This is either a new physical grant
or the continuation of an old shoulder link. -/
theorem previous_gen (h : n ≤ delta) (eq : rim.behind i (n+1) < s.Q)
    (deep : rim.rightward = true → n+1 ≤ rim.addr i)
    (m : wasAhead A (baseAt A o (rim.behind i n)) rim.rightward a b) :
    rearRow A o rim i n b ∧
    wasAhead A (baseAt A o (rim.behind i (n+1))) rim.rightward a b := by
  obtain ⟨pos,old⟩ := rim.preceding_gen A o turn deep
  have iq := rim.enough turn h
  have bt := bd.trans r.paid
  have apply₀ {k} (kq : k < s.Q)
      (v : wasAhead A (baseAt A o k) rim.rightward a b) :
      member A (baseAt A o k) b := by
    obtain ⟨u,au,ub,active,_⟩ := v
    exact r.kept.stays _ kq _ au (ub.trans bt) active b ub bt
  have here := apply₀ iq m
  by_cases inside : rim.L ≤ rim.behind i n ∧ rim.behind i n < rim.R
  · obtain ⟨u,ub,g,link,prior₀⟩ := ahead_grant P r.remnant inside.1 inside.2 bt m
    rw [pos] at prior₀
    exact ⟨⟨here,apply₀ eq prior₀,pos,r.clocks.from_grant iq eq pos g
      (ub.trans bd) ub bt link⟩,prior₀⟩
  have part := old inside
  have prior₀ : wasAhead A (baseAt A o (rim.behind i (n+1))) rim.rightward a b :=
    ⟨a,le_rfl,ab,(r.start.visible _ eq).mpr (part.imp And.right And.right),Or.inl rfl⟩
  exact ⟨⟨here,apply₀ eq prior₀,pos,r.clocks.from_shoulder r.start iq eq pos part ab bt⟩,prior₀⟩

/-- At the observation stop, a member ahead of its forward neighbor
is linked to a member behind it. This is either a new physical grant
or the continuation of an old shoulder link. -/
theorem previous (h : n < delta)
    (m : wasAhead A (baseAt A o (rim.behind i n)) rim.rightward a b) :
    rearRow A o rim i n b ∧
    wasAhead A (baseAt A o (rim.behind i (n+1))) rim.rightward a b :=
  r.previous_gen P turn ab bd h.le (rim.enough turn (Nat.succ_le_of_lt h))
    (fun dir => by have := ((rim.staffed turn).1 dir).1; omega) m

/-- All the links in the watched shoulder are physical links on
the observation date itself. No order on different switches was
used beyond the true observation-before-installation relation. -/
theorem watched_row (m : wasAhead A (rim.point A o i) rim.rightward a b) (h : n < delta) :
    rearRow A o rim i n b := by
  have advance (l : ℕ) (e : l ≤ n) :
      wasAhead A (baseAt A o (rim.behind i l)) rim.rightward a b := by
    induction l with
    | zero =>
      rw [show rim.behind i 0 = rim.addr i by simp [Rims.behind]]
      exact m
    | succ l ih =>
      exact (r.previous P turn ab bd (n:=l) (by omega) (ih (by omega))).2
  exact (r.previous P turn ab bd h (advance n le_rfl)).1

/-- Unless the last watched member is the colony end, it is physically linked on the
observation date to one more member behind it. -/
theorem watched_last (m : wasAhead A (rim.point A o i) rim.rightward a b)
    (inner : (rim.behind i delta:ℤ) ≠ endAddr s (!rim.rightward)) :
    rearRow A o rim i delta b := by
  have advance (l : ℕ) (e : l ≤ delta) :
      wasAhead A (baseAt A o (rim.behind i l)) rim.rightward a b := by
    induction l with
    | zero =>
      rw [show rim.behind i 0 = rim.addr i by simp [Rims.behind]]
      exact m
    | succ l ih =>
      exact (r.previous P turn ab bd (n:=l) (by omega) (ih (by omega))).2
  obtain ⟨fits,deep⟩ := rim.beyond turn inner
  exact (r.previous_gen P turn ab bd le_rfl fits deep (advance delta le_rfl)).1

end OrdinaryRim

end
end Gacs.Paper.Seventeen
