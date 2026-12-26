module

public import Gacs.Paper.Uniform.LiveMailLocal

/-! §18.3. A full posting sweep lasts 2Q+1 calls on a
synchronous clean line. At sender j, stamp j is created
on call Q−j−1. Consecutive stamps occupy two old-call
dates. The formula extends across the edge at j=Q only
after the initial receive-side clear. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
noncomputable section


def period (s : Level) : ℕ := 2*s.Q+1

def rank (s : Level) (t : ℕ) (j : ℤ) : ℤ := (s.Q+1+j-(t:ℤ))/2

def stream (s : Level) (k : Bool) (g : Data) (t : ℕ) (j : ℤ) : Letter :=
  let p := rank s t j
  if 0 ≤ p ∧ p ≤ j ∧ p < s.Q then some (mark s k (decide (j=s.Q)) g p) else none

structure Posting (s : Level) (k : Bool) (f : Field) (u : Ten.Input Card)
    (g : Data) (t : ℕ) (j : ℤ) extends Sending s k j u where
  time : t < period s
  center : u.center.mail k false f = stream s k g t j
  behind : (incoming s u k false f).letter = stream s k g t (j-1)
  ahead : 0 < t ∨ j+1 < s.Q → forward s u k false f = stream s k g t (j+1)
  cross : edge s u.center.here (u.side k).here k (u.adjacent k) =
    if j+1 = s.Q then .touching else .same
  atStart : j+1 = s.Q → t = 0 → ∃ old : Option Data,
    forward s u k false f = old.map (fun o => mark s k true o 0)
  written : (t:ℤ)+1 = (s.Q:ℤ)-j → issued u.center.here f = mark s k false g j

theorem leadingPeer {s : Level} {k : Bool} {u : Ten.Input Card}
    (touch : edge s u.center.here (u.side k).here k (u.adjacent k) = .touching) :
    (u.side k).here.addr = place s k 0 := by
  have pos : (u.side k).here.addr = endAddr s (!k) := by
    unfold edge at touch
    dsimp only at touch
    split at touch
    · contradiction
    split at touch
    · contradiction
    split at touch
    · rename_i test
      have h := test.2.2
      cases k <;> simp [dir] at h ⊢ <;> omega
    split at touch <;> contradiction
  have zero : endAddr s (!k) = place s k 0 := by cases k <;> simp [place,endAddr]
  exact pos.trans zero

theorem completedFront {s : Level} {k : Bool} {f : Field} {u : Ten.Input Card}
    (touch : edge s u.center.here (u.side k).here k (u.adjacent k) = .touching)
    {a : Stamp} (out : forward s u k false f = some a) (_adj : a.adj = true)
    (targeted : (a.target:ℤ) = place s k 0) :
    nextReceipt s .guarded u k false f = true := by
  have first := leadingPeer touch
  rw [nextReceipt,touch,out]
  change decide ((u.side k).here.addr = (a.target:ℤ)) = true
  exact decide_eq_true (first.trans targeted.symm)

namespace Posting

variable {s : Level} {k : Bool} {j : ℤ} {f : Field} {u : Ten.Input Card}
  {g : Data} {t : ℕ} (p : Posting s k f u g t j)
include p

theorem blank (h : rank s t j > j ∨ rank s t j < 0) : u.center.mail k false f = none := by
  rw [p.center,stream,ite_eq_right (by omega)]

theorem head (h : 0 ≤ rank s t j ∧ rank s t j ≤ j) :
    u.center.mail k false f = some (mark s k false g (rank s t j)) := by
  have a := p.bounds
  unfold within at a
  rw [p.center,stream,ite_eq_left (by omega),decide_eq_false (by omega)]

theorem previous (h : 0 ≤ rank s (t+1) j ∧ rank s (t+1) j < j) :
    (incoming s u k false f).letter = some (mark s k false g (rank s (t+1) j)) := by
  have a := p.bounds
  unfold within at a
  have e : rank s t (j-1) = rank s (t+1) j := by unfold rank; omega
  rw [p.behind,stream,e,ite_eq_left (by omega),decide_eq_false (by omega)]

theorem empty (h : j ≤ rank s (t+1) j ∨ rank s (t+1) j < 0) :
    (incoming s u k false f).letter = none := by
  have e : rank s t (j-1) = rank s (t+1) j := by unfold rank; omega
  rw [p.behind,stream,e,ite_eq_right (by omega)]

theorem aheadSame (h : 0 ≤ rank s t j ∧ rank s t j ≤ j)
    (w : rank s (t+1) j < rank s t j) :
    ordered k (some (mark s k false g (rank s t j))) (forward s u k false f) = true ∧
    ack s u k false f (mark s k false g (rank s t j)) = true := by
  have a := p.bounds
  unfold within at a
  have pos : 0 < t := by unfold rank at *; omega
  have e : rank s t (j+1) = rank s t j := by unfold rank at *; omega
  have y : within s (rank s t j) := by unfold within; omega
  rw [ack,p.ahead (.inl pos),stream,e,ite_eq_left (by omega),p.cross]
  refine ⟨(compare _ _ _ _ _ y y (by omega)).1,?_⟩
  by_cases l : j+1 = s.Q
  · rw [decide_eq_true l,ite_eq_left l]; exact identical _
  rw [decide_eq_false l,ite_eq_right l]; exact identical _

theorem aheadNext (h : 0 ≤ rank s t j ∧ rank s t j ≤ j)
    (w : rank s (t+1) j = rank s t j) :
    ordered k (some (mark s k false g (rank s t j))) (forward s u k false f) = true ∧
    ack s u k false f (mark s k false g (rank s t j)) = false := by
  have a := p.bounds
  unfold within at a
  have pos : 0 < t := by unfold rank at *; omega
  have e : rank s t (j+1) = rank s t j+1 := by unfold rank at *; omega
  have y : within s (rank s t j) := by unfold within; omega
  rw [ack,p.ahead (.inl pos),stream,e,p.cross]
  split
  next bound =>
    have n : within s (rank s t j+1) := ⟨bound.1,bound.2.2⟩
    refine ⟨(compare _ _ _ _ _ y n (by omega)).1,?_⟩
    split <;> exact distinct _ _ _ _ _ n y (by omega)
  exact ⟨rfl,rfl⟩

end Posting

end
end Gacs.Paper.Uniform.Live.Mail




