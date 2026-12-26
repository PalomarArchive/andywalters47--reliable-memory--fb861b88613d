module

public import Gacs.Paper.Uniform.LiveSwitch

/-! §18.5. A local transfer cannot alter the peer or gate
operations at another box. The payload orders put/get are
separate and the scalar mirror never uses them. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve
namespace Quiet

def line (o : Orders) (a : ℕ) := (o.move a,o.action a)

variable {a : ℕ} {c : Copy} (o : Orders)

theorem act (j : ℕ) (w : Act) (e : a ≠ j) :
    line (o.act j w) a = line o a := by simp [line,Orders.act,e]

theorem take (j : ℕ) (w : Ref) (e : a ≠ j) :
    line (o.take j w) a = line o a := by
  rcases w with ⟨_|b,r⟩ <;> simp [line,Orders.act,Orders.take,e]

theorem write (m : Mutation) (h : a ≠ c.inner) :
    line (c.write m o) a = line o a := by
  cases m with
  | keep => rfl
  | clear => exact act _ _ _ h
  | post u =>
    simp only [Copy.write]
    split
    · rfl
    exact take _ _ _ h
  | move u j => exact take o _ (some (!c.travel),j) h

theorem dispatch (m : Mutation) (p : Bool) (h : a ≠ c.inner) :
    line (c.dispatch m p o) a = line o a := by
  cases m <;> simp only [Copy.dispatch] <;> exact write _ _ h

theorem receive (x : ℕ) (g : Letter) (h : c.dst.place ≠ .bank a) :
    line (c.receive x g o) a = line o a := by
  unfold Copy.receive
  split
  · rfl
  split
  · rfl
  split
  · rfl
  next j f => exact take _ _ _ (by intro e;apply h;rw [e];exact f)

theorem aligned (x : ℕ) (h : c.dst.place ≠ .bank a) :
    line (c.aligned x o) a = line o a := by
  unfold Copy.aligned
  split
  · rfl
  split <;> try rfl
  next z y _ f => exact take _ _ _ (by intro e;apply h;rw [e];exact f)

theorem step (s : Level) (l : Leg) (p : Ten.Input Courier) (g : a ≠ l.route.inner)
    (k : l.route.dst.place ≠ .bank a) :
    line (l.step s p o).2 a = line o a := by
  unfold Leg.step
  dsimp only
  split_ifs
  · rfl
  · exact act _ _ _ g
  · exact aligned _ _ k
  rw [receive _ _ _ k,dispatch _ _ _ g]

theorem stays (s : Level) (i : Ten.Input View) (leg : Option Leg) (advance : Bool)
    (a : ℕ) (h : ∀ l, leg = some l →
      a ≠ l.route.inner ∧ a ≠ l.route.inner+1 ∧ l.route.dst.place ≠ .bank a) :
    line (carrying s i leg o advance).2 a = line o a := by
  cases leg with
  | none => rfl
  | some l =>
    obtain ⟨g,k,e⟩ := h l rfl
    cases advance
    · rfl
    change line ((l.step s (wavePorts i l.route.travel) o).2.act (l.route.inner+1) _) a = _
    exact (act _ _ _ k).trans (step _ _ _ _ g e)

end Quiet
end Gacs.Paper.Uniform.Live

