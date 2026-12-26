module

public import Gacs.Paper.Uniform.LiveParityReadback

/-! §19.3. The second payload call starts from the
actual state left by the first, including the check ribbon in the
opposite half. Its ages of leading idle time need no additional
initialization hypothesis. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

open Twelve Desk.Wave
variable {s : Level} {x : Trace} {a : Shape} {lo start len : ℕ}

def leading (s : Level) (start : ℕ) (x : Trace) :=
  ∀ i < s.Q, ∀ t, start ≤ count s i t → count s i t < endAge s start →
    ∀ k, own k → x (t+1) i k = x t i k

theorem lead (q : leading s start x) (b : i < s.Q) (u : own k) :
    trace s (endAge s start) x 0 i k = x (date s i start) i k := by
  simp only [trace,Nat.mul_zero,Nat.add_zero,read s u]
  apply steady _ (by unfold date endAge;omega)
  intro t h e
  exact q i b t (by unfold count;unfold date at h;omega)
    (by unfold count;unfold date at h e;omega) k u

theorem meet (o : Paid s a lo len) (v : service s a lo start len x)
    (q : leading s (start+len) x) (b : i < s.Q) (k : ℕ) :
    trace s (endAge s (start+len)) x 0 i k =
      trace s (endAge s start) x a.duration i k := by
  by_cases y : own k
  · exact (lead q b y).trans (rest o v b y)
  unfold own at y
  simp only [trace,snap,ite_eq_right y]

def splice (t : ℕ) (x y : Trace) : Trace :=
  fun z => if z < t then x z else y (z-t)

theorem front {y : Trace} (h : a.Phase lo x 0)
    (b : ∀ i < a.N, ∀ k, y 0 i k = x a.duration i k) :
    a.Phase lo (splice a.duration x y) 0 := by
  intro z e i u k q
  have r := h z e i u k q
  rw [zero_add] at r ⊢
  simp only [splice,ite_eq_left e]
  split
  · exact r
  have eq : z+1=a.duration := by omega
  rw [eq,Nat.sub_self,b i u,← eq]
  exact r

theorem back {y : Trace} (h : a.Phase lo y 0) :
    a.Phase lo (splice t x y) t := by
  intro z e i u k q
  have r := h z e i u k q
  rw [zero_add] at r
  simp only [splice,ite_eq_right (show ¬t+z<t by omega),ite_eq_right (show ¬t+z+1<t by omega),
    Nat.add_sub_cancel_left,show t+z+1-t=z+1 by omega]
  exact r


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

