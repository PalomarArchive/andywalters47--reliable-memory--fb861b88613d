module

public import Gacs.Paper.Uniform.LiveLocalQuietPort

/-! §18.5. A scheduled leg leaves every unrelated old
word in place on the real wide line up to and including
the next age. In particular the source stays immutable. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {L : Place} {k : ℕ}

variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {N : ℕ} {r : ℕ → ℤ → Letter}

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

variable (a : inside s.next i)
include a

theorem fixedNow (q : active s.next n)
    {leg : Option Leg} (job : issuedAt v y i n = Live.copy leg)
    (g : Allocated s L) (z : k < L.w)
    (e : quietPort (outgoing v d x i (atEnd s.next i n) y n) L) :
    word v d x i (n+1) L k = word v d x i n L k := by
  obtain ⟨u,b⟩ := last s.next i n
  have y := quietStep h reads a q u md dry room g z e
  rw [b] at y
  exact y.trans (steady h reads a q u md dry room g z job)

theorem fixedCopy {l : Leg} (r : Day v y n l)
    (g : Allocated s L) (z : k < L.w)
    (b : Allocated s l.route.dst.place) (off : L ≠ l.route.dst.place) :
    word v d x i (n+1) L k = word v d x i n L k := by
  apply fixedNow h reads md dry room a r.now (r.task i a) g z
  rw [jobEnd a r]
  exact (pureSend _ _ g).step g b off _

theorem fixedLeg (b : Schedule v y n N c)
    (g : Allocated s L) (z : k < L.w) (sink : Allocated s c.dst.place)
    (off : L ≠ c.dst.place) (time : t ≤ N+1) :
    word v d x i (n+t) L k = word v d x i n L k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc,fixedCopy h reads md dry room a (b t (by omega)) g z sink off]
    exact ih (by omega)

theorem still {l : Leg} (r : Day v y n l) (first : l.tick = 0)
    (g : Allocated s L) (z : k < L.w) :
    word v d x i (n+1) L k = word v d x i n L k := by
  apply fixedNow h reads md dry room a r.now (r.task i a) g z
  rw [jobEnd a r]
  apply quietPort.act _ (quietPort.inner g _).2
  have b := pureSend s (d.port v x (atEnd s.next i n) i) g
  simp only [Leg.step,first,beq_self_eq_true,↓reduceIte]
  split
  · exact b
  exact b.act (quietPort.inner g _).1 _

theorem fixedIdle (q : active s.next n)
    (job : issuedAt v y i n = Live.copy none) (g : Allocated s L) (z : k < L.w) :
    word v d x i (n+1) L k = word v d x i n L k := by
  apply fixedNow h reads md dry room a q job g z
  unfold outgoing
  rw [job]
  exact pureSend _ _ g

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

