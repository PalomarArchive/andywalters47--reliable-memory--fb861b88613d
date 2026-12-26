module

public import Gacs.Paper.Uniform.LiveLocalFootprint

/-! §18.5. Use the two exact 10Q reservations of Copy.run,
including the inactive second reservation for a direct call.
All inequalities concern ages of real advancing members. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {L : Place} {k : ℕ}

variable {N : ℕ}

def Interval (v : Literal p m) (y : Wave.Triple s) (n N : ℕ) (f : ℕ → Option Leg) :=
  active s.next n ∧ active s.next (n+N) ∧
    ∀ t, t < N → ∀ i, inside s.next i → issuedAt v y i (n+t) = Live.copy (f t)

def ticks (u : Option Copy) (t : ℕ) := u.map (fun c => (⟨c,t⟩ : Leg))

namespace Interval
variable {y : Wave.Triple s} {f : ℕ → Option Leg} (a : Interval v y n N f)
include a
theorem era (lim : t ≤ N) : active s.next (n+t) := by
  have l := a.1
  have u := a.2.1
  unfold active at *;omega

theorem slice (b k : ℕ) (g : ℕ → Option Leg) (bound : b+k ≤ N)
    (same : ∀ j, j < k → f (b+j) = g j) :
    Interval v y (n+b) k g := by
  refine ⟨a.era (by omega),by rw [Nat.add_assoc];exact a.era bound,?_⟩
  intro t e i z
  rw [Nat.add_assoc,a.2.2 _ (by omega) _ z,same t e]

omit a in
theorem days (u : Interval v y n N (ticks (some c))) (pos : 0 < N) : Schedule v y n (N-1) c :=
  fun k b => by
    by_cases bound : k < N
    · exact ⟨u.era bound.le,by rw [Nat.add_assoc];exact u.era bound,u.2.2 k bound⟩
    omega

end Interval

theorem halves {y : Wave.Triple s} (u : Interval v y n (20*s.next.Q) (c.run s.next)) :
    Interval v y n (10*s.next.Q) (ticks (c.route s.next.Q false)) ∧
    Interval v y (n+10*s.next.Q) (10*s.next.Q) (ticks (c.route s.next.Q true)) := by
  have first := u.slice 0 (10*s.next.Q) (ticks (c.route s.next.Q false)) (by omega) (by
    intro t e
    have eq : ¬20*s.next.Q ≤ t := by omega
    simp only [Nat.zero_add,Copy.run,ite_eq_right eq,decide_eq_false e.not_ge,
      Nat.mod_eq_of_lt e,ticks])
  have second := u.slice (10*s.next.Q) (10*s.next.Q) (ticks (c.route s.next.Q true)) (by omega)
    (by
      intro t e
      have eq : ¬20*s.next.Q ≤ 10*s.next.Q+t := by omega
      have g : (10*s.next.Q+t)%(10*s.next.Q) = t := by
        rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt e]
      simp only [Copy.run,ite_eq_right eq,decide_eq_true (Nat.le_add_right _ t),g,ticks])
  exact ⟨first,second⟩

def Delivers (v : Literal p m) (d : Seed s) (x : ℤ) (n t : ℕ) (c : Copy) :=
  ∀ k, k < c.length → atSlice v d x t c.dst k = atSlice v d x n c.src k


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

theorem tenQ (run : Interval v y n (10*s.next.Q) (ticks (some c)))
    (form : Ordinary s c) (direct : c.direct = true) :
    Delivers v d x n (n+10*s.next.Q) c := by
  intro j e
  have k := (stages s.next).1
  have q := legEnd h reads md dry room (run.days (by omega)) form direct (by omega) e
  rw [show n+(10*s.next.Q-1)+1=n+10*s.next.Q by omega] at q
  exact q

theorem idle (run : Interval v y n N (ticks none))
    (a : inside s.next i) (g : Allocated s L) (z : k < L.w) :
    word v d x i (n+N) L k = word v d x i n L k := by
  suffices ∀ t ≤ N, word v d x i (n+t) L k = word v d x i n L k from this N le_rfl
  intro t b
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc,fixedIdle h reads md dry room a (run.era (by omega))
      (run.2.2 t b _ a) g z,ih (by omega)]

theorem tenRest (run : Interval v y n (10*s.next.Q) (ticks (some c)))
    (b : Allocated s c.dst.place) (off : offsite c i L)
    (a : inside s.next i) (g : Allocated s L) (z : k < L.w) :
    word v d x i (n+10*s.next.Q) L k = word v d x i n L k :=
  rests h reads md dry room a g z (run.days (by have := (stages s.next).1; omega)) b off (by omega)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

