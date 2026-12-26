module

public import Gacs.Paper.Uniform.LiveLocalAligned

/-! §18.5. Outside the named destination interval even
the other components of the *same* destination track are
preserved. Used when loading the next §19.11 drawer. -/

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

structure Ordinary (s : Level) (c : Copy) : Prop where
  left : Extent c.length s.next.Q c.src
  right : Extent c.length s.next.Q c.dst
  narrow : c.src.place.w = 1 ∨ c.dst.place.w = 1
  positive : 0 < c.length
  wired : Ports s c

theorem Ordinary.disjoint (u : Ordinary s c) (eq : c.src.start = c.dst.start)
    (go : c.direct = true) : c.src.place.w = 1 ∧ c.dst.place.w = 1 := by
  have lo : 0 < c.out := Nat.div_pos (Nat.le_of_dvd u.positive u.left.divides) u.left.pos
  have hi : 0 < c.into := Nat.div_pos (Nat.le_of_dvd u.positive u.right.divides) u.right.pos
  have a : c.disjoint = false := decide_eq_false (by omega)
  simpa [Copy.direct,a] using go

theorem targetOff {o : Orders} {l : Leg} {r : Ten.Input Courier} (a : Allocated s L)
    (g : quietPort o L) (away : l.route.finish r.center.who.addr.toNat = false) :
    quietPort (l.route.remember (l.step s.next r o).2) L := by
  apply quietPort.act _ (quietPort.inner a _).2
  unfold Leg.step
  dsimp only
  split_ifs
  · exact g
  · exact g.act (quietPort.inner a _).1 _
  · rw [Copy.aligned,away];exact g
  unfold Copy.receive
  split
  · exact g.dispatch a _ _ _
  simp only [away,Bool.not_false,Bool.true_or,↓reduceIte]
  exact g.dispatch a _ _ _

def offsite (c : Copy) (i : ℤ) (L : Place) :=
  L ≠ c.dst.place ∨ c.finish i.toNat = false


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

variable (a : inside s.next i) (g : Allocated s L) (z : k < L.w)
include a g z

theorem leftAlone {l : Leg} (r : Day v y n l)
    (b : Allocated s l.route.dst.place) (off : offsite l.route i L) :
    word v d x i (n+1) L k = word v d x i n L k := by
  rcases off with w|w
  · exact fixedCopy h reads md dry room a r g z b w
  apply fixedNow h reads md dry room a r.now (r.task i a) g z
  rw [jobEnd a r]
  apply targetOff g (pureSend _ _ g)
  have q := face_now (root:=root) h a r.now (last s.next i n).1
  change l.route.finish (d.oldInput v x (atEnd s.next i n) i).center.head.addr.toNat = false
  rw [q.2.1,w]

theorem rests (sweep : Schedule v y n N c)
    (b : Allocated s c.dst.place) (off : offsite c i L) (lim : t ≤ N+1) :
    word v d x i (n+t) L k = word v d x i n L k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc,leftAlone h reads md dry room a g z (sweep t (by omega)) b off]
    exact ih (by omega)

omit a g z in
theorem legEnd (sweep : Schedule v y n N c) (track : Ordinary s c) (go : c.direct = true)
    (time : 3*s.next.Q+1 ≤ N) (u : k < c.length) :
    atSlice v d x (n+N+1) c.dst k = atSlice v d x n c.src k := by
  by_cases eq : c.src.start = c.dst.start
  · obtain ⟨f,q⟩ := track.disjoint eq go
    exact alignedEnd h reads md dry room sweep track.wired track.right eq f q (by omega) u
  have route : Direct s.next.Q c := by
    refine ⟨track.left,track.right,track.narrow,?_,eq,track.positive⟩
    simp [Copy.direct] at go
    rcases go with b|⟨b,k⟩
    · exact Or.inl b
    exact Or.inr (b.trans k.symm)
  exact exactWord h reads md dry room sweep route track.wired time k u

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

