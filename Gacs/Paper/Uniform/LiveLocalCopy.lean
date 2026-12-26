module

public import Gacs.Paper.Uniform.LiveLocalVia

/-! §18.5. Actual Copy.run completion, for direct, aligned
and two-leg calls. This theorem uses only scheduled jobs and
address/track bounds. Neither handoffs nor delivered values are
assumed. Local clearance of the temporary is charged in each leg. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {L : Place} {k : ℕ}

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

variable (run : Interval v y n (20*s.next.Q) (c.run s.next)) (g : Ready s c)
include run g

theorem copied : Delivers v d x n (n+20*s.next.Q) c := by
  obtain ⟨u,w⟩ := halves run
  rw [show n+20*s.next.Q=n+10*s.next.Q+10*s.next.Q by omega]
  cases b : c.direct with
  | false =>
    obtain ⟨u₁,w₁⟩ := route c b s.next.Q
    rw [u₁] at u
    rw [w₁] at w
    obtain ⟨u₂,w₂⟩ := parts g
    obtain ⟨u₃,w₃⟩ := directParts g
    have a := tenQ h reads md dry room u u₂ u₃
    have b := tenQ h reads md dry room w w₂ w₃
    exact fun k z => (b k z).trans (a k z)
  | true =>
    simp only [Copy.route,b,↓reduceIte,Bool.false_eq_true] at u w
    have a := tenQ h reads md dry room u g.toOrdinary b
    intro k z
    have ok : inside s.next (raw c.dst k) :=
      ⟨by omega,Int.ofNat_lt.mpr ((g.right.bounds z).2.trans_le g.right.fits)⟩
    exact (idle h reads md dry room w ok g.wired.sink (Nat.mod_lt k g.right.pos)).trans (a k z)

theorem apart (a : inside s.next i) (ok : Allocated s L) (z : k < L.w)
    (free : L ≠ buffer) (off : offsite c i L) :
    word v d x i (n+20*s.next.Q) L k = word v d x i n L k := by
  obtain ⟨u,w⟩ := halves run
  rw [show n+20*s.next.Q=n+10*s.next.Q+10*s.next.Q by omega]
  cases b : c.direct with
  | false =>
    obtain ⟨u₁,w₁⟩ := route c b s.next.Q
    rw [u₁] at u
    rw [w₁] at w
    have p := tenRest h reads md dry room u (fitsBuffer s) (Or.inl free) a ok z
    have q := tenRest h reads md dry room w g.wired.sink off a ok z
    exact q.trans p
  | true =>
    simp only [Copy.route,b,↓reduceIte,Bool.false_eq_true] at u w
    exact (idle h reads md dry room w a ok z).trans
      (tenRest h reads md dry room u g.wired.sink off a ok z)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

