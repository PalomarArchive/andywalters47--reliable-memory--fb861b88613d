module

public import Gacs.Paper.Uniform.LiveLocalBands

/-! §§18.5,19.3,19.8–11. Complete scheduled 60Q transfer.
The old low-band data and both Pl-redun segments arrive
at the same end time, even though they move in order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {q ℓ z j₀ j₁ j₂ : ℕ} {back : Bool}

variable {L : Place} {k : ℕ}

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

variable (g : Fits s.next q ℓ z)
    (run : Interval v y n (60*s.next.Q) (fun t => spread s.next q ℓ z t back))
include g run

theorem untouched (a : inside s.next i) (ok : Allocated s L) (b : k < L.w)
    (free : L ≠ buffer) (r : j₀ ≤ j₁) (u : j₁ ≤ 3)
    (off : ∀ f, j₀ ≤ f → f < j₁ → offsite (partCopy s.next q ℓ z f back) i L) :
    word v d x i (n+j₁*(20*s.next.Q)) L k =
      word v d x i (n+j₀*(20*s.next.Q)) L k := by
  induction j₁,r using Nat.le_induction with
  | base => rfl
  | succ j e ih =>
    have f : j < 3 := u
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine (apart h reads md dry room (window g run f) (ready g j back)
      a ok b free (off j e (by omega))).trans ?_
    exact ih (by omega) (fun t q z => off t q (by omega))

set_option maxHeartbeats 550000 in
theorem transferred (e : j₀ < 3) :
    Delivers v d x n (n+60*s.next.Q) (partCopy s.next q ℓ z j₀ back) := by
  let C := partCopy s.next q ℓ z j₀ back
  have f : Ready s C := ready g j₀ back
  intro k small
  have col (l : Location) (sz : Extent C.length s.next.Q l) : inside s.next (raw l k) :=
    ⟨by omega,Int.ofNat_lt.mpr ((sz.bounds small).2.trans_le sz.fits)⟩
  have pre := untouched h reads md dry room g run (col _ f.left) f.wired.source
    (Nat.mod_lt k f.left.pos) f.srcFree (Nat.zero_le j₀) e.le
    (fun j _ _ => Or.inl (different g j₀ j back))
  have post := untouched h reads md dry room g run (col _ f.right) f.wired.sink
    (Nat.mod_lt k f.right.pos) f.dstFree (show j₀+1 ≤ 3 from e) le_rfl
    (fun j p u => other s.next q ℓ z back e u (by omega) small)
  rw [Nat.zero_mul,Nat.add_zero] at pre
  rw [show 3*(20*s.next.Q)=60*s.next.Q by omega,
    show n+(j₀+1)*(20*s.next.Q) = n+j₀*(20*s.next.Q)+20*s.next.Q by
      rw [Nat.succ_mul j₀,← Nat.add_assoc]] at post
  change atSlice v d x (n+60*s.next.Q) C.dst k = atSlice v d x n C.src k
  have out : atSlice v d x (n+60*s.next.Q) C.dst k =
      atSlice v d x (n+j₀*(20*s.next.Q)+20*s.next.Q) C.dst k := post
  have src : atSlice v d x (n+j₀*(20*s.next.Q)) C.src k = atSlice v d x n C.src k := pre
  exact out.trans ((copied h reads md dry room (window g run e) f k small).trans src)

theorem preserved (a : inside s.next i) (ok : Allocated s L) (b : k < L.w)
    (free : L ≠ buffer) (off : ∀ j, j < 3 → offsite (partCopy s.next q ℓ z j back) i L) :
    word v d x i (n+60*s.next.Q) L k = word v d x i n L k := by
  have t := untouched h reads md dry room g run a ok b free (Nat.zero_le 3) le_rfl
    (fun j _ w => off j w)
  rw [Nat.zero_mul,Nat.add_zero,show 3*(20*s.next.Q)=60*s.next.Q by omega] at t
  exact t

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

