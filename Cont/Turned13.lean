module

public import Cont.Turned11

/-! **The hypotheses `Row` and `Low` on a clean strip.**

`Clean.aged`: every member of the row is at most at age Q + 16 * 10^9, if the strip ends at most 2 * 10^12 upper dwells after
the first date at which all positions are members (`span`). While an arm cell is left, a member beside an arm cell is at age 0
and the layering bounds the others by Q; afterwards `Row.slow` bounds the rise.
`Clean.row_low`: `Row` and `Low` from the candidate rule `Order`, one color at one date, `Cold`, `Hush` and `span`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k l : ℤ} {a N M n m i q e : ℕ} {t u w : Time} {D : Bool}

theorem Cold.first (Cd : Cold j z a N D) (MN : M ≤ N) : Cold j z a M D := fun i n x => Cd i n ⟨x.1,x.2.1.trans MN,x.2.2⟩

/-- **The ages of the members of the row are bounded.** -/
theorem Clean.aged (C : Clean j z a N) (R : Row j z a N D) (Cd : Cold j z a N D) (Qt : Hush j z a N D)
    (Lw : Low j z a N D) {s : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (span : ∀ q, q ≤ N → (∀ i, i < j.s.Q → tMem j z a N D i q) → N ≤ q+2000000000000*highN j.s)
    (nN : n ≤ N) (h : tMem j z a N D i n) : tAge j z a D i n ≤ j.s.Q+16000000000 := by
  have F := C.layered R Cd Qt Lw sH fill link
  have T := Clean.turn R (C.sight Cd) Qt
  have full : ∀ k, k < j.s.Q → ∀ m ≤ N, tArm j z a N D k m ∨ tMem j z a N D k m := fun k kQ m mN => (F m mN).1 k kQ
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have sn : s+15*highN j.s < n := by
    by_contra c
    exact Row.one (fill i h.1 n (by omega)) h
  have Z : ∀ r, s+15*highN j.s < r → r ≤ N → ∀ i, i+1 < j.s.Q → tArm j z a N D i r → tMem j z a N D (i+1) r →
      tAge j z a D (i+1) r = 0 := by
    intro r sr rN i iQ x y
    rcases full (i+1) iQ (r-3*highN j.s) (by omega) with w|w
    · exact R.young4 (C.sight Cd) C.rowsites (by omega) (Nat.sub_le _ _) (by omega) rN
        (fun q _ qr => full (i+1) iQ q (by omega)) w y
    · have x1 := (T.since (full i (by omega)) (Nat.sub_le r (3*highN j.s)) rN x).1
      have J := ((F (r-3*highN j.s) (by omega)).2 (by omega) i iQ).1
      have := T.brief iQ (by omega) (by omega : r-3*highN j.s+3*highN j.s ≤ N) full J x1 w
      rw [Nat.sub_add_cancel (by omega)] at this
      exact (Row.one x this).elim
  have step : ∀ r, s ≤ r → r ≤ N → ∀ i, i+1 < j.s.Q → tMem j z a N D i r → tMem j z a N D (i+1) r →
      tAge j z a D (i+1) r ≤ tAge j z a D i r+1 ∧ tAge j z a D i r ≤ tAge j z a D (i+1) r+1 := by
    intro r sr rN i iQ x y
    have L := ((F r rN).2 sr i iQ).2 x y
    by_cases ld : tLead j D i
    · have := L.1 ld; omega
    · have := L.2 ld; omega
  have up : ∀ r i, i+r+1 < j.s.Q → tArm j z a N D (i+r+1) n → tMem j z a N D i n → tAge j z a D i n ≤ r := by
    intro r
    induction r with
    | zero =>
      intro i iQ x y
      have := ((F n nN).2 (by omega) i iQ).1.2.1 y x
      omega
    | succ r ih =>
      intro i iQ x y
      rcases full (i+1) (by omega) n nN with w|w
      · have := ((F n nN).2 (by omega) i (by omega)).1.2.1 y w
        omega
      · have := ih (i+1) (by omega) (by rwa [show i+1+r+1 = i+(r+1)+1 by omega]) w
        have := step n (by omega) nN i (by omega) y w
        omega
  have down : ∀ r i, i+r+1 < j.s.Q → tArm j z a N D i n → tMem j z a N D (i+r+1) n → tAge j z a D (i+r+1) n ≤ r := by
    intro r
    induction r with
    | zero =>
      intro i iQ x y
      have : tAge j z a D (i+0+1) n = 0 := Z n sn nN i iQ x y
      omega
    | succ r ih =>
      intro i iQ x y
      rcases full (i+r+1) (by omega) n nN with w|w
      · have : tAge j z a D (i+r+1+1) n = 0 := Z n sn nN (i+r+1) (by omega) w y
        have e : i+(r+1)+1 = i+r+1+1 := rfl
        rw [e]
        omega
      · have := ih i (by omega) x w
        have := step n (by omega) nN (i+r+1) (by omega) w y
        have e : i+(r+1)+1 = i+r+1+1 := rfl
        rw [e]
        omega
  by_cases ex : ∃ p, p < j.s.Q ∧ tArm j z a N D p n
  · obtain ⟨p,pQ,x⟩ := ex
    rcases Nat.lt_trichotomy i p with lt|eq|gt
    · obtain ⟨r,rfl⟩ : ∃ r, p = i+r+1 := ⟨p-i-1,by omega⟩
      have := up r i pQ x h
      omega
    · subst eq
      exact (Row.one x h).elim
    · obtain ⟨r,rfl⟩ : ∃ r, i = p+r+1 := ⟨i-p-1,by omega⟩
      have := down r p h.1 x h
      have := h.1
      omega
  have alln : ∀ k, k < j.s.Q → tMem j z a N D k n := fun k kQ =>
    (full k kQ n nN).resolve_left fun x => ex ⟨k,kQ,x⟩
  have exP : ∃ r, ∀ k, k < j.s.Q → tMem j z a N D k r := ⟨n,alln⟩
  have first := Nat.find_spec exP
  have least := fun m (lt : m < Nat.find exP) => Nat.find_min exP lt
  have le := Nat.find_min' exP alln
  generalize Nat.find exP = q1 at first least le
  have Q2 := two_le j
  have q1s : s+15*highN j.s < q1 := by
    by_contra c
    exact Row.one (fill 0 (by omega) q1 (by omega)) (first 0 (by omega))
  obtain ⟨q,rfl⟩ : ∃ q, q1 = q+1 := ⟨q1-1,by omega⟩
  have arm : ∃ i₀, i₀ < j.s.Q ∧ tArm j z a N D i₀ q := by
    by_contra no
    exact least q (by omega) fun k kQ => (full k kQ q (by omega)).resolve_left fun x => no ⟨k,kQ,x⟩
  obtain ⟨i₀,i₀Q,x⟩ := arm
  have z0 := (R.wait (by omega) (by omega) x (first i₀ i₀Q)).2.1
  have lip : ∀ r i, i+r < j.s.Q → tAge j z a D (i+r) (q+1) ≤ tAge j z a D i (q+1)+r ∧
      tAge j z a D i (q+1) ≤ tAge j z a D (i+r) (q+1)+r := by
    intro r
    induction r with
    | zero => exact fun i _ => ⟨le_rfl,le_rfl⟩
    | succ r ih =>
      intro i h
      have h1 := ih i (by omega)
      have h2 := step (q+1) (by omega) (by omega) (i+r) (by omega) (first _ (by omega)) (first _ (by omega))
      rw [← Nat.add_assoc]
      omega
  have start : tAge j z a D i (q+1) ≤ j.s.Q := by
    have iQ := h.1
    rcases le_total i i₀ with c|c
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le c
      have := (lip r i i₀Q).2
      omega
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le c
      have := (lip r i₀ iQ).1
      omega
  have memr : ∀ r, q+1 ≤ r → r ≤ n → tMem j z a N D i r := fun r x y =>
    T.settled (full i h.1) (by omega) x (first i h.1)
  obtain ⟨K,le',far⟩ := R.slow (C.sight Cd) C.rowsites le nN memr
    (fun r x y => by have := Lw i r (memr r x y); omega)
  have sp := span (q+1) (by omega) first
  have small : K ≤ 2100000000000 := by
    by_contra big
    have := Nat.mul_le_mul_right (lowN j.s) (show 2100000000001 ≤ K by omega)
    have := ratio j.s
    have := low_pos j.s
    omega
  omega

end
end Gacs.Paper.SteadyBirth
