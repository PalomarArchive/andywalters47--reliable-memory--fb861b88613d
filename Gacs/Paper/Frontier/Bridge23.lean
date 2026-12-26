module

public import Gacs.Paper.Frontier.Sample23
public import Gacs.Paper.Frontier.Bent23
public import Gacs.Paper.Frontier.Pair23
public import Gacs.Paper.Frontier.WorkBandHue

/-! CLAUDE_1, 24 December 2026. §18. **The route between two neighbouring colonies at any distance.** The colony at `y` lies on side `k` of the colony at
`o`, with room for `c` cells and less than one more between them. If those `c` cells are one arm, of either colony, the two colonies and the arm are a
route, and a sample at the colony `y` holds what the same place of the colony `o` showed. With `c = 0` nothing is asked about the gap.
The arm has the color of its colony. The mark says whether the two colonies touch and have one color. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Sample23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Rack23 Rail23 Local23 Road23
set_option maxRecDepth 4600
set_option maxHeartbeats 800000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

/-- The line from the colony at `o` over `c` cells. With `mine` the cells between belong to the landing colony. -/
def span (s : Level) (k mine : Bool) (o : ℤ) (c gap : ℕ) : Way where
  n := 2*s.Q+c
  k := k
  active := true
  seam := if mine then s.Q else s.Q+c
  touch := decide (c = 0 ∧ gap = 0)
  site := fun i => (if k then o else o+((s.Q:ℤ)-1)*(s.B:ℤ)) + dir k * ((i:ℤ) * (s.B:ℤ) + (if i < (if mine then s.Q else s.Q+c) then 0 else (gap:ℤ)))

/-- The same line with another mark at the seam. -/
def joint (w : Way) (b : Bool) : Way := {w with touch := b}

/-- Where the line lands. -/
def shore (s : Level) (k : Bool) (o : ℤ) (c gap : ℕ) : ℤ := o + dir k * (((s.Q:ℤ)+c) * (s.B:ℤ) + gap)

variable {j} {k mine : Bool} {o : ℤ} {c gap : ℕ} {L H : Time}

theorem span_loc (s : Level) (i : ℕ) :
    (span s k mine o c gap).loc s i = if i < (if mine then s.Q else s.Q+c) then (i:ℤ) else (i:ℤ)-(s.Q+c) := by
  change (if i < (if mine then s.Q else s.Q+c) then (i:ℤ) else (i:ℤ)-(((2*s.Q+c : ℕ):ℤ)-s.Q)) = _
  refine if_congr Iff.rfl rfl ?_
  push_cast; ring

theorem span_site {i : ℕ} (on : i < 2*j.s.Q+c) (out : i < j.s.Q ∨ j.s.Q+c ≤ i) :
    (span j.s k mine o c gap).site i =
      if i < j.s.Q then point j o (if k then i else j.s.Q-1-i)
      else point j (shore j.s k o c gap) (if k then i-(j.s.Q+c) else 2*j.s.Q+c-1-i) := by
  have se : (i < if mine then j.s.Q else j.s.Q+c) ↔ i < j.s.Q := by
    cases mine <;> simp only [ite_true,ite_false,Bool.false_eq_true]
    omega
  unfold span shore point Nineteen.place dir
  dsimp only
  by_cases h : i < j.s.Q
  · rw [ite_eq_left (se.mpr h),ite_eq_left h]
    cases k <;> simp only [ite_true,ite_false,Bool.false_eq_true]
    · rw [show ((j.s.Q-1-i : ℕ):ℤ) = (j.s.Q:ℤ)-1-i by omega]; ring
    · ring
  rw [ite_eq_right (fun z => h (se.mp z)),ite_eq_right h]
  cases k <;> simp only [ite_true,ite_false,Bool.false_eq_true]
  · rw [show ((2*j.s.Q+c-1-i : ℕ):ℤ) = 2*(j.s.Q:ℤ)+c-1-i by omega]; ring
  · rw [show ((i-(j.s.Q+c) : ℕ):ℤ) = (i:ℤ)-(j.s.Q+c) by omega]; ring

/-- **One arm fills the gap** throughout: `c` occupied cells that are not members, young, with the addresses of one arm of the colony it belongs to and
its color. -/
structure Arm (j : Stage a.design δ) (k mine : Bool) (o : ℤ) (c gap : ℕ) (L H : Time) : Prop where
  live : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H, (j.A.F (j.h ((span j.s k mine o c gap).site i) t)).kind.live
  young : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H, ageAt j ((span j.s k mine o c gap).site i) t < j.s.process
  address : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H,
    ((j.cell (j.h ((span j.s k mine o c gap).site i) t)).2.core.val.addr.val:ℤ) = Mail.place j.s k (if mine then (i:ℤ)-(j.s.Q+c) else i)
  other : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H, (j.cell (j.h ((span j.s k mine o c gap).site i) t)).2.kind ≠ .member
  ink : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H,
    (j.A.F (j.h ((span j.s k mine o c gap).site i) t)).color = rowHue j (if mine then shore j.s k o c gap else o) t

/-- With no room there is nothing to fill. -/
theorem Arm.empty : Arm a j k mine o 0 gap L H := by constructor <;> (intro i x y; omega)

variable {a}

theorem row_hue {i : ℕ} {t : Time} (row : Nineteen.cohort j.r j.h o t) (on : i < j.s.Q) :
    (j.A.F (j.h (point j o i) t)).color = rowHue j o t :=
  (same_color row.1.1 on).trans (same_color row.1.1 (ink_on a j)).symm

/-- Every cell of the line has the color of the colony on its side of the seam. -/
theorem Arm.tint (r : Arm a j k mine o c gap L H)
    (send : ∀ t ∈ Set.Icc L H, Nineteen.cohort j.r j.h o t)
    (land : ∀ t ∈ Set.Icc L H, Nineteen.cohort j.r j.h (shore j.s k o c gap) t) {i : ℕ} (on : i < 2*j.s.Q+c) {t : Time} (dt : t ∈ Set.Icc L H) :
    (j.A.F (j.h ((span j.s k mine o c gap).site i) t)).color =
      rowHue j (if i < (if mine then j.s.Q else j.s.Q+c) then o else shore j.s k o c gap) t := by
  by_cases out : i < j.s.Q ∨ j.s.Q+c ≤ i
  · rw [span_site a on out]
    by_cases h : i < j.s.Q
    · rw [ite_eq_left h,ite_eq_left (show i < if mine then j.s.Q else j.s.Q+c by split <;> omega)]
      exact row_hue (send t dt) (by split <;> omega)
    · rw [ite_eq_right h,ite_eq_right (show ¬i < if mine then j.s.Q else j.s.Q+c by split <;> omega)]
      exact row_hue (land t dt) (by split <;> omega)
  · rw [r.ink i (by omega) (by omega) t dt]
    cases mine
    · simp only [Bool.false_eq_true,ite_false]
      rw [ite_eq_left (show i < j.s.Q+c by omega)]
    · simp only [ite_true]
      rw [ite_eq_right (show ¬i < j.s.Q by omega)]

theorem Arm.route (r : Arm a j k mine o c gap L H) (small : gap < j.s.B) (cQ : c < j.s.Q)
    (send : ∀ t ∈ Set.Icc L H, Nineteen.cohort j.r j.h o t)
    (land : ∀ t ∈ Set.Icc L H, Nineteen.cohort j.r j.h (shore j.s k o c gap) t)
    (tests : ∀ i < 2*j.s.Q+c, ∀ t ∈ Set.Icc L H, guard j.M j.h ((span j.s k mine o c gap).site i) t true)
    (young : ∀ i < j.s.Q, ∀ t ∈ Set.Icc L H, ageAt j (point j o i) t < j.s.process ∧ ageAt j (point j (shore j.s k o c gap) i) t < j.s.process)
    (some : L ≤ H) {b : Bool}
    (seam : ∀ t ∈ Set.Icc L H, b = decide ((c = 0 ∧ gap = 0) ∧ rowHue j o t = rowHue j (shore j.s k o c gap) t)) :
    Route a j (joint (span j.s k mine o c gap) b) L H := by
  have q : 0 < j.s.Q := by have := (stages j.s).1; omega
  have ends : ∀ i < 2*j.s.Q+c, (i < j.s.Q ∨ j.s.Q+c ≤ i) → ∀ t ∈ Set.Icc L H,
      (j.cell (j.h ((span j.s k mine o c gap).site i) t)).2.kind = .member ∧
      ((j.cell (j.h ((span j.s k mine o c gap).site i) t)).2.core.val.addr.val:ℤ) = Mail.place j.s k ((span j.s k mine o c gap).loc j.s i) ∧
      ageAt j ((span j.s k mine o c gap).site i) t < j.s.process := by
    intro i on out t dt
    have e := span_site (j:=j) (k:=k) (mine:=mine) (o:=o) (gap:=gap) a on out
    have lc : (span j.s k mine o c gap).loc j.s i = if i < j.s.Q then (i:ℤ) else (i:ℤ)-(j.s.Q+c) := by
      rw [span_loc]
      cases mine <;> simp only [ite_true,ite_false,Bool.false_eq_true]
      split_ifs <;> first | rfl | omega
    rw [lc]
    unfold Mail.place
    by_cases h : i < j.s.Q
    · simp only [h,↓reduceIte] at e ⊢
      have m : (if k then i else j.s.Q-1-i) < j.s.Q := by split <;> omega
      have p := placed a j (send t dt) m
      rw [e]
      refine ⟨p.1,?_,(young _ m t dt).1⟩
      rw [p.2]
      cases k <;> simp only [ite_true,ite_false,Bool.false_eq_true]
      omega
    · simp only [h,↓reduceIte] at e ⊢
      have m : (if k then i-(j.s.Q+c) else 2*j.s.Q+c-1-i) < j.s.Q := by split <;> omega
      have p := placed a j (land t dt) m
      rw [e]
      refine ⟨p.1,?_,(young _ m t dt).2⟩
      rw [p.2]
      cases k <;> simp only [ite_true,ite_false,Bool.false_eq_true]
      all_goals omega
  have mid (i : ℕ) (h : ¬(i < j.s.Q ∨ j.s.Q+c ≤ i)) : j.s.Q ≤ i ∧ i < j.s.Q+c := by omega
  refine bent a j (joint (span j.s k mine o c gap) b) (if k then o else o+((j.s.Q:ℤ)-1)*(j.s.B:ℤ)) gap small ?_ (fun h i e t dt => ?_) (fun i on ne t dt => ?_) (fun _ => rfl)
    (fun i on t dt => ?_) tests (fun i on t dt => ?_) (fun i on t dt => ?_) (fun i on t dt => ?_) (fun h => Bool.noConfusion h)
  · refine ⟨?_,?_,fun _ => ?_,fun _ h => ?_⟩
    · change j.s.Q ≤ 2*j.s.Q+c ∧ 2*j.s.Q+c ≤ 3*j.s.Q; omega
    · change if true = true then j.s.Q ≤ (if mine then j.s.Q else j.s.Q+c) ∧ (if mine then j.s.Q else j.s.Q+c) ≤ 2*j.s.Q+c-j.s.Q else _
      simp only [↓reduceIte]; split <;> omega
    · change (if mine then j.s.Q else j.s.Q+c) = _ ∨ (if mine then j.s.Q else j.s.Q+c) = 2*j.s.Q+c-j.s.Q
      cases mine
      · right; simp only [ite_false,Bool.false_eq_true]; omega
      · exact .inl rfl
    · change 2*j.s.Q+c = _
      have := (of_decide_eq_true ((seam L ⟨le_rfl,some⟩).symm.trans h)).1.1; omega
  · have : c = 0 := by change 2*j.s.Q+c = 2*j.s.Q at h; omega
    change i+1 = (if mine then j.s.Q else j.s.Q+c) at e
    refine (seam t dt).trans (decide_eq_decide.mpr ?_)
    change _ ↔ gap = 0 ∧ (j.A.F (j.h ((span j.s k mine o c gap).site i) t)).color =
      (j.A.F (j.h ((span j.s k mine o c gap).site (i+1)) t)).color
    have cap : (if mine then j.s.Q else j.s.Q+c) ≤ j.s.Q+c := by split <;> omega
    have up : i+1 < 2*j.s.Q+c := by rw [← e] at cap; omega
    rw [r.tint send land (Nat.lt_of_succ_lt up) dt,r.tint send land up dt,
      ite_eq_left (Nat.lt_of_lt_of_eq (Nat.lt_succ_self i) e),ite_eq_right (fun h => (Nat.lt_irrefl _ (h.trans_eq e.symm)))]
    exact and_congr_left fun _ => and_iff_right this
  · change i+1 < 2*j.s.Q+c at on
    change i+1 ≠ (if mine then j.s.Q else j.s.Q+c) at ne
    refine (r.tint send land (Nat.lt_of_succ_lt on) dt).trans (Eq.trans ?_ (r.tint send land on dt).symm)
    have side : (i < if mine then j.s.Q else j.s.Q+c) ↔ (i+1 < if mine then j.s.Q else j.s.Q+c) :=
      ⟨fun h => lt_of_le_of_ne h ne,Nat.lt_of_succ_lt⟩
    rw [if_congr side rfl rfl]
  · by_cases h : i < j.s.Q ∨ j.s.Q+c ≤ i
    · have e : (j.A.F (j.h ((span j.s k mine o c gap).site i) t)).kind = .member := (ends i on h t dt).1
      exact (by rw [e]; trivial : (j.A.F (j.h ((span j.s k mine o c gap).site i) t)).kind.live)
    exact r.live i (mid i h).1 (mid i h).2 t dt
  · by_cases h : i < j.s.Q ∨ j.s.Q+c ≤ i
    · exact (ends i on h t dt).2.2
    exact r.young i (mid i h).1 (mid i h).2 t dt
  · by_cases h : i < j.s.Q ∨ j.s.Q+c ≤ i
    · exact (ends i on h t dt).2.1
    refine (r.address i (mid i h).1 (mid i h).2 t dt).trans (congrArg (Mail.place j.s k) ?_)
    change _ = (span j.s k mine o c gap).loc j.s i
    have := mid i h
    rw [span_loc]
    cases mine <;> (simp only [ite_true,ite_false,Bool.false_eq_true]; split_ifs <;> first | rfl | omega)
  · change _ ↔ (true = true ∧ i < j.s.Q) ∨ 2*j.s.Q+c-j.s.Q ≤ i
    by_cases h : i < j.s.Q ∨ j.s.Q+c ≤ i
    · exact ⟨fun _ => by simp only [true_and]; omega,fun _ => (ends i on h t dt).1⟩
    have := mid i h
    refine ⟨fun z => (r.other i this.1 this.2 t dt z).elim,fun z => ?_⟩
    simp only [true_and] at z; omega

/-- **What a sample holds when the gap is filled.** The colony at `o` lets all its cells send throughout. Cell `m` of the colony on its side `k`
then holds what cell `m` of `o` showed at one date, and the mark says whether the two colonies touch and have one color. -/
theorem Arm.word (r : Arm a j k mine o c gap L H) (pos : 0 < Uniform.Live.margin j.s) (small : gap < j.s.B) (cQ : c < j.s.Q)
    (send : ∀ t ∈ Set.Icc L H, Nineteen.cohort j.r j.h o t)
    (ok : ∀ i < j.s.Q, ∀ t ∈ Set.Icc L H, safe j.s (some (ageAt j (point j o i) t)) = true)
    (land : ∀ t ∈ Set.Icc L H, Nineteen.cohort j.r j.h (shore j.s k o c gap) t)
    (tests : ∀ i < 2*j.s.Q+c, ∀ t ∈ Set.Icc L H, guard j.M j.h ((span j.s k mine o c gap).site i) t true)
    (young : ∀ i < j.s.Q, ∀ t ∈ Set.Icc L H, ageAt j (point j (shore j.s k o c gap) i) t < j.s.process)
    {m n : ℕ} {call : Time → Time → Prop} (hm : m < j.s.Q) (cell : Cell a j (point j (shore j.s k o c gap) m) n L H call)
    {l : Time} (dl : l ∈ Set.Icc L H) (after : n < ageAt j (point j (shore j.s k o c gap) m) l)
    (late : L+((3*j.s.Q : ℕ):Time)*(2*j.A.M.P.upper) ≤ l)
    (long : ∀ t ∈ Set.Icc L H, n+4096*j.s.Q ≤ ageAt j (point j (shore j.s k o c gap) m) t → l+((200*j.s.Q : ℕ):Time)*j.A.M.P.upper ≤ t) {b : Bool}
    (seam : ∀ t ∈ Set.Icc L H, b = decide ((c = 0 ∧ gap = 0) ∧ rowHue j o t = rowHue j (shore j.s k o c gap) t)) :
    ((store a j (point j (shore j.s k o c gap) m) H).latch.port (!k)).adj = b ∧ ∃ s ∈ Set.Icc L H, ∀ lane,
      (store a j (point j (shore j.s k o c gap) m) H).narrow (Slot.box (Slot.retrieved (!k)) lane) =
        (store a j (point j o m) s).narrow (Slot.box Slot.util lane) := by
  have q : 210 ≤ j.s.Q := (stages j.s).1
  have R := r.route small cQ send land tests (fun i on t dt => ⟨by
    have := of_decide_eq_true (ok i on t dt); omega,young i on t dt⟩) (dl.1.trans dl.2) seam
  have ix : Relay23.receiver (road a j (joint (span j.s k mine o c gap) b)) m = 2*j.s.Q+c-j.s.Q+(if k then m else j.s.Q-1-m) := rfl
  have at' : (span j.s k mine o c gap).site (Relay23.receiver (road a j (joint (span j.s k mine o c gap) b)) m) = point j (shore j.s k o c gap) m := by
    have on : (if k then m else j.s.Q-1-m) < j.s.Q := by split <;> omega
    rw [ix,span_site a (by omega) (.inr (by omega)),ite_eq_right (by omega)]
    congr 1; cases k <;> simp only [ite_true,ite_false,Bool.false_eq_true] at on ⊢ <;> omega
  have home : (span j.s k mine o c gap).site (if k then m else j.s.Q-1-m) = point j o m := by
    have on : (if k then m else j.s.Q-1-m) < j.s.Q := by split <;> omega
    rw [span_site a (by omega) (.inl on),ite_eq_left on]
    congr 1; cases k <;> simp only [ite_true,ite_false,Bool.false_eq_true]
    omega
  have tip : (span j.s k mine o c gap).site (j.s.Q-1) = point j o (if k then j.s.Q-1 else 0) := by
    rw [span_site a (by omega) (.inl (by omega)),ite_eq_left (by omega)]
    congr 1; cases k <;> simp only [ite_true,ite_false,Bool.false_eq_true]
    omega
  have W := cell.word R (by change 2*j.s.Q+c < 3*j.s.Q; omega) rfl (fun u du => by
    have here := ok (if k then j.s.Q-1 else 0) (by split <;> omega) u du
    rw [← tip] at here
    exact here) hm at' dl after (by
      refine le_trans ?_ late
      unfold Road23.reach
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
      rw [ix]
      exact_mod_cast (by split <;> omega : 2*j.s.Q+c-j.s.Q+(if k then m else j.s.Q-1-m)+2-j.s.Q ≤ 3*j.s.Q)) long
  obtain ⟨tag,s,ds,eq⟩ := W
  refine ⟨tag,s,ds,fun lane => (eq lane).trans ?_⟩
  change (store a j ((span j.s k mine o c gap).site (if k then m else j.s.Q-1-m)) s).narrow _ = _
  rw [home]

#print axioms Arm.route
#print axioms Arm.word
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Sample23
