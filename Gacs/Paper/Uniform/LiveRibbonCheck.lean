module

public import Gacs.Paper.Uniform.LiveRibbonLayout
public import Gacs.Paper.Uniform.LiveCodecPayload

/-! §§19.7–11. One pass, including the entire time allowed
for neighboring arguments, leaves every old argument in
place and writes a fresh middle or home-window check. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}

abbrev bench (p : Plan) (s : Level) := visitAt p s 0

def sideBand (r : ℕ) (u : Bool) (s : Level) (p : Plan) : TableAt :=
  fun i => (visitAt p s i).slice u r

theorem encodeSlice (w : Visit) (u : Bool) (j t : ℕ) :
    w.slice u j (writeAt w u+t) =
      w.payload false (.bank (scratch u) (firstSlot w.s u))
        (.bank (Slot.check j) (firstSlot w.s u)) t := by
  cases u <;> simp only [Visit.slice,writeAt,scratch,firstSlot,Bool.false_eq_true,
      ite_false,ite_true,whole,Nat.add_assoc,Nat.add_sub_cancel_left,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
  split
  · omega
  rfl

theorem decodingScan (w : Visit) (u : Bool) (r : ℕ) (b : t < 2*w.code) (cd : Writing p s) :
    Simple p (w.slice u r (scan w u+t)) := by
  cases u <;> simp only [Visit.slice,scan,Nat.add_assoc,Nat.add_sub_cancel_left,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Bool.false_eq_true,ite_false,
      ite_true,Nat.zero_add,b,show 2*w.code+t < 6*w.code by omega] <;>
    unfold Visit.payload <;> exact decode cd rfl _ _

variable {r : ℕ} {y : Wave.Triple s}
    (pass : SpanAt v y n ((bench p s).runSlice u) (sideBand r u s p)) (bound : r < 3)

include pass bound

theorem instant (t : ℕ) (b : t < (bench p s).runSlice u) :
    Series v y (n+t) 1 (sliceOp (bench p s) u r t) := by
  apply pass.segment t 1 b
  intro i j z
  have e : j = 0 := by omega
  subst j
  exact literalOp (visitAt p s i) u bound t

theorem middle :
    Series v y (n+scan (bench p s) u) (2*(bench p s).code)
      (modify (scratch u) (copyAct (firstTarget u))) := by
  apply pass.segment _ _ (by rw [total];have := scanned (bench p s) u;omega)
  intro i t b
  rw [← stageScan (bench p s) u r b]
  exact literalOp (visitAt p s i) u bound _

theorem submit :
    Series v y (n+writeAt (bench p s) u) (2*(bench p s).code)
      (modify (Slot.check r) (copyAct (scratch u))) := by
  apply pass.segment _ _ (total _ _).ge
  intro i t _
  rw [← stageWrite (bench p s) u r t]
  exact literalOp (visitAt p s i) u bound _

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem protectedRange (l : n₀ ≤ n₁) (a : n₁ ≤ (bench p s).runSlice u)
    (free : ∀ t, n₀ ≤ t → t < n₁ → ∀ k, k < 29 → ok k →
      sliceOp (bench p s) u r t k = .keep) :
    HeldOn v d x (n+n₀) (n+n₁) ok := by
  induction n₁,l using Nat.le_induction with
  | base => exact HeldOn.same _ _ _ _ _
  | succ t e ih =>
    exact (ih (by omega) (fun j a b => free j a (by omega))).next
      (rails h reads md cd room (instant pass bound t a) (free t e (by omega)))

theorem leaves (a : t ≤ (bench p s).runSlice u) :
    HeldOn v d x n (n+t) (away r) :=
  protectedRange pass bound h reads md cd room (Nat.zero_le _) a
    (fun _ _ _ _ _ e => skip _ _ _ _ _ e)

theorem checked :
    tray v d x (n+(bench p s).runSlice u) (Slot.check r) (firstSlot s.next u) =
      tray v d x n (firstTarget u) (firstSlot s.next u) := by
  let w := bench p s
  have off : enough s.next (firstSlot s.next u) := (firstFits s.next u).endAt
  have pos : 0 < 2*w.code := by have := lengthCode w;omega
  have a : scratch u < 29 := by cases u <;> decide
  have b : firstTarget u < 29 := by cases u <;> decide
  have q : Slot.check r < 30 := by unfold Slot.check;omega
  have e : firstTarget u ≠ scratch u := by cases u <;> decide
  have f : scratch u ≠ Slot.check r := by
    unfold scratch Slot.plUpdate Slot.decoded Slot.check;split <;> omega
  have read := recode h reads md cd room (middle pass bound) pos
    (a.trans (by decide)) (b.trans (by decide)) off (ite_eq_left rfl) (ite_eq_right e)
    (immediate (off:=scan w u) pass (by
      change scan w u+2*w.code ≤ w.runSlice u
      rw [total];have := scanned w u;omega) pos
      (fun i _ b => decodingScan (visitAt p s i) u r b cd))
  have write := eitherPayload (src:=scratch u) (dst:=Slot.check r) (A:=firstSlot s.next u)
    h reads md room pass (total w u).ge (fun i t _ => encodeSlice (visitAt p s i) u r t)
    (by unfold firstSlot;split <;> omega) (a.trans (by decide)) q f cd off pos
  have after : writeAt w u ≤ w.runSlice u := (total w u) ▸ (Nat.le_add_right _ _)
  have mid := protectedRange (ok:=fun j => j = scratch u) pass bound h reads md cd room
    (scanned w u) after (by
      intro t a b k _ eq
      rw [eq];exact retained _ _ _ _ a b)
  have pre := leaves pass bound h reads md cd room
    (show scan w u ≤ w.runSlice u by have := scanned w u;omega)
  have safe : away r (firstTarget u) := by
    unfold away firstTarget Slot.toUpdate Slot.refresh Slot.check Slot.plUpdate Slot.decoded
    split <;> omega
  have jump := mid.lanes _ a rfl _ off
  rw [← Nat.add_assoc] at jump
  rw [total,← Nat.add_assoc]
  exact write.trans (jump.trans (read.trans (pre.lanes _ b safe _ off)))

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
