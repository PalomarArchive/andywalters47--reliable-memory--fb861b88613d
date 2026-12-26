module

public import Gacs.Paper.Uniform.LiveReturnPrefix

/-! §19.11. The home candidate is copied after the guard and
overlay, and is not overwritten by the remaining preparation. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {g : TableAt} {ok : ℕ → Prop} {q : Task} {L : Place} {f : ℕ → Act}
    {r r₀ r₁ n₀ n₁ n₂ : ℕ} {y : Wave.Triple s}

theorem Excludes.limit {e : ℕ → Prop} (skip : Excludes s q ok)
    (sub : ∀ k, k < 29 → e k → ok k) : Excludes s q e := by
  intro o l r w i b
  have f := skip o l r w i b
  exact ⟨f.1,fun k a g => f.2 k a (sub k a g)⟩

def sweep (v : Literal p m) (y : Wave.Triple s) (r : ℕ) : TableAt :=
  fun i => (visitAt p s i).pass (targetOrder v y) r

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (run : SpanAt v y n (beforePost (bench p s)) (sweep v y r))
include run

theorem keepInputs :
    HeldOn v d x n (n+beforePost (bench p s)) retained := by
  apply safeOn h reads md cd room run
  intro i t b
  exact (starts (visitAt p s i) (targetOrder v y) r s b).limit (fun _ _ e => .inl e)

theorem centerAt (e : Repair.enough s.next z) :
    tray v d x (n+beforePost (bench p s)) (Slot.arg 1) z =
      tray v d x n Slot.util z := by
  let u := bench p s
  let a := startArgs u + u.code
  let b := startArgs u + 2*u.code
  have bc : beforePost (bench p s) = b + 2*u.code := by
    change startArgs u + 4*u.code = _
    unfold b;omega
  have ba : b = a+u.code := by unfold b a;omega
  have endAt : a+u.code ≤ beforePost (bench p s) := by omega
  have stay : HeldOn v d x n (n+a) retained := by
    apply safeOn h reads md cd room (run.start a _ (by omega)
      (fun _ _ _ => rfl))
    intro i t w
    exact (starts (visitAt p s i) (targetOrder v y) r s (show t < beforePost (bench p s) by omega)).limit
      (fun _ _ y => .inl y)
  have copy := run.segment a u.code endAt (Repair.modify (Slot.arg 1) (copyAct Slot.util))
    (by intro i t g; unfold sweep;erw [taken (visitAt p s i) _ _ g];exact Recover.direct _ _ _ _ _ (by decide))
  have into := recode h reads md cd room copy (lengthCode u) (k:=Slot.arg 1) (by decide)
    (a:=Slot.util) (by decide) e rfl rfl (immediate (off:=a) run endAt (lengthCode u) (by
      intro i t g;unfold sweep;erw [taken (visitAt p s i) _ _ g];exact Repair.decode cd rfl _ _))
  have tail : HeldOn v d x (n+b) (n+b+2*u.code) (fun k => k = Slot.arg 1) := by
    apply safeOn h reads md cd room (run.piece b _ (fun i t => sweep v y r i (b+t))
      bc.ge (fun _ _ _ => rfl))
    intro i t w
    exact (starts (visitAt p s i) (targetOrder v y) r s (show b+t < beforePost (bench p s) by omega)).limit
      (fun _ _ y => .inr ⟨y,Nat.le_add_right b t⟩)
  rw [bc,← Nat.add_assoc,tail.lanes _ (by decide) rfl z e,
    ba,← Nat.add_assoc,into]
  exact stay.lanes _ (by decide) (.inl rfl) z e


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
