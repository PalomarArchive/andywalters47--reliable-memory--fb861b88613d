module

public import Gacs.Paper.Uniform.LiveLocalLatch

/-! §18.5. End-to-end receipt and retention, indexed by the
real physical source position. Applies to an arbitrary clean
scheduled moving leg with disjoint initial/final tracks. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {N : ℕ} {r : ℕ → ℤ → Letter}

def receivedWord (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (c : Copy) (u : ℕ) :=
  word v d x (mark c u).target n c.dst.place (c.targetIndex (mark c u))

theorem encodeIndex (h : Direct Q c) (u : ℕ) :
    ((mark c u).target - c.dst.start)*c.dst.place.w + c.targetIndex (mark c u) = piece c u := by
  rw [(numbers h u).2]
  simp [mark,raw,Nat.div_add_mod']

theorem reachesOnly (h : Direct Q c) (g : d₀ < c.length) (b : d₁ < c.length) :
    latchAt c (mark c d₀).target (some (mark c d₁)) = some (c.targetIndex (mark c d₀)) ↔
      d₀ = d₁ := by
  constructor
  · intro matchAt
    simp only [latchAt,Int.toNat_natCast,(targetRange h g).1,Bool.not_true,Bool.false_or,
      bne_iff_ne] at matchAt
    split at matchAt
    · contradiction
    next e =>
      have q := encodeIndex h d₁
      rw [not_not.mp e,Option.some.inj matchAt,encodeIndex h d₀] at q
      rw [← piece_swap g,q,piece_swap b]
  rintro rfl
  simp [latchAt,(targetRange h g).1]


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

variable (sweep : Schedule v y n N c) (track : Direct s.next.Q c) (wired : Ports s c)
include sweep track wired

theorem receipt (g : d₀ < c.length) (early : 0 < t) (cap : t ≤ N) :
    let x₀ := stream v d x (n+t) c (mark c d₀).target
    receivedWord v d x (n+t+1) c d₀ = if x₀ = some (mark c d₀) then
      firstWord v d x n c d₀ else receivedWord v d x (n+t) c d₀ := by
  let i : ℤ := (mark c d₀).target
  have j : inside s.next i := ⟨by unfold i;omega,by unfold i;exact_mod_cast (targetRange track g).2⟩
  have size : c.targetIndex (mark c d₀) < c.dst.place.w := Nat.mod_lt _ track.right.pos
  have hit := latched h reads md dry room j (sweep t cap) early.ne' track wired size
  dsimp only at hit ⊢
  unfold receivedWord
  rw [hit]
  cases a : stream v d x (n+t) c i with
  | none => simp [latchAt,i]
  | some f =>
    obtain ⟨u,b,rfl,p⟩ := carried h reads md dry room sweep track wired j early (by omega) a
    by_cases e : d₀ = u
    · subst u
      rw [ite_eq_left ((reachesOnly track g g).mpr rfl),ite_eq_left rfl]
      exact p
    have bad := mt (reachesOnly track g b).mp e
    have diff : some (mark c u) ≠ some (mark c d₀) :=
      fun k => e (unique track b g (Option.some.inj k)).symm
    rw [ite_eq_right bad,ite_eq_right diff]

theorem retained (g : d₀ < c.length) (time : 3*s.next.Q+1 ≤ N)
    (seen : 1+hit c d₀ ≤ t) (cap : t ≤ N) :
    receivedWord v d x (n+t+1) c d₀ = firstWord v d x n c d₀ := by
  obtain ⟨_,z⟩ := arrival h reads track sweep time g
  rw [Nat.add_assoc] at z
  induction t,seen using Nat.le_induction with
  | base =>
    rw [receipt h reads md dry room sweep track wired g (by omega) cap]
    exact ite_eq_left z
  | succ t _ ih =>
    rw [receipt h reads md dry room sweep track wired g (by omega) cap]
    split
    · rfl
    exact ih (by omega)

theorem exactWord (time : 3*s.next.Q+1 ≤ N) (k : ℕ) (g : k < c.length) :
    word v d x (raw c.dst k) (n+N+1) c.dst.place (k%c.dst.place.w) =
      word v d x (raw c.src k) n c.src.place (k%c.src.place.w) := by
  have small := piece_lt (c:=c) g
  have w := timing track small
  have eq := retained h reads md dry room sweep track wired small time (by omega : 1+hit c _ ≤ N) le_rfl
  unfold receivedWord firstWord at eq
  rw [(numbers track _).1,(numbers track _).2,piece_swap g] at eq
  simp only [mark,piece_swap g] at eq
  exact eq

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

