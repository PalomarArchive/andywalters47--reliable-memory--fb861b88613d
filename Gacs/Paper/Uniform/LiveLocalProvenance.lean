module

public import Gacs.Paper.Uniform.LiveLocalOrigin

/-! §18.5. Also after the first occurrence, every surviving
stamp carries the initial word of its named source. In
particular a delayed, duplicate or repeated latch cannot
overwrite a good slice with an unrelated value. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {N : ℕ} {r : ℕ → ℤ → Letter}

def firstWord (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (c : Copy) (u : ℕ) :=
  word v d x (mark c u).origin n c.src.place (c.sourceIndex (mark c u))


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

variable (sweep : Schedule v y n N c) (track : Direct s.next.Q c) (wired : Ports s c)
include sweep track wired

theorem carried (a : inside s.next i) (early : 0 < t) (cap : t ≤ N+1)
    {z : Stamp} (stampOld : stream v d x (n+t) c i = some z) :
    ∃ u < c.length, z = mark c u ∧
      body room v d x i (date s.next i (n+t)) c.travel false = firstWord v d x n c u := by
  induction t generalizing i z with
  | zero => omega
  | succ t ih =>
    rw [← Nat.add_assoc] at stampOld ⊢
    have aDay := sweep t (by omega)
    by_cases begin : t = 0
    · rw [reset h reads a aDay begin] at stampOld
      contradiction
    have changed : (decideMove c i (stream v d x (n+t) c)).replace
        (stream v d x (n+t) c i) = some z :=
      (stamp h reads a aDay begin track.moving _ rfl
        (moveValid v d x i (n+t) track)).symm.trans stampOld
    cases event : decideMove c i (stream v d x (n+t) c) with
    | clear =>
      rw [event] at changed
      contradiction
    | keep =>
      rw [event] at changed
      obtain ⟨u,b,eq,w⟩ := ih a (by omega) (by omega) changed
      exact ⟨u,b,eq,(keepBody h reads md dry room a aDay begin track wired event).trans w⟩
    | move j w =>
      rw [event] at changed
      have f : j = z := Option.some.inj changed
      obtain ⟨atPeer,_,old⟩ := moveStamp h reads a aDay begin track.moving event
      obtain ⟨u,b,eq,r⟩ := ih atPeer (by omega) (by omega) old
      exact ⟨u,b,f.symm.trans eq,(moveBody h reads a aDay md dry room begin track.moving
        wired.target event).trans r⟩
    | post j =>
      rw [event] at changed
      have f : j = z := Option.some.inj changed
      obtain ⟨u,b,e,o⟩ := comesFrom track _ _ event
      refine ⟨u,b,f.symm.trans e,(postedBody h reads md dry room a aDay begin track wired event).trans ?_⟩
      have same : ((mark c u).origin:ℤ) = i := by rw [o,Int.toNat_of_nonneg a.1]
      unfold firstWord
      rw [same,e]
      exact fixedLeg h reads md dry room a sweep wired.source
        (Nat.mod_lt _ track.left.pos) wired.sink wired.separate (by omega)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

