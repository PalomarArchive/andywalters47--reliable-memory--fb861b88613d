module

public import Gacs.Paper.Uniform.LiveCallerFire
public import Gacs.Paper.Uniform.LiveReaderLiteral
public import Gacs.Paper.Uniform.LiveRecoverEndGuard
public import Gacs.Paper.Uniform.LiveQuietBase

/-! §19.11. The installed decoder never claims the physical transport fields. In any non-germ job it leaves every protected, non-destination pin alone. These facts require no successful decoding or parameter bounds. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Receiver
open Twelve Template Parity Systematic Pulse Pulse.BusRun
open scoped Classical
noncomputable section

variable {k l d i t H : ℕ} {s : Level}

open Recover.Tree
theorem plainOrder (a : l < 30) (b : d < 30) :
    Pulse.plain (atAge s H l (out d) t i) := by
  rw [atAge]
  split
  · rw [gated]
    split
    next step =>
      rw [orders,thenJob]
      split
      · exact (rawGuard (w:=54*s.P) (n:=Height.checks s) a _ i step).1
      have e : i < H+i+1 := by omega
      exact (Recover.Test.finishGuard (H:=H) (M:=H+i+1) (q:=s.next)
        (a:=coldAt s.next) (b:=asleepAt s.next) (by omega) (below b) _ i e).1
    exact ⟨rfl,rfl,fun _ => rfl⟩
  exact ⟨rfl,rfl,fun _ => rfl⟩

theorem quietOrderAt {u : Need} (pendingU : pending u) (free : Reserved k)
    (away : k ≠ 2*u.output.slot) :
    clearAt (program u).narrow k := by
  have e := plainOrder (s:=u.level) (H:=Recover.panel u.level Access.fixed)
    (t:=u.age) (i:=u.addr.toNat) pendingU.2.2.1 pendingU.2.2.2
  rw [program]
  dsimp only
  rw [narrow,ite_eq_left pendingU]
  exact ⟨e.1,e.2.2 _,quietAt free (below pendingU.2.2.2)
    (by rwa [small pendingU.2.2.2])⟩

/-- Germ color is issued only in Process. All of Compute, including
argument preparation and legalization, keeps its earlier dispatch. -/
theorem computeScope (v : Live.Visit) (c : Live.Clock) :
    ∀ u, (v.compute c).pending = some u → u.scope.number ≠ 7 := by
  have l (a b : ℕ) : ∀ u, (v.legalize a b).pending = some u → u.scope.number ≠ 7 := by
    rw [Visit.legalize]
    split
    · intro u h; cases h
    split
    · intro u h; cases h
    split <;> intro u h <;> cases h <;> exact (by decide : (0:ℕ) ≠ 7)
  have q (t : ℕ) : ∀ u, (v.flags t).pending = some u → u.scope.number ≠ 7 := by
    simp only [Visit.flags]
    split
    · intro u h; cases h
    split
    · intro u h; cases h
    have s (b : Bool) : (Scope.adjacent b).number ≠ 7 := by cases b <;> decide
    split <;> intro u h <;> cases h <;> exact s _
  have p (r t : ℕ) : ∀ u, (v.prepare r t).pending = some u → u.scope.number ≠ 7 := by
    simp only [Visit.prepare,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    split
    · exact l _ _
    generalize t - (if r = 0 then 6*v.legalPeriod else 0) = n
    generalize n / v.code = idx
    split
    · intro u h; cases h;exact (by decide : (0:ℕ) ≠ 7)
    split
    · intro u h; cases h
    split
    · intro u h; cases h;exact (by decide : (0:ℕ) ≠ 7)
    intro u h;cases h
    change (Scope.adjacent (decide (3 ≤ idx))).number ≠ 7
    cases decide (3 ≤ idx) <;> decide
  rw [Visit.compute]
  split
  · intro u h;cases h
  split
  · split
    · exact q _
    intro u h;cases h
  split
  · exact p _ _
  split
  · intro u h;cases h;exact (by decide : (5:ℕ) ≠ 7)
  split
  · intro u h;cases h;exact (by decide : (6:ℕ) ≠ 7)
  intro u h;cases h

theorem off {u : Need} (clean : u.scope.number ≠ 7) (h : ¬ pending u)
    (left : u.scope.number ≠ 3) (right : u.scope.number ≠ 4) : (program u).narrow = (Syntax.program u).narrow :=
  by rw [program]; dsimp only; rw [narrow,ite_eq_right h,ite_eq_right clean,RelayVote.direct,ite_eq_right left,ite_eq_right right]; rfl

theorem reads {u : Need} (h : pending u) : u.scope = .complement := by
  have e := h.1
  cases z : u.scope <;> rw [z] at e <;> simp [Scope.number] at e ⊢

theorem oldAt {u : Need} (pendingU : pending u) :
    scalarJob u (Syntax.program u).narrow = direct u := by
  have eq : Syntax.preserve u := .inl pendingU.2.1
  change scalarJob u (Syntax.narrow u) = _
  rw [Syntax.narrow,ite_eq_left eq,wires,ite_eq_right
    (show u.scope.number ≠ 6 by rw [pendingU.1];decide)]
  unfold scalarJob
  rw [reads pendingU]

theorem protectedAt {u : Need} (clean : u.scope.number ≠ 7) (free : Reserved k) (pos : 0 < k)
    (old : clearAt (scalarJob u (Syntax.program u).narrow) k) :
    clearAt (scalarJob u (program u).narrow) k := by
  by_cases a : pending u
  · rw [oldAt a] at old
    have miss : k ≠ Systematic.pin u.output := by
      intro eq
      have z := old.2.2
      simp [direct, Orders.act, eq] at z
    have miss' : k ≠ 2*u.output.slot := by
      cases h : u.output <;> rw [h] at miss <;> first | exact miss | simpa [Track.slot] using pos.ne'
    unfold scalarJob
    rw [reads a]
    exact quietOrderAt a free miss'
  have safe (h : u.scope.number = 3 ∨ u.scope.number = 4) : clearAt (scalarJob u (RelayVote.write u)) k := by
    have std : (Syntax.program u).narrow = Systematic.direct u := by
      have n0 : u.scope.number ≠ 0 := by omega
      have n5 : u.scope.number ≠ 5 := by omega
      have n6 : u.scope.number ≠ 6 := by omega
      simp [Syntax.program,Syntax.narrow,Syntax.header,Systematic.wires,n0,n5,n6]
    have ne : k ≠ Systematic.pin u.output := by
      intro eq
      rw [std] at old
      cases z : u.scope with
      | payload b => rw [z] at h; cases b <;> simp [Scope.number] at h
      | adjacent b =>
        have w := old.2.2
        unfold scalarJob at w
        rw [z] at w
        simp [Systematic.direct,Orders.act,eq] at w
      | _ => rw [z] at h; simp [Scope.number] at h
    have quiet : clearAt (RelayVote.write u) k := by
      simp [clearAt,RelayVote.write,Orders.act,ne]
    unfold scalarJob
    cases u.scope <;> first | exact quiet | exact ⟨rfl,rfl,rfl⟩
  change clearAt (scalarJob u (narrow u)) k
  rw [narrow,ite_eq_right a,ite_eq_right clean,RelayVote.direct]
  split
  · exact safe (.inl (by assumption))
  split
  · exact safe (.inr (by assumption))
  exact old

end
end Gacs.Paper.Uniform.Live.Recover.Receiver

