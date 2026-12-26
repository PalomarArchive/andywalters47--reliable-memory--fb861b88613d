module

public import Gacs.Paper.Frontier.ReceiptChannelLedger

/-! §18.1, §19.3. Recover both old operands at the actual sender or relay.
No order or terminal exemption is needed to identify the predecessor bank. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Channel
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s
variable (path : Survey a j r f lo hi) (on : r.inside j.s i)
  (low : lo ≤ u) (high : t ≤ hi) (d : PhysicalRead j.A (r.site i) u t)
include path on low high d

theorem here :
    let v := (X (cells i) u).center
    v.here.live = true ∧ (v.here.member = true ↔ r.role j.s i) ∧
    v.here.addr = Mail.place j.s k (r.loc j.s i) ∧
    v.here.age = ageAt j (cells i) u ∧
    v.mail = box a j (j.h (cells i) u) := by
  have live := path.live _ on t ⟨low.trans d.before.le,high⟩
  have when : u ∈ Set.Icc lo hi := ⟨low,d.before.le.trans high⟩
  obtain ⟨⟨head,old⟩,_⟩ := readStep (n:=j.n) a d.called live
  have eq : (X (cells i) u).center.here = Live.face (j.cell (j.h (cells i) u)).2
      (Caller.bank a.frame j.n (j.h (cells i) u)).fresh := head
  dsimp only
  rw [eq]
  exact ⟨decide_eq_true (path.live _ on _ when),decide_eq_true_iff.trans (path.member _ on _ when),
    path.address _ on _ when,rfl,congrArg Memory.rack old⟩

theorem comesFrom (more : (r.L:ℤ) < i) (ok : Valid a j r f u) :
    let v := X (cells i) u
    (Live.incoming j.s v k (turn i) f).letter =
        write r j.s (turn i) (L u (i-1)) ∧
      (Live.incoming j.s v k (turn i) f).bank = Live.track k (turn (i-1)) f := by
  obtain ⟨up,_,home,_⟩ := here path on low high d
  have p := path.prev i on u ⟨low,d.before.le.trans high⟩ more
  have front : (X (cells i) u).center.here.addr = Mail.place j.s k (r.loc j.s (i-1+1)) :=
    by simpa using home
  have across : edge j.s ((X (cells i) u).side (!k)).here (X (cells i) u).center.here k
      ((X (cells i) u).adjacent (!k)) = if turn (i-1) = turn i then .same else r.across := by
    have m := geom (adj:=(X (cells i) u).adjacent (!k)) p.live p.whereAt up front
      (by simpa only [sub_add_cancel,ne_eq,eq_comm] using p.external)
    simpa only [sub_add_cancel] using m
  dsimp only
  simp only [Live.incoming,Bool.false_eq_true,↓reduceIte]
  have inside : sites (i-1) := by have := on.2; unfold Line.inside;omega
  rw [Channel.flip,across,p.rack]
  have bank := ok.atBank inside
  have mono : turn (i-1) = true → turn i = true := by
    simp only [Line.land,decide_eq_true_iff];omega
  cases a₁ : turn (i-1) <;> cases a₂ : turn i
  · rw [a₁] at bank
    simp only [Live.path, ↓reduceIte, bank]
    cases L u (i-1) <;> exact ⟨rfl,trivial⟩
  · rw [a₁] at bank
    have goal : (box a j (j.h (cells (i-1)) u) k false f).map (stamped r.across) =
        write r j.s true (L u (i-1)) := by
      rw [bank]
      cases L u (i-1)
      · rfl
      exact congrArg some (stamp_across _ _ _)
    unfold Line.across at goal ⊢
    cases h : r.touches <;> rw [h] at goal <;> exact ⟨goal,rfl⟩
  · rw [a₁,a₂] at mono; exact False.elim (Bool.false_ne_true (mono rfl))
  · rw [a₁] at bank
    simp only [Live.path, ↓reduceIte, bank]
    cases L u (i-1) <;> exact ⟨rfl,trivial⟩

theorem inbound (ok : Valid a j r f u) :
    (Live.incoming j.s (X (cells i) u) k (turn i) f).letter =
       write r j.s (turn i) (L u (i-1)) := by
  have first := on.1
  have last := on.2
  rcases first.eq_or_lt with eq|more
  · subst i
    have w := (stages j.s).1
    rw [firstHalf r j.s (by unfold Line.q;omega),path.back u ⟨low,d.before.le.trans high⟩,
      off (by unfold Line.inside;omega)]
    rfl
  exact (comesFrom path on low high d more ok).1

theorem forwardEdge (more : i+1 < 2*q) :
    facing j.s (X (cells i) u) k = if turn i = turn (i+1) then .same else r.across := by
  have v := here path on low high d
  have p := path.after _ on u ⟨low,d.before.le.trans high⟩ more
  exact geom v.1 v.2.2.1 p.live p.whereAt p.external

theorem lookAhead (ok : Valid a j r f u) :
    Live.forward j.s (X (cells i) u) k (turn i) f = write r j.s (turn (i+1)) (L u (i+1)) := by
  have first := on.1
  have last := on.2
  by_cases more : i+1 < 2*q
  · have p := path.after _ on u ⟨low,d.before.le.trans high⟩ more
    rw [←ok.atBank (by unfold Line.inside;omega)]
    unfold Live.forward
    rw [←facing,forwardEdge path on low high d more,p.rack]
    have mono : turn i = true → turn (i+1) = true := by
      simp only [Line.land,decide_eq_true_iff];omega
    cases a₁ : turn i <;> cases a₂ : turn (i+1) <;>
      first | rfl | (unfold Line.across; cases r.touches <;> rfl) | (rw [a₁,a₂] at mono; exact False.elim (Bool.false_ne_true (mono rfl)))
  have w := (stages j.s).1
  have h : i = 2*q-1 := by omega
  rw [lastHalf r j.s (by unfold Line.q at *;omega),h,path.front u ⟨low,d.before.le.trans high⟩,
    off (by unfold Line.inside;omega)]
  rfl

theorem viewed (ok : Valid a j r f u) :
    Channel.Window r j.s (L u) i (X (cells i) u) f := by
  obtain ⟨_,body,point,_,center⟩ := here path on low high d
  have more (someNext : L u (i+1) ≠ none) : i+1 < 2*q := by
    by_contra late
    exact someNext (off fun h => late h.2)
  exact ⟨ok.range,on,point,body,by rw [center,ok.atBank on],inbound path on low high d ok,
    lookAhead path on low high d ok,fun v => forwardEdge path on low high d (more v),
    fun v => (path.after _ on u ⟨low,d.before.le.trans high⟩ (more v)).whereAt⟩

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
