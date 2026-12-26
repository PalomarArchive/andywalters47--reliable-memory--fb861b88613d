module

public import Gacs.Paper.Uniform.LiveCmdRow
public import Gacs.Paper.Uniform.LiveCmdMouth

/-! §19.6–7. Equations of the actual old registers, including
the inactive case at a site already beyond Compute. Each round gathers
and echoes its own bank. The closing call votes on the three banks. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x : ℤ} {root : Turn.seat s.next x = 0} {y : Triple s}

def Seed.ballot (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (i : ℤ) :=
  (current (d.site v x t i)).old.votes

def suffixWord (W : ℕ) (b : Bool) (n : ℕ) :=
  b.toNat + 2*(n % 2^(W-1))

private theorem flag (a : Sample) (r : Fin 3) :
    (Access.now a).capture r.val = true ↔ Eval.collect a r := by
  change (clock a.s (Eval.age a)).capture r.val = true ↔ _
  simp [Eval.collect,Clock.capture,Eval.block,Eval.active,Eval.tick,Eval.span,Eval.unit,
    clock,and_assoc]

theorem bank_zero (V : Votes) : RoundCast.bank 0 V = V.joined := by
  unfold RoundCast.bank; rw [ite_eq_left rfl]

theorem bank_one (V : Votes) : RoundCast.bank 1 V = V.broadcast := by
  unfold RoundCast.bank; rw [ite_eq_right (by decide),ite_eq_left rfl]

theorem bank_two (V : Votes) : RoundCast.bank 2 V = V.order := by
  unfold RoundCast.bank; rw [ite_eq_right (by decide),ite_eq_right (by decide)]

theorem ballot_fits (v : Literal p m) (d : Seed s) (x : ℤ) (r : Fin 3) (t : ℕ) (i : ℤ) :
    RoundCast.bank r (d.ballot v x t i) < 2^Store.wide s.next := by
  have a : (d.ballot v x t i).joined < 2^Store.wide s.next := (Store.bounded _ _ _).1
  have b : (d.ballot v x t i).broadcast < 2^Store.wide s.next := (Store.bounded _ _ _).2.1
  have c : (d.ballot v x t i).order < 2^Store.wide s.next := (Store.bounded _ _ _).2.2
  unfold RoundCast.bank
  split
  · exact a
  split
  · exact b
  exact c

/-- A capture of round `r` pins the local age inside that round's last quarter. -/
theorem captured (s : Level) (r : Fin 3) {A : ℕ} (h : (clock s A).capture r.val = true) :
    origin s r + 3*Eval.unit s + 2 ≤ A ∧ A < origin s r + Eval.span s ∧
      (clock s A).tick = A - origin s r ∧ (clock s A).unit = Eval.unit s := by
  unfold Clock.capture at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨cmp,rd⟩,tk⟩ := h
  have act : s.compute ≤ A ∧ A < s.process := of_decide_eq_true cmp
  have blk : (A - s.compute) / Eval.span s = r.val := eq_of_beq rd
  have late : 3*Eval.unit s + 1 < (A - s.compute) % Eval.span s := of_decide_eq_true tk
  have pos : 0 < Eval.span s := by
    have z : s.process = s.compute+s.compute := rfl
    have m : s.Q ≤ s.compute := Fabric.available s
    have n := (stages s).1
    unfold Eval.span
    omega
  have dm := Nat.div_add_mod (A - s.compute) (Eval.span s)
  rw [blk,Nat.mul_comm] at dm
  have ml := Nat.mod_lt (A - s.compute) pos
  have tick : (clock s A).tick = A - origin s r := by
    change (A - s.compute) % Eval.span s = _
    unfold origin
    omega
  refine ⟨?_,?_,tick,rfl⟩ <;> unfold origin <;> omega

theorem capturing (s : Level) (r : Fin 3) {A : ℕ} (lo : origin s r + 3*Eval.unit s + 2 ≤ A)
    (hi : A < origin s r + Eval.span s) :
    (clock s A).capture r.val = true ∧ (clock s A).tick = A - origin s r ∧
      (clock s A).unit = Eval.unit s := by
  have pos : 0 < Eval.span s := by omega
  have top := (room s r).1
  have base : s.compute ≤ origin s r := Nat.le_add_right _ _
  have e : A - s.compute = (A - origin s r) + Eval.span s * r.val := by
    rw [Nat.mul_comm]
    unfold origin at *
    omega
  have md : (A - s.compute) % Eval.span s = A - origin s r := by
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have dv : (A - s.compute) / Eval.span s = r.val := by
    rw [e,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega),zero_add]
  refine ⟨?_,md,rfl⟩
  unfold Clock.capture
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true ⟨by omega,by omega⟩,?_⟩,decide_eq_true ?_⟩
  · exact beq_iff_eq.mpr dv
  change 3*Eval.unit s + 1 < (A - s.compute) % Eval.span s
  rw [md]
  omega

/-- One write of bank `r` outside the closing vote, as a function of the
local age `A` and of the old banks at this site and its two neighbors. -/
def castAt (v : Literal p m) (d : Seed s) (x : ℤ) (y : Triple s)
    (root : Turn.seat s.next x = 0) (r : Fin 3) (t : ℕ) (i : ℤ) (A : ℕ) : ℕ :=
  if (clock s.next A).capture r.val = true then
    if (clock s.next A).tick < RoundCast.place s.next.Q (clock s.next A) i then
      if (mouth s.next:ℤ) ≤ i ∧ i < (mouth s.next + Store.wide s.next:ℕ) then
        suffixWord (Store.wide s.next) (terminal (d.trace v y root) t i)
          (RoundCast.bank r (d.ballot v x t (i+1)))
      else RoundCast.bank r (d.ballot v x t i)
    else if (clock s.next A).tick < RoundCast.done s.next.Q (clock s.next A) then
      if (i == (mouth s.next:ℤ)) = true then RoundCast.bank r (d.ballot v x t i)
      else RoundCast.bank r (d.ballot v x t (Eval.inward (mouth s.next) i))
    else RoundCast.bank r (d.ballot v x t i)
  else RoundCast.bank r (d.ballot v x t i)

section Phases
variable {r : Fin 3} {t : ℕ} {i : ℤ} {A : ℕ}

theorem castAt_gather (lo : origin s.next r + 3*Eval.unit s.next + 2 ≤ A)
    (hi : A < origin s.next r + 3*Eval.unit s.next + 4*s.next.Q + 2*i.toNat)
    (blk : A < origin s.next r + Eval.span s.next)
    (range : (mouth s.next:ℤ) ≤ i ∧ i < (mouth s.next + Store.wide s.next:ℕ)) :
    castAt v d x y root r t i A =
      suffixWord (Store.wide s.next) (terminal (d.trace v y root) t i)
        (RoundCast.bank r (d.ballot v x t (i+1))) := by
  obtain ⟨cap,tk,un⟩ := capturing s.next r lo blk
  rw [castAt,ite_eq_left cap,ite_eq_left (by rw [RoundCast.place,tk,un]; omega),ite_eq_left range]

theorem castAt_echo (lo : origin s.next r + 3*Eval.unit s.next + 4*s.next.Q + 2*i.toNat ≤ A)
    (hi : A < origin s.next r + 3*Eval.unit s.next + 14*s.next.Q)
    (blk : A < origin s.next r + Eval.span s.next) :
    castAt v d x y root r t i A =
      if (i == (mouth s.next:ℤ)) = true then RoundCast.bank r (d.ballot v x t i)
      else RoundCast.bank r (d.ballot v x t (Eval.inward (mouth s.next) i)) := by
  obtain ⟨cap,tk,un⟩ := capturing s.next r (by omega) blk
  rw [castAt,ite_eq_left cap,ite_eq_right (by rw [RoundCast.place,tk,un]; omega),
    ite_eq_left (by rw [RoundCast.done,tk,un]; omega)]

theorem castAt_rest (h : A < origin s.next r + 3*Eval.unit s.next + 2 ∨
      origin s.next r + 3*Eval.unit s.next + 14*s.next.Q ≤ A) (near : i.toNat ≤ 5*s.next.Q) :
    castAt v d x y root r t i A = RoundCast.bank r (d.ballot v x t i) := by
  by_cases cap : (clock s.next A).capture r.val = true
  · obtain ⟨lo,_,tk,un⟩ := captured s.next r cap
    rw [castAt,ite_eq_left cap,ite_eq_right (by rw [RoundCast.place,tk,un]; omega),
      ite_eq_right (by rw [RoundCast.done,tk,un]; omega)]
  rw [castAt,ite_eq_right cap]

theorem castAt_head (e : i = (mouth s.next:ℤ))
    (h : A < origin s.next r + 3*Eval.unit s.next + 2 ∨
      origin s.next r + 3*Eval.unit s.next + 4*s.next.Q + 2*i.toNat ≤ A) :
    castAt v d x y root r t i A = RoundCast.bank r (d.ballot v x t i) := by
  by_cases cap : (clock s.next A).capture r.val = true
  · obtain ⟨lo,_,tk,un⟩ := captured s.next r cap
    rw [castAt,ite_eq_left cap,ite_eq_right (by rw [RoundCast.place,tk,un]; omega)]
    by_cases dn : (clock s.next A).tick < RoundCast.done s.next.Q (clock s.next A)
    · rw [ite_eq_left dn,ite_eq_left (beq_iff_eq.mpr e)]
    rw [ite_eq_right dn]
  rw [castAt,ite_eq_right cap]

end Phases

namespace Seed
variable {t η : ℕ} (clk : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) η)
    (b : Funded v (task y)) {i : ℤ}
include clk b

theorem digitStep (root : Turn.seat s.next x = 0) (r : Fin 3) (i : ℤ) :
    (d.ballot v x (t+1) i).command r = if openAt (d.trace v y root) r t i
      then terminal (d.trace v y root) t i else (d.ballot v x t i).command r := by
  have e := congrFun (returned clk x i b).command r
  refine e.trans ?_
  let a := (d.site v x t i).blur
  change (if (Access.now a).capture r.val then (current a).bit
      else (current a).old.votes.command r) =
    if Eval.collect a r then _ else _
  simp only [flag a r]
  split <;> rfl

variable (a : inside s.next i)
include a root

omit b in
theorem castStep (r : Fin 3) :
    RoundCast.cast s.next (utility s.next.next) (RoundCast.screen (d.site v x t i).blur) r =
      castAt v d x y root r t i (Eval.age (d.site v x t i).blur) := by
  let u := (d.site v x t i).blur
  have pos : (current u).head.addr = i := (located clk root a).1
  have nb (j : Bool) : RoundCast.bank r (Access.side j u).old.votes =
      RoundCast.bank r (d.ballot v x t (i+sign j)) := by
    rw [Seed.neighbor clk x i j]
    rfl
  change (if (clock s.next (Eval.age u)).capture r.val = true then
      if (clock s.next (Eval.age u)).tick <
          RoundCast.place s.next.Q (clock s.next (Eval.age u)) (current u).head.addr then
        if (mouth s.next:ℤ) ≤ (current u).head.addr ∧
            (current u).head.addr < (mouth s.next + Store.wide s.next:ℕ) then
          (current u).bit.toNat +
            2*(RoundCast.bank r (Access.side true u).old.votes % 2^(Store.wide s.next-1))
        else RoundCast.bank r (current u).old.votes
      else if (clock s.next (Eval.age u)).tick <
          RoundCast.done s.next.Q (clock s.next (Eval.age u)) then
        if ((current u).head.addr == (mouth s.next:ℤ)) = true then
          RoundCast.bank r (current u).old.votes
        else RoundCast.bank r
          (Access.side (decide ((current u).head.addr < (mouth s.next:ℤ))) u).old.votes
      else RoundCast.bank r (current u).old.votes
    else RoundCast.bank r (current u).old.votes) = _
  rw [pos,nb true]
  unfold castAt
  by_cases e : i < (mouth s.next:ℤ)
  · rw [decide_eq_true e,nb true]
    simp only [Eval.inward,ite_eq_left e]
    rfl
  rw [decide_eq_false e,nb false]
  simp only [Eval.inward,ite_eq_right e]
  rfl

/-- Banks 0 and 1 at every call, and bank 2 away from the closing age. -/
theorem roundStep (r : Fin 3)
    (early : r = 2 → Eval.age (d.site v x t i).blur + 1 ≠ s.next.process) :
    RoundCast.bank r (d.ballot v x (t+1) i) =
      castAt v d x y root r t i (Eval.age (d.site v x t i).blur) := by
  have ret := returned (y := y) clk x i b
  rw [← castStep (root := root) clk a r]
  fin_cases r
  · exact (bank_zero (d.ballot v x (t+1) i)).trans ret.joined
  · exact (bank_one (d.ballot v x (t+1) i)).trans ret.broadcast
  refine (bank_two (d.ballot v x (t+1) i)).trans (ret.order.trans ?_)
  change RoundCast.write s.next (utility s.next.next)
    (RoundCast.screen (d.site v x t i).blur) = _
  unfold RoundCast.write
  split
  next cl =>
    have now : Eval.age (d.site v x t i).blur + 1 = s.next.process := of_decide_eq_true cl
    exact absurd now (early rfl)
  rfl

omit root a in
/-- The closing age replaces the third bank by the vote of all three. -/
theorem closeStep (close : Eval.age (d.site v x t i).blur + 1 = s.next.process) :
    (d.ballot v x (t+1) i).order = RoundCast.choose (d.ballot v x t i) := by
  refine (returned (y := y) clk x i b).order.trans ?_
  change RoundCast.write s.next (utility s.next.next)
    (RoundCast.screen (d.site v x t i).blur) = _
  unfold RoundCast.write
  split
  · rfl
  next cl =>
    exact absurd (decide_eq_true close) cl

omit b in
theorem aged : Eval.age (d.site v x t i).blur = Turn.clockAt s.next i η :=
  (located clk root a).2

end Seed

end
end Gacs.Paper.Uniform.Live.Desk.Wave
