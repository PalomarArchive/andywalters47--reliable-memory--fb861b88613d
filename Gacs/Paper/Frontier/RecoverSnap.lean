module

public import Gacs.Paper.Uniform.LiveParitySample
public import Gacs.Paper.Frontier.RecoverHold

/-! §§13.3, 19.1. Three physical ages realize a gate on the actual projected trace even if the centre or a neighbouring operand is sampled repeatedly. Each operand belongs to a pin untouched by this gate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Serving
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {lowAge highAge : ℕ}
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open Parity.Pulse
structure Beat (j : Stage D δ) (o : ℤ) (lo hi : Time) (n : ℕ) (f : ℕ → Orders) : Prop where
  left : j.s.compute ≤ n
  right : n+3 ≤ j.s.process
  safe : Pulse.safe j.s.Q f
  fire : ∀ i < j.s.Q, ∀ k, own k → ∀ q v, lo < q → v ≤ hi →
    PhysicalRead j.A (point j o i) q v →
    n ≤ heightAt j o i q → heightAt j o i q < n+3 →
    plane j o v i k = if heightAt j o i q = n+1 then
      actBit (Parity.source (plane j o q) i) (plane j o q i k) ((f i).action k)
      else plane j o q i k

structure Shot (j : Stage D δ) (o : ℤ) (lo hi : Time) (n : ℕ) (f : ℕ → Orders) : Prop where
  safe : Pulse.safe j.s.Q f
  fire : ∀ i < j.s.Q, ∀ k, own k → ∀ q v, lo < q → v ≤ hi →
    PhysicalRead j.A (point j o i) q v →
    n ≤ heightAt j o i q → heightAt j o i q < n+3 →
    plane j o v i k = if heightAt j o i q = n+1 then
      actBit (Parity.source (plane j o q) i) (plane j o q i k) ((f i).action k)
      else plane j o q i k

variable {c : ℕ → ℕ → Time} {n : ℕ} {f : ℕ → Orders} (pass : Shot j o lo hi n f)
    (b : Deck j o lo hi pivot lowAge) (dates : Bounded j o lo hi c lowAge highAge) (on : i < j.s.Q)

theorem address (x : Plane) (i : ℕ) (r : Ref) :
    Parity.source x i r = x (Pulse.cell i r) r.2 :=
  Pulse.addresses (x:=fun _ => x) (t:=0) r

include pass on
theorem spare (ok : own k) (off : (f i).action k = .keep) :
    fixed j o lo hi i n (n+3) (pin j k) := by
  intro q v date fine call lo hi
  have e := pass.fire i on k ok q v date fine call lo hi
  rw [off,actBit,ite_self] at e
  exact e

variable (span : lowAge ≤ n ∧ n+3 ≤ highAge)
include b dates span
theorem fixed_read (ok : own k) (off : (f i).action k = .keep)
    (date : t ∈ Set.Icc lo hi) (h₁ : n ≤ heightAt j o i t) (h₂ : heightAt j o i t < n+3) :
    plane j o t i k = snap j o c n i k := by
  have first := beforeAt b dates on span.1 ((Nat.le_add_right _ _).trans span.2) date h₁
  have last := dates.cut i on (n+3) (span.1.trans (Nat.le_add_right _ _)) span.2
  have before : t ≤ c i (n+3) := by
    by_contra! prior
    have warm := b.heated on last.1.1 last.1.2 (span.1.trans ((Nat.le_add_right _ _).trans_eq last.2.1.symm))
    have order := b.strip.monotone on warm.le prior.le date.2
    exact h₂.not_ge (last.2.1.symm.le.trans order)
  rw [snap,ite_eq_left ok]
  exact unchanged b dates on span.1 span.2 (spare pass on ok off) first before (Nat.le_add_right _ _)

theorem operand (date : t ∈ Set.Icc lo hi) (live : heightAt j o i t = n+1)
    (r : Ref) (valid : Pulse.stable j.s.Q i f r) :
    Parity.source (plane j o t) i r = Parity.source (snap j o c n) i r := by
  have row := (b.strip.rows _ date).2.1
  obtain ⟨ok,_,yes,off⟩ := valid
  rw [address,address]
  have h := Pulse.near_cell (i:=i) r
  have c₁ := pitch_distance (i:=i) (n:=1) row on _ yes (by omega) (by omega)
  have c₂ := pitch_distance (n:=1) row yes _ on (by omega) (by omega)
  change (stateRow j.r j.h o t i).age.val = n+1 at live
  apply fixed_read pass b dates yes span ok off date
  · change n ≤ (stateRow j.r j.h o t (Pulse.cell i r)).age.val
    omega
  change (stateRow j.r j.h o t (Pulse.cell i r)).age.val < n+3
  omega


omit b dates span in
theorem lastQuiet (ok : own k) :
    fixed j o lo hi i (n+2) (n+3) (pin j k) := by
  intro q v date fine call lo hi
  have e := pass.fire i on k ok q v date fine call (by omega) hi
  rw [ite_eq_right (by omega : heightAt j o i q ≠ n+1)] at e
  exact e

include b dates
theorem act :
    snap j o c (n+3) i k = actBit (Parity.source (snap j o c n) i)
      (snap j o c n i k) ((f i).action k) := by
  have first := span.1
  have last := span.2
  by_cases off : (f i).action k = .keep
  · rw [off,actBit]
    by_cases ok : own k
    · simp only [snap,ite_eq_left ok]
      exact unaltered b dates on first last (by omega) (spare pass on ok off)
    simp only [snap,ite_eq_right ok]
  obtain ⟨ok,sense⟩ := (pass.safe i on).2 k off
  have mid : lowAge ≤ n+2 := by omega
  have copy := unaltered b dates on mid last (by omega) (lastQuiet pass on ok)
  obtain ⟨date,_,q,lo,call,old⟩ := dates.cut i on (n+2) mid (by omega)
  have actual := pass.fire i on k ok q _ lo date.2 call (by omega) (by omega)
  have eq : heightAt j o i q = n+1 := by omega
  rw [ite_eq_left eq] at actual
  have through : snap j o c (n+3) i k =
      plane j o (c i (n+2)) i k := by
    rw [snap,ite_eq_left ok]
    exact copy
  rw [through,actual]
  exact Pulse.depends sense off (operand pass b dates on span
    ⟨lo.le,call.before.le.trans date.2⟩ eq) _ _



omit pass on span in
theorem sampledShots {base cost : ℕ} {job : Job}
    (left : lowAge ≤ base) (right : base+3*cost ≤ highAge)
    (rows : ∀ z < cost, Shot j o lo hi (base+3*z) (job z)) :
    Plays j.s.Q (trace j o c base) 0 cost job := by
  intro z hz i yes k _
  rw [zero_add,trace,trace,show base+3*(z+1) = base+3*z+3 by omega]
  exact act (rows z hz) b dates yes ⟨by omega,by omega⟩

omit pass on span in
theorem sampled {base cost : ℕ} {job : Job}
    (left : lowAge ≤ base) (right : base+3*cost ≤ highAge)
    (rows : ∀ z < cost, Beat j o lo hi (base+3*z) (job z)) :
    Plays j.s.Q (trace j o c base) 0 cost job := by
  apply sampledShots b dates left right
  intro z h
  exact ⟨(rows z h).safe,(rows z h).fire⟩

end
end Gacs.Paper.Frontier.WorkBand.Loading.Serving
