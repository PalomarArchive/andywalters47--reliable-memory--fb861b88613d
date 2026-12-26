module

public import Gacs.Paper.Frontier.CrossingPitch
public import Gacs.Paper.Frontier.WorkBandPrior

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


open RoundCast
open Ballots (beginAge endAge)

theorem tagEq {w : Bool} {x y : ℕ} (same : x % 4 = y % 4) :
    tag w x ↔ tag w y := by unfold tag; rw [same]

variable {z : Ten.Input j.U.S}
  (b : Stretch j o lo hi pivot) (data : Feeds j o lo hi r z)
  (scope : z.center.2.1.kind = .vac ∨ (issued a j z).kind ≠ .vac)
include b data scope

theorem upperBit (date : t ∈ Set.Icc lo hi)
    (start : beginAge j.s r + 1 ≤ heightAt j o (Wave.mouth j.s+1) t)
    (cut : heightAt j o (Wave.mouth j.s+1) t < beginAge j.s r + 4*j.s.Q+2*Wave.mouth j.s) :
    bank r (memory a j o (Wave.mouth j.s+1) t).votes % 2 =
      if z.center.2.1.kind = .vac then 0 else 1 := by
  let next := Wave.mouth j.s+1
  have on : next < j.s.Q := WorkBand.Orders.door (j:=j) (sized a) z
  have := (Ballots.spanSize j.s r b.room).1
  obtain ⟨u,low,mid,call,edge⟩ := b.previous on date.1 date.2
    (by unfold next; omega)
  have op : beginAge j.s r ≤ heightAt j o next u := by unfold next at *; omega
  have date' : u ∈ Set.Icc lo hi := ⟨low,mid.trans date.2⟩
  have lift := b.heated on low date'.2 (this.trans op)
  have mono : heightAt j o next u ≤ heightAt j o next t :=
    b.strip.monotone on lift.le mid date.2
  have win := roomFor j.s r b.room
  have cl : heightAt j o next u < endAge j.s r := by unfold next at *; omega
  have got := gathering b on date' date call op
    (by unfold next at *; omega) (Nat.le_succ _) le_rfl
  dsimp only [next] at got
  by_cases old : z.center.2.1.kind = .vac
  · have h := Scrub.present (j:=j) 1 le_rfl (sized a) old b data date' op cl
    have zero : (1:ℕ).testBit 1 = false := by decide
    erw [h,zero,Bool.toNat_false] at got
    rw [ite_eq_left old]
    omega
  · have h := WorkBand.Orders.present (j:=j) (sized a) old (scope.resolve_left old)
      b data date' op cl
    erw [h,Bool.toNat_true] at got
    rw [ite_eq_right old]
    omega

theorem mouthBit (prior : u ∈ Set.Icc lo hi)
    (date : t ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (point j o (Wave.mouth j.s)) u t)
    (start : beginAge j.s r + 2 ≤ heightAt j o (Wave.mouth j.s) u)
    (gather : heightAt j o (Wave.mouth j.s) u + 2 <
      beginAge j.s r + 4*j.s.Q+2*Wave.mouth j.s) :
    tag (decide (z.center.2.1.kind = .vac)) (bank r (memory a j o (Wave.mouth j.s) t).votes) := by
  have next := WorkBand.Orders.door (j:=j) (sized a) z
  have on := Nat.lt_of_succ_lt next
  have first : heightAt j o (Wave.mouth j.s) u ≤ heightAt j o (Wave.mouth j.s+1) u + 1 :=
    pitch_distance (s:=j.s) (n:=1) (b.strip.rows u prior).2.1 next _ on (by omega) (by omega)
  have last : heightAt j o (Wave.mouth j.s+1) u ≤ heightAt j o (Wave.mouth j.s) u + 1 :=
    pitch_distance (s:=j.s) (n:=1) (b.strip.rows u prior).2.1 on _ next (by omega) (by omega)
  have hiBit := upperBit b data scope prior (by omega) (by omega)
  have got := gathering b on prior date call (r:=r) (by omega) gather le_rfl (Nat.le_succ _)
  rw [neighbor b prior true on next (j.pitch_next o _).1] at got
  have k : 2 ∣ (2:ℕ)^(Store.wide j.s-1) := by
    have := WorkBand.Orders.width j.s
    exact pow_dvd_pow 2 (show 1 ≤ Store.wide j.s-1 by omega)
  have e := Nat.mod_mod_of_dvd (bank r (memory a j o (Wave.mouth j.s+1) u).votes) k
  unfold tag
  simp only [decide_eq_true_eq]
  split
  next old =>
    have lim := roomFor j.s r b.room
    have h := Scrub.present (j:=j) 0 (by decide) (sized a) old b data prior (by rw [Nat.add_zero];omega) (by rw [Nat.add_zero];omega)
    erw [h,show (1:ℕ).testBit 0 = true from by decide,Bool.toNat_true] at got
    rw [ite_eq_left old] at hiBit
    omega
  next old =>
    have bound := Bool.toNat_le (Caller.Field.terminal a.frame j.n (j.h (point j o (Wave.mouth j.s)) u))
    rw [ite_eq_right old] at hiBit
    omega

end
end Gacs.Paper.Frontier.WorkBand.Crossing
