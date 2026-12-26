module

public import Gacs.Paper.Frontier.ReceiptCoilPrimeRelease

/-! §18.1. On the unit grid start from exactly one earlier stored snapshot. Any effective change in the first dwell must use a reading after the start. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => Channel.row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s

variable {start z m v d₀ d₁ s₀ : Time} {h dst src : ℤ} {sn dn sp dp : ℕ}
local notation "H" => j.s.high
local notation "D" => (r.L:ℤ)
local notation "due" => reportsBy j.s start
local notation "paidAt" => rolling j.s start
variable {endAt y₀ : Time} {α β : ℕ}
local notation "moment" => heightAt j dst dn
local notation "port" => Post.port j dst dn
local notation "mem" => Post.memory j dst dn
local notation "post" => Post.Read j dst d₀ d₁ dn
local notation "label" => ageAt j (cells h)
local notation "faceK" => (!r.k)
variable {book : Time → Sheet}
local notation "selling" => Sender (busy j.A) cells (Channel.tap a j r f) lo hi D q book
local notation "kept" => Channel.Covers a j r f w hi h

theorem fromRow (init : Initially a j r f lo hi) : Entry a j r f lo hi := by
  rcases init.2 with ⟨floor,n,rfl,valid,marks,ok,held⟩|ready
  case inr => exact ready
  have unit : H = 1 := by
    change (Eleven.upper a.layout.R j.n:Time) = 1
    rw [floor,Eleven.upper,Nat.cast_one]
  refine ⟨marks,ok,?_⟩
  intro t date first
  have eq : ⌊t⌋₊ = n := by
    apply le_antisymm _ (Nat.le_floor date.1)
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt zero_le).mpr
    rw [Nat.cast_succ]
    rcases first with rfl|⟨_,high⟩
    · exact lt_add_of_pos_right _ (by norm_num)
    rwa [unit] at high
  have same (i : ℤ) : j.h (cells i) t = j.h (cells i) n := by
    exact (j.gridline _ t).trans (by rw [eq])
  constructor
  · intro i on stamp word
    rw [same] at word
    exact valid _ on _ word
  intro i on
  exact (congrArg (Channel.tap a j r f i) (same i)).trans (held i on)

theorem emptyPast (entry : Entry a j r f lo hi) (positive : lo ≠ 0) :
    NoCarry (busy j.A) cells (Channel.tap a j r f) lo hi D q := by
  intro i on v u t low lt done call changed
  by_contra! late
  have dear : t < lo+H := call.short.trans_le (add_le_add_left late _)
  obtain ⟨_,_,before⟩ := entry
  exact changed (((before t ⟨low.trans lt.le,done⟩ (.inr ⟨positive,dear⟩)).2 i on).trans
    ((before v ⟨low,lt.le.trans done⟩ (.inr ⟨positive,lt.trans dear⟩)).2 i on).symm)


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
