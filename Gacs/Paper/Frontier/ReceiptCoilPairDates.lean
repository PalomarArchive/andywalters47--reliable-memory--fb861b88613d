module

public import Gacs.Paper.Frontier.ReceiptCoilPairPin

/-! §18.4. Charge the actual distance. No hot stamp can occupy a mobile slot before the local age that issues it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => Channel.row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s

variable {x z v : Time} {h : ℤ}
local notation "H" => j.s.high
local notation "D" => (r.L:ℤ)

theorem ticketPaid (s : Level) (m : ℤ) (x : Time) :
    x ≤ raisedAt s x ∧ raisedAt s x ≤ offerBy m (raisedAt s x) s.high ∧
    offerBy m (raisedAt s x) s.high ≤ ticket s m x :=
  ⟨le_self_add,le_self_add,le_self_add⟩

theorem ticketGE (s : Level) (m : ℤ) (x : Time) : x ≤ ticket s m x :=
  (ticketPaid s m x).1.trans ((ticketPaid s m x).2.1.trans (ticketPaid s m x).2.2)

theorem pairCost (s : Level) (r : Line) (z : Time) (short : r.L ≤ s.Q) :
    pairBy s (r.q s) z ≤ z+8230*(s.Q:Time)*s.high := by
  have room : ((r.q s).toNat:Time) ≤ 2*(s.Q:Time) := by
    exact_mod_cast (show (r.q s).toNat ≤ 2*s.Q by unfold Line.q;omega)
  have size : (1:Time) ≤ s.Q := by
    exact_mod_cast (show 1≤s.Q by have := (stages s).1;omega)
  have space : s.high ≤ (s.Q:Time)*s.high := by
    simpa using mul_le_mul_of_nonneg_right size (zero_le : (0:Time) ≤ s.high)
  calc
    _ = z+6000*(s.Q:Time)*s.high + 1114*((r.q s).toNat:Time)*s.high+s.high := by
      simp only [pairBy,ticket,raisedAt,offerBy,levelAt,readyAt]
      ring
    _ ≤ z+6000*(s.Q:Time)*s.high + 1114*(2*(s.Q:Time))*s.high+(s.Q:Time)*s.high := by gcongr
    _ = z+8229*(s.Q:Time)*s.high := by ring
    _ ≤ _ := by gcongr; norm_num

structure Span (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (j : Stage a.design δ) (r : Line) (f : Live.Field) (lo hi z : Time) (h : ℤ) : Prop where
  route : Channel.Route a j r f lo hi
  entry : Entry a j r f lo hi
  price : Price a j r f lo hi
  wire : f = .util → Channel.Connected a j r lo hi
  young : ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → ∀ u ∈ Set.Icc lo hi,
    ageAt j (r.site i) u < j.s.growing
  quick : ∀ i, (r.L:ℤ) ≤ i → i < r.q j.s → Quick j.A (r.site i) lo hi
  early : lo+2*j.s.high ≤ z
  free : Channel.row a j r f z (r.q j.s-1)=none
  live : z ≤ hi
  on : (r.L:ℤ) ≤ h
  short : h < r.q j.s
  steady : ∀ m n, lo ≤ m → m ≤ n → n ≤ hi →
    ageAt j (r.site h) m ≤ ageAt j (r.site h) n

variable (b : Span a j r f lo hi z h)
include b

theorem Span.active : lo+H ≤ z := by
  have e := b.early
  rw [two_mul,←add_assoc] at e
  exact le_self_add.trans e

theorem Span.start : lo ≤ z := le_self_add.trans b.active

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

