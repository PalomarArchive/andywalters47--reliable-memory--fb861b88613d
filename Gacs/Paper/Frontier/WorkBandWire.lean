module

public import Gacs.Paper.Frontier.WorkBandRoute

/-! §§18,19.5. At each real call, trace the left input back to its
last actual writer. The sender is at most two ages earlier or one
later. The finite cone terminates exactly at its prescribed argument
address, allowing unequal dwell times and arbitrary old transfer bits. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


abbrev links (j : Stage D δ) := geometry D.toTower j.n
abbrev getPins (j : Stage D δ) (o : ℤ) (i : ℕ) (t : Time) (l : Bool) :=
  socket D.toTower j.n (j.h (point j o i) t) l

/-- Only the single local tap of the selected word matters. -/
def Feeds (j : Stage D δ) (o : ℤ) (lo hi : Time) (r : Fin 3) (a : Ten.Input j.U.S) :=
  ∀ k, k < 3*(links j).word → ∀ u ∈ Set.Icc lo hi,
    wedge j.s r (links j) k ((links j).hops k) (heightAt j o (k%(links j).word) u) →
    ∀ l, (links j).tap k (getPins j o (k%(links j).word) u l) =
      Nine.bitAt (argBits D.toTower j.n a) k

namespace Pass
variable {B : Prop} (g : Pass j o lo hi pivot r B)
include g
variable (fee : launchRoom j o lo r)
include fee

theorem preceding {d : ℕ} (on : i < j.s.Q) (pos : 0 < i) (inside : u ∈ Set.Icc lo hi)
    (high : sendAge j.s r ≤ heightAt j o i u)
    (lane : wedge j.s r (links j) k d (heightAt j o i u)) :
    ∃ t ∈ Set.Icc lo hi, Gap15.producedAt j.A (point j o (i-1)) t u ∧
      wedge j.s r (links j) k (d+1) (heightAt j o (i-1) t) := by
  have prev : i-1 < j.s.Q := by omega
  have whole := (g.passage.strip.rows u inside).2.1
  have up : heightAt j o i u ≤ heightAt j o (i-1) u + 1 :=
    pitch_distance (s:=j.s) (n:=1) whole prev i on (by omega) (by omega)
  have down : heightAt j o (i-1) u ≤ heightAt j o i u + 1 :=
    pitch_distance (s:=j.s) (n:=1) whole on (i-1) prev (by omega) (by omega)
  have early := fee (i-1) prev
  have unit := (interval j.s r g.passage.room).2.2.2
  unfold sendAge Desk.begin at high
  unfold threshold at early
  obtain ⟨t,l,e,call,old⟩ := g.passage.previous prev inside.1 inside.2 (by omega)
  have last := e.trans inside.2
  have warm := g.passage.thawed fee prev l last (by unfold threshold;omega)
  have mono : heightAt j o (i-1) t ≤ heightAt j o (i-1) u :=
    g.passage.strip.monotone prev warm.le e inside.2
  exact ⟨t,⟨l,last⟩,call,toLeft lane (by omega) (mono.trans down)⟩

theorem signal {a : Ten.Input j.U.S} {d : ℕ}
    (eq : Equipped D.toTower v) (input : Feeds j o lo hi r a)
    (active : k < 3*(links j).word)
    (slot : i + d = (links j).base + k) (after : d ≤ (links j).hops k)
    (inside : u ∈ Set.Icc lo hi) (out : t ∈ Set.Icc lo hi)
    (call : Gap15.producedAt j.A (point j o i) u t)
    (lane : wedge j.s r (links j) k d (heightAt j o i u)) :
    (cable D.toTower j.n (j.h (point j o i) t)).1 =
      Nine.bitAt (argBits D.toTower j.n a) k := by
  obtain ⟨reach,budget⟩ := cost eq j.n a
  change (links j).reach < j.s.Q at reach
  unfold Geometry.reach at reach
  induction i using Nat.strong_induction_on generalizing u t d with
  | ind i ih =>
    have on : i < j.s.Q := by omega
    obtain ⟨_,lo₀,hi₀,which⟩ := travel g.passage.room budget active after lane
    obtain ⟨l,left,h⟩ := g.written fee eq a on inside out lo₀ hi₀.le call
    rw [h]
    change (links j).relay i _ _ = _
    rw [Geometry.relay,which]
    have endAt := (links j).source k
    by_cases hit : i = k%(links j).word
    · rw [ite_eq_left hit]
      have last : d = (links j).hops k := by
        have bound : (links j).hops k ≤ (links j).base + k := Nat.sub_le _ _
        omega
      subst i d
      exact input k active u inside lane l
    rw [ite_eq_right hit]
    have pos : 0 < i := by omega
    rw [show (socket D.toTower j.n (j.h (point j o i) u) l).left = l from rfl,
      left pos]
    obtain ⟨w,e,step,atW⟩ := g.preceding fee on pos inside lo₀ lane
    exact ih (i-1) (by omega) (by omega) (by omega) e inside step atW

end Pass
end
end Gacs.Paper.Frontier.WorkBand
