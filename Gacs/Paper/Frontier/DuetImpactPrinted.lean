module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactSeparated

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- Two complete votes for each protected pitch. The passes
can be on opposite sides of the same direct strike. In that
case, retain the original physical register through the gap. -/
theorem splitPrint (shield : FirstShield (g:=g) j o t scar)
    (init : j.startBirth) (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (stop : w ≤ t) (start : z+1000*j.s.high ≤ w)
    (line : MatureLine (g:=g) j o (z+1000*j.s.high) w dye)
    (late : ∀ i < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) w) :
    Letters (g:=g) j o w (inkAt j o w) scar := by
  obtain ⟨v,u,floor,warm,pay,span⟩ := line.room init birth hit start stop
  have mark := line _ ⟨le_rfl,start⟩
  have pre := preInk birth hit floor warm pay span (start.trans stop) mark
  obtain ⟨l,m,ne,cases⟩ := separated birth hit floor warm pay span (start.trans stop) mark pre
  have past : v+j.s.high < u := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt warm
  have space : u+20*j.s.high ≤ z := by
    rw [←pay]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have before : u ≤ w := le_self_add.trans (space.trans (le_self_add.trans start))
  have young : z+20*j.s.high ≤ z+288*j.s.high :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have inside : z+288*j.s.high < w :=
    lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) (positive j)) _) start
  have postSheet := joinedSheet birth hit stop start line
  have earlier (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o v u := by
    obtain ⟨col,seen⟩ := sideColumn birth hit floor ((show u ≤ z+1000*j.s.high from le_self_add.trans (space.trans le_self_add)).trans (start.trans stop)) i site (.inl space)
    exact ⟨(pre i site).1,col,seen,(show u ≤ z+1000*j.s.high from le_self_add.trans (space.trans le_self_add)).trans span⟩
  have vz : v ≤ z := (le_self_add.trans past.le).trans (le_self_add.trans pay.le)
  have paid := post birth hit (start.trans stop) (a:=z+20*j.s.high) le_rfl
    (span.trans (add_le_add_left (vz.trans le_self_add) _))
  have later (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o (z+20*j.s.high) (z+1000*j.s.high) := by
    have view := paid.check i site (pitch j o i) (by simp)
    exact ⟨(flow mark site paid.span view).1,view.1,view.2,paid.span⟩
  intro f away k
  let A := Ribbon.receiver305 g
  let i := Scalar.index j.s f.val k.val
  have site : i < j.s.Q := Scalar.inside A.scale f k
  have mid : Stage.inside j.s i Curtain.radius := (shield.2 f away k).1
  have safe : j.cleanStrip o i Curtain.radius 0 t := (shield.2 f away k).2
  have thread := flow mark site span (cleanColumn mid safe floor (start.trans stop))
  have same : inkAt j o u = inkAt j o w := by
    have bridge : u ≤ z+1000*j.s.high := le_self_add.trans (space.trans le_self_add)
    obtain ⟨_,_,⟨held⟩⟩ := thread.1 u past bridge
    have gap : z+20*j.s.high+267*j.s.high < z+1000*j.s.high := by
      have pos := Impact.positive j
      rify at pos ⊢;linarith only [pos]
    have midTone := crossTone (Ridge.Sprout.funds j) earlier later warm gap site held
    have loc : 0 < j.s.Q := by have := (stages j.s).1;omega
    refine midTone.trans (columnTone start ?_ ?_)
    · intro r hr
      have live := (line r hr 0 loc).1
      exact ⟨live.live,live.former⟩
    intro r hr
    exact viewAfter birth hit ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans hr.1.le) (hr.2.trans stop) loc
  have applied (p : Fin 3) (use : p = l ∨ p = m) :
      ∃ a, Strand.Prepared (a:=A) j o w dye i p a := by
    rcases cases p use with older|later
    · obtain ⟨a,band,sync⟩ := beforeRun init birth hit space (before.trans stop) past pre older
      refine ⟨a,⟨band.inside.trans_le before,?_,(cleanColumn mid safe band.floor stop).2,
        band.low i site,late i site⟩,u,band,sync,same⟩
      intro τ here
      rcases le_total τ u with early|after
      · exact band.live τ ⟨here.1,early⟩ i site
      rcases le_total τ (z+1000*j.s.high) with left|right
      · obtain ⟨h,eq,_⟩ := thread.1 τ (past.trans_le after) left
        exact ⟨h,eq,thread.2 τ (past.trans_le after) left⟩
      exact postSheet τ ⟨(add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans right,here.2⟩ i site
    exact ⟨_,afterPass birth hit stop young inside postSheet late later site⟩
  obtain ⟨a,one⟩ := applied l (.inl rfl)
  obtain ⟨b,two⟩ := applied m (.inr rfl)
  rcases le_total b a with order|order
  · exact Strand.finish (a:=A) f k ne order one two
  exact Strand.finish (a:=A) f k ne.symm order two one

theorem Poll.warmAt (P : Poll (g:=g) j o z q a w dye) :
    a+267*j.s.high < w := by
  have pay := P.warm
  rw [mul_assoc] at pay
  have pos := positive j
  have wide := width j
  rify at pay pos wide ⊢;linarith only [pay,pos,wide]

theorem printed : Printed := by
  intro g j o y t z q a w d mask shield init birth hit qt P
  have openW : a+j.s.high < w := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt P.warmAt
  have stop := le_self_add.trans (P.paid.trans qt)
  have pos := positive j
  have wide := width j
  rcases P.gap with prior |later
  · have space : w+20*j.s.high ≤ z := by
      rw [mul_assoc] at prior
      rify at prior pos wide ⊢;linarith only [prior,pos,wide]
    have dry : Dry (g:=g) j o w :=
      fun p done => beforeDry birth hit ((add_le_add_left done _).trans space)
    obtain ⟨u,book,pair⟩ := studio init dry openW P.vote
    exact fun f _ k => Cradle.Glass.dated (Ribbon.receiver305 g) j book pair f k
  have start : z+1000*j.s.high ≤ w := by
    rw [mul_assoc] at later
    rify at later pos wide ⊢;linarith only [later,pos,wide]
  have late := fun i site => (P.vote i site).2
  rcases afterPivot birth hit stop openW P.vote with line|⟨u,after,early,lo,sheet⟩
  · exact splitPrint shield init birth hit stop start line late
  refine readTwo (dye:=d) (r:=0) (s:=1) (by decide) ?_
  intro i site l _
  exact ⟨_,afterPass birth hit stop after early sheet late
    (fun k on => (lo k on).trans_le (Nat.le_add_right _ _)) site⟩
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

