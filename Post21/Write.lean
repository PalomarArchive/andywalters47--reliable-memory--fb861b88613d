module

public import Post21.Collar
public import Post21.Separate
public import Post21.Before
public import Post21.Vote

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
open Live.Desk Stage.Doom WorkBand.Loading WorkBand.Loading.Adj Stage.RecoveryWindow Spread Impact
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c : Time} {l : Fin 3} {m : ℕ} {dye : Bool}


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

theorem split (cluster : Cluster j o c t X z)
    (shield : Collar j o c t scar) (win : Prefix j o c z v u p)
    (stop : w ≤ t) (start : z+1000*j.s.high ≤ w)
    (line : MatureLine (g:=g) j o (z+1000*j.s.high) w dye)
    (late : ∀ i < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) w) :
    Duet.Letters (g:=g) j o w (inkAt j o w) scar := by
  have warm := win.warm
  have pay := win.pay
  have span := win.span
  have lower : c+2*j.s.high ≤ v := le_self_add.trans (win.begin.trans win.paid)
  have mark := line _ ⟨le_rfl,start⟩
  have pre := win.ink cluster (start.trans stop) mark
  obtain ⟨l,m,ne,cases⟩ := win.separate cluster (start.trans stop) mark pre
  have past : v+j.s.high < u := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt warm
  have space : u+20*j.s.high ≤ z := by
    rw [←pay]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have before : u ≤ w := le_self_add.trans (space.trans (le_self_add.trans start))
  have young : z+20*j.s.high ≤ z+288*j.s.high :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have inside : z+288*j.s.high < w :=
    lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) (Impact.positive j)) _) start
  have postSheet := lateSheet cluster stop start line
  have earlier (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o v u := by
    have paid : Splice.Survey j o v u := win.window.survey le_self_add
      (win.paid.trans ((le_self_add.trans past.le).trans le_self_add)) win.floor ((show u ≤ z+1000*j.s.high from le_self_add.trans (space.trans le_self_add)).trans span)
    obtain ⟨col,seen⟩ := paid.site (l:=(i:ℤ)) (by unfold innerAddr;omega)
    exact ⟨(pre i site).1,col,seen,(show u ≤ z+1000*j.s.high from le_self_add.trans (space.trans le_self_add)).trans span⟩
  have vz : v ≤ z := (le_self_add.trans past.le).trans (le_self_add.trans pay.le)
  have paid := postBank cluster (start.trans stop) (a:=z+20*j.s.high) le_rfl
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
  have safe : j.cleanStrip o i Curtain.radius c t := (shield.2 f away k).2
  have thread := flow mark site span (collarColumn mid safe lower (start.trans stop))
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
    exact seenAfter cluster ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans hr.1.le) (hr.2.trans stop) loc
  have applied (p : Fin 3) (use : p = l ∨ p = m) :
      ∃ a, Strand.Prepared (a:=A) j o w dye i p a := by
    rcases cases p use with older|later
    · obtain ⟨a,bound,band,sync⟩ := win.beforeRun past pre older
      refine ⟨a,⟨band.inside.trans_le before,?_,(collarColumn mid safe bound stop).2,
        band.low i site,late i site⟩,u,band,sync,same⟩
      intro τ here
      rcases le_total τ u with early|after
      · exact band.live τ ⟨here.1,early⟩ i site
      rcases le_total τ (z+1000*j.s.high) with left|right
      · obtain ⟨h,eq,_⟩ := thread.1 τ (past.trans_le after) left
        exact ⟨h,eq,thread.2 τ (past.trans_le after) left⟩
      exact postSheet τ ⟨(add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans right,here.2⟩ i site
    exact ⟨_,latePass cluster stop young inside postSheet late later site⟩
  obtain ⟨a,one⟩ := applied l (.inl rfl)
  obtain ⟨b,two⟩ := applied m (.inr rfl)
  rcases le_total b a with order|order
  · exact Strand.finish (a:=A) f k ne order one two
  exact Strand.finish (a:=A) f k ne.symm order two one


theorem Route.write (route : Route j e c X z x b)
    (shield : Collar j e.x c e.v scar)
    (quote : b = a+1200*halfRead j.s) (date : w+1033*halfRead j.s = b)
    (voted : Splice.Voted j e.x a w dye) : Duet.Letters (g:=g) j e.x w (inkAt j e.x w) scar := by
  have seed := route.seed quote date voted
  have stop := seed.stop
  have wide := Glass.Barrier.huge j
  have pos := Damage.positive j.s
  have far := route.far
  have start : z+1000*j.s.high ≤ w := by
    rify at wide pos far date ⊢;linarith only [wide,pos,far,date]
  have late := fun i site => (voted i site).2
  rcases latePivot route.cluster stop seed.past voted with line|⟨u,after,early,lo,sheet⟩
  · obtain ⟨v,u,p,win⟩ := route.beforeStrike (start.trans stop) (line _ ⟨le_rfl,start⟩)
    exact split route.cluster shield win stop start line late
  refine Impact.readTwo (dye:=dye) (r:=0) (s:=1) (by decide) ?_
  intro i site l _
  exact ⟨_,latePass route.cluster stop after early sheet late
    (fun k on => (lo k on).trans_le (Nat.le_add_right _ _)) site⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Post
