module

public import Crest23.Trial

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Crest
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain



open Onset

/-- A mark later than a loss on the same site would have to predate that loss. -/
theorem no_return (init : j.startBirth) (one : Debit.Loss j o i u v)
    (mark : Recall.Mark j o (pitch j o i) t k) (size : k+1000000000000000 < 2*j.s.Q)
    (short : t ≤ v+200000000000000*j.s.high) (after : v ≤ t)
    (safe : j.pitchGuard o v t) : False := by
  obtain ⟨_,_,old⟩ := mark.shortOrigin init size short after (safe _ one.site)
  exact one.gone old.home.2

/-- Every trial carries a mark back through the output of the one before it, so the sites alternate.
The third trial then returns to the first site, whose mark has to pass through the second trial.
All trials use only the dates supplied by the strip and the terminal cohort. -/
theorem twice (f : Onset.Strip j e b z q) (route : Spring.Route j e c X z x b)
    (no : ∀ p, b ≤ p → RecentStamp j e.x p e.v → False)
    (cold : ¬fullHeat j e.x ⌈Onset.start j q⌉₊)
    (long : b+9000000*halfRead j.s < e.v)
    (early : q ≤ b+7000*halfRead j.s) : False := by
  let W := Onset.start j q+2*j.s.high
  have pos := Damage.positive j.s
  have unit := Shoulder.unit j
  have wide := Span.wide j
  have first : Onset.start j q+1 ≤ W := by
    unfold W
    rify at unit ⊢;linarith only [unit]
  have bound : W ≤ b+8000*halfRead j.s := by
    unfold W Onset.start
    rify at early pos unit wide ⊢;linarith only [early,pos,unit,wide]
  have ready : W ≤ b+2000000*halfRead j.s := by
    rify at bound pos wide ⊢;linarith only [bound,pos,wide]
  have width := stockWidth j
  have fit {n : ℕ} (small : n ≤ j.s.Q+1000000000000000) : max n j.s.Q+1000000000000000 < 2*j.s.Q := by
    omega
  obtain ⟨i₁,u,T,m,n₁,one,Wm,mu,stop,_,_⟩ := trial f route no cold long first ready
  have WT := Wm.trans (mu.trans one.read.before.le)
  have room : T ≤ b+2000000*halfRead j.s := by
    rify at bound stop pos wide ⊢;linarith only [bound,stop,pos,wide]
  obtain ⟨i₂,s,v,p,n₂,two,start,ps,limit,back,mark⟩ := trial f route no cold long (first.trans WT) room
  have Tv := start.trans (ps.trans two.read.before.le)
  have room₂ : v ≤ b+2000000*halfRead j.s := by
    rify at bound stop limit pos wide ⊢;linarith only [bound,stop,limit,pos,wide]
  obtain ⟨i₃,r,z',q',n₃,three,start₃,qr,limit₃,back₃,mark₃⟩ :=
    trial f route no cold long (first.trans (WT.trans Tv)) room₂
  have warm := f.warm.trans (show q+1 ≤ T from
    le_self_add.trans (le_self_add.trans (first.trans WT)))
  have done₃ : r ≤ e.v := by
    apply le_trans (three.read.before.le.trans limit₃)
    apply le_trans _ long.le
    rify at room₂ pos wide ⊢;linarith only [room₂,pos,wide]
  have sv := two.read.before.le
  have vr := start₃.trans qr
  have safe {x y : Time} (lo : T ≤ x) (hi : y ≤ r) : j.pitchGuard e.x x y :=
    Break.pitch_guard f.clear (warm.trans lo) (hi.trans done₃)
  have ne₁ : i₂ ≠ i₁ := by
    rintro rfl
    exact no_return f.init one (mark _ two.site n₂ 1 (by omega) (Recall.from_loss two)) (fit (by omega))
      (by rify at back pos ⊢;linarith only [back,pos]) start (safe le_rfl (ps.trans (sv.trans vr)))
  have ne₂ : i₃ ≠ i₂ := by
    rintro rfl
    exact no_return f.init two (mark₃ _ three.site n₃ 1 (by omega) (Recall.from_loss three)) (fit (by omega))
      (by rify at back₃ pos ⊢;linarith only [back₃,pos]) start₃ (safe Tv qr)
  have same : i₃ = i₁ := by omega
  subst same
  have quick : v ≤ s+j.s.high := two.read.short.le
  -- the mark of the third trial at the call of the second loss
  obtain ⟨n,cap,old⟩ := (mark₃ _ three.site n₃ 1 (by omega) (Recall.from_loss three)).shortOrigin
    f.init (l:=s) (fit (by omega)) (by rify at back₃ quick pos ⊢;linarith only [back₃,quick,pos]) (sv.trans start₃)
    (safe (start.trans ps) qr _ three.site)
  exact no_return f.init one (mark _ three.site n₃ n (by omega) old) (fit (by omega))
    (by rify at back pos ⊢;linarith only [back,pos]) start (safe le_rfl (ps.trans (sv.trans vr)))
end
end Gacs.Paper.Frontier.Cradle.Glass.Crest
