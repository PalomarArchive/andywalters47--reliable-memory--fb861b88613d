module

public import Post21.After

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

theorem seenAfter (cluster : Cluster j o c t X z)
    (after : z+20*j.s.high ≤ u) (stop : u ≤ t) (site : i < j.s.Q) :
    viewed j.A (pitch j o i) u := by
  have paid := postBank cluster stop after le_self_add
  exact (paid.check i site _ (by simp)).2 _ ⟨le_rfl,le_rfl⟩

theorem latePair {v₀ : Time} (cluster : Cluster j o c q X z)
    (after : z+20*j.s.high ≤ u) (endAt : v₀ ≤ q)
    (row : Wing.Band j o u v₀ dye l) :
    ∀ i, i+1 < j.s.Q → ∀ t, u+268*j.s.high ≤ t → t ≤ v₀ →
    let l := tickAt j (pitch j o i) t
    let h := tickAt j (pitch j o (i+1)) t
    (Rain.base j.s + 5 ≤ l ∨ Rain.base j.s + 5 ≤ h) →
    l ≤ h+1 ∧ h ≤ l+1 := by
  intro i next t lag stop
  have funds := Sprout.funds j
  obtain ⟨w,h⟩ := exists_add_of_le (le_add_self.trans lag : 268*j.s.high ≤ t)
  rw [add_comm] at h
  have late : u ≤ w := le_of_add_le_add_right (lag.trans h.le)
  have cover := postBank cluster (stop.trans endAt) (after.trans late)
    (h.le.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans
      (shortSpan j))))
  have gap : w+267*j.s.high < t := by
    conv => rhs;rw [h]
    have nz : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) nz) _
  have monitor (k : ℕ) (loc : k < j.s.Q) : Watched j (pitch j o k) o w t := by
    obtain ⟨c,reads⟩ := cover.site (l:=k) (by unfold innerAddr;omega)
    have bound := cover.span
    refine ⟨?_,c,reads,bound⟩
    intro v first done
    have past := late.trans (le_self_add.trans first.le)
    obtain ⟨m,addr,_⟩ := row.live v ⟨past,done.trans stop⟩ k loc
    exact ⟨m,addr,c.lifetime (z':=⟨pitch j o k,t⟩) done
      (fun q time => (row.live q ⟨past.trans time.1,time.2.trans stop⟩ k loc).1.live)
      first le_rfl (reads v ⟨le_self_add.trans first.le,done⟩) bound⟩
  obtain ⟨left,right⟩ := skew j funds next (monitor i (by omega)) (monitor _ next) gap le_rfl
  dsimp only [tickAt,Rain.clock]
  intro above
  omega

theorem lateSync (cluster : Cluster j o c t X z)
    (after : z+20*j.s.high ≤ u) (endAt : w ≤ t)
    (row : Wing.Band j o u w dye l) :
    Wing.Sync (a:=Ribbon.receiver305 g) j o u w l := by
  intro i site t here k lo _ born d h backward target
  change i < j.s.Q at site
  change j.s.Q ≤ k at lo
  change tickAt j (pitch j o i) t = Rain.turn j.s l + k at born
  have lag := Wing.long (Ribbon.receiver305 g) j row i site t here ((Nat.add_le_add_left lo _).trans born.ge)
  have big : Rain.base j.s + 5 ≤ Rain.turn j.s l + k := by have := (stages j.s).1;have := (extent j.s l).1;omega
  cases d
  · have pos := backward rfl
    have lim : i-1+1 = i := by omega
    have step := latePair cluster after endAt row (i-1) (by omega) t lag here.2
    rw [lim,born] at step
    exact (step (.inr big)).symm
  have step := latePair cluster after endAt row i target t lag here.2
  rw [born] at step
  exact step (.inl big)

theorem latePass (cluster : Cluster j o c t X z)
    (stop : w ≤ t) (after : z+20*j.s.high ≤ u) (early : u < w)
    (sheet : ∀ p ∈ Set.Icc u w, Cradle.Splice.Mark j o p dye (lossJ j.s))
    (late : ∀ i < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) w)
    (low : ∀ i < j.s.Q, posAge j (pitch j o i) u < Duet.launch j.s l)
    (site : i < j.s.Q) : Strand.Prepared (a:=Ribbon.receiver305 g) j o w dye i l u := by
  have band : Wing.Band j o u w dye l := by
    refine ⟨early,(mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans
      (le_add_self.trans after),sheet,?_,low,?_⟩
    · intro k loc v date
      exact seenAfter cluster (after.trans date.1) (date.2.trans stop) loc
    intro k loc
    have limit := (extent j.s l).2
    unfold Rain.turn Rain.width at limit
    unfold Duet.commit Duet.launch
    have := late k loc
    omega
  exact ⟨⟨early,fun p date => sheet p date i site,band.clear i site,low _ site,late _ site⟩,
    w,band,lateSync cluster after stop band,rfl⟩


end
end Gacs.Paper.Frontier.Cradle.Glass.Post
