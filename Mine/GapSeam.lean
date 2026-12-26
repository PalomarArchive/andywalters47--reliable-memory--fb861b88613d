module

public import Mine.GapFrame
public import Mine.EndDuelProof
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! Adapted from CLAUDE_1's GapSeam and SeamsBrim. Sample both ladders all
the way through the last measured pitch, which may be an end cell. The
terminal sample never has to move. Its inward port suffices to charge the
meter. This avoids a separate bound on the penultimate cell. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

def NearBrimSeams : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∀ r' : Rims j.s, e.nearClear r' → 2 ≤ r'.L → r'.R+2 ≤ j.s.Q → (r'.L = 2 ∨ r'.R+2 = j.s.Q) →
      ∀ n < 1000, e.NearHeld r' a (slot j v n) →
      ∀ k, 21 ≤ k → k+23 ≤ j.s.Q → r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      ∃ t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r'), joint j.A e.y t k

/-- The rim comparison includes every opening with two free pitches on both sides. -/
theorem near_gaps_two (duel : EndDuel) : NearGaps := by
  intro g j init e _req i v a b r rem _tip dark r' cover l hr n idx held k lo hi kl kr row
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have len : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact cover m on (by omega) hit
  have short := r'.middle (by omega) (by omega)
  have width := short
  unfold delta at width
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r') v idx
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  have stop := long_split (j:=j) (u:=slot j v n) len short
  have open' : purged j.A (slot j v n)+349*j.s.high ≤ j.observeAt (slot j v n) r' :=
    le_self_add.trans stop
  have hk : k+1 < j.s.Q := by omega
  -- a pair k that is once joined makes the strike lit
  have met (t) (ht : t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r'))
      (meet : joint j.A e.y t k) : False := by
    refine dark (held.lit_of_joined q paid cover start last (fun ends => absurd ends (by omega))
      fun w hw m hm => ?_)
    by_cases eq : m = k
    · rw [eq]
      exact held.full.lock paid hk ht.1 (ht.2.trans hw.1) hw.2 meet
    exact row w ⟨open'.trans hw.1,hw.2⟩ m hm eq
  by_contra none
  have cut : ∀ t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r'),
      ¬joint j.A e.y t k := fun t ht meet => met t ht meet
  have alone := held.alone q cover (by omega) (by omega) len start last lo hi cut row
  have as : a ≤ purged j.A (slot j v n)+349*j.s.high :=
    le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      (le_self_add.trans (start.trans (le_self_add.trans le_self_add)))))
  have done := stop.trans (clip.trans last)
  have seen : e.planted r' a (purged j.A (slot j v n)+349*j.s.high+3590*j.s.high) :=
    fun n o t y => held.outside n o t ⟨y.1,y.2.trans (stop.trans clip)⟩
  have solo := alone.shorter le_rfl stop le_self_add
  have late := q.late_start paid init large
  have size := Stage.settled_width j large
  have wide : r'.L+1 ≤ r'.R := by unfold Rims.length at len; omega
  -- the rim bound, at every date of the slot
  have gap (t) (ht : t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.observeAt (slot j v n) r')) :
      |axis (plate j e.y t (k-armLen j k true))-axis (plate j e.y t (k+1+armLen j k false))| ≤
        ((armLen j k true+armLen j k false+1:ℕ):ℤ) := by
    have reachL : armLen j k true = min 62 k := rfl
    have reachR : armLen j k false = min 62 (j.s.Q-2-k) := rfl
    refine (q.near_gap paid cover wide (by omega) (by omega) size late
      (ht.2.trans (clip.trans last))
      (fun m o w y => held.outside m o w ⟨y.1,y.2.trans (ht.2.trans clip)⟩) ?_
      (by omega) (by omega) (by omega)).trans ?_
    · exact ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start).trans
        (le_self_add.trans (le_self_add.trans ht.1))
    omega
  have first : purged j.A (slot j v n)+349*j.s.high ∈
      Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.observeAt (slot j v n) r') := ⟨le_rfl,open'⟩
  have mid₁ : purged j.A (slot j v n)+349*j.s.high+3076*j.s.high ∈
      Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.observeAt (slot j v n) r') :=
    ⟨le_self_add,(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans stop⟩
  by_cases lips : 28 < (plate j e.y (purged j.A (slot j v n)+349*j.s.high) (r'.L-1)).age.on ∧
      28 < (plate j e.y (purged j.A (slot j v n)+349*j.s.high) r'.R).age.on
  · exact none ⟨purged j.A (slot j v n)+349*j.s.high,le_rfl,stop,.inl lips,gap _ mid₁⟩
  by_cases young : ∀ w ∈ Set.Ico (purged j.A (slot j v n)+349*j.s.high)
      (purged j.A (slot j v n)+349*j.s.high+2*j.s.high), ∀ m < j.s.Q, (plate j e.y w m).age.on < j.s.U-1
  · exact none ⟨purged j.A (slot j v n)+349*j.s.high,le_rfl,stop,.inr young,gap _ mid₁⟩
  -- the wrap case: a lip at age 28 or less
  have start₀ : v+22*j.s.high ≤ purged j.A (slot j v n)+349*j.s.high :=
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start).trans
      (le_self_add.trans le_self_add)
  exact q.near_no_young_lip duel paid cover l hr kl kr solo as start₀ done seen (by omega)
    (gap _ first) (gap _ mid₁)
theorem at_very_end : NearGaps := near_gaps_two endDuel

/-- In particular the original two-pitch opening condition holds without inputs. -/
theorem brim_joined : NearBrimSeams := by
  intro g j init e req i v a b r rem tip dark r' cover l h _ n idx held k lo hi kl kr row
  have one := near_clocks_of_gaps at_very_end
  by_contra! cut
  obtain ⟨s,first,stop,start₀,quiet,gap⟩ := one g j init e req rem tip dark r' cover l h n idx held k lo hi kl kr row
  have q := rem.toUrgent
  have len : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact cover m on (by omega) hit
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r') v idx
  have alone := held.alone q cover (by omega) (by omega) len start last lo hi cut row
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  have as : a ≤ s := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (start.trans (le_self_add.trans (le_self_add.trans first))))))
  have done := stop.trans (clip.trans last)
  have seen : e.planted r' a (s+3590*j.s.high) :=
    fun n o t y => held.outside n o t ⟨y.1,y.2.trans (stop.trans clip)⟩
  have solo := alone.shorter first stop le_self_add
  refine q.no_near_clock cover l h kl kr solo as done seen ⟨?_,quiet,gap⟩
  rcases start₀ with ⟨left,right⟩|young
  · exact q.near_young_of_lips cover l h kl kr solo as done seen left right
  exact young

/-- Interface for callers that previously supplied the two-pitch case. -/
theorem near_gaps_of (duel : EndDuel) (_ : NearBrimSeams) : NearGaps := near_gaps_two duel
end
end Gacs.Paper.Frontier.GTargets

#print axioms Gacs.Paper.Frontier.GTargets.near_gaps_two

#print axioms Gacs.Paper.Frontier.GTargets.at_very_end

#print axioms Gacs.Paper.Frontier.GTargets.brim_joined
