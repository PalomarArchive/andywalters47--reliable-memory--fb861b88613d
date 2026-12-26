module

public import Lantern23.Local

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Live.Parity Template
open scoped Classical Control Template.Eval
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {r : Row j e} {h t V : Time} {i : ℕ} {k : Fin 3}
  {p : Slot r init} {q : Duet.Any.Record p.p k}
open HighSea.ReadEnd
namespace Relay
open Control.Lantern
open Control (Follows fieldPort growPhase)
variable {x : Option Bool} {y m n : Bool} {I : ℕ → Prop}

theorem anchors (p : Slot r init) :
    ∃ m n, (∀ i, patch j.s m i → clear p.p i) ∧ clear p.p (centerAt j.s (!m) n) := by
  have Q := Duet.FirstInk.stockWidth j
  let A := j.s.Q / 2 - 3600000000
  let B := j.s.Q / 2 - 1200000000
  let C := j.s.Q / 2 + 1200000000
  let D := j.s.Q / 2 + 3600000000
  have start (i : ℕ) (low : A ≤ i) (up : i ≤ D) : Stage.inside j.s i Curtain.radius := by
    unfold A at low;unfold D at up
    unfold Stage.inside Curtain.radius Twelve.reach Twelve.delta
    omega
  obtain ⟨z,box⟩ := Curtain.cover p.p
  have sep (i k : ℕ) (low : A ≤ i) (up : k ≤ D) (wide : i+2400000000 ≤ k)
      (miss : ¬ clear p.p i) : clear p.p k := by
    have left := start i low (by omega)
    have right := start k (by omega) up
    have fail : ¬j.cleanStrip p.p.y i Curtain.radius p.p.u p.p.v := fun q => miss ⟨left,q⟩
    unfold Stage.cleanStrip at fail
    push Not at fail
    obtain ⟨x,xp,t₀,d₀,broken⟩ := fail
    have bk := box x ⟨Nat.lt_of_succ_lt (around.inner left xp).2,t₀,d₀,broken⟩
    refine ⟨right,?_⟩
    intro y yp t₁ d₁
    by_contra wrong
    have byy := box y ⟨Nat.lt_of_succ_lt (around.inner right yp).2,t₁,d₁,wrong⟩
    unfold Stage.around Curtain.radius Twelve.reach Twelve.delta at xp yp
    omega
  by_cases both : ∀ i, patch j.s false i → clear p.p i
  · by_cases c : clear p.p C
    · exact ⟨false,false,both,c⟩
    exact ⟨false,true,both,sep C D (by unfold A C;omega) le_rfl
      (by unfold C D;omega) c⟩
  push Not at both
  obtain ⟨i,⟨l,t⟩,bad⟩ := both
  have right : ∀ k, patch j.s true k → clear p.p k := by
    intro k hk
    exact sep i k l hk.2 (by have f : C ≤ k := hk.1; change i ≤ B at t; unfold C at f;unfold B at t;omega) bad
  by_cases a : clear p.p A
  · exact ⟨true,false,right,a⟩
  exact ⟨true,true,right,sep A B le_rfl (by unfold B D;omega)
    (by unfold A B;omega) a⟩

theorem coversPair (s : Level) (m n : Bool) : Covers s (patch s m) m n := by
  intro i inside b k edge move
  unfold patch at inside ⊢
  cases n <;> cases b <;> simp only [HighSea.ReadEnd.next,toward,Bool.false_eq_true,ite_false,ite_true] at edge move <;> omega

theorem entry (band : HighSea.ReadEnd p h V)
    (pay : Paid p.s) (written : Shown p.s) (law : Written j)
    (allow : Allowed x y) (bit : castBit x (Eval.marked (j.U.Tr p.f.vote.arg).1) = y) :
    Supplies p h V (fun d => display x d = y) := by
  obtain ⟨k,q,agree⟩ := voices p.fits pay
  obtain ⟨a,b,both,third⟩ := anchors p
  have first : centerAt j.s a false ≤ centerAt j.s a true := by
    cases a
    · change j.s.Q/2 - 3600000000 ≤ j.s.Q/2 - 1200000000
      omega
    change j.s.Q/2 + 1200000000 ≤ j.s.Q/2 + 3600000000
    omega
  have within (n : Bool) : patch j.s a (centerAt j.s a n) := by
    cases n
    · exact ⟨le_rfl,first⟩
    exact ⟨first,le_rfl⟩
  have on {i : ℕ} (c : clear p.p i) : i < j.s.Q :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_lt c.1.2)
  have protect := sheltered band agree written both (protectedPatch law bit allow (coversPair j.s a))
  have source (n : Bool) := protect (centerAt j.s a n) (within n)
  have alone : Covers j.s (fun i => i = centerAt j.s (!a) b) (!a) b := by
    intro i hi dir k e towardK
    cases dir <;> simp only [toward, Bool.false_eq_true,ite_false,ite_true] at towardK <;> omega
  have other := sheltered band agree written (fun i (eq : i = centerAt j.s (!a) b) => eq.symm ▸ third)
    (relay law bit alone) _ rfl
  let key : Fin 3 → Bool × Bool := ![(a,false),(a,true),(!a,b)]
  let L (t : Fin 3) := carrier (j:=j) x y (key t).1 (key t).2
  let idx (t : Fin 3) := centerAt j.s (key t).1 (key t).2
  refine ⟨L,idx,idx 0,?_,on (both _ (within false)),?_,?_,?_,?_⟩
  · intro t
    fin_cases t
    · exact on (both _ (within false))
    · exact on (both _ (within true))
    exact on third
  · intro t
    fin_cases t
    · exact fun u du => (source false u du).1
    · exact fun u du => (source true u du).2.1
    exact other
  · exact fun u du => (source false u du).2.2
  · exact fun t => laneMoves law x y (key t).1 (key t).2
  intro i pos l d step gate
  exact physicalMove law allow a b _ i pos l d step ⟨gate 0,gate 1,gate 2⟩

theorem settled (p : Slot r init) (pay : Paid p.s) (written : Shown p.s) (law : Written j)
    (hot : j.s.process+1000000000000000*j.s.Q < (j.data r.y r.T).core.val.age.val) :
    ¬Mismatch r p := by
  intro hit
  obtain ⟨h,band⟩ := HighSea.readEnd p hit.1 hot
  apply band.noMismatch rfl _ hit
  intro off
  exact entry (x:=some r.d) band pay written law (.inr rfl) (by simp [castBit, Eval.marked,off])

#print axioms settled
end Relay
end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
