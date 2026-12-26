module

public import Gacs.Paper.S17.DutyLine
public import Gacs.Paper.S17.Lend

/-! 17.2 → Backing. Convert the physical positions of the retained rear line to the masked views used by Watch-depth. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

/-- An intact guarded pair at the nominal spacing appears in both
of the corresponding fields of the physical portal. -/
theorem actual_pair {portal : Portal s A.M}
    (actor : ∀ z, (portal.repair z).toActor = A.F z)
    (g : Ground A) (test : guard A.M A.h x b true)
    (link : Gap15.neighborsAt A x j b) :
    paired (repairCells (localView portal A.h x b)) j ∧
      (localView portal A.h x b).side j = portal.repair (A.h (near A x j) b) := by
  have side : giver A.M x (!j) = near A x j := by rw [giver,Bool.not_not]; rfl
  have visible : seenLetter A.M.L (A.h (giver A.M x (!j)) b) := by
    rw [side]
    exact g.letters _ link.2.1
  obtain ⟨letter,pos⟩ := bid_seen (p:=portal) g.regular (Or.inl rfl) test
    (g.letters _ link.1).1 visible
  rw [Bool.not_not,side] at letter
  rw [Bool.not_not] at pos
  refine ⟨⟨pos.mpr ⟨rfl,by rw [side]; exact g.fitting _ _ link.2.2.2.1⟩,?_⟩,letter⟩
  change siblings (portal.repair (A.h x b)).toActor.toCell
    ((localView portal A.h x b).side j).toActor.toCell j
  rw [letter,actor,actor]
  exact link

/-- The rear observations required for Δ updates never look off the
true opposite end of the colony. -/
theorem Rims.open_rear (r : Rims s) (h : i < r.length) {n : ℕ} (l : n < delta) :
    (r.behind i n:ℤ) ≠ endAddr s (!r.rightward) := by
  have bound := r.staffed h
  cases j : r.rightward <;> simp [Rims.behind,endAddr,j] at bound ⊢ <;> omega

/-- Every observation in a complete physical turn occurs before the
retention deadline and after the activation of its donor. -/
theorem turn_range (A : Scene s S D) (a : Time) (i : ℕ)
    (l : preparedAt A a i ≤ b) (e : b ≤ testedUntil A a i) :
    rounds A a i ≤ b ∧ b ≤ rounds A a (i+1) :=
  ⟨le_self_add.trans l,e.trans (le_self_add.trans (advance_clock A a i).symm.le)⟩


set_option maxHeartbeats 1800000 in
/-- Both orientations earn the threshold from the 21 tested rear rows.
The stored depth of the last pitch is not a credit input. -/
theorem rear_credit {p : Portal s A.M} {c g : Time}
    (ground : Ground A) (actor : ∀ z, (p.repair z).toActor = A.F z) (turn : i < rim.length)
    (aligned : ∀ k < s.Q, ∀ t ∈ Set.Icc c g, member A (baseAt A o k) t →
      (A.F (A.h (baseAt A o k) t)).addr.val = (k:ℤ))
    (inspect : ∀ n < delta, ∀ t ∈ Set.Icc c g, guard A.M A.h (baseAt A o (rim.behind i n)) t true)
    (behind : ∀ t ∈ Set.Icc c g, ∀ n < delta, rearRow A o rim i n t) :
    ReadyCredit p A.h (rim.point A o i) c g := by
  intro C write b start fin edge
  let line (n) := baseAt A o (rim.behind i n)
  have beg : line 0 = rim.point A o i := by simp [line,Rims.behind,Rims.point,baseAt]
  have near : closeRim s (rim.addr i : ℤ) := by
    have mem : member A (rim.point A o i) b := by
      rw [←beg]
      exact (behind b ⟨le_self_add.trans start,fin⟩ 0 (by decide)).1
    have at₀ := aligned _ (rim.on_grid turn) b ⟨le_self_add.trans start,fin⟩ mem
    change closeRim s (p.repair _).toActor.addr.val at edge
    rw [actor] at edge
    exact at₀ ▸ edge
  have direct (n : ℕ) (short : n < delta) :
      if !rim.rightward then (rim.behind i n:ℤ) < center s else center s ≤ (rim.behind i n:ℤ) := by
    have room := (stages s).1
    have limit := rim.ends
    have trail := turn
    have delta₀ : delta = 21 := rfl
    unfold closeRim at near
    unfold Rims.length at trail
    unfold Rims.addr at near
    unfold Rims.behind Rims.addr
    cases way : rim.rightward
    · simp only [way,Bool.false_eq_true,ite_false,Bool.not_false,ite_true] at near ⊢
      unfold Rims.rightward at way
      split at way <;> try contradiction
      unfold center at *
      omega
    · simp only [way,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] at near ⊢
      unfold Rims.rightward at way
      split at way <;> try contradiction
      unfold center at *
      omega
  have each : ∀ t : ℕ, t ≤ 38 → ∀ n, n < delta → t+n ≤ 38 →
      ∀ v, c+(t:Time)*(2*A.M.P.upper) ≤ v → v ≤ g → t ≤ C (A.h (line n) v) := by
    intro t
    induction t with
    | zero => intro _ n _ _ v _ _; exact Nat.zero_le _
    | succ t ih =>
      intro cap n short span v start₁ end₁
      have run : IntervalChecks A.M A.h (line n) c g :=
        ⟨ground.tests,ground.regular.right,ground.regular.finite,
          fun t x y => (ground.letters _ (behind t ⟨x,y⟩ n short).2.2.2.1).1,
          fun t x y => inspect n short t ⟨x,y⟩⟩
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at start₁
      obtain ⟨u,cu,uv,lag,read⟩ := face_read run
        ((add_le_add_left le_self_add _).trans start₁) end₁
      have ready := le_of_add_le_add_right (start₁.trans lag.le)
      have own := ih (by omega) n short (by omega) u ready (uv.trans end₁)
      have rear : t ≤ max 17 (C (A.h (line (n+1)) u)) := by
        by_cases small : t ≤ 17
        · exact small.trans (le_max_left _ _)
        have delta₀ : delta = 21 := rfl
        exact (ih (by omega) (n+1) (by omega) (by omega) u ready (uv.trans end₁)).trans (le_max_right _ _)
      have now : u ∈ Set.Icc c g := ⟨cu,uv.trans end₁⟩
      obtain ⟨hi,hj,same,link⟩ := behind u now n short
      have ok := (actual_pair actor ground (inspect n short _ now) link).1
      have addr := aligned _ (rim.enough turn short.le) u now hi
      have peer : Ten.shift (line n) (!rim.rightward) A.M.B = line (n+1) := same
      have w := write (atTime A.h u) (line n) _ (!rim.rightward)
        (run.occupied _ cu now.2) read
        (by change (p.repair _).toActor.kind = _; rw [actor]; exact hi)
        (by rw [actor]; exact (behind v ⟨cu.trans uv,end₁⟩ n short).1) ok
        (by rw [actor,peer]; exact hj)
        (by change if !rim.rightward then (p.repair (A.h (line n) u)).toActor.addr.val < center s
              else center s ≤ (p.repair (A.h (line n) u)).toActor.addr.val
            rw [actor]; dsimp only [line]; rw [addr]; exact direct n short)
      rw [peer] at w
      change min 38 (min (C (A.h (line n) u)+1) (max 17 (C (A.h (line (n+1)) u))+1)) ≤ _ at w
      exact le_trans (le_min cap (le_min (Nat.succ_le_succ own) (Nat.succ_le_succ rear))) w
  rw [←beg]
  exact each 38 le_rfl 0 (by decide) (by decide) _ (by norm_num; convert start using 1; ring) fin

namespace DutyLine
variable {portal : Portal s A.M} (k : DutyLine f portal o rim a d)
    (turn : i < rim.length) (ready : workingAt A o rim a i) (gap : missingAt A o rim a i)
include k turn ready

include gap
/-- Every member behind the donor is tested and braced on both sides at each date
of the turn. The last one may instead be the rear end of the colony. -/
theorem line_braced {n : ℕ} (short : n < delta)
    (far : ∀ {b}, rounds A a i ≤ b → b ≤ rounds A a (i+1) → rearLast A o rim i b)
    (l : rounds A a i ≤ b) (e : b ≤ rounds A a (i+1)) :
    member A (baseAt A o (rim.behind i (n+1))) b ∧
      guard A.M A.h (baseAt A o (rim.behind i (n+1))) b true ∧
      braced (neighborsAt A (baseAt A o (rim.behind i (n+1))) b) := by
  have last := (earlier A a turn).trans k.enough
  obtain ⟨_,y₀,reach,link⟩ := k.behind turn ready gap l e short
  have stop := far l e
  have check : guard A.M A.h (baseAt A o (rim.behind i (n+1))) b true := by
    rcases Nat.lt_or_ge (n+1) delta with h|h
    · exact k.inspect i turn (n+1) h b l e
    · rw [show n+1 = delta by omega]
      exact stop.1
  have next : (rim.behind i (n+1):ℤ) ≠ endAddr s (!rim.rightward) →
      rearRow A o rim i (n+1) b := by
    intro inner
    rcases Nat.lt_or_ge (n+1) delta with h|h
    · exact k.behind turn ready gap l e h
    · have eq : n+1 = delta := by omega
      rw [eq] at inner ⊢
      exact stop.2 inner
  have back : near A (baseAt A o (rim.behind i (n+1))) (!(!rim.rightward)) =
      baseAt A o (rim.behind i n) := by
    have h := Gap15.back_site A (baseAt A o (rim.behind i n)) (!rim.rightward)
    rw [reach] at h
    exact h
  refine ⟨y₀,check,braced_of_links k.ground check ?_⟩
  intro j
  by_cases dir : j = !rim.rightward
  · subst j
    by_cases inner : (rim.behind i (n+1):ℤ) = endAddr s (!rim.rightward)
    · right
      have iq := rim.enough turn (Nat.succ_le_of_lt short)
      have id₀ := k.steady.aligned _ iq b (le_self_add.trans l) (e.trans last) y₀
      have pos := (stages s).1
      rw [endCell,index,id₀,inner,Int.emod_eq_of_lt (by unfold endAddr; split <;> omega)
        (by unfold endAddr; split <;> omega)]
    · obtain ⟨_,w₀,reach₀,link₀⟩ := next inner
      exact .inl ⟨link₀,by rw [reach₀]; exact w₀⟩
  have dir' : j = !(!rim.rightward) := by
    cases m : rim.rightward <;> cases j <;> simp [m] at dir ⊢
  rw [dir']
  left
  refine ⟨?_,by rw [back]; exact (k.behind turn ready gap l e short).1⟩
  unfold Gap15.neighborsAt
  rw [back]
  unfold Gap15.neighborsAt at link
  rw [reach] at link
  exact Thirteen.swap _ _ _ link

/-- From the second upper period of the turn no member behind the donor announces
its own death. -/
theorem awake {n : ℕ} (short : n < delta)
    (far : ∀ {b}, rounds A a i ≤ b → b ≤ rounds A a (i+1) → rearLast A o rim i b)
    (l : rounds A a i + 2*A.M.P.upper ≤ b) (e : b ≤ rounds A a (i+1)) :
    (A.F (A.h (baseAt A o (rim.behind i (n+1))) b)).dying.self = false :=
  awake_of_braced k.life k.ground
    (fun _ lo hi => k.line_braced turn ready gap short far lo hi) l e

/-- The required physical backing follows from the existing line
of members at each date. Their initial displayed depths play no role.
The line lends its depth from the second upper period of the turn. -/
theorem rear_between
    (far : ∀ {b}, rounds A a i ≤ b → b ≤ rounds A a (i+1) → rearLast A o rim i b)
    (start : rounds A a i + 2*A.M.P.upper ≤ u)
    (stop : v ≤ rounds A a (i+1)) :
    Backing portal A.h (rim.point A o i) (!rim.rightward) u v := by
  let line := fun n => baseAt A o (rim.behind i n)
  have last := (earlier A a turn).trans k.enough
  have bounds (b) (l : u ≤ b) (h : b ≤ v) :=
    And.intro ((le_self_add.trans start).trans l) (h.trans stop)
  refine ⟨line,?_,?_⟩
  · have z : rim.behind i 0 = rim.addr i := by simp [Rims.behind]
    simp only [line,z]
    rfl
  intro n short
  have iq := rim.enough turn short.le
  have sight (b) (l : u ≤ b) (h : b ≤ v) :=
    k.inspect i turn n short b (bounds b l h).1 (bounds b l h).2
  have live (b) (l : u ≤ b) (h : b ≤ v) :=
    k.behind turn ready gap (bounds b l h).1 (bounds b l h).2 short
  refine ⟨⟨k.ground.tests,k.ground.regular.right,k.ground.regular.finite,
    fun b l h => (k.ground.letters _ (live b l h).2.2.2.1).1,sight⟩,?_⟩
  intro b l h
  obtain ⟨active,_,same,paired₀⟩ := live b l h
  obtain ⟨pair,read⟩ := actual_pair k.actor k.ground (sight b l h) paired₀
  rw [same] at read
  refine ⟨lends_of_awake k.actor ⟨pair,?_⟩ read
    (k.awake turn ready gap short far (start.trans l) (h.trans stop)),read⟩
  have ord := bounds b l h
  have id₀ := k.steady.aligned _ iq b (le_self_add.trans ord.1) (ord.2.trans last) active
  change ¬endCell (!rim.rightward) (portal.repair (A.h _ _)).toActor.toHead
  rw [k.actor,endCell,index,id₀,Int.emod_eq_of_lt (by omega) (by omega)]
  exact rim.open_rear turn short

/-- In particular it supplies all the checks in the ordinary offer window. -/
theorem rear
    (far : ∀ {b}, rounds A a i ≤ b → b ≤ rounds A a (i+1) → rearLast A o rim i b) :
    Backing portal A.h (rim.point A o i) (!rim.rightward)
    (preparedAt A a i) (testedUntil A a i) :=
  k.rear_between turn ready gap far
    (by rw [preparedAt]; gcongr; norm_num)
    (le_self_add.trans (advance_clock A a i).symm.le)

/-- The donor itself is tested and observes its rear at each date of the turn. -/
theorem rear_seen (l : rounds A a i ≤ b) (e : b ≤ rounds A a (i+1)) :
    guard A.M A.h (rim.point A o i) b true ∧
      observesRear (localView portal A.h (rim.point A o i) b) (!rim.rightward) := by
  have site : baseAt A o (rim.behind i 0) = rim.point A o i := by
    simp [Rims.behind,Rims.point,baseAt]
  have last := (earlier A a turn).trans k.enough
  have short : 0 < delta := by decide
  have iq := rim.enough turn short.le
  have sight := k.inspect i turn 0 short b l e
  obtain ⟨active,_,_,paired₀⟩ := k.behind turn ready gap l e short
  obtain ⟨pair,_⟩ := actual_pair k.actor k.ground sight paired₀
  have id₀ := k.steady.aligned _ iq b (le_self_add.trans l) (e.trans last) active
  have all : guard A.M A.h (baseAt A o (rim.behind i 0)) b true ∧
      observesRear (localView portal A.h (baseAt A o (rim.behind i 0)) b) (!rim.rightward) := by
    refine ⟨sight,pair,?_⟩
    change ¬endCell (!rim.rightward) (portal.repair (A.h _ _)).toActor.toHead
    rw [k.actor,endCell,index,id₀,Int.emod_eq_of_lt (by omega) (by omega)]
    exact rim.open_rear turn short
  rwa [site] at all

/-- The donor's stored depth passes the test from 44 upper periods into the turn:
either through its lending rear line, or because it is known directly. -/
theorem deep (write : WritesFace portal)
    (l : rounds A a i + 2*A.M.P.upper + 42*A.M.P.upper ≤ b) (e : b ≤ rounds A a (i+1)) :
    delta < ((portal.repair (A.h (rim.point A o i) b)).depth (!rim.rightward)).val := by
  rcases k.last turn ready gap with far|known
  · exact (k.rear_between turn ready gap far le_rfl le_rfl).deep write l e
  exact known b ((le_self_add.trans le_self_add).trans l) e


/-- The scheduled duty pays its own bid, including a raw-depth last pitch. -/
theorem offer_paid : ReadyCredit portal A.h (rim.point A o i) (preparedAt A a i) (testedUntil A a i) := by
  have earned := rear_credit (o:=o) (c:=rounds A a i) (g:=rounds A a (i+1))
    k.ground k.actor turn
    (fun m on t ht => k.steady.aligned m on t (le_self_add.trans ht.1) (ht.2.trans ((earlier A a turn).trans k.enough)))
    (fun n h t ht => k.inspect i turn n h t ht.1 ht.2)
    (fun _ ht _ h => k.behind turn ready gap ht.1 ht.2 h)
  intro C write b low high edge
  exact earned C write b ((add_le_add_left le_self_add _).trans low)
    (turn_range A a i (le_self_add.trans low) high).2 edge

end DutyLine

end
end Gacs.Paper.Seventeen

