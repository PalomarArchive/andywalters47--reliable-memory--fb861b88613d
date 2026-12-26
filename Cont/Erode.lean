module

public import Cont.Shortlife

/-! **Channel arms erode after their window.** A channel cell is written while its writer is in the extension window (age at most
`compute`). Past the window its outer side is not covered, so it does not stand for 266 upper dwells without a sibling there, and
that sibling is again a channel cell as long as the ages are at most `growAt`. The arm has at most Q pitches. So no arm cell of a
strip has the age `growAt`, from a short time after the start on. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x o y : ℤ} {a N n m r g : ℕ} {t : Time} {D : Bool}

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- A new channel cell copies an age in the extension window. -/
theorem channel_giver (act : Control.Follows i z) (prior : i.center.2.kind = .latent) (new : z.kind = .channel D) :
    z.repair.age.val ≤ s.compute := by
  have live : z.kind.live := by simp [new,Kind.live]
  have ng : z.kind ≠ .germ := by simp [new]
  have nm : z.kind ≠ .member := by simp [new]
  obtain ⟨b,c,k,rule,_,read,pos,ok,eq⟩ := act.nongerm prior live ng
  have zz : z.kind = c := congrArg (fun y : Cell s => y.kind) eq
  subst c
  obtain ⟨m,tag,take⟩ := rule.2.2.resolve_left fun h => nm h.1
  have age : z.repair.age.val = ((front i).side b).age.val := by
    have h := congrArg (fun v => v.age.val) eq
    exact h
  have mf : m = false := by
    rw [new] at tag
    cases m
    · rfl
    · simp [Fourteen.ext] at tag
  subst mf
  have chosen := take.2
  simp only [Bool.not_not,Bool.false_eq_true,ite_false] at chosen
  rw [age]
  exact chosen.2
end call

/-- A new arm cell is in the extension window or in the growing window. -/
theorem Site.born_window (S : Site j x a N) (nN : n+1 ≤ N) (old : ¬wing j x D (date a n)) (new : wing j x D (date a (n+1))) :
    ageOf j x (date a (n+1)) ≤ j.s.compute ∨ growAt j.s < ageOf j x (date a (n+1)) := by
  have on := wing_arm new
  have ch : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n) := fun e => old (by
    have e' : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) e
    unfold wing; rw [←e']; exact new)
  obtain ⟨u,q,same⟩ := S.follows nN ch on.1
  have call := j.physical (atTime j.A.h u) x _ q.called
  have dark : ¬(atCell j.A ⟨x,u⟩).kind.live := by
    intro l
    have k := (arm_motion call l on.1 on.2).2.1
    refine old ?_
    have e' : j.data x u = j.data x (date a n) := congrArg (fun z => (j.cell z).2) same
    unfold wing
    rw [←e']
    exact k.symm ▸ new
  have prior := (j.table S.fund).latent q.called dark on.1
  have new' : (j.data x (date a (n+1))).kind.extension D := new
  rcases id new' with c|g
  · exact .inl (channel_giver call prior c)
  · have w := arm_giver call prior new'
    dsimp only at w
    obtain ⟨_,_,_,_,age,_,gr⟩ := w
    have := (gr g).2
    rw [age] at this
    exact .inr this

/-- **A cell between the windows has an outer sibling.** Over 266 upper dwells. -/
theorem Site.outer_partner (S : Site j x a N) (mn : m+266*highN j.s ≤ n) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → wing j x D (date a i))
    (past : ∀ i, m ≤ i → i ≤ n → j.s.compute < ageOf j x (date a i) ∧ ageOf j x (date a i) ≤ growAt j.s) :
    ∃ i, m ≤ i ∧ i ≤ n ∧ siblings (atCell j.A ⟨x,date a i⟩) (atCell j.A ⟨Gap15.near j.A x D,date a i⟩) D := by
  have alls : ∀ i, m ≤ i → i ≤ n → arm j x (date a i) := fun i x y => wing_arm (all i x y)
  obtain ⟨t,lo,hi,no⟩ := (actualPurge j).interrupt (S.checks nN alls) (by
    change date a m+266*((highN j.s:ℕ):Time) ≤ date a n
    unfold date
    exact_mod_cast (by omega : a+m+266*highN j.s ≤ a+n))
  obtain ⟨i,mi,iN,_,s⟩ := grid_of (j := j) lo hi
  refine ⟨i,mi,iN,?_⟩
  have on := alls i mi iN
  have age := past i mi iN
  have gs : growAt j.s ≤ stopAt j.s := Nat.sub_le _ _
  have st : atCell j.A ⟨x,t⟩ = atCell j.A ⟨x,date a i⟩ := by unfold atCell; rw [s]
  have st' : atCell j.A ⟨Gap15.near j.A x D,t⟩ = atCell j.A ⟨Gap15.near j.A x D,date a i⟩ := by unfold atCell; rw [s]
  have bare : ¬protectedNow (neighborsAt j.A x t).center D := by
    change ¬protectedNow (atCell j.A ⟨x,t⟩) D
    rw [st]
    have a1 : j.s.compute < (atCell j.A ⟨x,date a i⟩).age.val := age.1
    have a2 : (atCell j.A ⟨x,date a i⟩).age.val ≤ growAt j.s := age.2
    rintro (⟨h,_⟩|⟨_,h|h⟩|⟨_,h,_⟩|⟨h,_⟩)
    · exact on.2 h
    · exact a1.not_ge h.2
    · exact a2.not_gt h.1
    · exact (a2.trans gs).not_gt h
    · exact wing_ng (all i mi iN) h
  have cover : supportsAt (neighborsAt j.A x t) D := by
    by_contra off
    refine no ⟨D,⟨?_,off,bare⟩,.inr (.inl ?_)⟩
    · change (atCell j.A ⟨x,t⟩).kind.live
      rw [st]; exact on.1
    · change (atCell j.A ⟨x,t⟩).kind ≠ .member
      rw [st]; exact on.2
  have kin := (Locus.contact cover).1
  change siblings (atCell j.A ⟨x,t⟩) (atCell j.A ⟨Gap15.near j.A x D,t⟩) D at kin
  rwa [st,st'] at kin

/-- **An arm cell ages at most once in a lower dwell.** -/
theorem Site.climbed (S : Site j x a N) (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) :
    ∃ K, ageOf j x (date a n) ≤ ageOf j x (date a m)+K ∧
      (K = 0 ∨ ∃ c, m < c ∧ c ≤ n ∧ switch j.A.h x (date a c) ∧ m+1+(K-1)*lowN j.s ≤ c) := by
  induction n, mn using Nat.le_induction with
  | base => exact ⟨0,le_rfl,.inl rfl⟩
  | succ n mn ih =>
    obtain ⟨K,le,h⟩ := ih (by omega) fun i x y => all i x (by omega)
    by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
    · have e : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) st
      refine ⟨K,by unfold ageOf at le ⊢; rwa [e],h.imp id fun ⟨c,x,y,z⟩ => ⟨c,x,by omega,z⟩⟩
    have old := all n mn (by omega)
    have new := all (n+1) (by omega) le_rfl
    have sp := S.single nN old new
    refine ⟨K+1,by omega,.inr ⟨n+1,by omega,le_rfl,step_switch st,?_⟩⟩
    rcases h with rfl|⟨c,mc,cn,sw,far⟩
    · simp; omega
    · have := S.spaced nN cn sw (step_switch st) old.1
      rcases Nat.eq_zero_or_pos K with rfl|K1
      · simp; omega
      · obtain ⟨k,rfl⟩ : ∃ k, K = k+1 := ⟨K-1,by omega⟩
        simp only [Nat.add_sub_cancel] at far ⊢
        rw [Nat.add_mul,Nat.one_mul]
        omega

/-- In 266 upper dwells an arm cell ages by at most 267. -/
theorem Site.climbed_window (S : Site j x a N) (mn : m ≤ n) (near : n ≤ m+266*highN j.s) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) : ageOf j x (date a n) ≤ ageOf j x (date a m)+267 := by
  obtain ⟨K,le,h⟩ := S.climbed mn nN all
  have r := ratio j.s
  have K1 : K ≤ 267 := by
    rcases h with rfl|⟨c,_,cn,_,far⟩
    · omega
    · by_contra big
      have := Nat.mul_le_mul_right (lowN j.s) (show 267 ≤ K-1 by omega)
      omega
  omega

/-- The place and kind of a sibling, away from the cut. -/
theorem next_of {s : Level} {c y : Thirteen.Cell s} {dir : Bool} (h : siblings c y dir) (c0 : 0 < c.age.val)
    (low : c.age.val+1 < s.U) (ng : c.kind ≠ .germ) : y.addr.val = c.addr.val+sign dir ∧ y.kind ≠ .germ := by
  obtain ⟨_,_,w,_,_⟩ := h
  rcases w with ⟨_,z,e,_,_⟩|⟨_,cross,_,_⟩
  · exact ⟨z,fun g => ng (e.mpr g)⟩
  · exfalso
    rcases cross with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.cutPair at l <;> omega

/-- **The arm wears off from its tip.** An arm cell between the windows, k steps of 266 upper dwells after the start, has k more
arm cells outside it. -/
theorem worn (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N) (cU : growAt j.s+1 < j.s.U) (k : ℕ) :
    ∀ m n, n ≤ N → k*(266*highN j.s) ≤ n → onAt j o D a m n → j.s.compute+268*k < ageAt j o D a m n →
      ageAt j o D a m n+k ≤ growAt j.s → m+k ≤ j.s.Q := by
  induction k with
  | zero =>
    intro m n _ _ h _ _
    have := (wing_far h.1).2
    have := h.2
    omega
  | succ k ih =>
    intro m n nN late h lo hi
    rw [Nat.add_mul,Nat.one_mul] at late
    have S : Site j (spot j o D (m:ℤ)) a N := sites m (by have := (wing_far h.1).2; have := h.2; omega)
    obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => wing j (spot j o D (m:ℤ)) D (date a i)) h.1
    -- the cell has stood for the whole window
    have long : f+266*highN j.s ≤ n := by
      by_contra short
      have grew := S.climbed_window fn (by omega) nN fun i x y => wing_arm (all i x y)
      have mono := (S.keeps fn nN fun i x y => wing_arm (all i x y)).2
      rcases st with f0|off
      · subst f0; omega
      · have f1 : 1 ≤ f := by
          by_contra f0
          exact off (by rw [show f-1 = f by omega]; exact all f le_rfl fn)
        have b := S.born_window (n := f-1) (by omega) off (by rw [Nat.sub_add_cancel f1]; exact all f le_rfl fn)
        rw [Nat.sub_add_cancel f1] at b
        unfold ageAt at lo hi
        omega
    have win : ∀ i, n-266*highN j.s ≤ i → i ≤ n → wing j (spot j o D (m:ℤ)) D (date a i) := fun i x y => all i (by omega) y
    have ages : ∀ i, n-266*highN j.s ≤ i → i ≤ n → ageAt j o D a m i ≤ ageAt j o D a m n ∧
        ageAt j o D a m n ≤ ageAt j o D a m i+267 := fun i x y =>
      ⟨(S.keeps y nN fun q u v => wing_arm (win q (by omega) v)).2,
        S.climbed_window y (by omega) nN fun q u v => wing_arm (win q (by omega) v)⟩
    obtain ⟨i,mi,iN,sib⟩ := S.outer_partner (m := n-266*highN j.s) (by omega) nN win fun i x y => by
      have := ages i x y
      unfold ageAt at *
      omega
    have ag := ages i mi iN
    have away_i : away j.s D (j.data (spot j o D (m:ℤ)) (date a i)).repair.addr.val = m := by
      have e := (S.keeps iN nN fun q u v => wing_arm (win q (by omega) v)).1
      have e' : (j.data (spot j o D (m:ℤ)) (date a i)).repair.addr.val =
        (j.data (spot j o D (m:ℤ)) (date a n)).repair.addr.val := e
      rw [e']; exact h.2
    rw [spot_out] at sib
    have sib' : siblings (j.data (spot j o D (m:ℤ)) (date a i)).repair.toCell
      (j.data (spot j o D ((m+1:ℕ):ℤ)) (date a i)).repair.toCell D := sib
    have pos : 0 < ageAt j o D a m i := by omega
    have top : ageAt j o D a m i+1 < j.s.U := by omega
    have lay := layer_of sib' pos top
    have live := sib'.2.1
    have next := next_of sib' pos top (wing_ng (win i mi iN))
    have st' := away_step (s := j.s) D D (j.data (spot j o D (m:ℤ)) (date a i)).repair.addr.val
    rw [←next.1,away_i,ite_eq_left rfl] at st'
    have kin := (kin_at (D := D) live next.2 (by omega)).1 (by omega)
    have onn : onAt j o D a (m+1) i := ⟨kin,by rw [st']; push_cast; rfl⟩
    have l1 := lay.1
    have l2 := lay.2
    change ageAt j o D a m i ≤ ageAt j o D a (m+1) i+1 at l1
    change ageAt j o D a (m+1) i ≤ ageAt j o D a m i+1 at l2
    have := ih (m+1) i (by omega) (by omega) onn (by omega) (by omega)
    omega

/-- The gap between the windows has room for the wear. -/
theorem room (F : funded j.s) : j.s.compute+270*j.s.Q < growAt j.s-j.s.Q ∧ j.s.Q ≤ growAt j.s := by
  have f := F.fit.1
  have st := (Twelve.stages j.s).2.2.1
  have h : 2*(shrinkAges+expandAges) ≤ j.s.plan.R*j.s.next.P := F
  have q := (Twelve.stages j.s).1
  have k := Nat.mul_le_mul_right j.s.Q h
  have c : 2*(shrinkAges+expandAges) = 26400000000 := by decide
  rw [c] at k
  omega

/-- **No arm cell has the gap age**, once 266Q upper dwells of the strip have passed. -/
theorem gap_empty (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N) (late : j.s.Q*(266*highN j.s) ≤ n) (nN : n ≤ N)
    (h : onAt j o D a m n) : ageAt j o D a m n ≠ growAt j.s-j.s.Q := by
  intro e
  have r := room (sites 0 (Nat.zero_le _)).fund
  have cut := (sites 0 (Nat.zero_le _)).fund.fit.2
  have q := (Twelve.stages j.s).1
  have c : shrinkAges = 10200000000 := rfl
  rw [c] at cut
  have w := worn sites (by omega) j.s.Q m n nN late h (by omega) (by omega)
  have := (wing_far h.1).1
  have := h.2
  omega

end
end Gacs.Paper.SteadyBirth.Ext
