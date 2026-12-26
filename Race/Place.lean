module

public import Race.After

/-! §21.11. The run in which a whole home is at a date; and what a cell which bids shows, compared with a run of its
home, when the home is whole. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b t u v w T : Time}

/-- The record at the start of a stage. -/
theorem Stamp.opens {R : ℕ} {f : ℕ → ℕ} : ∀ a, (Stamp.series R f a).start ≤ a ∧
    (Stamp.series R f (Stamp.series R f a).start).start = (Stamp.series R f a).start ∧
      (Stamp.series R f (Stamp.series R f a).start).limit = (Stamp.series R f a).limit := by
  intro a
  induction a with
  | zero => exact ⟨le_rfl,rfl,rfl⟩
  | succ a ih =>
    let w := if a+2 = (Stamp.series R f a).gate then (Stamp.series R f a).changed (f a) else Stamp.series R f a
    have eq : Stamp.series R f (a+1) = w.roll R (a+1) := rfl
    have lim : w.limit = (Stamp.series R f a).limit := by unfold w; split <;> rfl
    have sta : w.start = (Stamp.series R f a).start := by unfold w; split <;> rfl
    by_cases turn : a+1 = w.limit
    · have now : (Stamp.series R f (a+1)).start = a+1 := by rw [eq,Stamp.roll,ite_eq_left turn]
      rw [now]
      exact ⟨le_rfl,now,rfl⟩
    · have now : Stamp.series R f (a+1) = w := by rw [eq,Stamp.roll,ite_eq_right turn]
      rw [now,sta,lim]
      exact ⟨ih.1.trans (Nat.le_succ _),ih.2⟩

namespace Life
variable {L : Life e}

theorem bornBefore (on : stands L.round L.c L.m u) : L.b+1 ≤ ⌊u⌋₊ := by
  by_contra! early
  have far : u < (↑(L.b+1):Time) := (Nat.lt_floor_add_one u).trans_le (by exact_mod_cast early)
  have bu : (L.b:Time) ≤ u := by
    by_cases z : L.b = 0
    · rw [z]; simp
    · have base : (onset L.round L.c L.m : Time) = L.b := by
        have : onset L.round L.c L.m = wave e.j L.b (dist e.j L.m) := ite_eq_left rfl
        rw [this,wave,ite_eq_right z,L.zero]; simp
      exact base.symm.le.trans on.2.2
  have fl : ⌊u⌋₊ = L.b := (Nat.floor_eq_iff zero_le).mpr ⟨bu,by rwa [Nat.cast_succ] at far⟩
  exact L.born.gone (hereGrid ⟨on.1,on.2.1⟩ ((Nat.floor_natCast _).trans fl.symm))

/-- The first date with a given age. -/
theorem firstDate (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) {A : ℕ} (le : A ≤ L.age t) :
    ∃ N : ℕ, L.b+1 ≤ N ∧ (N:Time) ≤ t ∧ L.age N = A ∧ ∀ k : ℕ, L.b+1 ≤ k → k < N → L.age k < L.age N := by
  obtain ⟨u,ut,on,age⟩ := witnessed (e:=L.round) seed cap ok (L.core seed lo cap ok) L.born.mid A le
  have age : L.age u = A := age
  have some : ∃ N, L.b+1 ≤ N ∧ A ≤ L.age N :=
    ⟨⌊u⌋₊,bornBefore on,by rw [Run.ageGrid L (Nat.floor_natCast ⌊u⌋₊),age]⟩
  have least : Nat.find some ≤ ⌊u⌋₊ := Nat.find_min' some
    ⟨bornBefore on,by rw [Run.ageGrid L (Nat.floor_natCast ⌊u⌋₊),age]⟩
  obtain ⟨x,y⟩ := Nat.find_spec some
  have before : (Nat.find some:Time) ≤ u := (Nat.cast_le.mpr least).trans (Nat.floor_le zero_le)
  have eq : L.age (Nat.find some) = A := le_antisymm
    ((Run.agesTo seed L (by exact_mod_cast x) before (ut.trans cap) (ok.earlier ut)).trans_eq age) y
  refine ⟨Nat.find some,x,before.trans ut,eq,fun k lo less => ?_⟩
  rw [eq]
  by_contra! no
  exact Nat.find_min some less ⟨lo,no⟩

/-- The run in which a whole home is. -/
theorem partAt (seed : Seeded) {n : ℕ} (lo : L.b+1 ≤ n) (cap : (n:Time) ≤ e.stop) (ok : L.sound n) :
    ∃ j : Run e, j.L = L ∧ j.n ≤ n ∧ L.age n < j.part.upto j.tag ∧ ∃ v, Phase e.j.s.plan.R (L.age n) (L.tag n) v ∧
      (j.part = .wait ∧ j.size = v ∧ L.age n < (L.tag n).start + e.j.s.plan.R*v/40 ∨
        j.part = .first ∧ j.size = v ∧ L.age n + 1 < (L.tag n).gate ∨
        j.part = .last ∧ j.size = (L.tag n).width ∧ (L.tag n).gate ≤ L.age n + 1) ∧
      (j.part ≠ .wait → j.bit = (face e L.c L.m n).bit) := by
  have lo' : (↑(L.b+1):Time) ≤ n := by exact_mod_cast lo
  obtain ⟨O,st,f,v,book,tag,p,ph⟩ := L.view seed lo' cap ok
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  have pos := p.pos
  have span := p.span
  have after := p.after
  have before := p.before
  rw [←tag] at p span after before
  -- a part which starts at the age A
  have make (P : Part) (A : ℕ) (le : A ≤ L.age n) (Ae : (L.tag n).start ≤ A) (open' : A ≤ (L.tag n).start → A = (L.tag n).start)
      (from' : ∀ z : Stamp, z.start = (L.tag n).start → z.limit = (L.tag n).limit → A = P.from z)
      (upto' : ∀ z : Stamp, z.start = (L.tag n).start → z.limit = (L.tag n).limit → L.age n < P.upto z) :
      ∃ j : Run e, j.L = L ∧ j.part = P ∧ j.n ≤ n ∧ L.age n < j.part.upto j.tag ∧ L.age j.n = A ∧
        j.tag = Stamp.series e.j.s.plan.R f A ∧ j.tag.start = (L.tag n).start ∧ j.tag.limit = (L.tag n).limit ∧
        ((L.tag n).start < A → (face e L.c L.m j.n).bit = (face e L.c L.m n).bit) := by
    obtain ⟨N,x,y,age,first⟩ := firstDate seed lo' cap ok le
    have okN := ok.earlier y
    have stN := L.core seed (by exact_mod_cast x) (y.trans cap) okN
    have tagN : L.tag N = Stamp.series e.j.s.plan.R f A := by rw [←age]; exact book N y L.m stN
    have both : (L.tag N).start = (L.tag n).start ∧ (L.tag N).limit = (L.tag n).limit := by
      rw [tagN,tag]
      rw [tag] at Ae open'
      rcases Ae.lt_or_eq with less|eq
      · exact Stamp.back le less
      · rw [←eq]
        exact (Stamp.opens _).2
    refine ⟨⟨L,P,N,x,y.trans cap,okN,age.trans (from' _ both.1 both.2),first⟩,rfl,rfl,Nat.cast_le.mp y,upto' _ both.1 both.2,age,
      tagN,both.1,both.2,fun less => ?_⟩
    refine (tally.bit (e:=L.round) O seed L.born.mid stN y ?_ ?_).symm
    · change (L.tag N).start < L.age N
      rw [both.1,age]; exact less
    · change L.age n < (L.tag N).limit
      rw [both.2]; exact before
  have gate : (L.tag n).gate = (L.tag n).start + e.j.s.plan.R*v/10 := by
    unfold Stamp.gate; rw [span,Nat.add_sub_cancel_left]
  by_cases one : L.age n < (L.tag n).start + e.j.s.plan.R*v/40
  · obtain ⟨j,a,b,c,d,age,tagj,s,l,_⟩ := make .wait (L.tag n).start after le_rfl (fun _ => rfl) (fun z s _ => s.symm)
      (fun z s l => by change _ < z.start + (z.limit-z.start)/40; rw [s,l,span,Nat.add_sub_cancel_left]; exact one)
    refine ⟨j,a,c,d,v,p,.inl ⟨b,?_,one⟩,fun no => (no b).elim⟩
    subst a
    obtain ⟨v',p',same⟩ := j.seen seed
    rw [same (by rw [b]; simp)]
    have := p'.span
    rw [s,l,span] at this
    exact (Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large : 0 < e.j.s.plan.R) (by omega)).symm
  by_cases two : L.age n + 1 < (L.tag n).gate
  · obtain ⟨j,a,b,c,d,age,tagj,s,l,bit⟩ := make .first ((L.tag n).start + e.j.s.plan.R*v/40) (not_lt.mp one) (Nat.le_add_right _ _)
      (fun h => by omega)
      (fun z s l => by change _ = z.start + (z.limit-z.start)/40; rw [s,l,span,Nat.add_sub_cancel_left])
      (fun z s l => by change _ < z.gate-1; unfold Stamp.gate at two ⊢; rw [s,l]; omega)
    refine ⟨j,a,c,d,v,p,.inr (.inl ⟨b,?_,two⟩),fun _ => ?_⟩
    · subst a
      obtain ⟨v',p',same⟩ := j.seen seed
      rw [same (by rw [b]; simp)]
      have := p'.span
      rw [s,l,span] at this
      exact (Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large : 0 < e.j.s.plan.R) (by omega)).symm
    · subst a
      rw [←bit (by omega)]
      unfold Run.bit; rw [b]
  · obtain ⟨j,a,b,c,d,age,tagj,s,l,bit⟩ := make .last ((L.tag n).gate-1) (by omega) (by omega) (fun h => by omega)
      (fun z s l => by change _ = z.gate-1; unfold Stamp.gate; rw [s,l])
      (fun z s l => by change _ < z.limit; rw [l]; exact before)
    refine ⟨j,a,c,d,v,p,.inr (.inr ⟨b,?_,not_lt.mp two⟩),fun _ => ?_⟩
    · have fixed : Stamp.series e.j.s.plan.R f (L.age n) = j.tag := by
        rw [tagj]
        refine Stamp.persist (by omega) ?_ ?_
        · rw [←tagj,l]; exact before
        · have : j.tag.gate = (L.tag n).gate := by unfold Stamp.gate; rw [s,l]
          rw [←tagj,this]; omega
      change j.tag.width = _
      rw [tag,fixed]
    · subst a
      rw [←bit (by omega)]
      unfold Run.bit; rw [b]

/-- An old center was born long ago. -/
theorem long (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (on : here e L.c L.m t) (old : 68 ≤ L.age t) :
    (L.b:Time) + (65*L.age t:ℕ)*e.j.s.high ≤ t := by
  by_contra! no
  have := center_young seed L.home L.zero L.born.gone (N:=65*L.age t)
    ((Nat.cast_le.mpr (Nat.le_succ _)).trans lo) no.le cap on
  change 132*L.age t ≤ _ at this
  omega

end Life

namespace Run
variable {j : Run e}

/-- Far from the end of a run its stop is far. -/
theorem roomy (seed : Seeded) (nt : (j.n:Time) ≤ t) (cap : t ≤ e.stop) (ok : j.L.sound t)
    (far : 20*j.L.age t + e.j.s.plan.R*j.size ≤ 20*j.part.upto j.tag) :
    2*(t+10*e.j.s.high) + (e.j.s.plan.R*j.size:ℕ)*e.j.s.high ≤ 2*(j.stop:Time) := by
  obtain ⟨_,_,pos⟩ := j.length seed
  have H := high_one e
  have large : 400000000*j.size ≤ e.j.s.plan.R*j.size := Nat.mul_le_mul_right j.size (huge g)
  generalize hW : e.j.s.plan.R*j.size = W at *
  have W0 : (400000000:Time) ≤ W := by exact_mod_cast (by omega : 400000000 ≤ W)
  by_cases h : ∃ N, j.Ends N
  · have eq : j.stop = Nat.find h := dite_eq_left h
    obtain ⟨x,y,z,late⟩ := Nat.find_spec h
    rw [←eq] at x y z late
    have tN : t ≤ j.stop := by
      by_contra! less
      have := agesTo seed j.L (by exact_mod_cast x) less.le cap ok
      omega
    by_contra! short
    have st := j.L.core seed ((Nat.cast_le.mpr j.lo).trans nt) cap ok
    have := spanMarch (e:=j.L.round) seed y z st tN (W/20-1) (by
      change (j.stop:Time) ≤ t + _*(25*e.j.s.high)
      have cast : (W:Time) ≤ 20*((W/20-1:ℕ):Time) + 40 := by exact_mod_cast (by omega : W ≤ 20*(W/20-1)+40)
      rify at short cast H W0 ⊢
      nlinarith)
    change j.L.age j.stop ≤ j.L.age t + _ at this
    omega
  · have eq : j.stop = j.n+j.most := dite_eq_right h
    have := j.within seed nt cap ok (by omega)
    rw [eq]
    unfold most
    rw [hW] at this ⊢
    push_cast at this ⊢
    rw [←high_eq]
    rify at this H W0 ⊢
    nlinarith

end Run
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.partAt
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.long
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Run.roomy
