module

public import Race.Life

/-! §21.11. The three runs of a stage of a home: from its start until the new bit is everywhere (`wait`), from there to
the count (`first`), and from the count to the end of the stage (`last`). In each of them the home has one size and one
bit. A run ends when the next one begins, or, for a home which is lost before, after the longest time it could take. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k m : Address e.j.s} {r : Bool} {b t u w : Time}

inductive Part | wait | first | last

def Part.from : Part → Stamp → ℕ
  | .wait, z => z.start
  | .first, z => z.start + (z.limit-z.start)/40
  | .last, z => z.gate-1

def Part.upto : Part → Stamp → ℕ
  | .wait, z => z.start + (z.limit-z.start)/40
  | .first, z => z.gate-1
  | .last, z => z.limit

def Part.next : Part → Part
  | .wait => .first
  | .first => .last
  | .last => .wait

/-- One part of a stage in the life of a home which is whole at its start n, the first date with that age. -/
structure Run (e : Round g) where
  L : Life e
  part : Part
  n : ℕ
  lo : L.b+1 ≤ n
  cap : (n:Time) ≤ e.stop
  ok : L.sound n
  age : L.age n = part.from (L.tag n)
  first : ∀ k : ℕ, L.b+1 ≤ k → k < n → L.age k < L.age n

namespace Run
variable (j : Run e)

def tag : Stamp := j.L.tag j.n
def size : ℕ := j.tag.width
def bit : Bool := match j.part with
  | .wait => false
  | _ => (face e j.L.c j.L.m j.n).bit

/-- The home is whole until the next run begins at N or before. -/
def Ends (N : ℕ) : Prop := j.L.b+1 ≤ N ∧ (N:Time) ≤ e.stop ∧ j.L.sound N ∧ j.part.upto j.tag ≤ j.L.age N

def most : ℕ := 150*(e.j.s.plan.R*j.size)*upper e.j.s.plan.R e.j.n

def stop : ℕ := if h : ∃ N, j.Ends N then Nat.find h else j.n + j.most

theorem high_eq (e : Round g) : e.j.s.high = ((upper e.j.s.plan.R e.j.n:ℕ):Time) := rfl

variable {j}

theorem seen (seed : Seeded) : ∃ v, Phase e.j.s.plan.R (j.L.age j.n) j.tag v ∧ (j.part ≠ .last → j.size = v) := by
  obtain ⟨O,st,f,v,book,tag,p,ph⟩ := j.L.view seed (by exact_mod_cast j.lo) j.cap j.ok
  rw [←tag] at p
  refine ⟨v,p,fun no => p.early ?_⟩
  have age := j.age
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  have pos := p.pos
  have span := p.span
  unfold Stamp.gate
  cases h : j.part <;> rw [h] at age no
  · change _ = (j.L.tag j.n).start at age; omega
  · change _ = (j.L.tag j.n).start + _ at age; omega
  · exact (no rfl).elim

/-- The age at which the run is over is reached only later. -/
theorem ahead (seed : Seeded) : j.L.age j.n < j.part.upto j.tag := by
  obtain ⟨v,p,_⟩ := j.seen seed
  have age := j.age
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  have pos := p.pos
  have span := p.span
  unfold tag at span ⊢
  cases h : j.part <;> rw [h] at age <;> simp only [Part.from,Part.upto,Stamp.gate] at age ⊢ <;> omega

theorem agesTo (seed : Seeded) {t u : Time} (L : Life e) (lo : (↑(L.b+1):Time) ≤ u) (ut : u ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) :
    L.age u ≤ L.age t :=
  agesForward (e:=L.round) seed cap ok (L.core seed lo (ut.trans cap) (ok.earlier ut)) ut

theorem ageGrid (L : Life e) (eq : ⌊u⌋₊ = ⌊t⌋₊) : L.age u = L.age t := by
  exact congrArg (fun x => (e.j.cell x).2.core.val.age.val) (sameGrid (e:=e) (body e.j L.c L.m.val) eq)

/-- At the first date with the age `upto` the home shows this age. -/
theorem Ends.exact (seed : Seeded) {N : ℕ} (h : j.Ends N) (least : ∀ k < N, ¬j.Ends k) :
    j.L.age N = j.part.upto j.tag ∧ j.n < N := by
  have lo : (↑(j.L.b+1):Time) ≤ N := by exact_mod_cast h.1
  have st := j.L.core seed lo h.2.1 h.2.2.1
  have nN : j.n < N := by
    by_contra! no
    have := agesTo seed j.L lo (Nat.cast_le.mpr no) j.cap j.ok
    have := j.ahead seed
    have := h.2.2.2
    omega
  refine ⟨?_,nN⟩
  obtain ⟨u,uN,on,age⟩ := witnessed (e:=j.L.round) seed h.2.1 h.2.2.1 st j.L.born.mid _ h.2.2.2
  have age : j.L.age u = j.part.upto j.tag := age
  have fu : ⌊u⌋₊ ≤ N := Nat.floor_le_of_le uN
  have same : j.L.age (⌊u⌋₊:ℕ) = j.L.age u := ageGrid j.L (Nat.floor_natCast _)
  rcases fu.lt_or_eq with less|eq
  · refine (least _ less ⟨?_,(Nat.floor_le zero_le).trans (uN.trans h.2.1),h.2.2.1.earlier ((Nat.floor_le zero_le).trans uN),?_⟩).elim
    · by_contra! early
      have := agesTo seed (u:=(↑(j.L.b+1):Time)) j.L le_rfl (by exact_mod_cast j.lo) j.cap j.ok
      have old := on.mark
      have far : u < (↑(j.L.b+1):Time) := (Nat.lt_floor_add_one u).trans_le (by exact_mod_cast early)
      have on₂ := on.2.2
      have : u = 0 ∨ (j.L.b:Time) ≤ u := by
        by_cases z : j.L.b = 0
        · right; rw [z]; simp
        · right
          have base : (onset j.L.round j.L.c j.L.m : Time) = j.L.b := by
            have : onset j.L.round j.L.c j.L.m = wave e.j j.L.b (dist e.j j.L.m) := ite_eq_left rfl
            rw [this,wave,ite_eq_right z,j.L.zero]; simp
          exact base.symm.le.trans on₂
      have bu : (j.L.b:Time) ≤ u := by
        rcases this with z|z
        · subst z; exact (never0 (seed g e.j) (j.L.home _).inside ⟨on.1,on.2.1⟩).elim
        · exact z
      have fl : ⌊u⌋₊ = j.L.b := (Nat.floor_eq_iff zero_le).mpr ⟨bu,by rwa [Nat.cast_succ] at far⟩
      exact j.L.born.gone (hereGrid ⟨on.1,on.2.1⟩ ((Nat.floor_natCast _).trans fl.symm))
    · rw [same,age]
  · rw [←eq,same,age]

/-- A run which ends of itself is followed by the next one, at the same place. -/
theorem follow (seed : Seeded) {N : ℕ} (h : j.Ends N) (least : ∀ k < N, ¬j.Ends k) :
    ∃ l : Run e, l.L = j.L ∧ l.n = N ∧ l.part = j.part.next ∧ j.size ≤ l.size ∧ l.size ≤ 2*j.size+1 := by
  obtain ⟨age,nN⟩ := h.exact seed least
  have lo : (↑(j.L.b+1):Time) ≤ N := by exact_mod_cast h.1
  obtain ⟨O,st,f,v,book,tag,p,ph⟩ := j.L.view seed lo h.2.1 h.2.2.1
  have was : j.tag = Stamp.series e.j.s.plan.R f (j.L.age j.n) :=
    book j.n (Nat.cast_le.mpr nN.le) j.L.m (j.L.core seed (by exact_mod_cast j.lo) j.cap j.ok)
  have before : j.L.age j.n ≤ j.L.age N := agesTo seed j.L (by exact_mod_cast j.lo) (Nat.cast_le.mpr nN.le) h.2.1 h.2.2.1
  obtain ⟨v₀,q⟩ := ph _ before
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*v₀ ≤ e.j.s.plan.R*v₀ := Nat.mul_le_mul_right v₀ large
  have pos := q.pos
  have span := q.span
  have ql := q.lo
  have qh := q.hi
  have age₀ := j.age
  change j.L.age j.n = j.part.from j.tag at age₀
  have first : ∀ k : ℕ, j.L.b+1 ≤ k → k < N → j.L.age k < j.L.age N := by
    intro k lo less
    by_contra! late
    refine least k less ⟨lo,(Nat.cast_le.mpr less.le).trans h.2.1,h.2.2.1.earlier (Nat.cast_le.mpr less.le),?_⟩
    rw [←age]; exact late
  suffices j.L.age N = j.part.next.from (j.L.tag N) ∧ j.tag.width ≤ (j.L.tag N).width ∧ (j.L.tag N).width ≤ 2*j.tag.width+1 from
    ⟨⟨j.L,j.part.next,N,h.1,h.2.1,h.2.2.1,this.1,first⟩,rfl,rfl,rfl,this.2⟩
  rw [tag]
  rw [was] at age₀ age ⊢
  generalize j.L.age N = A at *
  generalize j.L.age j.n = a at *
  generalize hp : j.part = P at *
  by_cases last : P = .last
  · subst last
    change A = (Stamp.series e.j.s.plan.R f a).limit at age
    have g₀ : a = (Stamp.series e.j.s.plan.R f a).gate - 1 := age₀
    have aA : a ≤ A-1 := by unfold Stamp.gate at g₀; omega
    have same : Stamp.series e.j.s.plan.R f (A-1) = Stamp.series e.j.s.plan.R f a :=
      Stamp.persist aA (by unfold Stamp.gate at g₀; omega) (by omega)
    have next : Stamp.series e.j.s.plan.R f A = ⟨A,A+e.j.s.plan.R*(Stamp.series e.j.s.plan.R f a).width,(Stamp.series e.j.s.plan.R f a).width⟩ := by
      have eq : A = (A-1)+1 := by omega
      rw [eq,Stamp.series,same,Stamp.later,ite_eq_right (by unfold Stamp.gate; omega),Stamp.roll,ite_eq_left (by omega)]
    rw [next]
    exact ⟨rfl,le_rfl,by change (Stamp.series e.j.s.plan.R f a).width ≤ _; omega⟩
  · have less : A < (Stamp.series e.j.s.plan.R f a).limit := by
      cases P
      · change A = (Stamp.series e.j.s.plan.R f a).start + _ at age; omega
      · change A = (Stamp.series e.j.s.plan.R f a).gate-1 at age; unfold Stamp.gate at age; omega
      · exact (last rfl).elim
    obtain ⟨x,y⟩ := Stamp.forward before less
    have ps := p.span
    rw [x,y] at ps
    have vv : v = v₀ := Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large : 0 < e.j.s.plan.R) (by omega)
    subst vv
    have pl := p.lo
    have ph := p.hi
    have mine : (Stamp.series e.j.s.plan.R f a).width = v := by
      refine q.early ?_
      unfold Stamp.gate
      cases P
      · change a = (Stamp.series e.j.s.plan.R f a).start at age₀; omega
      · change a = (Stamp.series e.j.s.plan.R f a).start + _ at age₀; omega
      · exact (last rfl).elim
    refine ⟨?_,by omega,by omega⟩
    cases P
    · change A = (Stamp.series e.j.s.plan.R f A).start + _
      rw [x,y]; exact age
    · change A = (Stamp.series e.j.s.plan.R f A).gate - 1
      unfold Stamp.gate
      rw [x,y]; exact age
    · exact (last rfl).elim

/-- While the run lasts, the size of the center is that of the run, or that of its count. -/
theorem width (seed : Seeded) (nt : (j.n:Time) ≤ t) (cap : t ≤ e.stop) (ok : j.L.sound t) (inn : j.L.age t ≤ j.part.upto j.tag) :
    j.size ≤ (j.L.tag t).width ∧ (j.L.tag t).width ≤ 2*j.size+1 := by
  have lo : (↑(j.L.b+1):Time) ≤ t := (Nat.cast_le.mpr j.lo).trans nt
  obtain ⟨O,st,f,v,book,tag,p,ph⟩ := j.L.view seed lo cap ok
  have was : j.tag = Stamp.series e.j.s.plan.R f (j.L.age j.n) :=
    book j.n nt j.L.m (j.L.core seed (by exact_mod_cast j.lo) j.cap j.ok)
  have before : j.L.age j.n ≤ j.L.age t := agesTo seed j.L (by exact_mod_cast j.lo) nt cap ok
  obtain ⟨v₀,q⟩ := ph _ before
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*v₀ ≤ e.j.s.plan.R*v₀ := Nat.mul_le_mul_right v₀ large
  have pos := q.pos
  have span := q.span
  have ql := q.lo
  have qh := q.hi
  have age₀ := j.age
  change j.L.age j.n = j.part.from j.tag at age₀
  unfold size
  rw [tag]
  rw [was] at age₀ inn ⊢
  generalize j.L.age t = A at *
  generalize j.L.age j.n = a at *
  generalize hp : j.part = P at *
  by_cases less : A < (Stamp.series e.j.s.plan.R f a).limit
  · by_cases last : P = .last
    · subst last
      have g₀ : a = (Stamp.series e.j.s.plan.R f a).gate - 1 := age₀
      rw [Stamp.persist before less (by omega)]
      omega
    obtain ⟨x,y⟩ := Stamp.forward before less
    have ps := p.span
    rw [x,y] at ps
    have vv : v = v₀ := Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large : 0 < e.j.s.plan.R) (by omega)
    subst vv
    have pl := p.lo
    have ph := p.hi
    have mine : (Stamp.series e.j.s.plan.R f a).width = v := by
      refine q.early ?_
      unfold Stamp.gate
      cases P
      · change a = (Stamp.series e.j.s.plan.R f a).start at age₀; omega
      · change a = (Stamp.series e.j.s.plan.R f a).start + _ at age₀; omega
      · exact (last rfl).elim
    omega
  · have last : P = .last := by
      cases P
      · change A ≤ (Stamp.series e.j.s.plan.R f a).start + _ at inn; omega
      · change A ≤ (Stamp.series e.j.s.plan.R f a).gate-1 at inn; unfold Stamp.gate at inn; omega
      · rfl
    subst last
    have age : A = (Stamp.series e.j.s.plan.R f a).limit := le_antisymm inn (not_lt.mp less)
    have g₀ : a = (Stamp.series e.j.s.plan.R f a).gate - 1 := age₀
    have aA : a ≤ A-1 := by unfold Stamp.gate at g₀; omega
    have same : Stamp.series e.j.s.plan.R f (A-1) = Stamp.series e.j.s.plan.R f a :=
      Stamp.persist aA (by unfold Stamp.gate at g₀; omega) (by omega)
    have next : Stamp.series e.j.s.plan.R f A = ⟨A,A+e.j.s.plan.R*(Stamp.series e.j.s.plan.R f a).width,(Stamp.series e.j.s.plan.R f a).width⟩ := by
      have eq : A = (A-1)+1 := by omega
      rw [eq,Stamp.series,same,Stamp.later,ite_eq_right (by unfold Stamp.gate; omega),Stamp.roll,ite_eq_left (by omega)]
    rw [next]
    change _ ≤ (Stamp.series e.j.s.plan.R f a).width ∧ (Stamp.series e.j.s.plan.R f a).width ≤ _
    omega

/-- The ages of a run: at least a fortieth of R times its size, less one, and at most R times its size. -/
theorem length (seed : Seeded) : e.j.s.plan.R*j.size ≤ 50*(j.part.upto j.tag - j.L.age j.n - 1) ∧
    10*(j.part.upto j.tag - j.L.age j.n) ≤ 9*(e.j.s.plan.R*j.size) + 20 ∧ 1 ≤ j.size := by
  obtain ⟨v,p,same⟩ := j.seen seed
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  have pos := p.pos
  have span := p.span
  have lo : v ≤ j.size := p.lo
  have hi : j.size ≤ 2*v+1 := p.hi
  have up : e.j.s.plan.R*j.size ≤ 3*(e.j.s.plan.R*v) := by
    calc e.j.s.plan.R*j.size ≤ e.j.s.plan.R*(3*v) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have down : e.j.s.plan.R*v ≤ e.j.s.plan.R*j.size := Nat.mul_le_mul_left _ lo
  have age := j.age
  change j.L.age j.n = j.part.from j.tag at age
  rw [age]
  cases h : j.part <;> rw [h] at same <;> simp only [Part.from,Part.upto,Stamp.gate]
  · have := same (by simp); rw [this] at up down ⊢; omega
  · have := same (by simp); rw [this] at up down ⊢; omega
  · omega

/-- A whole home gets through the run in bounded time. -/
theorem within (seed : Seeded) (nt : (j.n:Time) ≤ t) (cap : t ≤ e.stop) (ok : j.L.sound t) (inn : j.L.age t ≤ j.part.upto j.tag) :
    t ≤ j.n + (120*(e.j.s.plan.R*j.size):ℕ)*e.j.s.high := by
  have lo : (↑(j.L.b+1):Time) ≤ t := (Nat.cast_le.mpr j.lo).trans nt
  obtain ⟨O,st,_⟩ := j.L.view seed lo cap ok
  have lead := leadTime seed g j.L.round j.L.c t O j.L.m j.L.born.mid j.n nt
    (j.L.core seed (by exact_mod_cast j.lo) j.cap j.ok)
  obtain ⟨_,wide⟩ := j.width seed nt cap ok inn
  obtain ⟨_,len,pos⟩ := j.length seed
  have large : 400000000*j.size ≤ e.j.s.plan.R*j.size := Nat.mul_le_mul_right j.size (huge g)
  have w : sizeAt j.L.round j.L.c j.L.m t = (j.L.tag t).width := (stampWidth _).symm
  change t ≤ j.n + ageTime e.j.s (j.L.age t - j.L.age j.n) + ageTime e.j.s (2*sizeAt j.L.round j.L.c j.L.m t+4) at lead
  rw [w] at lead
  refine lead.trans ?_
  unfold ageTime
  rw [add_assoc,←mul_add,←Nat.cast_add,mul_assoc,←Nat.cast_mul,mul_comm e.j.s.high]
  refine add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le) _
  simp only [show p₁ = 132 by rfl]
  omega

theorem lasts (seed : Seeded) {N : ℕ} (h : j.Ends N) (least : ∀ k < N, ¬j.Ends k) :
    2*j.n + e.j.s.plan.R*j.size*upper e.j.s.plan.R e.j.n ≤ 2*N ∧ N ≤ j.n + j.most := by
  obtain ⟨age,nN⟩ := h.exact seed least
  obtain ⟨long,_,pos⟩ := j.length seed
  have before : (j.n:Time) ≤ N := Nat.cast_le.mpr nN.le
  constructor
  · by_contra! short
    have st := j.L.core seed (by exact_mod_cast j.lo) j.cap j.ok
    have large : 400000000*j.size ≤ e.j.s.plan.R*j.size := Nat.mul_le_mul_right j.size (huge g)
    have := spanMarch (e:=j.L.round) seed h.2.1 h.2.2.1 st before (j.part.upto j.tag - j.L.age j.n - 1) (by
      change (N:Time) ≤ j.n + _*(25*e.j.s.high)
      rw [high_eq]
      have : N ≤ j.n + (j.part.upto j.tag - j.L.age j.n - 1)*(25*upper e.j.s.plan.R e.j.n) := by
        have := Nat.mul_le_mul_right (upper e.j.s.plan.R e.j.n) long
        nlinarith
      exact_mod_cast this)
    change j.L.age N ≤ j.L.age j.n + _ at this
    have := j.ahead seed
    omega
  · have := j.within seed before h.2.1 h.2.2.1 age.le
    rw [high_eq] at this
    have : N ≤ j.n + 120*(e.j.s.plan.R*j.size)*upper e.j.s.plan.R e.j.n := by exact_mod_cast this
    unfold most
    nlinarith [Nat.zero_le (e.j.s.plan.R*j.size*upper e.j.s.plan.R e.j.n)]

/-- §21.11. The length of a run, up to a constant, is R times its size. -/
theorem spans (seed : Seeded) : 2*j.n + e.j.s.plan.R*j.size*upper e.j.s.plan.R e.j.n ≤ 2*j.stop ∧ j.stop ≤ j.n + j.most := by
  unfold stop
  split
  · rename_i h
    exact j.lasts seed (Nat.find_spec h) fun k less => Nat.find_min h less
  · refine ⟨?_,le_rfl⟩
    unfold most
    nlinarith [Nat.zero_le (e.j.s.plan.R*j.size*upper e.j.s.plan.R e.j.n)]

/-- A home which is whole at the end of a run begins the next one there. -/
theorem goes (seed : Seeded) (cap : (j.stop:Time) ≤ e.stop) (ok : j.L.sound j.stop) :
    ∃ l : Run e, l.L = j.L ∧ l.n = j.stop ∧ l.part = j.part.next ∧ j.size ≤ l.size ∧ l.size ≤ 2*j.size+1 := by
  by_cases h : ∃ N, j.Ends N
  · have eq : j.stop = Nat.find h := dite_eq_left h
    rw [eq]
    exact j.follow seed (Nat.find_spec h) fun k less => Nat.find_min h less
  exfalso
  have eq : j.stop = j.n+j.most := dite_eq_right h
  have nt : (j.n:Time) ≤ j.stop := Nat.cast_le.mpr (by omega)
  have inn : j.L.age j.stop ≤ j.part.upto j.tag := by
    by_contra! past
    exact h ⟨j.stop,j.lo.trans (by omega),cap,ok,past.le⟩
  have := j.within seed nt cap ok inn
  rw [high_eq,eq] at this
  have : j.n + j.most ≤ j.n + 120*(e.j.s.plan.R*j.size)*upper e.j.s.plan.R e.j.n := by exact_mod_cast this
  obtain ⟨_,_,pos⟩ := j.length seed
  have U : 1 ≤ upper e.j.s.plan.R e.j.n := by
    have := high_one e; rw [high_eq] at this; exact_mod_cast this
  have R : 1 ≤ e.j.s.plan.R := (by norm_num : 1 ≤ 400000000).trans (huge g)
  have : 0 < e.j.s.plan.R*j.size*upper e.j.s.plan.R e.j.n := by positivity
  unfold most at *
  nlinarith

end Run
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Run.follow
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Run.spans
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Run.goes
