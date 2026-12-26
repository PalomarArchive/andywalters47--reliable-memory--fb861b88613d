module

public import Gacs.Paper.Uniform.LiveDrainGrid
public import Gacs.Paper.Uniform.LiveMailSeed
public import Gacs.Paper.Uniform.LiveRelay23

/-! The ideal row as a timed column for the paced lanes. One row per tick, so
every integer date is a switch and a write at n+1 has read row n. Signal E is
wiped from the age marker: no lane rule reads it. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

def wipeOne (f : Field) (a : Letter) : Letter :=
  if f == .age then a.map (fun z => {z with adj := false}) else a
def wipe (r : Rack) : Rack := fun k l f => wipeOne f (r k l f)
def wipeCard (c : Card) : Card := {c with mail := wipe c.mail}
def wipeView (i : Ten.Input Card) : Ten.Input Card :=
  {i with center := wipeCard i.center, side := fun j => wipeCard (i.side j)}

abbrev Spot := ℕ × ℤ
def ticked : Paper.History ℤ Spot := fun y t => (⌊t⌋₊,y)

section time
theorem at_nat (y : ℤ) (n : ℕ) : ticked y (n:Time) = (n,y) := by
  simp [ticked]

theorem sw_nat (y : ℤ) (n : ℕ) : Paper.switch ticked y (n:Time) := by
  cases n with
  | zero => left; simp
  | succ n =>
    right
    refine ⟨(n,y),⟨(n:Time),by exact_mod_cast Nat.lt_succ_self n,?_⟩,?_⟩
    · intro t a b
      have e : ⌊t⌋₊ = n := by
        rw [Nat.floor_eq_iff zero_le]
        exact ⟨a.le,by exact_mod_cast b⟩
      simp [ticked,e]
    · rw [at_nat]
      intro h
      exact absurd (congrArg Prod.fst h) (Nat.succ_ne_self n)

theorem sw_iff (y : ℤ) (t : Time) : Paper.switch ticked y t ↔ ∃ n : ℕ, t = n := by
  constructor
  · intro h
    by_contra no
    push Not at no
    rcases h with rfl|⟨z,⟨u,ut,g⟩,ne⟩
    · exact no 0 (by simp)
    apply ne
    have lt : ((⌊t⌋₊:ℕ):Time) < t := lt_of_le_of_ne (Nat.floor_le zero_le) (Ne.symm (no _))
    obtain ⟨w,a,b⟩ := exists_between (max_lt ut lt)
    have e : ⌊w⌋₊ = ⌊t⌋₊ := by
      apply le_antisymm (Nat.floor_mono b.le)
      exact Nat.le_floor ((le_max_right _ _).trans a.le)
    rw [← g w ((le_max_left _ _).trans_lt a) b]
    simp [ticked,e]
  rintro ⟨n,rfl⟩
  exact sw_nat y n

theorem next_nat (y : ℤ) (n : ℕ) :
    Seven.nextSwitch ticked y (n:Time) ((n+1:ℕ):Time) := by
  refine ⟨by exact_mod_cast Nat.lt_succ_self n,sw_nat y _,?_⟩
  intro t a b
  obtain ⟨k,rfl⟩ := (sw_iff y t).mp b
  exact_mod_cast (by exact_mod_cast a : n < k)
end time

variable {p : Plan} {m : ℕ} (v : Literal p m) {s : Level} (d : Seed s)

/-- The clean line as a relay column. `low` is the plane of bits tracked beside
the stamps: the stored narrow bits, or one column of the wide rows. -/
def column (low : Spot → Thread) : Relay23.Column where
  S := Spot
  s := s.next
  h := ticked
  low := 1
  high := 1
  pos := one_pos
  ratio := by norm_num
  finite := by
    intro y t
    refine ((Set.finite_Iic ⌊t⌋₊).image (fun n : ℕ => (n:Time))).subset ?_
    rintro u ⟨a,b⟩
    obtain ⟨n,rfl⟩ := (sw_iff y u).mp b
    exact ⟨n,Nat.le_floor a,rfl⟩
  right := by
    intro y t
    refine ⟨(⌊t⌋₊:Time)+1,Nat.lt_floor_add_one t,?_⟩
    intro z a b
    have e : ⌊z⌋₊ = ⌊t⌋₊ := by
      rw [Nat.floor_eq_iff zero_le]
      exact ⟨(Nat.floor_le zero_le).trans a,b⟩
    simp [ticked,e]
  bank := fun z => {d.memo v 0 z.1 z.2 with rack := wipe (d.memo v 0 z.1 z.2).rack, narrow := low z}
  view := fun y t => wipeView (d.port v 0 ⌊t⌋₊ y)

theorem run (low : Spot → Thread) (y : ℤ) (lo hi : Time) : Relay23.Run (column v d low) y lo hi := by
  constructor
  · intro t a _ h
    obtain ⟨n,rfl⟩ := (sw_iff y t).mp h
    have a' : lo + 1 ≤ (n:Time) := a
    cases n with
    | zero =>
      have : (1:Time) ≤ 0 := le_trans le_add_self (le_of_le_of_eq a' Nat.cast_zero)
      exact absurd this (by norm_num)
    | succ n =>
      exact ⟨n,sw_nat y n,next_nat y n,by change _ ≤ (n:Time)+1; push_cast; exact le_rfl⟩
  · intro t _ _
    exact ⟨(⌊t⌋₊:Time),Nat.floor_le zero_le,Nat.lt_floor_add_one t,sw_nat y _⟩
  · intro u w _ a _ b c
    obtain ⟨n,rfl⟩ := (sw_iff y u).mp b
    obtain ⟨k,rfl⟩ := (sw_iff y w).mp c
    change (n:Time)+1 ≤ k
    exact_mod_cast (by exact_mod_cast a : n < k)

/-- Physical site of travel position i on the road into the colony at x. -/
def spot (s : Level) (x : ℤ) (k : Bool) (i : ℕ) : ℤ :=
  if k then x-s.Q+i else x+2*s.Q-1-i

def road (x : ℤ) (k : Bool) (low aux : Spot → Thread) : Relay23.Road (column v d low) where
  n := 2*s.next.Q
  k := k
  active := true
  seam := s.next.Q
  touch := true
  site := spot s.next x k
  aux := aux
  read := fun _ t => t-1/2

/-- Every cell of row t is a member at its own age. -/
abbrev Clocked (t : ℕ) := Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t

variable {v d} {x : ℤ} {k : Bool} {i t : ℕ}

/-- Colony and travel coordinate of a road position. -/
theorem spotLow (x : ℤ) (k : Bool) (i t : ℕ) :
    d.port v 0 t (spot s.next x k i) = d.node v (peer s.next x (!k)) t k i := by
  unfold Seed.node Seed.port Seed.site
  have e : (0:ℤ)+spot s.next x k i = peer s.next x (!k)+Mail.place s.next k i := by
    cases k <;> simp [spot,peer,Mail.place,dir] <;> ring
  rw [e]

theorem spotHigh (x : ℤ) (k : Bool) (i t : ℕ) :
    d.port v 0 t (spot s.next x k (s.next.Q+i)) = d.node v x t k i := by
  unfold Seed.node Seed.port Seed.site
  have e : (0:ℤ)+spot s.next x k (s.next.Q+i) = x+Mail.place s.next k i := by
    cases k <;> simp [spot,Mail.place] <;> ring
  rw [e]

theorem spotInj (s : Level) (x : ℤ) (k : Bool) : Function.Injective (spot s x k) := by
  intro a b h
  unfold spot at h
  split at h <;> omega

section geometry
variable (root : Turn.seat s.next x = 0) (clock : Clocked v d t)
include root clock

/-- Everything the lane rule asks of one road cell, at one date. -/
theorem cell (h : i < 2*s.next.Q) :
    let y := d.port v 0 t (spot s.next x k i)
    y.center.here.addr = Mail.place s.next k (if i < s.next.Q then i else (i:ℤ)-s.next.Q) ∧
    y.center.here.member = true ∧ y.center.here.live = true ∧
    (0 < i → (y.side (!k)) = (d.port v 0 t (spot s.next x k (i-1))).center ∧
      edge s.next y.center.here (y.side (!k)).here (!k) (y.adjacent (!k)) =
        if i = s.next.Q then .touching else .same) ∧
    (i+1 < 2*s.next.Q → (y.side k) = (d.port v 0 t (spot s.next x k (i+1))).center ∧
      edge s.next y.center.here (y.side k).here k (y.adjacent k) =
        if i+1 = s.next.Q then .touching else .same) := by
  have q := (stages s.next).1
  dsimp only
  rcases Nat.lt_or_ge i s.next.Q with l|l
  · have r := peer_root root (!k)
    have b : Mail.within s.next (i:ℤ) := ⟨by omega,by omega⟩
    have a := Drainage.nodeHere clock r b k
    rw [spotLow]
    refine ⟨by rw [ite_eq_left l]; exact a.1,a.2.2.2.1,a.2.2.1,?_,?_⟩
    · intro z
      have c := Drainage.minus clock r b k (by omega)
      rw [ite_eq_right (by omega),spotLow,show ((i-1:ℕ):ℤ) = (i:ℤ)-1 by omega]
      exact c
    intro _
    rcases Nat.lt_or_ge (i+1) s.next.Q with u|u
    · have c := Drainage.plus clock r b k (by omega)
      rw [ite_eq_right (by omega),spotLow]
      exact c
    have c := Drainage.outer clock r b k (by omega)
    have e : i+1 = s.next.Q+0 := by omega
    rw [ite_eq_left (by omega),e,spotHigh]
    rw [show peer s.next (peer s.next x (!k)) k = x by
      simpa using reverse_peer s.next x (!k)] at c
    exact c
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have b : Mail.within s.next (j:ℤ) := ⟨by omega,by omega⟩
  have a := Drainage.nodeHere clock root b k
  rw [spotHigh]
  refine ⟨by rw [ite_eq_right (by omega)]; simpa using a.1,a.2.2.2.1,a.2.2.1,?_,?_⟩
  · intro _
    rcases Nat.eq_zero_or_pos j with rfl|u
    · have c := Drainage.inner clock root b k rfl
      rw [ite_eq_left (by omega),show s.next.Q+0-1 = s.next.Q-1 by omega,spotLow,
        show ((s.next.Q-1:ℕ):ℤ) = (s.next.Q:ℤ)-1 by omega]
      exact c
    have c := Drainage.minus clock root b k (by omega)
    rw [ite_eq_right (by omega),show s.next.Q+j-1 = s.next.Q+(j-1) by omega,spotHigh,
      show ((j-1:ℕ):ℤ) = (j:ℤ)-1 by omega]
    exact c
  intro u
  have c := Drainage.plus clock root b k (by omega)
  rw [ite_eq_right (by omega),Nat.add_assoc,spotHigh]
  exact c

end geometry

section survey
variable (root : Turn.seat s.next x = 0) {A B : ℕ}
    (clock : ∀ n, A ≤ n → n ≤ B → Clocked v d n) (low aux : Spot → Thread)
include root clock

omit root in
private theorem floored {t : Time} (h : t ∈ Set.Icc (A:Time) (B:Time)) : Clocked v d ⌊t⌋₊ :=
  clock _ (Nat.le_floor h.1) (by
    have := Nat.floor_mono h.2
    rwa [Nat.floor_natCast] at this)

omit clock in
theorem path_back (h : i < 2*s.next.Q) (ck : Clocked v d t) :
    Pace23.port (Pace23.atLevel s.next) (wipeView (d.port v 0 t (spot s.next x k i))) k
        (decide (s.next.Q ≤ i)) true =
      if i = 0 then none else some (decide (s.next.Q ≤ i-1)) := by
  have q := (stages s.next).1
  obtain ⟨ad,-,-,up,-⟩ := cell (k:=k) root ck h
  unfold Pace23.port
  change (if (decide (s.next.Q ≤ i) != true) &&
    ((d.port v 0 t (spot s.next x k i)).center.here.addr == endAddr s.next (!k)) then none else
      path (edge s.next (d.port v 0 t (spot s.next x k i)).center.here
        ((d.port v 0 t (spot s.next x k i)).side (!k)).here (!k)
        ((d.port v 0 t (spot s.next x k i)).adjacent (!k))) true (decide (s.next.Q ≤ i))) = _
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · have e : (d.port v 0 t (spot s.next x k 0)).center.here.addr = endAddr s.next (!k) := by
      rw [ad]
      exact (Mail.trailing _ _ _).mpr (by rw [ite_eq_left (by omega)]; rfl)
    rw [ite_eq_left (by simp [e]; omega),ite_eq_left rfl]
  rw [(up pos).2,ad,ite_eq_right (c:=i=0) (by omega)]
  have no : ((decide (s.next.Q ≤ i) != true) &&
      (Mail.place s.next k (if i < s.next.Q then (i:ℤ) else (i:ℤ)-s.next.Q) == endAddr s.next (!k))) = false := by
    rcases Nat.lt_or_ge i s.next.Q with l|l
    · have : Mail.place s.next k (i:ℤ) ≠ endAddr s.next (!k) := by
        rw [Ne,Mail.trailing]; omega
      simp [l,this]
    simp [l]
  rw [no]
  rcases Nat.lt_trichotomy i s.next.Q with l|l|l
  · simp [path,show i ≠ s.next.Q by omega,show ¬s.next.Q ≤ i by omega,show ¬s.next.Q ≤ i-1 by omega]
  · subst l
    simp [path,show ¬s.next.Q ≤ s.next.Q-1 by omega]
  simp [path,show i ≠ s.next.Q by omega,show s.next.Q ≤ i by omega,show s.next.Q ≤ i-1 by omega]

omit clock in
theorem path_fore (h : i < 2*s.next.Q) (ck : Clocked v d t) :
    Pace23.port (Pace23.atLevel s.next) (wipeView (d.port v 0 t (spot s.next x k i))) k
        (decide (s.next.Q ≤ i)) false =
      if i+1 < 2*s.next.Q then some (decide (s.next.Q ≤ i+1)) else none := by
  have q := (stages s.next).1
  obtain ⟨ad,-,-,-,down⟩ := cell (k:=k) root ck h
  unfold Pace23.port
  change (if (decide (s.next.Q ≤ i) != false) &&
    ((d.port v 0 t (spot s.next x k i)).center.here.addr == endAddr s.next k) then none else
      path (edge s.next (d.port v 0 t (spot s.next x k i)).center.here
        ((d.port v 0 t (spot s.next x k i)).side k).here k
        ((d.port v 0 t (spot s.next x k i)).adjacent k)) false (decide (s.next.Q ≤ i))) = _
  rcases Nat.lt_or_ge (i+1) (2*s.next.Q) with pos|last
  swap
  · have e : (d.port v 0 t (spot s.next x k i)).center.here.addr = endAddr s.next k := by
      rw [ad]
      exact (Mail.leading _ _ _).mpr (by rw [ite_eq_right (by omega)]; omega)
    rw [ite_eq_left (by simp [e]; omega),ite_eq_right (by omega)]
  rw [(down pos).2,ad,ite_eq_left (c:=i+1 < 2*s.next.Q) pos]
  have no : ((decide (s.next.Q ≤ i) != false) &&
      (Mail.place s.next k (if i < s.next.Q then (i:ℤ) else (i:ℤ)-s.next.Q) == endAddr s.next k)) = false := by
    rcases Nat.lt_or_ge i s.next.Q with l|l
    · simp [l]
    have : Mail.place s.next k ((i:ℤ)-s.next.Q) ≠ endAddr s.next k := by
      rw [Ne,Mail.leading]; omega
    simp [show ¬i < s.next.Q by omega,this]
  rw [no]
  rcases Nat.lt_trichotomy (i+1) s.next.Q with l|l|l
  · simp [path,show i+1 ≠ s.next.Q by omega,show ¬s.next.Q ≤ i by omega,show ¬s.next.Q ≤ i+1 by omega]
  · simp [path,l,show ¬s.next.Q ≤ i by omega]
  simp [path,show i+1 ≠ s.next.Q by omega,show s.next.Q ≤ i by omega,show s.next.Q ≤ i+1 by omega]

theorem survey : Relay23.Survey (road v d x k low aux) (A:Time) (B:Time) := by
  have q := (stages s.next).1
  constructor
  · exact q
  · change s.next.Q ≤ 2*s.next.Q ∧ 2*s.next.Q ≤ 3*s.next.Q
    omega
  · change if true = true then s.next.Q ≤ s.next.Q ∧ s.next.Q ≤ 2*s.next.Q-s.next.Q else _
    rw [ite_eq_left rfl]; omega
  · exact (spotInj s.next x k).injOn
  · intro i _
    exact run v d _ _ _ _
  · intro i _ t _
    rfl
  · intro i h t w a la
    obtain ⟨ad,me,-⟩ := cell (k:=k) root (floored clock w) h
    change ((!decide (s.next.Q ≤ i) && (d.port v 0 ⌊t⌋₊ (spot s.next x k i)).center.here.member &&
        (d.port v 0 ⌊t⌋₊ (spot s.next x k i)).center.here.addr == (a:ℤ)) = true ↔
        true = true ∧ i = if k then a else s.next.Q-1-a) ∧
      ((decide (s.next.Q ≤ i) && (d.port v 0 ⌊t⌋₊ (spot s.next x k i)).center.here.member &&
        (d.port v 0 ⌊t⌋₊ (spot s.next x k i)).center.here.addr == (a:ℤ)) = true ↔
        i = 2*s.next.Q-s.next.Q+if k then a else s.next.Q-1-a)
    have h' : i < 2*s.next.Q := h
    have la' : a < s.next.Q := la
    rw [ad,me]
    rcases Nat.lt_or_ge i s.next.Q with l|l
    · cases k <;> simp [Mail.place,l,show ¬s.next.Q ≤ i by omega] <;> omega
    cases k <;> simp [Mail.place,l,show ¬i < s.next.Q by omega] <;> omega
  · intro i h t w
    exact path_back root h (floored clock w)
  · intro i h t w
    exact path_fore root h (floored clock w)
  · intro i h pos t w
    obtain ⟨-,-,-,up,-⟩ := cell (k:=k) root (floored clock w) h
    obtain ⟨a,b⟩ := up pos
    refine ⟨?_,?_⟩
    · change wipe ((d.port v 0 ⌊t⌋₊ (spot s.next x k i)).side (!k)).mail = _
      rw [a]; rfl
    exact b
  intro i h l t w
  obtain ⟨-,-,-,-,down⟩ := cell (k:=k) root (floored clock w) h
  change wipe ((d.port v 0 ⌊t⌋₊ (spot s.next x k i)).side k).mail = _
  rw [(down l).1]; rfl

end survey

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
