module

public import Gacs.Paper.Time19.PressureExpulsion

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

variable {g : Goal} {e : Round g}

/-- The date from which on a cell belongs to the home we follow. Homes at other places are followed from the start. -/
def onset (e : Round g) (c : ℤ) (i : Address e.j.s) : ℕ :=
  if c = e.root then wave e.j e.born (dist e.j i) else 0

def stands (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) :=
  (col e.j c i.val t).kind = .germ ∧ (col e.j c i.val t).core.val.addr.val = i.val ∧ (onset e c i:Time) ≤ t

def steady (e : Round g) (c : ℤ) (t : Time) :=
  ∀ i : Address e.j.s, ∀ u ≤ t, stands e c i u →
    near (installed g).plan e.j.n e.x (body e.j c i.val) ∧
      ¬Expelled e (body e.j c i.val) i.val (onset e c i) t

def further (r : Bool) (a b : ℤ) : Prop := if r then a ≤ b else b ≤ a

def limitAt (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) (r : Bool) :=
  ((col e.j c i.val t).ends r).val

def provenance (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) (r : Bool) :=
  limitAt e c i t r = i.val ∨
    ∃ (k : Address e.j.s) (u : Time), k.val = i.val + sign r ∧ u < t ∧ stands e c k u ∧
      limitAt e c k u r = limitAt e c i t r ∧
      (col e.j c i.val t).core.val.color = (col e.j c k.val u).core.val.color

def EndpointTrace : Prop :=
  Seeded → ∀ g (e : Round g) c, ∀ b ≤ e.stop, steady e c b →
    ∀ t ≤ b, ∀ i : Address e.j.s, stands e c i t → ∀ r,
      provenance e c i t r ∧
      ∀ u ≤ t, stands e c i u → further r (limitAt e c i u r) (limitAt e c i t r)

def affected (e : Round g) (y : ℤ) (n : ℕ) (b : Time) :=
  let c := home e.j y (e.j.data y n).core.val.addr
  ∃ (i : Address e.j.s) (u : Time), u ≤ b ∧ stands e c i u ∧
    (¬near (installed g).plan e.j.n e.x (body e.j c i.val) ∨
      Expelled e (body e.j c i.val) i.val (onset e c i) b)

section
variable {g : Goal} {e : Round g} {c : ℤ} {i k : Address e.j.s} {q u : Time}

theorem onset_cast (b d : ℕ) (h : b ≠ 0) : (wave e.j b d:Time) = b+4096*d*e.j.s.high := by
  unfold wave
  rw [ite_eq_right h]
  push_cast
  rfl

/-- At the date `onset` itself nothing stands at the place. -/
theorem onset_clear (h : onset e c i ≠ 0) : ¬markedAt e (body e.j c i.val) i.val (onset e c i) := by
  unfold onset at h ⊢
  split at h
  · rename_i same
    rw [ite_eq_left same]
    subst same
    exact (e.fresh fun z => h (by simp [wave,z])).off i
  · exact absurd rfl h

/-- What stands belonged to the home already when the same record was read before. -/
theorem stands.back (st : stands e c i q) (was : markedAt e (body e.j c i.val) i.val u) (_ : u ≤ q)
    (mid : ∀ t ∈ Set.Icc u q, e.j.h (body e.j c i.val) t = e.j.h (body e.j c i.val) u ∨
      e.j.h (body e.j c i.val) t = e.j.h (body e.j c i.val) q) : stands e c i u := by
  refine ⟨was.1,was.2,?_⟩
  by_contra late
  have lt := lt_of_not_ge late
  have ne : onset e c i ≠ 0 := fun z => by rw [z] at lt; simp at lt
  apply onset_clear ne
  unfold markedAt Stage.data
  rcases mid _ ⟨lt.le,st.2.2⟩ with a|a
  · rw [a]; exact was
  · rw [a]; exact ⟨st.1,st.2.1⟩

/-- A neighbour which was seen at about the same time belongs to the same home. -/
theorem stands.beside (st : stands e c i q) (was : markedAt e (body e.j c k.val) k.val u)
    (d : dist e.j k + 1 = dist e.j i ∨ dist e.j k = dist e.j i + 1 ∧ dist e.j i ≠ 0)
    (lag : q ≤ u+2048*e.j.s.high) : stands e c k u := by
  refine ⟨was.1,was.2,?_⟩
  have on := st.2.2
  unfold onset at on ⊢
  split at on
  swap
  · rename_i no; rw [ite_eq_right no]; simp
  rename_i same
  rw [ite_eq_left same]
  by_cases z : e.born = 0
  · simp [wave,z]
  rw [onset_cast _ _ z] at on ⊢
  have one : (2048:Time)*e.j.s.high ≤ 4096*e.j.s.high := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  rcases d with d|⟨d,far⟩
  · rw [← d] at on
    push_cast at on
    have a := on.trans (lag.trans (add_le_add_right one u))
    refine le_of_add_le_add_right (a := 4096*e.j.s.high) (le_of_eq_of_le ?_ a)
    ring
  · by_contra late
    subst same
    refine (e.fresh z).before k (by omega) u ?_ ?_ was
    · rw [onset_cast _ _ z,d,Nat.add_sub_cancel]
      exact on.trans lag
    · rw [onset_cast _ _ z]
      exact (lt_of_not_ge late).le

theorem Step.stood (s : Step e (body e.j c i.val) u q) (st : stands e c i q)
    (was : markedAt e (body e.j c i.val) i.val u) : stands e c i u := st.back was s.lt.le s.either

/-- At the date of the write the cell belonged to the home already. -/
theorem Step.written (s : Step e (body e.j c i.val) u q) (st : stands e c i q) :
    ∃ v, u < v ∧ v < u+e.j.s.high ∧ v ≤ q ∧ e.j.h (body e.j c i.val) v = e.j.h (body e.j c i.val) q ∧ stands e c i v := by
  obtain ⟨v,a,b,w,_,z⟩ := s
  have same := z v le_rfl b
  refine ⟨v,a,w,b,same,st.back ?_ b fun t ht => .inr (z t ht.1 ht.2)⟩
  unfold markedAt Stage.data
  rw [same]; exact ⟨st.1,st.2.1⟩

theorem lag_le (u : Time) : u+e.j.s.high ≤ u+2048*e.j.s.high :=
  add_le_add_right (le_mul_of_one_le_left' (by norm_num)) _

theorem beside_dist {r : Bool} (h : k.val = i.val + sign r) :
    dist e.j k + 1 = dist e.j i ∨ dist e.j k = dist e.j i + 1 := by
  unfold dist
  cases r <;> simp [sign] at h <;> omega

/-- The neighbour from whose record a cell of the arm was written. -/
theorem Step.source {r : Bool} (s : Step e (body e.j c i.val) u q) (st : stands e c i q)
    (was : markedAt e (body e.j c k.val) k.val u) (h : k.val = i.val + sign r) (off : i.val ≠ center e.j.s) :
    stands e c k u := by
  obtain ⟨v,_,w,_,_,sv⟩ := s.written st
  have far : dist e.j i ≠ 0 := by unfold dist; omega
  exact sv.beside was ((beside_dist h).imp id fun d => ⟨d,far⟩) (w.le.trans (lag_le u))

/-- For the central cell there is one more case: it is new and still alone. -/
theorem Step.sourceOr {r : Bool} (s : Step e (body e.j c i.val) u q) (st : stands e c i q)
    (was : markedAt e (body e.j c k.val) k.val u) (h : k.val = i.val + sign r) :
    stands e c k u ∨ ∀ r', limitAt e c i q r' = i.val := by
  by_cases off : i.val ≠ center e.j.s
  · exact .inl (s.source st was h off)
  have mid : dist e.j i = 0 := by unfold dist; omega
  have one : dist e.j k = 1 := by have := beside_dist h; omega
  obtain ⟨v,uv,w,_,same,sv⟩ := s.written st
  by_cases on : (onset e c k:Time) ≤ u
  · exact .inl ⟨was.1,was.2,on⟩
  right
  intro r'
  have fv := sv.2.2
  unfold onset at on fv
  split at on
  swap
  · simp at on
  rename_i root
  rw [ite_eq_left root] at fv
  have b0 : e.born ≠ 0 := fun z => on (by simp [wave,z])
  subst root
  rw [one] at on
  rw [mid] at fv
  have lim := ((e.fresh b0).still i mid v (by simpa [wave,b0] using fv) (by
    rw [onset_cast _ _ b0] at on ⊢
    push_cast at on ⊢
    have a := lt_of_not_ge on
    have x : u + e.j.s.high ≤ (e.born + 4096*1*e.j.s.high) + 4096*e.j.s.high :=
      add_le_add a.le (le_mul_of_one_le_left' (by norm_num))
    refine w.le.trans (x.trans (le_of_eq ?_))
    ring) ⟨sv.1,sv.2.1⟩).1 r'
  change (((e.j.cell (e.j.h (body e.j e.root i.val) q)).2).ends r').val = i.val
  rw [← same]
  exact lim

/-- A neighbour of about the same age belongs to the same home. -/
theorem stands.brother {r : Bool} (st : stands e c i u) (was : markedAt e (body e.j c k.val) k.val u)
    (h : k.val = i.val + sign r)
    (age : (e.j.data (body e.j c k.val) u).core.val.age.val ≤ (e.j.data (body e.j c i.val) u).core.val.age.val + 1) :
    stands e c k u := by
  by_cases off : dist e.j i ≠ 0
  · exact st.beside was ((beside_dist h).imp id fun d => ⟨d,off⟩) le_self_add
  have mid : dist e.j i = 0 := not_not.mp off
  have one : dist e.j k = 1 := by have := beside_dist h; omega
  by_cases on : (onset e c k:Time) ≤ u
  · exact ⟨was.1,was.2,on⟩
  exfalso
  have fv := st.2.2
  unfold onset at on fv
  split at on
  swap
  · simp at on
  rename_i root
  rw [ite_eq_left root] at fv
  have b0 : e.born ≠ 0 := fun z => on (by simp [wave,z])
  subst root
  rw [one] at on
  rw [mid] at fv
  have first : (e.born:Time) ≤ u := by simpa [wave,b0] using fv
  have low := (lt_of_not_ge on).le
  have more : (wave e.j e.born 1:Time) ≤ wave e.j e.born 2 := by
    rw [onset_cast _ _ b0,onset_cast _ _ b0]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have young := ((e.fresh b0).still i mid u first (low.trans more) ⟨st.1,st.2.1⟩).2
  have aged := (e.fresh b0).rest k one u first low was
  have young : (e.j.data (body e.j e.root i.val) u).core.val.age.val ≤ 100000 := young
  have aged : 200000 ≤ (e.j.data (body e.j e.root k.val) u).core.val.age.val := aged
  omega
end

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
