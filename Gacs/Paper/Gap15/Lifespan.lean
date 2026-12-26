module

public import Gacs.Paper.Gap15.Race

/-! G → 16.1 via 15.13. Limit the survival time of the running boundary across the single island. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

/-- Duration reserved by 16.1(b) for a continuing exposed boundary.
The five-colony address range replaces the smaller three-colony
bound that would need a separate crossing argument at a cut. -/
def destruction (s : Level) : Time := ((6*armCost*s.Q:ℕ):Time)*s.high

variable {s : Level} {S D : Type} {A : Scene s S D}
    {a b : Time} {p q : ℤ}

/-- One uninterrupted portion of a boundary. The last dwell need
not end in a move. The two endpoints use the same physical lattice. -/
structure Stretch (A : Scene s S D) (p q : ℤ) (a b : Time) where
  moves : ℕ
  walk : Walk A moves
  started : walk.time 0 = a
  last : b ≤ walk.time moves + (retreatCost (walk.edge moves):Time)*s.high
  startAt : p = walk.origin+(walk.edge 0).x*s.B
  endAt : q = walk.origin+(walk.edge moves).x*s.B

/-- Net movement into the damaged domain costs at most one
arm per step, plus the unresolved excursion at the endpoint. -/
theorem Stretch.paid (d : Stretch A p q a b) :
    ∃ r : ℤ, ∃ k : ℕ, b ≤ a+(k:Time)*s.high ∧
      q-p = r*s.B ∧ (k:ℤ) ≤ (r+healSpan+1)*armCost := by
  obtain ⟨k,l,f⟩ := d.walk.timed d.moves le_rfl b d.last
  rw [d.started] at l
  refine ⟨_,k,l,?_,f⟩
  unfold Walk.net
  rw [sub_mul]
  linarith [d.startAt,d.endAt]

/-- A single origin bounds the displacement of the boundary by
the finite address interval itself, even if the tracked cell is
not a member. No bound on the number of return visits is used. -/
theorem displacement (e : baseAt A ⟨p,a⟩ = baseAt A ⟨q,b⟩) :
    q-p < (5*(s.Q:ℤ))*s.B := by
  let u := (atCell A ⟨p,a⟩).addr
  let v := (atCell A ⟨q,b⟩).addr
  have i := u.property
  have j := v.property
  rw [Set.mem_Ico] at i j
  have d : v.val-u.val < 5*(s.Q:ℤ) := by omega
  have pos : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  have h := mul_lt_mul_of_pos_right d pos
  change p - u.val*s.B = q - v.val*s.B at e
  rw [sub_mul] at h
  linarith

/-- Allow one entire arm of lost service around the island,
and the geometric rollback of the damage plus nine sites and
one healing sleeve on each side. -/
def bridgeCost := 2*healSpan+islandSize+9

structure Interrupted (A : Scene s S D) (p q : ℤ) (a b : Time) where
  l : Time
  r : Time
  x : ℤ
  y : ℤ
  first : Stretch A p x a l
  second : Stretch A y q r b
  pause : r ≤ l+(armCost:Time)*s.high
  loss : x-y ≤ (bridgeCost:ℤ)*s.B

/-- Revised 15.13 from the two actual service histories and one
island. A boundary which continues within one origin has to stop
before the destruction deadline. A protected stop is a separate case. -/
theorem Interrupted.early (w : Interrupted A p q a b)
    (e : baseAt A ⟨p,a⟩ = baseAt A ⟨q,b⟩) : b < a+destruction s := by
  obtain ⟨r,k,d,h,y⟩ := w.first.paid
  obtain ⟨u,j,f,t,l⟩ := w.second.paid
  have v := displacement e
  have pos : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  have sum : r+u < 5*(s.Q:ℤ)+bridgeCost := by
    apply lt_of_mul_lt_mul_right _ pos.le
    rw [add_mul,add_mul]
    linarith [w.loss]
  have room := (stages s).1
  have z : k+armCost+j < 6*armCost*s.Q := by
    norm_num [bridgeCost,armCost,outCost,returnCost,markDelay,p₂,p₀,healSpan,delta,islandSize]
      at y l sum ⊢
    omega
  have c := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  have d₁ := w.pause.trans (add_le_add_left d _)
  refine (f.trans (add_le_add_left d₁ _)).trans_lt ?_
  rw [destruction,add_assoc,add_assoc,←add_mul,←add_mul,←add_assoc]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast z) c) _

end
end Gacs.Paper.Gap15
