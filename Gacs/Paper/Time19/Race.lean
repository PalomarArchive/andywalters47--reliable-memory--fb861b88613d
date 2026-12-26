module

public import Gacs.Paper.Time19.Meet
public import Gacs.Paper.Lift21.Weights
public import Gacs.Paper.Time19.Stream

/-! The first center to offer a poised stage takes three requests.
The other takes one. In a row of singletons the third
repeat is used for the external comparison instead. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

def slot (third early : Bool) : Fin 4 → Option Bool × ℕ
  | 0 => (some early,0)
  | 1 => (some early,1)
  | 2 => if third then (none,0) else (some early,2)
  | 3 => (some (!early),0)

theorem slots_unique : ∀ c b i j, slot c b i = slot c b j → i = j := by decide

theorem enabled {f : Layout} {n : ℕ} {x : ℤ} (d : Duel f n x) (b : Bool) (i : Fin 4) :
    d.enabled (slot d.three b i).1 := by
  unfold Duel.enabled
  exact (by decide : ∀ (a e : Bool) (j : Fin 4), (slot a e j).1 ≠ none ∨ a = true)
    d.three b i

def coin (p : Design) (n : ℕ) (w : Sample p.base) (u : ℤ) (j : ℕ) :=
  ∃ k, j = k + delay p.plan n ∧
    let h := (p.cell n (watch p.qread n w u k)).2
    poised h.sprout h.marchWait (p₁-1) ∧
      watch p.qread n w u (↑(k-1:ℕ)) ≠ watch p.qread n w u k

def startRace (f : Layout) (n : ℕ) (z : Visit) (k : ℕ) :=
  max (z.date + 9*H f n) ((k:Time) + 6*H f n)

def poisedAt (p : Design) (n : ℕ) (w : Sample p.base) (fromDate : Time)
    (c : Bool → ℤ) (l : ℕ) (b : Bool) :=
  fromDate ≤ l ∧ coin p n w (c b) l

namespace Pressure.Trio
/-- Four fixed calendar positions. The choice depends only on the
three earlier center switches, each seen before the first position. -/
def gate (a D : Time) (i : Fin 4) := a+3*D+(i.val:Time)*D/4

def places (a D u : Time) (i : Fin 4) (k : ℕ) :=
  k ≤ 5 ∧ gate a D i + D/100 ≤ u+(k:Time)*D ∧ u+(k:Time)*D ≤ gate a D i + 153*D/200

def good (a D : Time) (u : Option Bool → Time) (i : Fin 4) :=
  ∀ r, ∃ k, places a D (u r) i k

def selected (a D : Time) (u : Option Bool → Time) :=
  if h : ∃ i, good a D u i then h.choose else (0:Fin 4)

end Pressure.Trio

def selectedStart (p : Design) (n : ℕ) (fromDate : Time) (u : Option Bool → ℕ) : ℕ :=
  let a := fromDate-(delay p.plan n:Time)
  let D := clockMass (p.lev n) 1
  ⌈Pressure.Trio.gate a D (Pressure.Trio.selected a D (fun r => (u r:Time)))⌉₊ + delay p.plan n

def booked (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base) (a : Time)
    (d : Duel p.plan n x) (l : ℕ) (b : Bool) : Prop :=
  b = false ∧ ∃ u : Option Bool → ℕ, (∀ r,
    FirstHit (Chase.entry (coin p n w (d.place r)) a) (u r+delay p.plan n) () ∧
    u r+delay p.plan n ≤ l) ∧ l = selectedStart p n a u

def leadAt (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base) (a : Time)
    (d : Duel p.plan n x) (l : ℕ) (b : Bool) :=
  a ≤ l ∧ if d.three then booked p n x w a d l b else coin p n w (d.c b) l

structure Race (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base) (i : ℕ)
    (z : Visit) (k : ℕ) (d : Duel p.plan n x) (l : ℕ) (b : Bool) : Prop where
  head : Match p n x w i z k d
  lead : FirstHit (leadAt p n x w (startRace p.plan n z k) d) l b

variable {p : Design} {n : ℕ} {x : ℤ} {w v : Sample p.base} {z y : Visit} {i j : ℕ}

variable {k l a : ℕ} {u : ℤ} {d : Duel p.plan n x} {b : Bool} {t : Time}

theorem coin.transfer (g : coin p n w u j) (safe : inner p.plan n x u)
    (eq : agrees (sites p.plan n x) t w v) (h : (j:Time) ≤ t) :
    coin p n v u j := by
  obtain ⟨k,rfl,a⟩ := g
  rw [Nat.cast_add] at h
  refine ⟨k,rfl,?_⟩
  have prior : ((k-1:ℕ):Time)+delay p.plan n ≤ t :=
    (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le k 1)) _).trans h
  rw [← visible p.qread n u k t w v h (safe.thin eq),
      ← visible p.qread n u (↑(k-1:ℕ)) t w v prior (safe.thin eq)]
  exact a

theorem coins_eq (safe : inner p.plan n x u) (eq : agrees (sites p.plan n x) t w v)
    (h : (j:Time) ≤ t) : coin p n w u j ↔ coin p n v u j :=
  ⟨fun a => coin.transfer a safe eq h,fun a => coin.transfer a safe eq.flip h⟩

theorem booked.transfer {q : Time} (r : booked p n x w q d l b)
    (three : d.three = true) (eq : agrees (sites p.plan n x) t w v) (h : (l:Time) ≤ t) :
    booked p n x v q d l b := by
  obtain ⟨left,u,observed,which⟩ := r
  refine ⟨left,u,?_,which⟩
  intro s
  obtain ⟨first,paid⟩ := observed s
  refine ⟨first.transfer ?_,paid⟩
  intro j visited _
  exact and_congr_right' (coins_eq (d.safe (r:=s) (.inr three)) eq
    ((Nat.cast_le.mpr (visited.trans paid)).trans h))

theorem Race.transfer (r : Race p n x w i z k d l b)
    (eq : agrees (sites p.plan n x) t w v) (h : (l:Time) ≤ t) :
    Race p n x v i z k d l b := by
  have date := (max_le_iff.mp r.lead.now.1).2.trans h
  refine ⟨r.head.transfer (agreeSeen eq) date,r.lead.transfer ?_⟩
  intro j q b
  have time := (Nat.cast_le.mpr q).trans h
  unfold leadAt
  apply and_congr_right'
  split
  · next three => exact ⟨fun a => a.transfer three eq time,fun a => a.transfer three eq.flip time⟩
  exact coins_eq (d.centers b) eq time

theorem Race.unique {c : Bool} {e : Duel p.plan n x}
    (r : Race p n x w i z k d l b) (s : Race p n x w i y j e a c) :
    z = y ∧ k = j ∧ d = e ∧ l = a ∧ b = c := by
  obtain ⟨rfl,rfl,rfl⟩ := r.head.unique s.head
  exact ⟨rfl,rfl,rfl,r.lead.unique s.lead⟩

end
end Gacs.Paper.Frontier.Time19.Chase
