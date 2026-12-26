module

public import Gacs.Paper.Uniform.LiveProcInvariant
public import Gacs.Paper.Uniform.LiveOutside

/-! §§19.7, 19.11. The protected narrow arm in a clean run with the
systematic wires, projected on eleven low bits of one site. The arm
copies Hold and the draw, loads the draw, gates it away from the
stem address, prints it in three banks, adds the copy of Hold and
installs the three sums. The later Hold vote therefore reads the
same bit as before, provided the draw is zero away from the stem. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve
noncomputable section

namespace Proc

open Twenty

/-- Hold, draw, marked, buffer, result, three votes and three checks. -/
def banked (k : ℕ) : Prop :=
  k = 8 ∨ k = 110 ∨ k = 108 ∨ k = 58 ∨ k = 50 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨
    k = 38 ∨ k = 40 ∨ k = 42

def moveF (a b : ℕ) : Thread → Thread := fun x k => if k = b then x a else x k
def pairF : Thread → Thread := fun x k =>
  if k = 58 then x 110 else if k = 108 then x 8 else x k
def gateF : Thread → Thread := fun x k => if k = 50 then false else x k
def tallyF : Thread → Thread := fun x k =>
  if k = 38 then x 108 ^^ x 10 else if k = 40 then x 108 ^^ x 12
  else if k = 42 then x 108 ^^ x 14 else x k
def installF : Thread → Thread := fun x k =>
  if k = 10 then x 38 else if k = 12 then x 40 else if k = 14 then x 42 else x k

def passFlow (v : Visit) (last r n : ℕ) : Thread → Thread :=
  if n < v.gap then id
  else if n < Protection.startArgs v then pairF
  else if n < Protection.readStart v then id
  else if n < Protection.gateStart v then moveF 58 50
  else if n < Protection.afterRead v then
    if v.addr.toNat = last then id else gateF
  else moveF 50 (10+2*r)

def lateF (v : Visit) (t : ℕ) : Thread → Thread :=
  if t + 2*v.s.Q < Protection.cut v then id
  else if t + v.s.Q < Protection.cut v then tallyF
  else installF

def flow (v : Visit) (last t : ℕ) : Thread → Thread :=
  if t < 3*v.passCost then passFlow v last (t/v.passCost) (t%v.passCost)
  else lateF v t

variable (i : Ten.Input View) (shown : Bool → Bool) (v : Visit) (last : ℕ)

theorem passActs (r n : ℕ) (hr : r < 3) {k : ℕ} (h : banked k) :
    weave i (visible (Protection.passWire last wires v r n) shown) k =
      passFlow v last r n i.center.old.narrow k := by
  unfold Protection.passWire passFlow
  interval_cases r <;> split_ifs <;>
    (rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem branchActs (t : ℕ) {k : ℕ} (h : banked k) :
    weave i (visible (Protection.branch last wires v t) shown) k =
      flow v last t i.center.old.narrow k := by
  unfold Protection.branch flow lateF Protection.pass
  split_ifs with a
  · exact passActs i shown v last _ _
      ((Nat.div_lt_iff_lt_mul (by omega)).2 a) h
  all_goals (rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem sizes : 0 < v.s.Q ∧ 0 < v.code ∧ v.gap = 120*v.s.Q ∧
    Protection.startArgs v = v.gap + v.s.Q ∧
    Protection.readStart v = v.gap + v.s.Q + 3*v.code ∧
    Protection.gateStart v = v.gap + v.s.Q + 4*v.code ∧
    Protection.gateStart v ≤ Protection.afterRead v ∧
    Protection.afterRead v + v.code = v.passCost ∧
    Protection.cut v = 3*v.passCost + v.gap := by
  have q := (stages v.s).1
  have p := codePos v
  unfold Protection.gateStart Protection.readStart Protection.afterRead
    Protection.startArgs Protection.cut Visit.passCost Visit.gap
  omega

theorem inPass (t : ℕ) (a : t < 3*v.passCost) :
    ∃ q n, q < 3 ∧ n < v.passCost ∧ v.passCost*q + n = t ∧
      flow v last t = passFlow v last q n := by
  have hp : 0 < v.passCost := by omega
  refine ⟨t/v.passCost,t%v.passCost,(Nat.div_lt_iff_lt_mul hp).2 a,Nat.mod_lt _ hp,
    Nat.div_add_mod _ _,?_⟩
  unfold flow
  rw [ite_eq_left a]

theorem lateFlow (t : ℕ) (a : ¬t < 3*v.passCost) : flow v last t = lateF v t := by
  unfold flow
  rw [ite_eq_right a]

variable (q n : ℕ) (hq : q < 3) (x : Thread)
include hq

theorem passSame {k : ℕ} (h : k = 8 ∨ k = 110 ∨ k = 38 ∨ k = 40 ∨ k = 42) :
    passFlow v last q n x k = x k := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> interval_cases q <;> unfold passFlow <;>
    split_ifs <;> rfl

theorem pass108 : passFlow v last q n x 108 =
    if v.gap ≤ n ∧ n < Protection.startArgs v then x 8 else x 108 := by
  have z := sizes v
  interval_cases q <;> unfold passFlow <;> split_ifs <;> first | rfl | (exfalso; omega)

theorem pass58 : passFlow v last q n x 58 =
    if v.gap ≤ n ∧ n < Protection.startArgs v then x 110 else x 58 := by
  have z := sizes v
  interval_cases q <;> unfold passFlow <;> split_ifs <;> first | rfl | (exfalso; omega)

theorem pass50 : passFlow v last q n x 50 =
    if Protection.readStart v ≤ n ∧ n < Protection.gateStart v then x 58
    else if (Protection.gateStart v ≤ n ∧ n < Protection.afterRead v) ∧
      v.addr.toNat ≠ last then false
    else x 50 := by
  have z := sizes v
  interval_cases q <;> unfold passFlow <;> split_ifs <;> first | rfl | (exfalso; omega)

private theorem passVote' (r : ℕ) (hr : r < 3) : passFlow v last q n x (10+2*r) =
    if q = r then (if Protection.afterRead v ≤ n then x 50 else x (10+2*r))
    else x (10+2*r) := by
  have z := sizes v
  interval_cases q <;> interval_cases r <;> unfold passFlow <;> split_ifs <;>
    first | rfl | (exfalso; omega)

theorem passVote (r : ℕ) (hr : r < 3) : passFlow v last q n x (10+2*r) =
    if Protection.afterRead v ≤ n ∧ q = r then x 50 else x (10+2*r) := by
  rw [passVote' v last q n hq x r hr]
  by_cases c : q = r <;> by_cases d : Protection.afterRead v ≤ n <;> simp [c,d]

omit hq

variable (t : ℕ)

theorem lateSame {k : ℕ} (h : k = 8 ∨ k = 110 ∨ k = 108 ∨ k = 58 ∨ k = 50) :
    lateF v t x k = x k := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> unfold lateF <;> split_ifs <;> rfl

theorem lateCheck (r : ℕ) (hr : r < 3) : lateF v t x (38+2*r) =
    if ¬(t + 2*v.s.Q < Protection.cut v) ∧ t + v.s.Q < Protection.cut v
      then x 108 ^^ x (10+2*r) else x (38+2*r) := by
  interval_cases r <;> unfold lateF <;> split_ifs <;> first | rfl | (exfalso; omega)

theorem lateVote (r : ℕ) (hr : r < 3) : lateF v t x (10+2*r) =
    if ¬(t + v.s.Q < Protection.cut v) then x (38+2*r) else x (10+2*r) := by
  interval_cases r <;> unfold lateF <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- One call: inside the window the arm, outside it the old projection. -/
def stepped (v : Visit) (last u : ℕ) (x y : Thread) : Prop :=
  (v.refreshCost ≤ u → u < cut v →
    ∀ k, banked k → y k = flow v last (u-v.refreshCost) x k) ∧
  (¬(v.refreshCost ≤ u ∧ u < cut v) → applied v u x y)

theorem quietEvent {u : ℕ} (h : ¬(v.refreshCost ≤ u ∧ u < cut v)) :
    event v u = .idle ∨ (event v u = .commit ∧ cut v ≤ u) := by
  have cu : cut v = v.refreshCost + (3*v.passCost+v.gap) := rfl
  by_cases a : u < v.refreshCost
  · left
    unfold event
    rw [ite_eq_left a]
  have c : cut v ≤ u := by omega
  unfold event roundAt
  rw [ite_eq_right a,ite_eq_right (by omega)]
  split
  · exact .inr ⟨rfl,c⟩
  · exact .inl rfl

/-- The clean invariant. `e` is the draw bit and `b` the expected bit. -/
structure Kept (v : Visit) (e b : Bool) (u : ℕ) (x : Thread) : Prop where
  draw : x 110 = e
  hold : u < cut v → x 8 = (b ^^ e)
  marked : v.refreshCost + v.gap < u → u < cut v → x 108 = (b ^^ e)
  buffer : v.refreshCost + v.gap < u → u < cut v → x 58 = e
  loaded : v.refreshCost + Protection.readStart v < u → u < cut v → x 50 = e
  printed : ∀ r < 3, v.refreshCost + (Protection.afterRead v + v.passCost*r) < u →
    u + v.s.Q < cut v → x (10+2*r) = e
  checked : ∀ r < 3, cut v < u + 2*v.s.Q → u < cut v → x (38+2*r) = b
  stored : ∀ r < 3, cut v < u + v.s.Q → x (10+2*r) = b
  committed : cut v < u → x 8 = b

variable {v} {last} {x}
variable {e b : Bool} {u u' : ℕ} {y : Thread}

theorem Kept.start (d : x 110 = e) (h : x 8 = (b ^^ e)) : Kept v e b 0 x := by
  have z := sizes v
  have cu : cut v = v.refreshCost + (3*v.passCost+v.gap) := rfl
  refine ⟨d,fun _ => h,?_,?_,?_,?_,?_,?_,?_⟩
  · intro m; omega
  · intro m; omega
  · intro m; omega
  · intro r _ m; omega
  · intro r _ m; omega
  · intro r _ m; omega
  · intro m; omega

private theorem vote (r : ℕ) (hr : r < 3) : test (10+2*r) :=
  .inr (.inr (.inr ⟨⟨r,hr⟩,by
    unfold low Slot.box Slot.vote
    simp only [Bool.toNat_false]
    omega⟩))

private theorem mix (b e : Bool) : ((b ^^ e) ^^ e) = b := by cases b <;> cases e <;> rfl

theorem Kept.advance (st : Kept v e b u x) (off : v.addr.toNat ≠ last → e = false)
    (f : stepped v last u x y) (l : u ≤ u') (r : u' ≤ u+1) : Kept v e b u' y := by
  have z := sizes v
  have cu : cut v = v.refreshCost + (3*v.passCost+v.gap) := rfl
  by_cases w : v.refreshCost ≤ u ∧ u < cut v
  · have g := f.1 w.1 w.2
    by_cases a : u - v.refreshCost < 3*v.passCost
    · obtain ⟨q,n,hq,hn,hd,fl⟩ := inPass v last _ a
      have g' : ∀ k, banked k → y k = passFlow v last q n x k :=
        fun k hk => (g k hk).trans (congrFun (congrFun fl x) k)
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact (g' 110 (by unfold banked; omega)).trans
          ((passSame v last q n hq x (by omega)).trans st.draw)
      · intro _
        exact (g' 8 (by unfold banked; omega)).trans
          ((passSame v last q n hq x (by omega)).trans (st.hold w.2))
      · intro m _
        rw [g' 108 (by unfold banked; omega),pass108 v last q n hq x]
        by_cases h : v.gap ≤ n ∧ n < Protection.startArgs v
        · rw [ite_eq_left h]
          exact st.hold w.2
        rw [ite_eq_right h]
        exact st.marked (by interval_cases q <;> omega) w.2
      · intro m _
        rw [g' 58 (by unfold banked; omega),pass58 v last q n hq x]
        by_cases h : v.gap ≤ n ∧ n < Protection.startArgs v
        · rw [ite_eq_left h]
          exact st.draw
        rw [ite_eq_right h]
        exact st.buffer (by interval_cases q <;> omega) w.2
      · intro m _
        rw [g' 50 (by unfold banked; omega),pass50 v last q n hq x]
        by_cases h : Protection.readStart v ≤ n ∧ n < Protection.gateStart v
        · rw [ite_eq_left h]
          exact st.buffer (by interval_cases q <;> omega) w.2
        rw [ite_eq_right h]
        by_cases h' : (Protection.gateStart v ≤ n ∧ n < Protection.afterRead v) ∧
            v.addr.toNat ≠ last
        · rw [ite_eq_left h']
          exact (off h'.2).symm
        rw [ite_eq_right h']
        exact st.loaded (by interval_cases q <;> omega) w.2
      · intro j hj m c
        rw [g' (10+2*j) (by unfold banked; omega),passVote v last q n hq x j hj]
        by_cases h : Protection.afterRead v ≤ n ∧ q = j
        · rw [ite_eq_left h]
          exact st.loaded (by interval_cases q <;> omega) w.2
        rw [ite_eq_right h]
        exact st.printed j hj (by interval_cases q <;> interval_cases j <;> omega) (by omega)
      · intro j _ m _
        omega
      · intro j _ m
        omega
      · intro m
        omega
    · have g' : ∀ k, banked k → y k = lateF v (u-v.refreshCost) x k :=
        fun k hk => (g k hk).trans (congrFun (congrFun (lateFlow v last _ a) x) k)
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact (g' 110 (by unfold banked; omega)).trans
          ((lateSame v x _ (by omega)).trans st.draw)
      · intro _
        exact (g' 8 (by unfold banked; omega)).trans
          ((lateSame v x _ (by omega)).trans (st.hold w.2))
      · intro _ _
        exact (g' 108 (by unfold banked; omega)).trans
          ((lateSame v x _ (by omega)).trans (st.marked (by omega) w.2))
      · intro _ _
        exact (g' 58 (by unfold banked; omega)).trans
          ((lateSame v x _ (by omega)).trans (st.buffer (by omega) w.2))
      · intro _ _
        exact (g' 50 (by unfold banked; omega)).trans
          ((lateSame v x _ (by omega)).trans (st.loaded (by omega) w.2))
      · intro j hj m c
        rw [g' (10+2*j) (by unfold banked; omega),lateVote v x _ j hj,
          ite_eq_right (fun h => h (by omega))]
        exact st.printed j hj (by interval_cases j <;> omega) (by omega)
      · intro j hj m c
        rw [g' (38+2*j) (by unfold banked; omega),lateCheck v x _ j hj]
        by_cases h : ¬(u - v.refreshCost + 2*v.s.Q < Protection.cut v) ∧
            u - v.refreshCost + v.s.Q < Protection.cut v
        · rw [ite_eq_left h,st.marked (by omega) w.2,
            st.printed j hj (by interval_cases j <;> omega) (by omega)]
          exact mix b e
        rw [ite_eq_right h]
        exact st.checked j hj (by omega) w.2
      · intro j hj m
        rw [g' (10+2*j) (by unfold banked; omega),lateVote v x _ j hj]
        by_cases h : ¬(u - v.refreshCost + v.s.Q < Protection.cut v)
        · rw [ite_eq_left h]
          exact st.checked j hj (by omega) w.2
        rw [ite_eq_right h]
        exact st.stored j hj (by omega)
      · intro m
        omega
  · have f' := f.2 w
    rcases quietEvent v w with ev|⟨ev,late⟩
    · have same : ∀ k, test k → y k = x k := by
        intro k tk
        rw [f' k tk,ev]
        rfl
      have ne : cut v ≠ u := by
        intro h
        rw [← h,firstCommit] at ev
        cases ev
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact (same 110 (.inr (.inl rfl))).trans st.draw
      · intro _
        exact (same 8 (.inl (.inl rfl))).trans (st.hold (by omega))
      · intro _ _
        exact (same 108 (.inl (.inr rfl))).trans (st.marked (by omega) (by omega))
      · intro _ _
        omega
      · intro _ _
        exact (same 50 (.inr (.inr (.inl rfl)))).trans (st.loaded (by omega) (by omega))
      · intro j _ _ _
        omega
      · intro j _ _ _
        omega
      · intro j hj _
        exact (same _ (vote j hj)).trans (st.stored j hj (by omega))
      · intro _
        exact (same 8 (.inl (.inl rfl))).trans (st.committed (by omega))
    · have same : ∀ k, test k → k ≠ 8 → y k = x k := by
        intro k tk d
        rw [f' k tk,ev,effect,voted,ite_eq_right d]
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact (same 110 (.inr (.inl rfl)) (by omega)).trans st.draw
      · intro _
        omega
      · intro _ _
        omega
      · intro _ _
        omega
      · intro _ _
        omega
      · intro j _ _ _
        omega
      · intro j _ _ _
        omega
      · intro j hj _
        exact (same _ (vote j hj) (by omega)).trans (st.stored j hj (by omega))
      · intro _
        have a0 : x 10 = b := st.stored 0 (by omega) (by omega)
        have a1 : x 12 = b := st.stored 1 (by omega) (by omega)
        have a2 : x 14 = b := st.stored 2 (by omega) (by omega)
        rw [f' 8 (.inl (.inl rfl)),ev,effect,voted,ite_eq_left rfl,tallyVote,a0,a1,a2]
        cases b <;> rfl

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
