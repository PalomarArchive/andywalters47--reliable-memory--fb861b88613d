module

public import Cont32.Ground

/-! The clock cell as a ground. A cell shows a letter of the simulated automaton. A cell
is flagged when the letters shown in its recent past break the timing or the rule:

* it changes its letter although it did not get the result of the rule applied to three
  letters shown at one moment soon after its previous change, or it changes too early;
* it has kept its letter for a full period.

The flag reads only the past of the site and its two neighbours, so the noise has no say
in the definition. The rules of the medium then hold by definition, and the whole
probabilistic content is in the two prices collected in `Priced`. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper
open Gacs.Strong (Word Triple)
open Seven (Paths MarkedRule timeMark region covers Det)
open scoped Classical ENNReal
noncomputable section

structure Cell where
  lo : ℕ
  up : ℕ
  pos : 16 < lo
  ordered : lo ≤ up
  close : 2000000*up ≤ 2000001*lo
  raw : ℕ → ℕ
  init : ∀ {q}, Word (q+1) → Word (raw q)
  out : ∀ {q}, Word (raw q) → Word (q+1)
  back : ∀ {q} (a : Word (q+1)), out (init a) = a

namespace Cell
variable (C : Cell) {q : ℕ} (Tr : MarkedRule q) (w v : Paths (C.raw q))

/-- The letter shown in row n. -/
def shown (n : ℕ) (x : ℤ) : Word (q+1) := C.out (w n x)

def changed (n : ℕ) (x : ℤ) : Prop := 0 < n ∧ C.shown w n x ≠ C.shown w (n-1) x

/-- Row u is the last change before row n. -/
def since (u n : ℕ) (x : ℤ) : Prop :=
  u < n ∧ (∀ k, u ≤ k → k < n → C.shown w k x = C.shown w (n-1) x) ∧
    (u = 0 ∨ C.shown w (u-1) x ≠ C.shown w u x)

/-- A good change: not too early, and by the rule from letters shown soon after the last change. -/
def fair (n : ℕ) (x : ℤ) : Prop :=
  ∃ u, C.since w u n x ∧ u + C.lo ≤ n ∧ ∃ k, u ≤ k ∧ 16*(k+1) ≤ 16*u+C.lo ∧
    Det (C.shown w n x) = Tr (C.shown w k (x-1),C.shown w k x,C.shown w k (x+1))

def stuck (n : ℕ) (x : ℤ) : Prop :=
  C.up ≤ n ∧ ∀ k, n-C.up ≤ k → k ≤ n → C.shown w k x = C.shown w n x

def wrong (n : ℕ) (x : ℤ) : Prop := (C.changed w n x ∧ ¬C.fair Tr w n x) ∨ C.stuck w n x

/-- Nothing is flagged in the first period; its errors are flagged at its end. -/
def flag (n : ℕ) (x : ℤ) : Prop :=
  (∃ a, w 0 x = C.init a) ∧ C.up ≤ n ∧ (C.wrong Tr w n x ∨ n = C.up ∧ ∃ k < C.up, C.wrong Tr w k x)

def rows : Rows ℤ (Ten.Base q) := fun n x => (C.shown w n x,decide (C.flag Tr w n x))
def mark : History ℤ (Ten.Base q) := hold (C.rows Tr w)

variable {C Tr w v}
variable {n u : ℕ} {x : ℤ}

/-! ### What the flag can see -/

theorem wrong_congr (h : ∀ k ≤ n, ∀ y, x-1 ≤ y → y ≤ x+1 → w k y = v k y) :
    C.wrong Tr w n x ↔ C.wrong Tr v n x := by
  have s (k) (l : k ≤ n) (y) (a : x-1 ≤ y) (b : y ≤ x+1) : C.shown w k y = C.shown v k y := by
    rw [shown,shown,h k l y a b]
  have c (k) (l : k ≤ n) : C.shown w k x = C.shown v k x := s k l x (by omega) (by omega)
  have A : C.changed w n x ↔ C.changed v n x := by
    rw [changed,changed,c n le_rfl,c (n-1) (by omega)]
  have S (u) : C.since w u n x ↔ C.since v u n x := by
    refine and_congr_right fun l => and_congr ?_ ?_
    · refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun b => ?_
      rw [c k b.le,c (n-1) (by omega)]
    · rw [c (u-1) (by omega),c u l.le]
  have F : C.fair Tr w n x ↔ C.fair Tr v n x := by
    refine exists_congr fun u => and_congr (S u) (and_congr_right fun b =>
      exists_congr fun k => and_congr_right fun d => and_congr_right fun e => ?_)
    have l : k ≤ n := by omega
    rw [c n le_rfl,s k l (x-1) (by omega) (by omega),c k l,s k l (x+1) (by omega) (by omega)]
  have T : C.stuck w n x ↔ C.stuck v n x := by
    refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun _ => forall_congr' fun b => ?_
    rw [c k b,c n le_rfl]
  rw [wrong,wrong,A,F,T]

theorem flag_congr (h : ∀ k ≤ n, ∀ y, x-1 ≤ y → y ≤ x+1 → w k y = v k y) :
    C.flag Tr w n x ↔ C.flag Tr v n x := by
  rw [flag,flag,h 0 (Nat.zero_le _) x (by omega) (by omega),wrong_congr h]
  refine and_congr_right fun _ => and_congr_right fun l => or_congr_right (and_congr_right fun _ => ?_)
  refine exists_congr fun k => and_congr_right fun b => wrong_congr fun j z => h j (by omega)

/-! ### Clear windows -/

theorem mark_at (n : ℕ) (x : ℤ) : mark C Tr w x n = (C.shown w n x,decide (C.flag Tr w n x)) := by
  rw [mark,hold,Nat.floor_natCast]; rfl

/-- The site x carries no flag in the window of anchor a. -/
def quiet (C : Cell) (Tr : MarkedRule q) (w : Paths (C.raw q)) (x : ℤ) (a : Time) : Prop :=
  ∀ n : ℕ, Ten.active C.up a n → ¬C.flag Tr w n x

theorem quiet_of_clear {a : Time} {j : Bool} (f : Ten.clear (Ten.base q) 1 C.up (mark C Tr w) x a j)
    {y : ℤ} (p : y ∈ Ten.I 1 x j) : quiet C Tr w y a := by
  intro n t b
  refine f.good p t ?_
  change (mark C Tr w y n).2 = true
  rw [mark_at]
  exact decide_eq_true b

/-- In a quiet window no row of the last three periods is wrong. -/
theorem quiet.right {a : Time} (h : quiet C Tr w x a) (s : ∃ b, w 0 x = C.init b)
    (l : Ten.active C.up a n) (e : a ≤ n) : ¬C.wrong Tr w n x := by
  intro bad
  by_cases c : C.up ≤ n
  · exact h n l ⟨s,c,Or.inl bad⟩
  · have c' : (n:Time) < C.up := by exact_mod_cast not_le.mp c
    refine h C.up ⟨?_,?_⟩ ⟨s,le_rfl,Or.inr ⟨rfl,n,not_le.mp c,bad⟩⟩
    · exact (e.trans_lt c').trans_le le_self_add
    · exact le_add_left (le_mul_of_one_le_left zero_le (by norm_num))

theorem quiet.keep {a t : Time} (h : quiet C Tr w x a) (l : Ten.active C.up a ⌊t⌋₊) :
    mark C Tr w x t = (C.shown w ⌊t⌋₊ x,false) := by
  rw [mark,hold,rows,decide_eq_false (h _ l)]

/-! ### Switches of the marked history -/

theorem calm {s v : Time} (h : Seven.nextSwitch (mark C Tr w) x s v) (l : ⌊s⌋₊ ≤ n) (b : (n:Time) < v) :
    C.rows Tr w n x = C.rows Tr w ⌊s⌋₊ x := by
  induction n, l using Nat.le_induction with
  | base => rfl
  | succ n l ih =>
    push_cast at b
    rw [← ih ((lt_add_one _).trans b)]
    by_contra ne
    exact (h.2.2 _ ((Nat.lt_floor_add_one s).trans_le (by gcongr)) ((Seven.grid_switch _ x n).mpr ne)).not_gt b

theorem shown_of_rows {m n : ℕ} (e : C.rows Tr w m x = C.rows Tr w n x) : C.shown w m x = C.shown w n x :=
  congrArg Prod.fst e

theorem since.unique {m u : ℕ} (a : C.since w m n x) (b : C.since w u n x) : m = u := by
  wlog l : m < u generalizing m u with H
  · rcases (not_lt.mp l).lt_or_eq with k | k
    · exact (H b a k).symm
    · exact k.symm
  · obtain ⟨u1,c,r⟩ := b
    rcases r with r | r
    · omega
    · exact absurd ((a.2.1 (u-1) (by omega) (by omega)).trans (a.2.1 u l.le u1).symm) r

/-- Two consecutive switches in a quiet window: the later one is a fair change. -/
theorem quiet.last {a u v : Time} (h : quiet C Tr w x a) (s : ∃ b, w 0 x = C.init b) (l : a ≤ u)
    (su : switch (mark C Tr w) x u) (sv : Seven.nextSwitch (mark C Tr w) x u v) (b : v ≤ a+3*C.up) :
    ∃ m n : ℕ, u = m ∧ v = n ∧ C.since w m n x ∧ C.fair Tr w n x := by
  obtain ⟨m,rfl⟩ := switches_integer (held_discrete _) su
  obtain ⟨n,rfl⟩ := switches_integer (held_discrete _) sv.2.1
  have mn : m < n := by exact_mod_cast sv.1
  have up1 : (1:Time) ≤ 2*C.up := by
    have := C.pos; have := C.ordered
    exact_mod_cast (show 1 ≤ 2*C.up by omega)
  have act (k : ℕ) (i : m ≤ k+1) (j : k ≤ n) : Ten.active C.up a k :=
    ⟨l.trans_lt (lt_of_lt_of_le (by exact_mod_cast (show m < k+2 by omega) : (m:Time) < k+2)
      (by have : (2:Time) ≤ 2*C.up := by
            have := C.pos; have := C.ordered
            exact_mod_cast (show 2 ≤ 2*C.up by omega)
          gcongr)),
      le_trans (by exact_mod_cast j) b⟩
  have same (k : ℕ) (i : m ≤ k) (j : k < n) : C.shown w k x = C.shown w m x := by
    have := shown_of_rows (calm sv (n := k) (by rwa [Nat.floor_natCast]) (by exact_mod_cast j))
    rwa [Nat.floor_natCast] at this
  have diff (k : ℕ) (i : m ≤ k+1) (j : k+1 ≤ n) (z : switch (mark C Tr w) x ((k+1:ℕ):Time)) :
      C.shown w k x ≠ C.shown w (k+1) x := by
    rw [Nat.cast_succ] at z
    have ne := (Seven.grid_switch _ x k).mp z
    intro e
    apply ne
    rw [rows,rows,decide_eq_false (h _ (act k i (by omega))),decide_eq_false (h _ (act (k+1) (by omega) j)),e]
  have sin : C.since w m n x := by
    refine ⟨mn,fun k i j => (same k i j).trans (same (n-1) (by omega) (by omega)).symm,?_⟩
    rcases m with _ | m
    · exact Or.inl rfl
    · exact Or.inr (diff m le_rfl mn.le su)
  refine ⟨m,n,rfl,rfl,sin,?_⟩
  by_contra bad
  obtain ⟨p,rfl⟩ : ∃ p, n = p+1 := ⟨n-1,by omega⟩
  exact h.right s (act _ (by omega) le_rfl) (l.trans (by exact_mod_cast mn.le))
    (Or.inl ⟨⟨by omega,(diff p (by omega) le_rfl sv.2.1).symm⟩,bad⟩)

/-- A quiet window contains no full period without a switch. -/
theorem quiet.moves {a u : Time} (h : quiet C Tr w x a) (s : ∃ b, w 0 x = C.init b) (l : a < u+1)
    (b : (n:Time) ≤ a+3*C.up) (far : ⌊u⌋₊+C.up ≤ n)
    (no : ∀ t, u < t → t ≤ n → ¬switch (mark C Tr w) x t) : False := by
  have c := C.pos; have d := C.ordered
  have same (k : ℕ) (i : ⌊u⌋₊ ≤ k) (j : k ≤ n) : C.rows Tr w k x = C.rows Tr w ⌊u⌋₊ x := by
    induction k, i using Nat.le_induction with
    | base => rfl
    | succ k i ih =>
      rw [← ih (by omega)]
      by_contra ne
      exact no (k+1) ((Nat.lt_floor_add_one u).trans_le (by gcongr)) (by exact_mod_cast j)
        ((Seven.grid_switch _ x k).mpr ne)
  have e : a ≤ n := by
    refine l.le.trans ?_
    have := (Nat.lt_floor_add_one u).le
    refine (add_le_add_left this 1).trans ?_
    exact_mod_cast (show ⌊u⌋₊+1+1 ≤ n by omega)
  refine h.right s ⟨e.trans_lt (lt_add_of_pos_right _ ?_),b⟩ e (Or.inr ⟨by omega,fun k i j => ?_⟩)
  · exact_mod_cast (show 0 < 2*C.up by omega)
  · exact shown_of_rows ((same k (by omega) j).trans (same n (by omega) le_rfl).symm)

/-! ### Reading the neighbourhood -/

def seen (w : Paths (C.raw q)) (k : ℕ) (x : ℤ) : Ten.Input (Ten.Base q) :=
  ⟨(C.shown w k x,false),fun j => (C.shown w k (Ten.shift x j 1),false),fun _ => true⟩

theorem seen_produced {m k : ℕ} (e : Det (C.shown w n x) = Tr (C.shown w k (x-1),C.shown w k x,C.shown w k (x+1)))
    (f : ¬C.flag Tr w n x) (_ : m ≤ n) :
    Ten.produced (Ten.base q) (Ten.baseTr Tr) (seen w k x) (mark C Tr w x n) := by
  refine ⟨⟨Bool.false_ne_true,fun _ => Bool.false_ne_true⟩,?_⟩
  rw [mark_at,decide_eq_false f]
  change (Det (C.shown w n x),false) = _
  rw [e]
  rfl

theorem half_floor (k : ℕ) : ⌊(k:Time)+1/2⌋₊ = k :=
  (Nat.floor_eq_iff zero_le).mpr ⟨le_self_add,add_lt_add_right (by norm_num) _⟩

theorem actual {a : Time} {k : ℕ} (h : ∀ y ∈ Ten.I 1 x true, quiet C Tr w y a) (t : Ten.active C.up a k) :
    Ten.neighborhood (Ten.base q) 1 (atTime (mark C Tr w) (k+1/2)) x = seen w k x := by
  let ξ := atTime (mark C Tr w) (k+1/2)
  have vals (y) (p : y ∈ Ten.I 1 x true) : ξ y = (C.shown w k y,false) := by
    have := (h y p).keep (t := (k:Time)+1/2) (by rwa [half_floor])
    rwa [half_floor] at this
  have center := vals _ (Ten.center_in (by decide) x _)
  have edge (j : Bool) : Ten.shift x j 1 ∈ Ten.I 1 x true := by
    rw [Ten.in_I]
    cases j <;> simp [Ten.shift] <;> omega
  have ports (j : Bool) : Ten.port (Ten.base q) 1 ξ x j = ((C.shown w k (Ten.shift x j 1),false),true) := by
    have a : (Ten.base q).present (ξ x) := by rw [center]; exact Bool.false_ne_true
    have b : (Ten.base q).present (ξ (Ten.shift x j 1)) := by rw [vals _ (edge j)]; exact Bool.false_ne_true
    rw [Ten.unit_port _ a b trivial,vals _ (edge j)]
  change Ten.neighborhood (Ten.base q) 1 ξ x = _
  simp only [Ten.neighborhood,center,ports,seen]

/-- The three letters used by a fair change were shown at one real moment. -/
theorem quiet.reads {a : Time} {m : ℕ} (h : ∀ y ∈ Ten.I 1 x true, quiet C Tr w y a) (l : a ≤ m)
    (b : (n:Time) ≤ a+3*C.up) (s : C.since w m n x) (f : C.fair Tr w n x) :
    ∃ v : Time, m < v ∧ v ≤ m+(C.lo:Time)/16 ∧ m+C.lo ≤ n ∧
      Ten.produced (Ten.base q) (Ten.baseTr Tr) (Ten.neighborhood (Ten.base q) 1 (atTime (mark C Tr w) v) x)
        (mark C Tr w x n) := by
  obtain ⟨u,su,late,k,uk,kl,e⟩ := f
  obtain rfl := s.unique su
  have c := C.pos; have d := C.ordered
  have z : (0:Time) < 2*C.up := by exact_mod_cast (show 0 < 2*C.up by omega)
  have ak : a ≤ k := l.trans (by exact_mod_cast uk)
  have kn : k ≤ n := by omega
  have hk : Ten.active C.up a k := ⟨ak.trans_lt (lt_add_of_pos_right _ z),le_trans (by exact_mod_cast kn) b⟩
  have hn : Ten.active C.up a n :=
    ⟨(ak.trans (by exact_mod_cast kn : (k:Time) ≤ n)).trans_lt (lt_add_of_pos_right _ z),b⟩
  refine ⟨k+1/2,?_,?_,late,?_⟩
  · exact lt_of_le_of_lt (by exact_mod_cast uk) (lt_add_of_pos_right _ (by norm_num))
  · apply NNReal.coe_le_coe.mp
    push_cast
    have : (16*(k+1) : ℝ) ≤ 16*m+C.lo := by exact_mod_cast kl
    linarith
  · rw [actual h hk]
    exact seen_produced (m := m) e (h x (Ten.center_in (by decide) x _) n hn) (by omega)

theorem quiet.present {a t : Time} (h : quiet C Tr w x a) (l : Ten.active C.up a ⌊t⌋₊) :
    (Ten.base q).present (mark C Tr w x t) := by
  rw [h.keep l]; exact Bool.false_ne_true

end Cell
end
end Cont32
