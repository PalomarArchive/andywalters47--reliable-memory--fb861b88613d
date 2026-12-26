module

public import Ports.Verdict

/-! CLAUDE_1, 23 December 2026. §§8.6, 17, 19.4. The closing decision on a row of cells that read at their own dates, with
one strike of arbitrary place and date. Cells that are never damaged all take the same decision, and it is a refusal if any
of them holds a mismatch. Of damaged cells only this is used: before the strike and after repair they obey the rule and
their ages fit their neighbours'. What they do in between and what they hold afterwards is arbitrary. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Verdict
open Gacs.Paper.Uniform.Live
open scoped Classical
noncomputable section

/-- Start of band `k`. Bands last `10q` ages, `12q` apart. Band 7 is the decision. -/
def gate (q A k : ℕ) := A + k*(12*q)

theorem gate_step (q A k : ℕ) : gate q A (k+1) = gate q A k + 12*q := by unfold gate; ring
theorem gate_mono (q A : ℕ) {k l : ℕ} (h : k ≤ l) : gate q A k ≤ gate q A l :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem gate_next (q A : ℕ) {k l : ℕ} (h : k < l) : gate q A k + 12*q ≤ gate q A l :=
  (gate_step q A k).symm.le.trans (gate_mono q A h)
theorem gate_zero (q A : ℕ) : gate q A 0 = A := by unfold gate; ring

def lit (m : Memory) : Prop := m.narrow 16 = true ∨ m.narrow 17 = true

/-- What a cell feeds into band `k`: its mismatch bit in bands 0 and 1, then the kept bit of the one speaking cell. -/
def source (sp : Fin 5 → ℕ) (i k : ℕ) (m : Memory) : Prop :=
  if h : 2 ≤ k ∧ k < 7 then i = sp ⟨k-2,by omega⟩ ∧ m.narrow 10 = true else m.narrow 18 = true

def inside (q i : ℕ) (d : Bool) : Prop := if d then i+1 < q else 0 < i
def beside (i : ℕ) (d : Bool) : ℕ := if d then i+1 else i-1

/-- One call of cell `i` at age `a`, as far as the decision is concerned. Slots 10–15 are free between the last comparison
of a group and the first of the next, so no new memory is needed. -/
structure Obeys (q A : ℕ) (sp : Fin 5 → ℕ) (i a : ℕ) (old new : Memory) (side : Bool → Memory) : Prop where
  mark : new.narrow 18 = old.narrow 18
  wave : ∀ (d : Bool) (k : ℕ), k < 7 → gate q A k ≤ a → a ≤ gate q A k+10*q →
    (new.narrow (16+d.toNat) = true ↔ source sp i k old ∨ (inside q i d ∧ (side d).narrow (16+d.toNat) = true))
  keep : new.narrow 10 = true ↔ if a = gate q A 0+6*q then lit old else
    if a = gate q A 1+6*q then old.narrow 10 = true ∨ lit old else old.narrow 10 = true
  echo : ∀ k : Fin 5, new.narrow (11+k) = true ↔
    if a = gate q A (k+2)+6*q then lit old else old.narrow (11+k) = true
  shut : new.latch.receiving = true ↔ old.latch.receiving = true ∧
    (a = gate q A 7 → major fun k => old.narrow (11+k) = true)

/-- The history of one cell on a set of dates is a chain of calls. The first call may have read before those dates. -/
structure Strand {τ : Type} [LinearOrder τ] (I : Set τ) (age : τ → ℕ) (mem : τ → Memory) (call : τ → τ → Prop) : Prop where
  mono : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → age s ≤ age t
  induct : ∀ (P : ℕ → Memory → Prop) (s t : τ), s ∈ I → t ∈ I → s ≤ t → P (age s) (mem s) →
    (∀ u v, (u ∈ I ∨ ∀ r ∈ I, age u ≤ age r) → v ∈ I → call u v → age u ≤ age v → age v ≤ age u+1 →
      P (age u) (mem u) → P (age v) (mem v)) → P (age t) (mem t)

/-- A row struck once, from date `b` until repair at date `c`. Near those dates all ages lie in `[a,a+w]`. The view of a
neighbour is only known to be right on undamaged dates. If the row is not repaired by `hi`, then `c` lies after `hi`. -/
structure Struck (τ : Type) [LinearOrder τ] (q A : ℕ) where
  age : ℕ → τ → ℕ
  mem : ℕ → τ → Memory
  sp : Fin 5 → ℕ
  D : ℕ → Prop
  lo : τ
  b : τ
  c : τ
  hi : τ
  a : ℕ
  w : ℕ
  pos : 0 < q
  small : w < 2*q
  order : lo ≤ c ∧ lo ≤ hi
  site : ∀ k, sp k < q
  alone : ∀ k l, D (sp k) → D (sp l) → k = l
  call : ℕ → τ → τ → Prop
  own : ∀ i < q, ¬D i → Strand (Set.Icc lo hi) (age i) (mem i) (call i)
  first : ∀ i < q, Strand (Set.Ico lo b ∩ Set.Icc lo hi) (age i) (mem i) (call i)
  last : ∀ i < q, Strand (Set.Icc c hi) (age i) (mem i) (call i)
  view : ℕ → Bool → τ → Memory
  sees : ∀ i < q, ∀ d, inside q i d → ∀ u ∈ Set.Icc lo hi, u < b ∨ c ≤ u → view i d u = mem (beside i d) u
  law : ∀ i u v, call i u v → A ≤ age i u → age i u ≤ gate q A 7 →
    Obeys q A sp i (age i u) (mem i u) (mem i v) (fun d => view i d u)
  near : ∀ i, i+1 < q → ∀ t ∈ Set.Icc lo hi, t < b ∨ c ≤ t → age i t ≤ age (i+1) t+1 ∧ age (i+1) t ≤ age i t+1
  opens : ∀ i < q, age i lo < A
  before : ∀ i < q, ∀ t ∈ Set.Icc lo hi, t < b → age i t ≤ a+w
  during : ∀ i < q, ¬D i → ∀ t ∈ Set.Icc lo hi, (b ≤ t → a ≤ age i t) ∧ (t < c → age i t ≤ a+w)
  after : ∀ i < q, ∀ t ∈ Set.Icc c hi, a ≤ age i t
  heal : ∀ i < q, c ≤ hi → age i c ≤ a+w

namespace Strand
variable {τ : Type} [LinearOrder τ] {I : Set τ} {age : τ → ℕ} {mem : τ → Memory} {call : τ → τ → Prop}

/-- A bit that no call on `[lo,hi]` changes. -/
theorem hold (r : Strand I age mem call) {f : Memory → Prop} {lo hi : ℕ}
    (law : ∀ u v, call u v → lo ≤ age u → age u ≤ hi → (f (mem v) ↔ f (mem u)))
    {s t : τ} (hs : s ∈ I) (ht : t ∈ I) (ls : lo ≤ age s) (us : age s ≤ hi) (lt : lo ≤ age t) (ut : age t ≤ hi) :
    f (mem s) ↔ f (mem t) := by
  have go : ∀ s t, s ∈ I → t ∈ I → s ≤ t → lo ≤ age s → age t ≤ hi → (f (mem t) ↔ f (mem s)) := by
    intro s t hs ht st l u
    refine (r.induct (fun k x => lo ≤ k ∧ (k ≤ hi → (f x ↔ f (mem s)))) s t hs ht st ⟨l,fun _ => Iff.rfl⟩ ?_).2 u
    rintro u v _ _ c m _ ⟨low,same⟩
    exact ⟨low.trans m,fun top => (law u v c low (m.trans top)).trans (same (m.trans top))⟩
  rcases le_total s t with h|h
  · exact (go s t hs ht h ls ut).symm
  exact go t s ht hs h lt us

/-- A bit written at age `n` and kept until age `hi`. -/
theorem wrote (r : Strand I age mem call) {f : Memory → Prop} {n hi : ℕ} {G : Prop}
    (put : ∀ u v, u ∈ I → call u v → age u = n → (f (mem v) ↔ G))
    (law : ∀ u v, call u v → n < age u → age u ≤ hi → (f (mem v) ↔ f (mem u)))
    {s t : τ} (hs : s ∈ I) (ht : t ∈ I) (st : s ≤ t) (ls : age s < n) (lt : n < age t) (ut : age t ≤ hi) :
    f (mem t) ↔ G := by
  refine r.induct (fun k x => n < k → k ≤ hi → (f x ↔ G)) s t hs ht st (fun h => by omega) ?_ lt ut
  intro u v hu hv c m up ih low top
  rcases Nat.lt_or_ge n (age u) with h|h
  · exact (law u v c h (m.trans top)).trans (ih h (m.trans top))
  exact put u v (hu.resolve_right fun early => by have := early s hs; omega) c (by omega)

end Strand

namespace Struck
variable {τ : Type} [LinearOrder τ] {q A : ℕ} (r : Struck τ q A)

/-- The two undamaged stretches of time. -/
def phase (b : Bool) : Set τ := if b then Set.Icc r.c r.hi else Set.Ico r.lo r.b ∩ Set.Icc r.lo r.hi

/-- The dates on which cell `i` is known to obey the rule. -/
def dom (b : Bool) (i : ℕ) : Set τ := if r.D i then r.phase b else Set.Icc r.lo r.hi

theorem phase_whole {b : Bool} {t : τ} (h : t ∈ r.phase b) : t ∈ Set.Icc r.lo r.hi := by
  cases b
  · exact h.2
  exact ⟨r.order.1.trans h.1,h.2⟩

theorem phase_dom {b : Bool} {t : τ} (i : ℕ) (h : t ∈ r.phase b) : t ∈ r.dom b i := by
  unfold dom
  split
  · exact h
  exact r.phase_whole h

theorem dom_whole {b : Bool} {t : τ} {i : ℕ} (h : t ∈ r.dom b i) : t ∈ Set.Icc r.lo r.hi := by
  unfold dom at h
  split at h
  · exact r.phase_whole h
  exact h

theorem phased (b : Bool) {i : ℕ} (on : i < q) : Strand (r.phase b) (r.age i) (r.mem i) (r.call i) := by
  cases b
  · exact r.first i on
  exact r.last i on

theorem strand (b : Bool) {i : ℕ} (on : i < q) : Strand (r.dom b i) (r.age i) (r.mem i) (r.call i) := by
  unfold dom
  split
  · exact r.phased b on
  exact r.own i on ‹_›

/-- The value of a kept bit, if the cell is ever seen in the given ages. -/
def seen (f : Memory → Prop) (lo hi : ℕ) (b : Bool) (i : ℕ) : Prop :=
  ∃ t ∈ r.dom b i, lo ≤ r.age i t ∧ r.age i t ≤ hi ∧ f (r.mem i t)

theorem seen_iff {f : Memory → Prop} {lo hi : ℕ} {b : Bool} {i : ℕ} (on : i < q)
    (law : ∀ u v, r.call i u v → lo ≤ r.age i u → r.age i u ≤ hi → (f (r.mem i v) ↔ f (r.mem i u)))
    {t : τ} (ht : t ∈ r.dom b i) (l : lo ≤ r.age i t) (u : r.age i t ≤ hi) :
    f (r.mem i t) ↔ r.seen f lo hi b i := by
  refine ⟨fun h => ⟨t,ht,l,u,h⟩,?_⟩
  rintro ⟨s,hs,ls,us,h⟩
  exact ((r.strand b on).hold law hs ht ls us l u).mp h

theorem seen_same {f : Memory → Prop} {lo hi : ℕ} {i : ℕ} (ok : ¬r.D i) : r.seen f lo hi false i ↔ r.seen f lo hi true i := by
  unfold seen dom
  rw [ite_eq_right_iff.mpr (fun h => absurd h ok),ite_eq_right_iff.mpr (fun h => absurd h ok)]

def ix (d : Bool) (n : ℕ) := if d then q-1-n else n

/-- **One band with all cells at work.** Whatever the lanes held before, in the middle of the band every cell knows
whether some cell feeds it. -/
theorem band (b : Bool) {k : ℕ} (seven : k < 7) {s : τ} (hs : s ∈ r.phase b) (least : ∀ t ∈ r.phase b, s ≤ t)
    (start : ∀ i < q, r.age i s < gate q A k) {src : ℕ → Prop}
    (feeds : ∀ i < q, ∀ t ∈ r.phase b, gate q A k ≤ r.age i t → r.age i t ≤ gate q A k+10*q →
      (source r.sp i k (r.mem i t) ↔ src i))
    {i : ℕ} (on : i < q) {t : τ} (ht : t ∈ r.phase b)
    (low : gate q A k+2*q+1 ≤ r.age i t) (high : r.age i t+q ≤ gate q A k+10*q) :
    lit (r.mem i t) ↔ ∃ y < q, src y := by
  have floor : A ≤ gate q A k := (gate_zero q A).symm.le.trans (gate_mono q A (Nat.zero_le k))
  have roof : gate q A k+12*q ≤ gate q A 7 := gate_next q A seven
  have valid (d : Bool) (n : ℕ) (hn : n < q) : ix (q:=q) d n < q := by
    unfold ix; split <;> omega
  have level (t : τ) (ht : t ∈ r.phase b) (i : ℕ) (hi : i+1 < q) :
      r.age i t ≤ r.age (i+1) t+1 ∧ r.age (i+1) t ≤ r.age i t+1 := by
    refine r.near i hi t (r.phase_whole ht) ?_
    cases b
    · exact .inl ht.1.2
    exact .inr ht.1
  have lane (d : Bool) (n : ℕ) (hn : n < q) : ∀ t ∈ r.phase b, gate q A k+2*n+1 ≤ r.age (ix (q:=q) d n) t →
      r.age (ix (q:=q) d n) t+n ≤ gate q A k+10*q →
      ((r.mem (ix (q:=q) d n) t).narrow (16+d.toNat) = true ↔ ∃ m ≤ n, src (ix (q:=q) d m)) := by
    induction n with
    | zero =>
      intro t ht
      refine (r.phased b (valid d 0 hn)).induct (fun a x => gate q A k+2*0+1 ≤ a → a+0 ≤ gate q A k+10*q →
        (x.narrow (16+d.toNat) = true ↔ ∃ m ≤ 0, src (ix (q:=q) d m))) s t hs ht (least t ht) ?_ ?_
      · intro h; have := start _ (valid d 0 hn); omega
      intro u v hu hv c m up _ l h
      replace hu := hu.resolve_right fun early => by
        have := early s hs; have := start _ (valid d 0 hn); omega
      have ob := r.law _ u v c (by omega) (by omega)
      rw [ob.wave d k seven (by omega) (by omega),feeds _ (valid d 0 hn) u hu (by omega) (by omega)]
      have edge : ¬inside q (ix (q:=q) d 0) d := by
        unfold inside ix; cases d
        · simp
        · simp; omega
      simp [edge]
    | succ n ih =>
      intro t ht
      refine (r.phased b (valid d (n+1) hn)).induct (fun a x => gate q A k+2*(n+1)+1 ≤ a → a+(n+1) ≤ gate q A k+10*q →
        (x.narrow (16+d.toNat) = true ↔ ∃ m ≤ n+1, src (ix (q:=q) d m))) s t hs ht (least t ht) ?_ ?_
      · intro h; have := start _ (valid d (n+1) hn); omega
      intro u v hu hv c m up _ l h
      replace hu := hu.resolve_right fun early => by
        have := early s hs; have := start _ (valid d (n+1) hn); omega
      have ob := r.law _ u v c (by omega) (by omega)
      have back : beside (ix (q:=q) d (n+1)) d = ix (q:=q) d n := by
        unfold beside ix; cases d
        · simp
        · simp; omega
      have within : inside q (ix (q:=q) d (n+1)) d := by
        unfold inside ix; cases d
        · simp
        · simp; omega
      have close : r.age (ix (q:=q) d (n+1)) u ≤ r.age (ix (q:=q) d n) u+1 ∧
          r.age (ix (q:=q) d n) u ≤ r.age (ix (q:=q) d (n+1)) u+1 := by
        cases d
        · have := level u hu n hn
          exact ⟨this.2,this.1⟩
        have := level u hu (q-1-(n+1)) (by omega)
        rw [show q-1-(n+1)+1 = q-1-n by omega] at this
        exact this
      rw [ob.wave d k seven (by omega) (by omega),feeds _ (valid d (n+1) hn) u hu (by omega) (by omega)]
      rw [r.sees _ (valid d (n+1) hn) d within u (r.phase_whole hu) (by
        cases b
        · exact .inl hu.1.2
        exact .inr hu.1),back,ih (by omega) u hu (by omega) (by omega)]
      constructor
      · rintro (h|⟨_,m,hm,h⟩)
        · exact ⟨n+1,le_rfl,h⟩
        exact ⟨m,by omega,h⟩
      rintro ⟨m,hm,h⟩
      rcases eq_or_lt_of_le hm with e|e
      · subst e; exact .inl h
      exact .inr ⟨within,m,by omega,h⟩
  have fore := lane false i on t ht
  have back := lane true (q-1-i) (by omega) t ht
  have un : q-1-(q-1-i) = i := by omega
  simp only [ix,Bool.false_eq_true,↓reduceIte,un] at fore back
  unfold lit
  rw [show (16:ℕ) = 16+false.toNat from rfl,show (17:ℕ) = 16+true.toNat from rfl,
    fore (by omega) (by omega),back (by omega) (by omega)]
  constructor
  · rintro (⟨m,h,p⟩|⟨m,h,p⟩)
    · exact ⟨m,by omega,p⟩
    exact ⟨_,by omega,p⟩
  rintro ⟨m,h,p⟩
  rcases le_total m i with l|l
  · exact .inl ⟨m,l,p⟩
  refine .inr ⟨q-1-m,by omega,?_⟩
  rwa [show q-1-(q-1-m) = m by omega]

/-- The first band that ends after the strike begins. -/
theorem cutAt : ∃ k, r.a ≤ gate q A k+10*q := by
  refine ⟨r.a,?_⟩
  have : r.a*1 ≤ r.a*(12*q) := Nat.mul_le_mul_left _ (by have := r.pos; omega)
  unfold gate
  omega

def cut : ℕ := Nat.find r.cutAt

theorem cut_before {k : ℕ} (h : k < r.cut) : gate q A k+10*q < r.a := not_le.mp (Nat.find_min r.cutAt h)

theorem cut_after {k : ℕ} (h : r.cut < k) : r.a+r.w < gate q A k := by
  have e : r.a ≤ gate q A r.cut+10*q := Nat.find_spec r.cutAt
  have := gate_next q A h
  have := r.small
  omega

/-- The dates on which a band other than `cut` is performed all lie in one undamaged stretch. -/
theorem inPhase {k i : ℕ} (off : k ≠ r.cut) (on : i < q) {t : τ} (ht : t ∈ r.dom (decide (r.cut < k)) i)
    (l : gate q A k ≤ r.age i t) (u : r.age i t ≤ gate q A k+10*q) : t ∈ r.phase (decide (r.cut < k)) := by
  by_cases bad : r.D i
  · unfold dom at ht; rwa [ite_eq_left_iff.mpr (fun h => absurd bad h)] at ht
  have whole := r.dom_whole ht
  have rule := r.during i on bad t whole
  rcases lt_or_gt_of_ne off with h|h
  · rw [decide_eq_false h.not_gt]
    have := r.cut_before h
    have early : t < r.b := by
      by_contra late
      have := rule.1 (not_lt.mp late)
      omega
    exact ⟨⟨whole.1,early⟩,whole⟩
  rw [decide_eq_true h]
  have := r.cut_after h
  refine ⟨?_,whole.2⟩
  by_contra late
  have := rule.2 (not_le.mp late)
  omega

theorem phase_start {k : ℕ} (off : k ≠ r.cut) {t : τ} (ht : t ∈ r.phase (decide (r.cut < k))) :
    ∃ s ∈ r.phase (decide (r.cut < k)), (∀ t ∈ r.phase (decide (r.cut < k)), s ≤ t) ∧ ∀ i < q, r.age i s < gate q A k := by
  rcases lt_or_gt_of_ne off with h|h
  · rw [decide_eq_false h.not_gt] at ht ⊢
    refine ⟨r.lo,⟨⟨le_rfl,ht.1.1.trans_lt ht.1.2⟩,le_rfl,r.order.2⟩,fun t ht => ht.2.1,?_⟩
    intro i on
    exact (r.opens i on).trans_le ((gate_zero q A).symm.le.trans (gate_mono q A (Nat.zero_le k)))
  rw [decide_eq_true h] at ht ⊢
  have in' : r.c ≤ r.hi := ht.1.trans ht.2
  exact ⟨r.c,⟨le_rfl,in'⟩,fun t ht => ht.1,fun i on => (r.heal i on in').trans_lt (r.cut_after h)⟩

/-- The settled answer of a band that the strike does not meet. -/
theorem told {k : ℕ} (seven : k < 7) (off : k ≠ r.cut) {src : ℕ → Prop}
    (feeds : ∀ i < q, ∀ t ∈ r.phase (decide (r.cut < k)), gate q A k ≤ r.age i t → r.age i t ≤ gate q A k+10*q →
      (source r.sp i k (r.mem i t) ↔ src i))
    {i : ℕ} (on : i < q) {t : τ} (ht : t ∈ r.dom (decide (r.cut < k)) i) (now : r.age i t = gate q A k+6*q) :
    lit (r.mem i t) ↔ ∃ y < q, src y := by
  have pos := r.pos
  have ph := r.inPhase off on ht (by omega) (by omega)
  obtain ⟨s,hs,least,start⟩ := r.phase_start off ph
  exact r.band _ seven hs least start feeds on ph (by omega) (by omega)

/-- A mismatch bit of cell `i`, held through the whole decision. -/
def Marked (b : Bool) (i : ℕ) : Prop := r.seen (fun m => m.narrow 18 = true) A (gate q A 7) b i

theorem marked_iff {b : Bool} {i : ℕ} (on : i < q) {t : τ} (ht : t ∈ r.dom b i) (l : A ≤ r.age i t)
    (u : r.age i t ≤ gate q A 7) : (r.mem i t).narrow 18 = true ↔ r.Marked b i :=
  r.seen_iff (f:=fun m => m.narrow 18 = true) on (fun u v c l h => by
    rw [(r.law i u v c l h).mark]) ht l u

theorem asked {k : ℕ} (two : k < 2) (off : k ≠ r.cut) {i : ℕ} (on : i < q) {t : τ}
    (ht : t ∈ r.dom (decide (r.cut < k)) i) (now : r.age i t = gate q A k+6*q) :
    lit (r.mem i t) ↔ ∃ y < q, r.Marked (decide (r.cut < k)) y := by
  refine r.told (by omega) off ?_ on ht now
  intro y hy s hs l u
  have floor : A ≤ gate q A k := (gate_zero q A).symm.le.trans (gate_mono q A (Nat.zero_le k))
  have roof : gate q A k+12*q ≤ gate q A 7 := gate_next q A (by omega)
  unfold source
  rw [dite_eq_right (by omega)]
  exact r.marked_iff hy (r.phase_dom y hs) (by omega) (by omega)

/-- The dates after the second question and up to the decision. -/
def reach (b : Bool) (i : ℕ) : Prop := ∃ t ∈ r.dom b i, gate q A 1+6*q+1 ≤ r.age i t ∧ r.age i t ≤ gate q A 7

/-- The kept answer. For a cell never seen in that period the value does not matter. -/
def Kept (b : Bool) (i : ℕ) : Prop :=
  if r.reach b i then r.seen (fun m => m.narrow 10 = true) (gate q A 1+6*q+1) (gate q A 7) b i
  else (1 < r.cut → ∃ y < q, r.Marked false y)

omit [LinearOrder τ] in
theorem snaps : gate q A 0 = A ∧ gate q A 1 = A+12*q ∧ gate q A 1+12*q ≤ gate q A 2 ∧ gate q A 2+60*q = gate q A 7 := by
  unfold gate; omega

theorem kept_iff {b : Bool} {i : ℕ} (on : i < q) {t : τ} (ht : t ∈ r.dom b i) (l : gate q A 1+6*q+1 ≤ r.age i t)
    (u : r.age i t ≤ gate q A 7) : (r.mem i t).narrow 10 = true ↔ r.Kept b i := by
  unfold Kept
  rw [ite_eq_left_iff.mpr (fun h => absurd ⟨t,ht,l,u⟩ h)]
  refine r.seen_iff (f:=fun m => m.narrow 10 = true) on ?_ ht l u
  intro u v c l h
  have ⟨z,o,_,_⟩ := snaps (q:=q) (A:=A)
  rw [(r.law i u v c (by omega) h).keep,ite_eq_right_iff.mpr (by omega),ite_eq_right_iff.mpr (by omega)]

theorem dom_start {b : Bool} {i : ℕ} {t : τ} (off : b = false) (ht : t ∈ r.dom b i) : r.lo ∈ r.dom b i := by
  subst off
  unfold dom at ht ⊢
  split at ht
  · rw [ite_eq_left_iff.mpr (fun h => absurd ‹_› h)]
    exact ⟨⟨le_rfl,ht.1.1.trans_lt ht.1.2⟩,le_rfl,r.order.2⟩
  rw [ite_eq_right_iff.mpr (fun h => absurd h ‹_›)]
  exact ⟨le_rfl,r.order.2⟩

/-- If the strike comes after both questions, every cell has kept the same answer. -/
theorem kept_early (late : 1 < r.cut) {i : ℕ} (on : i < q) : r.Kept false i ↔ ∃ y < q, r.Marked false y := by
  by_cases go : r.reach false i
  swap
  · unfold Kept; rw [ite_eq_right_iff.mpr (fun h => absurd h go)]
    exact ⟨fun h => h late,fun h _ => h⟩
  obtain ⟨t,ht,l,u⟩ := go
  have pos := r.pos
  have ⟨z,o,_,_⟩ := snaps (q:=q) (A:=A)
  have b0 : decide (r.cut < 0) = false := decide_eq_false (by omega)
  have b1 : decide (r.cut < 1) = false := decide_eq_false (by omega)
  have zero {t : τ} (ht : t ∈ r.dom false i) (now : r.age i t = gate q A 0+6*q) :
      lit (r.mem i t) ↔ ∃ y < q, r.Marked false y := by
    have h := r.asked (k:=0) (t:=t) (by omega) (by omega) on
    rw [b0] at h
    exact h ht now
  have one {t : τ} (ht : t ∈ r.dom false i) (now : r.age i t = gate q A 1+6*q) :
      lit (r.mem i t) ↔ ∃ y < q, r.Marked false y := by
    have h := r.asked (k:=1) (t:=t) (by omega) (by omega) on
    rw [b1] at h
    exact h ht now
  have base := r.dom_start rfl ht
  have low := r.opens i on
  rw [← r.kept_iff on ht l u]
  refine (r.strand false on).induct (fun a x => gate q A 0+6*q < a → a ≤ gate q A 7 →
    (x.narrow 10 = true ↔ ∃ y < q, r.Marked false y)) _ t base ht (r.dom_whole ht).1 (fun h => by omega) ?_ (by omega) u
  intro u v hu hv c m up ih l h
  replace hu := hu.resolve_right fun early => by have := early _ base; omega
  rw [(r.law i u v c (by omega) (by omega)).keep]
  by_cases first : r.age i u = gate q A 0+6*q
  · rw [ite_eq_left_iff.mpr (fun h => absurd first h),zero hu first]
  rw [ite_eq_right_iff.mpr (fun h => absurd h first)]
  by_cases second : r.age i u = gate q A 1+6*q
  · rw [ite_eq_left_iff.mpr (fun h => absurd second h),one hu second,ih (by omega) (by omega),or_self]
  rw [ite_eq_right_iff.mpr (fun h => absurd h second)]
  exact ih (by omega) (by omega)

/-- If the strike comes earlier, one of the two questions was whole, so a standing mismatch is still kept everywhere. -/
theorem kept_late (soon : r.cut ≤ 1) {i y : ℕ} (on : i < q) (ok : ¬r.D i) (hy : y < q) (clean : ¬r.D y)
    (bad : r.Marked true y) : r.Kept true i := by
  by_cases go : r.reach true i
  swap
  · unfold Kept; rw [ite_eq_right_iff.mpr (fun h => absurd h go)]
    exact fun h => absurd h (by omega)
  obtain ⟨t,ht,l,u⟩ := go
  have pos := r.pos
  have ⟨z,o,_,_⟩ := snaps (q:=q) (A:=A)
  have low := r.opens i on
  have same (b : Bool) : r.dom b i = Set.Icc r.lo r.hi := by
    unfold dom; rw [ite_eq_right_iff.mpr (fun h => absurd h ok)]
  have mark (b : Bool) : ∃ y < q, r.Marked b y := by
    cases b
    · exact ⟨y,hy,(r.seen_same clean).mpr bad⟩
    exact ⟨y,hy,bad⟩
  rw [← r.kept_iff on ht l u]
  rw [same] at ht
  have base : r.lo ∈ Set.Icc r.lo r.hi := ⟨le_rfl,ht.1.trans ht.2⟩
  by_cases zero : r.cut = 0
  · refine (r.own i on ok).induct (fun a x => gate q A 1+6*q < a → a ≤ gate q A 7 → x.narrow 10 = true)
      _ t base ht ht.1 (fun h => by omega) ?_ (by omega) u
    intro u v hu hv c m up ih l h
    replace hu := hu.resolve_right fun early => by have := early _ base; omega
    rw [(r.law i u v c (by omega) (by omega)).keep,ite_eq_right_iff.mpr (by omega)]
    by_cases second : r.age i u = gate q A 1+6*q
    · rw [ite_eq_left_iff.mpr (fun h => absurd second h)]
      exact .inr ((r.asked (k:=1) (by omega) (by omega) on (by rw [same]; exact hu) second).mpr (mark _))
    rw [ite_eq_right_iff.mpr (fun h => absurd h second)]
    exact ih (by omega) (by omega)
  refine (r.own i on ok).induct (fun a x => gate q A 0+6*q < a → a ≤ gate q A 7 → x.narrow 10 = true)
    _ t base ht ht.1 (fun h => by omega) ?_ (by omega) u
  intro u v hu hv c m up ih l h
  replace hu := hu.resolve_right fun early => by have := early _ base; omega
  rw [(r.law i u v c (by omega) (by omega)).keep]
  by_cases first : r.age i u = gate q A 0+6*q
  · rw [ite_eq_left_iff.mpr (fun h => absurd first h)]
    exact (r.asked (k:=0) (by omega) (by omega) on (by rw [same]; exact hu) first).mpr (mark _)
  rw [ite_eq_right_iff.mpr (fun h => absurd h first)]
  have old := ih (by omega) (by omega)
  split
  · exact .inl old
  exact old

/-- What cell `i` has stored of echo `k`. For a cell that never gets that far the value does not matter. -/
def Echo (k : Fin 5) (i : ℕ) : Prop :=
  if ∃ t ∈ Set.Icc r.lo r.hi, gate q A (k+2)+6*q+1 ≤ r.age i t ∧ r.age i t ≤ gate q A 7
  then r.seen (fun m => m.narrow (11+k) = true) (gate q A (k+2)+6*q+1) (gate q A 7) true i
  else r.Kept (decide (r.cut < (k:ℕ)+2)) (r.sp k)

theorem echo_iff (k : Fin 5) {i : ℕ} (on : i < q) (ok : ¬r.D i) {t : τ} (ht : t ∈ Set.Icc r.lo r.hi)
    (l : gate q A (k+2)+6*q+1 ≤ r.age i t) (u : r.age i t ≤ gate q A 7) :
    (r.mem i t).narrow (11+k) = true ↔ r.Echo k i := by
  unfold Echo
  rw [ite_eq_left_iff.mpr (fun h => absurd ⟨t,ht,l,u⟩ h)]
  have floor : A ≤ gate q A (k+2) := (gate_zero q A).symm.le.trans (gate_mono q A (Nat.zero_le _))
  refine r.seen_iff (f:=fun m => m.narrow (11+k) = true) on ?_ ?_ l u
  · intro u v c l h
    rw [(r.law i u v c (by omega) h).echo k,ite_eq_right_iff.mpr (by omega)]
  unfold dom; rw [ite_eq_right_iff.mpr (fun h => absurd h ok)]
  exact ht

/-- An echo that the strike does not meet repeats the speaker's kept answer at every surviving cell. -/
theorem echoed (k : Fin 5) (off : (k:ℕ)+2 ≠ r.cut) {i : ℕ} (on : i < q) (ok : ¬r.D i) :
    r.Echo k i ↔ r.Kept (decide (r.cut < (k:ℕ)+2)) (r.sp k) := by
  by_cases go : ∃ t ∈ Set.Icc r.lo r.hi, gate q A (k+2)+6*q+1 ≤ r.age i t ∧ r.age i t ≤ gate q A 7
  swap
  · unfold Echo; rw [ite_eq_right_iff.mpr (fun h => absurd h go)]
  obtain ⟨t,ht,l,u⟩ := go
  have pos := r.pos
  have low := r.opens i on
  have floor : gate q A 1+12*q ≤ gate q A (k+2) := gate_next q A (by omega)
  have roof : gate q A (k+2)+12*q ≤ gate q A 7 := gate_next q A (by have := k.isLt; omega)
  have ⟨z,o,_,_⟩ := snaps (q:=q) (A:=A)
  rw [← r.echo_iff k on ok ht l u]
  refine (r.own i on ok).wrote (f:=fun m => m.narrow (11+k) = true) (n:=gate q A (k+2)+6*q) (hi:=gate q A 7) ?_ ?_
    ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1 (by omega) (by omega) u
  · intro u v hu c now
    rw [(r.law i u v c (by omega) (by omega)).echo k,ite_eq_left_iff.mpr (fun h => absurd now h)]
    have here : u ∈ r.dom (decide (r.cut < (k:ℕ)+2)) i := by
      unfold dom; rw [ite_eq_right_iff.mpr (fun h => absurd h ok)]; exact hu
    rw [r.told (k:=(k:ℕ)+2) (by have := k.isLt; omega) off
      (src:=fun y => y = r.sp k ∧ r.Kept (decide (r.cut < (k:ℕ)+2)) y) ?_ on here now]
    · exact ⟨fun ⟨_,_,e,h⟩ => e ▸ h,fun h => ⟨_,r.site k,rfl,h⟩⟩
    intro y hy s hs l u
    unfold source
    have idx : (⟨(k:ℕ)+2-2,by omega⟩ : Fin 5) = k := Fin.ext (by simp)
    rw [dite_eq_left (show 2 ≤ (k:ℕ)+2 ∧ (k:ℕ)+2 < 7 by have := k.isLt; omega),idx,
      r.kept_iff hy (r.phase_dom y hs) (by omega) (by omega)]
  intro u v c l h
  rw [(r.law i u v c (by omega) h).echo k,ite_eq_right_iff.mpr (by omega)]

/-- The five kept answers and echoes form a history as in `Trace`. -/
def trace : Trace (Fin q) where
  struck i := r.D i
  cut := r.cut
  marked b i := r.Marked b i
  kept b i := r.Kept b i
  echo k i := r.Echo k i
  speaker k := ⟨r.sp k,r.site k⟩
  alone := r.alone
  mark i ok := r.seen_same ok
  keep i ok := by
    have same : r.dom false i = r.dom true i := by
      unfold dom; rw [ite_eq_right_iff.mpr (fun h => absurd h ok),ite_eq_right_iff.mpr (fun h => absurd h ok)]
    unfold Kept reach
    rw [r.seen_same ok,same]
  early late i := (r.kept_early late i.isLt).trans
    ⟨fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩,fun ⟨y,h⟩ => ⟨y,y.isLt,h⟩⟩
  late soon i ok y clean bad := r.kept_late soon i.isLt ok y.isLt clean bad
  told k off i ok := r.echoed k off i.isLt ok

/-- **One decision on a struck row.** There is one answer `no`. Every surviving cell that makes the decision call stays
open afterwards exactly if it was open and the answer is `no`. If any surviving cell holds a mismatch, the answer is `no`. -/
theorem one_decision : ∃ no : Prop,
    (∀ i < q, ¬r.D i → ∀ u ∈ Set.Icc r.lo r.hi, ∀ v, r.call i u v → r.age i u = gate q A 7 →
      ((r.mem i v).latch.receiving = true ↔ (r.mem i u).latch.receiving = true ∧ no)) ∧
    ((∃ y < q, ¬r.D y ∧ ∃ t ∈ Set.Icc r.lo r.hi, A ≤ r.age y t ∧ r.age y t ≤ gate q A 7 ∧
      (r.mem y t).narrow 18 = true) → no) := by
  obtain ⟨no,all,veto⟩ := r.trace.together
  have pos := r.pos
  have ⟨z,o,_,_⟩ := snaps (q:=q) (A:=A)
  refine ⟨no,?_,?_⟩
  · intro i on ok u hu v c now
    rw [(r.law i u v c (by omega) now.le).shut,← all ⟨i,on⟩ ok]
    have stored : (fun k : Fin 5 => (r.mem i u).narrow (11+k) = true) = fun k => r.trace.echo k ⟨i,on⟩ := by
      funext k
      have roof : gate q A (k+2)+12*q ≤ gate q A 7 := gate_next q A (by have := k.isLt; omega)
      exact propext (r.echo_iff k on ok hu (by omega) (by omega))
    rw [stored]
    exact and_congr_right fun _ => ⟨fun h => h now,fun h _ => h⟩
  rintro ⟨y,hy,ok,t,ht,l,u,h⟩
  refine veto ⟨⟨y,hy⟩,ok,(r.marked_iff hy ?_ l u).mp h⟩
  unfold dom; rw [ite_eq_right_iff.mpr (fun h => absurd h ok)]
  exact ht

/-- **The exact decision when the strike does not fall in the voting ages.** -/
theorem exact_decision (whole : gate q A 7 < r.a) {i : ℕ} (on : i < q) (ok : ¬r.D i) {u v : τ}
    (hu : u ∈ Set.Icc r.lo r.hi) (c : r.call i u v) (now : r.age i u = gate q A 7) :
    (r.mem i v).latch.receiving = true ↔ (r.mem i u).latch.receiving = true ∧ ∃ y < q, r.Marked false y := by
  have pos := r.pos
  have ⟨z,o,_,_⟩ := snaps (q:=q) (A:=A)
  have far : 6 < r.cut := by
    by_contra h
    have e : r.a ≤ gate q A r.cut+10*q := Nat.find_spec r.cutAt
    have := gate_next q A (show r.cut < 7 by omega)
    omega
  have stored : (fun k : Fin 5 => (r.mem i u).narrow (11+k) = true) = fun k => r.trace.echo k ⟨i,on⟩ := by
    funext k
    have roof : gate q A (k+2)+12*q ≤ gate q A 7 := gate_next q A (by have := k.isLt; omega)
    exact propext (r.echo_iff k on ok hu (by omega) (by omega))
  rw [(r.law i u v c (by omega) now.le).shut,stored,r.trace.exactly far (x:=⟨i,on⟩) ok]
  exact and_congr_right fun _ => ⟨fun h => let ⟨y,m⟩ := h now; ⟨y,y.isLt,m⟩,fun ⟨y,hy,m⟩ _ => ⟨⟨y,hy⟩,m⟩⟩

/-- A mismatch seen at cell `y` in an undamaged stretch of time. -/
def Noted (b : Bool) (y : ℕ) : Prop :=
  ∃ t ∈ r.phase b, A ≤ r.age y t ∧ r.age y t ≤ gate q A 7 ∧ (r.mem y t).narrow 18 = true

/-- **The exact decision of any vote that lies in one undamaged stretch**, for all cells of the row. -/
theorem exact_phase (b : Bool) {s : τ} (hs : s ∈ r.phase b) (least : ∀ t ∈ r.phase b, s ≤ t)
    (start : ∀ i < q, r.age i s < A) {i : ℕ} (on : i < q) {u v : τ} (hu : u ∈ r.phase b) (c : r.call i u v)
    (now : r.age i u = gate q A 7) :
    (r.mem i v).latch.receiving = true ↔ (r.mem i u).latch.receiving = true ∧ ∃ y < q, r.Noted b y := by
  have pos := r.pos
  have ⟨z,o,p,e⟩ := snaps (q:=q) (A:=A)
  have begins (k : ℕ) : A ≤ gate q A k := (gate_zero q A).symm.le.trans (gate_mono q A (Nat.zero_le k))
  have mark {y : ℕ} (hy : y < q) {t : τ} (ht : t ∈ r.phase b) (l : A ≤ r.age y t) (h : r.age y t ≤ gate q A 7) :
      (r.mem y t).narrow 18 = true ↔ r.Noted b y := by
    refine ⟨fun m => ⟨t,ht,l,h,m⟩,?_⟩
    rintro ⟨w,hw,lw,uw,m⟩
    exact ((r.phased b hy).hold (f:=fun m => m.narrow 18 = true) (lo:=A) (hi:=gate q A 7)
      (fun u v c l h => by rw [(r.law y u v c l h).mark]) hw ht lw uw l h).mp m
  have ask {k : ℕ} (two : k < 2) {y : ℕ} (hy : y < q) {t : τ} (ht : t ∈ r.phase b) (at6 : r.age y t = gate q A k+6*q) :
      lit (r.mem y t) ↔ ∃ y < q, r.Noted b y := by
    have roof : gate q A k+12*q ≤ gate q A 7 := gate_next q A (by omega)
    have := begins k
    refine r.band b (by omega) hs least (fun i on => (start i on).trans_le (begins k)) ?_ hy ht (by omega) (by omega)
    intro x hx w hw l h
    unfold source
    rw [dite_eq_right (by omega)]
    exact mark hx hw (by omega) (by omega)
  have kept {y : ℕ} (hy : y < q) {t : τ} (ht : t ∈ r.phase b) (l : gate q A 1+6*q < r.age y t)
      (h : r.age y t ≤ gate q A 7) : (r.mem y t).narrow 10 = true ↔ ∃ y < q, r.Noted b y := by
    have low := start y hy
    refine (r.phased b hy).induct (fun a x => gate q A 0+6*q < a → a ≤ gate q A 7 →
      (x.narrow 10 = true ↔ ∃ y < q, r.Noted b y)) s t hs ht (least t ht) (fun h => by omega) ?_ (by omega) h
    intro u v hu hv c m up ih l h
    replace hu := hu.resolve_right fun early => by have := early _ hs; omega
    rw [(r.law y u v c (by omega) (by omega)).keep]
    by_cases first : r.age y u = gate q A 0+6*q
    · rw [ite_eq_left_iff.mpr (fun h => absurd first h),ask (by omega) hy hu first]
    rw [ite_eq_right_iff.mpr (fun h => absurd h first)]
    by_cases second : r.age y u = gate q A 1+6*q
    · rw [ite_eq_left_iff.mpr (fun h => absurd second h),ask (by omega) hy hu second,ih (by omega) (by omega),or_self]
    rw [ite_eq_right_iff.mpr (fun h => absurd h second)]
    exact ih (by omega) (by omega)
  have stored (k : Fin 5) : (r.mem i u).narrow (11+k) = true ↔ ∃ y < q, r.Noted b y := by
    have floor : gate q A 1+12*q ≤ gate q A (k+2) := gate_next q A (by omega)
    have roof : gate q A (k+2)+12*q ≤ gate q A 7 := gate_next q A (by have := k.isLt; omega)
    have low := start i on
    refine (r.phased b on).wrote (f:=fun m => m.narrow (11+k) = true) (n:=gate q A (k+2)+6*q) (hi:=gate q A 7) ?_ ?_
      hs hu (least u hu) (by omega) (by omega) now.le
    · intro u v hu c now
      rw [(r.law i u v c (by omega) (by omega)).echo k,ite_eq_left_iff.mpr (fun h => absurd now h)]
      rw [r.band b (k:=(k:ℕ)+2) (by have := k.isLt; omega) hs least (fun i on => (start i on).trans_le (begins _))
        (src:=fun y => y = r.sp k ∧ ∃ y < q, r.Noted b y) ?_ on hu (by omega) (by omega)]
      · exact ⟨fun ⟨_,_,_,h⟩ => h,fun h => ⟨_,r.site k,rfl,h⟩⟩
      intro y hy w hw l h
      unfold source
      have idx : (⟨(k:ℕ)+2-2,by omega⟩ : Fin 5) = k := Fin.ext (by simp)
      rw [dite_eq_left (show 2 ≤ (k:ℕ)+2 ∧ (k:ℕ)+2 < 7 by have := k.isLt; omega),idx,kept hy hw (by omega) (by omega)]
    intro u v c l h
    rw [(r.law i u v c (by omega) h).echo k,ite_eq_right_iff.mpr (by omega)]
  rw [(r.law i u v c (by omega) now.le).shut]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun h _ => ?_⟩
  · exact (Trace.settled (a:=0) (b:=0) fun k _ _ => stored k).mp (h now)
  exact (Trace.settled (a:=0) (b:=0) fun k _ _ => stored k).mpr h

/-- **A vote that begins after repair is exact again**, repaired cells included. -/
theorem exact_after (past : r.a+r.w < A) {i : ℕ} (on : i < q) {u v : τ} (hu : u ∈ Set.Icc r.c r.hi)
    (c : r.call i u v) (now : r.age i u = gate q A 7) :
    (r.mem i v).latch.receiving = true ↔ (r.mem i u).latch.receiving = true ∧ ∃ y < q, r.Noted true y :=
  r.exact_phase true (s:=r.c) ⟨le_rfl,hu.1.trans hu.2⟩ (fun _ h => h.1) (fun i on => (r.heal i on (hu.1.trans hu.2)).trans_lt past) on hu c now

end Struck
end
end Gacs.Paper.Frontier.Verdict
#print axioms Gacs.Paper.Frontier.Verdict.Struck.one_decision
#print axioms Gacs.Paper.Frontier.Verdict.Struck.exact_decision
#print axioms Gacs.Paper.Frontier.Verdict.Struck.exact_after
