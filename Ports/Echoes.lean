module

public import Ports.FiveEcho

/-! CLAUDE_1, 24 December 2026. §§8.6, 19.4. **What an unmarked cell knows.** One cell runs the receiver's rule through the sixteen
samples of a group. If its mismatch bit is off after the last comparison, then all sixteen samples were the same, and the pair
it holds at the end is each of them. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.FiveEcho
open Twelve Gacs.Paper.Frontier.Verdict
variable {q step i a r : ℕ} (v : Ten.Input View) (tap : Tap) (raw : Memory)

/-- Outside the listening ages the pair stays. -/
theorem select_component (pos : 0 < q) (late : 4096*q ≤ a%step) (on : r < 6) :
    component (select q step i a v tap raw) r = component v.center.old r := by
  have no : (a%step == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have no' : decide (0 < a%step ∧ a%step < 4096*q) = false := decide_eq_false (by omega)
  interval_cases r <;> simp [component,select,receive,localPair,no,no',Slot.box,Slot.retrieved]

/-- The stored first sample stays from its writing until the vote. -/
theorem select_store (pos : 0 < q) (cut : a%step ≠ 4096*q ∨ a/step%16 ≠ 1)
    (vote : a/step%16 ≠ 0 ∨ a%step ≤ 4096*q+q) (on : r < 6) :
    (select q step i a v tap raw).narrow (10+r) = v.center.old.narrow (10+r) := by
  have one : (decide (0 < a/step ∧ a/step ≤ 512) && a%step == 4096*q && a/step%16 == 1) = false := by
    rcases cut with h|h
    · simp [h]
    · simp [h]
  have two : (decide (0 < a/step ∧ a/step ≤ 512) && a/step%16 == 0 &&
      decide (4096*q+q ≤ a%step ∧ (a%step-(4096*q+q))/(12*q) < 7) &&
        (a%step-(4096*q+q))%(12*q) == 6*q) = false := by
    rcases vote with h|h
    · simp [h]
    by_cases e : a%step = 4096*q+q
    · have : ¬(0 = 6*q) := by omega
      simp [e,this]
    have : ¬(4096*q+q ≤ a%step) := by omega
    simp [this]
  interval_cases r <;> simp only [select,one,two] <;> simp

/-- The first comparison stores the sample. -/
theorem select_first (cut : a%step = 4096*q) (first : a/step%16 = 1) (some' : a/step ≤ 512) (on : r < 6) :
    (select q step i a v tap raw).narrow (10+r) = component v.center.old r := by
  have pos : 0 < a/step := Nat.pos_of_ne_zero fun h => by rw [h] at first; exact absurd first (by decide)
  interval_cases r <;> simp [select,cut,first,some',pos]

/-- A later comparison marks the cell unless the sample repeats. -/
theorem select_compare (cut : a%step = 4096*q) (later : a/step%16 ≠ 1) (pos : 0 < a/step) (some' : a/step ≤ 512) :
    (select q step i a v tap raw).narrow 18 = (v.center.old.narrow 18 || differs v.center.old) := by
  simp [select,cut,later,some',pos]

theorem select_mark (cut : a%step ≠ 4096*q) : (select q step i a v tap raw).narrow 18 = v.center.old.narrow 18 := by
  simp [select,cut]

/-- The latch changes only at the decision. -/
theorem select_open (late : step ≤ a) (off : a/step%16 ≠ 0 ∨ a%step ≠ 4096*q+q+84*q) :
    (select q step i a v tap raw).latch.receiving = v.center.old.latch.receiving := by
  have l : ¬a < step := by omega
  rcases off with h|h <;> simp [select,l,h]

theorem select_shut (late : step ≤ a) (shut : v.center.old.latch.receiving = false) :
    (select q step i a v tap raw).latch.receiving = false := by
  have l : ¬a < step := by omega
  simp [select,l,shut]

theorem same_of_differs {m : Memory} (h : differs m = false) (on : r < 6) : m.narrow (10+r) = component m r := by
  unfold differs at h
  simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_false_iff,bne_eq_false_iff_eq] at h
  interval_cases r <;> tauto

section
variable {τ : Type} [LinearOrder τ] {I : Set τ} {age : τ → ℕ} {mem : τ → Memory} {call : τ → τ → Prop} {b : ℕ}

/-- Every call of the cell below age `top` follows the rule. -/
def Follows (q step i top : ℕ) (age : τ → ℕ) (mem : τ → Memory) (call : τ → τ → Prop) : Prop :=
  ∀ u v, call u v → age u < top → ∃ view tap raw, view.center.old = mem u ∧ mem v = select q step i (age u) view tap raw

theorem split {n r : ℕ} (h : r < step) : (n*step+r)/step = n ∧ (n*step+r)%step = r := by
  have pos : 0 < step := by omega
  rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.mul_add_mod,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

/-- Between a comparison and the next reset the pair stays. -/
theorem pair_stays (R : Strand I age mem call) (law : Follows q step i ((n+1)*step) age mem call) (pos : 0 < q)
    {s t : τ} (hs : s ∈ I) (ht : t ∈ I) (ls : n*step+4096*q ≤ age s) (us : age s < (n+1)*step)
    (lt : n*step+4096*q ≤ age t) (ut : age t < (n+1)*step) (on : r < 6) :
    component (mem s) r = component (mem t) r := by
  rw [Bool.eq_iff_iff]
  refine R.hold (f:=fun m => component m r = true) (lo:=n*step+4096*q) (hi:=(n+1)*step-1) ?_ hs ht ls (by omega) lt (by omega)
  intro u v c l h
  have e : (n+1)*step = n*step+step := Nat.succ_mul n step
  obtain ⟨x,eq⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans l)
  obtain ⟨_,rem⟩ := split (step:=step) (n:=n) (r:=x) (by omega)
  obtain ⟨view,tap,raw,old,new⟩ := law u v c (by omega)
  rw [new,select_component view tap raw pos (by rw [eq,rem]; omega) on,old]

/-- **All samples of a group are what an unmarked cell holds.** -/
theorem repeated (R : Strand I age mem call) (law : Follows q step i ((16*b+17)*step) age mem call) (pos : 0 < q)
    (room : 4200*q < step) (group : b < 32) {t : ℕ → τ} {s T : τ} (hs : s ∈ I) (ht : ∀ m < 16, t m ∈ I) (hT : T ∈ I)
    (before : age s < (16*b+1)*step+4096*q)
    (at' : ∀ m < 16, (16*b+m+1)*step+4096*q ≤ age (t m) ∧ age (t m) < (16*b+m+2)*step)
    (last : (16*b+16)*step+4096*q < age T ∧ age T < (16*b+17)*step)
    (clean : (mem T).narrow 18 = false) :
    ∀ m < 16, ∀ r < 6, component (mem (t m)) r = component (mem T) r := by
  have mono (x y : ℕ) (h : x ≤ y) : x*step ≤ y*step := Nat.mul_le_mul_right _ h
  have succ (n : ℕ) : (n+1)*step = n*step+step := Nat.succ_mul n step
  -- place of an age inside the group
  have place {a n : ℕ} (l : n*step ≤ a) (h : a < (n+1)*step) : a/step = n ∧ a%step+n*step = a := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le l
    have := split (step:=step) (n:=n) (r:=x) (by have := succ n; omega)
    exact ⟨this.1,by rw [this.2]; omega⟩
  have stay {n : ℕ} (h : n+1 ≤ 16*b+17) : Follows q step i ((n+1)*step) age mem call :=
    fun u v c l => law u v c (l.trans_le (mono _ _ h))
  -- the store after the first comparison
  have store : ∀ x ∈ I, (16*b+1)*step+4096*q < age x → age x ≤ (16*b+16)*step+4096*q+q → ∀ r < 6,
      ((mem x).narrow (10+r) = true ↔ component (mem (t 0)) r = true) := by
    intro x hx lx ux r on
    have sx : s ≤ x := by
      rcases le_total s x with h|h
      · exact h
      · have := R.mono x hx s hs h; omega
    refine R.wrote (f:=fun m => m.narrow (10+r) = true) (n:=(16*b+1)*step+4096*q)
      (hi:=(16*b+16)*step+4096*q+q) ?_ ?_ hs hx sx before lx ux
    · intro u v hu c eq
      have s1 := succ (16*b+1)
      have m1 := mono (16*b+1+1) (16*b+17) (by omega)
      obtain ⟨view,tap,raw,old,new⟩ := law u v c (by omega)
      obtain ⟨d,md⟩ := place (a:=age u) (n:=16*b+1) (by omega) (by omega)
      rw [new,select_first view tap raw (by omega) (by omega) (by omega) on,old]
      have z := at' 0 (by omega)
      rw [pair_stays R (stay (n:=16*b+1) (by omega)) pos hu (ht 0 (by omega)) (by omega) (by omega) z.1 z.2 on]
    · intro u v c lu hu
      have m1 : (16*b+17)*step = (16*b+16)*step+step := succ (16*b+16)
      obtain ⟨view,tap,raw,old,new⟩ := law u v c (by omega)
      rw [new,select_store view tap raw pos ?_ ?_ on,old]
      · by_contra h
        push Not at h
        have dm := Nat.div_add_mod (age u) step
        rw [Nat.mul_comm] at dm
        have low : 16*b+1 ≤ age u/step := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have high : age u/step < 16*b+17 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        have : age u/step = 16*b+1 := by omega
        rw [this] at dm; omega
      · by_contra h
        push Not at h
        have dm := Nat.div_add_mod (age u) step
        rw [Nat.mul_comm] at dm
        have low : 16*b+1 ≤ age u/step := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have high : age u/step < 16*b+17 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        have : age u/step = 16*b+16 := by omega
        rw [this] at dm; omega
  have top := mono (16*b+16) (16*b+17) (by omega)
  have s16 : (16*b+17)*step = (16*b+16)*step+step := succ (16*b+16)
  have low16 := mono (16*b+1) (16*b+16) (by omega)
  have s1 := succ (16*b+1)
  have m2 := mono (16*b+1+1) (16*b+16) (by omega)
  -- each later sample repeats the first
  have each : ∀ m < 16, ∀ r < 6, component (mem (t m)) r = component (mem (t 0)) r := by
    intro m hm r on
    rcases Nat.eq_zero_or_pos m with rfl|mp
    · rfl
    have sm := succ (16*b+m+1)
    have mm := mono (16*b+m+1) (16*b+16) (by omega)
    have m0 := mono (16*b+1+1) (16*b+m+1) (by omega)
    have sT : s ≤ T := by
      rcases le_total s T with h|h
      · exact h
      · have := R.mono T hT s hs h; omega
    have key : (16*b+m+1)*step+4096*q < age T → age T < (16*b+17)*step → (mem T).narrow 18 = false →
        component (mem (t m)) r = component (mem (t 0)) r := by
      refine R.induct (fun k x => (16*b+m+1)*step+4096*q < k → k < (16*b+17)*step → x.narrow 18 = false →
        component (mem (t m)) r = component (mem (t 0)) r) s T hs hT sT (fun h => by omega) ?_
      intro u v hu hv c le up ih low high off
      obtain ⟨view,tap,raw,old,new⟩ := law u v c (by omega)
      have dm := Nat.div_add_mod (age u) step
      rw [Nat.mul_comm] at dm
      have big : 16*b+m+1 ≤ age u/step := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have cap : age u/step < 16*b+17 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      by_cases cut : age u%step = 4096*q
      · rw [new,select_compare view tap raw cut (by omega) (by omega) (by omega),old,Bool.or_eq_false_iff] at off
        by_cases here : age u = (16*b+m+1)*step+4096*q
        · have hu' : u ∈ I := hu.resolve_right fun early => by have := early s hs; omega
          have a := at' m hm
          have one := pair_stays R (stay (n:=16*b+m+1) (by omega)) pos hu' (ht m hm) (by omega) (by omega) a.1 a.2 on
          have two := store u hu' (by omega) (by omega) r on
          rw [← one,← same_of_differs off.2 on,Bool.eq_iff_iff]
          exact two
        · refine ih ?_ (by omega) off.1
          have := mono _ _ big
          omega
      · rw [new,select_mark view tap raw cut,old] at off
        refine ih ?_ (by omega) off
        by_contra! small
        have : age u = (16*b+m+1)*step+4096*q := by omega
        have := (place (a:=age u) (n:=16*b+m+1) (by omega) (by omega)).2
        omega
    exact key (by omega) last.2 clean
  intro m hm r on
  have a : (16*b+16)*step+4096*q ≤ age (t 15) ∧ age (t 15) < (16*b+17)*step := at' 15 (by omega)
  have fin := pair_stays R (stay (n:=16*b+16) (by omega)) pos (ht 15 (by omega)) hT a.1 a.2 (by omega)
    (show age T < (16*b+17)*step by omega) on
  rw [each m hm r on,← each 15 (by omega) r on,fin]


theorem select_mark_first (cut : a%step = 4096*q) (first : a/step%16 = 1) (some' : a/step ≤ 512) (v : Ten.Input View)
    (tap : Tap) (raw : Memory) : (select q step i a v tap raw).narrow 18 = false := by
  have pos : 0 < a/step := Nat.pos_of_ne_zero fun h => by rw [h] at first; exact absurd first (by decide)
  simp [select,cut,first,some',pos]

/-- **A cell that reads the same sample sixteen times stays unmarked.** -/
theorem unmarked (R : Strand I age mem call) (law : Follows q step i ((16*b+17)*step) age mem call) (pos : 0 < q)
    (room : 4200*q < step) (group : b < 32) {t : ℕ → τ} {s T : τ} (hs : s ∈ I) (ht : ∀ m < 16, t m ∈ I) (hT : T ∈ I)
    (before : age s < (16*b+1)*step+4096*q) (sT : s ≤ T)
    (at' : ∀ m < 16, (16*b+m+1)*step+4096*q ≤ age (t m) ∧ age (t m) < (16*b+m+2)*step)
    (last : (16*b+1)*step+4096*q < age T ∧ age T < (16*b+17)*step)
    (same : ∀ m < 16, ∀ r < 6, component (mem (t m)) r = component (mem (t 0)) r) : (mem T).narrow 18 = false := by
  have mono (x y : ℕ) (h : x ≤ y) : x*step ≤ y*step := Nat.mul_le_mul_right _ h
  have succ (n : ℕ) : (n+1)*step = n*step+step := Nat.succ_mul n step
  have stay {n : ℕ} (h : n+1 ≤ 16*b+17) : Follows q step i ((n+1)*step) age mem call :=
    fun u v c l => law u v c (l.trans_le (mono _ _ h))
  refine (R.induct (fun k x => (16*b+1)*step+4096*q < k → k < (16*b+17)*step → x.narrow 18 = false ∧
    (k ≤ (16*b+16)*step+4096*q → ∀ r < 6, x.narrow (10+r) = component (mem (t 0)) r)) s T hs hT sT
      (fun h => by omega) ?_ last.1 last.2).1
  intro u v hu hv c le up ih low high
  obtain ⟨view,tap,raw,old,new⟩ := law u v c (by omega)
  have dm := Nat.div_add_mod (age u) step
  rw [Nat.mul_comm] at dm
  have big : 16*b+1 ≤ age u/step := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have cap : age u/step < 16*b+17 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hu' : u ∈ I := hu.resolve_right fun early => by have := early s hs; omega
  by_cases cut : age u%step = 4096*q
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le big
    have sm := succ (16*b+m+1)
    have e : age u = (16*b+m+1)*step+4096*q := by
      rw [show 16*b+m+1 = 16*b+1+m by omega,← hm]; omega
    have m16 : m < 16 := by omega
    have a := at' m m16
    have now (r) (on : r < 6) : component (mem u) r = component (mem (t 0)) r :=
      (pair_stays R (stay (n:=16*b+m+1) (by omega)) pos hu' (ht m m16) (by omega) (by omega) a.1 a.2 on).trans (same m m16 r on)
    rcases Nat.eq_zero_or_pos m with rfl|mp
    · refine ⟨by rw [new]; exact select_mark_first cut (by omega) (by omega) view tap raw,fun _ r on => ?_⟩
      rw [new,select_first view tap raw cut (by omega) (by omega) on,old]
      exact now r on
    have m1 := mono (16*b+1+1) (16*b+m+1) (by omega)
    have m2 := mono (16*b+m+1) (16*b+16) (by omega)
    have s1 := succ (16*b+1)
    obtain ⟨off,store⟩ := ih (by omega) (by omega)
    have store := store (by omega)
    refine ⟨?_,fun _ r on => ?_⟩
    · rw [new,select_compare view tap raw cut (by omega) (by omega) (by omega),old,off,Bool.false_or]
      unfold differs
      rw [List.any_eq_false]
      intro r hr
      have on : r < 6 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; omega
      rw [store r on,now r on]; simp
    rw [new,select_store view tap raw pos (.inr (by omega)) (.inr (by omega)) on,old]
    exact store r on
  have low' : (16*b+1)*step+4096*q < age u := by
    by_contra! h
    have e : age u = (16*b+1)*step+4096*q := by omega
    have := (split (step:=step) (n:=16*b+1) (r:=4096*q) (by omega)).2
    rw [e] at cut; exact cut this
  obtain ⟨off,store⟩ := ih low' (by omega)
  refine ⟨by rw [new,select_mark view tap raw cut,old]; exact off,fun k r on => ?_⟩
  rw [new,select_store view tap raw pos (.inl cut) ?_ on,old]
  · exact store (by omega) r on
  by_contra h
  push Not at h
  have : age u/step = 16*b+16 := by omega
  rw [this] at dm; omega


/-- A closed cell keeps its sample whatever the mail brings. -/
theorem select_closed (v : Ten.Input View) (tap : Tap) (raw : Memory) (shut : v.center.old.latch.receiving = false) (on : r < 6) :
    component (select q step i a v tap raw) r = component v.center.old r := by
  interval_cases r <;> simp [component,select,receive,localPair,shut,Slot.box,Slot.retrieved]

end
end Gacs.Paper.Uniform.Live.FiveEcho
