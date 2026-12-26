module

public import Channel.Yard

/-! §21.4. A cell in a wrong color comes from another one within two bodies, a little earlier. The samples of such a
path cannot jump over an upper body, and so they stay near their end. Together with `Patch.gone` this excludes a
wrong color after 136 upper periods. The bodies at both sides of the path change with time: the path is followed in
pieces of at least 4 periods, and drifts by less than 13 bodies in each. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cordon
open scoped NNReal

variable {W c R B : ℤ} {m d H l T S E F : ℝ≥0} {on : ℤ → ℝ≥0 → Prop}

/-- What the small cells give. `red` says that a cell is there and has another color. -/
structure Trace (W B : ℤ) (m d H l S E : ℝ≥0) (c R : ℤ) (on red : ℤ → ℝ≥0 → Prop) : Prop where
  small : 2*B < W
  body : 0 ≤ B
  lag : 2*m ≤ H
  both : m+l ≤ H
  unit : 0 < d
  brief : d ≤ m
  /-- Every sample has an earlier one. -/
  step : ∀ y t, red y t → S+m ≤ t → t ≤ E → |y-c| ≤ 490*W →
    ∃ y' t', red y' t' ∧ t'+d ≤ t ∧ t ≤ t'+m ∧ |y'-y| ≤ 2*B
  /-- The rows below the upper bodies have the right color, as long as the body stays for the time `l`. -/
  out : ∀ z y t, |y-c| ≤ 490*W → (∀ r ∈ Set.Icc t (t+l), on z r) → red y t → t ∈ Set.Icc S E → y < z ∨ z+W ≤ y
  /-- At some date the arms have covered a short gap, long enough for a sample. -/
  sweep : ∀ e r s, |e-c| ≤ 486*W → e < r → r-e < 2*W → S ≤ s → s+3*H ≤ E →
    (∀ q ∈ Set.Icc s (s+3*H+l), on e q) → (∀ q ∈ Set.Icc s (s+3*H+l), on r q) →
    ∃ u ∈ Set.Icc (s+m) (s+3*H), ∀ y t, t ∈ Set.Icc s u → u ≤ t+m → red y t → ¬(e < y ∧ y < r)

variable {red : ℤ → ℝ≥0 → Prop}

theorem part {z : ℤ} {a t r : ℝ≥0} (o : ∀ q ∈ Set.Icc a (t+l), on z q) (h : a ≤ r) (h' : r ≤ t) :
    ∀ q ∈ Set.Icc r (r+l), on z q := fun q hq => o q ⟨h.trans hq.1,hq.2.trans (add_le_add_left h' l)⟩

open scoped Classical in
/-- One step back, or no move. -/
noncomputable def Trace.next (B : ℤ) (m d : ℝ≥0) (red : ℤ → ℝ≥0 → Prop) (q : ℤ × ℝ≥0) : ℤ × ℝ≥0 :=
  if h : ∃ p : ℤ × ℝ≥0, red p.1 p.2 ∧ p.2+d ≤ q.2 ∧ q.2 ≤ p.2+m ∧ |p.1-q.1| ≤ 2*B then h.choose else q

theorem Trace.next_spec (k : Trace W B m d H l S E c R on red) {q : ℤ × ℝ≥0} (r : red q.1 q.2) (l : S+m ≤ q.2)
    (e : q.2 ≤ E) (n : |q.1-c| ≤ 490*W) :
    let p := Trace.next B m d red q
    red p.1 p.2 ∧ p.2+d ≤ q.2 ∧ q.2 ≤ p.2+m ∧ |p.1-q.1| ≤ 2*B := by
  have h : ∃ p : ℤ × ℝ≥0, red p.1 p.2 ∧ p.2+d ≤ q.2 ∧ q.2 ≤ p.2+m ∧ |p.1-q.1| ≤ 2*B := by
    obtain ⟨y,t,a⟩ := k.step _ _ r l e n
    exact ⟨(y,t),a⟩
  dsimp only
  rw [Trace.next,dite_eq_left h]
  exact h.choose_spec

/-- **No cell near `c` has a wrong color at the end.** -/
theorem Trace.none (h : Yard W H l T F c R on) (k : Trace W B m d H l S E c R on red) (EF : E+H ≤ F) (big : 500*W ≤ R)
    (TS : T+30*H ≤ S) (long : S+136*H ≤ E) (short' : E ≤ S+140*H) {x : ℤ} (near : |x-c| ≤ 2*W) : ¬red x E := by
  intro start
  have W₀ := h.pos
  have hH : (0:ℝ) ≤ H := H.2
  have BW := k.small
  have B₀ := k.body
  have hl := h.tail
  have l₀ : (0:ℝ) ≤ l := l.2
  have m₀ : (0:ℝ) ≤ m := m.2
  have mH : m ≤ H := (le_mul_of_one_le_left (zero_le (a:=m)) (by norm_num)).trans k.lag
  have SE : S ≤ E := le_self_add.trans long
  let q (i : ℕ) : ℤ × ℝ≥0 := (Trace.next B m d red)^[i] (x,E)
  have q₀ : q 0 = (x,E) := rfl
  have qs (i : ℕ) : q (i+1) = Trace.next B m d red (q i) := Function.iterate_succ_apply' _ _ _
  have H₀ : 0 < H := k.unit.trans_le (k.brief.trans mH)
  -- the current pair of bodies around the path stays for 5 periods, from `a` on
  have fence (t : ℝ≥0) (ht : t ∈ Set.Icc S E) (z : ℤ) (n₀ : |z-c| ≤ 483*W) : ∃ a e f, S ≤ a ∧ a ≤ t ∧ t ≤ a+(4*H+m) ∧
      (a = S ∨ a+(4*H+m) ≤ t) ∧ |e-(z+8*W)| < 5*W ∧ |f-(z-8*W)| < 5*W ∧
      (∀ r ∈ Set.Icc a (t+l), on e r) ∧ ∀ r ∈ Set.Icc a (t+l), on f r := by
    obtain ⟨a,Sa,ai,ia,kind⟩ : ∃ a, S ≤ a ∧ a ≤ t ∧ t ≤ a+(4*H+m) ∧ (a = S ∨ a+(4*H+m) ≤ t) := by
      rcases le_total t (S+(4*H+m)) with l | l
      · exact ⟨S,le_rfl,ht.1,l,.inl rfl⟩
      · have l' : (4*H+m) ≤ t := le_add_self.trans l
        exact ⟨t-(4*H+m),le_tsub_of_add_le_right l,tsub_le_self,(tsub_add_cancel_of_le l').ge,.inr (tsub_add_cancel_of_le l').le⟩
    rw [abs_le] at n₀
    obtain ⟨e,le,ke⟩ := h.wall (S:=a) (by dates) ((ai.trans ht.2).trans (le_self_add.trans EF)) (k:=z+8*W) (by rw [← le_sub_iff_add_le,abs_le]; omega)
    obtain ⟨f,lf,kf⟩ := h.wall (S:=a) (by dates) ((ai.trans ht.2).trans (le_self_add.trans EF)) (k:=z-8*W) (by rw [← le_sub_iff_add_le,abs_le]; omega)
    have tE := ht.2
    have lm := k.both
    have room (r : ℝ≥0) (hr : r ≤ t+l) : r ≤ a+5*H ∧ r ≤ F := ⟨by dates,by dates⟩
    exact ⟨a,e,f,Sa,ai,ia,kind,le,lf,fun r hr => ke r hr.1 (room r hr.2).1 (room r hr.2).2,
      fun r hr => kf r hr.1 (room r hr.2).1 (room r hr.2).2⟩
  have few {n : ℕ} (l : S+4*n*H ≤ E+4*H) : n ≤ 36 := by
    by_contra! g
    have g' : (37:ℝ≥0) ≤ n := by exact_mod_cast g
    have := mul_le_mul_of_nonneg_right g' (zero_le (a:=H))
    have h₁ : (0:ℝ) < H := H₀
    have h₂ : (37:ℝ)*H ≤ n*H := by exact_mod_cast this
    have h₃ : (S:ℝ)+4*n*H ≤ E+4*H := by exact_mod_cast l
    have h₄ : (E:ℝ) ≤ S+140*H := by exact_mod_cast short'
    nlinarith
  have inv (i : ℕ) : (∀ j < i, S+m ≤ (q j).2) →
      red (q i).1 (q i).2 ∧ ∃ (a t : ℝ≥0) (z e f : ℤ) (n : ℕ), S ≤ a ∧ a ≤ (q i).2 ∧ (q i).2 ≤ t ∧ t ≤ E ∧
        (a = S ∨ a+4*(n+1)*H ≤ E) ∧ S+4*n*H ≤ E+4*H ∧ |z-c| ≤ (2+13*n)*W ∧
        |e-(z+8*W)| < 5*W ∧ |f-(z-8*W)| < 5*W ∧ (∀ r ∈ Set.Icc a (t+l), on e r) ∧ (∀ r ∈ Set.Icc a (t+l), on f r) ∧
        f+W ≤ (q i).1 ∧ (q i).1 < e := by
    induction i with
    | zero =>
      intro _
      obtain ⟨a,e,f,Sa,ae,_,kind,le,lf,ke,kf⟩ := fence E ⟨SE,le_rfl⟩ x (by omega)
      have o := k.out f x E (by omega) (part kf ae le_rfl) start ⟨SE,le_rfl⟩
      have le' := abs_lt.mp le
      have lf' := abs_lt.mp lf
      refine ⟨start,a,E,x,e,f,0,Sa,ae,le_rfl,le_rfl,kind.imp_right fun j => ?_,?_,by push_cast; omega,le,lf,ke,kf,?_,?_⟩
      · push_cast
        dates
      · push_cast
        dates
      · change f+W ≤ x
        omega
      · change x < e
        omega
    | succ i ih =>
      intro all
      obtain ⟨r,a,t,z,e,f,n,Sa,ai,it,tE,kind,count,zc,le,lf,ke,kf,a₁,b₁⟩ := ih (fun j hj => all j (Nat.lt_succ_of_lt hj))
      have live := all i (Nat.lt_succ_self i)
      have n35 := few count
      have zc' : |z-c| ≤ 470*W := zc.trans (mul_le_mul_of_nonneg_right (by omega) W₀.le)
      have le' := abs_lt.mp le
      have lf' := abs_lt.mp lf
      have yz : |(q i).1-z| ≤ 13*W := by rw [abs_le]; omega
      have yc := abs_sub_le (q i).1 z c
      obtain ⟨r',c₁,c₂,c₃⟩ := k.next_spec r live (it.trans tE) (by omega)
      rw [← qs i] at r' c₁ c₂ c₃
      have dt : S ≤ (q (i+1)).2 := le_of_add_le_add_right (live.trans c₂)
      have dt' : (q (i+1)).2 ≤ (q i).2 := le_self_add.trans c₁
      have loc : |(q i).1-c| ≤ 483*W := by omega
      have loc' : |(q (i+1)).1-c| ≤ 490*W := by
        rw [abs_le] at loc c₃ ⊢; omega
      rw [abs_le] at c₃
      by_cases same : a ≤ (q (i+1)).2
      · have o₁ := k.out f _ _ loc' (part kf same (dt'.trans it)) r' ⟨dt,(dt'.trans it).trans tE⟩
        have o₂ := k.out e _ _ loc' (part ke same (dt'.trans it)) r' ⟨dt,(dt'.trans it).trans tE⟩
        exact ⟨r',a,t,z,e,f,n,Sa,same,dt'.trans it,tE,kind,count,zc,le,lf,ke,kf,by omega,by omega⟩
      -- the path leaves the piece: new bodies around it
      have ne : a ≠ S := fun j => same (j ▸ dt)
      have room := kind.resolve_left ne
      obtain ⟨a',e',f',Sa',ai',ia',kind',le₂,lf₂,ke',kf'⟩ := fence (q i).2 ⟨dt.trans dt',it.trans tE⟩ (q i).1 (by omega)
      have at' : a' ≤ (q (i+1)).2 := by
        rcases kind' with j | j
        · exact j ▸ dt
        · dates
      have o₁ := k.out f' _ _ loc' (part kf' at' dt') r' ⟨dt,dt'.trans (it.trans tE)⟩
      have o₂ := k.out e' _ _ loc' (part ke' at' dt') r' ⟨dt,dt'.trans (it.trans tE)⟩
      have le₃ := abs_lt.mp le₂
      have lf₃ := abs_lt.mp lf₂
      have o₃ := k.out f' _ _ (loc.trans (by omega)) (part kf' ai' le_rfl) r ⟨dt.trans dt',it.trans tE⟩
      have o₄ := k.out e' _ _ (loc.trans (by omega)) (part ke' ai' le_rfl) r ⟨dt.trans dt',it.trans tE⟩
      have early : (q i).2 ≤ a+m := by
        have := (not_le.mp same).le
        dates
      refine ⟨r',a',(q i).2,(q i).1,e',f',n+1,Sa',at',dt',it.trans tE,kind'.imp_right fun j => ?_,?_,?_,le₂,lf₂,ke',kf',
        by omega,by omega⟩
      · have h₁ : (a:ℝ)+4*(n+1)*H ≤ E := by exact_mod_cast room
        rw [← NNReal.coe_le_coe] at early j ⊢
        push_cast at early j ⊢
        linarith
      · have h₁ : (a:ℝ)+4*(n+1)*H ≤ E := by exact_mod_cast room
        have h₂ : (S:ℝ) ≤ a := by exact_mod_cast Sa
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith
      · push_cast
        linarith
  have good (i : ℕ) (all : ∀ j < i, S+m ≤ (q j).2) :
      red (q i).1 (q i).2 ∧ (q i).2 ∈ Set.Icc S E ∧ |(q i).1-c| ≤ 483*W := by
    obtain ⟨r,a,t,z,e,f,n,Sa,ai,it,tE,_,count,zc,le,lf,_,_,a₁,b₁⟩ := inv i all
    have n35 := few count
    have zc' : |z-c| ≤ 470*W := zc.trans (mul_le_mul_of_nonneg_right (by omega) W₀.le)
    rw [abs_lt] at le lf
    have yz : |(q i).1-z| ≤ 13*W := by rw [abs_le]; omega
    have := abs_sub_le (q i).1 z c
    exact ⟨r,⟨Sa.trans ai,it.trans tE⟩,by omega⟩
  have hop {i : ℕ} (all : ∀ j ≤ i, S+m ≤ (q j).2) :
      (q (i+1)).2+d ≤ (q i).2 ∧ (q i).2 ≤ (q (i+1)).2+m ∧ |(q (i+1)).1-(q i).1| ≤ 2*B := by
    obtain ⟨r,date,a⟩ := good i (fun j hj => all j hj.le)
    have s := k.next_spec r (all i le_rfl) date.2 (by omega)
    rw [← qs i] at s
    exact s.2
  -- the path reaches the first date
  have stops : ∃ i, ¬S+m ≤ (q i).2 := by
    by_contra! all
    have fall (i : ℕ) : (q i).2+i*d ≤ E := by
      induction i with
      | zero => simp [q₀]
      | succ i ih =>
        have := (hop (i:=i) (fun j _ => all j)).1
        push_cast
        calc (q (i+1)).2+(i+1)*d = ((q (i+1)).2+d)+i*d := by ring
          _ ≤ (q i).2+i*d := add_le_add_left this _
          _ ≤ E := ih
    obtain ⟨i,hi⟩ := exists_nat_gt (E/d)
    have := (div_lt_iff₀ k.unit).mp hi
    exact absurd (le_add_self.trans (fall i)) (not_le_of_gt this)
  classical
  let N := Nat.find stops
  have endN : (q N).2 < S+m := lt_of_not_ge (Nat.find_spec stops)
  have before (j : ℕ) (l : j < N) : S+m ≤ (q j).2 := not_not.mp (Nat.find_min stops l)
  let I (t : ℝ≥0) : ℕ := sInf {i | (q i).2 ≤ t}
  have mem {t : ℝ≥0} (l : S+m ≤ t) : (q (I t)).2 ≤ t := Nat.sInf_mem (s:={i | (q i).2 ≤ t}) ⟨N,endN.le.trans l⟩
  have top {t : ℝ≥0} (l : S+m ≤ t) : I t ≤ N := Nat.sInf_le (show (q N).2 ≤ t from endN.le.trans l)
  have least {t : ℝ≥0} {i : ℕ} (l : i < I t) : t < (q i).2 := lt_of_not_ge (Nat.notMem_of_lt_sInf l)
  have fine {t : ℝ≥0} (l : S+m ≤ t) := good (I t) (fun j hj => before j (hj.trans_le (top l)))
  have lagged {t : ℝ≥0} (l : S+m ≤ t) (te : t ≤ E) : t ≤ (q (I t)).2+m := by
    rcases h₀ : I t with _|i
    · exact te.trans le_self_add
    have a := least (t:=t) (i:=i) (by omega)
    have b := (hop (i:=i) (fun j hj => before j (by have := top l; omega))).2.1
    exact a.le.trans b
  have anti {s t : ℝ≥0} (l : S+m ≤ s) (st : s ≤ t) : I t ≤ I s := Nat.sInf_le ((mem l).trans st)
  let Y (t : ℝ≥0) : ℤ := (q (I t)).1
  -- one side of a body which stays
  have cross₁ {z : ℤ} {a b s t : ℝ≥0} (ta : S ≤ a) (be : b ≤ E) (o : ∀ r ∈ Set.Icc a (b+l), on z r)
      (hs : s ∈ Set.Icc (a+m) b) (ht : t ∈ Set.Icc (a+m) b) (st : s ≤ t) : z < Y s ↔ z < Y t := by
    have ls : S+m ≤ s := (add_le_add_left ta m).trans hs.1
    have lt' := ls.trans st
    have low : a ≤ (q (I s)).2 := le_of_add_le_add_right (hs.1.trans (lagged ls (hs.2.trans be)))
    have go (n : ℕ) : I t+n ≤ I s → (z < (q (I t+n)).1 ↔ z < (q (I t)).1) ∧
        a ≤ (q (I t+n)).2 ∧ (q (I t+n)).2 ≤ b := by
      have dec (u : ℕ) (hu : u ≤ I s) : a ≤ (q u).2 := by
        obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hu
        have : ∀ w u, u+w = I s → (q (I s)).2 ≤ (q u).2 := by
          intro w
          induction w with
          | zero => intro u hu; rw [← hu]; exact le_rfl
          | succ w ih =>
            intro u hu
            have := (hop (i:=u) (fun j hj => before j (by have := top ls; omega))).1
            exact (ih (u+1) (by omega)).trans (le_self_add.trans this)
        exact low.trans (this w u hw.symm)
      induction n with
      | zero => intro l; exact ⟨Iff.rfl,dec _ l,(mem lt').trans ht.2⟩
      | succ n ih =>
        intro l
        obtain ⟨i₁,i₂,i₃⟩ := ih (by omega)
        have j := hop (i:=I t+n) (fun j hj => before j (by have := top ls; omega))
        have g₀ := good (I t+n) (fun j hj => before j (by have := top ls; omega))
        have g₁ := good (I t+n+1) (fun j hj => before j (by have := top ls; omega))
        have b₁ : (q (I t+n+1)).2 ≤ b := (le_self_add.trans j.1).trans i₃
        have a₁ := dec (I t+n+1) l
        have o₀ := k.out z _ _ (g₀.2.2.trans (by omega)) (part o i₂ i₃) g₀.1 g₀.2.1
        have o₁ := k.out z _ _ (g₁.2.2.trans (by omega)) (part o a₁ b₁) g₁.1 g₁.2.1
        have dist := abs_le.mp j.2.2
        refine ⟨?_,a₁,b₁⟩
        rw [← i₁]
        change z < (q (I t+n+1)).1 ↔ _
        omega
    have r := (go (I s-I t) (by have := anti ls st; omega)).1
    rw [Nat.add_sub_cancel' (anti ls st)] at r
    exact r
  have cross {z : ℤ} {a b s t : ℝ≥0} (ta : S ≤ a) (be : b ≤ E) (o : ∀ r ∈ Set.Icc a (b+l), on z r)
      (hs : s ∈ Set.Icc (a+m) b) (ht : t ∈ Set.Icc (a+m) b) : z < Y s ↔ z < Y t := by
    rcases le_total s t with q | q
    · exact cross₁ ta be o hs ht q
    exact (cross₁ ta be o ht hs q).symm
  have close {t : ℝ≥0} (l : S+m ≤ t) : |Y t-c| ≤ 483*W := (fine l).2.2
  refine Patch.gone (m:=m) (Y:=Y) (E:=E) h ⟨mH,?_,?_,fun z a b s t ta be o => cross ta be o,?_⟩ EF (by dates) long
  · intro t ht
    have := close ht.1
    omega
  · intro z a b s ta be o hs
    have ls : S+m ≤ s := (add_le_add_left ta m).trans hs.1
    have g := fine ls
    exact k.out z _ _ (g.2.2.trans (by omega)) (part o (le_of_add_le_add_right (hs.1.trans (lagged ls (hs.2.trans be))))
      ((mem ls).trans hs.2)) g.1 g.2.1
  · intro e r s lr short Ts sE ol or' inside
    have hH : s+H ≤ s+3*H := add_le_add_right (le_mul_of_one_le_left (zero_le (a:=H)) (by norm_num)) s
    have hs : s+H ∈ Set.Icc (s+m) (s+3*H) := ⟨add_le_add_right mH s,hH⟩
    have c₀ := close ((add_le_add Ts mH).trans le_rfl : S+m ≤ s+H)
    obtain ⟨u,hu,clean⟩ := k.sweep e r s (by rw [abs_le] at c₀ ⊢; omega) lr short Ts sE ol or'
    have lu : S+m ≤ u := (add_le_add_left Ts m).trans hu.1
    have uE := hu.2.trans sE
    have g := fine lu
    have a₁ := (cross Ts sE ol hs hu).mp inside.1
    have a₂ := k.out r _ _ (g.2.2.trans (by omega)) (part or' (le_of_add_le_add_right (hu.1.trans (lagged lu uE))) ((mem lu).trans hu.2)) g.1 g.2.1
    have a₃ := (not_congr (cross Ts sE or' hs hu)).mp (by omega)
    refine clean _ _ ⟨le_of_add_le_add_right (hu.1.trans (lagged lu uE)),mem lu⟩ (lagged lu uE) g.1 ⟨a₁,?_⟩
    change ¬r < (q (I u)).1 at a₃
    omega

#print axioms Trace.none

end Gacs.Paper.Frontier.Cordon
