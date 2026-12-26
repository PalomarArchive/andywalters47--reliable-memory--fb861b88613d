module

public import Race.Crown
public import Race.Over

/-! §§15.6, 21.11. A home which has counted all its places shows, some widths of time later, what the end of the growth
starts from: `Start`. So there is no such home well before the stop of a pending round. -/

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
namespace Ripe

namespace Row
variable {S : Row} {q : ℕ} {β : Bool}

/-- After three calls of calm the row has what the clock starts from. -/
theorem fresh (O : S.X 0) (ok : S.Ok q (q+3*S.h)) (lay : ∀ v, q ≤ v → v ≤ q+3*S.h → S.lay v)
    (bits : ∀ x v, S.X x → q ≤ v → v ≤ q+3*S.h → S.B x v = β)
    (mono : ∀ x u v, S.X x → q ≤ u → u ≤ v → v ≤ q+3*S.h → S.A x u ≤ S.A x v)
    (low : ∀ x v, S.X x → q ≤ v → v ≤ q+3*S.h → S.A x v < S.K) :
    S.Base (q+2*S.h) β β ∧ ∀ v, q+2*S.h ≤ v → v ≤ q+3*S.h → ∀ x, S.X x → S.T x v = 264 := by
  have pos := ok.pos
  have calm : ∀ x m, S.X x → q ≤ m → m ≤ q+3*S.h → S.calm x m := fun x m X a b =>
    ⟨fun z => (bits _ _ (ok.inner x X z) a b).trans (bits _ _ X a b).symm,fun y Y _ _ => (bits _ _ Y a b).trans (bits _ _ X a b).symm⟩
  have key : ∀ v, q+2*S.h ≤ v → v ≤ q+3*S.h → ∀ x, S.X x → ∃ m v', q ≤ m ∧ m ≤ v ∧ S.Act x m v' ∧
      S.A x v = S.A x v' ∧ S.W x v = S.W x v' ∧ S.T x v = S.T x v' := by
    intro v lo hi x X
    obtain ⟨w,w1,w2,w3⟩ := ok.busy x (q+S.h) X (by omega) (by omega)
    have first : w+1 ≤ v := by omega
    clear lo
    induction v,first using Nat.le_induction with
    | base =>
      obtain ⟨m,a,b,_,_,act⟩ := ok.call x w X w1 (by omega) w3
      exact ⟨m,w+1,a,by omega,act (lay m a (by omega)),rfl,rfl,rfl⟩
    | succ v le ih =>
      obtain ⟨m,v',a,b,act,e1,e2,e3⟩ := ih (by omega)
      by_cases wr : S.Wr x v
      · obtain ⟨m,a,b,_,_,act⟩ := ok.call x v X (by omega) (by omega) wr
        exact ⟨m,v+1,a,by omega,act (lay m a (by omega)),rfl,rfl,rfl⟩
      · obtain ⟨r1,r2,r3,_⟩ := ok.rest x v X (by omega) (by omega) wr
        exact ⟨m,v',a,by omega,act,r1.trans e1,r2.trans e2,r3.trans e3⟩
  have timer : ∀ v, q+2*S.h ≤ v → v ≤ q+3*S.h → ∀ x, S.X x → S.T x v = 264 := by
    intro v lo hi x X
    obtain ⟨m,v',a,b,act,_,_,e3⟩ := key v lo hi x X
    exact e3.trans (act.timer (calm x m X a (by omega)))
  have last : q+2*S.h+S.h = q+3*S.h := by ring
  refine ⟨⟨fun v a b => lay v (by omega) (by omega),fun x v X _ a b => bits x v X (by omega) (by omega),?_,?_,?_,fun x X => ⟨?_,fun w => .inl ?_⟩⟩,timer⟩
  · exact fun v a b => bits 0 v O (by omega) (by omega)
  · exact bits 0 _ O (by omega) (by omega)
  · exact fun x v X a b => mono x v (v+1) X (by omega) (by omega) (by omega)
  · rw [last]; exact (timer _ (by omega) le_rfl x X).ge
  · rw [last] at w ⊢
    obtain ⟨m,v',a,b,act,e1,e2,_⟩ := key (q+3*S.h) (by omega) le_rfl x X
    have cm := calm x m X a b
    have am := low x m X a b
    have cl : S.clear x m := by
      by_contra no
      rcases Nat.lt_or_ge 65 (S.W x m) with h|h
      · have := act.high h; omega
      · have := (act.stuck cm no h am).1; omega
    have same : S.A x v' = S.A x m := by
      rcases act.age with h|h
      · exact h
      · omega
    refine ⟨fun z => ?_,fun y Y z eq => ?_⟩
    · have := cl.1 z
      have := mono _ m _ (ok.inner x X z) a b le_rfl
      omega
    · have := cl.2 y Y z eq
      have := mono y m _ Y a b le_rfl
      omega

end Row

end Ripe

variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b s t u v w T : Time} {L : Life e}

theorem waitPos (w : Counter p₁) : 1 ≤ (waitStep true w).2.val := by
  unfold waitStep
  split_ifs with h1 h2
  · decide
  · decide
  · have : ¬w.val = 0 := by simpa using h1
    change 1 ≤ w.val-1
    omega

section
variable (seed : Seeded) (cap : t ≤ e.stop) (ok : L.sound t) (all : ∀ i, stands L.round L.c i s)
include seed cap ok all

theorem Life.hues (st : s ≤ t) (i : Address e.j.s) : (col e.j L.c i.val t).core.val.color = (col e.j L.c L.m.val t).core.val.color := by
  suffices ∀ n : ℕ, ∀ i : Address e.j.s, dist e.j i = n →
      (col e.j L.c i.val t).core.val.color = (col e.j L.c L.m.val t).core.val.color from this _ i rfl
  intro n
  induction n with
  | zero =>
    intro i zero
    have : i = L.m := Subtype.ext (by have := L.zero; have := L.born.mid; unfold dist at *; omega)
    rw [this]
  | succ n ih =>
    intro i di
    obtain ⟨r,arm⟩ := someArm i
    obtain ⟨k,hk⟩ : ∃ k : Address e.j.s, i.val = k.val + sign r := by
      refine ⟨⟨i.val-sign r,?_⟩,by ring⟩
      have a := i.property
      have b := L.m.property
      have c := L.born.mid
      unfold dist at di
      unfold onArm at arm
      rw [Set.mem_Ico] at a b ⊢
      cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at arm ⊢ <;> omega
    have armK : onArm r k := by
      unfold dist at di
      unfold onArm at arm ⊢
      cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at arm hk ⊢ <;> omega
    have far := (next_arm hk armK).2
    exact (oneHue (e:=L.round) seed cap ok (ok.stay (e:=L.round) seed cap (all i) st le_rfl) armK hk).symm.trans (ih k (by omega))

/-- In a home with all its cells the extents of each cell reach the outermost cells. -/
theorem Life.reach (far : k.val = germEnd e.j.s r) {d : ℕ} (near' : (k.val-i.val).natAbs = d) (span : s + (2*d:ℕ)*e.j.s.high ≤ t) :
    limitAt e L.c i t r = k.val := by
  have kr : k.val = if r then 3*(e.j.s.Q:ℤ)-1 else -2*(e.j.s.Q:ℤ) := far
  induction d generalizing i t with
  | zero =>
    have st' := ok.stay (e:=L.round) seed cap (all i) (le_self_add.trans span) le_rfl
    have eq : i = k := Subtype.ext (by omega)
    subst eq
    have good := strictStage seed g e _ (L.home.roomy i) t cap st'.1
    have low := good.2.2.2.1
    have high := good.2.2.2.2
    have label : (col e.j L.c i.val t).core.val.addr.val = i.val := st'.2.1
    change (col e.j L.c i.val t).core.val.addr.val ≤ _ at high
    change ((col e.j L.c i.val t).ends false).val ≤ (col e.j L.c i.val t).core.val.addr.val at low
    rw [label] at low high
    have p1 : -2*(e.j.s.Q:ℤ) ≤ ((col e.j L.c i.val t).ends false).val := ((col e.j L.c i.val t).ends false).property.1
    have p2 : ((col e.j L.c i.val t).ends true).val < 3*(e.j.s.Q:ℤ) := ((col e.j L.c i.val t).ends true).property.2
    unfold limitAt
    cases r
    · simp only [Bool.false_eq_true,ite_false] at kr
      refine le_antisymm low ?_
      omega
    · simp only [ite_true] at kr
      refine le_antisymm ?_ high
      omega
  | succ d ih =>
    have more : s + (2*d:ℕ)*e.j.s.high + 2*e.j.s.high ≤ t := by
      refine le_trans (le_of_eq ?_) span
      push_cast; ring
    have low : s ≤ t := (le_self_add.trans le_self_add).trans more
    obtain ⟨u,su,ut,_,_,was,now,step⟩ := L.reads seed cap ok
      ((ok.earlier (le_self_add.trans more)).stay (e:=L.round) seed ((le_self_add.trans more).trans cap) (all i) le_self_add le_rfl) more
    have okU := ok.earlier ut.le
    have capU := ut.le.trans cap
    have ri : -2*(e.j.s.Q:ℤ) ≤ i.val ∧ i.val < 3*(e.j.s.Q:ℤ) := i.property
    obtain ⟨l,pos⟩ : ∃ l : Address e.j.s, l.val = i.val + sign r := by
      refine ⟨⟨i.val+sign r,?_⟩,rfl⟩
      rw [Set.mem_Ico]
      cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at kr ⊢ <;> omega
    have stL := okU.stay (e:=L.round) seed capU (all l) (le_self_add.trans su) le_rfl
    have far' := ih (i:=l) capU okU (by cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at kr pos <;> omega) su
    obtain ⟨seen,at'⟩ := seesNext (L.home i).inside capU ⟨was.1,was.2.1⟩ ⟨stL.1,stL.2.1⟩ pos
      ((L.hues seed capU okU all (le_self_add.trans su) i).trans (L.hues seed capU okU all (le_self_add.trans su) l).symm)
    have eq : limitAt e L.c i t r = limitAt e L.c l u r := by
      unfold limitAt
      rw [(readout step was.1 now.1).1,←at']
      exact congrArg Subtype.val (ite_eq_left ⟨was.1,seen.1,seen.2.1,seen.2.2⟩)
    rw [eq]
    exact far'
end

/-- The state of the home at a date some widths after the full count. -/
theorem Life.shape (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ s) (cap : t ≤ e.stop) (ok : L.sound t)
    (all : ∀ i, stands L.round L.c i s) (wide : (L.tag s).width = 5*e.j.s.Q) (late : L.age s + 3*e.j.s.Q + 3 ≤ L.age t)
    (span : s + (10*e.j.s.Q:ℕ)*e.j.s.high ≤ t) : Ripe.Shape e L.c t := by
  have q := (stages e.j.s).1
  have U := Ripe.deepU e
  have st : s ≤ t := le_self_add.trans span
  have now : ∀ i, stands L.round L.c i t := fun i => ok.stay (e:=L.round) seed cap (all i) st le_rfl
  have lot := lo.trans st
  have short (i : Address e.j.s) : dist e.j i ≤ 3*e.j.s.Q := by
    have : -2*(e.j.s.Q:ℤ) ≤ i.val ∧ i.val < 3*(e.j.s.Q:ℤ) := i.property
    have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
    unfold dist; omega
  have old (i : Address e.j.s) : L.age s + 3 ≤ ageAt e L.c i t := by
    have := (L.ages seed lot cap ok (now i)).2.1
    have := short i
    omega
  have low (i : Address e.j.s) : ageAt e L.c i t < e.j.s.compute :=
    beforeCompute g e (seed g e.j) (room1024 e) _ (L.home i) t cap (now i).1
  have u : e.j.s.U = 2*e.j.s.compute + scale e.j.s + 13*e.j.s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute scale; ring
  have last (i : Address e.j.s) : ∃ w, stands L.round L.c i w ∧ w ≤ t ∧ Follows (atCol e.j L.c i.val w) (col e.j L.c i.val t) := by
    obtain ⟨w,_,wt,_,_,was,_,step⟩ := L.reads seed cap ok (all i) (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 2 ≤ 10*e.j.s.Q)) zero_le) s) span)
    exact ⟨w,was,wt.le,step⟩
  refine ⟨fun x X => (now ⟨_,X⟩).1,fun x X => (now ⟨_,X⟩).2.1,fun x y X Y => ?_,fun x X => ?_,fun x r X => ?_,fun x X => ?_,fun x X => ?_,
    fun x X => ?_,fun x X => ?_⟩
  · exact (L.hues seed cap ok all st ⟨_,X⟩).trans (L.hues seed cap ok all st ⟨_,Y⟩).symm
  · have size : (face e L.c (⟨_,X⟩ : Address e.j.s) t).size = 5*e.j.s.Q := by
      refine L.topped (u:=s) (i:=⟨_,X⟩) seed lo st cap ok wide (now ⟨_,X⟩) ?_
      have := old ⟨_,X⟩; omega
    exact size
  · have ri : -2*(e.j.s.Q:ℤ) ≤ center e.j.s + x ∧ center e.j.s + x < 3*(e.j.s.Q:ℤ) := X
    obtain ⟨k,kr⟩ : ∃ k : Address e.j.s, k.val = germEnd e.j.s r :=
      ⟨⟨germEnd e.j.s r,by unfold germEnd; rw [Set.mem_Ico]; cases r <;> simp <;> omega⟩,rfl⟩
    rw [←kr]
    refine L.reach (i:=⟨_,X⟩) (k:=k) (d:=(k.val-(center e.j.s+x)).natAbs) seed cap ok all kr rfl
      (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) s) span)
    rw [kr]
    have : (germEnd e.j.s r - (center e.j.s + x)).natAbs ≤ 5*e.j.s.Q := by
      unfold germEnd; cases r <;> simp <;> omega
    exact_mod_cast (by omega : 2*(germEnd e.j.s r - (center e.j.s + x)).natAbs ≤ 10*e.j.s.Q)
  · obtain ⟨w,was,_,act⟩ := last ⟨_,X⟩
    have g1 : (atCol e.j L.c (center e.j.s + x) w).center.2.kind = .germ := was.1
    exact thaw_old act (by rw [g1]; decide) (by rw [g1]; decide)
  · have := old ⟨_,X⟩
    change 1 ≤ ageAt e L.c ⟨_,X⟩ t; omega
  · have := low ⟨_,X⟩
    change ageAt e L.c ⟨_,X⟩ t ≤ _; omega
  · obtain ⟨w,was,wt,act⟩ := last ⟨_,X⟩
    have g1 : (atCol e.j L.c (center e.j.s + x) w).center.2.kind = .germ := was.1
    have young : ageAt e L.c ⟨_,X⟩ w < e.j.s.compute :=
      beforeCompute g e (seed g e.j) (room1024 e) _ (L.home ⟨_,X⟩) w (wt.trans cap) was.1
    have young : (atCol e.j L.c (center e.j.s + x) w).center.2.core.val.age.val < e.j.s.U-2 := by
      change ageAt e L.c ⟨_,X⟩ w < _; omega
    change 1 ≤ (col e.j L.c (center e.j.s + x) t).marchWait.val
    rw [(marchData act g1 (now ⟨_,X⟩).1).2,marchRegular g1 (.inl young)]
    unfold Seventeen.resumed
    split_ifs
    · decide
    · exact waitPos _
#print axioms Life.shape


end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
