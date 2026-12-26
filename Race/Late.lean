module

public import Race.Shore

/-! §§13.3, 21.12. After `stopAt` the outer edge of a germ is open. A germ with a hole beside it is gone after one timer. So
a germ which comes near the last age had all the cells of its home beside it, not long before. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l : Address e.j.s} {r : Bool} {q t v : Time} {a n : ℕ}

/-- The age of a cell of the home. -/
abbrev aged (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) : ℕ := (col e.j c i.val t).core.val.age.val

/-- An edge which is held at a middle age is held by the next cell of the same home. -/
theorem mate (on : here e c i t) (lo : 0 < aged e c i t) (hi : aged e c i t < e.j.s.U-1)
    (held : supportsAt (cells (atCol e.j c i.val t)) r) :
    ∃ k : Address e.j.s, k.val = i.val + sign r ∧ here e c k t ∧ aged e c i t ≤ aged e c k t + 1 ∧ aged e c k t ≤ aged e c i t + 1 := by
  obtain ⟨⟨see,sib⟩,_⟩ := held
  have lo' : (cells (atCol e.j c i.val t)).center.age.val ≠ 0 := lo.ne'
  have hi' : (cells (atCol e.j c i.val t)).center.age.val ≠ e.j.s.U-1 := hi.ne
  have germ : (cells (atCol e.j c i.val t)).center.kind = .germ := on.1
  rcases sib.2.2.1 with w|w
  · obtain ⟨com,pos,kind,_⟩ := w
    have al : alignedGerm (atCol e.j c i.val t) r := ⟨see,kind.mp germ,pos⟩
    obtain ⟨k,place,there,same⟩ := seenBeside on al
    have ages : aged e c k t = ((cells (atCol e.j c i.val t)).side r).age.val := by
      change (col e.j c k.val t).core.val.age.val = ((atCol e.j c i.val t).side r).2.core.val.age.val
      rw [same]
    have mine : aged e c i t = (cells (atCol e.j c i.val t)).center.age.val := rfl
    refine ⟨k,place,there,?_⟩
    rcases com with ⟨_,p,p'⟩|⟨_,p,p'⟩ <;> omega
  · exfalso
    rcases w.crossing with ⟨_,p,_⟩|⟨_,_,p⟩
    · exact lo' p
    · exact hi' p

section
variable (seed : Seeded) (space : farBand e.j.s e.x c 0)
include seed space

/-- One call back. -/
theorem backGerm (cap : t ≤ byFinish (installed g).plan e.j.n) (on : here e c i t) (late : Gap15.stopAt e.j.s < aged e c i t) :
    ∃ q, ⌊q⌋₊ < ⌊t⌋₊ ∧ q ≤ t ∧ here e c i q ∧ Follows (atCol e.j c i.val q) (col e.j c i.val t) ∧
      aged e c i t ≤ aged e c i q + 1 ∧ aged e c i q ≤ aged e c i t := by
  have live : (col e.j c i.val t).kind.live := by rw [show (col e.j c i.val t).kind = .germ from on.1]; decide
  obtain ⟨q,z,older,lag,_,_,_,there,act⟩ := priorWide (seed g e.j) e.waiting.1 space cap live
  have early : q ≤ t := le_self_add.trans lag
  rcases previousKind act (((installed g).present _ _).mp there) on.1 with old|born
  · refine ⟨q,older,early,⟨old,(congrArg Subtype.val (captured act old on.1).1).symm.trans on.2⟩,act,?_,?_⟩
    · have := advance (i:=atCol e.j c i.val q) old
      rw [←(readout act old on.1).2.1] at this
      exact this
    · have := advances (i:=atCol e.j c i.val q) old
      rw [←(readout act old on.1).2.1] at this
      exact this
  exfalso
  rcases act.germ born on.1 with fresh|⟨r,b,terms,src,pos,copy⟩
  · have : aged e c i t = 0 := congrArg (fun x => x.age.val) fresh
    omega
  have see := ((animate_iff _ _).mp terms.2).2.2
  have ad : (col e.j c i.val t).core.val.addr = b := congrArg (fun x => x.addr) copy
  have place : ((atCol e.j c i.val q).side r).2.core.val.addr.val = i.val + sign r := by
    have : b.val = i.val := (congrArg Subtype.val ad).symm.trans on.2
    exact pos.trans (by rw [this])
  have same := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=q) see place
  have age : aged e c i t = ((atCol e.j c i.val q).side r).2.core.val.age.val := congrArg (fun x => x.age.val) copy
  have germ : ((atCol e.j c i.val q).side r).2.kind = .germ := src
  have wish : ((atCol e.j c i.val q).side r).2.sprout.wish (!r) = .germ := terms.1.2.2
  generalize ((atCol e.j c i.val q).side r).2.core.val.addr = k at same
  rw [←same] at age germ wish
  obtain ⟨u,_,_,_,_,_,_,_,act'⟩ := priorWide (i:=k) (seed g e.j) e.waiting.1 space (early.trans cap) (by rw [germ]; decide)
  obtain ⟨old,_,_,small,_⟩ := act'.germWants germ (!r) wish
  have step := advance (i:=atCol e.j c k.val u) old
  rw [←(readout act' old germ).2.1] at step
  have small : (atCol e.j c k.val u).center.2.core.val.age.val < Gap15.stopAt e.j.s := small
  have step : (col e.j c k.val q).core.val.age.val ≤ (atCol e.j c k.val u).center.2.core.val.age.val + 1 := step
  omega

/-- The cell has passed each age since `stopAt`. -/
theorem lateDown (cap : t ≤ byFinish (installed g).plan e.j.n) (on : here e c i t) (lo : Gap15.stopAt e.j.s < a)
    (hi : a ≤ aged e c i t) : ∃ v ≤ t, here e c i v ∧ aged e c i v = a := by
  suffices ∀ m : ℕ, ∀ t : Time, ⌊t⌋₊ = m → t ≤ byFinish (installed g).plan e.j.n → here e c i t → a ≤ aged e c i t →
      ∃ v ≤ t, here e c i v ∧ aged e c i v = a from this _ t rfl cap on hi
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t date cap on hi
    rcases hi.eq_or_lt with same|more
    · exact ⟨t,le_rfl,on,same.symm⟩
    obtain ⟨q,older,early,was,_,up,_⟩ := backGerm seed space cap on (lo.trans more)
    obtain ⟨v,vq,at',ages⟩ := ih _ (older.trans_eq date) q rfl (early.trans cap) was (by omega)
    exact ⟨v,vq.trans early,at',ages⟩

/-- Beside a germ which is old and not at the end of its row there was a germ of the same home, less than 268 ages before. -/
theorem lateBeside (cap : t ≤ byFinish (installed g).plan e.j.n) (on : here e c i t) (lo : Gap15.stopAt e.j.s + 270 < aged e c i t)
    (hi : aged e c i t < e.j.s.U-1) (inside : i.val ≠ germEnd e.j.s r) :
    ∃ (k : Address e.j.s) (v : Time), v ≤ t ∧ k.val = i.val + sign r ∧ here e c k v ∧ aged e c i t ≤ aged e c k v + 268 := by
  suffices ∀ m : ℕ, ∀ t : Time, ⌊t⌋₊ = m → t ≤ byFinish (installed g).plan e.j.n → here e c i t → aged e c i t < e.j.s.U-1 →
      Gap15.stopAt e.j.s + 268 < aged e c i t + Fourteen.left (col e.j c i.val t).death →
      Gap15.stopAt e.j.s < aged e c i t →
      ∃ (k : Address e.j.s) (v : Time), v ≤ t ∧ k.val = i.val + sign r ∧ here e c k v ∧
        aged e c i t + Fourteen.left (col e.j c i.val t).death ≤ aged e c k v + 268 by
    obtain ⟨k,v,vt,pos,there,cost⟩ := this _ t rfl cap on hi (by omega) (by omega)
    exact ⟨k,v,vt,pos,there,by omega⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t date cap on hi lo late
    obtain ⟨q,older,early,was,act,up,down⟩ := backGerm seed space cap on late
    have liveQ : (atCol e.j c i.val q).center.2.kind.live := by
      rw [show (atCol e.j c i.val q).center.2.kind = .germ from was.1]; decide
    have liveT : (col e.j c i.val t).kind.live := by rw [show (col e.j c i.val t).kind = .germ from on.1]; decide
    have range := (Fourteen.range (col e.j c i.val t).death (by decide : 0 < p₁)).2
    simp only [show p₁ = 132 by rfl] at range
    by_cases call : charged (atCol e.j c i.val q)
    · have drop := drops _ (by decide : 0 < p₁) (act.countdown liveQ liveT call)
      change Fourteen.left (col e.j c i.val q).death = Fourteen.left (col e.j c i.val t).death + 1 at drop
      obtain ⟨k,v,vq,pos,there,cost⟩ := ih _ (older.trans_eq date) q rfl (early.trans cap) was (by omega) (by omega) (by omega)
      exact ⟨k,v,vq.trans early,pos,there,by omega⟩
    have held : supportsAt (cells (atCol e.j c i.val q)) r := by
      by_contra no
      refine call (.inr (.inr (.inl ⟨r,no,.inl ?_,.inr (.inl ?_)⟩)))
      · have kind : (cells (atCol e.j c i.val q)).center.kind = .germ := was.1
        have place : (cells (atCol e.j c i.val q)).center.addr.val = i.val := was.2
        have old : Gap15.stopAt e.j.s ≤ (cells (atCol e.j c i.val q)).center.age.val := by
          change Gap15.stopAt e.j.s ≤ aged e c i q; omega
        unfold Control.covered protectedNow
        rw [kind,place]
        rintro (h|⟨h,_⟩|⟨⟨_,h⟩,_⟩|⟨_,_,h|h⟩)
        · exact Kind.noConfusion h.1
        · cases r <;> simp [Kind.extension] at h
        · exact Kind.noConfusion h
        · exact old.not_gt h
        · exact inside h
      · rw [show (atCol e.j c i.val q).center.2.kind = .germ from was.1]; decide
    obtain ⟨k,pos,there,near',_⟩ := mate was (by omega) (by omega) held
    exact ⟨k,q,early,pos,there,by omega⟩

/-- The whole home stood. -/
theorem lateRow (cap : t ≤ byFinish (installed g).plan e.j.n) (on : here e c i t) (old : e.j.s.U-2 ≤ aged e c i t) (l : Address e.j.s) :
    ∃ v ≤ t, here e c l v ∧ Gap15.stopAt e.j.s < aged e c l v := by
  have fund := (Gap15.affordable (s:=e.j.s) (huge g)).fit
  have ages := stages e.j.s
  have depth : Gap15.stopAt e.j.s + 10200000000*e.j.s.Q = e.j.s.U := by
    have : Gap15.stopAt e.j.s = e.j.s.U - 10200000000*e.j.s.Q := rfl
    omega
  have far : (l.val-i.val).natAbs ≤ 5*e.j.s.Q := by
    have a := i.2; have b := l.2
    rw [Set.mem_Ico] at a b
    omega
  suffices ∀ n : ℕ, ∀ l : Address e.j.s, (l.val-i.val).natAbs = n → n ≤ 5*e.j.s.Q →
      ∃ v ≤ t, here e c l v ∧ e.j.s.U-2 ≤ aged e c l v + 270*n by
    obtain ⟨v,vt,there,big⟩ := this _ l rfl far
    exact ⟨v,vt,there,by omega⟩
  intro n
  induction n with
  | zero =>
    intro l h _
    obtain rfl : l = i := Subtype.ext (by omega)
    exact ⟨t,le_rfl,on,by omega⟩
  | succ n ih =>
    intro l h room
    have li := i.2; have ll := l.2
    rw [Set.mem_Ico] at li ll
    let r : Bool := decide (i.val < l.val)
    have sr : (i.val < l.val ∧ sign r = 1) ∨ (l.val < i.val ∧ sign r = -1) := by
      by_cases h' : i.val < l.val
      · exact .inl ⟨h',by simp [r,h',sign]⟩
      · exact .inr ⟨by omega,by simp [r,h',sign]⟩
    let k : Address e.j.s := ⟨l.val - sign r,by rw [Set.mem_Ico]; omega⟩
    have kv : k.val = l.val - sign r := rfl
    obtain ⟨v,vt,there,big⟩ := ih k (by omega) (by omega)
    obtain ⟨a,ha⟩ : ∃ a, a = min (aged e c k v) (e.j.s.U-2) := ⟨_,rfl⟩
    obtain ⟨w,wv,here',ages'⟩ := lateDown (a:=a) seed space (vt.trans cap) there (by rw [ha]; exact lt_min (by omega) (by omega)) (ha ▸ min_le_left _ _)
    have a1 : a ≤ e.j.s.U-2 := ha ▸ min_le_right _ _
    have a2 : e.j.s.U-2 ≤ a+270*n := by rw [ha]; rcases min_choice (aged e c k v) (e.j.s.U-2) with h|h <;> rw [h] <;> omega
    clear ha
    obtain ⟨m,z,zw,pos,at',cost⟩ := lateBeside (r:=r) seed space (wv.trans (vt.trans cap)) here' (by omega) (by omega)
      (by unfold germEnd; rw [kv]; rcases sr with ⟨x,y⟩|⟨x,y⟩
          · have : r = true := by simp [r,x]
            rw [this] at y ⊢; simp only [ite_true]; omega
          · have : r = false := decide_eq_false (by omega)
            rw [this] at y ⊢; simp only [Bool.false_eq_true,ite_false]; omega)
    obtain rfl : m = l := Subtype.ext (pos.trans (by rw [kv]; ring))
    exact ⟨z,zw.trans (wv.trans vt),at',by omega⟩
end
#print axioms lateRow

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
