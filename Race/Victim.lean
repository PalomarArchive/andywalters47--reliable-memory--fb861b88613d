module

public import Race.Origin

/-! §21.9, §21.11. The other side of a loss: what the lost cell showed when it was called, against the run of its home. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b t u v w T : Time}

/-- The first loss of a home, with a call to which it answered a short time before. -/
theorem Life.struck {L : Life e} (seed : Seeded) (cap : t ≤ e.stop) (no : ¬L.sound t) :
    ∃ (i : Address e.j.s) (n : ℕ) (u : Time) (r : Bool), (↑(n+1):Time) ≤ t ∧ (∀ s : Time, s < (↑(n+1):Time) → L.sound s) ∧
      ¬L.sound (↑(n+1):Time) ∧ u < (↑(n+1):Time) ∧ (↑(n+1):Time) ≤ u + 5*e.j.s.high ∧ Attack L.round L.c i u r := by
  obtain ⟨i,q,n,le,s,_⟩ := firstFall (e:=L.round) seed L.home cap no
  have capT := le.trans cap
  have whole : ∀ s : Time, s < (↑(n+1):Time) → L.sound s := fun s h => Pressure.steady.until (e:=L.round) (by assumption : StartLoss L.round L.c i q n).first h
  have lat := takenAway s.step s.old.1 s.exit
  obtain ⟨q',arm⟩ := someArm i
  obtain ⟨a,span,all,_⟩ := s.cuts (e:=L.round) seed L.home capT arm
  change a + 2*e.j.s.high ≤ (↑(n+1):Time) at span
  have was : here e L.c i n := by
    have := s.old.mark
    unfold here markedAt Stage.data at this ⊢
    have same : e.j.h (body e.j L.c i.val) q = e.j.h (body e.j L.c i.val) n := s.same
    change (e.j.cell (e.j.h (body e.j L.c i.val) q)).2.kind = _ ∧ (e.j.cell (e.j.h (body e.j L.c i.val) q)).2.core.val.addr.val = _ at this
    rwa [same] at this
  have diff : e.j.h (body e.j L.c i.val) (↑(n+1:ℕ)) ≠ e.j.h (body e.j L.c i.val) n := by
    intro h
    have : (e.j.data (body e.j L.c i.val) (↑(n+1:ℕ))).kind = .germ := by
      unfold Stage.data; rw [h]; exact was.1
    exact Kind.noConfusion (this.symm.trans lat)
  have on : e.j.present (body e.j L.c i.val) n := ((installed g).present _ _).mpr
    (was.1.trans_ne (by decide : Kind.germ ≠ .vac))
  have space : inner (installed g).plan e.j.n e.x (body e.j L.c i.val) := (L.home i).inside
  obtain ⟨o,lo,soon,_,_,step⟩ := beforeSwitch' e.waiting.1 space
    ((capT.trans e.time).trans le_self_add) (switchAt (j:=e.j) diff) on
  have late : a ≤ o := by
    refine le_of_add_le_add_right (a:=e.j.s.high) (le_trans ?_ soon.le)
    refine le_trans (add_le_add_right ?_ a) span
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have st := all o late lo
  have out : timerOut (atCol e.j L.c i.val o) = none := by
    by_contra timer
    have early := lo.le.trans capT
    have low : below e.j.s e.stop := earlyStop g e (seed g e.j) (room1024 e)
    have young := localAge (seed g e.j) e.waiting.1 ((early.trans e.time).trans le_self_add)
      (low.back early) (nearGuard (L.home i)).belt (Eq.mpr (congrArg Kind.live st.1) (by decide))
    have no : ¬ending (sight e.j (body e.j L.c i.val) o) := by
      intro cut
      have atEnd : (e.j.data (body e.j L.c i.val) o).core.val.age.val = e.j.s.U-1 := cut.1
      have := stages e.j.s
      omega
    exact Kind.noConfusion ((carry step st.1 timer no).symm.trans lat)
  obtain ⟨u,uo,ou,r,att⟩ := surface seed g L.round L.c o (lo.le.trans capT) (whole o lo) i st out
  refine ⟨i,n,u,r,le,whole,fun ok => ?_,uo.trans_lt lo,?_,att⟩
  · exact Kind.noConfusion ((ok.stay (e:=L.round) seed capT s.old s.before.le le_rfl).1.symm.trans lat)
  · refine soon.le.trans ((add_le_add_left (show o ≤ u + 4*e.j.s.high from ou.le) _).trans_eq ?_)
    ring

namespace Run
variable {j : Run e}

/-- What the center shows during a run. -/
theorem now (seed : Seeded) (nt : (j.n:Time) ≤ t) (cap : t ≤ e.stop) (ok : j.L.sound t) (inn : j.L.age t < j.part.upto j.tag) :
    ∃ v, Phase e.j.s.plan.R (j.L.age t) (j.L.tag t) v ∧
      (j.part = .wait ∧ j.size = v ∧ j.L.age t < (j.L.tag t).start + e.j.s.plan.R*v/40 ∧ j.bit = false ∨
        j.part = .first ∧ j.size = v ∧ (j.L.tag t).start + e.j.s.plan.R*v/40 ≤ j.L.age t ∧ j.L.age t + 1 < (j.L.tag t).gate ∨
        j.part = .last ∧ j.size = (j.L.tag t).width ∧ (j.L.tag t).gate ≤ j.L.age t + 1) ∧
      (j.part ≠ .wait → j.bit = (face e j.L.c j.L.m t).bit) := by
  have lo : (↑(j.L.b+1):Time) ≤ t := (Nat.cast_le.mpr j.lo).trans nt
  have st₀ := j.L.core seed (by exact_mod_cast j.lo) j.cap j.ok
  obtain ⟨O,st,f,v,book,tag,p,ph⟩ := j.L.view seed lo cap ok
  have was : j.tag = Stamp.series e.j.s.plan.R f (j.L.age j.n) := book j.n nt j.L.m st₀
  have before := agesTo seed j.L (by exact_mod_cast j.lo) nt cap ok
  obtain ⟨w,q,sw⟩ := j.seen seed
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*w ≤ e.j.s.plan.R*w := Nat.mul_le_mul_right w large
  have pos := q.pos
  have span := q.span
  have age₀ := j.age
  change j.L.age j.n = j.part.from j.tag at age₀
  have less : j.L.age t < j.tag.limit := by
    cases h : j.part <;> rw [h] at inn
    · change _ < j.tag.start + _ at inn; omega
    · change _ < j.tag.start + _ - 1 at inn; omega
    · exact inn
  have less' := less
  rw [was] at less'
  obtain ⟨x,y⟩ := Stamp.forward before less'
  rw [←tag] at p x y
  rw [←was] at x y
  have ps := p.span
  have same : v = w := Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large : 0 < e.j.s.plan.R) (by omega)
  subst same
  refine ⟨v,p,?_,fun no => ?_⟩
  · cases h : j.part <;> rw [h] at inn age₀ sw
    · refine .inl ⟨rfl,sw (by simp),?_,by unfold bit; rw [h]⟩
      change _ < j.tag.start + _ at inn
      rw [span,Nat.add_sub_cancel_left] at inn
      omega
    · refine .inr (.inl ⟨rfl,sw (by simp),?_,?_⟩)
      · change _ = j.tag.start + _ at age₀
        rw [span,Nat.add_sub_cancel_left] at age₀
        omega
      · change _ < j.tag.gate - 1 at inn
        have : (j.L.tag t).gate = j.tag.gate := by unfold Stamp.gate; rw [x,y]
        omega
    · refine .inr (.inr ⟨rfl,?_,?_⟩)
      · change _ = j.tag.gate - 1 at age₀
        unfold size
        rw [tag,was]
        rw [was] at age₀
        exact (congrArg Stamp.width (Stamp.persist before less' (by omega))).symm
      · change _ = j.tag.gate - 1 at age₀
        have : (j.L.tag t).gate = j.tag.gate := by unfold Stamp.gate; rw [x,y]
        omega
  · have e1 : j.bit = (face e j.L.c j.L.m j.n).bit := by
      unfold bit
      cases h : j.part
      · exact (no h).elim
      · rfl
      · rfl
    rw [e1]
    refine (tally.bit (e:=j.L.round) O seed j.L.born.mid st₀ nt ?_ less).symm
    change j.tag.start < j.L.age j.n
    cases h : j.part <;> rw [h] at age₀
    · exact (no h).elim
    · change _ = j.tag.start + _ at age₀; omega
    · change _ = j.tag.start + _ - 1 at age₀; omega

/-- Before its stop a run is not over. -/
theorem unended (nt : (j.n:Time) ≤ t) (cap : t ≤ e.stop) (ok : j.L.sound t) (less : t < (j.stop:Time)) :
    j.L.age t < j.part.upto j.tag := by
  by_contra! late
  have fl : (⌊t⌋₊:Time) ≤ t := Nat.floor_le zero_le
  have E : j.Ends ⌊t⌋₊ := ⟨j.lo.trans (Nat.le_floor nt),fl.trans cap,ok.earlier fl,by
    rw [ageGrid j.L (Nat.floor_natCast _)]; exact late⟩
  have some : ∃ N, j.Ends N := ⟨_,E⟩
  have eq : j.stop = Nat.find some := dite_eq_left some
  have := (Nat.cast_le.mpr (eq.trans_le (Nat.find_min' some E))).trans fl
  exact this.not_gt less

/-- The cell i of a home was called at the date u, not long before T. Its size and its bit against those of the run. -/
theorem victim (seed : Seeded) (nT : (j.n:Time) ≤ T) (cap : T ≤ e.stop) (ok : j.L.sound T) (inn : j.L.age T < j.part.upto j.tag)
    (uT : u ≤ T) (soon : T ≤ u + 5*e.j.s.high) (st : stands j.L.round j.L.c i u) :
    0 < (face e j.L.c i u).size ∧ j.size ≤ 2*(face e j.L.c i u).size + 1 ∧ dist e.j i ≤ j.size ∧
      ((10*(face e j.L.c i u).age + 40960*(face e j.L.c i u).size ≤ 9*(face e j.L.c i u).start + (face e j.L.c i u).stop ∨
          9*(face e j.L.c i u).start + (face e j.L.c i u).stop + 40960*(face e j.L.c i u).size ≤ 10*(face e j.L.c i u).age) →
        10*(face e j.L.c i u).age + 212925*dist e.j i < 10*(face e j.L.c i u).stop →
        j.size = (face e j.L.c i u).size ∧ (j.bit = false ∨ j.bit = (face e j.L.c i u).bit)) := by
  have okU := ok.earlier uT
  have capU := uT.trans cap
  have lo := Life.after seed capU okU st
  obtain ⟨O,_,f,v,book,tag,p,_⟩ := j.L.view seed lo capU okU
  rw [←tag] at p
  obtain ⟨below,above,far⟩ := j.L.ages seed lo capU okU st
  obtain ⟨ages,few⟩ := j.L.few seed lo uT cap ok soon p
  obtain ⟨v',p',cases,bit⟩ := j.now seed nT cap ok inn
  have first := j.L.firstStage seed lo capU okU p
  have upT := agesTo seed j.L lo uT cap ok
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  have wide' : 400000000*v' ≤ e.j.s.plan.R*v' := Nat.mul_le_mul_right v' large
  have pos := p.pos
  have span := p.span
  have plo := p.lo
  have phi := p.hi
  have early := p.early
  have after := p.after
  have before := p.before
  have pos' := p'.pos
  have span' := p'.span
  have after' := p'.after
  have phi' := p'.hi
  have R0 : 0 < e.j.s.plan.R := lt_of_lt_of_le (by norm_num) large
  have gate : (j.L.tag u).gate = (j.L.tag u).start + e.j.s.plan.R*v/10 := by
    unfold Stamp.gate; rw [span,Nat.add_sub_cancel_left]
  have gate' : (j.L.tag T).gate = (j.L.tag T).start + e.j.s.plan.R*v'/10 := by
    unfold Stamp.gate; rw [span',Nat.add_sub_cancel_left]
  have hage : ageAt e j.L.c i u = (face e j.L.c i u).age := rfl
  rw [hage] at below above
  by_cases ent : (j.L.tag u).start < (face e j.L.c i u).age
  · obtain ⟨s,τ,young,old⟩ := j.L.entered seed lo capU okU st p ent
    rw [hage] at young old
    have sizes : v ≤ (face e j.L.c i u).size ∧ (j.L.tag u).width ≤ 2*(face e j.L.c i u).size+1 := by
      by_cases h : (face e j.L.c i u).age + 1 < (j.L.tag u).gate
      · rw [young h]; omega
      · rw [old (by omega)]; omega
    rw [s,τ]
    rcases few with ⟨less,x,y,q,w,b⟩|⟨a1,a2,a3,a4,a5,a6⟩
    · have vv : v' = v := Nat.eq_of_mul_eq_mul_left R0 (by have := q.span; omega)
      subst vv
      refine ⟨by omega,?_,?_,fun off shift => ?_⟩
      · rcases cases with ⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩ <;> omega
      · by_cases h : j.L.age u + 1 < (j.L.tag u).gate
        · have := early h
          have := q.lo
          rcases cases with ⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩ <;> omega
        · have := w (by omega)
          rcases cases with ⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩ <;> omega
      · rcases off with off|off
        · have h : (face e j.L.c i u).age + 1 < (j.L.tag u).gate := by omega
          have z := young h
          rcases cases with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3⟩
          · exact ⟨h2.trans z.symm,.inl h4⟩
          · refine ⟨h2.trans z.symm,.inr ((bit (by rw [h1]; simp)).trans ((b (by omega)).trans ?_))⟩
            exact (j.L.bit seed lo capU okU st (by omega)).symm
          · omega
        · have h : (j.L.tag u).gate ≤ (face e j.L.c i u).age + 1 := by omega
          have z := old h
          rcases cases with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3⟩
          · omega
          · omega
          · refine ⟨h2.trans ((w (by omega)).trans z.symm),.inr ((bit (by rw [h1]; simp)).trans ((b (by omega)).trans ?_))⟩
            exact (j.L.bit seed lo capU okU st (by omega)).symm
    · have vv : v' = (j.L.tag u).width := Nat.eq_of_mul_eq_mul_left R0 (by omega)
      subst vv
      rcases cases with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3⟩
      · refine ⟨by omega,by omega,by omega,fun off shift => ⟨?_,.inl h4⟩⟩
        rcases off with off|off
        · omega
        · exact h2.trans (old (by omega)).symm
      · omega
      · omega
  · -- the cell has not entered the stage, which has just begun
    have w0 : (j.L.tag u).width = v := by
      by_contra no
      have : (j.L.tag u).gate ≤ j.L.age u + 1 := not_lt.mp fun h => no (early h)
      omega
    have same : (face e j.L.c i u).size = v ∧
        (10*(face e j.L.c i u).age + 212925*dist e.j i < 10*(face e j.L.c i u).stop → True) := by
      refine ⟨?_,fun _ => trivial⟩
      rcases Nat.eq_zero_or_pos (j.L.tag u).start with zero|pos0
      · have := first zero
        have mine : stamp (col e.j j.L.c i.val u).core.val = Stamp.series e.j.s.plan.R f (ageAt e j.L.c i u) := book u le_rfl i st
        have a0 : ageAt e j.L.c i u = 0 := by rw [hage]; omega
        obtain ⟨g1,g2,g3⟩ := j.L.legal seed capU okU st
        rw [a0] at mine
        have raw' : stamp (col e.j j.L.c i.val u).core.val = rawStamp (col e.j j.L.c i.val u).core.val :=
          ite_eq_right (by change (face e j.L.c i u).age ≠ (face e j.L.c i u).stop; omega)
        rw [this]
        exact congrArg Stamp.width (raw'.symm.trans mine)
      · exact (j.L.behind seed lo capU okU st p (by rw [hage]; omega) pos0 (by rw [hage]; omega)).1
    rw [same.1]
    rcases few with ⟨less,x,y,q,w,b⟩|⟨a1,a2,a3,a4,a5,a6⟩
    · have vv : v' = v := Nat.eq_of_mul_eq_mul_left R0 (by have := q.span; omega)
      subst vv
      rcases cases with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3⟩
      · exact ⟨by omega,by omega,by omega,fun _ _ => ⟨h2,.inl h4⟩⟩
      · omega
      · omega
    · omega

end Run
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.struck
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Run.now
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Run.unended
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Run.victim
