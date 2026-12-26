module

public import Race.Victim

/-! §21.11, the law on losses. A home which is lost is lost to a run of another home near it, which has more digits, or as
many and the better bit. The run of the other home began before, and it lasts for a while after. -/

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

theorem rank_le {m n : ℕ} (h : m ≤ 2*n+1) : sizeRank m ≤ sizeRank n + 1 := by
  rw [sizeRank_le,pow_succ]
  have := sizeRank_le.mp (le_refl (sizeRank n))
  omega

theorem rank_four {m n : ℕ} (pos : 0 < m) (h : 4*m ≤ n) : sizeRank m < sizeRank n := by
  by_contra! no
  have hn := sizeRank_le.mp no
  have hs : sizeRank m ≠ 0 := by
    intro z
    have := sizeRank_le.mp z.le
    rw [pow_zero] at this; omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hs
  have : ¬sizeRank m ≤ s := by omega
  rw [sizeRank_le] at this
  rw [hs,Nat.succ_eq_add_one,pow_succ] at hn
  omega

/-- The most that an arm of a home with n cells can reach. -/
def armOf (e : Round g) (n : ℕ) : ℕ := min n (5*e.j.s.Q/2)

theorem dist_cap (i : Address e.j.s) : dist e.j i ≤ 5*e.j.s.Q/2 := by
  have := i.property
  rw [Set.mem_Ico] at this
  unfold dist center
  omega

theorem dist_arm {n : ℕ} (h : dist e.j i ≤ n) : dist e.j i ≤ armOf e n := le_min h (dist_cap i)
theorem armOf_le (n : ℕ) : armOf e n ≤ n := min_le_left _ _
theorem armOf_mono {m n : ℕ} (h : m ≤ n) : armOf e m ≤ armOf e n := min_le_min_right _ h

/-- The caller, a germ of some home near by. -/
theorem callerAt {y : ℤ} {r : Bool} (germ : ((sight e.j y u).side r).2.kind = .germ) :
    ∃ (c' : ℤ) (k : Address e.j.s), |body e.j c' k.val - y| < 2*(e.j.M.B:ℤ) ∧ here e c' k u ∧
      ((sight e.j y u).side r).2 = col e.j c' k.val u ∧ Ten.nearSide e.j.M.B y r (body e.j c' k.val) := by
  rcases actualSide e.j y u r with blank|⟨z,near',_,eq⟩
  · rw [blank] at germ
    exact Kind.noConfusion germ
  have hz : body e.j (home e.j z (e.j.data z u).core.val.addr) (e.j.data z u).core.val.addr.val = z := own e.j z _
  refine ⟨home e.j z (e.j.data z u).core.val.addr,(e.j.data z u).core.val.addr,?_,?_,?_,by rw [hz]; exact near'⟩
  · rw [hz,abs_lt]
    unfold Ten.nearSide at near'
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at near' <;> omega
  · rw [eq] at germ
    unfold here markedAt
    rw [hz]
    exact ⟨germ,rfl⟩
  · unfold col
    rw [hz]
    exact eq

theorem caller {y : ℤ} {r : Bool} (germ : ((sight e.j y u).side r).2.kind = .germ) :
    ∃ (c' : ℤ) (k : Address e.j.s), |body e.j c' k.val - y| < 2*(e.j.M.B:ℤ) ∧ here e c' k u ∧
      ((sight e.j y u).side r).2 = col e.j c' k.val u := by
  obtain ⟨c',k,h1,h2,h3,_⟩ := callerAt germ
  exact ⟨c',k,h1,h2,h3⟩

/-- §21.11. Who takes a home from its run. -/
theorem Run.cutAt (seed : Seeded) {j : Run e} (_nt : (j.n:Time) ≤ t) (ts : t ≤ j.stop)
    (cap : t + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (mid : |j.L.c - e.x| ≤ 63*big (installed g).plan e.j.n)
    (no : ¬j.L.sound t) :
    ∃ (l : Run e) (n : ℕ), (↑(n+1):Time) ≤ t ∧ j.n < n+1 ∧ (l.n:Time) ≤ (↑(n+1):Time) ∧
      2*(↑(n+1):Time) + (e.j.s.plan.R*l.size:ℕ)*e.j.s.high ≤ 2*(l.stop:Time) ∧
      |j.L.c - l.L.c| ≤ ((armOf e j.size + armOf e l.size + 2:ℕ):ℤ)*e.j.s.B ∧
      (sizeRank j.size < sizeRank l.size ∨ sizeRank j.size = sizeRank l.size ∧ j.bit = false ∧ l.bit = true) ∧
      (∀ s : Time, s < (↑(n+1):Time) → j.L.sound s) ∧ ¬j.L.sound (↑(n+1):Time) ∧ l.L.c ≠ j.L.c := by
  have H := high_one e
  have capT : t ≤ e.stop := le_self_add.trans cap
  obtain ⟨i,n,u,r,le,whole,gone,less,soon,att⟩ := j.L.struck seed capT no
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have jn : j.n < n+1 := by
    by_contra! h
    exact gone (j.ok.earlier (Nat.cast_le.mpr h))
  have nT : (n:Time) < (↑(n+1):Time) := by exact_mod_cast Nat.lt_succ_self n
  have st : stands j.L.round j.L.c i u := att.old
  -- the victim
  have victim : 0 < (face e j.L.c i u).size ∧ j.size ≤ 2*(face e j.L.c i u).size + 1 ∧ dist e.j i ≤ j.size ∧
      ((10*(face e j.L.c i u).age + 40960*(face e j.L.c i u).size ≤ 9*(face e j.L.c i u).start + (face e j.L.c i u).stop ∨
          9*(face e j.L.c i u).start + (face e j.L.c i u).stop + 40960*(face e j.L.c i u).size ≤ 10*(face e j.L.c i u).age) →
        10*(face e j.L.c i u).age + 212925*dist e.j i < 10*(face e j.L.c i u).stop →
        j.size = (face e j.L.c i u).size ∧ (j.bit = false ∨ j.bit = (face e j.L.c i u).bit)) := by
    have big' : max u n < (↑(n+1):Time) := max_lt less nT
    have nn : (j.n:Time) ≤ max u n := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp jn)).trans (le_max_right _ _)
    have okm := whole _ big'
    have capm := (big'.le.trans le).trans capT
    exact j.victim seed nn capm okm (j.unended nn capm okm (big'.trans_le (le.trans ts))) (le_max_left _ _)
      (big'.le.trans soon) st
  obtain ⟨v0,v1,v2,v3⟩ := victim
  have call : challengedHere (sprouts (atCol e.j j.L.c i.val u)) r := att.call
  obtain ⟨_,wish,_,_,off,shift,⟨_,line⟩,mine,_⟩ := call
  obtain ⟨germ,grow,rest⟩ := mine
  obtain ⟨c',k,near',on,eq,side⟩ := callerAt (e:=e) (y:=body e.j j.L.c i.val) (u:=u) (r:=r) germ
  -- the home of the caller lies in the window
  have B0 : (0:ℤ) < e.j.s.B := by exact_mod_cast (limits e.j.s).2.1
  have bigQ : (big (installed g).plan e.j.n:ℤ) = (e.j.s.Q:ℤ)*e.j.s.B := by exact_mod_cast (limits e.j.s).1
  have wide : 23*(e.j.M.B:ℤ) ≤ big (installed g).plan e.j.n := by
    exact_mod_cast (Eleven.step (installed g).plan.large e.j.n).bigW
  have house : housed e c' := by
    intro z
    have h1 : body e.j c' z.val - body e.j c' k.val = (z.val-k.val)*e.j.s.B := by unfold body; ring
    have h2 : body e.j j.L.c i.val - j.L.c = (i.val-center e.j.s)*e.j.s.B := by unfold body; ring
    have pz := z.property
    have pk := k.property
    have pi' : i.val ∈ Set.Ico (-(2*(e.j.s.Q:ℤ))) (3*(e.j.s.Q:ℤ)) := i.property
    rw [Set.mem_Ico] at pz pk pi'
    have a1 : |body e.j c' z.val - body e.j c' k.val| ≤ 5*big (installed g).plan e.j.n := by
      rw [h1,abs_mul,abs_of_pos B0,bigQ,←mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ B0.le
      rw [abs_le]; omega
    have a2 : 2*|body e.j j.L.c i.val - j.L.c| ≤ 5*big (installed g).plan e.j.n + 2*e.j.s.B := by
      rw [h2,abs_mul,abs_of_pos B0,bigQ,←mul_assoc,←mul_assoc,←add_mul]
      refine mul_le_mul_of_nonneg_right ?_ B0.le
      have : |i.val-center e.j.s| = (dist e.j i:ℤ) := Int.abs_eq_natAbs _
      rw [this]
      unfold dist center; omega
    have B1 : (e.j.s.B:ℤ) = e.j.M.B := rfl
    unfold near
    rw [abs_le] at a1 mid
    rw [abs_lt] at near'
    have a3 := abs_le.mp (le_refl |body e.j j.L.c i.val - j.L.c|)
    omega
  have capU : u ≤ e.stop := (less.le.trans le).trans capT
  have wish' : (col e.j c' k.val u).sprout.wish (!r) = .germ := by
    rw [←eq]; exact wish
  obtain ⟨o,ou,uo,was,step,bids⟩ := wished seed house capU on wish'
  have oT : o ≤ t := ou.trans (less.le.trans le)
  obtain ⟨l,sp⟩ := origin seed house ((add_le_add_left oT _).trans cap) was bids
  have turn := turns was step on
  have far := bids.far
  have late := bids.late
  have wideX : 400000000*(face e c' k o).size ≤ e.j.s.plan.R*(face e c' k o).size := Nat.mul_le_mul_right _ large
  have size : (face e c' k u).size = (face e c' k o).size := by
    rcases turn.size with ⟨_,q⟩|q
    · have := sp.passed; omega
    · exact q
  have small : (face e c' k o).size ≤ l.size := by
    rcases sp.shows with h|h
    · omega
    · exact h.1
  -- what the rule compares
  have bsize : ((sprouts (atCol e.j j.L.c i.val u)).side r).size.val = (face e c' k u).size :=
    congrArg (fun x => x.core.val.size.val) eq
  have bbit : ((sprouts (atCol e.j j.L.c i.val u)).side r).dominant = (face e c' k u).bit :=
    congrArg (fun x => x.core.val.dominant) eq
  have asize : (sprouts (atCol e.j j.L.c i.val u)).center.size.val = (face e j.L.c i u).size := rfl
  have abit : (sprouts (atCol e.j j.L.c i.val u)).center.dominant = (face e j.L.c i u).bit := rfl
  have akind : (sprouts (atCol e.j j.L.c i.val u)).center.kind = .germ := att.call.1
  have rank : sizeRank (face e c' k u).size ≤ sizeRank l.size := sizeRank_mono (size.trans_le small)
  refine ⟨l,n,le,jn,?_,?_,?_,?_,whole,gone,fun same => ?_⟩
  · exact sp.early.trans (ou.trans less.le)
  · refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ zero_le) _) sp.room
    refine soon.trans ((add_le_add_left uo _).trans ?_)
    have : 0 ≤ e.j.s.high := zero_le
    rify at this ⊢; linarith
  · rw [sp.place]
    have B1 : (e.j.s.B:ℤ) = e.j.M.B := rfl
    have h1 : body e.j c' k.val = c' + (k.val-center e.j.s)*e.j.s.B := rfl
    have h2 : body e.j j.L.c i.val = j.L.c + (i.val-center e.j.s)*e.j.s.B := rfl
    have k1 : |(k.val-center e.j.s)*(e.j.s.B:ℤ)| ≤ armOf e l.size*e.j.s.B := by
      rw [abs_mul,abs_of_pos B0]
      refine mul_le_mul_of_nonneg_right ?_ B0.le
      have : dist e.j k ≤ armOf e l.size := dist_arm (by omega)
      rw [show |k.val-center e.j.s| = (dist e.j k:ℤ) from Int.abs_eq_natAbs _]
      exact_mod_cast this
    have k2 : |(i.val-center e.j.s)*(e.j.s.B:ℤ)| ≤ armOf e j.size*e.j.s.B := by
      rw [abs_mul,abs_of_pos B0]
      refine mul_le_mul_of_nonneg_right ?_ B0.le
      rw [show |i.val-center e.j.s| = (dist e.j i:ℤ) from Int.abs_eq_natAbs _]
      exact_mod_cast dist_arm v2
    push_cast
    rw [abs_le] at k1 k2 ⊢
    rw [abs_lt,h1,h2,←B1] at near'
    constructor <;> linarith [k1.1,k1.2,k2.1,k2.2,near'.1,near'.2]
  · rcases rest with weak|⟨_,open',priv⟩
    · rw [akind] at weak; exact absurd weak (lt_irrefl _)
    by_cases dw : dwarfed (sprouts (atCol e.j j.L.c i.val u)).center ((sprouts (atCol e.j j.L.c i.val u)).side r)
    · left
      have := dw.2
      rw [asize,bsize] at this
      have := rank_le v1
      omega
    have off := off.resolve_right dw
    have shift := shift.resolve_right dw
    have cost : shiftCost (sprouts (atCol e.j j.L.c i.val u)).center = 212925*dist e.j i := by
      have := center_eq (e:=e) st.mark
      change 75*(p₂+1)*_ = _
      rw [show (centerDist (sprouts (atCol e.j j.L.c i.val u)).center.toCell).toNat = dist e.j i from this]
      rfl
    rw [cost] at shift
    obtain ⟨s1,s2⟩ := v3 off shift
    rcases priv with lg|⟨p1,p2,p3⟩
    · left
      unfold Fourteen.larger at lg
      rw [asize,bsize] at lg
      rw [s1]; omega
    · unfold Fourteen.larger at p3
      rw [asize,bsize] at p3
      rw [abit] at p1
      rw [bbit] at p2
      rcases lt_or_ge (sizeRank j.size) (sizeRank l.size) with h|h
      · exact .inl h
      right
      refine ⟨by rw [s1] at h ⊢; omega,by rcases s2 with s2|s2; exact s2; exact s2.trans p1,?_⟩
      rcases sp.shows with q|⟨_,_,q⟩
      · have := rank_four (by omega) q
        rw [size] at p3 rank
        rw [s1] at h
        omega
      · rcases turn.bit with b|b|⟨x,⟨w,wd,won,rfl⟩,lo,_,b⟩
        · rw [←q k le_rfl was le_rfl,←b]; exact p2
        · omega
        · rw [←q w wd won lo,←b]; exact p2
  · rw [sp.place] at same
    have B0 : (0:ℤ) < e.j.s.B := B0
    have h1 : body e.j c' k.val = c' + (k.val-center e.j.s)*e.j.s.B := rfl
    have h2 : body e.j j.L.c i.val = j.L.c + (i.val-center e.j.s)*e.j.s.B := rfl
    have hk : ((sprouts (atCol e.j j.L.c i.val u)).side r).addr.val = k.val :=
      (congrArg (fun x => x.core.val.addr.val) eq).trans on.2
    have hi : (sprouts (atCol e.j j.L.c i.val u)).center.addr.val = i.val := st.mark.2
    refine line ?_
    rw [hk,hi]
    unfold Ten.nearSide at side
    rw [h1,h2,same,show (e.j.M.B:ℤ) = e.j.s.B from rfl] at side
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true,sign] at side ⊢
    · have a1 : 0 < (i.val-k.val)*(e.j.s.B:ℤ) := by linarith [side.1,side.2]
      have a2 : 0 < ((k.val-i.val)+2)*(e.j.s.B:ℤ) := by linarith [side.1,side.2]
      have := (mul_pos_iff_of_pos_right B0).mp a1
      have := (mul_pos_iff_of_pos_right B0).mp a2
      omega
    · have a1 : 0 < (k.val-i.val)*(e.j.s.B:ℤ) := by linarith [side.1,side.2]
      have a2 : 0 < ((i.val-k.val)+2)*(e.j.s.B:ℤ) := by linarith [side.1,side.2]
      have := (mul_pos_iff_of_pos_right B0).mp a1
      have := (mul_pos_iff_of_pos_right B0).mp a2
      omega

theorem Run.cut (seed : Seeded) {j : Run e} (nt : (j.n:Time) ≤ t) (ts : t ≤ j.stop)
    (cap : t + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (mid : |j.L.c - e.x| ≤ 63*big (installed g).plan e.j.n)
    (no : ¬j.L.sound t) :
    ∃ (l : Run e) (n : ℕ), (↑(n+1):Time) ≤ t ∧ j.n < n+1 ∧ (l.n:Time) ≤ (↑(n+1):Time) ∧
      2*(↑(n+1):Time) + (e.j.s.plan.R*l.size:ℕ)*e.j.s.high ≤ 2*(l.stop:Time) ∧
      |j.L.c - l.L.c| ≤ ((armOf e j.size + armOf e l.size + 2:ℕ):ℤ)*e.j.s.B ∧
      (sizeRank j.size < sizeRank l.size ∨ sizeRank j.size = sizeRank l.size ∧ j.bit = false ∧ l.bit = true) := by
  obtain ⟨l,n,h1,h2,h3,h4,h5,h6,_,_,_⟩ := j.cutAt seed nt ts cap mid no
  exact ⟨l,n,h1,h2,h3,h4,h5,h6⟩

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Run.cut
