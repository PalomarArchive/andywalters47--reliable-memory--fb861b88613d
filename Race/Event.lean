module

public import Race.Stage

/-! §21.11. What stops the growth of a home, read as an event: a run with more digits stands near by, or a bit is 1
where the round wants 0. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m x y : Address e.j.s} {r D : Bool} {a b q s t u T : Time} {L : Life e} {S v w d X ρ : ℕ} {y₀ : ℤ}

/-- A run with more than ρ digits near c, at the date u or a little before. -/
def Taller (e : Round g) (c : ℤ) (ρ : ℕ) (u : Time) : Prop :=
  ∃ (l : Run e) (a : Time), (l.n:Time) ≤ a ∧ a ≤ l.stop ∧ a ≤ u ∧ u ≤ a + (7500*l.size:ℕ)*e.j.s.high ∧ ρ < sizeRank l.size ∧ |l.L.c - c| ≤ ((armOf e (4^ρ)+armOf e (21*l.size)+6:ℕ):ℤ)*e.j.s.B

/-- A call against a cell with the bit 1 comes from a run with more digits. -/
theorem Life.called (seed : Seeded) (cap : u + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (ok : L.sound u)
    (mid : |L.c - e.x| ≤ 63*big (installed g).plan e.j.n) (st : stands L.round L.c i u) (rv : rival (atCol e.j L.c i.val u))
    (size : (face e L.c i u).size = w) (bit : (face e L.c i u).bit = true) (far : dist e.j i ≤ w) (_pos : 1 ≤ w) :
    Taller e L.c (sizeRank w) u := by
  have capT : u ≤ e.stop := le_self_add.trans cap
  obtain ⟨r,att⟩ := foreignBid seed g L.round L.c u capT ok i st rv
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have call : challengedHere (sprouts (atCol e.j L.c i.val u)) r := att.call
  obtain ⟨_,wish,_,_,off,shift,_,mine,_⟩ := call
  obtain ⟨germ,grow,rest⟩ := mine
  obtain ⟨c',k,near',on,eq⟩ := caller (e:=e) (y:=body e.j L.c i.val) (u:=u) (r:=r) germ
  -- the home of the caller lies in the window
  have B0 : (0:ℤ) < e.j.s.B := by exact_mod_cast (limits e.j.s).2.1
  have bigQ : (big (installed g).plan e.j.n:ℤ) = (e.j.s.Q:ℤ)*e.j.s.B := by exact_mod_cast (limits e.j.s).1
  have wide : 23*(e.j.M.B:ℤ) ≤ big (installed g).plan e.j.n := by
    exact_mod_cast (Eleven.step (installed g).plan.large e.j.n).bigW
  have house : housed e c' := by
    intro z
    have h1 : body e.j c' z.val - body e.j c' k.val = (z.val-k.val)*e.j.s.B := by unfold body; ring
    have h2 : body e.j L.c i.val - L.c = (i.val-center e.j.s)*e.j.s.B := by unfold body; ring
    have pz := z.property
    have pk := k.property
    have pi' : i.val ∈ Set.Ico (-(2*(e.j.s.Q:ℤ))) (3*(e.j.s.Q:ℤ)) := i.property
    rw [Set.mem_Ico] at pz pk pi'
    have a1 : |body e.j c' z.val - body e.j c' k.val| ≤ 5*big (installed g).plan e.j.n := by
      rw [h1,abs_mul,abs_of_pos B0,bigQ,←mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ B0.le
      rw [abs_le]; omega
    have a2 : 2*|body e.j L.c i.val - L.c| ≤ 5*big (installed g).plan e.j.n + 2*e.j.s.B := by
      rw [h2,abs_mul,abs_of_pos B0,bigQ,←mul_assoc,←mul_assoc,←add_mul]
      refine mul_le_mul_of_nonneg_right ?_ B0.le
      have : |i.val-center e.j.s| = (dist e.j i:ℤ) := Int.abs_eq_natAbs _
      rw [this]
      unfold dist center; omega
    have B1 : (e.j.s.B:ℤ) = e.j.M.B := rfl
    unfold near
    rw [abs_le] at a1 mid
    rw [abs_lt] at near'
    have a3 := abs_le.mp (le_refl |body e.j L.c i.val - L.c|)
    omega
  have capU := capT
  have wish' : (col e.j c' k.val u).sprout.wish (!r) = .germ := by
    rw [←eq]; exact wish
  obtain ⟨o,ou,uo,was,step,bids⟩ := wished seed house capU on wish'
  obtain ⟨l,sp⟩ := origin seed house ((add_le_add_left ou _).trans cap) was bids
  have turn := turns was step on
  have far' := bids.far
  have late := bids.late
  have wideX : 400000000*(face e c' k o).size ≤ e.j.s.plan.R*(face e c' k o).size := Nat.mul_le_mul_right _ large
  have size' : (face e c' k u).size = (face e c' k o).size := by
    rcases turn.size with ⟨_,q⟩|q
    · have := sp.passed; omega
    · exact q
  have small : (face e c' k o).size ≤ l.size := by
    rcases sp.shows with h|h
    · omega
    · exact h.1
  have bsize : ((sprouts (atCol e.j L.c i.val u)).side r).size.val = (face e c' k u).size :=
    congrArg (fun x => x.core.val.size.val) eq
  have asize : (sprouts (atCol e.j L.c i.val u)).center.size.val = (face e L.c i u).size := rfl
  have akind : (sprouts (atCol e.j L.c i.val u)).center.kind = .germ := att.call.1
  have abit : (sprouts (atCol e.j L.c i.val u)).center.dominant = (face e L.c i u).bit := rfl
  have rank : sizeRank (face e c' k u).size ≤ sizeRank l.size := sizeRank_mono (size'.trans_le small)
  have more : sizeRank w < sizeRank l.size := by
    rcases rest with weak|⟨_,_,priv⟩
    · rw [akind] at weak; exact absurd weak (lt_irrefl _)
    rcases priv with lg|⟨p1,_⟩
    · unfold Fourteen.larger at lg
      rw [asize,bsize,size] at lg
      omega
    · rw [abit,bit] at p1; exact Bool.noConfusion p1
  have stop : 2*u ≤ 2*(l.stop:Time) := by
    refine le_trans ?_ (le_self_add.trans sp.room)
    refine mul_le_mul_of_nonneg_left (uo.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) zero_le
  refine ⟨l,u,sp.early.trans ou,le_of_mul_le_mul_left stop two_pos,le_rfl,le_self_add,more,?_⟩
  rw [sp.place]
  have B1 : (e.j.s.B:ℤ) = e.j.M.B := rfl
  have h1 : body e.j c' k.val = c' + (k.val-center e.j.s)*e.j.s.B := rfl
  have h2 : body e.j L.c i.val = L.c + (i.val-center e.j.s)*e.j.s.B := rfl
  have k1 : |(k.val-center e.j.s)*(e.j.s.B:ℤ)| ≤ armOf e (21*l.size)*e.j.s.B := by
    rw [abs_mul,abs_of_pos B0]
    refine mul_le_mul_of_nonneg_right ?_ B0.le
    have : dist e.j k ≤ armOf e (21*l.size) := dist_arm (by omega)
    rw [show |k.val-center e.j.s| = (dist e.j k:ℤ) from Int.abs_eq_natAbs _]
    exact_mod_cast this
  have k2 : |(i.val-center e.j.s)*(e.j.s.B:ℤ)| ≤ armOf e (4^(sizeRank w))*e.j.s.B := by
    rw [abs_mul,abs_of_pos B0]
    refine mul_le_mul_of_nonneg_right ?_ B0.le
    rw [show |i.val-center e.j.s| = (dist e.j i:ℤ) from Int.abs_eq_natAbs _]
    exact_mod_cast dist_arm (far.trans (sizeRank_le.mp (le_refl (sizeRank w))).le)
  push_cast
  rw [abs_le] at k1 k2 ⊢
  rw [abs_lt,h1,h2,←B1] at near'
  constructor <;> linarith [k1.1,k1.2,k2.1,k2.2,near'.1,near'.2]

/-- The run of a whole home at a date. -/
theorem Life.runAt (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ a) (cap : a ≤ e.stop) (ok : L.sound a) :
    ∃ j : Run e, j.L = L ∧ (j.n:Time) ≤ a ∧ a < j.stop ∧ j.size = (L.tag a).width ∧
      (j.part ≠ .wait → j.bit = (face e L.c L.m a).bit) := by
  have n1 : L.b+1 ≤ ⌊a⌋₊ := Nat.le_floor lo
  have n2 : (⌊a⌋₊:Time) ≤ a := Nat.floor_le zero_le
  have fl : ⌊((⌊a⌋₊:ℕ):Time)⌋₊ = ⌊a⌋₊ := Nat.floor_natCast _
  obtain ⟨j,jL,jn,inn,v,p,parts,bit⟩ := L.partAt seed n1 (n2.trans cap) (ok.earlier n2)
  have age : L.age (⌊a⌋₊:ℕ) = L.age a := Run.ageGrid L fl
  have data : e.j.h (body e.j L.c L.m.val) (⌊a⌋₊:ℕ) = e.j.h (body e.j L.c L.m.val) a := sameGrid _ fl
  have tag : L.tag (⌊a⌋₊:ℕ) = L.tag a := congrArg (fun x => stamp (e.j.cell x).2.core.val) data
  have bitSame : (face e L.c L.m (⌊a⌋₊:ℕ)).bit = (face e L.c L.m a).bit := congrArg (fun x => (e.j.cell x).2.core.val.dominant) data
  refine ⟨j,jL,(Nat.cast_le.mpr jn).trans n2,?_,?_,fun h => (bit h).trans bitSame⟩
  · by_contra! late
    have inn' : j.L.age a < j.part.upto j.tag := by rw [jL,←age]; exact inn
    by_cases some : ∃ N, j.Ends N
    · have eq : j.stop = Nat.find some := dite_eq_left some
      obtain ⟨h1,_,_,h4⟩ := Nat.find_spec some
      rw [←eq] at h1 h4
      have := Run.agesTo seed j.L (Nat.cast_le.mpr h1) late cap (by rw [jL]; exact ok)
      omega
    · have eq : j.stop = j.n+j.most := dite_eq_right some
      have := j.within seed ((Nat.cast_le.mpr jn).trans n2) cap (by rw [jL]; exact ok) inn'.le
      refine absurd (late.trans this) (not_le.mpr ?_)
      rw [eq,Run.high_eq]
      unfold Run.most
      have h0 : 1 ≤ upper e.j.s.plan.R e.j.n := by have := high_one e; rw [Run.high_eq] at this; exact_mod_cast this
      have h1 : 1 ≤ e.j.s.plan.R*j.size := by 
        have h2 : 400000000*1 ≤ e.j.s.plan.R*j.size := Nat.mul_le_mul (huge g) (j.length seed).2.2
        omega
      exact_mod_cast Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) h0) _
  · rw [←tag]
    have pos := p.pos
    have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v (huge g)
    rcases parts with ⟨_,h,early⟩|⟨_,h,early⟩|⟨_,h,_⟩
    · rw [h]; exact (p.early (by rw [p.span_gate]; omega)).symm
    · rw [h]; exact (p.early early).symm
    · exact h

/-- A home with ρ digits inside a stage with the bit 1, other than c. -/
def Loud (e : Round g) (c : ℤ) (X ρ : ℕ) (s : Time) : Prop :=
  ∃ (M : Life e) (a : Time), (↑(M.b+1):Time) ≤ a ∧ a ≤ s ∧ s ≤ a + (200*(e.j.s.plan.R*4^ρ):ℕ)*e.j.s.high ∧ M.sound a ∧
    (M.tag a).start < M.age a ∧ sizeRank (M.tag a).width = ρ ∧ (face e M.c M.m a).bit = true ∧ M.c ≠ c ∧
    |M.c - c| ≤ ((X*4^ρ:ℕ):ℤ)*e.j.s.B ∧ |M.c - c| ≤ ((armOf e (4^ρ)+armOf e (21*4^ρ)+6:ℕ):ℤ)*e.j.s.B

theorem pow_rank (pos : 1 ≤ w) : 4^(sizeRank w) ≤ 4*w := by
  obtain ⟨n,hn⟩ : ∃ n, sizeRank w = n+1 := Nat.exists_eq_succ_of_ne_zero fun z => by
    have := sizeRank_le.mp z.le
    rw [pow_zero] at this; omega
  have : ¬sizeRank w ≤ n := by omega
  rw [sizeRank_le,not_lt] at this
  rw [hn,pow_succ]; omega

/-- What a foe is. -/
theorem Foe.is (seed : Seeded) (cap : s ≤ e.stop) (pos : 1 ≤ w) (foe : Foe e c y₀ s w)
    (near₀ : |y₀ - c| ≤ ((armOf e w+6:ℕ):ℤ)*e.j.s.B) :
    Turny e c 91 w s ∨ Loud e c 91 (sizeRank w) s ∨ Taller e c (sizeRank w) s := by
  have B0 := (unitB e).1
  have big : 10^30*4^(sizeRank w) ≤ e.j.s.plan.R*4^(sizeRank w) := Nat.mul_le_mul_right _ (vast' g)
  have r1 := sizeRank_le.mp (le_refl (sizeRank w))
  have r2 := pow_rank pos
  obtain ⟨st,other⟩ := foe
  have scale (A C : ℕ) (h : A ≤ C) : (A:ℤ)*e.j.s.B ≤ (C:ℤ)*e.j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast h) B0.le
  have span (M : ℤ) (k : Address e.j.s) : |body e.j M k.val - M| = (dist e.j k:ℤ)*e.j.s.B := by
    have : body e.j M k.val - M = (k.val-center e.j.s)*e.j.s.B := by unfold body; ring
    rw [this,abs_mul,abs_of_pos B0,show |k.val-center e.j.s| = (dist e.j k:ℤ) from Int.abs_eq_natAbs _]
  have near' : |y₀ - c| ≤ ((w+6:ℕ):ℤ)*e.j.s.B :=
    near₀.trans (scale _ _ (Nat.add_le_add_right (armOf_le w) 6))
  have tight (M : ℤ) (k : Address e.j.s) (n : ℕ) (hk : dist e.j k ≤ n) (h : |body e.j M k.val - c| ≤ ((armOf e w+6:ℕ):ℤ)*e.j.s.B) :
      |M - c| ≤ ((armOf e (4^(sizeRank w))+armOf e n+6:ℕ):ℤ)*e.j.s.B := by
    have h1 := span M k
    have h2 := scale _ _ (dist_arm hk)
    have h4 := scale _ _ (armOf_mono (e:=e) r1.le)
    push_cast at h2 h4 h ⊢
    have h3 := abs_le.mp h1.le
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1,h.2,h3.1,h3.2]
  have join (M : ℤ) (k : Address e.j.s) (C : ℕ) (hk : dist e.j k + (w+6) ≤ C) (h : |body e.j M k.val - c| ≤ ((w+6:ℕ):ℤ)*e.j.s.B) :
      |M - c| ≤ (C:ℤ)*e.j.s.B := by
    have h1 := span M k
    have h2 := scale _ _ hk
    push_cast at h2 h ⊢
    have h3 := abs_le.mp h1.le
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1,h.2,h3.1,h3.2]
  obtain ⟨M,k,a,v,rfl,on,tr,kind⟩ := st
  · have ne : M.c ≠ c := fun h => other ⟨k,by rw [h],h ▸ on⟩
    have sp := tr.span
    have capA := tr.before.trans cap
    obtain ⟨l,lL,l1,l2,l3,_⟩ := M.runAt seed tr.lo capA tr.sound
    by_cases more : sizeRank w < sizeRank (M.tag a).width
    · refine .inr (.inr ⟨l,a,l1,l2.le,tr.before,by rw [l3]; exact tr.soon,by rw [l3]; exact more,?_⟩)
      rw [lL,l3]
      exact tight M.c k _ (by omega) near₀
    have W : (M.tag a).width < 4^(sizeRank w) := sizeRank_le.mp (not_lt.mp more)
    have near₁ := join M.c k (91*w) (by omega) near'
    rcases kind with h|⟨ed,h⟩|⟨ed,h,bit⟩
    · exact (more h).elim
    · refine .inl ⟨M,k,a,v,tr,ed,?_,by omega,near₁⟩
      have s1 := tr.size
      have s2 := (sizeRank_mono s1)
      have pos' : 1 ≤ 50*(M.tag a).width := by
        have := tr.phase.pos; have := tr.phase.lo; omega
      have s3 := pow_rank pos'
      have s4 : 4^(sizeRank w) ≤ 4^(sizeRank (50*(M.tag a).width)+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at s4
      omega
    · refine .inr (.inl ⟨M,a,tr.lo,tr.before,tr.soon.trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by omega)) zero_le) _),tr.sound,?_,h.symm,bit,ne,near₁.trans (scale _ _ (by omega)),
        tight M.c k (21*4^(sizeRank w)) (by omega) near₀⟩)
      have := tr.phase.after
      unfold Life.edge at ed
      omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
