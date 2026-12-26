module

public import Race.Zone

/-! §21.9, §21.11. A cell which bids after its home was lost still stands for a run of that home: the one in which the
home was lost. Its size has at most as many digits, and with as many the bit is the bit of that run. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b t u v w T : Time}

theorem Turns.mono {R : ℕ} {G H : Face → Prop} {x y : Face} (h : Turns R G x y) (GH : ∀ z, G z → H z) : Turns R H x y :=
  {h with bit := h.bit.imp id (Or.imp id fun ⟨z,p,q⟩ => ⟨z,GH z p,q⟩)}

variable {L : Life e}

/-- The frame of the fall of a home whose center is old. -/
theorem Life.framed (seed : Seeded) {n D : ℕ} {w : Time} (F : Falls L n D w) (cap : (↑(n+1):Time) ≤ e.stop) (capW : w ≤ e.stop)
    (lo : (↑(L.b+1):Time) ≤ w) (core : ∀ s : Time, (↑(L.b+1):Time) ≤ s → s ≤ w → here e L.c L.m s)
    (old : 59000000 ≤ ageAt e L.c L.m w) :
    ∃ a v, a + 5*e.j.s.high = (↑(n+1):Time) ∧ Frame L n a v ∧
      w ≤ (↑(n+1):Time) + (Frame.S L a:Time)*slack e.j.s ∧ ageAt e L.c L.m w ≤ L.age a + 5*(Frame.S L a+1) := by
  have H := high_one e
  generalize hA : ageAt e L.c L.m w = A at *
  have lng := L.long seed lo capW (core w lo le_rfl) (by change 68 ≤ ageAt e L.c L.m w; omega)
  change (L.b:Time) + (65*ageAt e L.c L.m w:ℕ)*e.j.s.high ≤ w at lng
  rw [hA] at lng
  have dr : drain e.j.s = 267*e.j.s.high := by unfold drain; rw [show p₁ = 132 by rfl]; norm_num
  have slk : slack e.j.s = 269*e.j.s.high := by unfold slack; rw [dr]; ring
  have A1 : (59000000:Time) ≤ A := by exact_mod_cast old
  have base : (L.b:Time) + 1 + 5*e.j.s.high ≤ (↑(n+1):Time) := by
    have soon := F.soon
    rw [dr] at soon
    push_cast at lng
    rcases F.born with h|h
    · rify at lng h A1 H ⊢
      nlinarith
    · rify at lng h A1 H soon ⊢
      nlinarith
  have five : 5*e.j.s.high ≤ (↑(n+1):Time) := le_add_self.trans base
  refine ⟨(↑(n+1):Time) - 5*e.j.s.high,?_⟩
  have aT : (↑(n+1):Time) - 5*e.j.s.high + 5*e.j.s.high = (↑(n+1):Time) := tsub_add_cancel_of_le five
  generalize (↑(n+1):Time) - 5*e.j.s.high = a at aT ⊢
  have loA : (↑(L.b+1):Time) ≤ a := by
    refine le_of_add_le_add_right (a:=5*e.j.s.high) (le_trans ?_ aT.symm.le)
    rw [Nat.cast_succ]; exact base
  have H0 : 0 < e.j.s.high := zero_lt_one.trans_le H
  have less (c : Time) (h : c < 5) : a + c*e.j.s.high < (↑(n+1):Time) := by
    rw [←aT]; exact add_lt_add_right (mul_lt_mul_of_pos_right h H0) _
  have aT' : a < (↑(n+1):Time) := by simpa using less 0 (by norm_num)
  have capA := aT'.le.trans cap
  have okA := F.whole a aT'
  obtain ⟨_,_,f,v,_,tag,p,_⟩ := L.view seed loA capA okA
  rw [←tag] at p
  have p1 := p.pos
  have p2 := p.lo
  have p3 := p.hi
  have p4 := p.past
  have p5 := p.after
  have DS : D ≤ Frame.S L a := by
    have s3 := less 3 (by norm_num)
    obtain ⟨i,dist,st⟩ := F.cell (a + 3*e.j.s.high) (by rw [←aT]; exact le_of_eq (by ring)) s3
    have ok := F.whole _ s3
    have cap3 := s3.le.trans cap
    have := (L.ages seed (loA.trans le_self_add) cap3 ok st).2.2
    obtain ⟨_,few⟩ := L.few seed loA le_self_add cap3 ok (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) p
    unfold Frame.S
    rcases few with ⟨_,_,_,q,_⟩|⟨_,_,_,q,_⟩
    · have := q.hi; omega
    · omega
  have soon : w ≤ (↑(n+1):Time) + (Frame.S L a:Time)*slack e.j.s := F.soon.trans (add_le_add_right
    (mul_le_mul (Nat.cast_le.mpr DS) (by rw [dr,slk]; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le zero_le) _)
  have near' : A ≤ L.age a + 5*(Frame.S L a+1) := by
    rcases le_total w a with h|h
    · have := Run.agesTo seed L lo h capA okA
      change ageAt e L.c L.m w ≤ _ at this
      omega
    · have := hereSlows (L.home L.m).inside (Frame.S L a+1) w capW h (fun s hs => core s (loA.trans hs.1) hs.2) (by
        refine soon.trans ?_
        rw [←aT,slk]; push_cast
        rify at H ⊢; nlinarith)
      change _ ≤ ageAt e L.c L.m a + _ 
      omega
  refine ⟨v,aT,⟨loA,(less 4 (by norm_num)).le,aT.symm.le,cap,F.whole,p,?_⟩,soon,near'⟩
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  unfold Frame.S at near'
  rcases Nat.eq_zero_or_pos (L.tag a).start with zero|pos
  · have := L.firstStage seed loA capA okA p zero
    omega
  · rcases p4 with p4|p4 <;> omega

/-- §21.11. A cell which bids in a home which is lost. -/
theorem Life.speaksLost (seed : Seeded) (cap : t ≤ e.stop) (no : ¬L.sound t) (b : Bids e.j.s.plan.R (face e L.c k t) (dist e.j k))
    {q : ℕ → Time} {z : ℕ → Address e.j.s} (line : Line₀ e L.c r (dist e.j k) q z) (last : q (dist e.j k) = t)
    (zk : z (dist e.j k) = k)
    (lo : (↑(L.b+1):Time) ≤ q 0) (core : ∀ s : Time, (↑(L.b+1):Time) ≤ s → s ≤ q 0 → here e L.c L.m s) :
    ∃ j : Run e, Speaks j L.c k t := by
  have H := high_one e
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have ratio : 2*e.j.s.high ≤ 3*e.j.s.low := (limits e.j.s).2.2.2.2
  have slk : slack e.j.s = 269*e.j.s.high := by
    unfold slack drain; rw [show p₁ = 132 by rfl]; push_cast; ring
  have mids (i : Address e.j.s) (h : dist e.j i = 0) : i = L.m :=
    Subtype.ext (by have := L.zero; have := L.born.mid; unfold dist at *; omega)
  obtain ⟨x0,xd,xa⟩ := line.span (Nat.zero_le _) le_rfl
  rw [last,Nat.sub_zero] at xd
  rw [last] at x0
  rw [last,zk,Nat.sub_zero,mids (z 0) (line.far 0 (Nat.zero_le _))] at xa
  change (face e L.c k t).age ≤ _ at xa
  have far := b.far
  have late := b.late
  have soon := b.soon
  have wideX : 400000000*(face e L.c k t).size ≤ e.j.s.plan.R*(face e L.c k t).size := Nat.mul_le_mul_right _ large
  have capW := x0.trans cap
  obtain ⟨n,D,Tt,F⟩ := L.falls seed cap no capW core
  obtain ⟨a,v,aT,Fr,first,near'⟩ := L.framed seed F (Tt.trans cap) capW lo core (by omega)
  obtain ⟨w1,w2,w3⟩ := Fr.widths
  have big := Fr.big
  have hS : Frame.S L a = 3*(L.tag a).width := rfl
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  have aT' : a ≤ (↑(n+1):Time) := le_self_add.trans aT.le
  have at' : a ≤ t := aT'.trans Tt
  have aTs : a < (↑(n+1):Time) := (lt_add_of_pos_right a (by have := zero_lt_one.trans_le H; positivity)).trans_eq aT
  have okA := F.whole a aTs
  have capA := at'.trans cap
  generalize hN : 20000*Frame.S L a = N at *
  -- the center stands up to w
  have coreW : ∀ s, a ≤ s → s ≤ max (q 0) a → ∀ i, dist e.j i = 0 → here e L.c i s := by
    intro s lo' hi i zero
    rw [mids i zero]
    rcases le_max_iff.mp hi with h|h
    · exact core s (Fr.lo.trans lo') h
    · obtain rfl := le_antisymm h lo'
      exact (L.core seed Fr.lo capA okA).mark
  -- earlier there is no cell far out
  have before : ∀ s, q 0 ≤ s → s < a → ∀ i, dist e.j i = 7*Frame.S L a+1 → ¬here e L.c i s := by
    intro s qs sa i out on
    have los := lo.trans qs
    have oks := okA.earlier sa.le
    have sts := L.core seed los (sa.le.trans capA) oks
    have okq := okA.earlier (qs.trans sa.le)
    have grown := spanMarch (e:=L.round) seed capA okA (L.core seed lo capW okq) (qs.trans sa.le) (11*dist e.j k) (by
      change a ≤ q 0 + _*(25*e.j.s.high)
      refine at'.trans (xd.trans (add_le_add_right ?_ _))
      rw [slk]; push_cast
      have : (0:Time) ≤ dist e.j k := zero_le
      rify at this H ⊢; nlinarith [mul_nonneg this (by linarith : (0:ℝ) ≤ (e.j.s.high:ℝ))])
    change L.age a ≤ ageAt e L.c L.m (q 0) + _ at grown
    have lng := L.long seed lo capW (core _ lo le_rfl) (by change 68 ≤ ageAt e L.c L.m (q 0); omega)
    change (L.b:Time) + (65*ageAt e L.c L.m (q 0):ℕ)*e.j.s.high ≤ q 0 at lng
    have st := L.stand i on (le_trans (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (by omega : 4096*dist e.j i ≤ 65*ageAt e L.c L.m (q 0))) zero_le) _) lng) qs)
    have := (L.ages seed los (sa.le.trans capA) oks st).2.2
    obtain ⟨_,_,f,_,book,_⟩ := L.view seed Fr.lo capA okA
    have mono := centerMonotone (e:=L.round) seed capA okA book L.born.mid sts sa.le
    have e1 : sizeAt L.round L.c L.m s = (L.tag s).width := (stampWidth _).symm
    have e2 : sizeAt L.round L.c L.m a = (L.tag a).width := (stampWidth _).symm
    rw [e1,e2] at mono
    omega
  -- a cell as old as k does not come from a center born later
  have young (l : Address e.j.s) (m : ℕ) (hm : max (q 0) a + (m:Time)*(e.j.s.low/4) ≤ t) (h : ageAt e L.c l t ≤ m)
      (age : ageAt e L.c k t ≤ ageAt e L.c l t) : False := by
    have : m ≤ 1614*dist e.j k := by
      rw [←Nat.cast_le (α:=Time)]
      have h1 : (m:Time)*(e.j.s.low/4) ≤ (dist e.j k:Time)*slack e.j.s := by
        have := (add_le_add_left (le_max_left (q 0) a) _).trans (hm.trans xd)
        exact le_of_add_le_add_left this
      rw [slk] at h1
      push_cast
      rify at h1 H ratio ⊢
      have : (0:ℝ) < e.j.s.low := by linarith
      have : (0:ℝ) ≤ dist e.j k := Nat.cast_nonneg _
      refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < (e.j.s.low:ℝ)/4)
      nlinarith
    change (face e L.c k t).age ≤ _ at age
    change ageAt e L.c l t ≤ m at h
    omega
  have onk : here e L.c k t := by
    have := line.on _ le_rfl
    rwa [last,zk] at this
  have pspan := Fr.phase.span
  have pbefore := Fr.phase.before
  have pafter := Fr.phase.after
  by_cases zone : L.age a ≤ (L.tag a).start + Frame.S L a + 1 ∨ (L.tag a).limit ≤ L.age a + 1 + N
  · -- near the turn of a stage nobody bids
    exfalso
    obtain ⟨ω,o1,o2,o3,base⟩ := Fr.turning seed hN.symm zone
    have wideω : 400000000*ω ≤ e.j.s.plan.R*ω := Nat.mul_le_mul_right ω large
    have more : e.j.s.plan.R*(7*Frame.S L a+1) = 7*(e.j.s.plan.R*Frame.S L a) + e.j.s.plan.R := by ring
    have wideS : 400000000*Frame.S L a ≤ e.j.s.plan.R*Frame.S L a := Nat.mul_le_mul_right _ large
    subst hN
    obtain ⟨_,_,_,all⟩ := aftermath seed L.home cap Fr.span Fr.tight (by omega)
      (J:=fun m x => Turning ω (20000*Frame.S L a) (20000*Frame.S L a+2*Frame.S L a+20) m x ∧ m ≤ 20000*Frame.S L a)
      (fun s h1 h2 i h3 h4 => (base s h1 h2 i h3 h4).imp id fun h => ⟨h,Nat.zero_le _⟩)
      (fun m x h => h.1.2.1)
      (fun m x y lt h step => ⟨h.1.next lt (by omega) step,lt⟩)
      (fun m x h h1 h2 => by
        obtain ⟨⟨_,_,_,_,h3⟩,h4⟩ := h
        rw [more] at h1 h2
        omega)
      line first last at' (le_max_right _ _) coreW before
    rcases all k le_rfl onk with ⟨m,_,⟨h1,h2,h3,h4,h5⟩,h6⟩|⟨m,hm,h⟩
    · rw [h1] at far late soon
      omega
    · exact young k m hm h le_rfl
  push Not at zone
  obtain ⟨open',closed⟩ := zone
  -- in the middle of the stage
  let J : ℕ → Face → Prop := fun m x => Staged (L.tag a).start (L.tag a).limit v (face e L.c L.m a).bit N (L.age a - Frame.S L a)
    (L.age a + 1) m x ∧ ((L.tag a).gate ≤ L.age a - Frame.S L a + 1 → x.size = (L.tag a).width)
  have wideS : e.j.s.plan.R*(7*Frame.S L a+1) = 21*(e.j.s.plan.R*(L.tag a).width) + e.j.s.plan.R := by rw [hS]; ring
  have down : e.j.s.plan.R*v ≤ e.j.s.plan.R*(L.tag a).width := Nat.mul_le_mul_left _ w2
  subst hN
  obtain ⟨_,upto,_,all⟩ := aftermath seed L.home cap Fr.span Fr.tight (by omega) (J:=J)
    (fun s h1 h2 i h3 h4 => by
      obtain ⟨p,q,o⟩ := Fr.staged seed open' closed h1 h2 i h3 h4
      exact ⟨p,q,o⟩)
    (fun m x h => by have := h.1.1.2.2.2.1; omega)
    (fun m x y lt h step => by
      refine ⟨h.1.next (by omega) (by omega) lt (step.mono fun z ⟨m,hm,p⟩ => ⟨m,hm,p.1⟩),fun gate => ?_⟩
      obtain ⟨⟨⟨h1,h2,_,h3,_⟩,_⟩,h4⟩ := h
      rcases step.size with ⟨_,due⟩|same
      · rw [h1,h2] at due
        unfold Stamp.gate at gate
        omega
      · exact same.trans (h4 gate))
    (fun m x h h1 h2 => by
      obtain ⟨⟨⟨h3,h4,_,h5,h6,h7⟩,_⟩,_⟩ := h
      rw [wideS] at h1
      omega)
    line first last at' (le_max_right _ _) coreW before
  rcases all k le_rfl onk with ⟨m,mN,⟨⟨⟨h1,h2,_,h3,h4,_⟩,h5⟩,h6⟩⟩|⟨m,hm,h⟩
  swap
  · exact (young k m hm h le_rfl).elim
  have bits (l : Address e.j.s) (n' : dist e.j l ≤ dist e.j k) (onl : here e L.c l t) (age : ageAt e L.c k t ≤ ageAt e L.c l t) :
      (face e L.c l t).bit = (face e L.c L.m a).bit := by
    rcases all l n' onl with ⟨m,_,h⟩|⟨m,hm,h⟩
    · exact h.1.1.2.2.1
    · exact (young l m hm h age).elim
  -- the run in which the home was lost
  have an : a ≤ n := by
    have : a + 1 ≤ (n:Time) + 1 := by
      rw [←Nat.cast_succ]
      refine le_trans (add_le_add_right ?_ a) aT.le
      rify at H ⊢; linarith
    exact le_of_add_le_add_right this
  have nT : (n:Time) < (↑(n+1):Time) := by exact_mod_cast Nat.lt_succ_self n
  have okN := F.whole n nT
  have capN := (nT.le.trans Tt).trans cap
  obtain ⟨_,few⟩ := L.few seed Fr.lo an capN okN (nT.le.trans Fr.tight) Fr.phase
  obtain ⟨_,s',f',p',w',bit'⟩ := few.resolve_right (by omega)
  have upN := Run.agesTo seed L Fr.lo an capN okN
  obtain ⟨j,rfl,jn,up,v',p'',cases,bit⟩ := L.partAt seed (Nat.cast_le.mp (Fr.lo.trans an)) capN okN
  have vv : v' = v := by
    have := p''.span
    have := p'.span
    exact Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large : 0 < e.j.s.plan.R) (by omega)
  subst vv
  have jt : (j.n:Time) ≤ n := Nat.cast_le.mpr jn
  have bitj (h : j.part ≠ .wait) : j.bit = (face e j.L.c j.L.m a).bit := (bit h).trans (bit' (by omega))
  have js : v' ≤ j.size := by
    have := p'.lo
    rcases cases with ⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩ <;> omega
  have never : ¬∃ N, j.Ends N := by
    rintro ⟨N,_,capN',okN',late⟩
    rcases Nat.lt_or_ge n N with h|h
    · exact F.gone (okN'.earlier (Nat.cast_le.mpr h))
    · have := Run.agesTo seed j.L (u:=N) (by exact_mod_cast (by assumption : j.L.b+1 ≤ N)) (Nat.cast_le.mpr h) capN okN
      omega
  have room : 2*(t+10*e.j.s.high) + (e.j.s.plan.R*j.size:ℕ)*e.j.s.high ≤ 2*(j.stop:Time) := by
    have eq : j.stop = j.n+j.most := dite_eq_right never
    have inn := j.within seed jt capN okN up.le
    rw [eq]
    unfold Run.most
    have small : (2500*Frame.S j.L a:ℕ) + 20 ≤ e.j.s.plan.R*j.size := by
      have : 400000000*j.size ≤ e.j.s.plan.R*j.size := Nat.mul_le_mul_right _ large
      omega
    have upto := upto.trans (add_le_add_left an _)
    generalize e.j.s.plan.R*j.size = W at inn small ⊢
    have small : ((2500*Frame.S j.L a:ℕ):Time) + 20 ≤ W := by exact_mod_cast small
    generalize ((2500*Frame.S j.L a:ℕ):Time) = Z at small upto
    push_cast at inn ⊢
    rw [←Run.high_eq]
    rify at inn upto small H ⊢
    nlinarith
  have gate : (j.L.tag a).gate = (j.L.tag a).start + e.j.s.plan.R*v'/10 := by
    unfold Stamp.gate; rw [pspan,Nat.add_sub_cancel_left]
  have gate' : (j.L.tag n).gate = (j.L.tag a).gate := by unfold Stamp.gate; rw [s',f']
  rw [h1] at late
  refine ⟨j,rfl,(jt.trans nT.le).trans Tt,room,?_,?_⟩
  · rw [h1,h2,pspan,Nat.add_sub_cancel_left]
    rcases h5 with h5|h5
    · rw [h5] at late; omega
    · rwa [pspan,Nat.add_sub_cancel_left] at h5
  rcases cases with ⟨_,h,h'⟩|⟨p,h,h'⟩|⟨p,h,h'⟩
  · left
    rw [h]
    by_contra! more
    have := Nat.mul_le_mul_left e.j.s.plan.R more
    rw [show e.j.s.plan.R*(4*(face e j.L.c k t).size) = 4*(e.j.s.plan.R*(face e j.L.c k t).size) by ring,Nat.mul_succ] at this
    omega
  · right
    refine ⟨?_,by rw [p]; simp,fun l n' onl age => (bits l n' onl age).trans (bitj (by rw [p]; simp)).symm⟩
    rw [h]
    by_contra! more
    have := Nat.mul_le_mul_left e.j.s.plan.R more
    rw [Nat.mul_succ] at this
    omega
  · right
    refine ⟨?_,by rw [p]; simp,fun l n' onl age => (bits l n' onl age).trans (bitj (by rw [p]; simp)).symm⟩
    by_cases counted : (j.L.tag a).gate ≤ j.L.age a - Frame.S j.L a + 1
    · rw [h6 counted,h,w' (by omega)]
    · refine le_trans ?_ js
      by_contra! more
      have := Nat.mul_le_mul_left e.j.s.plan.R more
      rw [Nat.mul_succ] at this
      omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.framed
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.speaksLost
