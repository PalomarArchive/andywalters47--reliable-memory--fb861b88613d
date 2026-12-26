module

public import Race.Wave

/-! §§13.2, 15.6, 15.12. The home turns into a colony: the step from one date to the next. -/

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
variable {g : Goal} {e : Round g} {c x y z w : ℤ} {d r : Bool} {β : Option Bool} {p n N m v u s b a k j q : ℕ}

section
variable (E : Eve e c d β p n N) (H : Tide e c d β n m) (nm : n ≤ m) (mN : m ≤ N)
include E H nm mN

omit E H nm mN in
/-- The neighbors of a germ of the colony: the next one to the center, or held cells. -/
theorem Tide.near (_E : Eve e c d β p n N) (H : Tide e c d β n m) (_nm : n ≤ m) (_mN : m ≤ N) (I : within e x) (h : (at' e c x m).kind = .germ) (r : Bool) (Y : spot e (x+sign r)) :
    x ≠ 0 ∧ x+sign r = Row.inr x ∨ Rest e c d β (x+sign r) m ∧ x.natAbs+1 = (x+sign r).natAbs := by
  rcases sideways x r with ⟨z,eq,_⟩|⟨z,eq,a⟩
  · exact .inl ⟨z,eq⟩
  · refine .inr ⟨H.held _ Y ?_,a⟩
    refine ⟨x,I,by omega,?_,h⟩
    by_cases o : x = 0
    · exact .inl o
    right
    rcases lt_or_gt_of_ne o with h|h
    · rw [Int.sign_eq_neg_one_of_neg h]
      refine (Int.sign_eq_neg_one_of_neg ?_).symm
      cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at a ⊢ <;> omega
    · rw [Int.sign_eq_one_of_pos h]
      refine (Int.sign_eq_one_of_pos ?_).symm
      cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at a ⊢ <;> omega

/-- One call of a member. -/
theorem Tide.member (I : within e x) (D : Done e c d n x b m) (act : Follows (atCol e.j c (center e.j.s + x) m) (at' e c x u)) :
    Body e c d x u ∧ 1 ≤ (at' e c x u).marchWait.val ∧
      131*(at' e c x u).core.val.age.val + 132 + (at' e c x m).marchWait.val ≤
        131*(at' e c x m).core.val.age.val + 133 + (at' e c x u).marchWait.val ∧
      Fourteen.left (at' e c x m).death ≤ Fourteen.left (at' e c x u).death + 1 ∧
      ((∀ r, within e (x+sign r) → Body e c d (x+sign r) m ∧ siblings (at' e c x m).core.val (at' e c (x+sign r) m).core.val r ∧
        (at' e c (x+sign r) m).core.val.age.val < e.j.s.U-1) → Fourteen.left (at' e c x u).death = 264) ∧
      (∀ r, within e (x+sign r) → siblings (at' e c x m).core.val (at' e c (x+sign r) m).core.val r → (at' e c x u).wish r ≠ .member) :=
    memberCall (β:=β) (v:=u) D.body I (E.safe I.spot) (E.finish mN) act (D.young E H mN) ((by omega : 2 ≤ 200).trans (D.rest E H)) D.wait
      fun r J => (H.either E J nm).imp (fun h => (H.state E J h).1) fun h => by
        obtain ⟨_,B⟩ := H.done E J nm h
        exact ⟨B.body,H.joint x r I J D.body.member h⟩

section
variable (tides : ∀ u, n ≤ u → u ≤ m → Tide e c d β n u)
include tides

omit nm mN tides in
/-- A held cell has been a germ in its place from a date before `stop`. -/
theorem Tide.stand (_nm : n ≤ m) (_mN : m ≤ N) (tides : ∀ u, n ≤ u → u ≤ m → Tide e c d β n u) (X : spot e x) (h : Held e c x m) (t : Time) (a : (p:Time) ≤ t) (b : t ≤ m) :
    e.j.present (body e.j c (center e.j.s + x)) t ∧ (at' e c x t).core.val.addr.val = center e.j.s + x := by
  have key : (at' e c x t).kind = .germ ∧ (at' e c x t).core.val.addr.val = center e.j.s + x := by
    rw [atGrid]
    have f1 : p ≤ ⌊t⌋₊ := Nat.le_floor a
    have f2 : ⌊t⌋₊ ≤ m := Nat.floor_le_of_le b
    rcases Nat.lt_or_ge ⌊t⌋₊ n with k|k
    · have S := E.old _ f1 k.le
      exact ⟨S.germ x X,S.addr x X⟩
    · obtain ⟨w,I,l,s,o⟩ := h
      have R := (tides _ k f2).held x X ⟨w,I,l,s,(H.grow E I o).1 _ k f2⟩
      exact ⟨R.good.germ,R.good.addr⟩
  exact ⟨((installed g).present _ _).mpr (key.1.trans_ne (by decide)),key.2⟩

/-- A held cell goes on waiting. -/
theorem Tide.wait (X : spot e x) (h : Held e c x m) (act : Follows (atCol e.j c (center e.j.s + x) m) (at' e c x u)) :
    Rest e c d β x u := by
  have R := H.held x X h
  have z : x ≠ 0 := by rintro rfl; obtain ⟨_,_,l,_⟩ := h; simp at l
  have U := deepU e
  have side : ∀ r, spot e (x+sign r) → Good e c d β (x+sign r) m ∧ ((at' e c (x+sign r) m).core.val.age.val = e.j.s.U-2 ∨
      (at' e c (x+sign r) m).core.val.age.val = e.j.s.U-1 ∧ x+sign r = Row.inr x) := by
    intro r Y
    rcases h.beside r with k|⟨J,k⟩
    · exact ⟨(H.held _ Y k).good,.inl (H.held _ Y k).age⟩
    · refine ⟨(H.state E J k).1,(H.state E J k).2.imp id fun a => ⟨a,?_⟩⟩
      rcases sideways x r with ⟨_,eq,_⟩|⟨_,eq,far⟩
      · exact eq
      · exfalso
        obtain ⟨w,I,l,s,o⟩ := h
        have := (H.held (x+sign r) Y ⟨w,I,by omega,?_,o⟩).age
        · omega
        · rcases s with s|s
          · exact .inl s
          right
          rw [s]
          rcases lt_or_gt_of_ne z with h|h
          · rw [Int.sign_eq_neg_one_of_neg h]
            refine (Int.sign_eq_neg_one_of_neg ?_).symm
            cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at far ⊢ <;> omega
          · rw [Int.sign_eq_one_of_pos h]
            refine (Int.sign_eq_one_of_pos ?_).symm
            cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at far ⊢ <;> omega
  have day : (m:Time) ≤ Ripe.dusk e := by
    obtain ⟨w,I,_,_,o⟩ := h
    exact H.dusk E mN nm I o
  have pm : p ≤ m := by have := E.from₀; omega
  have ports : quietPorts (atCol e.j c (center e.j.s + x) m) :=
    quietPlace E.seed E.home E.before day X (fun t a b => H.stand E nm mN tides X h t a b) (fun r Y => (side r Y).1.germ) R.good.germ
  have young : ¬(at' e c x m).expired := unexpired (i:=⟨_,X⟩) E.seed (homeBand E.home) day ⟨R.good.germ,R.good.addr⟩
  obtain ⟨a,b,c',t⟩ := restCall R.good (E.safe X) (E.finish mN) X act R.age R.wait z (fun r Y => ⟨(side r Y).1,by
    have A := R.age
    rcases sideways x r with ⟨_,_,f⟩|⟨_,_,f⟩
    · left; exact ⟨f,by rcases (side r Y).2 with k|k <;> omega⟩
    · right
      rcases (side r Y).2 with k|⟨k,eq⟩
      · exact ⟨f,by omega⟩
      · have := Row.inr_abs z; rw [←eq] at this; omega⟩) ports young
  exact ⟨a,b,c',by omega⟩
end
end
#print axioms Tide.member
#print axioms Tide.wait

/-- A cell which waits, taken as a germ whose turn begins at s. -/
theorem Rest.turn (R : Rest e c d β x v) (z : x ≠ 0) (sv : s ≤ v) (vs : v ≤ s+hi e.j) : Turn e c d β x s v :=
  ⟨R.good,sv,⟨0,R.timer,.inl rfl⟩,.inl ⟨z,R.age,R.wait,fun w a b => by omega⟩⟩

section
variable (E : Eve e c d β p n N) (nv : n ≤ v) (cap : v+1 ≤ N) (tides : ∀ u, n ≤ u → u ≤ v → Tide e c d β n u)
include E nv cap tides

/-- A held cell at the next date. -/
theorem heldNext (X : spot e x) (h : Held e c x v) : Rest e c d β x (v+1) := by
  have H := tides v nv le_rfl
  have R := H.held x X h
  have z : x ≠ 0 := by rintro rfl; obtain ⟨_,_,l,_⟩ := h; simp at l
  rcases E.step X cap (by rw [R.good.germ]; decide) with ⟨_,eq⟩|⟨_,m,mv,near',same,act⟩
  · obtain ⟨⟨a,b,c₁,d₁,e₁,f₁,g₁⟩,h₁,i₁,j₁⟩ := R
    rw [←eq] at a b c₁ d₁ f₁ g₁ h₁ i₁ j₁
    exact ⟨⟨a,b,c₁,d₁,fun r => by rw [eq]; exact e₁ r,f₁,g₁⟩,h₁,i₁,j₁⟩
  rcases Nat.lt_or_ge m n with k|k
  · have := E.from₀
    exact E.pass x m (v+1) X z (by omega) k (by omega) ((same m le_rfl mv).trans (same n k.le nv).symm) (E.finish cap) act
  · obtain ⟨w,I,l,s,o⟩ := h
    exact (tides m k mv).wait E k (by omega) (fun u a b => tides u a (b.trans mv)) X ⟨w,I,l,s,(H.grow E I o).1 m k mv⟩ act

/-- What a member keeps. -/
theorem memberNext (I : within e x) (D : Done e c d n x b v) : Body e c d x (v+1:ℕ) ∧ 1 ≤ (at' e c x (v+1:ℕ)).marchWait.val ∧
    (∃ k, 131*(at' e c x (v+1:ℕ)).core.val.age.val + 132 ≤ (at' e c x (v+1:ℕ)).marchWait.val + k ∧ Count e c x b (v+1) k) ∧
    (∃ k, 240 ≤ Fourteen.left (at' e c x (v+1:ℕ)).death + k ∧
      (k = 0 ∨ ∃ w, w < v+1 ∧ Wr e c x w ∧ b+(k-1)*⌈e.j.s.low⌉₊ ≤ w ∧ b ≤ w ∧ w ≤ b+9*hi e.j)) := by
  have H := tides v nv le_rfl
  have bv := D.born.upto
  have nb := D.born.from₀
  rcases E.step I.spot cap (by rw [D.body.member]; decide) with ⟨_,eq⟩|⟨on,m,mv,near',same,act⟩
  · obtain ⟨k,k1,k2⟩ := D.clock
    obtain ⟨l,l1,l2⟩ := D.timer
    obtain ⟨a,b',c',d'⟩ := D.body
    have w := D.wait
    rw [←eq] at a b' c' d' k1 l1 w
    exact ⟨⟨a,b',c',d'⟩,w,⟨k,k1,k2.later (by omega)⟩,⟨l,l1,l2.imp id fun ⟨w,h1,h2⟩ => ⟨w,by omega,h2⟩⟩⟩
  have here := same m le_rfl mv
  have bm : b ≤ m := by
    by_contra! l
    rcases Nat.lt_or_ge m n with k|k
    · have o := (E.old m (by have := E.from₀; omega) k.le).germ x I.spot
      rw [here] at o
      exact Kind.noConfusion (o.symm.trans D.body.member)
    · have o := D.born.old m k l
      rw [here] at o
      exact Kind.noConfusion (o.symm.trans D.body.member)
  have nm : n ≤ m := by omega
  have M := tides m nm mv
  obtain ⟨b',Dm⟩ := M.done E I nm (D.born.now m bm mv)
  obtain rfl := Dm.born.one D.born mv
  obtain ⟨B,w,age,drop,full,_⟩ := M.member E nm (by omega) I Dm act
  have live : ∀ w, b' ≤ w → w ≤ v → (at' e c x w).kind ≠ .vac := fun w a b => by rw [D.born.now w a b]; decide
  rw [here] at age drop
  refine ⟨B,w,?_,?_⟩
  · obtain ⟨k,k1,k2⟩ := D.clock
    exact ⟨k+1,by omega,E.count I.spot cap bv live k2 on⟩
  · by_cases late : v ≤ b'+9*hi e.j
    · obtain ⟨l,l1,l2⟩ := D.timer
      refine ⟨l+1,by omega,.inr ⟨v,by omega,on,?_,bv,late⟩⟩
      rcases l2 with rfl|⟨w,h1,h2,h3,h4,_⟩
      · omega
      have := E.gap I.spot cap h1 (live _ (by omega) (by omega)) h2 on
      rcases l with _|l
      · omega
      · simp only [Nat.add_sub_cancel] at h3 ⊢
        rw [Nat.add_mul]; omega
    · refine ⟨0,?_,.inl rfl⟩
      rw [full fun r J => ?_]
      · omega
      have mem : (at' e c (x+sign r) m).kind = .member := by
        refine (M.either E J nm).resolve_left fun k => ?_
        obtain ⟨G,t⟩ := M.grow E J k
        rcases sideways x r with ⟨z,eq,_⟩|⟨z,eq,_⟩
        · obtain ⟨s,S,sb,_⟩ := Dm.order z
          rw [eq] at k
          exact Kind.noConfusion (k.symm.trans (S.now m S.upto le_rfl))
        · rcases t with ⟨o,_⟩|⟨_,o|⟨s,S,T⟩⟩
          · exact z o
          · rw [eq] at o
            exact Kind.noConfusion (o.symm.trans Dm.body.member)
          · rw [eq] at S
            obtain rfl := S.one Dm.born le_rfl
            have := T.soon E M J (by omega) S.from₀ G
            omega
      obtain ⟨_,Dy⟩ := M.done E J nm mem
      exact ⟨Dy.body,M.joint x r I J Dm.body.member mem,Dy.young E M (by omega)⟩

/-- A germ of the colony at the next date, when its turn has come. -/
theorem turnNext (I : within e x) (G : Grow e c n x v) (from' : x = 0 ∧ s = n ∨ x ≠ 0 ∧ Born e c n (Row.inr x) s v) (T : Turn e c d β x s v) :
    (at' e c x (v+1:ℕ)).kind = .germ ∧ Turn e c d β x s (v+1) ∨
    Body e c d x (v+1:ℕ) ∧ (at' e c x (v+1:ℕ)).core.val.age.val = 0 ∧ (at' e c x (v+1:ℕ)).marchWait.val = 132 ∧
      240 ≤ Fourteen.left (at' e c x (v+1:ℕ)).death := by
  have H := tides v nv le_rfl
  have X := I.spot
  have pos := hiPos e
  have ns : n ≤ s := by rcases from' with ⟨_,h⟩|⟨_,h⟩; exact h.ge; exact h.from₀
  have soon := T.soon E H I (by omega) ns G
  have live : ∀ w, s ≤ w → w ≤ v → (at' e c x w).kind ≠ .vac := fun w a b => by rw [G w (by omega) b]; decide
  have sv := T.from₀
  rcases E.step X cap (by rw [T.good.germ]; decide) with ⟨off,eq⟩|⟨on,m,mv,near',same,act⟩
  · left
    obtain ⟨⟨a,b,c₁,d₁,e₁,f₁,g₁⟩,_,⟨k,k1,k2⟩,ph⟩ := T
    have good : Good e c d β x (v+1:ℕ) := by
      rw [←eq] at a b c₁ d₁ f₁ g₁
      exact ⟨a,b,c₁,d₁,fun r => by rw [eq]; exact e₁ r,f₁,g₁⟩
    have more : ∀ {l}, (∀ w, l ≤ w → w < v → ¬Wr e c x w) → ∀ w, l ≤ w → w < v+1 → ¬Wr e c x w := fun h w a b => by
      rcases Nat.lt_or_ge w v with l|l
      · exact h w a l
      · obtain rfl : w = v := by omega
        exact off
    rw [←eq] at k1
    refine ⟨good.germ,good,by omega,⟨k,k1,k2.later (by omega)⟩,?_⟩
    rcases ph with ⟨z,h1,h2,h3⟩|⟨h1,h2,s₁,h3,h4,h5⟩|⟨h1,s₂,h2,h3,h4,h5,h6⟩
    · rw [←eq] at h1 h2
      exact .inl ⟨z,h1,h2,more h3⟩
    · rw [←eq] at h1 h2
      exact .inr (.inl ⟨h1,h2,s₁,h3,h4,more h5⟩)
    · rw [←eq] at h1
      refine .inr (.inr ⟨h1,s₂,h2,by omega,h4,fun u a b => ?_,more h6⟩)
      rcases Nat.lt_or_ge u (v+1) with l|l
      · exact h5 u a (by omega)
      · obtain rfl : u = v+1 := by omega
        exact ⟨good,h1⟩
  have here := same m le_rfl mv
  -- a read before the colony has reached the cell
  have early : (R : Rest e c d β x (v+1)) → x ≠ 0 → m ≤ s → (at' e c x (v+1:ℕ)).kind = .germ ∧ Turn e c d β x s (v+1) := fun R z k =>
    ⟨R.good.germ,R.turn z (by omega) (by omega)⟩
  rcases Nat.lt_or_ge m n with k|nm
  · have pm : p ≤ m := by have := E.from₀; omega
    have eq := here.trans (same n k.le nv).symm
    by_cases z : x = 0
    · subst z; exact absurd eq (E.first m pm k)
    · exact .inl (early (E.pass x m (v+1) X z pm k (by omega) eq (E.finish cap) act) z (by omega))
  have M := tides m nm mv
  have mN : m ≤ N := by omega
  rcases Nat.lt_or_ge m s with k|sm
  · obtain ⟨z,B⟩ := from'.resolve_left fun h => by omega
    exact .inl (early (M.wait E nm mN (fun u a b => tides u a (b.trans mv)) X (Held.inner I z (B.old m nm k)) act) z k.le)
  have Gm : (at' e c x m).kind = .germ := G m nm mv
  have good : Good e c d β x m := (M.state E I Gm).1
  have inner : x ≠ 0 → Done e c d n (Row.inr x) s m := fun z => by
    have B := (from'.resolve_left fun h => z h.1).2
    obtain ⟨b,D⟩ := M.done E (I.inr z) nm (B.now m sm mv)
    obtain rfl := D.born.one B mv
    exact D
  have nb : ∀ r, spot e (x+sign r) → Good e c d β (x+sign r) m ∨ Body e c d (x+sign r) m := by
    intro r Y
    rcases M.near E nm mN I Gm r Y with ⟨z,eq⟩|⟨R,_⟩
    · rw [eq]; exact .inr (inner z).body
    · exact .inl R.good
  have rest : 2 ≤ Fourteen.left (at' e c x m).death := by
    have := T.rest E H I (by omega) ns G
    rw [here]; omega
  obtain ⟨k,k1,k2⟩ := T.timer
  have more : Count e c x s (v+1) (k+1) := E.count X cap sv live k2 on
  rcases T.phase with ⟨z,h1,h2,h3⟩|⟨h1,h2,s₁,h3,h4,h5⟩|⟨h1,s₂,h2,h3,h4,h5,h6⟩
  · left
    obtain ⟨a,b,c',t⟩ := passCall good (E.safe X) (E.finish mN) X act (by rw [here]; exact h1) (by rw [here]; exact h2) z rest nb (inner z).body
    rw [here] at t
    have := E.idle X (by omega) (fun w q => live w (by omega)) h3
    exact ⟨a.germ,a,by omega,⟨k+1,by omega,more⟩,.inr (.inl ⟨b,c',v+1,by omega,by omega,fun w a b => by omega⟩)⟩
  · left
    have := E.idle X (by omega) (fun w q => live w (by omega)) h5
    obtain ⟨a,b,_,t⟩ := fireCall good (E.safe X) (E.finish mN) X act (by rw [here]; exact h1) (by rw [here]; exact h2) rest fun r Y => by
      rcases M.near E nm mN I Gm r Y with ⟨z,eq⟩|⟨R,f⟩
      · rw [eq]
        exact .inr ⟨(inner z).body,((inner z).low E M mN).2 (by omega)⟩
      · exact .inl ⟨R.good,f,R.age⟩
    rw [here] at t
    refine ⟨a.germ,a,by omega,⟨k+1,by omega,more⟩,.inr (.inr ⟨b,v+1,by omega,le_rfl,by omega,fun u l r => ?_,fun w a b => by omega⟩)⟩
    obtain rfl : u = v+1 := by omega
    exact ⟨a,b⟩
  · have day := M.dusk E mN nm I Gm
    have sane : (at' e c x m).core.val.doomed = false := sober (i:=⟨_,X⟩) E.seed (homeBand E.home) (E.finish mN) ⟨good.germ,good.addr⟩
    obtain ⟨t,q⟩ := topCall good I (E.safe X) (E.finish mN) act (by rw [here]; exact h1) rest sane nb fun z r => by
      rcases M.near E nm mN I Gm r (I.next r) with ⟨o,_⟩|⟨R,_⟩
      · exact absurd z o
      · exact R.good
    rw [here] at t
    rcases q with ⟨a,b,r,B,ask⟩|⟨B,a,w,_⟩
    · left
      refine ⟨a.germ,a,by omega,⟨k+1,by omega,more⟩,.inr (.inr ⟨b,s₂,h2,by omega,h4,fun u l o => ?_,fun w l o => ?_⟩)⟩
      · rcases Nat.lt_or_ge u (v+1) with q|q
        · exact h5 u l (by omega)
        · obtain rfl : u = v+1 := by omega
          exact ⟨a,b⟩
      rcases Nat.lt_or_ge w v with q|q
      · exact h6 w l q
      obtain rfl : w = v := by omega
      exfalso
      obtain ⟨z,eq⟩ := (M.near E nm mN I Gm r (I.next r)).resolve_right fun h => Kind.noConfusion (h.1.good.germ.symm.trans B.member)
      have J := I.inr z
      have D := inner z
      rw [eq] at ask
      obtain ⟨q,q1,q2,read⟩ := E.recent (a:=s₂) J.spot mN (by omega) fun w a b => by rw [D.born.now w (by omega) b]; decide
      have Q := tides q (by omega) (by omega)
      obtain ⟨s',Dq⟩ := Q.done E J (by omega) (D.born.now q (by omega) (by omega))
      obtain rfl := Dq.born.one D.born (by omega)
      have back : Row.inr x + sign (!r) = x := by rw [←eq]; cases r <;> simp [sign]
      have far := Row.inr_abs z
      refine (Q.member E (by omega) (by omega) J Dq read).2.2.2.2.2 (!r) (by rw [back]; exact I) ?_ ask
      refine cutJoint (β:=β) Dq.body J (by rw [back]; exact (h5 q q1 (by omega)).1) (by rw [back]; exact I) (by rw [back]; omega)
        ((Dq.low E Q (by omega)).2 (by omega)) (by rw [back]; exact (h5 q q1 (by omega)).2)
    · right
      have := T.rest E H I (by omega) ns G
      exact ⟨B,a,w,by omega⟩

/-- **One date more.** -/
theorem Tide.next : Tide e c d β n (v+1) := by
  have H := tides v nv le_rfl
  have pos := hiPos e
  have Done₁ : ∀ x, within e x → (at' e c x v).kind = .member → (at' e c x (v+1:ℕ)).kind = .member := fun x I h => by
    obtain ⟨_,D⟩ := H.done E I nv h
    exact (memberNext E nv cap tides I D).1.member
  have longer : ∀ {x s}, within e x → Born e c n x s v → Born e c n x s (v+1) := fun {x s} I B =>
    ⟨B.from₀,B.upto.trans (Nat.le_succ v),B.old,fun u a b => by
      rcases Nat.lt_or_ge u (v+1) with l|l
      · exact B.now u a (by omega)
      · obtain rfl : u = v+1 := by omega
        exact Done₁ x I (B.now v B.upto le_rfl)⟩
  have grown : ∀ {x}, Grow e c n x v → (at' e c x (v+1:ℕ)).kind = .germ → Grow e c n x (v+1) := fun G h u a b => by
    rcases Nat.lt_or_ge u (v+1) with l|l
    · exact G u a (by omega)
    · obtain rfl : u = v+1 := by omega
      exact h
  -- a germ whose turn has come
  have turned : ∀ {x s}, within e x → Grow e c n x v → (x = 0 ∧ s = n ∨ x ≠ 0 ∧ Born e c n (Row.inr x) s v) → Turn e c d β x s v →
      s ≤ n+7*x.natAbs*hi e.j → (at' e c x (v+1:ℕ)).kind = .germ ∧ Turn e c d β x s (v+1) ∨ Done e c d n x (v+1) (v+1) := by
    intro x s I G f T le
    refine (turnNext E nv cap tides I G f T).imp id fun ⟨B,a,w,t⟩ => ?_
    have ns : n ≤ s := by rcases f with ⟨_,h⟩|⟨_,h⟩; exact h.ge; exact h.from₀
    have soon := T.soon E H I (by omega) ns G
    have eq : 7*(x.natAbs+1)*hi e.j = 7*x.natAbs*hi e.j + 7*hi e.j := by ring
    refine ⟨⟨by omega,le_rfl,fun u a b => G u a (by omega),fun u a b => ?_⟩,B,by omega,⟨0,by omega,.inl rfl⟩,⟨0,by omega,.inl rfl⟩,by omega,fun z => ?_⟩
    · obtain rfl : u = v+1 := by omega
      exact B.member
    · have S := (f.resolve_left fun h => z h.1).2
      exact ⟨s,longer (I.inr z) S,by have := T.from₀; omega,by omega⟩
  have birth : ∀ {x s}, within e x → x ≠ 0 → Born e c n (Row.inr x) s v → s ≤ n+7*x.natAbs*hi e.j := fun {x s} I z B => by
    obtain ⟨b,D⟩ := H.done E (I.inr z) nv (B.now v B.upto le_rfl)
    obtain rfl := D.born.one B le_rfl
    have := D.early
    rwa [Row.inr_abs z] at this
  have cell : ∀ x, within e x → (∃ b, Done e c d n x b (v+1)) ∨ Grow e c n x (v+1) ∧
      (x = 0 ∧ Turn e c d β x n (v+1) ∨ x ≠ 0 ∧ ((at' e c (Row.inr x) (v+1:ℕ)).kind = .germ ∨
        ∃ s, Born e c n (Row.inr x) s (v+1) ∧ Turn e c d β x s (v+1))) := by
    intro x I
    rcases H.cell x I with ⟨b,D⟩|⟨G,q⟩
    · left
      obtain ⟨B,w,cl,ti⟩ := memberNext E nv cap tides I D
      exact ⟨b,longer I D.born,B,w,cl,ti,D.early,fun z => by
        obtain ⟨s,S,a,b⟩ := D.order z
        exact ⟨s,longer (I.inr z) S,a,b⟩⟩
    rcases q with ⟨z,T⟩|⟨z,k|⟨s,S,T⟩⟩
    · rcases turned I G (.inl ⟨z,rfl⟩) T (by omega) with ⟨k,T⟩|D
      · exact .inr ⟨grown G k,.inl ⟨z,T⟩⟩
      · exact .inl ⟨_,D⟩
    · right
      have R := heldNext E nv cap tides I.spot (Held.inner I z k)
      refine ⟨grown G R.good.germ,.inr ⟨z,?_⟩⟩
      by_cases k' : (at' e c (Row.inr x) (v+1:ℕ)).kind = .germ
      · exact .inl k'
      right
      have J := I.inr z
      have Gy := (H.grow E J k).1
      have mem : (at' e c (Row.inr x) (v+1:ℕ)).kind = .member := by
        rcases (H.grow E J k).2 with ⟨o,T⟩|⟨o,l|⟨s,S,T⟩⟩
        · exact ((turned J Gy (.inl ⟨o,rfl⟩) T (by omega)).resolve_left fun h => k' h.1).body.member
        · exact absurd (heldNext E nv cap tides J.spot (Held.inner J o l)).good.germ k'
        · exact ((turned J Gy (.inr ⟨o,S⟩) T (birth J o S)).resolve_left fun h => k' h.1).body.member
      refine ⟨v+1,⟨by omega,le_rfl,fun u a b => Gy u a (by omega),fun u a b => ?_⟩,R.turn z le_rfl (by omega)⟩
      obtain rfl : u = v+1 := by omega
      exact mem
    · rcases turned I G (.inr ⟨z,S⟩) T (birth I z S) with ⟨k,T⟩|D
      · exact .inr ⟨grown G k,.inr ⟨z,.inr ⟨s,longer (I.inr z) S,T⟩⟩⟩
      · exact .inl ⟨_,D⟩
  refine ⟨fun x X ⟨w,I,l,s,o⟩ => heldNext E nv cap tides X ⟨w,I,l,s,?_⟩,cell,fun x r I J mx my => ?_⟩
  · refine (H.either E I nv).resolve_right fun h => ?_
    exact Kind.noConfusion (o.symm.trans (Done₁ w I h))
  have get : ∀ x, within e x → (at' e c x (v+1:ℕ)).kind = .member → ∃ b, Done e c d n x b (v+1) := fun x I h =>
    (cell x I).resolve_right fun q => Kind.noConfusion ((q.1 (v+1) (by omega) le_rfl).symm.trans h)
  obtain ⟨b,D⟩ := get x I mx
  obtain ⟨b',D'⟩ := get _ J my
  have close : b ≤ b'+7*hi e.j ∧ b' ≤ b+7*hi e.j := by
    rcases sideways x r with ⟨z,eq,_⟩|⟨z,eq,_⟩
    · obtain ⟨s,S,a,q⟩ := D.order z
      rw [←eq] at S
      obtain rfl := S.one D'.born le_rfl
      omega
    · obtain ⟨s,S,a,q⟩ := D'.order z
      rw [eq] at S
      obtain rfl := S.one D.born le_rfl
      omega
  obtain ⟨a,ha⟩ : ∃ a, a = max b b' := ⟨_,rfl⟩
  have ab := D.born.upto
  have ab' := D'.born.upto
  rcases Nat.lt_or_ge (v+1) (a+2*hi e.j) with new|old
  · have low : ∀ {x b}, Done e c d n x b (v+1) → v+1 ≤ b+10*hi e.j → (at' e c x (v+1:ℕ)).core.val.age.val = 0 := by
      intro x b D h
      obtain ⟨k,a,q⟩ := D.clock
      have w : (at' e c x (v+1:ℕ)).marchWait.val ≤ 132 := by have := (at' e c x (v+1:ℕ)).marchWait.isLt; have : p₁ = 132 := rfl; omega
      have := q.le h
      omega
    exact freshJoint D.body D'.body (low D (by omega)) (low D' (by omega))
  have fund : Gap15.funded e.j.s := Gap15.affordable (huge g)
  have run : ∀ {x b}, within e x → Done e c d n x b (v+1) → b ≤ a → MemberRun e.j.A (body e.j c (center e.j.s + x)) (a:Time) ((v+1:ℕ):Time) := by
    intro x b I D le
    refine ⟨e.j.ground,Nat.cast_le.mpr (by omega),fun t ⟨t1,t2⟩ => ?_,fun t ⟨_,t2⟩ => ?_⟩
    · change (at' e c x t).kind = .member
      rw [atGrid]
      exact D.born.now _ (le.trans (Nat.le_floor t1)) (Nat.floor_le_of_le t2)
    · exact dayGuard e.waiting.1 (E.safe I.spot) ((t2.trans (E.finish cap)).trans le_self_add)
  have next : Gap15.near e.j.A (body e.j c (center e.j.s + x)) r = body e.j c (center e.j.s + (x+sign r)) := by
    rw [←add_assoc]
    unfold body Gap15.near Ten.shift
    have : (e.j.A.M.B:ℤ) = e.j.s.B := rfl
    rw [this]
    cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> ring
  have G := e.j.glue_at (x:=body e.j c (center e.j.s + x)) (r:=r) (a:=(a:Time)) (t:=((v+1:ℕ):Time)) fund (run I D (by omega))
    (by rw [next]; exact run J D' (by omega)) (by
      have h : e.j.A.M.P.upper = ((hi e.j:ℕ):Time) := rfl
      rw [h]; exact_mod_cast old) fun t ⟨t1,t2⟩ => by
      rw [next]
      change siblings (at' e c x t).core.val (at' e c (x+sign r) t).core.val r
      rw [atGrid,atGrid (x:=x+sign r)]
      have f1 : a ≤ ⌊t⌋₊ := Nat.le_floor t1
      have f2 : ⌊t⌋₊ ≤ v := Nat.le_of_lt_succ ((Nat.floor_lt zero_le).mpr t2)
      have := D.born.from₀
      exact (tides _ (by omega) f2).joint x r I J (D.born.now _ (by omega) (by omega)) (D'.born.now _ (by omega) (by omega))
  rw [next] at G
  exact G
end
#print axioms memberNext
#print axioms turnNext
#print axioms Tide.next

section
variable (E : Eve e c d β p n N)
include E

theorem Eve.first' : Tide e c d β n n := by
  have pos := hiPos e
  have grow : ∀ x, spot e x → Grow e c n x n := fun x X u a b => by
    obtain rfl : u = n := by omega
    exact (E.start x X).germ
  refine ⟨fun x X ⟨w,_,l,_⟩ => E.rest x X (by rintro rfl; simp at l),fun x I => .inr ⟨grow x I.spot,?_⟩,fun x r I _ h => ?_⟩
  · by_cases z : x = 0
    · subst z
      obtain ⟨a,b,t⟩ := E.zero
      exact .inl ⟨rfl,E.start 0 I.spot,le_rfl,⟨0,t,.inl rfl⟩,.inr (.inl ⟨a,b,n,le_rfl,by omega,fun w a b => by omega⟩)⟩
    · exact .inr ⟨z,.inl (E.start _ (I.inr z).spot).germ⟩
  · exact Kind.noConfusion ((E.start x I.spot).germ.symm.trans h)

/-- **The whole wave.** -/
theorem Eve.tide (nv : n ≤ v) (cap : v ≤ N) : Tide e c d β n v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases nv.eq_or_lt with rfl|l
    · exact E.first'
    obtain ⟨u,rfl⟩ : ∃ u, v = u+1 := ⟨v-1,by omega⟩
    exact Tide.next E (by omega) cap fun w a b => ih w (by omega) a (by omega)
end
#print axioms Eve.tide

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
