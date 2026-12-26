module

public import Race.Full

/-! §§15.6, 21.11. No home is full, away from the edges of its stage, well before the stop of a pending round. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b s t u v w T : Time} {L : Life e} {q S N : ℕ}

/-- The next cells of a whole home of one color have the ages of the row. -/
theorem layOf (seed : Seeded) (cap : t ≤ e.stop) (ok : L.sound t) (n : ℕ) (tn : t = n) (S : Ripe.Shape e L.c t)
    (all : ∀ i, stands L.round L.c i t) (G : ℕ → Prop) :
    (Ripe.home e L.c G).lay n := by
  subst tn
  have O := ordered (e:=L.round) seed cap ok
  intro x X z
  obtain ⟨r,eq,hr⟩ := Ripe.inr_side z
  have q := (stages e.j.s).1
  have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
  have X' : -2*(e.j.s.Q:ℤ) ≤ center e.j.s + x ∧ center e.j.s + x < 3*(e.j.s.Q:ℤ) := X
  have Y : Ripe.spot e (Ripe.Row.inr x) := by
    rw [←eq]
    unfold Ripe.spot
    rw [Set.mem_Ico]
    subst hr
    rcases lt_or_gt_of_ne z with h|h
    · rw [decide_eq_true h]; simp only [sign,ite_true]; omega
    · rw [decide_eq_false (by omega : ¬x < 0)]; simp only [sign,Bool.false_eq_true,ite_false]; omega
  let i : Address e.j.s := ⟨_,X⟩
  let k : Address e.j.s := ⟨_,Y⟩
  have stI : stands L.round L.c i (n:Time) := all i
  have stK : stands L.round L.c k (n:Time) := all k
  have := O.paired n le_rfl i k r stI ⟨?_,?_,stK,S.ink _ _ X Y⟩
  · exact this
  · have label : (col e.j L.c i.val (n:Time)).core.val.addr.val = center e.j.s + x := S.addr x X
    unfold outward
    change if (!r) = true then center e.j.s < (col e.j L.c i.val (n:Time)).core.val.addr.val else (col e.j L.c i.val (n:Time)).core.val.addr.val < center e.j.s
    rw [label]
    subst hr
    rcases lt_or_gt_of_ne z with h|h
    · rw [decide_eq_true h]; simp only [Bool.not_true,Bool.false_eq_true,ite_false]; omega
    · rw [decide_eq_false (by omega : ¬x < 0)]; simp only [Bool.not_false,ite_true]; omega
  · change center e.j.s + Ripe.Row.inr x = center e.j.s + x + sign r
    rw [←eq]; ring

theorem layAt (seed : Seeded) {n : ℕ} (cap : (n:Time) ≤ e.stop) (ok : L.sound n) (S : Ripe.Shape e L.c n)
    (all : ∀ i, stands L.round L.c i n) (G : ℕ → Prop) : (Ripe.home e L.c G).lay n := layOf seed cap ok n rfl S all G

theorem climbs (seed : Seeded) {x : ℤ} (X : Ripe.spot e x) (cap : t ≤ e.stop) (ok : L.sound t) (all : ∀ i, stands L.round L.c i s) (early : s ≤ t) :
    (Ripe.at' e L.c x s).core.val.age.val ≤ (Ripe.at' e L.c x t).core.val.age.val := by
  have h := agesForward (e:=L.round) (i:=(⟨_,X⟩ : Address e.j.s)) seed cap ok (all _) early
  exact h

/-- What a home in a lull shows at the dates q … q+3h. -/
structure Restful (e : Round g) (c : ℤ) (q S N : ℕ) (β : Bool) : Prop where
  home : housed e c
  cap : ((q+3*hi e.j:ℕ):Time) ≤ e.stop
  span : N ≤ S + Ripe.leg e
  shape : ∀ v : ℕ, q ≤ v → v ≤ q+3*hi e.j → Ripe.Shape e c v
  low : ∀ x, Ripe.spot e x → ∀ v : ℕ, q ≤ v → v ≤ q+3*hi e.j → (Ripe.at' e c x v).core.val.age.val < e.j.s.compute
  stage : ∀ x, Ripe.spot e x → ∀ v : ℕ, q ≤ v → v ≤ q+3*hi e.j → (Ripe.at' e c x v).core.val.stageStart.val = S ∧
    (Ripe.at' e c x v).core.val.stageEnd.val = N ∧ S < (Ripe.at' e c x v).core.val.age.val ∧ (Ripe.at' e c x v).core.val.age.val + 3*e.j.s.Q + 26 ≤ N
  bits : ∀ x (v : ℕ), Ripe.spot e x → q ≤ v → v ≤ q+3*hi e.j → (Ripe.at' e c x v).core.val.dominant = β
  lay : ∀ v : ℕ, q ≤ v → v ≤ q+3*hi e.j → ∀ G, (Ripe.home e c G).lay v
  mono : ∀ x (v w : ℕ), Ripe.spot e x → q ≤ v → v ≤ w → w ≤ q+3*hi e.j →
    (Ripe.at' e c x v).core.val.age.val ≤ (Ripe.at' e c x w).core.val.age.val

theorem Life.starts (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ s) (whole : ∀ t ≤ e.stop, L.sound t) (all : ∀ i, stands L.round L.c i s)
    (wide : (L.tag s).width = 5*e.j.s.Q) (M : L.Lull s q S N) (late : L.age s + 3*e.j.s.Q + 3 ≤ L.age q) :
    ∃ β, Restful e L.c q S N β := by
  have q0 := (stages e.j.s).1
  have sq : s ≤ q := le_self_add.trans M.lo
  have inn (v : ℕ) (a : q ≤ v) (b : v ≤ q+3*hi e.j) : (v:Time) ∈ Set.Icc (q:Time) (q+3*hi e.j:ℕ) := ⟨Nat.cast_le.mpr a,Nat.cast_le.mpr b⟩
  have capV (v : ℕ) (b : v ≤ q+3*hi e.j) : (v:Time) ≤ e.stop := (Nat.cast_le.mpr b).trans M.cap
  have okV (v : ℕ) (b : v ≤ q+3*hi e.j) : L.sound v := whole _ (capV v b)
  have loV (v : ℕ) (a : q ≤ v) : (↑(L.b+1):Time) ≤ v := (lo.trans sq).trans (Nat.cast_le.mpr a)
  have shape (v : ℕ) (a : q ≤ v) (b : v ≤ q+3*hi e.j) : Ripe.Shape e L.c v := by
    refine L.shape seed lo (capV v b) (okV v b) all wide (late.trans ?_) (M.lo.trans (Nat.cast_le.mpr a))
    exact Run.agesTo seed L (lo.trans sq) (Nat.cast_le.mpr a) (capV v b) (okV v b)
  have now (v : ℕ) (a : q ≤ v) (b : v ≤ q+3*hi e.j) (i : Address e.j.s) : stands L.round L.c i (v:Time) :=
    (okV v b).stay (e:=L.round) seed (capV v b) (all i) (sq.trans (Nat.cast_le.mpr a)) le_rfl
  have low (x : ℤ) (X : Ripe.spot e x) (v : ℕ) (a : q ≤ v) (b : v ≤ q+3*hi e.j) : (Ripe.at' e L.c x v).core.val.age.val < e.j.s.compute :=
    beforeCompute g e (seed g e.j) (room1024 e) _ (Ripe.homeNear L.home X) v (capV v b) ((shape v a b).germ x X)
  have short (x : ℤ) (X : Ripe.spot e x) : dist e.j (⟨_,X⟩ : Address e.j.s) ≤ 3*e.j.s.Q := by
    have : -2*(e.j.s.Q:ℤ) ≤ center e.j.s + x ∧ center e.j.s + x < 3*(e.j.s.Q:ℤ) := X
    have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
    unfold dist
    change (center e.j.s + x - center e.j.s).natAbs ≤ _
    omega
  have st (x : ℤ) (X : Ripe.spot e x) (v : ℕ) (a : q ≤ v) (b : v ≤ q+3*hi e.j) : stands L.round L.c (⟨_,X⟩ : Address e.j.s) (v:Time) :=
    now v a b _
  have stage (x : ℤ) (X : Ripe.spot e x) (v : ℕ) (a : q ≤ v) (b : v ≤ q+3*hi e.j) :
      (Ripe.at' e L.c x v).core.val.stageStart.val = S ∧ (Ripe.at' e L.c x v).core.val.stageEnd.val = N ∧
        S < (Ripe.at' e L.c x v).core.val.age.val ∧ (Ripe.at' e L.c x v).core.val.age.val + 3*e.j.s.Q + 26 ≤ N := by
    have s0 := M.start v (inn v a b)
    have n0 := M.stop v (inn v a b)
    have i0 := M.inn v (inn v a b)
    obtain ⟨h1,h2,_⟩ := L.ages seed (loV v a) (capV v b) (okV v b) (st x X v a b)
    obtain ⟨_,_,f,_,book,tag,p,_⟩ := L.view seed (loV v a) (capV v b) (okV v b)
    have := short x X
    have h1 : (Ripe.at' e L.c x v).core.val.age.val ≤ L.age v := h1
    have h2 : L.age v ≤ (Ripe.at' e L.c x v).core.val.age.val + dist e.j (⟨_,X⟩ : Address e.j.s) := h2
    have after : (L.tag v).start < (Ripe.at' e L.c x v).core.val.age.val := by omega
    rw [←tag] at p
    obtain ⟨e1,e2,_⟩ := L.entered seed (loV v a) (capV v b) (okV v b) (st x X v a b) p after
    exact ⟨(show _ = (L.tag v).start from e1).trans s0,(show _ = (L.tag v).limit from e2).trans n0,by omega,by omega⟩
  -- the bit of the center
  obtain ⟨β,mid⟩ : ∃ β, ∀ v : ℕ, q ≤ v → v ≤ q+3*hi e.j → flag e L.c L.m (v:Time) = β := by
    refine ⟨flag e L.c L.m (q:Time),fun v a b => ?_⟩
    have O := ordered (e:=L.round) seed (capV v b) (okV v b)
    have s0 := M.start q (inn q le_rfl (by omega))
    have n0 := M.stop q (inn q le_rfl (by omega))
    have i0 := M.inn q (inn q le_rfl (by omega))
    have i1 := M.inn v (inn v a b)
    refine tally.bit (e:=L.round) O seed L.born.mid (L.core seed (loV q le_rfl) (capV q (by omega)) (okV q (by omega))) (Nat.cast_le.mpr a) ?_ ?_
    · change (L.tag q).start < L.age q; omega
    · change L.age v < (L.tag q).limit; omega
  have bits (x : ℤ) (v : ℕ) (X : Ripe.spot e x) (a : q ≤ v) (b : v ≤ q+3*hi e.j) : (Ripe.at' e L.c x v).core.val.dominant = β := by
    have s0 := M.start v (inn v a b)
    have i0 := M.inn v (inn v a b)
    refine (L.bit seed (loV v a) (capV v b) (okV v b) (st x X v a b) ?_).trans (mid v a b)
    have := short x X
    omega
  have lay : ∀ v : ℕ, q ≤ v → v ≤ q+3*hi e.j → ∀ G, (Ripe.home e L.c G).lay v := by
    intro v a b G
    exact layAt seed (capV v b) (okV v b) (shape v a b) (now v a b) G
  have mono : ∀ x (v w : ℕ), Ripe.spot e x → q ≤ v → v ≤ w → w ≤ q+3*hi e.j →
      (Ripe.at' e L.c x v).core.val.age.val ≤ (Ripe.at' e L.c x w).core.val.age.val := by
    intro x v w X a b d
    exact climbs seed X (capV w d) (okV w d) (now v a (b.trans d)) (Nat.cast_le.mpr b)
  refine ⟨β,?_⟩
  exact {home := L.home, cap := M.cap, span := M.span, shape := shape, low := low, stage := stage, bits := bits, lay := lay, mono := mono}

theorem Restful.starts {β : Bool} (M : Restful e c q S N β) (seed : Seeded) : ∃ G, Ripe.Start e c G (q+2*hi e.j) β β := by
  have q0 := (stages e.j.s).1
  have pos : 0 < hi e.j := hi_pos
  have u : e.j.s.U = 2*e.j.s.compute + scale e.j.s + 13*e.j.s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute scale; ring
  have k : 1024*scale e.j.s ≤ e.j.s.compute := by
    rw [Level.compute,mul_assoc e.j.s.plan.K,mul_assoc e.j.s.plan.K]
    exact Nat.mul_le_mul_right _ (room1024 e)
  have sc : 400000000*e.j.s.Q ≤ scale e.j.s := by
    have p : 1 ≤ e.j.s.next.P := (Eleven.lengths e.j.s.plan (e.j.s.n+1)).2.2.1
    exact Nat.mul_le_mul_right _ ((huge g).trans (Nat.le_mul_of_pos_right _ p))
  have capV (v : ℕ) (b : v ≤ q+3*hi e.j) : (v:Time) ≤ e.stop := (Nat.cast_le.mpr b).trans M.cap
  let G : ℕ → Prop := fun x => ∃ k, x = N + k*Ripe.leg e
  have F (p : ℕ) (a : q ≤ p) : Ripe.Fort e c G p (q+3*hi e.j) := by
    refine ⟨fun v h1 h2 => M.shape v (a.trans h1) h2,fun x v X h1 h2 top => ?_,fun x v X h1 h2 => ?_⟩
    · have := M.low x X v (a.trans h1) h2.le
      have top : (Ripe.at' e c x v).core.val.age.val = e.j.s.U-2 := top
      omega
    · obtain ⟨h3,h4,h5,h6⟩ := M.stage x X v (a.trans h1) h2
      have := M.span
      exact ⟨by omega,⟨0,by omega⟩,.inl (by omega),by omega⟩
  have capD : ((q+3*hi e.j:ℕ):Time) ≤ Ripe.dusk e := M.cap.trans le_self_add
  have ok := (F q le_rfl).ok seed M.home (capV q (by omega)) capD
  have q2 : q+2*hi e.j+hi e.j = q+3*hi e.j := by ring
  have young : ∀ x (v : ℕ), Ripe.spot e x → q ≤ v → v ≤ q+3*hi e.j → (Ripe.at' e c x v).core.val.age.val < e.j.s.U-2 := fun x v X a b => by
    have := M.low x X v a b
    omega
  obtain ⟨base,timer⟩ := Ripe.Row.fresh (S:=Ripe.home e c G) (q:=q) (β:=β) (Ripe.spot0 e) ok (fun v a b => M.lay v a b G) M.bits M.mono young
  refine ⟨G,M.home,capV _ (by omega),by rw [q2]; exact F _ (by omega),base,fun v a b x X => ?_,?_,?_,?_,?_,?_⟩
  · exact (by norm_num : 2 ≤ 264).trans (timer v a (b.trans_eq q2) x X).ge
  · rintro z ⟨k,rfl⟩ _
    right
    obtain ⟨_,_,_,h6⟩ := M.stage 0 (Ripe.spot0 e) (q+2*hi e.j+hi e.j) (by omega) (by omega)
    change (Ripe.at' e c 0 (q+2*hi e.j+hi e.j:ℕ)).core.val.age.val + _ ≤ _
    omega
  · rintro x y ⟨k,rfl⟩ ⟨l,rfl⟩ lt
    have : k < l := by
      by_contra! h
      have := Nat.mul_le_mul_right (Ripe.leg e) h
      omega
    have := Nat.mul_le_mul_right (Ripe.leg e) this
    rw [Nat.succ_mul] at this
    omega
  · rintro x ⟨k,rfl⟩
    exact ⟨k+1,by ring⟩
  · intro x X
    have := M.low x X (q+2*hi e.j+hi e.j) (by omega) (by omega)
    change (Ripe.at' e c x (q+2*hi e.j+hi e.j:ℕ)).core.val.age.val < _
    omega
  · have := M.low 0 (Ripe.spot0 e) (q+2*hi e.j+hi e.j) (by omega) (by omega)
    change (Ripe.at' e c 0 (q+2*hi e.j+hi e.j:ℕ)).core.val.age.val + _ ≤ _
    omega

/-- **No home is full**, away from the edges of its stage, well before the stop. -/
theorem Life.unfull (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ a) (cap : a + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (ok : L.sound a)
    (clear : ¬L.edge a) : (L.tag a).width ≠ 5*e.j.s.Q := by
  intro full
  have capA : a ≤ e.stop := le_self_add.trans cap
  have q0 := (stages e.j.s).1
  have whole := L.crown seed lo capA ok clear full
  obtain ⟨u,lu,ua,all,wide,late⟩ := L.brim seed lo capA ok clear full
  have ua' : u ≤ a := le_self_add.trans ua
  obtain ⟨q,S,N,M,aq⟩ := L.lull seed lu ua' cap whole wide
  have capQ : (q:Time) ≤ e.stop := (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans M.cap
  obtain ⟨β,rest⟩ := L.starts seed lu whole all wide M (late.trans (Run.agesTo seed L lo aq capQ (whole _ capQ)))
  obtain ⟨G,start⟩ := rest.starts seed
  refine start.over seed ?_ ?_ (Ripe.wideQ e)
  · rw [show q+2*hi e.j+hi e.j = q+3*hi e.j by ring]; exact M.cap
  · refine le_trans ?_ (le_add_self.trans cap)
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast (by omega : 2 ≤ 12288*e.j.s.Q)
#print axioms Life.unfull

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
