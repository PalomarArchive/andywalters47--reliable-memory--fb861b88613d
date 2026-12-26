module

public import Race.Twin
public import Race.Box1
public import Race.Edges
public import Gacs.Paper.Time19.PressureLaterRise

/-! §21.11. A call: the center of a whole home, close to the end of a stage, is seen by the coin rule. This is told by the past
of its date only; calls of the same body are far apart in time, those of different bodies do not overlap; and each later
stage of a whole home begins with a call, whose answer is the bit of the stage. -/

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
variable {g : Goal}

/-- The size at the end of a stage is that with which the next one starts. -/
theorem Stamp.before {R : ℕ} {f : ℕ → ℕ} {a v : ℕ} (big : 10^30 ≤ R)
    (ph : ∀ b ≤ a, ∃ v, Phase R b (Stamp.series R f b) v) (p : Phase R a (Stamp.series R f a) v) (pos : 0 < (Stamp.series R f a).start) :
    (Stamp.series R f ((Stamp.series R f a).start-1)).width = v ∧
      (Stamp.series R f ((Stamp.series R f a).start-1)).limit = (Stamp.series R f a).start ∧
      ∀ b, (Stamp.series R f a).start ≤ b + 1000 → b < (Stamp.series R f a).start →
        Stamp.series R f b = Stamp.series R f ((Stamp.series R f a).start-1) := by
  obtain ⟨x,y,z,s,l⟩ := Stamp.turned (R:=R) (f:=f) a pos
  obtain ⟨u,q⟩ := ph ((Stamp.series R f a).start-1) (by omega)
  have p0 := p.pos
  have p1 := p.span
  have s2 := q.span
  have u0 := q.pos
  have u1 : 10^30*u ≤ R*u := Nat.mul_le_mul_right u big
  have g2 : (Stamp.series R f ((Stamp.series R f a).start-1)).gate =
      (Stamp.series R f ((Stamp.series R f a).start-1)).start + R*u/10 := by
    unfold Stamp.gate; rw [s2,Nat.add_sub_cancel_left]
  refine ⟨?_,x,fun b b1 b2 => ?_⟩
  · have l1 := l
    rw [z,Stamp.later,ite_eq_right (by rw [g2]; omega),Stamp.roll,ite_eq_left (by rw [x]; omega)] at l1
    change (Stamp.series R f a).start-1+1 + R*_ = _ at l1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < R) (by omega)
  · have le : b ≤ (Stamp.series R f a).start-1 := by omega
    obtain ⟨h1,h2⟩ := Stamp.back (R:=R) (f:=f) le (by omega)
    refine (Stamp.persist (R:=R) (f:=f) le (by rw [h2,x]; omega) ?_).symm
    unfold Stamp.gate
    rw [h1,h2,s2,Nat.add_sub_cancel_left]
    omega

/-- The size of a stage at its end has at most one digit more than that at its start. -/
theorem digits_between {v w : ℕ} (h1 : v ≤ w) (h2 : w ≤ 2*v+1) (_pos : 1 ≤ v) : sizeRank v ≤ sizeRank w ∧ sizeRank w ≤ sizeRank v + 1 := by
  refine ⟨sizeRank_mono h1,sizeRank_le.mpr ?_⟩
  have := sizeRank_le.mp (le_refl (sizeRank v))
  rw [pow_succ]; omega

namespace Spot
variable (p : Spot g)

/-- One upper period, in steps. -/
abbrev hi : ℕ := upper (installed g).plan.R p.n

/-- A whole home at c is seen at s with this age and record. -/
def sees (w : Sample (installed g).base) (hw : w ∈ p.waits) (c : ℤ) (P : ℕ → Stamp → Prop) (s : Time) : Prop :=
  ∃ L : Life (p.round w hw), L.c = c ∧ (↑(L.b+1):Time) ≤ s ∧ L.sound s ∧ P (L.age s) (L.tag s)

/-- The home is old, close to the end or the start of a stage, and its size has κ digits. -/
def ripe (κ : ℕ) (a : ℕ) (z : Stamp) : Prop :=
  (a ≤ z.start + 70000*z.width ∨ z.limit ≤ a + 600000*z.width) ∧ 10000000*z.width ≤ a ∧ sizeRank z.width = κ

/-- A small part of a stage of a home with κ digits. -/
def gap (g : Goal) (κ : ℕ) : ℕ := (installed g).plan.R*4^κ/100

/-- The center of a home seen a while ago is seen by the coin rule. -/
def asked (w : Sample (installed g).base) (hw : w ∈ p.waits) (c : ℤ) (l : ℕ) : Prop :=
  coin (installed g) p.n w c l ∧ ∃ s : ℕ, s + 9100*p.hi = l ∧ p.sees w hw c (fun _ _ => True) s

/-- A call of the center c at the date l: the home was close to the end of a stage, and no other body near by asked just before. -/
def call (w : Sample (installed g).base) (hw : w ∈ p.waits) (κ : ℕ) (c : ℤ) (l : ℕ) : Prop :=
  coin (installed g) p.n w c l ∧ (∃ s : ℕ, s + 9100*p.hi = l ∧ p.sees w hw c (ripe κ) s) ∧
    ∀ c' (l' : ℕ), |c'-c| < (((installed g).lev p.n).B:ℤ) → p.asked w hw c' l' → l' ≤ l → (l' = l ∧ c' = c) ∨ l' + gap g κ*p.hi ≤ l

variable {p} {w v : Sample (installed g).base} {hw : w ∈ p.waits} {hv : v ∈ p.waits} {T s t : Time} {c c' : ℤ} {κ κ' l l' : ℕ}
  {P : ℕ → Stamp → Prop}

theorem high_cast : ((installed g).lev p.n).high = ((p.hi:ℕ):Time) := rfl

theorem hi_pos : 0 < p.hi := by
  have : (0:Time) < ((installed g).lev p.n).high := (limits ((installed g).lev p.n)).2.2.1.trans_le (by
    have := (limits ((installed g).lev p.n)).2.2.2.1
    exact this)
  rw [high_cast] at this
  exact_mod_cast this

theorem center_body (L : Life (p.round w hw)) : body (p.round w hw).j L.c L.m.val = L.c := by
  have : L.m.val = center (p.round w hw).j.s := L.born.mid
  rw [body,this,sub_self,zero_mul,add_zero]

theorem sees.core (h : p.sees w hw c P s) : p.core c := by
  obtain ⟨L,rfl,_⟩ := h
  have := near_core (L.home L.m)
  rwa [show body (p.round w hw).j L.c L.m.val = L.c from center_body L] at this

theorem alike.sees (A : p.alike w v T) (seed : Seeded) (hs : s + 9000*((installed g).lev p.n).high ≤ T) (h : p.sees w hw c P s) :
    p.sees v hv c P s := by
  obtain ⟨L,hc,lo,ok,rk⟩ := h
  have hT : (L.b:Time) + 9000*((installed g).lev p.n).high ≤ T :=
    (add_le_add_left ((Nat.cast_le.mpr L.b.le_succ).trans lo) _).trans hs
  have sT := le_self_add.trans hs
  exact ⟨A.life seed L hT,hc,lo,A.sound seed L hT sT ok,by rw [A.tag seed L hT sT,A.age seed L hT sT]; exact rk⟩

theorem call.core (h : p.call w hw κ c l) : p.core c := by
  obtain ⟨_,⟨_,_,h⟩,_⟩ := h
  exact h.core

/-- What the past of a date tells of homes some time before. -/
theorem told (seed : Seeded) (eq : agrees (sites (installed g).plan p.n p.x) t w v) (hs : s + 9006*((installed g).lev p.n).high ≤ t) :
    p.sees w hw c P s ↔ p.sees v hv c P s := by
  have A : p.alike w v (s + 9000*((installed g).lev p.n).high) := alike_of eq (by
    refine le_trans (le_of_eq ?_) hs
    ring)
  exact ⟨A.sees seed le_rfl,A.flip.sees seed le_rfl⟩

theorem step_back {s l : ℕ} (h : s + 9100*p.hi = l) (lt : (l:Time) ≤ t) : (s:Time) + 9006*((installed g).lev p.n).high ≤ t := by
  rw [high_cast]
  refine le_trans ?_ lt
  rw [←h]
  push_cast
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem asked.past (seed : Seeded) (eq : agrees (sites (installed g).plan p.n p.x) t w v) (lt : (l:Time) ≤ t) (h : p.asked w hw c l) :
    p.asked v hv c l := by
  obtain ⟨h1,s,h2,h3⟩ := h
  exact ⟨coin.transfer h1 h3.core.inner eq lt,s,h2,(told seed eq (step_back h2 lt)).mp h3⟩

theorem call.asked (h : p.call w hw κ c l) : p.asked w hw c l := by
  obtain ⟨h1,⟨s,h2,L,h3,h4,h5,_⟩,_⟩ := h
  exact ⟨h1,s,h2,L,h3,h4,h5,trivial⟩

/-- A call depends on the past of its date only. -/
theorem call.past (seed : Seeded) (eq : agrees (sites (installed g).plan p.n p.x) t w v) (lt : (l:Time) ≤ t) (h : p.call w hw κ c l) :
    p.call v hv κ c l := by
  have co := h.core
  obtain ⟨h1,⟨s,h2,h3⟩,h4⟩ := h
  exact ⟨coin.transfer h1 co.inner eq lt,⟨s,h2,(told seed eq (step_back h2 lt)).mp h3⟩,
    fun c' l' d h le => h4 c' l' d (h.past seed eq.flip ((Nat.cast_le.mpr le).trans lt)) le⟩

/-- Two calls are the same, or of bodies which do not overlap, or far apart in time. -/
theorem call.apart (h : p.call w hw κ c l) (h' : p.call w hw κ' c' l') (ne : (c,l) ≠ (c',l')) :
    (((installed g).lev p.n).B:ℤ) ≤ |c-c'| ∨ l + gap g κ'*p.hi ≤ l' ∨ l' + gap g κ*p.hi ≤ l := by
  by_contra! no
  obtain ⟨n1,n2,n3⟩ := no
  rcases le_total l l' with le|le
  · rcases h'.2.2 c l n1 h.asked le with ⟨rfl,rfl⟩|h
    · exact ne rfl
    · omega
  · rcases h.2.2 c' l' (by rw [abs_sub_comm]; exact n1) h'.asked le with ⟨rfl,rfl⟩|h
    · exact ne rfl
    · omega

end Spot

namespace Life
variable {p : Spot g} {w : Sample (installed g).base} {hw : w ∈ p.waits} {L : Life (p.round w hw)} {t : Time} {v : ℕ}

/-- Ages at two dates which are few periods apart. -/
theorem brief (seed : Seeded) {a : Time} (lo : (↑(L.b+1):Time) ≤ a) (ab : a ≤ t) (cap : t ≤ p.stop) (ok : L.sound t) (n : ℕ)
    (span : t ≤ a + (25*n*p.hi:ℕ)) : L.age t ≤ L.age a + n := by
  refine spanMarch (e:=L.round) seed cap ok (L.core seed lo (ab.trans cap) (ok.earlier ab)) ab n (span.trans_eq ?_)
  change _ = a + (n:Time)*(25*((p.hi:ℕ):Time))
  push_cast; ring

/-- Two whole homes at one date, whose centers are less than one body apart, have the same center. -/
theorem meets (seed : Seeded) {M : Life (p.round w hw)} {s : Time} (l1 : (↑(L.b+1):Time) ≤ s) (l2 : (↑(M.b+1):Time) ≤ s) (cap : s ≤ p.stop)
    (ok : L.sound s) (ok' : M.sound s) (near : |M.c-L.c| < (((installed g).lev p.n).B:ℤ)) : M.c = L.c := by
  have a : (p.round w hw).j.present L.c s := by
    have := (L.core seed l1 cap ok).on
    change ((p.round w hw).j.data (body (p.round w hw).j L.c L.m.val) s).kind = .germ at this
    rw [Spot.center_body L] at this
    exact ((installed g).present _ _).mpr (this.trans_ne (by decide : Kind.germ ≠ .vac))
  have b : (p.round w hw).j.present M.c s := by
    have := (M.core seed l2 cap ok').on
    change ((p.round w hw).j.data (body (p.round w hw).j M.c M.m.val) s).kind = .germ at this
    rw [Spot.center_body M] at this
    exact ((installed g).present _ _).mpr (this.trans_ne (by decide : Kind.germ ≠ .vac))
  have B : ((p.round w hw).j.M.B:ℤ) = ((installed g).lev p.n).B := rfl
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · have : M.c + (p.round w hw).j.M.B ≤ L.c := (p.round w hw).j.ground.regular.legal s _ _ b a lt
    rw [B] at this
    rw [abs_lt] at near
    omega
  · have : L.c + (p.round w hw).j.M.B ≤ M.c := (p.round w hw).j.ground.regular.legal s _ _ a b lt
    rw [B] at this
    rw [abs_lt] at near
    omega

theorem rank_pow {v : ℕ} (pos : 1 ≤ v) : 4^sizeRank v ≤ 4*v := by
  rcases h : sizeRank v with _|k
  · omega
  · have : ¬v < 4^k := fun lt => by have := sizeRank_le.mpr lt; omega
    rw [pow_succ]; omega

/-- §21.11. Each later stage of a whole home begins with a call, and its bit is the answer. -/
theorem asks (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ p.stop) (ok : L.sound t) (pos : 0 < (L.tag t).start)
    (young : (L.tag t).start < L.age t) (ph : Phase (installed g).plan.R (L.age t) (L.tag t) v) :
    ∃ n : ℕ, L.b+2 ≤ n ∧ n + 80*((p.hi:ℕ):Time) ≤ t ∧ L.age n = (L.tag t).start ∧
      p.call w hw (sizeRank v) L.c (n + delay (installed g).plan p.n) ∧
      ((SelfOrg.start (installed g).plan p.n:Time) ≤ (n + delay (installed g).plan p.n:ℕ) →
        ((n + delay (installed g).plan p.n:ℕ):Time) ≤ byFinish (installed g).plan p.n → ∀ bit,
          Lift21.reading p.n p.tr (installed g).orbit w (bit,L.c,((n + delay (installed g).plan p.n:ℕ):Time)) ∨
            (face (p.round w hw) L.c L.m t).bit = !bit) := by
  have big : 10^30 ≤ (installed g).plan.R := vast' g
  obtain ⟨n,n1,n2,n3,rise,pick,ans⟩ := L.toss seed lo cap ok pos young
  obtain ⟨O,_,f,_,book,tag₀,_,phs⟩ := L.view seed lo cap ok
  have tag : L.tag t = Stamp.series (installed g).plan.R f (L.age t) := tag₀
  have ph₀ := ph
  have pos₀ := pos
  rw [tag] at ph₀ pos₀
  obtain ⟨wid,lim,same⟩ := Stamp.before big phs ph₀ pos₀
  rw [←tag] at wid lim same
  have rough := ph.past.resolve_left pos.ne'
  have v0 := ph.pos
  have Rv : 10^30*v ≤ (installed g).plan.R*v := Nat.mul_le_mul_right v big
  have site := Spot.center_body L
  rw [show body (p.round w hw).j L.c L.m.val = L.c from site] at pick ans
  have hp : 0 < p.hi := Spot.hi_pos
  have D : delay (installed g).plan p.n ≤ 6*p.hi := by exact_mod_cast delaySmall (installed g).plan p.n
  have nt : (n:Time) ≤ t := le_self_add.trans n2
  have okn := ok.earlier nt
  have capn := nt.trans cap
  -- the home is old
  obtain ⟨N₀,a1,a2,a3,_⟩ := L.firstDate seed lo cap ok (A:=0) (Nat.zero_le _)
  have zero : L.age (↑(L.b+1):Time) = 0 := by
    have := Run.agesTo seed L (u:=(↑(L.b+1):Time)) le_rfl (Nat.cast_le.mpr a1) (a2.trans cap) (ok.earlier a2)
    rw [a3] at this; exact Nat.le_zero.mp this
  have g1 : Spot.gap g (sizeRank v) ≤ (installed g).plan.R*v/25 := by
    have : (installed g).plan.R*4^sizeRank v ≤ 4*((installed g).plan.R*v) := by
      calc _ ≤ (installed g).plan.R*(4*v) := Nat.mul_le_mul_left _ (rank_pow v0)
        _ = _ := by ring
    unfold Spot.gap
    omega
  generalize hG : Spot.gap g (sizeRank v) = G at g1 ⊢
  have old : L.b+1 + (G+20000)*p.hi ≤ n := by
    by_contra! early
    have := L.brief seed (a:=(↑(L.b+1):Time)) (t:=(n:Time)) le_rfl (Nat.cast_le.mpr (by omega)) capn okn (G+800)
      (by exact_mod_cast (by nlinarith : n ≤ L.b+1+25*(G+800)*p.hi))
    rw [zero,n3] at this
    omega
  rw [add_mul] at old
  obtain ⟨On,_⟩ := L.view seed (Nat.cast_le.mpr (by omega : L.b+1 ≤ n)) capn okn
  refine ⟨n,n1,n2,n3,⟨pick,⟨n+delay (installed g).plan p.n-9100*p.hi,by omega,L,rfl,Nat.cast_le.mpr (by omega),?_,?_⟩,?_⟩,by
    intro low high bit
    rw [Nat.cast_add]
    exact ans low high bit⟩
  · exact okn.earlier (Nat.cast_le.mpr (by omega))
  · -- the record there
    generalize hs : n+delay (installed g).plan p.n-9100*p.hi = s
    have sn : (s:Time) ≤ n := Nat.cast_le.mpr (by omega)
    have los : (↑(L.b+1):Time) ≤ s := Nat.cast_le.mpr (by omega)
    have near' := L.brief seed (a:=(s:Time)) (t:=(n:Time)) los sn capn okn 364 (by exact_mod_cast (by omega : n ≤ s+25*364*p.hi))
    rw [n3] at near'
    have st := L.core seed los (sn.trans capn) (okn.earlier sn)
    have tags : L.tag s = Stamp.series (installed g).plan.R f (L.age s) := book s (sn.trans nt) L.m st
    unfold Spot.ripe
    rcases ((Run.agesTo seed L los sn capn okn).trans_eq n3).lt_or_eq with less|eq
    · rw [tags,same _ (by omega) less,lim,wid]
      exact ⟨.inr (by omega),by omega,rfl⟩
    · obtain ⟨o1,o2,o3⟩ := Stamp.opens (R:=(installed g).plan.R) (f:=f) (L.age t)
      rw [←tag] at o1 o2 o3
      obtain ⟨u,q₀⟩ := phs (L.tag t).start o1
      have q : Phase (installed g).plan.R (L.tag t).start (Stamp.series (installed g).plan.R f (L.tag t).start) u := q₀
      have s1 := q.span
      have s2 := ph.span
      rw [o2,o3] at s1
      have uv : u = v := Nat.eq_of_mul_eq_mul_left (by omega : 0 < (installed g).plan.R) (by omega)
      subst uv
      have wide : (Stamp.series (installed g).plan.R f (L.tag t).start).width = u := q.early (by
        rw [q.span_gate,o2]; omega)
      rw [tags,eq,o2,wide]
      exact ⟨.inl (by omega),by omega,rfl⟩
  · rintro c' l' near ⟨co,s',hs',M,rfl,lo',ok',_⟩ le
    by_contra! no
    obtain ⟨no1,no2₀⟩ := no
    have no2 : n + delay (installed g).plan p.n < l' + G*p.hi := by rw [hG] at no2₀; exact no2₀
    have old' : L.b+1 + (G*p.hi+20000*p.hi) ≤ n := old
    clear no2₀ old
    obtain ⟨W,hW⟩ : ∃ W, G*p.hi = W := ⟨_,rfl⟩
    rw [hW] at no2 old'
    have s'n : (s':Time) ≤ n := Nat.cast_le.mpr (by omega)
    have c'c := L.meets seed (Nat.cast_le.mpr (by omega : L.b+1 ≤ s')) lo' (s'n.trans capn) (okn.earlier s'n) ok' near
    have ne : l' ≠ n + delay (installed g).plan p.n := fun h => no1 h c'c
    obtain ⟨n',rfl⟩ : ∃ n', l' = n' + delay (installed g).plan p.n := ⟨l'-delay (installed g).plan p.n,by omega⟩
    have n'n : n' < n := by omega
    have n'n' : (n':Time) ≤ n := Nat.cast_le.mpr n'n.le
    have lo₁ : (↑(L.b+1):Time) ≤ n' := Nat.cast_le.mpr (by omega)
    have live := L.core seed lo₁ (n'n'.trans capn) (okn.earlier n'n')
    have bef : (↑(n'-1):Time) ≤ n := Nat.cast_le.mpr (by omega)
    have before := L.core seed (t:=(↑(n'-1):Time)) (Nat.cast_le.mpr (by omega)) (bef.trans capn) (okn.earlier bef)
    rw [c'c,←site] at co
    have r' : Rise L.round L.c L.m n' := (liveCoin _ L.round L.c L.m n' L.born.mid live before (by omega)).mp co
    have far := laterRise seed _ L.round L.c n On L.m n' r' (Nat.cast_lt.mpr n'n) rise
    have q := L.brief seed (a:=(n':Time)) (t:=(n:Time)) lo₁ n'n' capn okn (G+800) (by
      have : n ≤ n'+25*(G+800)*p.hi := by
        rw [show 25*(G+800)*p.hi = 25*W+20000*p.hi by rw [←hW]; ring]; omega
      exact_mod_cast this)
    have st' := L.core seed lo₁ (n'n'.trans capn) (okn.earlier n'n')
    have tg : L.tag n' = Stamp.series (installed g).plan.R f (L.age n') := book n' (n'n'.trans nt) L.m st'
    have e1 : (L.tag n').limit ≤ L.age n := far
    have e2 : L.age n' = (L.tag n').start := r'.atAge.symm
    have ages : L.age n' ≤ L.age t := Run.agesTo seed L lo₁ (n'n'.trans nt) cap ok
    obtain ⟨u',ph'₀⟩ := phs (L.age n') ages
    have ph' : Phase (installed g).plan.R (L.age n') (Stamp.series (installed g).plan.R f (L.age n')) u' := ph'₀
    rw [←tg] at ph'
    have e3 := ph'.before
    obtain ⟨u,z1,_,z3,z4,_⟩ := Stamp.older big phs ph₀ pos₀
    rw [←tag] at z1 z4
    have up : (installed g).plan.R*v ≤ 3*((installed g).plan.R*u) := by
      have := z1.pos
      calc _ ≤ (installed g).plan.R*(3*u) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    by_cases inn : (Stamp.series (installed g).plan.R f ((L.tag t).start-1)).start < L.age n'
    · obtain ⟨x,_⟩ := Stamp.back (R:=(installed g).plan.R) (f:=f) (d:=L.age n') (a:=(L.tag t).start-1) (by omega) inn
      rw [←tg] at x
      omega
    · omega

end Life
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.asks
