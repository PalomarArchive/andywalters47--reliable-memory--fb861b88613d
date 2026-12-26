module

public import Race.Ring
public import Race.Boxes

/-! §21.11. In a piece of space and time which is measured by the size κ, only a fixed number of calls has this size:
each stands for a box which a whole home has filled just before. -/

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

namespace Spot
variable {p : Spot g} {w : Sample (installed g).base} {hw : w ∈ p.waits} {κ l l' : ℕ} {c c' : ℤ}

/-- A third of the least size with κ digits. -/
def third (κ : ℕ) : ℕ := (4^(κ-1)+2)/3

/-- One upper body. -/
abbrev body' (p : Spot g) : ℕ := ((installed g).lev p.n).B

/-- The time of a box, a small part of a stage. -/
def tall (p : Spot g) (κ : ℕ) : ℕ := (installed g).plan.R*4^κ/4000*p.hi

theorem body'_pos : 0 < p.body' := by
  have := (scales_pos (installed g).plan.large p.n).1
  exact_mod_cast this

/-- The box of a call. -/
theorem call.box (seed : Seeded) (h : p.call w hw κ c l) (cap : (l:Time) ≤ p.stop) :
    1 ≤ κ ∧ p.tall κ + 9100*p.hi ≤ l ∧ ∃ (L : Life (p.round w hw)) (k : ℤ), L.c = c ∧ k ≤ center (p.round w hw).j.s ∧
      center (p.round w hw).j.s < k + third κ ∧
      ∀ i : ℤ, k ≤ i → i < k + third κ → ∀ s : ℕ, l ≤ s + 9100*p.hi + p.tall κ → s + 9100*p.hi ≤ l →
        ∃ a : Address (p.round w hw).j.s, a.val = i ∧ stands L.round L.c a s := by
  obtain ⟨_,⟨s,h2,L,rfl,lo,ok,edge,aged,rank⟩,_⟩ := h
  have capS : (s:Time) ≤ p.stop := (Nat.cast_le.mpr (by omega)).trans cap
  obtain ⟨O,_,f,v,_,tg,ph,_⟩ := L.view seed lo capS ok
  rw [←tg] at ph
  obtain ⟨N,x,y,bN,time,_,x1,y1,size,all⟩ := L.box seed lo capS ok ph aged (.inl edge)
  have w1 : 1 ≤ (L.tag s).width := ph.pos.trans ph.lo
  have r1 := Life.rank_pow w1
  rw [rank] at r1
  have k1 : 1 ≤ κ := by
    by_contra! z
    have : sizeRank (L.tag s).width ≤ 0 := by omega
    have := sizeRank_le.mp this
    omega
  have t3 : (4^(κ-1)+2)/3 ≤ (y.val-x.val+1).toNat := by
    obtain ⟨j,rfl⟩ : ∃ j, κ = j+1 := ⟨κ-1,by omega⟩
    rw [Nat.add_sub_cancel]
    rw [pow_succ] at r1
    omega
  have tall : N + p.tall κ ≤ s := by
    have q : (installed g).plan.R*4^κ/4000 ≤ (installed g).plan.R*(L.tag s).width/1000 := by
      have : (installed g).plan.R*4^κ ≤ 4*((installed g).plan.R*(L.tag s).width) := by
        calc _ ≤ (installed g).plan.R*(4*(L.tag s).width) := Nat.mul_le_mul_left _ r1
          _ = _ := by ring
      omega
    have time : (N:Time) + ((installed g).plan.R*(L.tag s).width/1000:ℕ)*((p.hi:ℕ):Time) ≤ (s:Time) := time
    have time : N + (installed g).plan.R*(L.tag s).width/1000*p.hi ≤ s := by exact_mod_cast time
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ q) _).trans time
  refine ⟨k1,by omega,L,max x.val (center (p.round w hw).j.s - third κ + 1),rfl,?_,?_,fun i i1 i2 s' h1 h3 => ?_⟩
  · have : 1 ≤ third κ := by unfold third; have : 0 < 4^(κ-1) := by positivity
                             omega
    omega
  · omega
  · have a1 : x.val ≤ i := (le_max_left _ _).trans i1
    have a2 : i ≤ y.val := by unfold third at i2; unfold third at i1; omega
    have hx := x.2
    have hy := y.2
    refine ⟨⟨i,⟨hx.1.trans a1,a2.trans_lt hy.2⟩⟩,rfl,all _ a1 a2 s' (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr (by omega))⟩

/-- Two calls whose boxes meet have one center. -/
theorem one_home {L M : Life (p.round w hw)} {s : Time} {a b : Address (p.round w hw).j.s} {z : ℤ}
    (h1 : stands L.round L.c a s) (h2 : stands M.round M.c b s)
    (i1 : body (p.round w hw).j L.c a.val ≤ z ∧ z < body (p.round w hw).j L.c a.val + p.body')
    (i2 : body (p.round w hw).j M.c b.val ≤ z ∧ z < body (p.round w hw).j M.c b.val + p.body') : L.c = M.c := by
  have pr (y : ℤ) (h : ((p.round w hw).j.data y s).kind = .germ) : (p.round w hw).j.present y s :=
    ((installed g).present _ _).mpr (h.trans_ne (by decide : Kind.germ ≠ .vac))
  have p1 := pr _ h1.on
  have p2 := pr _ h2.on
  have same : body (p.round w hw).j L.c a.val = body (p.round w hw).j M.c b.val := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · have : body (p.round w hw).j L.c a.val + (p.body':ℤ) ≤ body (p.round w hw).j M.c b.val := (p.round w hw).j.ground.regular.legal s _ _ p1 p2 lt
      omega
    · have : body (p.round w hw).j M.c b.val + (p.body':ℤ) ≤ body (p.round w hw).j L.c a.val := (p.round w hw).j.ground.regular.legal s _ _ p2 p1 lt
      omega
  have e1 : ((p.round w hw).j.data (body (p.round w hw).j L.c a.val) s).core.val.addr.val = a.val := h1.addr
  have e2 : ((p.round w hw).j.data (body (p.round w hw).j M.c b.val) s).core.val.addr.val = b.val := h2.addr
  rw [same,e2] at e1
  rw [←e1] at same
  unfold body at same
  omega

/-- §21.11. Calls of the size κ in a window of X sizes and T stages. -/
theorem few_calls (seed : Seeded) (I : Finset (ℤ × ℕ)) (X T S : ℕ) (z : ℤ)
    (calls : ∀ i ∈ I, p.call w hw κ i.1 i.2) (cap : ∀ i ∈ I, (i.2:Time) ≤ p.stop)
    (space : ∀ i ∈ I, |i.1-z| ≤ X*(4^κ*p.body':ℕ)) (time : ∀ i ∈ I, S ≤ i.2 ∧ i.2 ≤ S + T*((installed g).plan.R*4^κ*p.hi)) :
    I.card ≤ (24*X+4)*(8000*T+3) := by
  classical
  rcases I.eq_empty_or_nonempty with rfl|⟨i₀,hi₀⟩
  · simp
  have big : 10^30 ≤ (installed g).plan.R := vast' g
  have k1 : 1 ≤ κ := ((calls i₀ hi₀).box seed (cap i₀ hi₀)).1
  have B0 : 0 < p.body' := body'_pos
  have H0 : 0 < p.hi := hi_pos
  have p4 : 1 ≤ 4^κ := Nat.one_le_pow _ _ (by norm_num)
  have big4 : 10^30 ≤ (installed g).plan.R*4^κ := big.trans (Nat.le_mul_of_pos_right _ p4)
  have t0 : 1 ≤ third κ := by unfold third; have : 0 < 4^(κ-1) := by positivity
                              omega
  have t1 : 4^κ ≤ 12*third κ := by
    obtain ⟨j,rfl⟩ : ∃ j, κ = j+1 := ⟨κ-1,by omega⟩
    unfold third
    rw [Nat.add_sub_cancel,pow_succ]
    omega
  generalize hρ : (installed g).plan.R*4^κ/4000 = ρ
  have tall : p.tall κ = ρ*p.hi := by unfold tall; rw [hρ]
  have ρ0 : 10^20 ≤ ρ := by omega
  have ρ1 : (installed g).plan.R*4^κ ≤ 8000*ρ := by omega
  choose! L k hL kc ck all using fun i (hi : i ∈ I) => ((calls i hi).box seed (cap i hi)).2.2
  have low := fun i (hi : i ∈ I) => ((calls i hi).box seed (cap i hi)).2.1
  let b : ℤ × ℕ → Race.Boxes.Box := fun i => ⟨body (p.round w hw).j i.1 (k i),third κ*p.body',i.2-9100*p.hi-p.tall κ,p.tall κ⟩
  have bodies (i : ℤ × ℕ) (a : ℤ) : body (p.round w hw).j i.1 a = i.1+(a-center (p.round w hw).j.s)*p.body' := rfl
  have := Race.Boxes.few_boxes I b (m:=third κ*p.body') (h:=ρ*p.hi) (X:=24*X+3) (T:=8000*T+2) (by positivity) (by positivity)
    (z-X*(4^κ*p.body':ℕ)-(third κ*p.body':ℕ)) (S-9100*p.hi-p.tall κ) (fun i hi => ⟨le_rfl,tall.ge⟩) (fun i hi => ?_) (fun i hi j hj ne x t h1 h2 => ?_)
  · exact this
  · have sp := abs_le.mp (space i hi)
    obtain ⟨tm1,tm2⟩ := time i hi
    have q1 := kc i hi
    have q2 := ck i hi
    have q3 : -(third κ*p.body':ℤ) ≤ (k i-center (p.round w hw).j.s)*p.body' := by nlinarith
    have q4 : (k i-center (p.round w hw).j.s)*p.body' ≤ 0 := by nlinarith
    have q5 : X*(4^κ*p.body') ≤ 12*X*(third κ*p.body') := by
      calc _ ≤ X*(12*third κ*p.body') := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t1)
        _ = _ := by ring
    have q5 : (X:ℤ)*(4^κ*p.body':ℕ) ≤ 12*X*(third κ*p.body':ℕ) := by exact_mod_cast q5
    have q6 : T*((installed g).plan.R*4^κ*p.hi) ≤ 8000*T*(ρ*p.hi) := by
      calc _ ≤ T*(8000*ρ*p.hi) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ρ1)
        _ = _ := by ring
    have q7 : 9100*p.hi ≤ ρ*p.hi := Nat.mul_le_mul_right _ (by omega)
    have l1 := low i hi
    rw [tall] at l1 ⊢
    change z-X*(4^κ*p.body':ℕ)-(third κ*p.body':ℕ) ≤ i.1+(k i-center (p.round w hw).j.s)*p.body' ∧
      i.1+(k i-center (p.round w hw).j.s)*p.body'+(third κ*p.body':ℕ) ≤ z-X*(4^κ*p.body':ℕ)-(third κ*p.body':ℕ)+((24*X+3:ℕ):ℤ)*(third κ*p.body':ℕ) ∧
      S-9100*p.hi-ρ*p.hi ≤ i.2-9100*p.hi-p.tall κ ∧ i.2-9100*p.hi-p.tall κ+p.tall κ ≤ S-9100*p.hi-ρ*p.hi+(8000*T+2)*(ρ*p.hi)
    rw [tall]
    have e1 : (8000*T+2)*(ρ*p.hi) = 8000*T*(ρ*p.hi)+2*(ρ*p.hi) := by ring
    have e2 : ((24*X+3:ℕ):ℤ)*(third κ*p.body':ℕ) = 24*X*(third κ*p.body':ℕ)+3*(third κ*p.body':ℕ) := by push_cast; ring
    rw [e1,e2]
    push_cast at *
    refine ⟨by linarith,by linarith,by omega,by omega⟩
  · -- the two boxes
    obtain ⟨x1,x2,x3,x4⟩ : body (p.round w hw).j i.1 (k i) ≤ x ∧ x < body (p.round w hw).j i.1 (k i)+(third κ*p.body':ℕ) ∧
      i.2-9100*p.hi-p.tall κ ≤ t ∧ t < i.2-9100*p.hi-p.tall κ+p.tall κ := h1
    obtain ⟨y1,y2,y3,y4⟩ : body (p.round w hw).j j.1 (k j) ≤ x ∧ x < body (p.round w hw).j j.1 (k j)+(third κ*p.body':ℕ) ∧
      j.2-9100*p.hi-p.tall κ ≤ t ∧ t < j.2-9100*p.hi-p.tall κ+p.tall κ := h2
    have cell (i : ℤ × ℕ) (z1 : body (p.round w hw).j i.1 (k i) ≤ x) (z2 : x < body (p.round w hw).j i.1 (k i)+(third κ*p.body':ℕ)) :
        ∃ a : ℤ, k i ≤ a ∧ a < k i + third κ ∧ body (p.round w hw).j i.1 a ≤ x ∧ x < body (p.round w hw).j i.1 a + p.body' := by
      have Bz : (0:ℤ) < p.body' := by exact_mod_cast B0
      have m1 := Int.emod_add_mul_ediv (x-body (p.round w hw).j i.1 (k i)) p.body'
      have m2 := Int.emod_nonneg (x-body (p.round w hw).j i.1 (k i)) Bz.ne'
      have m3 := Int.emod_lt_of_pos (x-body (p.round w hw).j i.1 (k i)) Bz
      generalize hq : (x-body (p.round w hw).j i.1 (k i))/p.body' = q at m1
      have q0 : 0 ≤ q := hq ▸ Int.ediv_nonneg (by omega) Bz.le
      have q1 : q < third κ := by
        rw [←hq]
        refine Int.ediv_lt_of_lt_mul Bz ?_
        push_cast at z2
        linarith
      have e : body (p.round w hw).j i.1 (k i+q) = body (p.round w hw).j i.1 (k i)+p.body'*q := by rw [bodies,bodies]; ring
      exact ⟨k i+q,by omega,by omega,by rw [e]; linarith,by rw [e]; linarith⟩
    obtain ⟨a,a1,a2,a3,a4⟩ := cell i x1 x2
    obtain ⟨a',a1',a2',a3',a4'⟩ := cell j y1 y2
    have l1 := low i hi
    have l2 := low j hj
    obtain ⟨α,rfl,st⟩ := all i hi a a1 a2 t (by omega) (by omega)
    obtain ⟨β,rfl,st'⟩ := all j hj a' a1' a2' t (by omega) (by omega)
    rw [←hL i hi] at a3 a4
    rw [←hL j hj] at a3' a4'
    have cc := one_home st st' ⟨a3,a4⟩ ⟨a3',a4'⟩
    rw [hL i hi,hL j hj] at cc
    have gaps : p.tall κ ≤ gap g κ*p.hi := Nat.mul_le_mul_right _ (by
      change (installed g).plan.R*4^κ/4000 ≤ (installed g).plan.R*4^κ/100
      omega)
    rcases (calls i hi).apart (calls j hj) ne with h|h|h
    · rw [cc,sub_self,abs_zero] at h
      exact absurd (Int.natCast_pos.mpr B0) (not_lt.mpr h)
    · have h := (Nat.add_le_add_left gaps _).trans h
      clear gaps tall hρ ρ1 big4 ρ0
      generalize p.tall κ = A at *
      omega
    · have h := (Nat.add_le_add_left gaps _).trans h
      clear gaps tall hρ ρ1 big4 ρ0
      generalize p.tall κ = A at *
      omega

end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.few_calls
