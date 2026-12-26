module

public import Race.Surge
public import Race.Print

/-! §§19, 21.11. The home which has turned into a colony is a window of a whole colony with small ages. Such a window gives the
arrival which the round was waiting for. So no home of a pending round comes this far. -/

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
variable {g : Goal} {e : Round g} {c x : ℤ} {d : Bool} {β : Option Bool} {p n N v : ℕ}

section
variable (E : Eve e c d β p n N)
include E

theorem Eve.hue (X : spot e x) (a : p ≤ v) (b : v ≤ n) (nN : n ≤ N) : (at' e c x v).core.val.color = d := by
  obtain ⟨k,hk⟩ : ∃ k, k = n - v := ⟨_,rfl⟩
  induction k generalizing v with
  | zero => obtain rfl : v = n := by omega
            exact (E.start x X).ink
  | succ k ih =>
    have later := ih (v:=v+1) (by omega) (by omega) (by omega)
    have S := E.old v a b
    rcases E.step X (by omega) (S.live X).1 with ⟨_,eq⟩|⟨_,m,mv,_,same,act⟩
    · rw [←eq]; exact later
    · rw [←same m le_rfl mv]
      have here := same m le_rfl mv
      have on := (E.old (v+1) (by omega) (by omega)).live X
      have := act.live_hue (by change (at' e c x m).kind.live; rw [here]; exact S.live X) on.1
      exact this.symm.trans later

/-- **The end**: a home does not come to its last age in a pending round. -/
theorem never (len : N = n+(7*(e.j.s.Q+1)+900000000001)*hi e.j) : False := by
  have pos := hiPos e
  have hh : e.j.s.high = ((hi e.j:ℕ):Time) := rfl
  have q := (stages e.j.s).1
  have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
  have grid0 : ⌊e.stop⌋₊ ≤ n := Nat.floor_le_of_le (le_self_add.trans E.far)
  have grid1 : p ≤ ⌊e.stop⌋₊ := Nat.le_floor E.before
  have stopLt : e.stop < n := by
    refine lt_of_lt_of_le (lt_add_of_pos_right _ ?_) E.far
    exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) pos)
  obtain ⟨v₀,hv₀⟩ : ∃ v₀, v₀ = n+7*(e.j.s.Q+1)*hi e.j := ⟨_,rfl⟩
  have split : (7*(e.j.s.Q+1)+900000000001)*hi e.j = 7*(e.j.s.Q+1)*hi e.j + 900000000001*hi e.j := by ring
  have T₀ := E.tide (v:=v₀) (by omega) (by omega)
  have all : ∀ x, within e x → ∃ b, Done e c d n x b v₀ := fun x I => T₀.done E I (by omega) ((T₀.either E I (by omega)).resolve_left fun h => by
    have a := T₀.soon E (by omega) (by omega) I h
    have b : 7*(x.natAbs+1)*hi e.j ≤ 7*(e.j.s.Q+1)*hi e.j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ I.small)
    omega)
  have inn : ∀ i : ℕ, i < e.j.s.Q → within e ((i:ℤ)-center e.j.s) := fun i h => by unfold within; omega
  choose! b hb using all
  obtain ⟨i₀,i₁,top⟩ : ∃ i₀ < e.j.s.Q, ∀ i < e.j.s.Q, b ((i:ℤ)-center e.j.s) ≤ b ((i₀:ℤ)-center e.j.s) := by
    obtain ⟨i,a,h⟩ := (Finset.range e.j.s.Q).exists_max_image (fun i : ℕ => b ((i:ℤ)-center e.j.s)) ⟨0,Finset.mem_range.mpr (by omega)⟩
    exact ⟨i,Finset.mem_range.mp a,fun k l => h k (Finset.mem_range.mpr l)⟩
  obtain ⟨B,hB⟩ : ∃ B, B = b ((i₀:ℤ)-center e.j.s) := ⟨_,rfl⟩
  have B1 := (hb _ (inn i₀ i₁)).born.from₀
  have B2 := (hb _ (inn i₀ i₁)).born.upto
  rw [←hB] at B1 B2 top
  -- all later dates
  have born : ∀ v, n ≤ v → v ≤ N → ∀ i < e.j.s.Q, b ((i:ℤ)-center e.j.s) ≤ v → Done e c d n ((i:ℤ)-center e.j.s) (b ((i:ℤ)-center e.j.s)) v := by
    intro v a k i l le
    have T := E.tide a k
    have I := inn i l
    have D := hb _ I
    rcases T.cell _ I with ⟨b',D'⟩|⟨G,_⟩
    · have : b' = b ((i:ℤ)-center e.j.s) := by
        rcases Nat.le_total v v₀ with h|h
        · exact D'.born.one D.born h
        · exact (D.born.one D'.born h).symm
      rwa [this] at D'
    · exfalso
      exact Kind.noConfusion ((G _ D.born.from₀ le).symm.trans (D.born.now _ le_rfl D.born.upto))
  have place' : ∀ i : ℕ, Nineteen.place e.j.s (body e.j c 0) i = body e.j c (center e.j.s + ((i:ℤ)-center e.j.s)) := fun i => by
    unfold Nineteen.place body; ring
  have row : ∀ (i : ℕ) (t : Time), stateRow e.j.r e.j.h (body e.j c 0) t i = (at' e c ((i:ℤ)-center e.j.s) t).core.val := fun i t => by
    change e.j.r.state (e.j.h (Nineteen.place e.j.s (body e.j c 0) i) t) = _
    rw [place']; rfl
  obtain ⟨V,hV⟩ : ∃ V : ℕ, V = B+900000000001*hi e.j := ⟨_,rfl⟩
  have capV : V ≤ N := by omega
  have eqV : ((B:ℕ):Time)+900000000001*e.j.s.high = ((V:ℕ):Time) := by rw [hV,hh]; push_cast; ring
  have cross : ∀ i < e.j.s.Q, Cross e (body e.j c 0) (V:Time) d i ((b ((i:ℤ)-center e.j.s):ℕ):Time) := by
    intro i l
    have I := inn i l
    have D := hb _ I
    have le := top i l
    have nb := D.born.from₀
    have gm := (E.start _ I.spot).germ
    have ne : n ≠ b ((i:ℤ)-center e.j.s) := fun h => by
      have := D.born.now _ le_rfl D.born.upto
      rw [←h,gm] at this
      exact Kind.noConfusion this
    obtain ⟨u,hu⟩ : ∃ u, b ((i:ℤ)-center e.j.s) = u+1 := ⟨b ((i:ℤ)-center e.j.s)-1,by omega⟩
    refine ⟨stopLt.trans_le (Nat.cast_le.mpr nb),Nat.cast_le.mpr (by omega),?_,?_,fun r ⟨r1,r2⟩ => ?_⟩
    · rw [hu,place']
      refine switchAt (j:=e.j) fun h => ?_
      have k1 := D.born.old u (by omega) (by omega)
      have k2 := D.born.now (u+1) (by omega) (by omega)
      have : at' e c ((i:ℤ)-center e.j.s) (u+1:ℕ) = at' e c ((i:ℤ)-center e.j.s) u := congrArg (fun z => (e.j.cell z).2) h
      rw [this,k1] at k2
      exact Kind.noConfusion k2
    · rw [row]
      have live : (at' e c ((i:ℤ)-center e.j.s) e.stop).kind = .germ := by
        rw [atGrid]; exact (E.old _ grid1 grid0).germ _ I.spot
      have := beforeCompute g e (E.seed g e.j) (room1024 e) _ (homeNear E.home I.spot) e.stop le_rfl live
      have u : e.j.s.U = 2*e.j.s.compute + scale e.j.s + 13*e.j.s.Q := by
        unfold Level.U Level.stop Level.growing Level.process Level.compute scale; ring
      have k : 1024*scale e.j.s ≤ e.j.s.compute := by
        rw [Level.compute,mul_assoc e.j.s.plan.K,mul_assoc e.j.s.plan.K]
        exact Nat.mul_le_mul_right _ (room1024 e)
      have sc : 400000000*e.j.s.Q ≤ scale e.j.s := by
        have p : 1 ≤ e.j.s.next.P := (Eleven.lengths e.j.s.plan (e.j.s.n+1)).2.2.1
        exact Nat.mul_le_mul_right _ ((huge g).trans (Nat.le_mul_of_pos_right _ p))
      change (at' e c ((i:ℤ)-center e.j.s) e.stop).core.val.age.val < e.j.s.compute at this
      omega
    · have f1 : ⌊e.stop⌋₊ ≤ ⌊r⌋₊ := Nat.floor_le_floor r1
      have f2 : ⌊r⌋₊ ≤ V := Nat.floor_le_of_le r2
      have val : center e.j.s + ((i:ℤ)-center e.j.s) = i := by ring
      rw [row]
      change (at' e c ((i:ℤ)-center e.j.s) r).core.val.addr.val = i ∧ (at' e c ((i:ℤ)-center e.j.s) r).core.val.color = d ∧
        (r < _ → (at' e c ((i:ℤ)-center e.j.s) r).kind = .germ) ∧ (_ ≤ r → (at' e c ((i:ℤ)-center e.j.s) r).kind = .member)
      rw [atGrid]
      rcases Nat.lt_or_ge ⌊r⌋₊ (b ((i:ℤ)-center e.j.s)) with h|h
      · have no : ¬((b ((i:ℤ)-center e.j.s):ℕ):Time) ≤ r := fun k => absurd (Nat.le_floor k) (not_le.mpr h)
        rcases Nat.lt_or_ge ⌊r⌋₊ n with k|k
        · have S := E.old ⌊r⌋₊ (by omega) k.le
          exact ⟨(S.addr _ I.spot).trans val,E.hue I.spot (by omega) k.le (by omega),fun _ => S.germ _ I.spot,fun k => (no k).elim⟩
        · have on := D.born.old _ k h
          have G := ((E.tide k (by omega)).state E I on).1
          exact ⟨G.addr.trans val,G.ink,fun _ => on,fun k => (no k).elim⟩
      · have D' := born ⌊r⌋₊ (by omega) (by omega) i l h
        exact ⟨D'.body.addr.trans val,D'.body.ink,fun k => absurd ((Nat.floor_lt zero_le).mpr k) (not_lt.mpr h),fun _ => D'.body.member⟩
  have look : e.stop+Nineteen.lookback e.j.s ≤ (B:Time) := by
    refine le_trans (add_le_add_right ?_ _) (E.far.trans (Nat.cast_le.mpr B1))
    have : Nineteen.lookback e.j.s = 2*e.j.s.Q*hi e.j := rfl
    rw [this]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have W : Window e (body e.j c 0) (B:Time) := by
    refine ⟨E.home ⟨0,?_⟩,?_,look,⟨i₀,i₁,d,?_⟩,?_,fun t ⟨t1,t2⟩ => ?_⟩
    · rw [Set.mem_Ico]; omega
    · have a : SelfOrg.start e.j.s.plan e.j.s.n ≤ 4529*hi e.j := by
        have h := (rise_bounds e.j.s.plan e.j.s.n).2
        have : hi e.j = Eleven.upper e.j.s.plan.R e.j.s.n := rfl
        rw [this]
        norm_num [SelfOrg.start,C₂,Twelve.span₀]
        omega
      have b : 4529*hi e.j ≤ 2000*e.j.s.Q*hi e.j := Nat.mul_le_mul_right _ (by omega)
      exact (Nat.cast_le.mpr (a.trans b)).trans ((le_add_self.trans E.far).trans (Nat.cast_le.mpr B1))
    · rw [eqV]
      have := cross i₀ i₁
      rwa [←hB] at this
    · rw [eqV]
      exact ⟨E.paid,look.trans (Nat.cast_le.mpr (by omega)),E.finish capV,d,fun i l => ⟨_,cross i l⟩⟩
    rw [eqV] at t2
    have f1 : B ≤ ⌊t⌋₊ := Nat.le_floor t1
    have f2 : ⌊t⌋₊ ≤ V := Nat.floor_le_of_le t2
    have H := E.tide (v:=⌊t⌋₊) (by omega) (by omega)
    have D : ∀ i < e.j.s.Q, Done e c d n ((i:ℤ)-center e.j.s) (b ((i:ℤ)-center e.j.s)) ⌊t⌋₊ := fun i l =>
      born _ (by omega) (by omega) i l ((top i l).trans f1)
    have row' : ∀ i : ℕ, stateRow e.j.r e.j.h (body e.j c 0) t i = (at' e c ((i:ℤ)-center e.j.s) (⌊t⌋₊:ℕ)).core.val := fun i => by
      rw [row,atGrid]
    have mem : ∀ i < e.j.s.Q, (at' e c ((i:ℤ)-center e.j.s) (⌊t⌋₊:ℕ)).core.val.kind = .member := fun i l => (D i l).body.member
    have lives : ∀ i < e.j.s.Q, (stateRow e.j.r e.j.h (body e.j c 0) t i).kind.live := fun i l => by rw [row',mem i l]; decide
    have bond : ∀ i, i+1 < e.j.s.Q → siblings (stateRow e.j.r e.j.h (body e.j c 0) t i) (stateRow e.j.r e.j.h (body e.j c 0) t (i+1)) true := by
      intro i l
      have eq : (((i+1:ℕ):ℤ)-center e.j.s) = ((i:ℤ)-center e.j.s)+sign true := by simp only [sign,ite_true]; push_cast; ring
      rw [row',row',eq]
      refine H.joint _ true (inn i (by omega)) (by rw [←eq]; exact inn _ l) (D i (by omega)).body.member ?_
      rw [←eq]; exact (D (i+1) l).body.member
    refine ⟨⟨⟨⟨lives,bond⟩,fun i l => ?_⟩,⟨⟨lives,bond⟩,fun i l => ?_⟩,fun i l => ⟨?_,?_⟩⟩,?_⟩
    · have l : i < e.j.s.Q := l
      rw [row']
      have := (D i l).body.addr
      change (at' e c ((i:ℤ)-center e.j.s) (⌊t⌋₊:ℕ)).core.val.addr.val % (e.j.s.Q:ℤ) = _
      rw [this,show center e.j.s + ((i:ℤ)-center e.j.s) = i by ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · rcases (link_facts _ _ _ (bond i l)).1 with h|h
      · exact h
      exfalso
      rw [row',row'] at h
      have l : i+1 < e.j.s.Q := l
      have a := (D i (by omega)).young E H (by omega)
      have b := (D (i+1) l).young E H (by omega)
      rcases h with ⟨_,h⟩|⟨_,h⟩
      · exact b.ne h.2
      · exact a.ne h.2
    · rw [place']
      refine ((installed g).present _ _).mpr ?_
      change (at' e c ((i:ℤ)-center e.j.s) t).kind ≠ .vac
      rw [atGrid,(D i l).body.member]; decide
    · rw [row']; exact mem i l
    · unfold lowRow
      rw [row']
      have l : e.j.s.Q/2 < e.j.s.Q := by omega
      exact ((D (e.j.s.Q/2) l).low E H (by omega)).1
  refine e.waiting.2 (W.arrives E.seed ?_)
  change e.stop + 1033*(e.j.s.Q:Time)*e.j.s.high ≤ B
  refine le_trans (add_le_add_right ?_ _) (E.far.trans (Nat.cast_le.mpr B1))
  rw [hh]; push_cast
  gcongr
  norm_num
end
#print axioms never

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
