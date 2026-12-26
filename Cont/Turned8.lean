module

public import Cont.TurnedR

/-! **The record of a conversion, with the link of two members as a layering of ages.** The clause `keep` of `Ties` (the link of
two members lasts one more date) is replaced: two members of the row are linked when their ages are layered toward the centre
(`Knit.pair`), and the layering is an invariant, by the clause `Walk.walk`: a member goes one age up only on a read of one of
the last H dates which allowed it. The clause speaks of members below the last ages only, so the theorem asks `low`.

`Turn.layered`: no cell is lost, the joints hold, and two neighbouring members are layered, at every date. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth

/-- The ages of positions i and i+1 are layered: the one nearer to the centre (`lead i`: it is i) is level or one ahead. -/
def Lay (lead : ℕ → Prop) (age : ℕ → ℕ → ℕ) (i n : ℕ) : Prop :=
  (lead i → age (i+1) n ≤ age i n ∧ age i n ≤ age (i+1) n+1) ∧ (¬lead i → age i n ≤ age (i+1) n ∧ age (i+1) n ≤ age i n+1)

structure Walk (H U Q N : ℕ) (lead : ℕ → Prop) (arm mem : ℕ → ℕ → Prop) (age : ℕ → ℕ → ℕ) : Prop where
  walk : ∀ i n, i < Q → H ≤ n → n+1 ≤ N → mem i n → mem i (n+1) → age i n+3 ≤ U →
    age i (n+1) = age i n ∨ (age i (n+1) = age i n+1 ∧ ∃ u, u ≤ n ∧ n < u+H ∧ mem i u ∧ age i u = age i n ∧
      (i+1 < Q → mem (i+1) u → Lay lead age i u →
        (lead i → age i u ≤ age (i+1) u) ∧ (¬lead i → age i u+1 ≤ age (i+1) u)) ∧
      (i+1 < Q → arm (i+1) u → age i u = 0 → age (i+1) u+1 = U → False) ∧
      (∀ k, k+1 = i → mem k u → Lay lead age k u → (lead k → age i u+1 ≤ age k u) ∧ (¬lead k → age i u ≤ age k u)))

structure Knit (H E U Q N : ℕ) (lead : ℕ → Prop) (arm mem : ℕ → ℕ → Prop) (age : ℕ → ℕ → ℕ) (sib : ℕ → ℕ → Prop) : Prop where
  arms : ∀ i n, i+1 < Q → arm i n → arm (i+1) n → age (i+1) n ≤ age i n → age i n ≤ age (i+1) n+1 → sib i n
  seam : ∀ i n, i+1 < Q → mem i n → arm (i+1) n → age i n = 0 → age (i+1) n+1 = U → sib i n
  pair : ∀ i n, i+1 < Q → mem i n → mem (i+1) n → Lay lead age i n → sib i n
  young : ∀ i m n, i < Q → H ≤ m → m ≤ n → n ≤ m+E+H+1 → n ≤ N → (∀ q, m ≤ q → q ≤ n → arm i q ∨ mem i q) →
    arm i m → mem i n → age i n = 0
  die : ∀ i n, i < Q → 6*H+3*E ≤ n → n+1 ≤ N → (∀ k, k < Q → ∀ q ≤ n, arm k q ∨ mem k q) → (arm i n ∨ mem i n) →
    ¬(arm i (n+1) ∨ mem i (n+1)) →
    ∃ m, m+6*H+3*E ≤ n ∧ ∀ q, m ≤ q → q+2*H ≤ n →
      ∃ u, q ≤ u ∧ u ≤ q+2*H ∧ ((i+1 < Q ∧ ¬sib i u) ∨ (∃ k, k+1 = i ∧ ¬sib k u) ∨
        (i+1 < Q ∧ arm i u ∧ age i u+1 = U ∧ arm (i+1) u ∧ age (i+1) u+1 ≠ U))

namespace Turn
variable {H E U Q N : ℕ} {lead : ℕ → Prop} {arm mem : ℕ → ℕ → Prop} {age : ℕ → ℕ → ℕ} {sib : ℕ → ℕ → Prop}

/-- **No cell is lost, and neighbouring members are layered.** `s` is the first date; over the first three dwells after it the
row is a full linked arm. -/
theorem layered (T : Turn H E U Q N arm mem age) (W : Walk H U Q N lead arm mem age) (B : Knit H E U Q N lead arm mem age sib)
    {s : ℕ} (H1 : 1 ≤ H) (sH : 4*H+E ≤ s) (fill : ∀ i, i < Q → ∀ m, m ≤ s+6*H+3*E → arm i m)
    (link : ∀ i, i+1 < Q → ∀ m, s ≤ m → m ≤ s+6*H+3*E → age (i+1) m ≤ age i m ∧ age i m ≤ age (i+1) m+1)
    (low : ∀ i n, i < Q → n ≤ N → mem i n → age i n+3 ≤ U) :
    ∀ n, n ≤ N → (∀ i, i < Q → arm i n ∨ mem i n) ∧
      (s ≤ n → ∀ i, i+1 < Q → Joint U arm mem age i n ∧ (mem i n → mem (i+1) n → Lay lead age i n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro nN
  rcases Nat.lt_or_ge (s+6*H+3*E) n with far|near
  swap
  · refine ⟨fun i iQ => .inl (fill i iQ n near),fun sn i iQ => ?_⟩
    have x := fill i (by omega) n near
    have y := fill (i+1) iQ n near
    exact ⟨⟨fun _ _ => link i iQ n sn near,fun m _ => (T.one _ _ x m).elim,fun _ m => (T.one _ _ y m).elim⟩,
      fun m _ => (T.one _ _ x m).elim⟩
  obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  have full : ∀ k, k < Q → ∀ m ≤ n, arm k m ∨ mem k m := fun k kQ m mn => (ih m (by omega) (by omega)).1 k kQ
  have inv : ∀ m, s ≤ m → m ≤ n → ∀ i, i+1 < Q → Joint U arm mem age i m ∧ (mem i m → mem (i+1) m → Lay lead age i m) :=
    fun m sm mn => (ih m (by omega) (by omega)).2 sm
  have T' := T.first (show n ≤ N by omega)
  -- an arm cell beside an outer member converts
  have soon : ∀ i m, i+1 < Q → s ≤ m → m+E ≤ n → arm i m → mem (i+1) m → mem i (m+E) := fun i m iQ sm mn x y =>
    T'.brief iQ (by omega) mn full (inv m sm (by omega) i iQ).1 x y
  -- no position is lost
  have fill' : ∀ i, i < Q → arm i (n+1) ∨ mem i (n+1) := by
    intro i iQ
    by_contra lost
    obtain ⟨m,mn,al⟩ := B.die i n iQ (by omega) nN full (full i iQ n le_rfl) lost
    have lone : ∀ q, s ≤ q → q ≤ n → ((i+1 < Q ∧ ¬sib i q) ∨ (∃ k, k+1 = i ∧ ¬sib k q) ∨
        (i+1 < Q ∧ arm i q ∧ age i q+1 = U ∧ arm (i+1) q ∧ age (i+1) q+1 ≠ U)) →
        (i+1 < Q ∧ arm i q ∧ mem (i+1) q) ∨ (∃ k, k+1 = i ∧ arm k q ∧ mem i q) ∨
          (i+1 < Q ∧ arm i q ∧ age i q+1 = U ∧ arm (i+1) q ∧ age (i+1) q+1 ≠ U) := by
      intro q sq qn al
      rcases al with ⟨iq,no⟩|⟨k,rfl,no⟩|wt
      · obtain ⟨J,M⟩ := inv q sq qn i iq
        rcases full i iQ q qn with x|x <;> rcases full (i+1) iq q qn with y|y
        · exact (no (B.arms i q iq x y (J.1 x y).1 (J.1 x y).2)).elim
        · exact .inl ⟨iq,x,y⟩
        · exact (no (B.seam i q iq x y (J.2.1 x y).1 (J.2.1 x y).2)).elim
        · exact (no (B.pair _ _ iq x y (M x y))).elim
      · obtain ⟨J,M⟩ := inv q sq qn k iQ
        rcases full k (by omega) q qn with x|x <;> rcases full (k+1) iQ q qn with y|y
        · exact (no (B.arms k q iQ x y (J.1 x y).1 (J.1 x y).2)).elim
        · exact .inr (.inl ⟨k,rfl,x,y⟩)
        · exact (no (B.seam k q iQ x y (J.2.1 x y).1 (J.2.1 x y).2)).elim
        · exact (no (B.pair _ _ iQ x y (M x y))).elim
      · exact .inr (.inr wt)
    -- a member seen alone gets its inner partner and is never seen alone again
    have second : ∀ q, m ≤ q → s ≤ q → q+4*H+E ≤ n → mem i q → False := by
      intro q mq sq qn mi
      obtain ⟨u,qu,uq,al1⟩ := al q mq (by omega)
      have mu := T'.settled (full i iQ) (by omega) qu mi
      rcases lone u (by omega) (by omega) al1 with ⟨_,x,_⟩|⟨k,rfl,x,y⟩|⟨_,x,_⟩
      · exact T.one _ _ x mu
      swap
      · exact T.one _ _ x mu
      have mk := soon k u iQ (by omega) (by omega) x y
      obtain ⟨v,uv,vu,al2⟩ := al (u+E) (by omega) (by omega)
      have mv := T'.settled (full (k+1) iQ) (by omega) (show q ≤ v by omega) mi
      have mk' := T'.settled (full k (by omega)) (by omega) uv mk
      rcases lone v (by omega) (by omega) al2 with ⟨_,x',_⟩|⟨k',e,x',_⟩|⟨_,x',_⟩
      · exact T.one _ _ x' mv
      swap
      · exact T.one _ _ x' mv
      · obtain rfl : k' = k := by omega
        exact T.one _ _ x' mk'
    -- a cell at the last age has converted two rounds later: the cell outside it follows, then it finishes
    have rest : ∀ u, i+1 < Q → s ≤ u → u+2*E ≤ n → arm i u → age i u+1 = U → mem i (u+2*E) := by
      intro u iq su un x top
      refine (full i iQ _ un).resolve_left fun h => ?_
      have arms : ∀ r, u ≤ r → r ≤ u+2*E → arm i r ∧ age i r+1 = U := fun r ur ru => by
        have xr := (T'.since (full i iQ) ru un h).1
        have := (T'.since (full i iQ) ur (by omega) xr).2
        have := T.cap i r xr
        exact ⟨xr,by omega⟩
      refine T'.ends i (u+E) iQ (by omega) (by omega) (fun r a b => (arms r (by omega) (by omega)).1)
        (arms (u+E) (by omega) (by omega)).2 fun iq r a b => ?_
      refine (full (i+1) iq r (by omega)).elim (fun y => .inr ⟨y,?_⟩) .inl
      have ye := (T'.since (full (i+1) iq) a (by omega) y)
      have := T'.prompt i u iq (by omega) (by omega) (fun k kQ q qu => full k kQ q (by omega))
        (fun q _ qu => (T'.since (full (i+1) iq) qu (by omega) ye.1).1) (fun q uq qu => .inr (arms q uq (by omega))) x
      have := T.cap (i+1) r y
      omega
    have sm : s ≤ m := by
      by_contra early
      obtain ⟨u,su,us,al1⟩ := al s (by omega) (by omega)
      rcases lone u su (by omega) al1 with ⟨iq,_,y⟩|⟨k,rfl,_,y⟩|⟨iq,x,top,_,_⟩
      · exact T.one _ _ (fill (i+1) iq u (by omega)) y
      · exact T.one _ _ (fill (k+1) iQ u (by omega)) y
      · exact second (u+2*E) (by omega) (by omega) (by omega) (rest u iq (by omega) (by omega) x top)
    obtain ⟨u,mu,um,al1⟩ := al m le_rfl (by omega)
    rcases lone u (by omega) (by omega) al1 with ⟨iq,x,y⟩|⟨k,rfl,x,y⟩|⟨iq,x,top,_,_⟩
    · exact second (u+E) (by omega) (by omega) (by omega) (soon i u iq (by omega) (by omega) x y)
    · exact second u mu (by omega) (by omega) y
    · exact second (u+2*E) (by omega) (by omega) (by omega) (rest u iq (by omega) (by omega) x top)
  have full' : ∀ k, k < Q → ∀ m ≤ n+1, arm k m ∨ mem k m := fun k kQ m mn => by
    rcases Nat.lt_or_ge n m with h|h
    · rw [show m = n+1 by omega]; exact fill' k kQ
    · exact full k kQ m h
  have T1 := T.first nN
  refine ⟨fill',fun _ i iQ => ?_⟩
  have J := T1.step iQ (by omega) le_rfl full' (fun m mn nm => (inv m (by omega) mn i iQ).1) H1
  refine ⟨J,fun x y => ?_⟩
  have zero : age i (n+1) = 0 → age (i+1) (n+1) = 0 → Lay lead age i (n+1) := fun e f =>
    ⟨fun _ => by omega,fun _ => by omega⟩
  have now := inv n (by omega) le_rfl i iQ
  -- the ages of a member do not go down
  have mm : ∀ k, k < Q → ∀ u m, H ≤ u → u ≤ m → m ≤ n+1 → mem k u → mem k m ∧ age k u ≤ age k m := by
    intro k kQ u m Hu um
    induction m, um using Nat.le_induction with
    | base => exact fun _ h => ⟨h,le_rfl⟩
    | succ m um ih =>
      intro mn h
      obtain ⟨hm,le⟩ := ih (by omega) h
      have hm' : mem k (m+1) := (full' k kQ (m+1) mn).resolve_left (T.stays k m (by omega) hm)
      have := W.walk k m kQ (by omega) (by omega) hm hm' (low k m kQ (by omega) hm)
      exact ⟨hm',by omega⟩
  rcases full i (by omega) n le_rfl with x0|x0 <;> rcases full (i+1) iQ n le_rfl with y0|y0
  · exact zero (T.wait i n (by omega) (by omega) nN x0 x).2.1 (T.wait (i+1) n iQ (by omega) nN y0 y).2.1
  · -- the outer member is young
    refine zero (T.wait i n (by omega) (by omega) nN x0 x).2.1 ?_
    rcases full (i+1) iQ (n-E) (by omega) with z|z
    · exact B.young (i+1) (n-E) (n+1) iQ (by omega) (by omega) (by omega) nN
        (fun q _ qn => full' (i+1) iQ q qn) z y
    · have x1 := (T'.since (full i (by omega)) (Nat.sub_le n E) le_rfl x0).1
      have := soon i (n-E) iQ (by omega) (by omega) x1 z
      rw [Nat.sub_add_cancel (by omega)] at this
      exact (T.one _ _ x0 this).elim
  · refine zero ?_ (T.wait (i+1) n iQ (by omega) nN y0 y).2.1
    obtain ⟨z,_⟩ := now.1.2.1 x0 y0
    by_contra c
    obtain ⟨u,un,nu,xu,no⟩ := T.hold i n iQ (by omega) nN x0 x z c
    have yu := T'.since (full (i+1) iQ) un le_rfl y0
    exact no ⟨yu.1,((inv u (by omega) un i iQ).1.2.1 xu yu.1).2⟩
  · -- both were members: a march of one of them was allowed by a read of the last dwell
    have L := now.2 x0 y0
    have wx := W.walk i n (by omega) (by omega) nN x0 x (low i n (by omega) (by omega) x0)
    have wy := W.walk (i+1) n iQ (by omega) nN y0 y (low (i+1) n iQ (by omega) y0)
    have FX : age i (n+1) ≠ age i n → age i (n+1) = age i n+1 ∧ (lead i → age i n ≤ age (i+1) n) ∧
        (¬lead i → age i n+1 ≤ age (i+1) n) := by
      intro cx
      obtain ⟨up,u,un,nu,xu,same,out,noarm,_⟩ := wx.resolve_left cx
      rcases full (i+1) iQ u un with yu|yu
      · have J := (inv u (by omega) un i iQ).1.2.1 xu yu
        exact (noarm iQ yu J.1 J.2).elim
      · have o := out iQ yu ((inv u (by omega) un i iQ).2 xu yu)
        have := (mm (i+1) iQ u n (by omega) un (by omega) yu).2
        exact ⟨up,fun ld => by have := o.1 ld; omega,fun ld => by have := o.2 ld; omega⟩
    have FY : age (i+1) (n+1) ≠ age (i+1) n → age (i+1) (n+1) = age (i+1) n+1 ∧ (lead i → age (i+1) n+1 ≤ age i n) ∧
        (¬lead i → age (i+1) n ≤ age i n) := by
      intro cy
      obtain ⟨up,u,un,nu,yu,same,_,_,inn⟩ := wy.resolve_left cy
      rcases full i (by omega) u un with xu|xu
      · exfalso
        rcases full (i+1) iQ (u-E) (by omega) with z|z
        · have := B.young (i+1) (u-E) (n+1) iQ (by omega) (by omega) (by omega) nN
            (fun q _ qn => full' (i+1) iQ q qn) z y
          omega
        · have x1 := (T'.since (full i (by omega)) (Nat.sub_le u E) un xu).1
          have := soon i (u-E) iQ (by omega) (by omega) x1 z
          rw [Nat.sub_add_cancel (by omega)] at this
          exact T.one _ _ xu this
      · have o := inn i rfl xu ((inv u (by omega) un i iQ).2 xu yu)
        have := (mm i (by omega) u n (by omega) un (by omega) xu).2
        exact ⟨up,fun ld => by have := o.1 ld; omega,fun ld => by have := o.2 ld; omega⟩
    by_cases ld : lead i
    · have l := L.1 ld
      refine ⟨fun _ => ?_,fun nl => (nl ld).elim⟩
      by_cases cx : age i (n+1) = age i n <;> by_cases cy : age (i+1) (n+1) = age (i+1) n
      · omega
      · have := FY cy; have := this.2.1 ld; omega
      · have := FX cx; have := this.2.1 ld; omega
      · have := FY cy; have := this.2.1 ld; have := FX cx; have := this.2.1 ld; omega
    · have l := L.2 ld
      refine ⟨fun l' => (ld l').elim,fun _ => ?_⟩
      by_cases cx : age i (n+1) = age i n <;> by_cases cy : age (i+1) (n+1) = age (i+1) n
      · omega
      · have := FY cy; have := this.2.2 ld; omega
      · have := FX cx; have := this.2.2 ld; omega
      · have := FY cy; have := this.2.2 ld; have := FX cx; have := this.2.2 ld; omega

end Turn
end Gacs.Paper.SteadyBirth
