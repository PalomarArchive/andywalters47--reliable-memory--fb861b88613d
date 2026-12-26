module

public import Cont.Ordered

/-! **The record of a conversion in order, with constants.** As `Turning` (`Mine.Ordered`) and `Bonds` (`Mine.Unbroken`), restated
for the real stage, with three changes:

* `ends` and `young` over E dates in place of two dwells (on the stage E is three upper dwells: a first call may have to clear a
  pin before the call which finishes);
* `young` only for a position which was filled in between;
* `die` only from date 6H+2E on (before it a cell may be lost on a timer which was spent before the first date), and for a row
  which was full up to the date.

`Turn.unbroken`: no cell is lost, as `Turning.unbroken`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth

structure Turn (H E U Q N : ℕ) (arm mem : ℕ → ℕ → Prop) (age : ℕ → ℕ → ℕ) : Prop where
  one : ∀ i n, arm i n → ¬mem i n
  stays : ∀ i n, n+1 ≤ N → mem i n → ¬arm i (n+1)
  cap : ∀ i n, arm i n → age i n+1 ≤ U
  mono : ∀ i n, n+1 ≤ N → arm i n → arm i (n+1) → age i n ≤ age i (n+1)
  march : ∀ i n, i < Q → H ≤ n → n+1 ≤ N → arm i n → arm i (n+1) → age i (n+1) ≠ age i n →
    age i (n+1) = age i n+1 ∧ ∃ u, u ≤ n ∧ n < u+H ∧ arm i u ∧ age i u = age i n ∧
      (i+1 < Q → arm (i+1) u → age (i+1) u ≤ age i u → age i u ≤ age (i+1) u+1 → age i u ≤ age (i+1) u) ∧
      (∀ k, k+1 = i → arm k u → age i u ≤ age k u → age k u ≤ age i u+1 → age i u+1 ≤ age k u)
  wait : ∀ i n, i < Q → H ≤ n → n+1 ≤ N → arm i n → mem i (n+1) →
    age i n+1 = U ∧ age i (n+1) = 0 ∧ ∃ u, u ≤ n ∧ n < u+H ∧ (i+1 < Q → arm (i+1) u → age (i+1) u+1 = U)
  hold : ∀ i n, i+1 < Q → H ≤ n → n+1 ≤ N → mem i n → mem i (n+1) → age i n = 0 → age i (n+1) ≠ 0 →
    ∃ u, u ≤ n ∧ n < u+H ∧ mem i u ∧ ¬(arm (i+1) u ∧ age (i+1) u+1 = U)
  ends : ∀ i n, i < Q → H ≤ n → n+E ≤ N → (∀ m, n ≤ m → m ≤ n+E → arm i m) → age i n+1 = U →
    (i+1 < Q → ∀ m, n ≤ m → m ≤ n+E → mem (i+1) m ∨ (arm (i+1) m ∧ age (i+1) m+1 = U)) → False
  prompt : ∀ i n, i+1 < Q → H ≤ n → n+E ≤ N → (∀ k, k < Q → ∀ m ≤ n+E, arm k m ∨ mem k m) →
    (∀ m, n ≤ m → m ≤ n+E → arm (i+1) m) → (∀ m, n ≤ m → m ≤ n+E → mem i m ∨ (arm i m ∧ age i m+1 = U)) → arm i n →
    age (i+1) (n+E)+1 = U

structure Ties (H E U Q N : ℕ) (arm mem : ℕ → ℕ → Prop) (age : ℕ → ℕ → ℕ) (sib : ℕ → ℕ → Prop) : Prop where
  arms : ∀ i n, i+1 < Q → arm i n → arm (i+1) n → age (i+1) n ≤ age i n → age i n ≤ age (i+1) n+1 → sib i n
  seam : ∀ i n, i+1 < Q → mem i n → arm (i+1) n → age i n = 0 → age (i+1) n+1 = U → sib i n
  meet : ∀ i n, i+1 < Q → mem i n → mem (i+1) n → age i n = 0 → age (i+1) n = 0 → sib i n
  keep : ∀ i n, i+1 < Q → H ≤ n → n+1 ≤ N → mem i n → mem (i+1) n → mem i (n+1) → mem (i+1) (n+1) → sib i n → sib i (n+1)
  young : ∀ i m n, i < Q → H ≤ m → m ≤ n → n ≤ m+E+1 → n ≤ N → (∀ q, m ≤ q → q ≤ n → arm i q ∨ mem i q) →
    arm i m → mem i n → age i n = 0
  die : ∀ i n, i < Q → 6*H+2*E ≤ n → n+1 ≤ N → (∀ k, k < Q → ∀ q ≤ n, arm k q ∨ mem k q) → (arm i n ∨ mem i n) →
    ¬(arm i (n+1) ∨ mem i (n+1)) →
    ∃ m, m+6*H+2*E ≤ n ∧ ∀ q, m ≤ q → q+2*H ≤ n →
      ∃ u, q ≤ u ∧ u ≤ q+2*H ∧ ((i+1 < Q ∧ ¬sib i u) ∨ (∃ k, k+1 = i ∧ ¬sib k u))

namespace Turn
variable {H E U Q N : ℕ} {arm mem : ℕ → ℕ → Prop} {age : ℕ → ℕ → ℕ} (T : Turn H E U Q N arm mem age)
include T

/-- An arm cell has been an arm cell with a lower or equal age at each earlier date at which the position was filled. -/
theorem since (full : ∀ n ≤ N, arm i n ∨ mem i n) {u n : ℕ} (un : u ≤ n) (nN : n ≤ N) (h : arm i n) :
    arm i u ∧ age i u ≤ age i n := by
  induction n, un using Nat.le_induction with
  | base => exact ⟨h,le_rfl⟩
  | succ n un ih =>
    have a : arm i n := (full n (by omega)).resolve_right fun m => T.stays i n nN m h
    obtain ⟨x,y⟩ := ih (by omega) a
    exact ⟨x,y.trans (T.mono i n nN a h)⟩

/-- **The joint survives one date**, if it has held over the last dwell. -/
theorem step {i n : ℕ} (iQ : i+1 < Q) (late : H ≤ n) (nN : n+1 ≤ N) (full : ∀ k, k < Q → ∀ m ≤ N, arm k m ∨ mem k m)
    (old : ∀ m, m ≤ n → n < m+H → Joint U arm mem age i m) (H1 : 1 ≤ H) : Joint U arm mem age i (n+1) := by
  have now := old n le_rfl (by omega)
  have fi := full i (by omega)
  have fo := full (i+1) iQ
  refine ⟨fun x y => ?_,fun x y => ?_,fun x y => ?_⟩
  · have x0 := (T.since fi (Nat.le_succ n) nN x).1
    have y0 := (T.since fo (Nat.le_succ n) nN y).1
    have mx := T.mono i n nN x0 x
    have my := T.mono (i+1) n nN y0 y
    obtain ⟨l,r⟩ := now.1 x0 y0
    constructor
    · by_cases c : age (i+1) (n+1) = age (i+1) n
      · omega
      obtain ⟨up,u,un,nu,yu,same,_,inn⟩ := T.march (i+1) n iQ late nN y0 y c
      have xu := T.since fi un (by omega) x0
      obtain ⟨l',r'⟩ := (old u un nu).1 xu.1 yu
      have := inn i rfl xu.1 l' r'
      omega
    · by_cases c : age i (n+1) = age i n
      · omega
      obtain ⟨up,u,un,nu,xu,same,out,_⟩ := T.march i n (by omega) late nN x0 x c
      have yu := T.since fo un (by omega) y0
      obtain ⟨l',r'⟩ := (old u un nu).1 xu yu.1
      have := out iQ yu.1 l' r'
      omega
  · have y0 := (T.since fo (Nat.le_succ n) nN y).1
    have my := T.mono (i+1) n nN y0 y
    have cy := T.cap (i+1) (n+1) y
    rcases fi n (by omega) with x0|x0
    · obtain ⟨_,z,u,un,nu,w⟩ := T.wait i n (by omega) late nN x0 x
      have yu := T.since fo un (by omega) y0
      have := w iQ yu.1
      exact ⟨z,by omega⟩
    · obtain ⟨z,e⟩ := now.2.1 x0 y0
      refine ⟨?_,by omega⟩
      by_contra c
      obtain ⟨u,un,nu,xu,no⟩ := T.hold i n iQ late nN x0 x z c
      have yu := T.since fo un (by omega) y0
      exact no ⟨yu.1,((old u un nu).2.1 xu yu.1).2⟩
  · have x0 := (T.since fi (Nat.le_succ n) nN x).1
    have mx := T.mono i n nN x0 x
    have cx := T.cap i (n+1) x
    rcases fo n (by omega) with y0|y0
    · have e := (T.wait (i+1) n iQ late nN y0 y).1
      have := (now.1 x0 y0).1
      omega
    · have := now.2.2 x0 y0
      omega

/-- **An arm cell beside an outer member is gone E dates later.** -/
theorem brief {i n : ℕ} (iQ : i+1 < Q) (late : H ≤ n) (nN : n+E ≤ N) (full : ∀ k, k < Q → ∀ m ≤ N, arm k m ∨ mem k m)
    (jo : Joint U arm mem age i n) (x : arm i n) (y : mem (i+1) n) : mem i (n+E) := by
  refine (full i (by omega) _ nN).resolve_left fun h => ?_
  refine T.ends i n (by omega) late nN (fun m a b => (T.since (full i (by omega)) b nN h).1) (jo.2.2 x y) fun _ m a b => .inl ?_
  exact (full (i+1) iQ m (by omega)).resolve_left fun c => T.one _ _ (T.since (full (i+1) iQ) a (by omega) c).1 y

end Turn

namespace Turn
variable {H E U Q N : ℕ} {arm mem : ℕ → ℕ → Prop} {age : ℕ → ℕ → ℕ} {sib : ℕ → ℕ → Prop}

theorem first (T : Turn H E U Q N arm mem age) {M : ℕ} (MN : M ≤ N) : Turn H E U Q M arm mem age :=
  ⟨T.one,fun i n h => T.stays i n (h.trans MN),T.cap,fun i n h => T.mono i n (h.trans MN),
    fun i n q l h => T.march i n q l (h.trans MN),fun i n q l h => T.wait i n q l (h.trans MN),
    fun i n q l h => T.hold i n q l (h.trans MN),fun i n q l h => T.ends i n q l (h.trans MN),fun i n q l h => T.prompt i n q l (h.trans MN)⟩

/-- A converted position stays converted. -/
theorem settled (T : Turn H E U Q N arm mem age) {i m n : ℕ} (full : ∀ q ≤ N, arm i q ∨ mem i q) (nN : n ≤ N) (mn : m ≤ n)
    (h : mem i m) : mem i n :=
  (full n nN).resolve_left fun g => T.one _ _ (T.since full mn nN g).1 h

end Turn
end Gacs.Paper.SteadyBirth
