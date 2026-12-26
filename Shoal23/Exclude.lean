module

public import Shoal23.Advance
public import Shoal23.Entry
public import Gacs.Paper.Frontier.DuetStockDates

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoal
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Fence Gap15 Seventeen.Locus WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical ENNReal Control
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {x y : ℤ}
local notation "H" => j.M.P.upper
local notation "B₀" => (j.M.B:ℤ)
variable {a t b u v w : Time} {l k n : ℕ} {r : Soundings.Row j e}

open WorkBand.Cycle.Shelter

/-- At each step the physical observation date may decrease, while
the address moves exactly one pitch. -/
theorem walk {d : Bool} (date : a+20*H=r.z) (thin : Thin r) (wall : Bounded r l k)
    (m : ℕ) (deep : 118000+2000*m ≤ n)
    (early : r.z+4000*H+(m:Time)*(266*H) ≤ t)
    (stop : t ≤ r.z+10000*H) (last : t ≤ r.T) (age : hot r l k n x t)
    (far : (m:ℤ) ≤ addressRoom j.s d (index (atCell j.A ⟨x,t⟩).toHead)) :
    x+(m:ℤ)*(sign d*B₀) ∈ pen r := by
  induction m generalizing x t n with
  | zero =>
    have lo : r.z+68*H ≤ t := by
      norm_num at early
      rify at early ⊢;linarith only [early,NNReal.coe_nonneg H]
    simpa using (wall x t n lo stop last (by omega) age).inside
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at early
    have ne : ¬endCell d (atCell j.A ⟨x,t⟩).toHead := by
      have sameQ : (atLevel (Assembly.receiver.design g).base j.n).Q = j.s.Q := rfl
      cases d <;> simp only [addressRoom,endCell,endAddr,Bool.false_eq_true,ite_true,ite_false]
        at far ⊢ <;> omega
    obtain ⟨u,eq⟩ := exists_add_of_le (le_add_self.trans early : 266*H ≤ t)
    rw [add_comm] at eq
    have byU := le_of_add_le_add_right (early.trans eq.le)
    obtain ⟨v,limits,here,step⟩ := hop date thin wall (by omega)
      (le_self_add.trans byU) eq.symm stop last age ne
    have next : (m:ℤ) ≤ addressRoom j.s d
        (index (atCell j.A ⟨Gap15.near j.A x d,v⟩).toHead) := by
      rw [step]
      cases d <;> simp only [addressRoom,sign,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;>
        omega
    have shift : x+((↑(m+1:ℕ)):ℤ)*(sign d*B₀) =
        Gap15.near j.A x d+(m:ℤ)*(sign d*B₀) := by
      change x+((↑(m+1:ℕ)):ℤ)*(sign d*B₀) = Ten.shift x d j.M.B+(m:ℤ)*(sign d*B₀)
      cases d <;> simp [Ten.shift,sign] <;> ring
    rw [shift]
    exact ih (by omega) (byU.trans limits.1) (limits.2.trans stop)
      (limits.2.trans last) here next

/-- Twenty-one supports on the longer side cannot all fit into the
pen. This gives the two-dwell seed required by the dry age proof. -/
theorem noMiddle (date : a+20*H=r.z) (thin : Thin r) (wall : Bounded r l k)
    (recent : r.z+10000*H ≤ t+2*H) (stop : t ≤ r.z+10000*H) (last : t ≤ r.T) :
    ¬hot r l k 160000 x t := by
  intro age
  have pos : 0 < H := Damage.positive j.s
  have lo : r.z+68*H ≤ t := by rify at recent pos ⊢;linarith only [recent,pos]
  have early : r.z+4000*H+((21:ℕ):Time)*(266*H) ≤ t := by
    norm_num
    rify at recent pos ⊢;linarith only [recent,pos]
  obtain ⟨d,far⟩ := far_side (s:=j.s) (atCell j.A ⟨x,t⟩).toHead (by have := stockWidth j;omega)
  have start := (wall _ _ 160000 lo stop last (by decide) age).inside
  have finish := walk date thin wall 21 (by decide) early stop last age far
  have miss := width thin finish start
  rw [add_sub_cancel_left] at miss
  cases d <;> simp [sign,abs_mul] at miss

theorem afterSeed (date : a+20*H=r.z) (thin : Thin r) (seed : Seed r a)
    (duration : r.T ≤ r.z+1000000000000000000000000000*halfRead j.s)
    (early : (j.data r.y r.T).core.val.age.val ≤ Gap15.stopAt j.s) : False := by
  have sameU : ((Assembly.receiver.design g).lev j.n).U = j.s.U := rfl
  have wall : Bounded r (9000000000000000000000000000*j.s.Q) (10000000000*j.s.Q) := by
    refine bounded date thin (by have := stockWidth j;omega) ?_
    rintro t x lo hi ⟨mem,age⟩
    have split := seed t x lo hi mem
    unfold Turn.splitAt at split
    unfold mid at age
    omega
  have size := Tide.large_half j
  have offset := r.offset
  have pos := Damage.positive j.s
  have before : r.z+10000*j.s.high ≤ r.T := by
    rify at offset size pos ⊢;linarith only [offset,size,pos]
  refine Turn.noSignal r.dry ?_ before ?_ r.mem r.signal.2.2.2.1 early ?_
  · rify at pos ⊢;linarith only [pos]
  · exact duration.trans (add_le_add_left le_self_add _)
  intro t y recent stop mem
  by_contra bad
  refine noMiddle date thin wall recent stop (stop.trans before) ⟨mem,?_⟩
  unfold Turn.splitAt at bad
  unfold mid
  have := stockWidth j
  omega

theorem forbid (thin : Thin r) (pay : Removed r) : False := by
  obtain ⟨duration,early,choice⟩ := pay
  rcases choice with none|⟨a,date,seed⟩
  · have warm := warmUp r
    have enough : 20*H ≤ r.z := by
      have pos : 0 < H := Damage.positive j.s
      rify at warm pos ⊢;linarith only [warm,pos,NNReal.coe_nonneg e.a]
    obtain ⟨a,date⟩ := exists_add_of_le enough
    rw [add_comm] at date
    exact afterSeed date.symm thin (seedOfYoung none date.symm) duration early
  exact afterSeed date thin seed duration early

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoal
