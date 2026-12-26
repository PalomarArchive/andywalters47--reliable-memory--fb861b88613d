module

public import Bind22.BandTiesB
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! A row of 21 links read off a stored depth, in a band whose refills are tied to the lip and whose old members far
from the lip are tied to an end. The links were read at staggered dates. The first pitch of the row that is lost would
have been open on one side at its last call, so it is the last pitch of the row, the only one whose outer link is not
part of the row. That pitch is tied to an end. Tied to the wall it has both links. Tied to the lip it is tied through
the pitch that is open on the left, so it was lost before that pitch opened; then a later read of the same depth found it
again, as a refill, which is tied to the lip again and cannot be lost again so soon. Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}

theorem World.deep_row (W : World L R h z₀ z₁ M J D Ev) (K : LeftKids L R h s E M J) (A : Rooted L R h s M J)
    (G : Slow h s M D)
    (gone : ∀ {n y z}, L ≤ n → n < R → s ≤ y → y ≤ z → z ≤ E → M n y → ¬M n z → ∃ t w, D n t w ∧ y < w ∧ w ≤ z)
    (low : z₀ ≤ s) (top : E ≤ z₁) (room : s+3*h ≤ E)
    {n : ℤ} {c z r : ℝ} (Ln : L ≤ n) (far : n+21 < R) (sc : s+200*h ≤ c) (cE : c+271*h ≤ E)
    (stay : ∀ u, c ≤ u → u ≤ c+271*h → M n u) (bare : ∀ u, c ≤ u → u ≤ c+267*h → ¬J n u)
    (cz : c ≤ z) (zc : z ≤ c+266*h) (C : ℤ → ℝ)
    /- the link m was read at C m, each at most six dwells before the one before it -/
    (tie : ∀ m, n < m → m ≤ n+21 → J m (C m) ∧ C m ≤ z)
    (step : ∀ m, n < m → m < n+21 → C (m+1) ≤ C m ∧ C m ≤ C (m+1)+6*h)
    (first : z ≤ C (n+1)+6*h)
    /- no loss of a pitch of the row was under way when its link was read -/
    (none : ∀ y t w, n < y → y ≤ n+21 → D y t w → t < C y → C y < w → False)
    /- a second reading of the last pitch, at most 42 dwells old -/
    (zr : z-42*h ≤ r) (rz : r ≤ z) (raw : M (n+21) r) :
    ∀ u, z ≤ u → u ≤ z+4*h → ∀ m, n < m → m ≤ n+21 → J m u := by
  have pos := W.pos
  have lowC : ∀ i : ℕ, 1 ≤ i → i ≤ 21 → z-6*i*h ≤ C (n+i) := by
    intro i
    induction i with
    | zero => intro a; omega
    | succ i ih =>
      intro _ b
      rcases Nat.eq_zero_or_pos i with rfl|ip
      · have e : n+((0+1:ℕ):ℤ) = n+1 := by norm_num
        rw [e]
        norm_num
        linarith
      have := ih ip (by omega)
      have st := (step (n+i) (by omega) (by omega)).2
      rw [show n+(i:ℤ)+1 = n+((i+1:ℕ):ℤ) by push_cast; ring] at st
      push_cast at st ⊢
      linarith
  have lowm (m : ℤ) (nm : n < m) (mq : m ≤ n+21) : z-126*h ≤ C m := by
    have := lowC (m-n).toNat (by omega) (by omega)
    rw [show n+((m-n).toNat:ℤ) = m by omega] at this
    have cap : ((m-n).toNat:ℝ) ≤ 21 := by exact_mod_cast (show (m-n).toNat ≤ 21 by omega)
    have := mul_le_mul_of_nonneg_right cap pos.le
    linarith
  have stayN (u : ℝ) (a : C (n+1) ≤ u) (b : u ≤ z+4*h) : M n u := by
    rcases le_total c u with g|g
    · exact stay u g (by linarith)
    by_contra no
    have t1 := tie (n+1) (by omega) (by omega)
    have l1 := lowm (n+1) (by omega) (by omega)
    have := W.back (y:=n) Ln (by omega) (by linarith) a g (by linarith)
      (by have := (W.ends t1.1).1; rwa [show n+1-1 = n by ring] at this) no (stay c le_rfl (by linarith))
    linarith
  let F := Ev.filter fun w => ∃ y t, n < y ∧ y ≤ n+21 ∧ D y t w ∧ C y < w ∧ w ≤ z+4*h
  have breaks {m : ℤ} {u : ℝ} (nm : n < m) (mq : m ≤ n+21) (cu : C m ≤ u) (uE : u ≤ z+4*h) (off : ¬J m u) :
      ∃ y t w, n < y ∧ y ≤ n+21 ∧ D y t w ∧ C y < w ∧ w ≤ u := by
    obtain ⟨on,-⟩ := tie m nm mq
    have lo := lowm m nm mq
    obtain ⟨y,t,w,hy,ly,yR,d,a,b⟩ := W.cut (by omega) (by omega) (by linarith) cu (by linarith) on off
    rcases hy with rfl|rfl
    · exact ⟨y,t,w,nm,mq,d,a,b⟩
    rcases (show n = m-1 ∨ n < m-1 by omega) with eq|lt
    · refine ((W.short d).2.2.2 ?_).elim
      rw [←eq]
      refine stayN w ?_ (by linarith)
      rw [show n+1 = m by omega]; exact a.le
    refine ⟨m-1,t,w,lt,by omega,d,?_,b⟩
    by_contra! early
    have ⟨u',v'⟩ := step (m-1) lt (by omega)
    rw [show m-1+1 = m by ring] at u' v'
    have t' := tie (m-1) lt (by omega)
    have back := W.back ly yR (by linarith) a.le early (by linarith) (W.ends on).1
      (W.short d).2.2.2 (W.ends t'.1).2
    linarith
  intro u zu uE m nm mq
  by_contra off
  have some₁ : F.Nonempty := by
    obtain ⟨y,t,w,ny,yq,d,a,b⟩ := breaks nm mq ((tie m nm mq).2.trans zu) uE off
    exact ⟨w,Finset.mem_filter.mpr ⟨(W.short d).2.2.1,y,t,ny,yq,d,a,by linarith⟩⟩
  obtain ⟨w,hw,least⟩ := Finset.exists_min_image F id some₁
  obtain ⟨-,y,t,ny,yq,d,cw,wE⟩ := Finset.mem_filter.mp hw
  obtain ⟨tw,wt,-,dead⟩ := W.short d
  have farC : C y ≤ t := by
    by_contra! near
    exact none y t w ny yq d near cw
  have whole {k : ℤ} {x : ℝ} (nk : n < k) (kq : k ≤ n+21) (ck : C k ≤ x) (xt : x ≤ t) : J k x := by
    by_contra off'
    obtain ⟨y',t',w',ny',yq',d',a,b⟩ := breaks nk kq ck (by linarith) off'
    have := least w' (Finset.mem_filter.mpr ⟨(W.short d').2.2.1,y',t',ny',yq',d',a,by linarith⟩)
    simp only [id] at this
    linarith
  have Jy : J y t := whole ny yq farC le_rfl
  rcases (show y < n+21 ∨ y = n+21 by omega) with lt|rfl
  · exact W.last d ⟨Jy,whole (by omega) (by omega) ((step y ny lt).1.trans farC) le_rfl⟩
  have tlow : z-126*h ≤ t := (lowm _ ny yq).trans farC
  have held := W.held d
  have tE : t ≤ E := by linarith
  -- the last pitch is tied to the lip over its last 46 dwells
  have LT : ∀ x, t-46*h ≤ x → x ≤ t → left J L (n+21) x := by
    by_cases old : ∀ x, s ≤ x → x ≤ t → M (n+21) x
    · rcases A (n:=n+21) (by omega) far (fun x a b => old x a (by linarith)) with g|g
      · have := W.firm_right (x:=n+21) (s:=s) (E:=t) (by omega) low (by linarith) old g t (by linarith) le_rfl
        exact (W.last d ⟨Jy,this _ (by omega) (by omega)⟩).elim
      exact fun x a b => W.firm_left (x:=n+21) (s:=s) (E:=t) far low (by linarith) old g x (by linarith) b
    push Not at old
    obtain ⟨o,so,ot,no⟩ := old
    have : o < t-46*h := by
      by_contra! late
      exact no (held o late ot)
    exact left_tied W K A low top room _ rfl (by omega) far so this.le (by linarith) tE no
      (fun x a b => held x a b)
  have Jn (x : ℝ) (a : t-46*h ≤ x) (b : x ≤ t) : J n x := LT x a b n Ln (by omega)
  -- so it was lost before the open stretch
  have tc : t < c := by
    by_contra! ct
    rcases le_total t (c+267*h) with g|g
    · exact bare t ct g (Jn t (by linarith) le_rfl)
    exact bare (c+267*h) (by linarith) le_rfl (Jn _ (by linarith) g)
  -- and well before it
  have early : t+44*h < c := by
    by_contra! close
    obtain ⟨y₁,t₁,w₁,hy,ly,yR,d₁,a,b⟩ := W.cut Ln (by omega) (by linarith) tc.le (by linarith)
      (Jn t (by linarith) le_rfl) (bare c le_rfl (by linarith))
    rcases hy with e|e
    · rw [e] at d₁
      have := W.back Ln (by omega) (by linarith) a.le b (by linarith) (W.ends (Jn t (by linarith) le_rfl)).2
        (W.short d₁).2.2.2 (stay c le_rfl (by linarith))
      linarith
    rw [e] at d₁ ly
    obtain ⟨tw₁,wt₁,-,-⟩ := W.short d₁
    have mn : t₁-44*h ≤ min t t₁ := le_min (by linarith) (by linarith)
    have mt := min_le_left t t₁
    have mt' := min_le_right t t₁
    have l : t-h ≤ min t t₁ := le_min (by linarith) (by linarith)
    obtain ⟨o,p,q,no⟩ := W.wide d₁ (min t t₁-2*h) (by linarith) (by linarith)
    have g := LT o (by linarith) (by linarith)
    exact no ⟨g _ ly (by omega),by rw [show n-1+1 = n by ring]; exact g _ Ln (by omega)⟩
  -- the second reading found a refill
  have wr : w < r := by linarith
  have sw : s ≤ w := by linarith
  by_cases live : ∀ x, r ≤ x → x ≤ c → M (n+21) x
  · rcases le_or_gt r c with rc|cr
    · exact bare c le_rfl (by linarith) (left_tied W K A low top room _ rfl (by omega) far sw wr.le rc (by linarith)
        dead live c rc le_rfl n Ln (by omega))
    exact bare r cr.le (by linarith) (left_tied W K A low top room _ rfl (by omega) far sw wr.le le_rfl (by linarith)
      dead (fun x a b => by rwa [le_antisymm b a]) r le_rfl le_rfl n Ln (by omega))
  push Not at live
  obtain ⟨x,rx,xc,no⟩ := live
  obtain ⟨t₂,w₂,d₂,a,b⟩ := gone (by omega) far (by linarith) rx (by linarith) raw no
  have := G.late sw (by linarith) d₂ dead
  linarith
end
end Gacs.Paper.Frontier.Front
