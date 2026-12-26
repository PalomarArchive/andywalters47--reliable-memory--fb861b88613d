module

public import Cont.Healthy

/-! **A healthy arm is prompt.** As `Verge.healthy`; a pitch leads the arm at most one upper period after its first growth cell. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {o : ℤ} {a t v₀ : Time} {k : Bool}
  {N m R : ℕ} {A : ℤ}

/-- **Soon after its first growth cell a pitch leads.** -/
theorem Verge.prompt (f : Verge z h o k N a t) (G : Ground' z h o k A N R a t) (av : a ≤ v₀) (vt : v₀ ≤ t) (root : Leads' z h o k A a 0 v₀ t)
    (m1 : m+1 ≤ N) (mR : m+1 < R) {q₁ : Time} (aq : a ≤ q₁) (q₁t : q₁+M.P.upper ≤ t) (g : (z.at' h (pitchAt M o k (m+1)) q₁).kind = .growth k) :
    ∃ b, v₀ ≤ b ∧ b ≤ q₁+M.P.upper ∧ Leads' z h o k A a (m+1) b t := by
  have qt := le_self_add.trans q₁t
  have e := pitch_giver (M := M) (o := o) (k := k) m
  rcases f.healthy G av vt root m (by omega) (by omega) with no|⟨b,vb,bt,L⟩
  · exact (f.barren G m1 no q₁ aq qt g).elim
  have ab := av.trans vb
  obtain ⟨d,bd,dq,Ld⟩ := z.landed (x := pitchAt M o k (m+1)) (b := b) (t := t) f.pass f.legal f.ratio ab
    (fun τ l g => f.clear (m+1) (by omega) τ l g) (by rw [e]; exact fun τ l g => f.clear m (by omega) τ l g)
    (fun τ l g => f.new (m+1) (by omega) m1 τ l g) (G.bare (m+1) (by omega) m1)
    (by rw [e]; exact fun τ l _ c => L.early τ l c) (by rw [e]; exact fun τ l g => L.ready τ l g)
    (fun τ l g on => L.fits τ l g on) (by rw [e]; exact L.still) (by rw [e]; exact L.body)
    (by rw [e]; intro τ l g; rw [L.addr τ l g]; exact G.span.out m)
    (fun τ l g => f.far (m+1) (by omega) m1 τ (ab.trans l) g) aq qt g
  have dt := dq.trans qt
  have ad : ∀ τ, d ≤ τ → τ ≤ t → (z.at' h (pitchAt M o k (m+1)) τ).core.val.addr.val = A+((m+1:ℕ):ℤ)*sign k := fun τ l g => by
    rw [Ld.addr l g,e,L.addr d bd.le dt]
    push_cast; ring
  have du : d+M.P.upper ≤ t := le_trans (by gcongr) q₁t
  have upx : up M h (pitchAt M o k (m+1)) (d+M.P.upper) :=
    fun v l1 l2 => (Ld.tie.link Ld.knot (le_of_add_le_add_right l2) (l1.trans du)).1
  have ob : observed M h (pitchAt M o k (m+1)) (d+M.P.upper) :=
    fun v l1 l2 => Ld.tie.gx v (le_of_add_le_add_right l2.le) (l1.trans du)
  obtain ⟨v',l1,l2,sv'⟩ := last_switch f.pass upx ob le_add_self
  obtain ⟨v,dv,vv',sv,const⟩ := after f.legal.right f.legal.finite (lt_of_add_lt_add_right l2) sv'
  have vu := vv'.trans l1
  exact ⟨v,(vb.trans bd.le).trans dv.le,vu.trans (by gcongr),f.heir G m1 mR ab L bd Ld ad dv sv const (vu.trans du)⟩

end
end Gacs.Paper.SteadyBirth
