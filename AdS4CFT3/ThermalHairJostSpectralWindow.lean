import AdS4CFT3.ThermalHairJostFieldEquation
import AdS4CFT3.ThermalHairJostHolomorphicIntegral

/-!
# One physical slab and one common spectral window for Jost iteration

A moving Laplace parameter cannot use unrelated contraction constants.
On any bounded frequency window in the retarded half-plane we extract
a single principal lower bound and potential cap from the real metric
and one static optical estimate. The contraction itself still treats
the complete singular horizon interval.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter Real
open scoped Topology

variable {R b k U0 : ℝ} {S U τ : ℝ→ℝ} {Ω : Set ℂ}

structure Window (R b : ℝ) (S U τ : ℝ→ℝ) (Ω : Set ℂ) where
  c : ℝ
  M : ℝ
  patches : ∀ z∈Ω,Patch R b c M (phase z τ) (load z U) (principal S)
  size : ℝ
  size_nonneg : 0≤size
  freqBound : ∀ z∈Ω,‖z‖≤size

lemma Background.common_window (G : Background R k U0 S U τ) (rb : R<b) {Z : ℝ} (z0 : 0≤Z)
    (B : ∀ z∈Ω,0≤z.re ∧ ‖z‖≤Z) : Nonempty (Window R b S U τ Ω) := by
  obtain ⟨c,cp,C⟩:=G.slab_principal rb
  obtain ⟨M,M0,P⟩:=G.slab_load 0 b
  let k':=M+2*Z*b
  have bp:=G.radius.trans rb
  have k0:0≤k':=add_nonneg M0 (mul_nonneg (mul_nonneg (by norm_num) z0) bp.le)
  refine ⟨⟨c,k',?_,Z,z0,fun z p=>(B z p).2⟩⟩
  intro z e; obtain ⟨_,_,A⟩:=G.admissible (B z e).1 b rb
  refine ⟨rb,cp,k0,A.phase,A.load,A.principal,A.nonzero,A.order,?_,C⟩
  intro x p
  have h:‖(U x:ℂ)‖≤M:=by simpa only [load,mul_zero,zero_mul,sub_zero] using P x p
  have x0:0<x:=G.radius.trans p.1
  apply (norm_sub_le (U x:ℂ) (2*z*(x:ℂ))).trans
  apply add_le_add h
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos x0,Complex.norm_ofNat]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (B z e).2 (by norm_num)) p.2 x0.le (mul_nonneg (by norm_num) z0)

lemma interior_window (v : ℂ) (pos : 0<v.re) :
    ∃ r : ℝ,0<r ∧ ∀ z∈Metric.ball v r,0≤z.re ∧ ‖z‖≤‖v‖+r := by
  refine ⟨v.re/2,half_pos pos,?_⟩
  intro z hz
  have d:‖z-v‖<v.re/2:=by simpa [Metric.mem_ball,dist_eq_norm] using hz
  have p:=Complex.abs_re_le_norm (z-v)
  have l:=neg_abs_le (z.re-v.re); rw [Complex.sub_re] at p
  refine ⟨by linarith,?_⟩
  exact (norm_le_norm_sub_add z v).trans (by linarith)

def physicalIterate (R b : ℝ) (S U τ : ℝ→ℝ) (a : ℂ) : ℕ→ℂ→ℝ→ℂ
  | 0=>fun _ _=>0
  | n+1=>fun z x=>a+integral R b (phase z τ) (load z U) (principal S) (physicalIterate R b S U τ a n z) x

lemma Window.iterate_cont (W : Window R b S U τ Ω) (a : ℂ) (z : ℂ) (hz : z∈Ω) (n : ℕ) :
    Continuous (physicalIterate R b S U τ a n z) := by
  induction n with
  | zero=>exact continuous_const
  | succ n ih=>exact continuous_const.add ((W.patches z hz).primitive_continuous ih)

lemma Patch.damping_small {c M : ℝ} {w V : ℝ→ℂ} {p : ℝ→ℝ} (A : Patch R b c M w V p) :
    M/(c*damping M c)≤1/2 := by
  apply (div_le_iff₀ (mul_pos A.lower A.damping_pos)).mpr
  unfold damping; field_simp [A.lower.ne']; linarith [A.lower]

lemma weight_ge_one {L R x : ℝ} (l : 0≤L) (p : R≤x) : 1≤weight L R x :=
  Real.one_le_exp (mul_nonneg l (sub_nonneg.mpr p))

lemma Window.iterate_cap (W : Window R b S U τ Ω) (a : ℂ) {z : ℂ} (hz : z∈Ω) (n : ℕ) :
    ∀ x∈Icc R b,‖physicalIterate R b S U τ a n z x‖≤2*‖a‖*weight (damping W.M W.c) R x := by
  have A:=W.patches z hz; let L:=damping W.M W.c
  induction n with
  | zero=>intro x _; change ‖(0:ℂ)‖≤_; rw [norm_zero]; exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (weight_pos ..).le
  | succ n ih=>
    intro x ex
    let I:=integral R b (phase z τ) (load z U) (principal S) (physicalIterate R b S U τ a n z) x
    have K:=A.conjugated_bound A.damping_pos (mul_nonneg (by norm_num : (0:ℝ)≤2) (norm_nonneg a))
      (fun y v=>ih y ⟨v.1.le,v.2⟩) ex
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at K
    have s:=mul_le_mul_of_nonneg_right A.damping_small (show 0≤2*‖a‖ by positivity)
    have t:= (div_le_iff₀ (weight_pos ..)).mp (K.trans s)
    have bnd:‖I‖≤‖a‖*weight L R x:=by nlinarith only [t]
    have a0:=mul_le_mul_of_nonneg_left (weight_ge_one A.damping_pos.le ex.1) (norm_nonneg a)
    exact (norm_add_le a I).trans (by dsimp [L] at *; nlinarith only [bnd,a0])

#print axioms Background.common_window
#print axioms Window.iterate_cap
end AdS4CFT3.Scalar.Thermal.Jost
