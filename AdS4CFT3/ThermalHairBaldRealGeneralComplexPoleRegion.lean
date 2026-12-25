import AdS4CFT3.ThermalHairBaldRealGeneralComplexUVCurrent
import AdS4CFT3.ThermalHairBaldRealGeneralConjugateSymmetry

/-!
# The actual general-R scalar retarded source has no off-axis growing zero

For Re v>0 and Im v≠0, the signed radial current is monotonically
increasing and strictly increases on a horizon collar. Both true
physical endpoints are known, forcing a strict sign for the BF pair.
Consequently neither a Dirichlet source zero nor a real local Robin
drive zero can lie off the real growth axis. The actual analytic
source and mixed drive, not an auxiliary master basis, obey this
statement.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real Complex ComplexConjugate
open scoped Topology

variable {R lam : ℝ} {rp : 0<R} {hot : 1<3*R^2}

theorem selected_field_nonzero_collar {v : ℂ} (vp : 0≤v.re):
    ∀ᶠ r in 𝓝[>]R,Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 v r≠0:=by
  let G:=actual_background (lam:=lam) rp hot
  let h:=Jost.selected G 1 v
  have E:=(Jost.selected_spec G 1 vp).1
  have H:Tendsto h (𝓝[>]R) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have N:∀ᶠ r in 𝓝[>]R,h r≠0:=H.eventually_ne one_ne_zero
  filter_upwards [N] with r nr
  exact mul_ne_zero (Complex.exp_ne_zero _) nr

theorem ResponseFamily.strict_complex_BF_sign (F : ResponseFamily R lam rp hot)
    {v : ℂ} (vp : 0<v.re) (off : v.im≠0):
    0<(v^2).im*(conj (F.response v)*F.source v).im:=by
  let G:=actual_background (lam:=lam) rp hot
  let ψ:=Jost.outgoingField G 1 v
  let c:ℝ:=(v^2).im
  let M:=fun r=>c*kgCurrent R ψ r
  have cn:c≠0:=by
    dsimp [c];rw [pow_two,Complex.mul_im]
    intro h;apply off
    have e:(2*v.re)*v.im=0:=by linarith
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) vp.ne')
  have S:= (Jost.selected_spec G 1 vp.le).2.static G
  have J(r : ℝ)(h : R<r):HasDerivAt M
      (c^2*Jost.density (RealWeyl.f R) r*Complex.normSq (ψ r)) r:=by
    apply ((actual_current_jet S h).const_mul c).congr_deriv
    dsimp [c];ring
  have den(r : ℝ)(h : R<r):0<Jost.density (RealWeyl.f R) r:=
    div_pos (sq_pos_of_pos (rp.trans h)) (RealWeyl.exterior_speed_pos rp hot h)
  have mono:MonotoneOn M (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
      (fun r h=>(J r h).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Ioi] at h;exact (J r h).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Ioi] at h;rw [(J r h).deriv]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (den r h).le) (Complex.normSq_nonneg _)
  have E:∀ᶠ r in 𝓝[>]R,ψ r≠0:=selected_field_nonzero_collar (lam:=lam) (rp:=rp) (hot:=hot) vp.le
  obtain ⟨b,hb,H⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  change R<b at hb
  have strict:StrictMonoOn M (Ioo R b):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
      (fun r h=>(J r h.1).continuousAt.continuousWithinAt)
    intro r h;rw [interior_Ioo] at h
    rw [(J r h.1).deriv]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero cn) (den r h.1))
      (Complex.normSq_pos.mpr (H h))
  have tip:Tendsto M (𝓝[>]R) (𝓝 0):=by
    simpa [M,ψ] using (selected_current_horizon (lam:=lam) rp hot vp).const_mul c
  have term:Tendsto M atTop (𝓝 (c*(conj (F.response v)*F.source v).im)):=
    (actual_current_BF_limit rp (F.trace v vp.le)).const_mul c
  let a:=(R+b)/2
  let d:=(a+b)/2
  have ah:a∈Ioo R b:=⟨by dsimp [a];linarith,by dsimp [a];linarith⟩
  have dh:d∈Ioo R b:=⟨by dsimp [d,a];linarith,by dsimp [d,a];linarith⟩
  have ad:a<d:=by dsimp [d,a];linarith
  have lo:0≤M a:=by
    apply le_of_tendsto tip
    filter_upwards [Ioo_mem_nhdsGT ah.1] with r h
    exact mono h.1 ah.1 h.2.le
  have hi:M d≤c*(conj (F.response v)*F.source v).im:=by
    apply ge_of_tendsto term
    filter_upwards [eventually_gt_atTop d] with r h
    exact mono dh.1 (dh.1.trans h) h.le
  exact lo.trans_lt ((strict ah dh ad).trans_le hi)

def ResponseFamily.complexResponse (F : ResponseFamily R lam rp hot) (μ : ℝ) (v : ℂ):ℂ:=
  F.response v+(Real.log μ:ℂ)*F.source v
def ResponseFamily.robinDrive (F : ResponseFamily R lam rp hot) (μ κ : ℝ) (v : ℂ):ℂ:=
  (κ:ℂ)*F.source v-F.complexResponse μ v

theorem ResponseFamily.off_axis_source_nonzero (F : ResponseFamily R lam rp hot)
    {v : ℂ} (vp : 0<v.re) (off : v.im≠0):F.source v≠0:=by
  intro e
  have h:=F.strict_complex_BF_sign vp off
  rw [e,mul_zero] at h
  simp at h

theorem ResponseFamily.off_axis_robin_nonzero (F : ResponseFamily R lam rp hot) (μ κ : ℝ)
    {v : ℂ} (vp : 0<v.re) (off : v.im≠0):F.robinDrive μ κ v≠0:=by
  intro e
  have h:=F.strict_complex_BF_sign vp off
  have eq:F.response v=((κ-Real.log μ:ℝ):ℂ)*F.source v:=by
    unfold ResponseFamily.robinDrive ResponseFamily.complexResponse at e
    push_cast
    linear_combination -e
  have w:(conj (F.response v)*F.source v).im=0:=by
    rw [eq,map_mul,Complex.conj_ofReal]
    simp only [Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [w,mul_zero] at h
  exact (lt_irrefl 0 h)

theorem ResponseFamily.source_nonzero_open (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {v : ℂ} (vp : 0<v.re):F.source v≠0:=by
  by_cases off:v.im≠0
  · exact F.off_axis_source_nonzero vp off
  · have e:v=(v.re:ℂ):=by apply Complex.ext <;> simp [not_ne_iff.mp off]
    rw [e,(F.real_data vp.le).1]
    exact Complex.ofReal_ne_zero.mpr ((F.real_source_positive lp warm vp.le).ne')

theorem ResponseFamily.real_robin_drive_iff (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (μ κ : ℝ) {z : ℝ} (zp : 0≤z):
    F.robinDrive μ κ (z:ℂ)=0 ↔ F.ratio μ z=κ:=by
  have A:=F.real_data zp
  have P:=F.real_source_positive lp warm zp
  unfold ResponseFamily.robinDrive ResponseFamily.complexResponse
  rw [A.1,A.2,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_sub]
  rw [Complex.ofReal_eq_zero,ResponseFamily.ratio,div_eq_iff P.ne']
  unfold ResponseFamily.β
  constructor <;> intro h <;> linarith

#print axioms ResponseFamily.strict_complex_BF_sign
#print axioms ResponseFamily.source_nonzero_open
#print axioms ResponseFamily.real_robin_drive_iff
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
