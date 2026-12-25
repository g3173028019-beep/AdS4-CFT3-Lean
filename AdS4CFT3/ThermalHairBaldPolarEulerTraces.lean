import AdS4CFT3.ThermalHairBaldPolarEulerMaster

/-!
# Physical master field and tortoise momentum at the conformal boundary

For the Euler solution at any permitted nonconstant compact eigenvalue,
Ψ tends to the first beta integral while its canonical momentum tends
to the *negative* of the second. The sign is the orientation of
t=r⁻², not a choice of a gamma-ratio convention. In particular it
is the weighted derivative, not the unweighted derivative of the
Euler integral at its singular endpoint, that determines the metric
drive. No assumed asymptotic series or independent UV data are used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
open AdS4CFT3.Scalar.Thermal Set Filter Complex
open scoped Topology

theorem positive_coord {r : ℝ} (e : 1<r) : coord r∈Ioo 0 1 :=by
  have rp:0<r:=by linarith
  have j:0<r⁻¹:=inv_pos.mpr rp
  have k:r⁻¹<1:=by simpa using inv_lt_one_of_one_lt₀ e
  exact ⟨sq_pos_of_pos j,by dsimp [coord];nlinarith [mul_pos j (sub_pos.mpr k)]⟩

theorem coord_conformal : Tendsto coord atTop (𝓝[>]0) :=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · change Tendsto (fun r : ℝ=>(r⁻¹)^2) atTop (𝓝 0)
    simpa only [zero_pow (by decide : 2≠0)] using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with r er using (positive_coord er).1

def strippedMaster (lam : ℝ) (z : ℂ) := stripped (z/2) (a lam z) (b lam z) (1/2)

theorem pullback {r : ℝ} (er : 1<r) (lam : ℝ) (z : ℂ) :
    ψ lam z r=strippedMaster lam z (coord r) :=by
  unfold ψ F shape strippedMaster stripped posPower
  rw [amplitude_exact z er]
  simp [coord,one_div,inv_pow]

theorem differentiable_stripped {lam u : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re)
    (ui : u∈Ioo 0 1) : DifferentiableAt ℝ (strippedMaster lam z) u :=by
  have a₁ : DifferentiableAt ℝ (fun v : ℝ=>posPower (z/2) (1-v)) u :=
    (posPower_deriv (z/2) (sub_pos.mpr ui.2)).differentiableAt.comp u (by fun_prop)
  exact a₁.mul (shape_jets lp zp ui.1).1

theorem physical_conormal {lam r : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (er : 1<r) :
    momentum lam z r= -2*(1-(coord r:ℂ))*((r:ℂ)⁻¹*deriv (strippedMaster lam z) (coord r)) :=by
  have fnz:=speed_nonzero er;have rn:=nonzero_radius er
  have J:=(differentiable_stripped lp zp (positive_coord er)).hasDerivAt.scomp r (coord_jet (by linarith))
  have eq:(strippedMaster lam z) ∘ coord =ᶠ[𝓝 r] ψ lam z :=by
    filter_upwards [Ioi_mem_nhds er] with s es using (pullback es lam z).symm
  have h:=((actual_propagates lp zp).field r er).unique (J.congr_of_eventuallyEq eq.symm)
  rw [Complex.real_smul] at h
  push_cast at h
  have k:= (div_eq_iff fnz).mp h
  rw [k]
  dsimp [coord,f];push_cast;field_simp [rn] <;> ring

theorem physical_master_traces {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) :
    Tendsto (ψ lam z) atTop (𝓝 (AUV lam z)) ∧ Tendsto (momentum lam z) atTop (𝓝 (-BUV lam z)) :=by
  obtain ⟨A,B⟩:=parameter_domain lp zp
  obtain ⟨S,N⟩:=stripped_traces (z/2) A.le B (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
  refine ⟨(S.comp coord_conformal).congr' ((eventually_gt_atTop (1:ℝ)).mono (fun _ er=>(pullback er lam z).symm)),?_⟩
  have x:Tendsto (fun r : ℝ=>(coord r:ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp (tendsto_nhds_of_tendsto_nhdsWithin coord_conformal)
  have c:=(((tendsto_const_nhds (x:=(1:ℂ))).sub x).const_mul (-2)).mul (N.comp coord_conformal)
  have k:-2*(1-(0:ℂ))*(((1/2:ℝ):ℂ)*responseDatum (a lam z) (b lam z) (1/2))= -BUV lam z:=by dsimp [BUV];push_cast;ring
  rw [k] at c
  apply c.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r er
  have rp:0<r:=by linarith
  have sq:(coord r)^(1-(1/2:ℝ))=r⁻¹:=by
    rw [show 1-(1/2:ℝ)=1/2 by norm_num,←Real.sqrt_eq_rpow,coord,Real.sqrt_sq (inv_nonneg.mpr rp.le)]
  dsimp only [Function.comp_apply,Pi.mul_apply,Pi.sub_apply] at *
  rw [sq,Complex.ofReal_inv,physical_conormal lp zp er];rfl

theorem Neumann_source_nonzero {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) :
    ¬Tendsto (momentum lam z) atTop (𝓝 0) :=by
  intro h
  exact neg_ne_zero.mpr (exact_UV_ratio lp zp).2.1 (tendsto_nhds_unique (physical_master_traces lp zp).2 h)

#print axioms physical_master_traces
#print axioms Neumann_source_nonzero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
