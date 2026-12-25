import AdS4CFT3.ThermalHairShearCanonicalPower
import AdS4CFT3.ThermalHairShearStrongReadout

/-!
# The full nonuniform odd-channel drive never vanishes for Re z≥0, z≠0

The normalized ingoing horizon makes the *phase-stripped* power
strictly positive. Its physical power is already positive at a finite
radius and is nondecreasing to the boundary. A vanishing electric
drive would force a finite unforced dual scalar and zero flux at infinity,
a contradiction. This uses neither a low-momentum expansion nor a
mode-exclusion postulate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology ComplexConjugate

variable {R k D0 q : ℝ} {D S τ : ℝ→ℝ} {z : ℂ}

lemma credit_normalization (z : ℂ) (R : ℝ) :
    (star z*(z/(R:ℂ)^2)).re=Complex.normSq z/R^2 := by
  rw [←mul_div_assoc,Complex.star_def,←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_pow,←Complex.ofReal_div,Complex.ofReal_re]

lemma incoming_differentiable (G : ArealData R k D0 D S τ) (q : ℝ) (a : ℂ) (Z : 0≤z.re) {r : ℝ} (e : R<r) :
    DifferentiableAt ℝ (horizonField G q a z) r :=
  (rescale_jet ((Jost.selected_spec (G.conjugated q) _ Z).2.field r e)).differentiableAt

theorem incoming_credit (G : ArealData R k D0 D S τ) (q : ℝ) (Z : 0≤z.re) :
    Tendsto (tipCredit z S (horizonField G q 1 z)) (𝓝[>]R) (𝓝 (Complex.normSq z/R^2)) := by
  obtain ⟨h,d⟩:=horizon_field_tip G q 1 Z
  have r:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have n: (R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.optical.radius.ne'
  have pc:Tendsto (fun x=>(shearP S x:ℂ)) (𝓝[>]R) (𝓝 0):=by
    have p:=G.tip_zero.div (r.pow 2) (pow_ne_zero 2 G.optical.radius.ne'); rw [zero_div] at p
    simpa only [Function.comp_def,Pi.div_apply,shearP,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp p
  have rc:Tendsto (fun x : ℝ=>(x:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp r
  have eq:= (h.star.const_mul (star z)).mul ((pc.mul d).add (((tendsto_const_nhds (x:=z)).div (rc.pow 2) (pow_ne_zero 2 n)).mul h))
  simp only [star_one,mul_one,zero_mul,zero_add] at eq
  have k:=Complex.continuous_re.continuousAt.tendsto.comp eq
  rw [credit_normalization] at k; exact k

lemma positive_exterior_power (G : ArealData R k D0 D S τ) (q : ℝ) (Z : 0≤z.re) (nz : z≠0)
    (lapse : ∀ r,R<r → 0≤D r) {r : ℝ} (e : R<r) :
    0<power z S (staticShear G q 1 z) r := by
  have p:0<Complex.normSq z/R^2:=div_pos (Complex.normSq_pos.mpr nz) (sq_pos_of_pos G.optical.radius)
  have j:=(incoming_credit G q Z).eventually (Ioi_mem_nhds p)
  obtain ⟨x,h,c⟩:=((show ∀ᶠ x : ℝ in 𝓝[>]R,x∈Ioo R r from Ioo_mem_nhdsGT e).and j).exists
  have E:=factorized_power (z:=z) G h.1 (incoming_differentiable G q 1 Z h.1)
  have V:0<power z S (staticShear G q 1 z) x:=by
    rw [staticShear,E]
    exact mul_pos (Complex.normSq_pos.mpr (Complex.exp_ne_zero _)) c
  exact V.trans_le ((incoming_master G q 1 Z).power_monotone G.optical.radius Z G.optical.positive lapse h.1 e h.2.le)

theorem nonzero_boundary_drive (G : ArealData R k D0 D S τ) (U : AdSEnd R D S) (q : ℝ)
    (Z : 0≤z.re) (nz : z≠0) (lapse : ∀ r,R<r → 0≤D r) :
    boundarySource R S (staticShear G q 1 z)≠0 := by
  let ψ:=staticShear G q 1 z
  have H:=incoming_master G q 1 Z
  intro zero
  have v:=H.source_free_finite U zero
  have e:=(H.boundary_readout U).1; rw [zero] at e
  have k:=(v.star.const_mul (star z)).mul e; rw [mul_zero] at k
  have last:Tendsto (power z S ψ) atTop (𝓝 0):=Complex.continuous_re.continuousAt.tendsto.comp k
  have p:=positive_exterior_power G q Z nz lapse (r:=R+1) (lt_add_one _)
  have m:=H.power_monotone G.optical.radius Z G.optical.positive lapse
  have impossible:power z S ψ (R+1)≤0:=ge_of_tendsto last ((eventually_ge_atTop (R+1)).mono
    (fun x h=>m (show R+1∈Ioi R from lt_add_one R) (show x∈Ioi R from (lt_add_one R).trans_le h) h))
  exact (not_lt_of_ge impossible) p

#print axioms incoming_credit
#print axioms nonzero_boundary_drive
end AdS4CFT3.Scalar.Thermal.Shear
