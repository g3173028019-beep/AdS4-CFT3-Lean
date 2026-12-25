import AdS4CFT3.D4FluxGroundM2SizeHomogeneity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Exact finite-N ground-state Laplace transform of the M2 radial size

The dynamical observable is S=∑ᵢrᵢ² in the reduced half-BPS oscillator.
Scale all positive radii by √ρ in the actual N-dimensional product
measure. The Gaussian and the homogeneous orbit volume then give the
full normalized transform (1+t)^(−N²), not just the first expectation.
For N>0 we also integrate the Euler-gamma density at the same inverse
temperature; equality is stated for these transforms explicitly. -/
noncomputable section
namespace AdS4CFT3.D4FluxGroundM2SizeLaplace
open MeasureTheory Set Real
open D4FluxHalfBPSSlaterSpectrum (V slater)
open D4FluxHalfBPSManyParticleNorm (μN measured)
open D4FluxHalfBPSFermiSea (ground)
open D4FluxGroundM2SizeHomogeneity (size degree density scale_density)
def cone (N:ℕ):Set (V N):=Set.univ.pi (fun _=>Ioi (0:ℝ))
theorem cone_measurable (N:ℕ):MeasurableSet (cone N):=MeasurableSet.univ_pi (fun _=>measurableSet_Ioi)
theorem restrict (N:ℕ):(volume:Measure (V N)).restrict (cone N)=μN N:=by
  rw [volume_pi,cone,Measure.restrict_pi_pi];rfl
theorem in_cone {N:ℕ} (x:V N):x∈cone N ↔∀i,0<x i:=by simp [cone,Set.mem_pi]
def full (N:ℕ) (ρ:ℝ):V N→ℝ:=(cone N).indicator (density ρ)
def Z (N:ℕ) (ρ:ℝ):ℝ:=∫x:V N,density ρ x ∂(μN N)
theorem integration (N:ℕ) (ρ:ℝ):(∫x:V N,full N ρ x)=Z N ρ:=by rw [full,integral_indicator (cone_measurable _),restrict,Z]
theorem supported {N:ℕ} {s:ℝ} (H:0<s) (x:V N):full N 1 (s • x)=s^degree N*full N (s^2) x:=by
  have I:s • x∈cone N ↔x∈cone N:=by simp [in_cone,Pi.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left H]
  by_cases E:x∈cone N
  · rw [full,Set.indicator_of_mem (I.mpr E),full,Set.indicator_of_mem E,scale_density]
  · rw [full,Set.indicator_of_notMem (I.not.mpr E),full,Set.indicator_of_notMem E,mul_zero]
theorem dilate (N:ℕ) {s:ℝ} (H:0<s):s^degree N*Z N (s^2)=(s^N)⁻¹*Z N 1:=by
  have E:=Measure.integral_comp_smul_of_nonneg (volume:Measure (V N)) (full N 1) s (hR:=H.le)
  simp_rw [supported H] at E
  simpa only [integral_const_mul,integration,Module.finrank_pi,Fintype.card_fin,smul_eq_mul] using E
theorem inverse_temperature (N:ℕ) {ρ:ℝ} (P:0<ρ):Z N ρ=Z N 1/ρ^(N^2) :=by
  let s:=sqrt ρ
  have H:0<s:=sqrt_pos.mpr P
  have S:s^2=ρ:=sq_sqrt P.le
  have D:=dilate N H
  rw [S] at D
  have total:s^N*s^degree N=ρ^(N^2):=by
    rw [←pow_add,D4FluxGroundM2SizeHomogeneity.dimension, pow_mul,S]
  apply (eq_div_iff (pow_ne_zero _ P.ne')).mpr
  rw [←total]
  calc _=s^N*(s^degree N*Z N ρ):=by ring
       _=_:=by rw [D];field_simp [H.ne']
def expectation (N:ℕ) (t:ℝ):ℝ:=
  (∫x:V N,Real.exp (-t*size x)*((∏i,x i)*slater (ground N).val x*slater (ground N).val x) ∂(μN N))/
    measured (ground N) (ground N)
theorem true_source {N:ℕ} (t:ℝ) (x:V N):
    Real.exp (-t*size x)*((∏i,x i)*slater (ground N).val x*slater (ground N).val x)=density (1+t) x:=by
  rw [show (ground N).val=(fun i:Fin N=>i.val) by rfl,D4FluxGroundM2SizeHomogeneity.original]
  unfold density;rw [←mul_assoc,←Real.exp_add];congr 2;ring
theorem unweighted (N:ℕ):Z N 1=measured (ground N) (ground N):=by
  unfold Z measured;simp_rw [show (ground N).val=(fun i:Fin N=>i.val) by rfl,D4FluxGroundM2SizeHomogeneity.original]
theorem transform (N:ℕ) {t:ℝ} (T: -1<t):expectation N t=((1+t)^(N^2))⁻¹ :=by
  have H:0<1+t:=by linarith
  have Zp:0<measured (ground N) (ground N):=by rw [D4FluxHalfBPSManyParticleNorm.norm,if_pos rfl];positivity
  simp_rw [expectation,true_source]
  change Z N (1+t)/measured _ _=_
  rw [inverse_temperature N H,unweighted];field_simp [Zp.ne',(pow_pos H _).ne']
def gammaDensity (d:ℕ) (x:ℝ):ℝ:=x^d*Real.exp (-x)/(d.factorial:ℝ)
theorem gamma_transform (d:ℕ) {t:ℝ} (T: -1<t):
    (∫x in Ioi (0:ℝ),Real.exp (-t*x)*gammaDensity d x)=((1+t)^(d+1))⁻¹ :=by
  have h:0<1+t:=by linarith
  have h1:0<(d:ℝ)+1:=by positivity
  have E:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(d:ℝ)+1) (r:=1+t) h1 h
  have S (x:ℝ):Real.exp (-t*x)*gammaDensity d x=
      (d.factorial:ℝ)⁻¹*(x^d*Real.exp (-(1+t)*x)):=by
    unfold gammaDensity;rw [show -(1+t)*x= -t*x+ -x by ring,Real.exp_add];ring
  simp_rw [S];rw [integral_const_mul]
  simp only [add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] at E
  simp_rw [neg_mul] at S ⊢
  rw [E,←Nat.cast_succ,Real.rpow_natCast]
  rw [one_div,inv_pow]
  field_simp [(pow_pos h _).ne',(show (d.factorial:ℝ)≠0 by positivity)] <;>ring
end AdS4CFT3.D4FluxGroundM2SizeLaplace
#print axioms AdS4CFT3.D4FluxGroundM2SizeLaplace.transform
