import AdS4CFT3.DiskQESAngularAffineLinearResponseDualComparison

/-!
# Quantitative small-amplitude entropy response for bounded-scaled linear state current

For any independently supplied measured state with
actual bounded-scaled linear response current, the
full original affine generalized entropy infimum
exists at small amplitude even without an attained
nonlinear primal. The exact dual density satisfies a
quantitative quadratic comparison up to saturation
from its rationalized square root. Thus
  −ε(1+ε² M) ‖H*F‖²/2 ≤ inf S_gen ≤ −ε‖H*F‖²/2 .
The remaining normalized entropy error is at most
ε³ M‖H*F‖²/2. This is an actual full periodic
weak nonlinear-to-Jacobi comparison, not a finite
Galerkin expansion or assumed uniform primal slope.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_dual_density_bounded_saturation_upper {t r a d : ℝ}
    (T : 0<t) (J : t^2*(r^2+a^2)≤d) (D : d≤1):
    exactAreaDualDensity t r a≤(1+d)*(r^2+a^2)/2 := by
  let q:=r^2+a^2
  let z:=t^2*q
  let b:=sqrt (1-z)
  have Q:0≤q:=by positivity
  have Z0:0≤z:=mul_nonneg (sq_nonneg t) Q
  have Zd:z≤d:=J
  have Z1:z≤1:=Zd.trans D
  have B:0≤b:=sqrt_nonneg _
  have B2:b^2=1-z:=sq_sqrt (sub_nonneg.mpr Z1)
  have B0:1-z≤b:=by
    apply (sq_le_sq₀ (sub_nonneg.mpr Z1) B).mp
    rw [B2]
    nlinarith only [mul_nonneg Z0 (sub_nonneg.mpr Z1)]
  have K:2≤(1+z)*(1+b):=by
    have R:=mul_le_mul_of_nonneg_left (add_le_add_left B0 1) (show 0≤1+z by positivity)
    nlinarith only [R,mul_nonneg Z0 (sub_nonneg.mpr Z1)]
  have D0:0≤d:=Z0.trans Zd
  have L:2≤(1+d)*(1+b):=K.trans (mul_le_mul_of_nonneg_right (show 1+z≤1+d by linarith only [Zd]) (by positivity))
  have A:exactAreaDualDensity t r a=q/(1+b):=by
    unfold exactAreaDualDensity
    change (1-b)/t^2=_
    field_simp [T.ne',(show 0<1+b by positivity).ne']
    nlinarith only [B2]
  rw [A]
  change q/(1+b)≤(1+d)*q/2
  apply (div_le_div_iff₀ (by positivity : 0<1+b) (by norm_num : (0:ℝ)<2)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left L Q]

theorem actual_scaled_bounded_linear_cost_upper {j : DiskEnergyHilbert} {eps M : ℝ}
    (B : physicalLinearCurrentScaledBound j M) (D : eps^2*M≤1):
    actualWeakAreaDualCost (eps • j)≤eps^2*(1+eps^2*M)*‖j‖^2/2 := by
  let c:=eps^2*(1+eps^2*M)/2
  have I:Integrable (fun x=>c*((j 0 x)^2+(j 1 x)^2)) diskMeasure:=
    (((Lp.memLp (j 0)).integrable_sq).add ((Lp.memLp (j 1)).integrable_sq)).const_mul _
  have A:=physical_linear_current_scaled_admissible B D
  have K:∀ᵐx ∂diskMeasure,actualWeakAreaDualDensity (eps • j) x≤c*((j 0 x)^2+(j 1 x)^2):=by
    filter_upwards [B.2,Lp.coeFn_smul eps (j 0),Lp.coeFn_smul eps (j 1),ae_actual_depth] with x X R T Z
    unfold actualWeakAreaDualDensity
    change exactAreaDualDensity x.1 ((eps • j 0:DiskGradientL2) x) ((eps • j 1:DiskGradientL2) x)≤_
    rw [R,T,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    have J:x.1^2*((eps*j 0 x)^2+(eps*j 1 x)^2)≤eps^2*M:=by
      calc
        _=eps^2*(x.1^2*((j 0 x)^2+(j 1 x)^2)):=by ring
        _≤_:=mul_le_mul_of_nonneg_left X (sq_nonneg eps)
    exact (actual_dual_density_bounded_saturation_upper Z.1 J D).trans_eq (by unfold c;ring)
  have W:=integral_mono_ae (actual_weak_area_dual_density_integrable _ A) I K
  unfold actualWeakAreaDualCost
  rw [←real_inner_self_eq_norm_sq,actual_weak_energy_pair_integral]
  have R:(fun x=>c*((j 0 x)^2+(j 1 x)^2))=fun x=>c*(j 0 x*j 0 x+j 1 x*j 1 x):=by funext x;ring
  rw [R,integral_const_mul] at W
  exact W.trans_eq (by unfold c;ring)

theorem actual_bounded_linear_affine_entropy_infimum_error {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2)
    {eps M : ℝ} (E : 0<eps)
    (B : physicalLinearCurrentScaledBound (physicalLinearAffineCurrent H P F) M) (D : eps^2*M≤1):
    let q:=periodicHeightForce H P F
    let m:=sInf (range (fun u:periodicPhysicalClosure H P=>actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps))
    (-eps*(1+eps^2*M)*‖q‖^2/2≤m ∧ m≤ -eps*‖q‖^2/2) := by
  let q:=periodicHeightForce H P F
  let j:=physicalLinearAffineCurrent H P F
  let m:=sInf (range (fun u:periodicPhysicalClosure H P=>actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps))
  have J:=actual_linear_affine_current_certificate H P F B D
  obtain ⟨k,⟨K,L⟩,_⟩:=actual_physical_affine_dual_minimum_exists_unique H P F eps ⟨_,J⟩
  have Z:m= -actualWeakAreaDualCost k/eps:=actual_affine_physical_generalized_entropy_infimum_eq_dual H P F E k K L
  have C:=actual_feasible_dual_cost_ge_linear_energy H P F E.le k K
  have A:=actual_scaled_bounded_linear_cost_upper B D
  have N:‖j‖=‖q‖:=norm_neg _
  change actualWeakAreaDualCost (eps • j)≤eps^2*(1+eps^2*M)*‖j‖^2/2 at A
  rw [N] at A
  have U:= (L _ J).trans A
  change -eps*(1+eps^2*M)*‖q‖^2/2≤m ∧ m≤ -eps*‖q‖^2/2
  rw [Z]
  constructor
  · apply (le_div_iff₀ E).mpr
    nlinarith only [U]
  · apply (div_le_iff₀ E).mpr
    nlinarith only [C]

#print axioms actual_bounded_linear_affine_entropy_infimum_error
end AdS4CFT3.DiskQES.Angular
