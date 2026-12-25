import AdS4CFT3.S3WeylOrbit
import AdS4CFT3.AngularLocalization
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
/-! # Regular Cartan saddles have full measure and supply the zero-mode roots
We factor the finite-mode density into independent orbit Jacobians and
nonzero angular-mode factors. This does not evaluate a flag-manifold volume. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Weyl
open MeasureTheory Matrix AdS4CFT3.OneLoop.Angular AdS4CFT3.Oscillatory AdS4CFT3.QuantumGas
theorem regular_ae (n:ℕ) : ∀ᵐs:Fin n→ℝ,Function.Injective s := by
  classical
  have h (i j:Fin n):∀ᵐs:Fin n→ℝ, s i=s j → i=j := by
    by_cases hij:i=j
    · exact Filter.Eventually.of_forall fun _ _=>hij
    let d:(Fin n→ℝ)→ₗ[ℝ]ℝ:=(LinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℝ) i)-(LinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℝ) j)
    let v:Fin n→ℝ:=Pi.single i 1
    have hp:d.ker≠⊤:=by
      intro hc
      have hm:v∈d.ker:=by rw [hc];trivial
      change v i-v j=0 at hm
      simp [v,Pi.single_apply,hij,Ne.symm hij] at hm
    have hz:=Measure.addHaar_submodule (volume:Measure (Fin n→ℝ)) d.ker hp
    have hv:∀ᵐs:Fin n→ℝ,s∉d.ker:=by
      rw [ae_iff];simp only [not_not];exact hz
    filter_upwards [hv] with s hs hEq
    exact False.elim (hs (show s i-s j=0 from sub_eq_zero.mpr hEq))
  exact (ae_all_iff.mpr fun i=>ae_all_iff.mpr fun j=>h i j)
def sigma {n:ℕ}(x:Fin n→ℝ)(i:Fin n):ℝ:=x i/(2*Real.pi)
def nonzeroVector (u:ℝ)(M:ℕ):ℝ:=vectorZero*(angularVectorCut u M/angularVectorCut 0 M)
private theorem pair_mul {n:ℕ}(f g:Fin n→Fin n→ℝ):
    pairProd (fun i j=>f i j*g i j)=pairProd f*pairProd g := by simp [pairProd,Finset.prod_mul_distrib]
theorem separated_group {n:ℕ}(x:Fin n→ℝ)(M:ℕ):
    (pairProd (fun i j=>angularRootFactor (x j-x i) M))^2 =
    LinearMap.det (fderiv ℝ (chart (sigma x)) 0).toLinearMap *
    (pairProd (fun i j=>nonzeroVector (sigma x j-sigma x i) M))^2 := by
  rw [chart_det,←mul_pow,←pair_mul]
  congr 1
  apply congrArg pairProd
  funext i j
  simp only [angularRootFactor,nonzeroVector,sigma,←sub_div];ring
theorem two_group_density {n:ℕ}(z:DVec n)(M:ℕ): angularDensity z M =
    LinearMap.det (fderiv ℝ (chart (sigma z.1)) 0).toLinearMap *
    LinearMap.det (fderiv ℝ (chart (sigma z.2)) 0).toLinearMap *
    ((pairProd (fun i j=>nonzeroVector (sigma z.1 j-sigma z.1 i) M)) *
     (pairProd (fun i j=>nonzeroVector (sigma z.2 j-sigma z.2 i) M)) *
     ∏i,∏j,angularMatterFactor (z.1 i-z.2 j) M)^2 := by
  unfold angularDensity
  rw [mul_pow,mul_pow,separated_group,separated_group,mul_pow,mul_pow];ring
#print axioms regular_ae
#print axioms two_group_density
end AdS4CFT3.OneLoop.Weyl
