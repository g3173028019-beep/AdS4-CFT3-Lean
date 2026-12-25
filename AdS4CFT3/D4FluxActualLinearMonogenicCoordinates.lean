import AdS4CFT3.D4FluxActualQuadraticLinearHarmonics
import AdS4CFT3.D4FluxActualSpinQuadraticLinearOverlap
import AdS4CFT3.D4FluxActualCoordinateSpinIntertwiner
import AdS4CFT3.D4FluxActualScalarSpinNormIntertwiner
import AdS4CFT3.D4FluxActualOrdinaryRankFromScalarFischer

/-! # Actual degree-one ordinary monogenic Fock coefficient coordinates

Every genuine degree-one harmonic spinor of fixed ambient
Weyl chirality has unique Cartesian linear coefficient arrays:
the true scalar degree-one sector was proved exhaustive.
Compute the true Cartesian Dirac derivative of that actual
polynomial coefficient representation. Its vanishing is
precisely the actual Fock gamma trace of the vector of
coefficients. This provides genuine finite coordinates for
the physical first ordinary monogenic angular layer, without
an assumed dimension or a replacement spinor operator.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualLinearMonogenicCoordinates
open D4FluxActualQuadraticLinearHarmonics (linPoly lin_harmonic every_linear_harmonic coefficient_linear eval_lin)
open D4FluxActualSpinQuadraticLinearOverlap (SpinLinear)
open D4FluxActualScalarSpinHarmonicCoupling (supported polarize polarize_apply)
open D4FluxActualCoordinateSpinIntertwiner (constantField)
open D4FluxActualScalarSpinNormIntertwiner (chiralPolar evaluated)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem fromComponents fromComponents_mem scalar_component)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualTensorVectorHarmonic (H H_mem)
open D4FluxActualCoordinateSpinHaarNorm (physicalField)
open D4FluxActualRaritaHaarProjectionNorm (linearField)
open D4FluxRaritaActualPolynomialOps (P F actual dp gp dp_apply gp_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis D D_apply)
open D4FluxEightCliffordChiralRealization (S Ket G)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

def gammaTrace (c:Bool) (v:SpinLinear):S:=∑i:Axis,G (!c) i (v i)

def spinPoly (c:Bool) (v:SpinLinear):F:=
  fun b s=>if b=c then linPoly (fun i=>v i s) else 0

theorem spinPoly_HS (c:Bool) (v:SpinLinear):spinPoly c v∈HS c 1:=by
  exact fromComponents_mem c 1 (fun s=>⟨linPoly (fun i=>v i s),(H_mem 1 _).mpr (lin_harmonic _)⟩)

theorem spinPoly_evaluated (c:Bool) (v:SpinLinear):evaluated c (spinPoly c v)=physicalField v:=by
  funext s
  unfold evaluated spinPoly
  simp only [if_true,eval_lin]
  rfl

theorem spinPoly_injective (c:Bool):Function.Injective (spinPoly c):=by
  intro u v E
  funext i s
  have Q:=congrArg (fun f:F=>(f c s).coeff (Finsupp.single i 1)) E
  simp only [spinPoly,if_true,coefficient_linear] at Q
  exact Q

theorem every_linear_spin (c:Bool) (f:F) (hf:f∈HS c 1):∃v:SpinLinear,spinPoly c v=f:=by
  have H:=(HS_mem c 1 f).mp hf
  have E(s:Ket):∃v:Axis→ℂ,linPoly v=f c s:=
    every_linear_harmonic _ ((H_mem 1 _).mp (scalar_component 1 f H.1 c s))
  choose u U using E
  refine ⟨fun i s=>u s i,?_⟩
  funext b s
  by_cases J:b=c
  · subst b
    simpa only [spinPoly,if_true] using U s
  · rw [spinPoly,if_neg J,H.2 b J s]

theorem linPoly_derivative (a:Axis) (v:Axis→ℂ):
    pderiv a (linPoly v)=C (v a):=by
  unfold linPoly
  simp only [map_sum,smul_eq_C_mul,pderiv_C_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ h
    rw [pderiv_X_of_ne h,mul_zero]
  · simp

theorem spin_derivative (c:Bool) (v:SpinLinear) (a:Axis):
    actual.deriv a (spinPoly c v)=constantField (chiralPolar c (v a)):=by
  rw [show actual.deriv a=dp a from rfl]
  funext b s
  rw [dp_apply,spinPoly,constantField,polarize_apply,chiralPolar]
  by_cases J:b=c
  · subst b
    simp only [if_true,mul_one,linPoly_derivative]
  · simp [J]

theorem spin_dirac (c:Bool) (v:SpinLinear):
    D actual (spinPoly c v)=constantField (chiralPolar (!c) (gammaTrace c v)):=by
  rw [D_apply]
  simp_rw [spin_derivative]
  funext b s
  simp only [Finset.sum_apply,constantField,polarize_apply,mul_one]
  have E(i:Axis):actual.Γ i=gp i:=rfl
  simp only [E,gp_apply,constantField,polarize_apply,mul_one,chiralPolar]
  by_cases J:b= !c
  · subst b
    simp only [Bool.not_not,if_true,←map_mul,←map_sum,gammaTrace,Finset.sum_apply,G,LinearMap.coe_mk,AddHom.coe_mk]
  · have Q:(!b)≠c:=by cases b <;>cases c <;>simp_all
    simp [J,Q]

theorem zero_trace_iff (c:Bool) (v:SpinLinear):
    D actual (spinPoly c v)=0↔gammaTrace c v=0:=by
  rw [spin_dirac]
  constructor
  · intro E
    funext s
    apply C_injective Axis ℂ
    have Q:=congrArg (fun f:F=>f (!c) s) E
    simp only [constantField,polarize_apply,mul_one,chiralPolar,if_true,Pi.zero_apply,map_zero] at Q ⊢
    exact Q
  · intro E
    rw [E]
    funext b s
    simp [constantField,polarize_apply,chiralPolar]

theorem actual_monogenic_iff (c:Bool) (v:SpinLinear):
    spinPoly c v∈MS c 1↔gammaTrace c v=0:=by
  constructor
  · intro E
    exact (zero_trace_iff c v).mp ((MS_mem c 1 _).mp E).1.2
  · intro E
    have H:=(HS_mem c 1 _).mp (spinPoly_HS c v)
    exact (MS_mem c 1 _).mpr ⟨⟨H.1.1,(zero_trace_iff c v).mpr E⟩,H.2⟩

theorem every_linear_monogenic (c:Bool) (f:MS c 1):
    ∃v:SpinLinear,gammaTrace c v=0∧spinPoly c v=f.1:=by
  obtain ⟨v,E⟩:=every_linear_spin c f.1 f.2.1
  refine ⟨v,(actual_monogenic_iff c v).mp ?_,E⟩
  rw [E]
  exact f.2

end D4FluxActualLinearMonogenicCoordinates
#print axioms AdS4CFT3.D4FluxActualLinearMonogenicCoordinates.actual_monogenic_iff
#print axioms AdS4CFT3.D4FluxActualLinearMonogenicCoordinates.every_linear_monogenic
