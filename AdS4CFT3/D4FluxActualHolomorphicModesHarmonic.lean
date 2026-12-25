import AdS4CFT3.D4FluxActualIndependentComplexPhaseWeights
import AdS4CFT3.D4FluxActualScalarNullBidegreeCount

/-! # Actual holomorphic and antiholomorphic Cartesian modes are harmonic

The genuine four complex coordinate polynomials satisfy the
actual Cauchy--Riemann derivative relation in each of the
four real coordinate planes. This condition is closed under
products and every Cartesian derivative, by commutation of
actual partial derivatives. Applying it twice cancels the
two second derivatives in each plane. Thus every actual
holomorphic or antiholomorphic monomial is in the true
ambient scalar Laplace kernel, and has its actual total
degree. This is a direct differential proof, independent
of the previously pending highest-Hopf rank-to-Haar basis
transport. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicModesHarmonic
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxActualComplexPlaneRadialEuler (Ex even_injective odd_injective even_odd_ne)
open D4FluxActualIndependentComplexPhaseWeights (sign sign_sq coordinate mode)
open D4FluxActualScalarNullBidegreeCount (eo)
open D4FluxActualTensorPolynomialTT (scalarHarmonic scalarLap scalarLap_apply)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxChiralRaritaTwoFormRank (Axis)
def CR (b:Bool) (f:P):Prop:=∀a:Fin 4,pderiv (oddAxis a) f=C (sign b)*pderiv (evenAxis a) f
theorem coordinate_CR (b:Bool) (j:Fin 4):CR b (coordinate b j):=by
  intro a
  by_cases H:a=j
  · subst j
    simp [coordinate,pderiv_mul,pderiv_X_of_ne,even_odd_ne,Ne.symm (even_odd_ne a a)]
  · have E:evenAxis a≠evenAxis j:=fun e=>H (even_injective e)
    have O:oddAxis a≠oddAxis j:=fun e=>H (odd_injective e)
    simp [coordinate,pderiv_mul,pderiv_X_of_ne,H,E,O,even_odd_ne,Ne.symm (even_odd_ne j a)]
theorem CR_one (b:Bool):CR b 1:=by intro a;simp
theorem CR_mul {b:Bool} {f g:P} (F:CR b f) (G:CR b g):CR b (f*g):=by
  intro a
  rw [pderiv_mul,pderiv_mul,F a,G a]
  ring
theorem CR_pow {b:Bool} {f:P} (F:CR b f) (n:ℕ):CR b (f^n):=by
  induction n with
  | zero=>simpa using CR_one b
  | succ n IH=>rw [pow_succ];exact CR_mul IH F
theorem CR_prod {ι:Type*} {b:Bool} (s:Finset ι) (f:ι→P) (H:∀j∈s,CR b (f j)):
    CR b (∏j∈s,f j):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using CR_one b
  | insert j s hj IH=>
    rw [Finset.prod_insert hj]
    exact CR_mul (H j (Finset.mem_insert_self _ _)) (IH (fun i hi=>H i (Finset.mem_insert_of_mem hi)))
theorem mode_CR (b:Bool) (e:Ex):CR b (mode b e):=by
  unfold mode
  exact CR_prod _ _ (fun a _=>CR_pow (coordinate_CR b a) _)
theorem CR_derivative {b:Bool} {f:P} (H:CR b f) (i:Axis):CR b (pderiv i f):=by
  intro a
  rw [pderiv_comm (oddAxis a) i,H a,pderiv_mul,pderiv_C,zero_mul,zero_add,
    pderiv_comm i (evenAxis a)]
theorem plane_lap_zero {b:Bool} {f:P} (H:CR b f) (a:Fin 4):
    pderiv (evenAxis a) (pderiv (evenAxis a) f)+
      pderiv (oddAxis a) (pderiv (oddAxis a) f)=0:=by
  rw [CR_derivative H (oddAxis a) a,pderiv_comm (evenAxis a) (oddAxis a),
    CR_derivative H (evenAxis a) a,←mul_assoc,←map_mul,←pow_two,sign_sq,map_neg,map_one]
  ring
theorem harmonic_CR {b:Bool} {f:P} (H:CR b f):scalarLap f=0:=by
  rw [scalarLap_apply,←Equiv.sum_comp eo (fun a:Axis=>pderiv a (pderiv a f)),Fintype.sum_sum_type]
  change (∑a:Fin 4,pderiv (evenAxis a) (pderiv (evenAxis a) f))+
    (∑a:Fin 4,pderiv (oddAxis a) (pderiv (oddAxis a) f))=0
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun a _=>plane_lap_zero H a)
theorem coordinate_hom (b:Bool) (a:Fin 4):(coordinate b a).IsHomogeneous 1:=by
  unfold coordinate
  exact (isHomogeneous_X _ _).add ((isHomogeneous_X _ _).C_mul _)
theorem mode_hom (b:Bool) (e:Ex):(mode b e).IsHomogeneous e.degree:=by
  rw [Finsupp.degree_eq_sum,mode]
  apply IsHomogeneous.prod
  intro a _
  simpa using (coordinate_hom b a).pow (e a)
theorem genuine_scalar_harmonic (b:Bool) (e:Ex):scalarHarmonic e.degree (mode b e):=
  ⟨(homogeneous_iff _ _).mpr (mode_hom b e),harmonic_CR (mode_CR b e)⟩
end AdS4CFT3.D4FluxActualHolomorphicModesHarmonic
#print axioms AdS4CFT3.D4FluxActualHolomorphicModesHarmonic.genuine_scalar_harmonic
