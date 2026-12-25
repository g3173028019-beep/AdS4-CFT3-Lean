import AdS4CFT3.D4FluxActualHolomorphicModesHarmonic

/-! # Actual scalar harmonics in the mixed ABJM N=2 complex structure

Choose the positive physical null coordinate in the first
two real planes (A₁,A₂) and the negative in the last two
(B₁,B₂). Each plane has its own Cauchy--Riemann sign. The
actual differential identities still close under arbitrary
products and Cartesian partial derivatives; the true flat
Laplacian vanishes. The actual full Hopf charge is #A−#B
rather than the total degree. This is the literal signed
chiral harmonic basis before any deck projection. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralMixedComplexStructure
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxActualComplexPlaneRadialEuler (Ex even_injective odd_injective even_odd_ne)
open D4FluxActualIndependentComplexPhaseWeights (coordinate sign sign_sq)
open D4FluxActualHolomorphicModesHarmonic (coordinate_hom)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis nullX null_odd weight_even weight_odd)
open D4FluxActualScalarNullBidegreeCount (eo)
open D4FluxActualTensorPolynomialTT (scalarLap scalarLap_apply scalarHarmonic)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
def handed (a:Fin 4):Bool:=decide (a.val<2)
def mixedCoord (a:Fin 4):P:=coordinate (handed a) a
def mixedMode (e:Ex):P:=∏a:Fin 4,mixedCoord a^(e a)
def mixedCR (f:P):Prop:=∀a:Fin 4,pderiv (oddAxis a) f=C (sign (handed a))*pderiv (evenAxis a) f
theorem coordinate_mixed_CR (j:Fin 4):mixedCR (mixedCoord j):=by
  intro a
  by_cases H:a=j
  · subst j
    exact D4FluxActualHolomorphicModesHarmonic.coordinate_CR (handed a) a a
  · have E:evenAxis a≠evenAxis j:=fun e=>H (even_injective e)
    have O:oddAxis a≠oddAxis j:=fun e=>H (odd_injective e)
    simp [mixedCoord,coordinate,pderiv_mul,pderiv_X_of_ne,H,E,O,even_odd_ne,Ne.symm (even_odd_ne j a)]
theorem mixed_CR_one:mixedCR 1:=by intro a;simp
theorem mixed_CR_mul {f g:P} (F:mixedCR f) (G:mixedCR g):mixedCR (f*g):=by
  intro a;rw [pderiv_mul,pderiv_mul,F a,G a];ring
theorem mixed_CR_pow {f:P} (F:mixedCR f) (n:ℕ):mixedCR (f^n):=by
  induction n with
  | zero=>simpa using mixed_CR_one
  | succ n IH=>rw [pow_succ];exact mixed_CR_mul IH F
theorem mixed_CR_prod {ι:Type*} (s:Finset ι) (f:ι→P) (H:∀i∈s,mixedCR (f i)):
    mixedCR (∏i∈s,f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [mixed_CR_one]
  | insert i s hi IH=>rw [Finset.prod_insert hi];exact mixed_CR_mul (H i (by simp)) (IH (fun j hj=>H j (by simp [hj])))
theorem mixed_mode_CR (e:Ex):mixedCR (mixedMode e):=
  mixed_CR_prod _ _ (fun j _=>mixed_CR_pow (coordinate_mixed_CR j) _)
theorem mixed_derivative {f:P} (h:mixedCR f) (i:Axis):mixedCR (pderiv i f):=by
  intro a
  rw [pderiv_comm (oddAxis a) i,h a,pderiv_mul,pderiv_C,zero_mul,zero_add,pderiv_comm i (evenAxis a)]
theorem mixed_plane_lap {f:P} (h:mixedCR f) (a:Fin 4):
    pderiv (evenAxis a) (pderiv (evenAxis a) f)+pderiv (oddAxis a) (pderiv (oddAxis a) f)=0:=by
  rw [mixed_derivative h (oddAxis a) a,pderiv_comm (evenAxis a) (oddAxis a),
    mixed_derivative h (evenAxis a) a,←mul_assoc,←map_mul,←pow_two,sign_sq,map_neg,map_one]
  ring
theorem mixed_harmonic {f:P} (h:mixedCR f):scalarLap f=0:=by
  rw [scalarLap_apply,←Equiv.sum_comp eo (fun a:Axis=>pderiv a (pderiv a f)),Fintype.sum_sum_type]
  change (∑a:Fin 4,pderiv (evenAxis a) (pderiv (evenAxis a) f))+
    (∑a:Fin 4,pderiv (oddAxis a) (pderiv (oddAxis a) f))=0
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun a _=>mixed_plane_lap h a)
theorem mixed_mode_hom (e:Ex):(mixedMode e).IsHomogeneous e.degree:=by
  rw [mixedMode,Finsupp.degree_eq_sum]
  apply IsHomogeneous.prod
  intro a _
  simpa only [mixedCoord,one_mul] using (coordinate_hom (handed a) a).pow (e a)
theorem true_mixed_harmonic (e:Ex):scalarHarmonic e.degree (mixedMode e):=
  ⟨(homogeneous_iff _ _).mpr (mixed_mode_hom e),mixed_harmonic (mixed_mode_CR e)⟩
theorem mixed_mode_add (e f:Ex):mixedMode (e+f)=mixedMode e*mixedMode f:=by
  simp only [mixedMode,Finsupp.add_apply,pow_add,Finset.prod_mul_distrib]
end AdS4CFT3.D4FluxActualABJMChiralMixedComplexStructure
#print axioms AdS4CFT3.D4FluxActualABJMChiralMixedComplexStructure.true_mixed_harmonic
