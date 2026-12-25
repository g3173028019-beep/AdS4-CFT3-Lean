import AdS4CFT3.D4FluxActualHolomorphicModesHarmonic
import AdS4CFT3.D4FluxActualScalarKKPhysicalJoin

/-! # Actual highest Hopf scalar mode, deck descent and local light branch

For every literal four-coordinate holomorphic monomial, the
Cartesian differential equation and full Hopf-circle pullback
are already genuine. Here its charge is exactly the polynomial
degree, and its nonzero Haar scalar vector lies in the lens
tower iff the deck congruence holds. The mixed trace/flux
local physical equations then give the usual light and heavy
branches; the physical BPS light quantization and exclusion
of degree 0,1 are the previously stated standard inputs.
Nothing about interacting boundary OPEs is assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicModeLensSelection
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualIndependentComplexPhaseWeights (coordinate sign mode)
open D4FluxActualHolomorphicModesHarmonic (genuine_scalar_harmonic)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis positive positive_even positive_odd
  nullX null_even null_odd weight_even)
open D4FluxActualFormHopfPullback (polyRotate polyRotate_null phase_nat_mul)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarRep_injective_hom scalarHaar_rep)
open D4FluxActualScalarWeakLensTower (lens eigen actualWeak weakLensEigen scalarRep_turn layer_weak actual_weak_iff)
open D4FluxActualHaarDeckProjection (equivariant_mem)
open D4FluxActualHaarFormCircleAction (turn)
open D4FluxActualScalarKKPhysicalJoin (traceResidualActual formResidualActual scalar_mode_equiv trace_flux_boundary)
open D4FluxKKTraceFluxScalarMixing (light heavy ms mt kinetic active)
theorem coordinate_null (a:Fin 4):coordinate true a=nullX (evenAxis a):=by
  rw [coordinate,nullX,null_even,smul_eq_C_mul]
  rfl
theorem coordinate_hopf (a:Fin 4) (t:ℝ):
    polyRotate t (coordinate true a)=phase 1 t • coordinate true a:=by
  rw [coordinate_null,polyRotate_null,weight_even]
theorem exact_mode_hopf (e:Ex) (t:ℝ):
    polyRotate t (mode true e)=phase (e.degree:ℤ) t • mode true e:=by
  rw [mode,map_prod]
  simp_rw [map_pow,coordinate_hopf,smul_pow,Finset.prod_smul]
  rw [Finset.prod_pow_eq_pow_sum,←Finsupp.degree_eq_sum]
  congr 1
  rw [←phase_nat_mul,mul_one]
theorem mode_nonzero (b:Bool) (e:Ex):mode b e≠0:=by
  let x:Axis→ℂ:=fun i=>if positive i then 1 else 0
  have E(a:Fin 4):eval x (coordinate b a)=1:=by simp [coordinate,x,positive_even,positive_odd]
  have Z:eval x (mode b e)=1:=by simp only [mode,map_prod,map_pow,E,one_pow,Finset.prod_const_one]
  intro H
  rw [H,map_zero] at Z
  exact zero_ne_one Z
theorem actual_mode_nonzero (e:Ex):scalarRep (mode true e)≠0:=by
  intro H
  have E:scalarRep (mode true e)=scalarRep 0:=by rw [H,map_zero]
  exact mode_nonzero true e (scalarRep_injective_hom (genuine_scalar_harmonic true e).1 (by simp [D4FluxRaritaActualEulerHomogeneity.scalarEuler]) E)
theorem actual_hopf (e:Ex) (t:ℝ):
    turn 0 t (scalarRep (mode true e))=phase (e.degree:ℤ) t • scalarRep (mode true e):=by
  rw [scalarRep_turn,exact_mode_hopf,map_smul]
theorem lens_membership {k:ℕ} (hk:0<k) (m:ℤ) (e:Ex):
    scalarRep (mode true e)∈lens e.degree k m↔(k:ℤ)∣(e.degree:ℤ)-m:=by
  change (scalarRep (mode true e)∈D4FluxActualHaarHarmonicOrthogonality.layer 0 e.degree ∧
    scalarRep (mode true e)∈D4FluxActualHaarDeckProjection.equivariant 0 k m)↔_
  have H:scalarRep (mode true e)∈D4FluxActualHaarHarmonicOrthogonality.layer 0 e.degree:=
    (scalarHaar_rep _ _).mpr ⟨_,genuine_scalar_harmonic true e,rfl⟩
  rw [and_iff_right H]
  rw [equivariant_mem,actual_hopf,←deck_phase_iff hk]
  exact ⟨fun E=>smul_left_injective ℂ (actual_mode_nonzero e) E,fun E=>by rw [E]⟩
theorem actual_scalar_lens_mode {k:ℕ} (hk:0<k) (e:Ex) (hd:k∣e.degree):
    actualWeak k 0 (eigen e.degree) (scalarRep (mode true e)):=by
  apply (actual_weak_iff _ _ _ _).mpr
  apply layer_weak
  apply (lens_membership hk _ _).mpr
  simpa using (show (k:ℤ)∣(e.degree:ℤ) by exact_mod_cast hd)
theorem genuine_light_heavy_residual (e:Ex) (h b x y:ℝ):
    (traceResidualActual (mode true e) h b x=0∧formResidualActual (mode true e) h b y=0)↔
      (light e.degree x y=ms e.degree*light e.degree h b∧
        heavy e.degree x y=mt e.degree*heavy e.degree h b):=
  scalar_mode_equiv (genuine_scalar_harmonic true e) (actual_mode_nonzero e) h b x y
theorem propagating_light (e:Ex):
    (0 < kinetic e.degree↔2≤e.degree)∧
    ((e.degree:ℝ)/2)*((e.degree:ℝ)/2-3)=ms e.degree/4:=by
  refine ⟨active _,?_⟩
  exact (trace_flux_boundary _ _).1.mpr (Or.inl rfl)
end AdS4CFT3.D4FluxActualHolomorphicModeLensSelection
#print axioms AdS4CFT3.D4FluxActualHolomorphicModeLensSelection.lens_membership
#print axioms AdS4CFT3.D4FluxActualHolomorphicModeLensSelection.genuine_light_heavy_residual
