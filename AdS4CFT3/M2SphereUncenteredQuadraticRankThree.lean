import AdS4CFT3.M2SphereCubicUnitCalibration
/-! # The independent spin-one amplitude follows the measured stress norm
Unlike the adjacent cubic, the normalized sphere pairing of the
uncentered quadratic trace retains its transcendental dependence.
Compute its six actual matrix monomials at fixed eigenvalues. The
center contributes exactly 2 before Planck rescaling, not an
arbitrary fitting coefficient. This gives the physical highest/lowest
spin-one normalization for the SU(2) tensor Ward identities. -/
noncomputable section
namespace AdS4CFT3.M2SphereUncenteredQuadraticRankThree
open M2MatrixWard M2CubicPrimitive M2FiniteCenter M2RankThreeCubic M2RankThreeStress
open M2SphereUncenteredCubicRankThree M2SphereCubicUnitCalibration MvPolynomial Finset Real
open scoped BigOperators

def quadraticBare:P 3:=M2TraceExclusion.p 3 2
/-- In the relative stress archive c₂ divides by 3. -/
def quadraticCycles:List Lb:=[
  (((0,0),(0,0)),3),(((1,1),(1,1)),3),(((2,2),(2,2)),3),
  (((0,1),(1,0)),6),(((0,2),(2,0)),6),(((1,2),(2,1)),6)]

theorem literal_quadratic : quadraticBare=P2 quadraticCycles:=by
  apply MvPolynomial.funext;intro v
  norm_num [quadraticBare,M2TraceExclusion.p,P2,quadraticCycles,variable_form,c2,
    generic,Matrix.trace,Matrix.diag,Fin.sum_univ_succ,pow_two,Matrix.mul_apply] <;>ring

theorem distinguish_quadratic:quadraticCycles.Pairwise (fun u v=>occ2 u.1≠occ2 v.1):=by
  have h:quadraticCycles.Pairwise (fun u v=>M2RankThreeStress.key u.1≠M2RankThreeStress.key v.1):=by decide +kernel
  apply h.imp;intro u v hn he;apply hn
  let L:Index 3→ₗ[ℕ]ℕ:=Finsupp.linearCombination ℕ (fun c:Color 3=>3^(num c))
  simpa [L,occ2,M2RankThreeStress.key] using congrArg L he

theorem full_stress_at_gap (z:Config 3):ev z (pairedBC quadraticBare quadraticBare)=
    6+4*(pairK z 0 1+pairK z 0 2+pairK z 1 2):=by
  rw [score_eq,literal_quadratic]
  change score z (P2 quadraticCycles) (quadraticCycles.map T2).sum=_
  rw [map_list_sum,List.map_map]
  have h:quadraticCycles.map ((score z (P2 quadraticCycles)) ∘ T2)=
      quadraticCycles.map (fun t=>c2 t*(c2 t*mass z (occ2 t.1))):=by
    apply List.map_congr_left;intro t ht
    rw [Function.comp_apply,score2,read_on quadraticCycles distinguish_quadratic t ht]
  rw [h];simp only [mass2];norm_num [quadraticCycles,c2,pairK,kd] <;>ring

theorem relative_stress_plus_center : paired quadraticBare quadraticBare=paired (rel 3 2) (rel 3 2)+2:=by
  have h:pairedBC quadraticBare quadraticBare=pairedBC (rel 3 2) (rel 3 2)+(2:ℝ) • (1:BC 3):=by
    apply bc_ext;intro z
    rw [full_stress_at_gap,map_add,map_smul,M2RankThreeStress.fixed]
    change _=radial2 z+2*1
    unfold radial2;rw [←pair_sech,←pair_sech,←pair_sech];ring
  change avg _=avg _+2
  rw [h,map_add,map_smul,normalized_average_one,smul_eq_mul,mul_one]

theorem quadratic_rescaled : rescaleFields quadraticBare=(unitField^2) • quadraticBare:=by
  have single(t:Lb):rescaleFields (T2 t)=unitField^2 • T2 t:=by
    simp only [variable_form,rescaleFields,map_mul,aeval_C,aeval_X,algebraMap_eq,
      Algebra.smul_def,map_pow];ring
  rw [literal_quadratic]
  unfold P2
  rw [map_list_sum,List.map_map,List.smul_sum,List.map_map]
  apply congrArg List.sum;exact List.map_congr_left (fun t _=>single t)

/-- The integrated genuine t₂₀–t₀₂ correlator in unit Planck convention. -/
theorem original_unit_sphere_quadratic :
    paired (rescaleFields quadraticBare) (rescaleFields quadraticBare)=
      (11*Real.pi-34)/(2*(Real.pi-3)):=by
  rw [quadratic_rescaled,paired_scaling _ _ (by unfold unitField;positivity),
    calibration_square,relative_stress_plus_center,M2RankThreeStress.relative_quadratic]
  field_simp [ne_of_gt (sub_pos.mpr Real.pi_gt_three)];ring

#print axioms original_unit_sphere_quadratic
end AdS4CFT3.M2SphereUncenteredQuadraticRankThree
