import AdS4CFT3.M2RankThreeStress
/-! # Direct localized two-point norm of the uncentered three-brane cubic
The uncentered single trace is not the primitive traceless cubic. We
expand the eleven monomials of the original rank-three matrix trace,
apply the measured color-dependent Wick pair to each actual monomial,
and integrate. The two irrational traceless integrals cancel. No
Cherednik representation, abstract commutator, or twisted-trace input
is used for this independent measurement. Here the archived oscillator
has elementary half-circle contraction 1, i.e. Planck unit 2. -/
noncomputable section
namespace AdS4CFT3.M2SphereUncenteredCubicRankThree
open M2MatrixWard M2CubicPrimitive M2FiniteCenter M2RankThreeCubic MvPolynomial Finset Real
open scoped BigOperators

def bare:P 3:=M2TraceExclusion.p 3 3

/-- The archive's coefficient reader divides this integer by nine.
Pure diagonal cubes have coefficient one; the other cyclic orbits
have coefficient three. -/
def cycles:List Term:=[
  (((0,0),(0,0),(0,0)),9),(((1,1),(1,1),(1,1)),9),(((2,2),(2,2),(2,2)),9),
  (((0,0),(0,1),(1,0)),27),(((1,1),(0,1),(1,0)),27),
  (((0,0),(0,2),(2,0)),27),(((2,2),(0,2),(2,0)),27),
  (((1,1),(1,2),(2,1)),27),(((2,2),(1,2),(2,1)),27),
  (((0,1),(1,2),(2,0)),27),(((0,2),(1,0),(2,1)),27)]

set_option maxHeartbeats 550000 in
theorem literal_uncentered : bare=poly cycles:=by
  apply MvPolynomial.funext;intro v
  norm_num [bare,M2TraceExclusion.p,poly,cycles,polyT,coeffT,generic,Matrix.trace,Matrix.diag,
    Fin.sum_univ_succ,pow_succ,Matrix.mul_apply] <;>ring

theorem distinguish_cycles:cycles.Pairwise (fun u v=>occ u.1≠occ v.1):=by
  have h:cycles.Pairwise (fun u v=>signature u.1≠signature v.1):=by decide +kernel
  exact h.imp (fun {_ _} hn he=>hn (occ_key he))

theorem localized_uncentered (z:Config 3):ev z (pairedBC bare bare)=
    18+18*(pairK z 0 1+pairK z 0 2+pairK z 1 2)+9*(triK z 0 1 2+triK z 0 2 1):=by
  rw [score_eq,literal_uncentered];change score z (poly cycles) (cycles.map polyT).sum=_
  rw [map_list_sum,List.map_map]
  have h:cycles.map ((score z (poly cycles)) ∘ polyT)=
      cycles.map (fun t=>coeffT t*(coeffT t*mass z (occ t.1))):=by
    apply List.map_congr_left;intro t ht
    rw [Function.comp_apply,score_term,read_coef cycles distinguish_cycles t ht]
  rw [h];simp only [mass_three]
  norm_num [cycles,coeffT,pairK,triK,kd] <;>ring

theorem centered_split_at_gap (z:Config 3):
    ev z (pairedBC bare bare)=ev z (pairedBC (primitive 3) (primitive 3))+
      3*ev z (pairedBC (rel 3 2) (rel 3 2))+2:=by
  rw [localized_uncentered,fixed_cycles,M2RankThreeStress.fixed]
  unfold M2RankThreeStress.radial2
  rw [←pair_sech,←pair_sech,←pair_sech];ring

theorem normalized_average_one:avg (1:BC 3)=1:=by
  change (∫x:Config 3,QuantumGas.minor 1 x*1)/den 3=1
  simp only [mul_one];exact div_self (den_pos 3).ne'

/-- Direct normalized Fermi-gas integral, before Planck rescaling. -/
theorem measured_uncentered_three:paired bare bare=27:=by
  have h:pairedBC bare bare=pairedBC (primitive 3) (primitive 3)+
      (3:ℝ) • pairedBC (rel 3 2) (rel 3 2)+(2:ℝ) • (1:BC 3):=by
    apply bc_ext;intro z
    simp only [map_add,map_smul,smul_eq_mul]
    change _=_+_+2*1
    rw [mul_one,centered_split_at_gap]
  change avg (pairedBC bare bare)=_
  rw [h,map_add,map_add,map_smul,map_smul,normalized_average_one]
  change paired (primitive 3) (primitive 3)+3*paired (rel 3 2) (rel 3 2)+2*1=27
  rw [M2RankThreeIntegral.exact_cubic_pairing,M2RankThreeStress.relative_quadratic]
  field_simp [ne_of_gt (sub_pos.mpr Real.pi_gt_three)];ring

#print axioms localized_uncentered
#print axioms measured_uncentered_three
end AdS4CFT3.M2SphereUncenteredCubicRankThree
