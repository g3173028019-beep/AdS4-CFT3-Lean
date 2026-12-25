import AdS4CFT3.ThermalHairSchwarzBFHardyForm
import AdS4CFT3.ThermalHairSchwarzBFCanonicalTrial

/-!
# The exact all-temperatures BF quadratic-form threshold is λ=1/2

An iff for the actual asymptotically AdS vacuum family: every compact
exterior Dirichlet shell has nonnegative scalar radial quadratic form
at *every positive temperature* exactly when λ≥1/2. Necessity uses
one fixed C¹ bump for a whole near-extremal interval, not a negative
point of a comparison potential or a field supported at the horizon.
This identifies a sharp variational threshold; no self-adjoint global
spectral realization or growth rate below threshold is asserted.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF
open Set Filter Real MeasureTheory
open scoped Topology Interval

theorem Throat.slope_continuous {e q L r : ℝ} (er : e<r) : ContinuousAt (bumpSlope e q L) r :=by
  have h:0<r-e:=sub_pos.mpr er
  have k:0<sqrt (r-e):=Real.sqrt_pos.mpr h
  have t:ContinuousAt (logTime e q L) r:=by unfold logTime;fun_prop (disch:=exact h.ne')
  unfold bumpSlope gp g
  fun_prop (disch:=first | exact h.ne' | exact mul_ne_zero h.ne' k.ne')

theorem Throat.true_shell_counterexample {lam : ℝ} (soft : lam<1/2) :
    ∃R a b : ℝ,0<R ∧ 1<3*R^2 ∧ R<a ∧ a<b ∧ ∃u v : ℝ→ℝ,
      (∀r∈Icc a b,HasDerivAt u (v r) r) ∧ ContinuousOn v (Icc a b) ∧
      u a=0 ∧ v a=0 ∧ u b=0 ∧ v b=0 ∧ (∫r in a..b,Hardy.bare R lam r (u r) (v r))<0 :=by
  let e:=Hardy.edge;have ep:0<e:=Hardy.edge_pos;have c:3*e^2=1:=Hardy.edge_law
  obtain ⟨q,L,qp,lp,-,J⟩:=negative_canonical_near_extremal ep c soft
  obtain ⟨R,K,er⟩:=(J.and self_mem_nhdsWithin).exists
  have eR:e<R:=er
  let a:=radialPoint e q L 0;let b:=radialPoint e q L 1
  have ra:R<a:=K.2.2 0 ⟨le_rfl,zero_le_one⟩
  have E:1<Real.exp L:=(Real.one_lt_exp_iff).mpr lp
  have ab:a<b:=by
    dsimp [a,b,radialPoint,scale];rw [mul_zero,mul_one,Real.exp_zero,mul_one]
    nlinarith [mul_pos (sq_pos_of_pos qp) (sub_pos.mpr E)]
  obtain ⟨ua,va,ub,vb⟩:=profile_endpoints qp.ne' lp.ne' e
  exact ⟨R,a,b,ep.trans eR,K.1,ra,ab,bump e q L,bumpSlope e q L,
    fun r hr=>bump_jet ((eR.trans ra).trans_le hr.1) q L,
    fun r hr=>(slope_continuous ((eR.trans ra).trans_le hr.1)).continuousWithinAt,
    ua,va,ub,vb,K.2.1⟩

theorem sharp_variational_threshold (lam : ℝ) :
    Hardy.AllShellsNonnegative lam ↔ 1/2≤lam :=by
  refine ⟨?_,Hardy.positive_all_shells⟩
  intro J
  by_contra! lt
  obtain ⟨R,a,b,p,t,h,k,u,v,d,c,u₀,-,u₁,-,neg⟩:=Throat.true_shell_counterexample lt
  exact (not_lt_of_ge (J R p t a b h k u v d c u₀ u₁)) neg

#print axioms Throat.true_shell_counterexample
#print axioms sharp_variational_threshold
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF
