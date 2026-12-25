import AdS4CFT3.ThermalQuotientEinsteinResidual

/-! Exact, finite-amplitude radial Einstein constraints for a prescribed
BF scalar profile. The lapse is normalized at the conformal boundary, the
mass is fixed by a regular horizon, and the mass integrating factor uses
the same solved lapse. The remaining scalar equation is a separate task. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qSeedNorm (v:ℝ→ℝ)(u:ℝ):ℝ:=u*(deriv v u)^2
structure QGravitySeed (v:ℝ→ℝ):Prop where
  trace:ContinuousOn v (Icc 0 1)
  regular:ContinuousOn (deriv v) (Ioc 0 1)
  finite:IntervalIntegrable (qSeedNorm v) volume 0 1
def qSolvedLapse (γ:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=2*γ*∫x in (0:ℝ)..u,qSeedNorm v x
def qSeedLoad (g:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=qP u*(deriv v u)^2-(9/16)*u^(-(5/2):ℝ)*(v u)^2+g/8*u^(-(5/2):ℝ)*(v u)^4
def qSeedWeight (g γ:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=Real.exp (-(qSolvedLapse γ v u))*qSeedLoad g v u
def qSeedTail (g γ:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=∫x in u..1,qSeedWeight g γ v x
def qSolvedMass (g γ:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=γ*Real.exp (qSolvedLapse γ v u)*qSeedTail g γ v u
lemma qSeedNorm_cont {v:ℝ→ℝ}(V:QGravitySeed v):ContinuousOn (qSeedNorm v) (Ioc 0 1):=continuousOn_id.mul (V.regular.pow 2)
lemma qSolvedLapse_cont {v:ℝ→ℝ}(V:QGravitySeed v)(γ:ℝ):ContinuousOn (qSolvedLapse γ v) (Icc 0 1):=by
  have I:ContinuousOn (fun u=>∫s in (0:ℝ)..u,qSeedNorm v s) (Icc 0 1):=by simpa only[uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' V.finite (left_mem_uIcc (a:=(0:ℝ)) (b:=1))
  exact (continuousOn_const (c:=2*γ)).mul I
lemma qSolvedLapse_jet {v:ℝ→ℝ}(V:QGravitySeed v)(γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (qSolvedLapse γ v) (2*γ*qSeedNorm v u) u:=by
  have C:ContinuousOn (qSeedNorm v) (Ioo 0 1):=(qSeedNorm_cont V).mono Ioo_subset_Ioc_self
  apply HasDerivAt.const_mul;apply intervalIntegral.integral_hasDerivAt_right _ _ (C.continuousAt (isOpen_Ioo.mem_nhds U))
  · apply V.finite.mono_set;rw[uIcc_of_le U.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right U.2.le
  · exact ⟨Ioo 0 1,isOpen_Ioo.mem_nhds U,C.aestronglyMeasurable measurableSet_Ioo⟩
lemma qSeedWeight_cont {v:ℝ→ℝ}(V:QGravitySeed v)(g γ:ℝ):ContinuousOn (qSeedWeight g γ v) (Ioc 0 1):=by
  have C:=V.trace.mono Ioc_subset_Icc_self
  have P:ContinuousOn qP (Ioc 0 1):=fun u U=>(qP_jet U.1).continuousAt.continuousWithinAt
  have R:ContinuousOn (fun u:ℝ=>u^(-(5/2):ℝ)) (Ioc 0 1):=fun u U=>(Real.continuousAt_rpow_const u _ (Or.inl U.1.ne')).continuousWithinAt
  exact (Real.continuous_exp.comp_continuousOn ((qSolvedLapse_cont V γ).mono Ioc_subset_Icc_self).neg).mul (((P.mul (V.regular.pow 2)).sub ((continuousOn_const.mul R).mul (C.pow 2))).add ((continuousOn_const.mul R).mul (C.pow 4)))
lemma qSeedTail_jet {v:ℝ→ℝ}(V:QGravitySeed v)(g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (qSeedTail g γ v) (-qSeedWeight g γ v u) u:=by
  have C:=qSeedWeight_cont V g γ;have C':=C.mono Ioo_subset_Ioc_self
  apply intervalIntegral.integral_hasDerivAt_left _ _ (C'.continuousAt (isOpen_Ioo.mem_nhds U))
  · exact (C.mono (show Icc u 1⊆Ioc 0 1 from fun x X=>⟨U.1.trans_le X.1,X.2⟩)).intervalIntegrable_of_Icc U.2.le
  · exact ⟨Ioo 0 1,isOpen_Ioo.mem_nhds U,C'.aestronglyMeasurable measurableSet_Ioo⟩
theorem qSolvedMass_jet {v:ℝ→ℝ}(V:QGravitySeed v)(g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (qSolvedMass g γ v) ((2*γ*qSeedNorm v u)*qSolvedMass g γ v u-γ*qSeedLoad g v u) u:=by
  apply ((((qSolvedLapse_jet V γ U).exp).const_mul γ).fun_mul (qSeedTail_jet V g γ U)).congr_deriv
  unfold qSolvedMass qSeedWeight;rw[Real.exp_neg];field_simp[Real.exp_ne_zero _] <;> ring
theorem exact_radial_constraints {v:ℝ→ℝ}(V:QGravitySeed v)(g γ:ℝ):
    qSolvedLapse γ v 0=0 ∧ qSolvedMass g γ v 1=0 ∧ ∀u∈Ioo (0:ℝ) 1,
    qMassConstraint g γ (qSolvedMass g γ v) v u=0 ∧ qLapseConstraint γ (qSolvedLapse γ v) v u=0:=by
  refine ⟨by simp[qSolvedLapse],by simp[qSolvedMass,qSeedTail],?_⟩;intro u U
  constructor
  · rw[qMassConstraint,(qSolvedMass_jet V g γ U).deriv];unfold qSeedLoad qSeedNorm;ring
  · rw[qLapseConstraint,(qSolvedLapse_jet V γ U).deriv];unfold qSeedNorm;ring
lemma qSeed_static:QGravitySeed qStatic:=⟨qStatic_cont,fun u U=>(qStatic_diff2 U.1).continuousAt.continuousWithinAt,qNorm_integrable⟩
lemma qSeed_scale {v:ℝ→ℝ}(V:QGravitySeed v)(a:ℝ):QGravitySeed (fun u=>a*v u):=by
  refine ⟨continuousOn_const.mul V.trace,?_,?_⟩
  · rw[deriv_const_mul_field'];exact continuousOn_const.mul V.regular
  · have E:qSeedNorm (fun u=>a*v u)=fun u=>a^2*qSeedNorm v u:=by funext u;rw[qSeedNorm,qSeedNorm,deriv_const_mul_field];ring
    rw[E];exact V.finite.const_mul _
#print axioms exact_radial_constraints
end
end AdS4CFT3.Scalar.Thermal
