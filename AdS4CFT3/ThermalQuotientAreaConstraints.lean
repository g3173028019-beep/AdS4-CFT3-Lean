import AdS4CFT3.ThermalQuotientCigarHorizon
import AdS4CFT3.ThermalQuotientRadiusKG

/-! The radial Einstein constraints in variable-horizon gauge, solved as
a single integral for the redshifted blackening cone. Physical mass is
M_vac(R)+R³m, and the boundary lapse is unity. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qAreaA (t u:ℝ):ℝ:=qCigarA u+t*(u^(-(1/2):ℝ)-1)
def qAreaP (t u:ℝ):ℝ:=qP u+t*qShapeWeight u
def qAreaDensity (g γ t:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=Real.exp (-(qSolvedLapse γ v u))*u^(-(5/2):ℝ)*((3-u+t*u)/2-γ*qPotential g (v u))
def qAreaTail (g γ t:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=∫x in u..1,qAreaDensity g γ t v x
def qAreaMass (g γ t:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=(qAreaA t u-Real.exp (qSolvedLapse γ v u)*qAreaTail g γ t v u)/2
def qAreaLoad (g t:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=qAreaP t u*(deriv v u)^2+(1/2)*u^(-(5/2):ℝ)*qPotential g (v u)
lemma qAreaA_flux (t:ℝ){u:ℝ}(U:0<u):u*qAreaA t u=qAreaP t u:=by
  have F:u*u^(-(1/2):ℝ)=sqrt u:=by rw[Real.rpow_neg U.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.mpr U).ne'];nlinarith[Real.sq_sqrt U.le]
  unfold qAreaA qAreaP qShapeWeight;linear_combination qCigarA_flux U+t*F
lemma qAreaA_jet (t:ℝ){u:ℝ}(U:0<u):HasDerivAt (qAreaA t) (-((3-u+t*u)/2)*u^(-(5/2):ℝ)) u:=by
  apply ((qCigarA_jet U).add (((Real.hasDerivAt_rpow_const (x:=u) (p:=(-(1/2):ℝ)) (Or.inl U.ne')).sub_const 1).const_mul t)).congr_deriv
  have F:u^(-(1/2)-1:ℝ)=u^(-(5/2):ℝ)*u:=by rw[←Real.rpow_add_one U.ne'];norm_num
  rw[F];ring
lemma qAreaDensity_cont (g γ t:ℝ){v:ℝ→ℝ}(V:QGravitySeed v):ContinuousOn (qAreaDensity g γ t v) (Ioc 0 1):=by
  have E:=Real.continuous_exp.comp_continuousOn ((qSolvedLapse_cont V γ).mono Ioc_subset_Icc_self).neg
  have R:ContinuousOn (fun x:ℝ=>x^(-(5/2):ℝ)) (Ioc 0 1):=fun x X=>(Real.continuousAt_rpow_const _ _ (Or.inl X.1.ne')).continuousWithinAt
  have Q:=V.trace.mono Ioc_subset_Icc_self
  exact (E.mul R).mul ((((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul continuousOn_id)).div_const _).sub (continuousOn_const.mul ((continuousOn_const.mul (Q.pow 2)).add (continuousOn_const.mul (Q.pow 4)))))
lemma qAreaTail_jet (g γ t:ℝ){v:ℝ→ℝ}(V:QGravitySeed v){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (qAreaTail g γ t v) (-qAreaDensity g γ t v u) u:=by
  have C:=qAreaDensity_cont g γ t V;have D:=C.mono Ioo_subset_Ioc_self
  apply intervalIntegral.integral_hasDerivAt_left _ _ (D.continuousAt (isOpen_Ioo.mem_nhds U))
  · exact (C.mono (show Icc u 1⊆Ioc (0:ℝ) 1 from fun _ X=>⟨U.1.trans_le X.1,X.2⟩)).intervalIntegrable_of_Icc U.2.le
  · exact ⟨Ioo 0 1,isOpen_Ioo.mem_nhds U,D.aestronglyMeasurable measurableSet_Ioo⟩
theorem qAreaMass_jet (g γ t:ℝ){v:ℝ→ℝ}(V:QGravitySeed v){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (qAreaMass g γ t v) (2*γ*qSeedNorm v u*qAreaMass g γ t v u-γ*qAreaLoad g t v u) u:=by
  apply (((qAreaA_jet t U.1).sub ((qSolvedLapse_jet V γ U).exp.fun_mul (qAreaTail_jet g γ t V U))).div_const 2).congr_deriv
  unfold qAreaMass qAreaDensity qAreaLoad qSeedNorm;rw[Real.exp_neg]
  rw[←qAreaA_flux t U.1];field_simp[Real.exp_ne_zero _] <;> ring
lemma qAreaMass_horizon (g γ t:ℝ)(v:ℝ→ℝ):qAreaMass g γ t v 1=0:=by simp[qAreaMass,qAreaA,qCigarA,qAreaTail]
lemma qAreaBlack_metric (g γ:ℝ){R u:ℝ}(A:0<R)(U:0<u)(v:ℝ→ℝ):
    qBlack (R/sqrt u) (qVacMass R+R^3*qAreaMass g γ (qShapeShift R) v u)=
      R^2*sqrt u*Real.exp (qSolvedLapse γ v u)*qAreaTail g γ (qShapeShift R) v u:=by
  let m:=qAreaMass g γ (qShapeShift R) v u
  have H:=Real.sqrt_pos.mpr U
  have V:qBlack (R/sqrt u) (qVacMass R+R^3*m)=qBlack (R/sqrt u) (qVacMass R)-2*R^2*sqrt u*m:=by unfold qBlack;field_simp[A.ne',H.ne'] <;> ring
  have B:=qSchwarzschild_weight A U;change sqrt u*qBlack (R/sqrt u) (qVacMass R)/R^2=qAreaP (qShapeShift R) u at B
  rw[←qAreaA_flux _ U] at B
  have C:qBlack (R/sqrt u) (qVacMass R)=R^2*sqrt u*qAreaA (qShapeShift R) u:=by
    apply mul_left_cancel₀ H.ne';rw[show sqrt u*(R^2*sqrt u*qAreaA (qShapeShift R) u)=R^2*(sqrt u)^2*qAreaA (qShapeShift R) u by ring,Real.sq_sqrt U.le]
    linear_combination (norm:=ring_nf) (div_eq_iff (pow_ne_zero 2 A.ne')).mp B
  rw[V,C];unfold m qAreaMass;ring
#print axioms qAreaMass_jet
#print axioms qAreaBlack_metric
end
end AdS4CFT3.Scalar.Thermal
