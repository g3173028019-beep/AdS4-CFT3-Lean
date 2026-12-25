import AdS4CFT3.HydroElectricRNHomogeneousEFScalar
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinActual
/-!
# Complete homogeneous scalar normal-data classification

At k=0 in the regular scalar EF gauge, the true contracted
UU row enforces B'=0. The direct Maxwell displacement
Q=E'−aB is a conserved radial density and sQ=0. Integrating
the ZZ equation then gives A=2Bf+M u³+2Q u⁴, and the actual
VV−f VU identity enforces sM=0. Thus no independent scalar
normal field can survive a nonzero homogeneous frequency.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous.Scalar

lemma constant_on_closed_radial {F:ℝ→ℂ}
    (C:ContinuousOn F (Icc 0 1)) (D:∀u∈Ioo (0:ℝ) 1,HasDerivAt F 0 u):
    EqOn F (fun _=>F 0) (Icc 0 1):=by
  have M:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have T:∀u∈Ioo (0:ℝ) 1,F u=F (1/2):=by
    intro u U
    apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
      (convex_Ioo 0 1).isPreconnected _ _ U M
    · intro x X;exact (D x X).differentiableAt.differentiableWithinAt
    · intro x X;exact (D x X).deriv
  have L:Tendsto F (𝓝[>](0:ℝ)) (𝓝 (F (1/2))) :=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT M.1] with u U
    exact (T u ⟨U.1,U.2.trans M.2⟩).symm
  have h:F (1/2)=F 0:=tendsto_nhds_unique L (end_left C)
  intro u U
  rcases U.1.eq_or_lt with e|e
  · subst u;rfl
  rcases U.2.eq_or_lt with e'|e'
  · subst u
    apply tendsto_nhds_unique (end_right C)
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v V
    exact ((T v V).trans h).symm
  · exact (T u ⟨e,e'⟩).trans h

structure ActualScalarJets (F D DD:ℝ→ScalarFields):Prop where
  aC:ContinuousOn (fun u=>(F u).A) (Icc 0 1)
  bC:ContinuousOn (fun u=>(F u).B) (Icc 0 1)
  eC:ContinuousOn (fun u=>(F u).E) (Icc 0 1)
  aD:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>(F v).A) (D u).A u
  bD:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>(F v).B) (D u).B u
  eD:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>(F v).E) (D u).E u
  aDD:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>(D v).A) (DD u).A u
  bDD:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>(D v).B) (DD u).B u
  eDD:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>(D v).E) (DD u).E u

lemma scalar_actual_density_general (a f s:ℂ) (e d:ScalarFields) (i j:Fin 4):
    efDensityPert a f s 0 (pack e) (pack d) i j=efDensityMatrix (d.E-a*e.B) 0 0 i j:=by
  rw [ef_density_components]
  simp [pack,efDensVU,efDensVZ,efDensUZ]

theorem actual_scalar_radial_constraints {a:ℝ} {s:ℂ} {F D DD:ℝ→ScalarFields}
    (apos:0<a) (J:ActualScalarJets F D DD)
    (Ein:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,efEinsteinResidual (homogeneousBackground a u) s 0
      (pack (F u)) (pack (D u)) (pack (DD u)) i j=0)
    (Max:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,∃Q:ℂ,
      HasDerivAt (fun v=>efDensityPert (a:ℂ) (f a v:ℂ) s 0 (pack (F v)) (pack (D v)) 1 i) Q u∧
      s*efDensityPert (a:ℂ) (f a u:ℂ) s 0 (pack (F u)) (pack (D u)) 0 i+Q=0):
    ∃Q:ℂ,s*Q=0 ∧
      EqOn (fun u=>(F u).B) (fun _=>(F 0).B) (Icc 0 1) ∧
      (∀u∈Ioo (0:ℝ) 1,(D u).B=0∧(D u).E=(a:ℂ)*(F 0).B+Q)∧
      EqOn (fun u=>(F u).E) (fun u=>(F 0).E+((a:ℂ)*(F 0).B+Q)*(u:ℂ)) (Icc 0 1):=by
  have B0:∀u∈Ioo (0:ℝ) 1,(D u).B=0:=by
    intro u U
    have H:=Ein u U 1 1
    rw [efEinstein_uu_direct _ _ _ _ _ _ (ofReal_ne_zero.mpr apos.ne') (ofReal_ne_zero.mpr U.1.ne')] at H
    have E:(2:ℂ)*(D u).B/(u:ℂ)=0:=by simpa [efEinsteinUU,pack,homogeneousBackground] using H
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp E).resolve_right (ofReal_ne_zero.mpr U.1.ne'))).resolve_left (by norm_num)
  have Bconst:=constant_on_closed_radial J.bC (fun u U=>(J.bD u U).congr_deriv (B0 u U))
  let dens:=fun u=>(D u).E-(a:ℂ)*(F u).B
  have M:∀u∈Ioo (0:ℝ) 1,HasDerivAt dens 0 u:=by
    intro u U
    obtain ⟨q,T,E⟩:=Max u U 0
    rw [scalar_actual_density_general] at E
    simp [efDensityMatrix] at E
    have T0:HasDerivAt (fun v=> -dens v) 0 u:=by
      rw [E] at T
      convert T using 1
      funext v
      rw [scalar_actual_density_general]
      simp [dens,efDensityMatrix]
    have H:=T0.neg
    have E0:(- (fun v=> -dens v))=dens:=by funext v;simp
    rw [E0,neg_zero] at H
    exact H
  let m:ℝ:=1/2
  have m0:m∈Ioo (0:ℝ) 1:=by norm_num [m]
  let Q:=dens m
  have H:∀u∈Ioo (0:ℝ) 1,dens u=Q:=by
    intro u U
    apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
      (convex_Ioo 0 1).isPreconnected _ _ U m0
    · intro v V;exact (M v V).differentiableAt.differentiableWithinAt
    · intro v V;exact (M v V).deriv
  have sQ:s*Q=0:=by
    obtain ⟨q,T,E⟩:=Max m m0 1
    have Z:HasDerivAt (fun v=>efDensityPert (a:ℂ) (f a v:ℂ) s 0 (pack (F v)) (pack (D v)) 1 1) 0 m:=by
      apply (hasDerivAt_const m (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [] with v
      rw [scalar_actual_density_general]
      simp [efDensityMatrix]
    rw [T.unique Z,add_zero,scalar_actual_density_general] at E
    simpa [efDensityMatrix,Q,dens] using E
  have G:∀u∈Ioo (0:ℝ) 1,(D u).E=(a:ℂ)*(F 0).B+Q:=by
    intro u U
    have E:=H u U
    change (D u).E-(a:ℂ)*(F u).B=Q at E
    have E0:(F u).B=(F 0).B:=Bconst ⟨U.1.le,U.2.le⟩
    rw [E0] at E
    linear_combination (norm:=ring) E
  let V:=fun u=>(F u).E-((a:ℂ)*(F 0).B+Q)*(u:ℂ)
  have VC:ContinuousOn V (Icc 0 1):=J.eC.sub (Complex.continuous_ofReal.continuousOn.const_mul _)
  have VD:∀u∈Ioo (0:ℝ) 1,HasDerivAt V 0 u:=by
    intro u U
    have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
    apply ((J.eD u U).fun_sub (x.const_mul ((a:ℂ)*(F 0).B+Q))).congr_deriv
    rw [G u U];ring
  refine ⟨Q,sQ,Bconst,fun u U=>⟨B0 u U,G u U⟩,?_⟩
  intro u U
  have E:=constant_on_closed_radial VC VD U
  change V u=V 0 at E
  unfold V at E
  norm_num at E
  linear_combination (norm:=ring) E

theorem actual_homogeneous_scalar_classification {a:ℝ} {s:ℂ} {F D DD:ℝ→ScalarFields}
    (apos:0<a) (J:ActualScalarJets F D DD)
    (Ein:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,efEinsteinResidual (homogeneousBackground a u) s 0
      (pack (F u)) (pack (D u)) (pack (DD u)) i j=0)
    (Max:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,∃Q:ℂ,
      HasDerivAt (fun v=>efDensityPert (a:ℂ) (f a v:ℂ) s 0 (pack (F v)) (pack (D v)) 1 i) Q u∧
      s*efDensityPert (a:ℂ) (f a u:ℂ) s 0 (pack (F u)) (pack (D u)) 0 i+Q=0):
    ∃M Q:ℂ,s*M=0∧s*Q=0∧
      EqOn F (scalarField a (F 0).B M Q (F 0).E) (Icc 0 1):=by
  obtain ⟨Q,sQ,BC,BD,EC⟩:=actual_scalar_radial_constraints apos J Ein Max
  let B:ℂ:=(F 0).B
  let R:=fun u=>(F u).A-2*B*(f a u:ℂ)-2*Q*(u:ℂ)^4
  have R0:∀u∈Ioo (0:ℝ) 1,HasDerivAt R ((D u).A-2*B*(fp a u:ℂ)-8*Q*(u:ℂ)^3) u:=by
    intro u U
    have x:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
    apply (((J.aD u U).fun_sub ((fp_is_deriv a u).ofReal_comp.const_mul (2*B))).fun_sub
      ((x.fun_pow 4).const_mul (2*Q))).congr_deriv
    norm_num
    ring
  have radial:∀u∈Ioo (0:ℝ) 1,3*R u-(u:ℂ)*((D u).A-2*B*(fp a u:ℂ)-8*Q*(u:ℂ)^3)=0:=by
    intro u U
    have E:=Ein u U 2 2
    rw [efEinstein_zz_direct _ _ _ _ _ _ (ofReal_ne_zero.mpr apos.ne') (ofReal_ne_zero.mpr U.1.ne')] at E
    have V:=homogeneous_background_fp a u
    unfold efEinsteinZZ pack at E
    dsimp only at E
    have Bc:(F u).B=(F 0).B:=BC ⟨U.1.le,U.2.le⟩
    rw [V,Bc,(BD u U).1,(BD u U).2] at E
    simp [homogeneousBackground] at E
    have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
    unfold R B
    field_simp [u0] at E
    linear_combination (norm:=ring) E
  let M:=R (1/2)/((1/2:ℝ):ℂ)^3
  have MC:∀u∈Ioo (0:ℝ) 1,R u/(u:ℂ)^3=M:=by
    have W:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>R v/(v:ℂ)^3) 0 u:=by
      intro u U
      have x:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
      have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
      apply ((R0 u U).fun_div (x.fun_pow 3) (pow_ne_zero 3 u0)).congr_deriv
      have E:=radial u U
      norm_num
      field_simp [u0,U.1.ne']
      left
      linear_combination (norm:=ring) -(u:ℂ)^2*E
    intro u U
    apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
      (convex_Ioo 0 1).isPreconnected _ _ U (by norm_num)
    · intro v V;exact (W v V).differentiableAt.differentiableWithinAt
    · intro v V;exact (W v V).deriv
  have AC:∀u∈Ioo (0:ℝ) 1,(F u).A=metricValue a B M Q u:=by
    intro u U
    have E: R u=M*(u:ℂ)^3:=(div_eq_iff (pow_ne_zero 3 (ofReal_ne_zero.mpr U.1.ne'))).mp (MC u U)
    unfold R metricValue at *
    linear_combination (norm:=ring) E
  have sM:s*M=0:=by
    let u:ℝ:=1/2
    have U:u∈Ioo (0:ℝ) 1:=by norm_num [u]
    have A:=Ein u U 0 0
    have Evu:=Ein u U 0 1
    rw [efEinstein_vv_direct _ _ _ _ _ _ (ofReal_ne_zero.mpr apos.ne') (ofReal_ne_zero.mpr U.1.ne')] at A
    rw [efEinstein_vu_direct _ _ _ _ _ _ (ofReal_ne_zero.mpr apos.ne') (ofReal_ne_zero.mpr U.1.ne')] at Evu
    have W:=efEinsteinVV_diff (homogeneousBackground a u) s 0 (pack (F u)) (pack (D u)) (pack (DD u))
      (ofReal_ne_zero.mpr U.1.ne') (homogeneous_background_RN a u)
    rw [A,Evu,mul_zero,sub_zero] at W
    have Bc:(F u).B=(F 0).B:=BC ⟨U.1.le,U.2.le⟩
    dsimp only [pack,homogeneousBackground] at W
    rw [AC u U,Bc] at W
    norm_num [metricValue,B,u] at W
    linear_combination (norm:=ring) -4*W-sQ
  have A0:EqOn (fun u=>(F u).A) (metricValue a B M Q) (Icc 0 1):=by
    have K:ContinuousOn (metricValue a B M Q) (Icc 0 1):=
      fun u _=>(scalar_metric_deriv a B M Q (F 0).E u).continuousAt.continuousWithinAt
    intro u U
    rcases U.1.eq_or_lt with h|h
    · subst u
      apply tendsto_nhds_unique (end_left J.aC)
      apply (end_left K).congr'
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with v V
      exact (AC v V).symm
    rcases U.2.eq_or_lt with h'|h'
    · subst u
      apply tendsto_nhds_unique (end_right J.aC)
      apply (end_right K).congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v V
      exact (AC v V).symm
    · exact AC u ⟨h,h'⟩
  refine ⟨M,Q,sM,sQ,?_⟩
  intro u U
  cases H:F u with
  | mk A B' E =>
    have h1:=A0 U
    have h2:=BC U
    have h3:=EC U
    dsimp only at h1 h2 h3
    rw [H] at h1 h2 h3
    dsimp [scalarField,B] at *
    rw [h1,h2,h3]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous.Scalar
