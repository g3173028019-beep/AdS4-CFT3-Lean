import AdS4CFT3.HydroElectricRNFiniteKExtremalHomogeneousStaticVector
/-!
# Classification of arbitrary strong static homogeneous vectors

At k=s=0 the actual radial Einstein derivative fixes
B'/u²−4L=4C. The true Maxwell density derivative then
makes L+C the homogeneous static optical master, so its
unique genuine unit-source branch forces the explicit
polynomial family. Thus the static momentum constant is
the only extra normal direction at fixed laboratory
sources in this regular homogeneous vector gauge.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat HomogeneousStatic

def homogeneousOddProfile (B L:ℝ→ℂ) (u:ℝ):AxialEFComponents:=⟨B u,0,L u⟩

structure StaticVectorJets (B BD BDD L LD LDD:ℝ→ℂ):Prop where
  bC:ContinuousOn B (Icc 0 1)
  bdC:ContinuousOn BD (Icc 0 1)
  lC:ContinuousOn L (Icc 0 1)
  ldC:ContinuousOn LD (Icc 0 1)
  bD:∀u∈Ioo (0:ℝ) 1,HasDerivAt B (BD u) u
  bdD:∀u∈Ioo (0:ℝ) 1,HasDerivAt BD (BDD u) u
  lD:∀u∈Ioo (0:ℝ) 1,HasDerivAt L (LD u) u
  ldD:∀u∈Ioo (0:ℝ) 1,HasDerivAt LD (LDD u) u

lemma static_vector_momentum_first_integral {B BD BDD L LD LDD:ℝ→ℂ}
    (J:StaticVectorJets B BD BDD L LD LDD)
    (Ein:∀u∈Ioo (0:ℝ) 1,axialOddEinstein (axialEFBackground 0 0 u) 0 0
      (homogeneousOddProfile B L u) (homogeneousOddProfile BD LD u) (homogeneousOddProfile BDD LDD u) 1 3=0):
    ∃C:ℂ,∀u∈Ioo (0:ℝ) 1,BD u=4*(u:ℂ)^2*(L u+C):=by
  let F:=fun u=>BD u/(4*(u:ℂ)^2)-L u
  have D:∀u∈Ioo (0:ℝ) 1,HasDerivAt F 0 u:=by
    intro u U
    let b:=axialEFBackground 0 0 u
    have a0:b.a≠0:=by change (3:ℂ)≠0;norm_num
    have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
    have x0:b.x≠0:=u0
    obtain ⟨_,_,_,_,BG⟩:=axial_EF_background_identity 0 0 U.1.ne'
    have H:=Ein u U
    rw [axial_einstein_uy_direct _ _ _ _ _ _ a0 x0,axial_einstein_uy_constraint _ _ _ _ _ _ BG] at H
    dsimp [homogeneousOddProfile,axialEFBackground] at H
    have Q:2*LD u*(u:ℂ)^2-BDD u/2+BD u/(u:ℂ)=0:=by
      simpa using H
    have x:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
    have n:4*(u:ℂ)^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 2 u0)
    apply (((J.bdD u U).fun_div ((x.fun_pow 2).const_mul 4) n).fun_sub (J.lD u U)).congr_deriv
    norm_num
    field_simp [u0] at Q ⊢
    linear_combination (norm:=ring) -Q
  let m:ℝ:=1/2
  have m0:m∈Ioo (0:ℝ) 1:=by norm_num [m]
  let C:=F m
  have E:∀u∈Ioo (0:ℝ) 1,F u=C:=by
    intro u U
    apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
      (convex_Ioo 0 1).isPreconnected _ _ U m0
    · intro v V;exact (D v V).differentiableAt.differentiableWithinAt
    · intro v V;exact (D v V).deriv
  refine ⟨C,?_⟩
  intro u U
  have H:=E u U
  change BD u/(4*(u:ℂ)^2)-L u=C at H
  have n:4*(u:ℂ)^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 2 (ofReal_ne_zero.mpr U.1.ne'))
  field_simp [ofReal_ne_zero.mpr U.1.ne'] at H
  linear_combination (norm:=ring) H

lemma static_vector_shifted_optical {B BD BDD L LD LDD:ℝ→ℂ}
    (J:StaticVectorJets B BD BDD L LD LDD) (C:ℂ)
    (Ceq:∀u∈Ioo (0:ℝ) 1,BD u=4*(u:ℂ)^2*(L u+C))
    (Max:∀u∈Ioo (0:ℝ) 1,
      HasDerivAt (fun v=>axialOddDensity 3 (f 3 v:ℂ) 0 0
        (homogeneousOddProfile B L v) (homogeneousOddProfile BD LD v) 1 3) 0 u):
    RegularEF 3 0 0 0 (fun u=>L u+C) LD:=by
  refine ⟨J.lC.add continuousOn_const,J.ldC,?_⟩
  intro u U
  have M:=Max u U
  have E:HasDerivAt (fun v=>(f 3 v:ℂ)*LD v-3*B v) 0 u:=by
    apply M.congr_of_eventuallyEq
    filter_upwards [] with v
    rw [axial_odd_density_components]
    simp [axialOddDensityMatrix,homogeneousOddProfile]
  have D:=(((fp_is_deriv 3 u).ofReal_comp).fun_mul (J.ldD u U)).fun_sub ((J.bD u U).const_mul 3)
  have R:=E.unique D
  rw [Ceq u U] at R
  refine ⟨LDD u,(J.lD u U).add_const C,J.ldD u U,?_⟩
  unfold V
  norm_num
  linear_combination (norm:=ring) -R

lemma static_vector_closed_eq_of_derivative {B X D:ℝ→ℂ}
    (BC:ContinuousOn B (Icc 0 1)) (XC:ContinuousOn X (Icc 0 1))
    (B0:B 0=X 0) (BD:∀u∈Ioo (0:ℝ) 1,HasDerivAt B (D u) u)
    (XD:∀u∈Ioo (0:ℝ) 1,HasDerivAt X (D u) u):
    EqOn B X (Icc 0 1):=by
  let F:=fun u=>B u-X u
  have C:ContinuousOn F (Icc 0 1):=BC.sub XC
  have D:∀u∈Ioo (0:ℝ) 1,HasDerivAt F 0 u:=by
    intro u U;apply ((BD u U).fun_sub (XD u U)).congr_deriv;ring
  have M:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have E:∀u∈Ioo (0:ℝ) 1,F u=F (1/2):=by
    intro u U
    apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
      (convex_Ioo 0 1).isPreconnected _ _ U M
    · intro v V;exact (D v V).differentiableAt.differentiableWithinAt
    · intro v V;exact (D v V).deriv
  have L:Tendsto F (𝓝[>](0:ℝ)) (𝓝 (F (1/2))) :=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT M.1] with u U
    exact (E u ⟨U.1,U.2.trans M.2⟩).symm
  have h:F (1/2)=0:=by rw [tendsto_nhds_unique L (end_left C)];exact sub_eq_zero.mpr B0
  intro u U
  rcases U.1.eq_or_lt with e|e
  · subst u;exact B0
  rcases U.2.eq_or_lt with e'|e'
  · subst u
    apply sub_eq_zero.mp
    apply tendsto_nhds_unique (end_right C)
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v V
    exact ((E v V).trans h).symm
  · exact sub_eq_zero.mp ((E u ⟨e,e'⟩).trans h)

theorem actual_static_homogeneous_vector_classification {B BD BDD L LD LDD:ℝ→ℂ}
    (J:StaticVectorJets B BD BDD L LD LDD)
    (Ein:∀u∈Ioo (0:ℝ) 1,axialOddEinstein (axialEFBackground 0 0 u) 0 0
      (homogeneousOddProfile B L u) (homogeneousOddProfile BD LD u) (homogeneousOddProfile BDD LDD u) 1 3=0)
    (Max:∀u∈Ioo (0:ℝ) 1,
      HasDerivAt (fun v=>axialOddDensity 3 (f 3 v:ℂ) 0 0
        (homogeneousOddProfile B L v) (homogeneousOddProfile BD LD v) 1 3) 0 u):
    ∃C:ℂ,EqOn L (HomogeneousStatic.gauge 3 (L 0) C) (Icc 0 1)∧
      EqOn B (metric 3 (B 0) (L 0) C) (Icc 0 1)∧
      (∀u∈Ioo (0:ℝ) 1,BD u=4*(u:ℂ)^2*(L u+C)):=by
  obtain ⟨C,H⟩:=static_vector_momentum_first_integral J Ein
  have A:=static_vector_shifted_optical J C H Max
  have E:=actual_extremal_static_optical_closed_form A (rfl : L 0+C=L 0+C)
  have L0:EqOn L (HomogeneousStatic.gauge 3 (L 0) C) (Icc 0 1):=by
    intro u U
    have F:=E.1 U
    unfold HomogeneousStatic.gauge
    linear_combination (norm:=ring) F
  let X:=metric 3 (B 0) (L 0) C
  have XC:ContinuousOn X (Icc 0 1):=fun u _=>(metric_deriv 3 (B 0) (L 0) C u).continuousAt.continuousWithinAt
  have X0:B 0=X 0:=(boundary_sources 3 (B 0) (L 0) C).2.symm
  have D:∀u∈Ioo (0:ℝ) 1,HasDerivAt X (BD u) u:=by
    intro u U
    apply (metric_deriv 3 (B 0) (L 0) C u).congr_deriv
    rw [H u U,L0 ⟨U.1.le,U.2.le⟩]
    unfold metricD HomogeneousStatic.gauge
    ring
  exact ⟨C,L0,static_vector_closed_eq_of_derivative J.bC XC X0 J.bD D,H⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
