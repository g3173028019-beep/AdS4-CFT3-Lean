import AdS4CFT3.HydroElectricRNFiniteKPolarScaledOriginalEquations
import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureGaugeUV
import Mathlib.Analysis.Calculus.MeanValue
/-!
# Completeness of the six-component quadrature reconstruction

Fix the actual coupled invariant solution and all six
AdS metric and gauge sources. Any other radial-gauge
component solution of the same ten original equations
with continuous boundary values must coincide with the
explicit quadratures. The argument uses the exact
integrating factors successively, not a separate
assumption of uniqueness for a coordinate-singular
six-component endpoint problem.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure Components where
  S : ℝ→ℂ
  Y : ℝ→ℂ
  T : ℝ→ℂ
  X : ℝ→ℂ
  t : ℝ→ℂ
  l : ℝ→ℂ

def candidateProfile (A:Input) (c:Components):Profile:=
  ⟨A.a,A.q,A.w,fun x=>(A.f x:ℂ),fun x=>(A.H x:ℂ),c.S,c.Y,c.T,c.X,c.t,c.l,
    A.Φ,A.Φd,A.V,A.Vd⟩

structure CandidateOK (A:Input) (z:FreeData) (c:Components):Prop where
  actual : FullScaledComponentSolution (candidateProfile A c) (Ioo (0:ℝ) 1)
  SC : ContinuousOn c.S (Ico (0:ℝ) 1)
  YC : ContinuousOn c.Y (Ico (0:ℝ) 1)
  TC : ContinuousOn c.T (Ico (0:ℝ) 1)
  XC : ContinuousOn c.X (Ico (0:ℝ) 1)
  tC : ContinuousOn c.t (Ico (0:ℝ) 1)
  lC : ContinuousOn c.l (Ico (0:ℝ) 1)
  S0 : c.S 0=z.S
  Y0 : c.Y 0=z.Y
  X0 : c.X 0=z.X
  l0 : c.l 0=z.l

lemma CandidateOK.compatible {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c) {u:ℝ} (U:u∈Ioo 0 1):
    (candidateProfile A c).C u=0 ∧ (candidateProfile A c).D u=0:=by
  have R:=J.actual.allOriginalRows u U
  exact (remaining_einstein_iff _ (O.nonzero U) _).mp R.2.2.2.2.2

/-- A continuous relative primitive with zero derivative on
the complete open exterior is fixed by its UV value. -/
lemma boundary_relative_primitive {F G:ℝ→ℂ}
    (CF:ContinuousOn F (Ico 0 1)) (CG:ContinuousOn G (Ico 0 1)) (H0:F 0=G 0)
    (E:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>F x-G x) 0 u):
    EqOn F G (Ico 0 1):=by
  let H:=fun x=>F x-G x
  have C:ContinuousOn H (Ico 0 1):=CF.sub CG
  have H0':H 0=0:=sub_eq_zero.2 H0
  intro u U
  by_cases e:u=0
  · simpa [e] using H0
  have V:u∈Ioo 0 1:=⟨lt_of_le_of_ne U.1 (Ne.symm e),U.2⟩
  have HH:∀x∈Ioo (0:ℝ) 1,H x=H u:=by
    intro x X
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
      (fun r R=>(E r R).differentiableAt.differentiableWithinAt)
      (fun r R=>(E r R).deriv) X V
  have HT:Tendsto H (𝓝[>](0:ℝ)) (𝓝 (H u)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsGT_in_Ioo] with x X
    exact (HH x X).symm
  have h:H 0=H u:=tendsto_nhds_unique (endLeft_Ico C) HT
  exact sub_eq_zero.1 (h.symm.trans H0')

def candidateU (A:Input) (c:Components) (u:ℝ):ℂ:=c.Y u-(u:ℂ)*A.Φ u
def candidateΞ (A:Input) (c:Components) (u:ℝ):ℂ:=
  (c.X u+A.w/(2*(A.q:ℂ))*c.S u)/(A.f u:ℂ)

lemma candidateU_cont {A:Input} {z:FreeData} {c:Components} (O:InputOK A) (J:CandidateOK A z c):
    ContinuousOn (candidateU A c) (Ico 0 1):=
  J.YC.sub (Complex.continuous_ofReal.continuousOn.mul O.ΦC)

lemma CandidateOK.uDeriv {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (candidateU A c) ((A.b u).fp/(2*(A.f u:ℂ))*candidateU A c u+uSource A u) u:=by
  have D:=J.actual.jet u U
  apply (D.Yd.sub ((clockD u).mul (O.φd u U))).congr_deriv
  change (first (A.b u) ((candidateProfile A c).p u)).Y-(1*A.Φ u+(u:ℂ)*A.Φd u)=_
  rw [compatible_y_slope (A.b u) (O.nonzero U) _ (J.compatible O U).1]
  unfold candidateU uSource Input.b Background.K Input.K candidateProfile Profile.p
  push_cast
  ring

theorem candidateU_eq {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c):EqOn (candidateU A c) (quadU A z) (Ico 0 1):=by
  let G:=fun x=>candidateU A c x/rootF A x
  let H:=fun x=>quadU A z x/rootF A x
  have N:∀u∈Ico (0:ℝ) 1,rootF A u≠0:=fun u U=>O.rootPos U
  have C:ContinuousOn G (Ico 0 1):=(candidateU_cont O J).div O.rootC N
  have HC:ContinuousOn H (Ico 0 1):=(quadUC O z).div O.rootC N
  have b:G 0=H 0:=by simp [G,H,candidateU,quadU_zero O,J.Y0]
  have D:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>G x-H x) 0 u:=by
    intro u U
    have n:=N u ⟨U.1.le,U.2⟩
    have r:=O.rootSq ⟨U.1.le,U.2⟩
    have F:(A.f u:ℂ)≠0:=(O.nonzero U).f
    apply (((J.uDeriv O U).fun_div (O.rootD U) n).sub
      ((quadUD O z U).fun_div (O.rootD U) n)).congr_deriv
    rw [←r]
    field_simp [n]
    ring
  intro u U
  exact (div_left_inj₀ (N u U)).mp (boundary_relative_primitive C HC b D U)

theorem candidateY_eq {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c):EqOn c.Y (quadY A z) (Ico 0 1):=by
  intro u U
  have E:=candidateU_eq O J U
  unfold candidateU at E
  unfold quadY
  linear_combination E

theorem candidateS_eq {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c):EqOn c.S (quadS A z) (Ico 0 1):=by
  apply boundary_relative_primitive J.SC (quadSC O z)
  · rw [J.S0]
    exact (quadrature_free_boundary O z).1.symm
  · intro u U
    apply (((J.actual.jet u U).Sd).sub (quadSD O z U)).congr_deriv
    change (u:ℂ)*(A.H u:ℂ)/(A.f u:ℂ)*((u:ℂ)*A.Φ u-c.Y u)-quadSd A z u=0
    rw [candidateY_eq O J ⟨U.1.le,U.2⟩]
    unfold quadY quadSd
    ring

lemma candidateΞ_cont {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c):ContinuousOn (candidateΞ A c) (Ico 0 1):=
  (J.XC.add (J.SC.const_mul (A.w/(2*(A.q:ℂ))))).div O.complex_f_cont
    (fun u U=>ofReal_ne_zero.mpr (O.fPos u U).ne')

lemma CandidateOK.xiDeriv {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (candidateΞ A c) (quadΞd A z u) u:=by
  have D:=J.actual.jet u U
  have f0:(A.f u:ℂ)≠0:=(O.nonzero U).f
  have q0:(A.q:ℂ)≠0:=(O.nonzero U).q
  have E:((candidateProfile A c).d u).S=quadSd A z u:=by
    change (u:ℂ)*(A.H u:ℂ)/(A.f u:ℂ)*((u:ℂ)*A.Φ u-c.Y u)=_
    rw [candidateY_eq O J ⟨U.1.le,U.2⟩]
    unfold quadY quadSd
    ring
  apply (((D.Xd.add (D.Sd.const_mul (A.w/(2*(A.q:ℂ))))).fun_div (O.fpD U) f0)).congr_deriv
  change (((A.b u).fp/(A.f u:ℂ)*(c.X u+A.w/(2*(A.q:ℂ))*c.S u)-
    A.w/(A.q:ℂ)*((candidateProfile A c).d u).S+
    A.w/(2*(A.q:ℂ))*((candidateProfile A c).d u).S)*(A.f u:ℂ)-
    (c.X u+A.w/(2*(A.q:ℂ))*c.S u)*(A.b u).fp)/(A.f u:ℂ)^2=_
  rw [E]
  unfold quadΞd
  field_simp [f0,q0]
  ring

theorem candidateXi_eq {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c):EqOn (candidateΞ A c) (quadΞ A z) (Ico 0 1):=by
  apply boundary_relative_primitive (candidateΞ_cont O J) (quadΞC O z)
  · simp [candidateΞ,quadΞ,J.X0,J.S0,primitive_zero]
  · intro u U
    have h:HasDerivAt (fun x=>candidateΞ A c x-quadΞ A z x)
        (quadΞd A z u-quadΞd A z u) u:=(J.xiDeriv O U).sub (quadΞD O z U)
    exact h.congr_deriv (sub_self _)

theorem candidateX_eq {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c):EqOn c.X (quadX A z) (Ico 0 1):=by
  intro u U
  have E:=candidateXi_eq O J U
  have n:(A.f u:ℂ)≠0:=ofReal_ne_zero.mpr (O.fPos u U).ne'
  unfold candidateΞ at E
  rw [candidateS_eq O J U] at E
  unfold quadX
  field_simp [n] at E
  linear_combination E/2

theorem candidateL_eq {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c):EqOn c.l (quadL A z) (Ico 0 1):=by
  apply boundary_relative_primitive J.lC (quadLC O z)
  · rw [J.l0]
    exact (quadrature_free_boundary O z).2.2.2.symm
  · intro u U
    apply ((J.actual.jet u U).ld.sub (quadLD O z U)).congr_deriv
    change (A.w*A.V u+(A.a:ℂ)*A.w*(c.S u/2-c.Y u)+(A.a:ℂ)*(A.q:ℂ)*c.X u)/
      ((A.q:ℂ)*(A.f u:ℂ))-quadLd A z u=0
    rw [candidateS_eq O J ⟨U.1.le,U.2⟩,candidateY_eq O J ⟨U.1.le,U.2⟩,
      candidateX_eq O J ⟨U.1.le,U.2⟩]
    exact sub_self _

lemma candidateW_eq {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c) {u:ℝ} (U:u∈Ioo 0 1):
    ((candidateProfile A c).p u).W (A.b u)=quadW A z u:=by
  rw [(compatibleC_iff (A.b u) (O.nonzero U) _).mp (J.compatible O U).1,
    quadW_target O z U]
  unfold electricalTarget metricSumD
  change (A.b u).f/((A.b u).H*(A.b u).q)*
    ((A.b u).x*((A.b u).Hd*A.Φ u+(A.b u).H*A.Φd u)-
      (A.b u).K/2*((A.b u).x*(A.b u).H/(A.b u).f*((A.b u).x*A.Φ u-c.Y u))-
      (A.b u).H*A.Vd u/(A.b u).a+4*(A.b u).x*A.V u)=_
  rw [candidateY_eq O J ⟨U.1.le,U.2⟩]
  rfl

lemma candidateT_eq_open {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c) {u:ℝ} (U:u∈Ioo 0 1):
    c.T u=quadMetric A z u:=by
  have e:((candidateProfile A c).p u).T=metricTarget (A.b u) ((candidateProfile A c).p u):=
    (compatibleD_iff (A.b u) (O.nonzero U) _).mp (J.compatible O U).2
  change c.T u=metricTarget (A.b u) ((candidateProfile A c).p u) at e
  rw [e,quadMetric_target O z U]
  unfold metricTarget invCombination metricSumD
  simp only [candidateProfile,Profile.p,quadProfile]
  rw [candidateS_eq O J ⟨U.1.le,U.2⟩,candidateY_eq O J ⟨U.1.le,U.2⟩,
    candidateX_eq O J ⟨U.1.le,U.2⟩]

lemma candidateTgauge_eq_open {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c) {u:ℝ} (U:u∈Ioo 0 1):
    c.t u=quadTimeGauge A z u:=by
  have e:=candidateW_eq O J U
  change (A.q:ℂ)*c.t u+A.w*c.l u=quadW A z u at e
  rw [candidateL_eq O J ⟨U.1.le,U.2⟩] at e
  unfold quadTimeGauge
  apply (eq_div_iff (ofReal_ne_zero.mpr O.q0)).2
  linear_combination e

lemma eqOn_with_boundary {F G:ℝ→ℂ}
    (CF:ContinuousOn F (Ico 0 1)) (CG:ContinuousOn G (Ico 0 1))
    (E:EqOn F G (Ioo (0:ℝ) 1)):EqOn F G (Ico 0 1):=by
  intro u U
  by_cases e:u=0
  · subst u
    apply tendsto_nhds_unique (endLeft_Ico CF)
    exact (endLeft_Ico CG).congr' (by
      filter_upwards [nhdsGT_in_Ioo] with x X
      exact (E X).symm)
  · exact E ⟨lt_of_le_of_ne U.1 (Ne.symm e),U.2⟩

/-- Completeness of the explicit quadrature reconstruction
for fixed invariant data and fixed four independent UV values.
The two temporal boundary values are not independent once
the invariant source rows are fixed. -/
theorem candidate_unique {A:Input} {z:FreeData} {c:Components}
    (O:InputOK A) (J:CandidateOK A z c):
    EqOn c.S (quadS A z) (Ico 0 1) ∧
    EqOn c.Y (quadY A z) (Ico 0 1) ∧
    EqOn c.T (quadMetric A z) (Ico 0 1) ∧
    EqOn c.X (quadX A z) (Ico 0 1) ∧
    EqOn c.t (quadTimeGauge A z) (Ico 0 1) ∧
    EqOn c.l (quadL A z) (Ico 0 1):=
  ⟨candidateS_eq O J,candidateY_eq O J,
    eqOn_with_boundary J.TC (quadMetricC O z) (fun _ U=>candidateT_eq_open O J U),
    candidateX_eq O J,
    eqOn_with_boundary J.tC (quadTimeGaugeC O z) (fun _ U=>candidateTgauge_eq_open O J U),
    candidateL_eq O J⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
