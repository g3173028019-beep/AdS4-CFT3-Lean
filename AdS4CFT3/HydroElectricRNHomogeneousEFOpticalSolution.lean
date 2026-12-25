import AdS4CFT3.HydroElectricRNHomogeneousEFTemporalEquation
import AdS4CFT3.HydroElectricRNHomogeneousOpticalDirichlet
/-!
# Actual q=0 RN optical vector reconstruction

The homogeneous optical master has arbitrary independent UV
electric source L(0). The Einstein radial constraint integrates
the true metric profile B from its independent boundary value.
Every derivative used in E_uz,E_vz and the covariant Maxwell
divergence is an actual derivative of the reconstructed fields,
at all causal frequencies (including a selected static branch).
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous

def vectorB (L:ℝ→ℂ) (B0:ℂ) (u:ℝ):ℂ:=
  B0+∫x in (0:ℝ)..u,4*(x:ℂ)^2*L x
def vectorBd (L:ℝ→ℂ) (u:ℝ):ℂ:=4*(u:ℂ)^2*L u
def vectorBdd (L Ld:ℝ→ℂ) (u:ℝ):ℂ:=8*(u:ℂ)*L u+4*(u:ℂ)^2*Ld u

lemma vectorB_uv (L:ℝ→ℂ) (B0:ℂ):vectorB L B0 0=B0:=by simp [vectorB]

lemma vectorB_deriv {L Ld:ℝ→ℂ} (B0:ℂ)
    (C:ContinuousOn L (Icc 0 1)) {u:ℝ} (U:u∈Ioo 0 1)
    (D:HasDerivAt L (Ld u) u):HasDerivAt (vectorB L B0) (vectorBd L u) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have H:ContinuousAt (vectorBd L) u:=(((x.pow 2).const_mul 4).fun_mul D).continuousAt
  have K:ContinuousOn (vectorBd L) (Icc 0 1):=
    ((Complex.continuous_ofReal.continuousOn.pow 2).const_mul _).mul C
  unfold vectorB
  apply HasDerivAt.const_add
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le U.1.le]
    exact K.mono (Icc_subset_Icc_right U.2.le)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (K.mono Ioo_subset_Icc_self) u U
  · exact H

lemma vectorBd_deriv {L Ld:ℝ→ℂ} {u:ℝ} (D:HasDerivAt L (Ld u) u):
    HasDerivAt (vectorBd L) (vectorBdd L Ld u) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  apply (((x.pow 2).const_mul 4).fun_mul D).congr_deriv
  unfold vectorBdd
  norm_num <;> ring_nf <;> simp

def homogeneousBackground (a u:ℝ):Background:=
  ⟨a,0,0,u,f a u,c0 a*u-4*a*u^2⟩

lemma homogeneous_background_fp (a u:ℝ):
    (homogeneousBackground a u).fp=(fp a u:ℂ):=by
  unfold homogeneousBackground Background.fp Background.K fp c0
  push_cast
  ring

lemma homogeneous_background_RN (a u:ℝ):RNBlackeningIdentity (homogeneousBackground a u):=by
  unfold RNBlackeningIdentity
  rw [homogeneous_background_fp]
  unfold homogeneousBackground fp f
  push_cast
  ring

def opticalSecond (a:ℝ) (s:ℂ) (L Ld:ℝ→ℂ) (u:ℝ):ℂ:=
  (4*(a:ℂ)*(u:ℂ)^2*L u-((fp a u:ℂ)-2*s)*Ld u)/(f a u:ℂ)

lemma optical_second_actual {a:ℝ} {s:ℂ} {L Ld:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:RegularEF a 0 0 s L Ld) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt Ld (opticalSecond a s L Ld u) u:=by
  obtain ⟨Z,_,D,E⟩:=A.equation u U
  have n:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  apply D.congr_deriv
  unfold opticalSecond
  unfold V at E
  push_cast at E
  field_simp [n]
  linear_combination (norm:=ring) E

def vectorField (L:ℝ→ℂ) (B0:ℂ) (u:ℝ):Fields:=
  ⟨vectorB L B0 u,0,L u⟩
def vectorSlope (L Ld:ℝ→ℂ) (u:ℝ):Fields:=
  ⟨vectorBd L u,0,Ld u⟩
def vectorSecond (a:ℝ) (s:ℂ) (L Ld:ℝ→ℂ) (u:ℝ):Fields:=
  ⟨vectorBdd L Ld u,0,opticalSecond a s L Ld u⟩

lemma vector_metric_actual {a:ℝ} {s:ℂ} {L Ld:ℝ→ℂ} (B0:ℂ)
    (A:RegularEF a 0 0 s L Ld) {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    HasDerivAt (fun x=>metric (vectorField L B0 x) i j)
      (metric (vectorSlope L Ld u) i j) u:=by
  by_cases B:(i=0∧j=2)∨(i=2∧j=0)
  · obtain ⟨_,D,_,_⟩:=A.equation u U
    simpa only [metric,if_pos B,vectorField,vectorSlope] using vectorB_deriv B0 A.fieldC U D
  · simp [metric,if_neg B,vectorField,vectorSlope]
    exact hasDerivAt_const u 0

lemma vector_metric_second_actual {a:ℝ} {s:ℂ} {L Ld:ℝ→ℂ}
    (A:RegularEF a 0 0 s L Ld) {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    HasDerivAt (fun x=>metric (vectorSlope L Ld x) i j)
      (metric (vectorSecond a s L Ld u) i j) u:=by
  by_cases B:(i=0∧j=2)∨(i=2∧j=0)
  · obtain ⟨_,D,_,_⟩:=A.equation u U
    simpa only [metric,if_pos B,vectorSlope,vectorSecond] using vectorBd_deriv D
  · simp [metric,if_neg B,vectorSlope,vectorSecond]
    exact hasDerivAt_const u 0

lemma vector_residual_uz {a u:ℝ} (apos:0<a) (U:u∈Ioo 0 1)
    (s B0:ℂ) (L Ld:ℝ→ℂ):
    residual (homogeneousBackground a u) s (vectorField L B0 u) (vectorSlope L Ld u)
      (vectorSecond a s L Ld u) 1 2=0:=by
  rw [residual_uz _ _ _ _ _ (ofReal_ne_zero.mpr apos.ne') (ofReal_ne_zero.mpr U.1.ne')]
  unfold radialVector vectorSlope vectorSecond vectorBd vectorBdd homogeneousBackground
  field_simp [ofReal_ne_zero.mpr U.1.ne']
  ring

lemma vector_residual_vz {a u:ℝ} (apos:0<a) (U:u∈Ioo 0 1)
    (s B0:ℂ) (L Ld:ℝ→ℂ):
    residual (homogeneousBackground a u) s (vectorField L B0 u) (vectorSlope L Ld u)
      (vectorSecond a s L Ld u) 0 2=0:=by
  rw [residual_vz _ _ _ _ _ (ofReal_ne_zero.mpr apos.ne') (ofReal_ne_zero.mpr U.1.ne')
    (homogeneous_background_RN a u)]
  have e:=vector_residual_uz apos U s B0 L Ld
  rw [residual_uz _ _ _ _ _ (ofReal_ne_zero.mpr apos.ne') (ofReal_ne_zero.mpr U.1.ne')] at e
  rw [e]
  unfold vectorField vectorSlope vectorBd homogeneousBackground
  simp

def vectorDensity (a:ℝ) (s:ℂ) (L Ld:ℝ→ℂ) (B0:ℂ)
    (u:ℝ) (i j:Fin 4):ℂ:=
  densityPert (a:ℂ) (f a u:ℂ) s (vectorField L B0 u) (vectorSlope L Ld u) i j

lemma vector_density_eq (a:ℝ) (s:ℂ) (L Ld:ℝ→ℂ) (B0:ℂ)
    (u:ℝ) (i j:Fin 4):
    vectorDensity a s L Ld B0 u i j=
      efDensityMatrix 0 (-Ld u) (-(a:ℂ)*vectorB L B0 u-s*L u+(f a u:ℂ)*Ld u) i j:=by
  unfold vectorDensity
  rw [density_components]
  rfl

/-- The true radial density divergence has all four coordinate
components zero, including the actual longitudinal current. -/
theorem vector_maxwell_actual {a:ℝ} {s:ℂ} {L Ld:ℝ→ℂ} (B0:ℂ)
    (ha:0≤a) (hot:a<3) (A:RegularEF a 0 0 s L Ld) {u:ℝ} (U:u∈Ioo 0 1)
    (j:Fin 4):
    ∃Jd:ℂ,HasDerivAt (fun x=>vectorDensity a s L Ld B0 x 1 j) Jd u∧
      s*vectorDensity a s L Ld B0 u 0 j+Jd=0:=by
  obtain ⟨_,P,_,E⟩:=A.equation u U
  have Q:=optical_second_actual ha hot A U
  have B:=vectorB_deriv B0 A.fieldC U P
  have W:=(((B.const_mul (-(a:ℂ))).fun_sub (P.const_mul s))).fun_add
    (((fp_is_deriv a u).ofReal_comp).fun_mul Q)
  have WD:HasDerivAt (fun x=> -(a:ℂ)*vectorB L B0 x-s*L x+(f a x:ℂ)*Ld x)
      (s*Ld u) u:=by
    apply W.congr_deriv
    unfold vectorBd opticalSecond
    have n:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
    field_simp [n]
    ring
  fin_cases j
  · refine ⟨0,?_,?_⟩
    · apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [] with x
      simp [vector_density_eq,efDensityMatrix]
    · simp [vector_density_eq,efDensityMatrix]
  · refine ⟨0,?_,?_⟩
    · apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [] with x
      simp [vector_density_eq,efDensityMatrix]
    · simp [vector_density_eq,efDensityMatrix]
  · refine ⟨s*Ld u,?_,?_⟩
    · apply WD.congr_of_eventuallyEq
      filter_upwards [] with x
      simp [vector_density_eq,efDensityMatrix]
    · simp [vector_density_eq,efDensityMatrix]
  · refine ⟨0,?_,?_⟩
    · apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [] with x
      simp [vector_density_eq,efDensityMatrix]
    · simp [vector_density_eq,efDensityMatrix]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
