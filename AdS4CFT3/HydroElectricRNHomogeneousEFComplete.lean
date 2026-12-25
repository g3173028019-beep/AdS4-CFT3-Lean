import AdS4CFT3.HydroElectricRNHomogeneousEFOpticalSolution
import AdS4CFT3.HydroElectricRNHomogeneousEFShearEquation
/-!
# Entire homogeneous covariant Einstein-Maxwell vector solution

At q=0 the independent temporal/spatial vector and transverse
tensor perturbations decouple. The complete remaining
coordinate Einstein components and their reflection symmetry
are checked, so the direct vector Maxwell equation and metric
constraint close the full physical tensor system, not merely a
pair of selected component equations.
-/
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
open EFCovariant

theorem residual_yy_reflect (b:Background) (s:ℂ) (e d dd:Fields)
    (a0:b.a≠0) (x0:b.x≠0):
    residual b s e d dd 3 3= -residual b s e d dd 2 2:=by
  simp [residual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
    efPhysicalMetricJet,variation,h,hd,hdd,barEF,barEFD,barEFDD,barredEFInverse,
    metric,fieldPert,gaugePartial,gauge,wave,efFieldBackground,mm,EFCovariant.trans,
    trace,Fin.sum_univ_four]
  field_simp [a0,x0]
  ring

theorem residual_vector_reflect (b:Background) (s:ℂ) (e d dd:Fields)
    (a0:b.a≠0) (x0:b.x≠0):
    residual b s e d dd 2 0=residual b s e d dd 0 2∧
    residual b s e d dd 2 1=residual b s e d dd 1 2:=by
  constructor
  all_goals
    simp [residual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
      inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
      efPhysicalMetricJet,variation,h,hd,hdd,barEF,barEFD,barEFDD,barredEFInverse,
      metric,fieldPert,gaugePartial,gauge,wave,efFieldBackground,mm,EFCovariant.trans,
      trace,Fin.sum_univ_four]
    field_simp [a0,x0]
    ring

theorem residual_other (b:Background) (s:ℂ) (e d dd:Fields)
    (a0:b.a≠0) (x0:b.x≠0):
    let r:=residual b s e d dd
    r 0 0=0∧r 0 1=0∧r 1 0=0∧r 1 1=0∧
      r 0 3=0∧r 3 0=0∧r 1 3=0∧r 3 1=0∧r 2 3=0∧r 3 2=0:=by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp [residual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
      inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
      efPhysicalMetricJet,variation,h,hd,hdd,barEF,barEFD,barEFDD,barredEFInverse,
      metric,fieldPert,gaugePartial,gauge,wave,efFieldBackground,mm,EFCovariant.trans,
      trace,Fin.sum_univ_four]
    <;>field_simp [a0,x0] <;>ring

theorem actual_vector_Einstein_all {a u:ℝ} (apos:0<a) (U:u∈Ioo 0 1)
    (s B0:ℂ) (L Ld:ℝ→ℂ) (i j:Fin 4):
    residual (homogeneousBackground a u) s (vectorField L B0 u) (vectorSlope L Ld u)
      (vectorSecond a s L Ld u) i j=0:=by
  let b:=homogeneousBackground a u
  let e:=vectorField L B0 u
  let d:=vectorSlope L Ld u
  let dd:=vectorSecond a s L Ld u
  have a0:b.a≠0:=ofReal_ne_zero.mpr apos.ne'
  have x0:b.x≠0:=ofReal_ne_zero.mpr U.1.ne'
  have V:residual b s e d dd 0 2=0:=vector_residual_vz apos U s B0 L Ld
  have R:residual b s e d dd 1 2=0:=vector_residual_uz apos U s B0 L Ld
  have T:residual b s e d dd 2 2=0:=by
    rw [residual_zz b s e d dd a0 x0 (homogeneous_background_RN a u)]
    simp [shearWave,e,d,dd,vectorField,vectorSlope,vectorSecond]
  have YY:residual b s e d dd 3 3=0:=by
    rw [residual_yy_reflect b s e d dd a0 x0,T,neg_zero]
  obtain ⟨F₁,F₂⟩:=residual_vector_reflect b s e d dd a0 x0
  have rev₁:=F₁.trans V
  have rev₂:=F₂.trans R
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩:=residual_other b s e d dd a0 x0
  change residual b s e d dd i j=0
  fin_cases i <;> fin_cases j <;> assumption

/-- The physical hot homogeneous optical solution exists for
both independent UV metric/electric source values. Its entire
direct EF Einstein tensor and true Maxwell divergence vanish.
This selects the branch with no extra homogeneous static
momentum integration constant; for s≠0 the constant is
forced to vanish by the remaining Einstein row. -/
theorem actual_homogeneous_EF_vector {a:ℝ} {s:ℂ} (apos:0<a) (hot:a<3)
    (S:0≤s.re) (B0 L0:ℂ):
    ∃L Ld:ℝ→ℂ,
      RegularEF a 0 0 s L Ld∧L 0=L0∧vectorB L B0 0=B0∧
      (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
        HasDerivAt (fun x=>metric (vectorField L B0 x) i j)
          (metric (vectorSlope L Ld u) i j) u∧
        HasDerivAt (fun x=>metric (vectorSlope L Ld x) i j)
          (metric (vectorSecond a s L Ld u) i j) u∧
        residual (homogeneousBackground a u) s (vectorField L B0 u)
          (vectorSlope L Ld u) (vectorSecond a s L Ld u) i j=0)∧
      (∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Jd:ℂ,
        HasDerivAt (fun x=>vectorDensity a s L Ld B0 x 1 j) Jd u∧
        s*vectorDensity a s L Ld B0 u 0 j+Jd=0):=by
  obtain ⟨L,Ld,A,Lsrc,_⟩:=HomogeneousOptical.actual_homogeneous_optical apos.le hot S L0
  refine ⟨L,Ld,A,Lsrc,vectorB_uv L B0,?_,?_⟩
  · intro u U i j
    exact ⟨vector_metric_actual B0 A U i j,vector_metric_second_actual A U i j,
      actual_vector_Einstein_all apos U s B0 L Ld i j⟩
  · intro u U j
    exact vector_maxwell_actual B0 apos.le hot A U j

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
