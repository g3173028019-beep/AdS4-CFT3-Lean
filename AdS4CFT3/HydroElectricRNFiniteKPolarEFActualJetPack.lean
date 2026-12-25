import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantPhysicalJet
/-!
# Actual first and second radial jets of the entire EF tensor

The component C² theorem supplies simultaneous genuine
derivatives of all six nonzero physical EF fields. This module
packs them into the exact tensor jets used by the direct
covariant curvature kernel. It also differentiates the actual
u^{-2} conformal factor rather than treating the barred metric
as the physical metric.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
open EFCovariant

structure ActualEFComponentJets (A:EFReadoutInput) (D DD:ℝ→EFComponents):Prop where
  metricD:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
    HasDerivAt (fun x=>invariantMetricMatrix (A.output x) i j)
      (invariantMetricMatrix (D u) i j) u
  metricDD:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
    HasDerivAt (fun x=>invariantMetricMatrix (D x) i j)
      (invariantMetricMatrix (DD u) i j) u
  gaugeD:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,
    HasDerivAt (fun x=>invariantMaxwellVector (A.output x) i)
      (invariantMaxwellVector (D u) i) u
  gaugeDD:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,
    HasDerivAt (fun x=>invariantMaxwellVector (D x) i)
      (invariantMaxwellVector (DD u) i) u

theorem actual_ef_component_jet_pack {A:EFReadoutInput} (R:EFReadoutC2OK A):
    ∃D DD:ℝ→EFComponents,ActualEFComponentJets A D DD:=by
  obtain ⟨c₁,c₂,c₃,c₄,c₅,c₆⟩:=all_ef_c2 R
  obtain ⟨d₁,e₁,_,_,_,D₁,E₁⟩:=c₁
  obtain ⟨d₂,e₂,_,_,_,D₂,E₂⟩:=c₂
  obtain ⟨d₃,e₃,_,_,_,D₃,E₃⟩:=c₃
  obtain ⟨d₄,e₄,_,_,_,D₄,E₄⟩:=c₄
  obtain ⟨d₅,e₅,_,_,_,D₅,E₅⟩:=c₅
  obtain ⟨d₆,e₆,_,_,_,D₆,E₆⟩:=c₆
  refine ⟨fun u=>⟨d₁ u,d₂ u,d₃ u,d₄ u,d₅ u,d₆ u⟩,
    fun u=>⟨e₁ u,e₂ u,e₃ u,e₄ u,e₅ u,e₆ u⟩,?_,?_,?_,?_⟩
  · intro u U i j
    by_cases h:i=0∧j=0
    · simpa only [invariantMetricMatrix,if_pos h] using D₁ u U
    by_cases h1:(i=0∧j=1)∨(i=1∧j=0)
    · simpa only [invariantMetricMatrix,if_neg h,if_pos h1] using D₂ u U
    by_cases h2:i=1∧j=1
    · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_pos h2] using D₃ u U
    by_cases h3:(i=0∧j=2)∨(i=2∧j=0)
    · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_pos h3] using D₄ u U
    · simp only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_neg h3]
      exact hasDerivAt_const u 0
  · intro u U i j
    by_cases h:i=0∧j=0
    · simpa only [invariantMetricMatrix,if_pos h] using E₁ u U
    by_cases h1:(i=0∧j=1)∨(i=1∧j=0)
    · simpa only [invariantMetricMatrix,if_neg h,if_pos h1] using E₂ u U
    by_cases h2:i=1∧j=1
    · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_pos h2] using E₃ u U
    by_cases h3:(i=0∧j=2)∨(i=2∧j=0)
    · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_pos h3] using E₄ u U
    · simp only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_neg h3]
      exact hasDerivAt_const u 0
  · intro u U i
    by_cases h:i=0
    · simpa only [invariantMaxwellVector,if_pos h] using D₅ u U
    by_cases h1:i=1
    · simpa only [invariantMaxwellVector,if_neg h,if_pos h1] using D₆ u U
    · simp only [invariantMaxwellVector,if_neg h,if_neg h1]
      exact hasDerivAt_const u 0
  · intro u U i
    by_cases h:i=0
    · simpa only [invariantMaxwellVector,if_pos h] using E₅ u U
    by_cases h1:i=1
    · simpa only [invariantMaxwellVector,if_neg h,if_pos h1] using E₆ u U
    · simp only [invariantMaxwellVector,if_neg h,if_neg h1]
      exact hasDerivAt_const u 0

lemma inverseRadiusSquare_deriv {u:ℝ} (U:u≠0):
    HasDerivAt (fun x:ℝ=>1/(x:ℂ)^2) (-2/(u:ℂ)^3) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have u0: (u:ℂ)≠0:=ofReal_ne_zero.mpr U
  apply ((hasDerivAt_const u (1:ℂ)).fun_div (x.pow 2) (pow_ne_zero 2 u0)).congr_deriv
  norm_num
  field_simp [u0]

lemma inverseRadiusSquare_second {u:ℝ} (U:u≠0):
    HasDerivAt (fun x:ℝ=> -2/(x:ℂ)^3) (6/(u:ℂ)^4) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have u0: (u:ℂ)≠0:=ofReal_ne_zero.mpr U
  apply ((hasDerivAt_const u (-2:ℂ)).fun_div (x.pow 3) (pow_ne_zero 3 u0)).congr_deriv
  norm_num
  field_simp [u0]
  ring

/-- The conformal factor is differentiated as part of the actual
metric perturbation; hence the first coordinate jet used in the
covariant kernel is the true radial derivative. -/
theorem ActualEFComponentJets.actual_unscaled_D {A:EFReadoutInput} {D DD:ℝ→EFComponents}
    (C:ActualEFComponentJets A D DD) {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    HasDerivAt (fun x:ℝ=>efUnscaledH (x:ℂ) (A.output x) i j)
      (efUnscaledHD (u:ℂ) (A.output u) (D u) i j) u:=by
  have F:=inverseRadiusSquare_deriv U.1.ne'
  have W:HasDerivAt (fun x=>efMetricPert (A.output x) i j)
      (efMetricPert (D u) i j) u:=C.metricD u U i j
  have e:(fun x:ℝ=>efUnscaledH (x:ℂ) (A.output x) i j)=
      fun x=>efMetricPert (A.output x) i j*(1/(x:ℂ)^2):=by
    funext x
    unfold efUnscaledH
    ring
  rw [e]
  apply (W.fun_mul F).congr_deriv
  unfold efUnscaledHD
  ring

theorem ActualEFComponentJets.actual_unscaled_DD {A:EFReadoutInput} {D DD:ℝ→EFComponents}
    (C:ActualEFComponentJets A D DD) {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    HasDerivAt (fun x:ℝ=>efUnscaledHD (x:ℂ) (A.output x) (D x) i j)
      (efUnscaledHDD (u:ℂ) (A.output u) (D u) (DD u) i j) u:=by
  have F:=inverseRadiusSquare_deriv U.1.ne'
  have FD:=inverseRadiusSquare_second U.1.ne'
  have W:HasDerivAt (fun x=>efMetricPert (A.output x) i j)
      (efMetricPert (D u) i j) u:=C.metricD u U i j
  have WD:HasDerivAt (fun x=>efMetricPert (D x) i j)
      (efMetricPert (DD u) i j) u:=C.metricDD u U i j
  have e:(fun x:ℝ=>efUnscaledHD (x:ℂ) (A.output x) (D x) i j)=fun x=>
      efMetricPert (D x) i j*(1/(x:ℂ)^2)+efMetricPert (A.output x) i j*(-2/(x:ℂ)^3):=by
    funext x
    unfold efUnscaledHD
    ring
  rw [e]
  apply ((WD.fun_mul F).fun_add (W.fun_mul FD)).congr_deriv
  unfold efUnscaledHDD
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
