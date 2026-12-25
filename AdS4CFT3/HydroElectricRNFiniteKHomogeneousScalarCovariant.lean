import AdS4CFT3.HydroElectricRNFiniteKHomogeneousScalarClassify
/-!
# Full covariant homogeneous scalar response, including extremality

The exact polynomial family is regular in the null chart
even at a double-zero horizon. Independent metric and
electric UV sources are represented by B and E₀; M,Q are
actual conserved normal parameters when s=0 and identically
zero at homogeneous nonzero frequency. All 16 true direct
Einstein and four actual Maxwell divergence rows vanish.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous.Scalar

lemma scalar_actual_jets (a:ℝ) (B M Q E0:ℂ):
    ActualScalarJets (scalarField a B M Q E0) (scalarSlope a B M Q) (scalarSecond a B M Q):=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u U;exact (scalar_metric_deriv a B M Q E0 u).continuousAt.continuousWithinAt
  · exact continuousOn_const
  · intro u U;exact (scalar_gauge_deriv a B M Q E0 u).continuousAt.continuousWithinAt
  · intro u U;exact scalar_metric_deriv a B M Q E0 u
  · intro u U;exact hasDerivAt_const u B
  · intro u U;exact scalar_gauge_deriv a B M Q E0 u
  · intro u U;exact scalar_metric_second a B M Q u
  · intro u U;exact hasDerivAt_const u 0
  · intro u U;exact hasDerivAt_const u ((a:ℂ)*B+Q)

lemma scalar_full_metric_c2 (a:ℝ) (B M Q E0:ℂ) (i j:Fin 4):
    RadialC2 (fun u=>invariantMetricMatrix (pack (scalarField a B M Q E0 u)) i j):=by
  have C:RadialC2 (fun u=>(scalarField a B M Q E0 u).A):=by
    refine ⟨fun u=>(scalarSlope a B M Q u).A,fun u=>(scalarSecond a B M Q u).A,?_,?_,?_,?_,?_⟩
    · intro u U;exact (scalar_metric_deriv a B M Q E0 u).continuousAt.continuousWithinAt
    · intro u U;exact (scalar_metric_second a B M Q u).continuousAt.continuousWithinAt
    · unfold scalarSecond metricSecond fppRN;fun_prop
    · intro u U;exact scalar_metric_deriv a B M Q E0 u
    · intro u U;exact scalar_metric_second a B M Q u
  by_cases h:i=0∧j=0
  · simpa only [invariantMetricMatrix,if_pos h,pack] using C
  by_cases h1:(i=0∧j=1)∨(i=1∧j=0)
  · simpa only [invariantMetricMatrix,if_neg h,if_pos h1,pack,scalarField] using (RadialC2.const B)
  by_cases h2:i=1∧j=1
  · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_pos h2,pack] using (RadialC2.const 0)
  by_cases h3:(i=0∧j=2)∨(i=2∧j=0)
  · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_pos h3,pack] using (RadialC2.const 0)
  · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_neg h3] using (RadialC2.const 0)
lemma scalar_full_gauge_c2 (a:ℝ) (B M Q E0:ℂ) (i:Fin 4):
    RadialC2 (fun u=>invariantMaxwellVector (pack (scalarField a B M Q E0 u)) i):=by
  have C:RadialC2 (fun u=>(scalarField a B M Q E0 u).E):=
    (RadialC2.const E0).add (RadialC2.clock.const_mul ((a:ℂ)*B+Q))
  by_cases h:i=0
  · simpa only [invariantMaxwellVector,if_pos h,pack] using C
  by_cases h1:i=1
  · simpa only [invariantMaxwellVector,if_neg h,if_pos h1,pack] using (RadialC2.const 0)
  · simpa only [invariantMaxwellVector,if_neg h,if_neg h1] using (RadialC2.const 0)

theorem actual_homogeneous_scalar_full_covariant (a:ℝ) (apos:0<a)
    (s B M Q E0:ℂ) (sM:s*M=0) (sQ:s*Q=0):
    let F:=scalarField a B M Q E0
    let D:=scalarSlope a B M Q
    let DD:=scalarSecond a B M Q
    ActualScalarJets F D DD ∧
      (∀i j:Fin 4,RadialC2 (fun u=>invariantMetricMatrix (pack (F u)) i j))∧
      (∀i:Fin 4,RadialC2 (fun u=>invariantMaxwellVector (pack (F u)) i))∧
      (F 0).A=2*B∧(F 0).B=B∧(F 0).E=E0∧
      (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,efEinsteinResidual (homogeneousBackground a u) s 0
        (pack (F u)) (pack (D u)) (pack (DD u)) i j=0)∧
      (∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,∃Q:ℂ,
        HasDerivAt (fun v=>efDensityPert (a:ℂ) (f a v:ℂ) s 0 (pack (F v)) (pack (D v)) 1 i) Q u∧
        s*efDensityPert (a:ℂ) (f a u:ℂ) s 0 (pack (F u)) (pack (D u)) 0 i+Q=0):=by
  refine ⟨scalar_actual_jets a B M Q E0,scalar_full_metric_c2 a B M Q E0,scalar_full_gauge_c2 a B M Q E0,
    ?_,rfl,?_,?_,?_⟩
  · simp [scalarField,metricValue,f]
  · simp [scalarField]
  · intro u U i j
    obtain ⟨VV,VU,VZ,UU,UZ,ZZ,YY⟩:=scalar_Einstein_independent a s B M Q E0 apos sM sQ U
    exact efEinstein_all_zero (homogeneousBackground a u) s 0 (pack (scalarField a B M Q E0 u))
      (pack (scalarSlope a B M Q u)) (pack (scalarSecond a B M Q u))
      (ofReal_ne_zero.mpr apos.ne') (ofReal_ne_zero.mpr U.1.ne') VV VU VZ UU UZ ZZ YY i j
  · intro u U i;exact scalar_maxwell_divergence a s B M Q E0 sQ u i

theorem actual_homogeneous_scalar_nonstatic_sources {a:ℝ} (apos:0<a) {s:ℂ} (s0:s≠0)
    {F D DD:ℝ→ScalarFields} (J:ActualScalarJets F D DD)
    (Ein:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,efEinsteinResidual (homogeneousBackground a u) s 0
      (pack (F u)) (pack (D u)) (pack (DD u)) i j=0)
    (Max:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,∃Q:ℂ,
      HasDerivAt (fun v=>efDensityPert (a:ℂ) (f a v:ℂ) s 0 (pack (F v)) (pack (D v)) 1 i) Q u∧
      s*efDensityPert (a:ℂ) (f a u:ℂ) s 0 (pack (F u)) (pack (D u)) 0 i+Q=0):
    EqOn F (scalarField a (F 0).B 0 0 (F 0).E) (Icc 0 1):=by
  obtain ⟨M,Q,m0,q0,C⟩:=actual_homogeneous_scalar_classification apos J Ein Max
  rw [(mul_eq_zero.mp m0).resolve_left s0,(mul_eq_zero.mp q0).resolve_left s0] at C
  exact C

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous.Scalar
