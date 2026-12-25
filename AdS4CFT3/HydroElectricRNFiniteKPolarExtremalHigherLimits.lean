import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalFourthJet
/-!
# Genuine third and fourth extremal horizon limits

The actual two differentiated equations and the arbitrary-order
weighted estimate fix the two remaining radial limits. This
does not assume convergence of derivatives of the incoming
phase, nor restrict to strictly positive real Laplace frequency.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def extThirdValue (K c:ℝ) (s H:ℂ):ℂ:=
  (extVDD K c 0*H+(2*extVD K c 0-extPDDD 0)*(loadP 3 K c 0*H/(2*s))+
    (loadP 3 K c 0-3*extPDD 0)*extSecondValue K c s H)/(2*s)
def extFourthValue (K c:ℝ) (s H:ℂ):ℂ:=
  (extVDDD K c 0*H+(3*extVDD K c 0-extPDDDD 0)*(loadP 3 K c 0*H/(2*s))+
    (3*extVD K c 0-4*extPDDD 0)*extSecondValue K c s H+
    (loadP 3 K c 0-6*extPDD 0)*extThirdValue K c s H)/(2*s)

theorem ext_third_limit {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extZD K c s Y) (𝓝[>](0:ℝ)) (𝓝 (extThirdValue K c s H)):=by
  have Y0:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 H):=by
    rw [←A.horizon]
    exact A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have Q:=ext_slope_limit K0 rt S s0 A
  have Z:=ext_second_limit K0 rt S s0 A
  have X:(0:ℝ)∈Icc 0 1:=by norm_num
  have V:=(ext_VD K0 rt X).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have V1:=(ext_VDD K0 rt X).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have V2:=(ext_VDDD K0 rt X).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have P2:=(ext_pDDD 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have P3:=(ext_pDDDD 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  exact forced_extremal_limit (by norm_num:2≤3) S s0 (ext_third_control K0 rt S s0 A)
    (((V2.mul Y0).add (((V1.const_mul 2).sub P3).mul Q)).add
      ((V.sub (P2.const_mul 3)).mul Z))

theorem ext_fourth_limit {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extTD K c s Y) (𝓝[>](0:ℝ)) (𝓝 (extFourthValue K c s H)):=by
  have Y0:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 H):=by
    rw [←A.horizon];exact A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have Q:=ext_slope_limit K0 rt S s0 A
  have Z:=ext_second_limit K0 rt S s0 A
  have T:=ext_third_limit K0 rt S s0 A
  have X:(0:ℝ)∈Icc 0 1:=by norm_num
  have V:=(ext_VD K0 rt X).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have V1:=(ext_VDD K0 rt X).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have V2:=(ext_VDDD K0 rt X).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have V3:=(ext_V4 K0 rt X).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have P2:=(ext_pDDD 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have P3:=(ext_pDDDD 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have P4:Tendsto extPDDDD (𝓝[>](0:ℝ)) (𝓝 (extPDDDD 0)):=tendsto_const_nhds
  exact forced_extremal_limit (by norm_num:2≤4) S s0 (ext_fourth_control K0 rt S s0 A)
    ((((V3.mul Y0).add (((V2.const_mul 3).sub P4).mul Q)).add
      (((V1.const_mul 3).sub (P3.const_mul 4)).mul Z)).add
      ((V.sub (P2.const_mul 6)).mul T))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
