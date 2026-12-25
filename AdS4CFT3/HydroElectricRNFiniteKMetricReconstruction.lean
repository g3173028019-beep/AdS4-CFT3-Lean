import AdS4CFT3.HydroElectricRNFiniteKMixedSchwarz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Reconstruction of the true transverse metric and electromagnetic source solution

From the actual two-source regular solution, integrate h_xy′ on the
physical radial slab and recover h_ty from the gauge invariant Z.
The reconstructed Schwarzschild-gauge metric obeys both nontrivial
Einstein component equations, the radial constraint and the Maxwell
equation. Arbitrary independent metric source values are retained;
the residual gauge freedom only leaves their invariant combination Z₀
in the master BVP. The applied Maxwell source is independent.
-/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def spaceField (a:ℝ) (s X0:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  X0+∫v in (0:ℝ)..u,spaceSlope a s Y v
def timeField (a k:ℝ) (s X0:ℂ) (Y P:ℝ→ℂ) (u:ℝ):ℂ:=
  (Z a Y P u-ω s*spaceField a s X0 Y u)/(k:ℂ)

lemma fieldSch_cont {a:ℝ} {s:ℂ} {Y:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (C:ContinuousOn Y (Icc 0 1)):
    ContinuousOn (fieldSch a s Y) (Ico 0 1):=by
  have W:ContinuousOn (phase a s) (Ico 0 1):=fun u U=>(phaseD ha hot U s).continuousAt.continuousWithinAt
  exact W.mul (C.mono Ico_subset_Icc_self)

lemma spaceSlopeC {a:ℝ} {s:ℂ} {Y:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (C:ContinuousOn Y (Ico 0 1)):
    ContinuousOn (spaceSlope a s Y) (Ico 0 1):=
  ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul C).div
    (Complex.continuous_ofReal.comp_continuousOn (fun u U=>(fp_is_deriv a u).continuousAt.continuousWithinAt))
    (fun u U=>ofReal_ne_zero.mpr (exterior_positive ha hot U).ne')

lemma spaceFieldD {a u:ℝ} {s X0:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (C:ContinuousOn Y (Ico 0 1)) (U:u∈Ioo 0 1):
    HasDerivAt (spaceField a s X0 Y) (spaceSlope a s Y u) u:=by
  apply HasDerivAt.const_add
  have K:=spaceSlopeC (s:=s) ha hot C
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le U.1.le]
    exact K.mono (fun v V=>⟨V.1,V.2.trans_lt U.2⟩)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (K.mono Ioo_subset_Ico_self) u U
  · exact K.continuousAt (mem_of_superset (Ioo_mem_nhds U.1 U.2) Ioo_subset_Ico_self)

theorem timeFieldD {a k n u:ℝ} {s X0:ℂ} {Y P A Q:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hk:k≠0) (S:MixedSch a (k^2) (k*n) s Y P A Q)
    (C:ContinuousOn Y (Ico 0 1)) (U:u∈Ioo 0 1):
    HasDerivAt (timeField a k s X0 Y P) (timeSlope k n Y A u) u:=by
  apply (((invariant_deriv ha hot S U).fun_sub ((spaceFieldD ha hot C U).const_mul (ω s))).div_const (k:ℂ)).congr_deriv
  field_simp [ofReal_ne_zero.mpr hk] <;>ring

theorem metric_invariant {a k:ℝ} {s X0:ℂ} {Y P:ℝ→ℂ} (hk:k≠0) (u:ℝ):
    (k:ℂ)*timeField a k s X0 Y P u+ω s*spaceField a s X0 Y u=Z a Y P u:=by
  unfold timeField;field_simp [ofReal_ne_zero.mpr hk] <;>ring

/-- All radial derivatives with arbitrary frequency and real momentum.
The fourth equation is the transverse diffeomorphism constraint.
The last two momentum equations are the original Einstein equations
in compact inverse-radius form. -/
structure AxialMetric (a k n:ℝ) (s:ℂ) (T X A DT DX P:ℝ→ℂ):Prop where
  timeD : ∀u∈Ioo (0:ℝ) 1,HasDerivAt T (DT u) u
  spaceD : ∀u∈Ioo (0:ℝ) 1,HasDerivAt X (DX u) u
  gaugeD : ∀u∈Ioo (0:ℝ) 1,HasDerivAt A (P u/(f a u:ℂ)) u
  constraint : ∀u∈Ioo (0:ℝ) 1,ω s*(DT u-(n*u^2:ℝ)*A u)+(k:ℂ)*(f a u:ℂ)*DX u=0
  maxwell : ∀u∈Ioo (0:ℝ) 1,HasDerivAt P
      (((k^2:ℝ)-(ω s)^2/(f a u:ℂ))*A u+(n:ℂ)*DT u) u
  einsteinT : ∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>DT v/(v:ℂ)^2-(n:ℂ)*A v)
      ((k:ℂ)*((k:ℂ)*T u+ω s*X u)/((u:ℂ)^2*(f a u:ℂ))) u
  einsteinX : ∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>(f a v:ℂ)*DX v/(v:ℂ)^2)
      (-ω s*((k:ℂ)*T u+ω s*X u)/((u:ℂ)^2*(f a u:ℂ))) u

theorem reconstructed_axial {a k n:ℝ} {s X0:ℂ} {Y P A Q:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hk:k≠0) (charge:n^2=4*a)
    (S:MixedSch a (k^2) (k*n) s Y P A Q) (C:ContinuousOn Y (Ico 0 1)):
    AxialMetric a k n s (timeField a k s X0 Y P) (spaceField a s X0 Y)
      A (timeSlope k n Y A) (spaceSlope a s Y) Q:=by
  constructor
  · intro u U;exact timeFieldD ha hot hk S C U
  · intro u U;exact spaceFieldD ha hot C U
  · exact S.fieldA
  · intro u U;exact constraint_relation ha hot U
  · intro u U;exact maxwell_equation charge S U
  · intro u U;rw [metric_invariant hk u];exact metric_time_momentum ha hot S U
  · intro u U;rw [metric_invariant hk u];exact metric_space_momentum ha hot S U

lemma boundary_phase_value (a:ℝ) (s:ℂ):phase a s 0=1:=by simp [phase,depth]

theorem boundary_metric_values {a k:ℝ} {s T0 X0 S0:ℂ} {Y DY A:ℝ→ℂ}
    (hk:k≠0) (src:Y 0=(k:ℂ)*T0+ω s*X0) (sa:A 0=S0):
    let YS:=fieldSch a s Y
    timeField a k s X0 YS (momSch a s Y DY) 0=T0 ∧
      spaceField a s X0 YS 0=X0 ∧ fieldSch a s A 0=S0:=by
  have nz:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold timeField Z spaceField fieldSch
    simp [f,boundary_phase_value,src];field_simp [nz]
  · simp [spaceField]
  · simp [fieldSch,boundary_phase_value,sa]

/-- Full all-real-nonzero-k axial solution with arbitrary three laboratory
sources in the pure-electric radial gauge. The horizon regularity is
in the invariant EF master pair, not an extra condition on singular
Schwarzschild components. -/
theorem actual_axial_sources {a k n:ℝ} {s:ℂ}
    (ha:0≤a) (hot:a<3) (hk:k≠0) (charge:n^2=4*a) (causal:0≤s.re)
    (T0 X0 A0:ℂ):
    ∃Y DY E DE:ℝ→ℂ,MixedEF a (k^2) (k*n) s Y DY E DE ∧
      Y 0=(k:ℂ)*T0+ω s*X0 ∧ E 0=A0 ∧
      let YS:=fieldSch a s Y
      let ES:=fieldSch a s E
      let P:=momSch a s Y DY
      let Q:=momSch a s E DE
      AxialMetric a k n s (timeField a k s X0 YS P) (spaceField a s X0 YS)
        ES (timeSlope k n YS ES) (spaceSlope a s YS) Q ∧
      timeField a k s X0 YS P 0=T0 ∧ spaceField a s X0 YS 0=X0 ∧ ES 0=A0:=by
  have cm:(k*n)^2=4*a*k^2:=by rw [mul_pow,charge];ring
  obtain ⟨Y,DY,E,DE,M,hY,hA,_⟩:=complete_mixed_dirichlet ha hot (sq_pos_of_ne_zero hk) cm causal
    ((k:ℂ)*T0+ω s*X0) A0
  refine ⟨Y,DY,E,DE,M,hY,hA,?_,?_⟩
  · exact reconstructed_axial ha hot hk charge (mixedSchwarz ha hot M) (fieldSch_cont ha hot M.fieldC)
  · exact boundary_metric_values hk hY hA

end AdS4CFT3.Planar.Hydro.FiniteKStability
