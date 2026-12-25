import AdS4CFT3.HydroElectricRNFiniteKPolarConstraintTangent
import AdS4CFT3.HydroElectricRNFiniteKPolarCompatibleInitialCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Global reconstruction input and elementary radial primitives

The compatible polar component equations are reducible to
four successive scalar quadratures, starting at the physical
AdS boundary. We use the actual continuous Schwarzschild
invariants Φ,V and their first slopes, not arbitrary jets.

The blackening and common denominator are positive on
[0,1), and only their exact RN radial identities are used.
The singular future horizon is not included in these
Schwarzschild component coordinate functions; their genuine
ingoing invariants remain the physical regularity data.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure Input where
  a : ℝ
  q : ℝ
  w : ℂ
  f : ℝ→ℝ
  H : ℝ→ℝ
  Hd : ℝ→ℝ
  Φ : ℝ→ℂ
  Φd : ℝ→ℂ
  V : ℝ→ℂ
  Vd : ℝ→ℂ

def Input.K (A:Input):ℝ:=A.a*A.q^2
def Input.b (A:Input) (u:ℝ):Background:=
  ⟨A.a,A.q,A.w,u,A.f u,A.H u⟩

structure InputOK (A:Input):Prop where
  aPos:0<A.a
  q0:A.q≠0
  fPos:∀u∈Ico (0:ℝ) 1,0<A.f u
  HPos:∀u∈Ico (0:ℝ) 1,0<A.H u
  fC:ContinuousOn A.f (Ico 0 1)
  HC:ContinuousOn A.H (Ico 0 1)
  HdC:ContinuousOn A.Hd (Ico 0 1)
  ΦC:ContinuousOn A.Φ (Ico 0 1)
  ΦdC:ContinuousOn A.Φd (Ico 0 1)
  VC:ContinuousOn A.V (Ico 0 1)
  VdC:ContinuousOn A.Vd (Ico 0 1)
  fd:∀u∈Ioo (0:ℝ) 1,HasDerivAt A.f (u*(A.K-A.H u)) u
  HD:∀u∈Ioo (0:ℝ) 1,HasDerivAt A.H (A.Hd u) u
  Hidentity:∀u∈Ico (0:ℝ) 1,A.H u-u*A.Hd u=A.K+4*A.a*u^2
  φd:∀u∈Ioo (0:ℝ) 1,HasDerivAt A.Φ (A.Φd u) u
  φdd:∀u∈Ioo (0:ℝ) 1,HasDerivAt A.Φd
    ((-(A.a:ℂ)*A.w^2/(A.f u:ℂ)+(A.b u).α+(A.b u).Hd*(A.b u).β)*A.Φ u/(A.f u:ℂ)+
      (4*(A.b u).β*A.V u-(A.b u).fp*A.Φd u)/(A.f u:ℂ)) u
  vd:∀u∈Ioo (0:ℝ) 1,HasDerivAt A.V (A.Vd u) u
  vdd:∀u∈Ioo (0:ℝ) 1,HasDerivAt A.Vd
    ((-(A.a:ℂ)*A.w^2/(A.f u:ℂ)+(A.b u).α)*A.V u/(A.f u:ℂ)+
      ((A.a:ℂ)*((A.b u).H*(A.b u).β+(A.b u).fp)*A.Φ u+
        2*(A.a:ℂ)*(A.f u:ℂ)*A.Φd u-(A.b u).fp*A.Vd u)/(A.f u:ℂ)) u

lemma InputOK.nonzero {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ioo 0 1):
    Nonzero (A.b u):=
  ⟨ofReal_ne_zero.mpr O.aPos.ne',ofReal_ne_zero.mpr O.q0,
    ofReal_ne_zero.mpr U.1.ne',ofReal_ne_zero.mpr (O.fPos u ⟨U.1.le,U.2⟩).ne',
    ofReal_ne_zero.mpr (O.HPos u ⟨U.1.le,U.2⟩).ne'⟩

lemma InputOK.Hd_eq {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ioo 0 1):
    (A.Hd u:ℂ)=(A.b u).Hd:=by
  have H:(A.H u:ℂ)-(u:ℂ)*(A.Hd u:ℂ)=(A.K:ℂ)+4*(A.a:ℂ)*(u:ℂ)^2:=by
    exact_mod_cast O.Hidentity u ⟨U.1.le,U.2⟩
  dsimp [Input.b,Background.Hd,Background.K,Input.K] at *
  push_cast at H
  have x0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  field_simp [x0]
  linear_combination (norm:=ring) -H

lemma InputOK.fpD {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (fun x=>(A.f x:ℂ)) (A.b u).fp u:=by
  convert (O.fd u U).ofReal_comp using 1
  simp [Input.b,Background.fp,Background.K,Input.K]

lemma InputOK.HDComplex {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (fun x=>(A.H x:ℂ)) (A.b u).Hd u:=by
  rw [←O.Hd_eq U]
  exact (O.HD u U).ofReal_comp

def primitive (G:ℝ→ℂ) (u:ℝ):ℂ:=∫x in (0:ℝ)..u,G x

lemma primitive_zero (G:ℝ→ℂ):primitive G 0=0:=by simp [primitive]

lemma primitive_deriv {G:ℝ→ℂ} (C:ContinuousOn G (Ico 0 1)) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (primitive G) (G u) u:=by
  unfold primitive
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le U.1.le]
    exact C.mono (fun x X=>⟨X.1,X.2.trans_lt U.2⟩)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (C.mono Ioo_subset_Ico_self) u U
  · exact C.continuousAt (mem_of_superset (Ioo_mem_nhds U.1 U.2) Ioo_subset_Ico_self)

lemma primitive_continuous {G:ℝ→ℂ} (C:ContinuousOn G (Ico 0 1)):
    ContinuousOn (primitive G) (Ico 0 1):=by
  intro u U
  let y:ℝ:=(u+1)/2
  have uy:u<y:=by unfold y;linarith [U.2]
  have y0:0≤y:=by unfold y;linarith [U.1]
  have y1:y<1:=by unfold y;linarith [U.2]
  have Ci:ContinuousOn G (Icc (0:ℝ) y):=C.mono (fun x X=>⟨X.1,X.2.trans_lt y1⟩)
  have I:IntervalIntegrable G volume (0:ℝ) y:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le y0];exact Ci
  have h:=intervalIntegral.continuousOn_primitive_interval' (a:=(0:ℝ)) I left_mem_uIcc
  rw [uIcc_of_le y0] at h
  have E:ContinuousWithinAt (primitive G) (Icc 0 y) u:=h u ⟨U.1,uy.le⟩
  apply E.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds uy)] with x X Y
  exact ⟨X.1,Y.le⟩

def rootF (A:Input) (u:ℝ):ℂ:=Real.sqrt (A.f u)

lemma InputOK.rootPos {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ico 0 1):
    rootF A u≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 (O.fPos u U)).ne'

lemma InputOK.rootSq {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ico 0 1):
    rootF A u^2=(A.f u:ℂ):=by
  unfold rootF
  exact_mod_cast Real.sq_sqrt (O.fPos u U).le

lemma InputOK.rootC {A:Input} (O:InputOK A):ContinuousOn (rootF A) (Ico 0 1):=
  Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn O.fC)

lemma InputOK.rootD {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (rootF A) ((A.b u).fp/(2*rootF A u)) u:=by
  have d:HasDerivAt (fun x=>Real.sqrt (A.f x))
      (1/(2*Real.sqrt (A.f u))*(u*(A.K-A.H u))) u:=
    (Real.hasDerivAt_sqrt (O.fPos u ⟨U.1.le,U.2⟩).ne').comp u (O.fd u U)
  apply d.ofReal_comp.congr_deriv
  simp only [ofReal_mul,ofReal_div,ofReal_one,ofReal_ofNat,ofReal_sub]
  unfold rootF Input.b Background.fp Background.K Input.K
  simp only [ofReal_mul,ofReal_sub,ofReal_pow]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
