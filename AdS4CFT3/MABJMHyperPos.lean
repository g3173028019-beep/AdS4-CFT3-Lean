import AdS4CFT3.MABJMEntry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! The exact hypermultiplet equation is a scalar linear equation
along any regular vector-scalar trajectory. Its integrating factor
excludes crossing X=0 at any finite radial coordinate. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter MeasureTheory
open scoped Topology Interval

def hyperFactor (T:ℝ→ℝ)(r:ℝ):ℝ:=exp (-(∫ z in 0..r,2*H (T z)))

theorem hyper_integrating_factor {T X:ℝ→ℝ}
    (ht:∀r,|T r|<1)(hc:Continuous T)
    (dx:∀r,HasDerivAt X (flowX (T r) (X r)) r):
    ∀r,X r*hyperFactor T r=X 0:=by
  have hcont:Continuous (fun r=>2*H (T r)):=by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (((h_t (ht r)).continuousAt.comp hc.continuousAt).const_mul 2)
  have hderiv:∀r,HasDerivAt (fun r=>X r*hyperFactor T r) 0 r:=by
    intro r
    have j:=intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    have e:HasDerivAt (hyperFactor T) (hyperFactor T r*(-(2*H (T r)))) r:=by
      convert j.neg.exp using 1 <;> first | rfl | ring
    convert (dx r).fun_mul e using 1
    unfold flowX;ring
  have hm:Monotone (fun r=>X r*hyperFactor T r):=
    monotone_of_deriv_nonneg (fun r=>(hderiv r).differentiableAt) (fun r=>by rw [(hderiv r).deriv])
  have ha:Antitone (fun r=>X r*hyperFactor T r):=
    antitone_of_deriv_nonpos (fun r=>(hderiv r).differentiableAt) (fun r=>by rw [(hderiv r).deriv])
  intro r
  have e:X 0*hyperFactor T 0=X 0:=by simp [hyperFactor]
  rcases le_total r 0 with p|p
  · exact le_antisymm ((hm p).trans_eq e) (e.symm.trans_le (ha p))
  · exact le_antisymm ((ha p).trans_eq e) (e.symm.trans_le (hm p))

theorem hyper_stays_positive {T X:ℝ→ℝ}
    (ht:∀r,|T r|<1)(hc:Continuous T)
    (dx:∀r,HasDerivAt X (flowX (T r) (X r)) r)
    (h0:0<X 0):∀r,0<X r:=by
  intro r
  have e:=hyper_integrating_factor ht hc dx r
  have h:0<hyperFactor T r:=exp_pos _
  exact pos_of_mul_pos_left (e.symm ▸ h0) h.le

#print axioms hyper_stays_positive
end AdS4CFT3.MABJM
