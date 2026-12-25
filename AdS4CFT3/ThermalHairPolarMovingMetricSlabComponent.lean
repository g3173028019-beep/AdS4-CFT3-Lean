import AdS4CFT3.ThermalHairPolarMovingSlabIsometricRebase
import AdS4CFT3.ThermalHairPolarMellinGeometry

/-! Literal physical metric component values after moving-radius translation.
No original background-specific dependency is needed for this exact old
HorizonMetric exterior identity. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R a k:ℝ} {d s:ℝ→ℝ}

def movingMetricSlabComponent (G:HorizonMetric R (R+a) k d s) (i:Fin 4):SlabPath R (R+a):=
  ![G.speed,G.speedPrime,G.densitySlope,G.normalInverse] i

theorem movingMetricSlabComponent_exterior (G:HorizonMetric R (R+a) k d s)
    (pos:∀r>R,0<s r) (i:Fin 4) (t:Icc (0:ℝ) a) (tp:0<t.val):
    movingSlabPullback R a (movingMetricSlabComponent G i) t=
      ((![s (R+t.val),deriv s (R+t.val),deriv d (R+t.val)/d (R+t.val),t.val/s (R+t.val)]:Fin 4→ℝ) i:ℂ):=by
  let r:=(movingSlabHomeomorph R a) t
  have hr:R<r.val:=by change R<R+t.val;linarith
  obtain ⟨S,D,L,N⟩:=G.exterior r hr
  have sn:(s r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (pos _ hr).ne'
  fin_cases i
  · exact S
  · exact D
  · change G.densitySlope r=((deriv d r/d r:ℝ):ℂ)
    rw [Complex.ofReal_div]
    exact L
  · change G.normalInverse r=((t.val/s r:ℝ):ℂ)
    rw [Complex.ofReal_div]
    apply (eq_div_iff sn).mpr
    calc G.normalInverse r*(s r:ℂ)=((r.val-R:ℝ):ℂ):=N
         _=(t.val:ℂ):=by change ((R+t.val-R:ℝ):ℂ)=(t.val:ℂ);push_cast;ring

#print axioms movingMetricSlabComponent_exterior
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
