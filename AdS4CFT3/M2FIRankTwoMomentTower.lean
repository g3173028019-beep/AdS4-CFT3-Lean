import AdS4CFT3.M2FIRankTwoGapConvolution
import AdS4CFT3.M2FIRankTwoCartanChart
/-! # All gap moments of the actual N=2, k=1, real-FI mirror matrix integral
The density, Weyl factor and integration variables are those of the
original minor. We use the archive's FI sign twist (−ζ), hence center
frequency p=−2ζ. No analytic continuation of a positive probability
measure is used. The oscillatory normalization is nonzero for all ζ. -/
noncomputable section
namespace AdS4CFT3.M2FIRankTwo
open AdS4CFT3.MassGas Oscillatory QuantumGas
open Real MeasureTheory Filter Set
open scoped Topology
def gapMoment (m:ℕ)(t:ℝ):ℝ:=(sech t)^(2*m)
def physicalIntegral (m:ℕ)(ζ:ℝ):ℂ:=insert ζ (gapMoment m)
def normalizedGap (m:ℕ)(ζ:ℝ):ℂ:=physicalIntegral m ζ/partition 1 2 (2*ζ)

theorem gapMoment_cont (m:ℕ):Continuous (gapMoment m):=sech_cont.pow _
theorem gapMoment_positive (m:ℕ)(t:ℝ):0<gapMoment m t:=pow_pos (sech_pos t) _
theorem gapMoment_bounded (m:ℕ)(t:ℝ):|gapMoment m t|≤1:=by
  rw [abs_of_pos (gapMoment_positive m t)]
  exact pow_le_one₀ (sech_pos t).le (sech_at_most_one t)

theorem physical_chart (m:ℕ)(ζ:ℝ):physicalIntegral m ζ=(densityScale:ℂ)*unscaled m (-2*ζ):=
  cartan_probe_pushforward ζ (gapMoment m) (gapMoment_cont m) (gapMoment_bounded m)

theorem original_denominator (ζ:ℝ):physicalIntegral 0 ζ=partition 1 2 (2*ζ):=by
  unfold physicalIntegral insert partition
  simp only [gapMoment,mul_zero,pow_zero,Complex.ofReal_one,mul_one]
  rw [show -(2*ζ)/2= -ζ by ring]

theorem first_sech_transform (p:ℝ):fourier (kernel 1) p=((π/cosh (π*p/2):ℝ):ℂ):=by
  let g (x:ℝ):ℂ:=(boltz x:ℂ)*char (p/2) x
  have he(t:ℝ):char p t*(kernel 1 t:ℂ)=2*g (2*t):=by
    have hc:char (p/2) (2*t)=char p t:=by unfold char;congr 3;ring
    have hz:kernel 1 t=2*boltz (2*t):=by simp [kernel,sech,boltz];ring
    unfold g;rw [hc,hz];push_cast;ring
  unfold fourier;simp_rw [he,integral_const_mul,Measure.integral_comp_mul_left]
  unfold g;rw [sech_transform,Complex.real_smul];norm_num;ring_nf

theorem normalization_nonzero (ζ:ℝ):partition 1 2 (2*ζ)≠0:=by
  rw [←original_denominator,physical_chart]
  apply mul_ne_zero
  · exact_mod_cast (show densityScale≠0 by unfold densityScale;positivity)
  · have h:=inserted_transform 0 (-2*ζ)
    norm_num [oddOrder] at h
    rw [show -2*ζ= -(2*ζ) by ring,h,first_sech_transform]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by exact_mod_cast
      (div_pos pi_pos (cosh_pos _)).ne') (no_FI_zero_from_logistic _))

theorem tower_base (ζ:ℝ):normalizedGap 0 ζ=1:=by
  rw [normalizedGap,original_denominator,div_self (normalization_nonzero ζ)]

theorem center_recurrence (m:ℕ)(p:ℝ):
    ((2*(m:ℂ)+2)*(2*m+3))*unscaled (m+1) p=
    ((2*(m:ℂ)+1)^2+(p:ℂ)^2)*unscaled m p:=by
  let q:=oddOrder m
  have hb:=inserted_transform m p
  have hc:=inserted_transform (m+1) p
  have hr:=exact_fourier_recurrence (odd_positive m) p
  have e:oddOrder (m+1)=oddOrder m+2:=by unfold oddOrder;omega
  rw [e] at hc
  push_cast at hc
  have nz:(oddOrder m:ℂ)≠0:=by exact_mod_cast (odd_positive m).ne'
  apply mul_left_cancel₀ nz
  change (oddOrder m:ℂ)*(_*_)=_ 
  have reorder:2*(m:ℂ)+2=(oddOrder m:ℂ)+1:=by unfold oddOrder;push_cast;ring
  have reorder':2*(m:ℂ)+3=(oddOrder m:ℂ)+2:=by unfold oddOrder;push_cast;ring
  have oddEq:2*(m:ℂ)+1=(oddOrder m:ℂ):=by unfold oddOrder;push_cast;ring
  rw [reorder,reorder',oddEq]
  linear_combination ((oddOrder m:ℂ)*((oddOrder m:ℂ)+1))*hc+
    2*fourier thermalSquare p*hr-(((oddOrder m:ℂ)^2+(p:ℂ)^2))*hb

/-- Denominator-free recurrence for the actual FI-normalized, two-eigenvalue
matrix integral. At m=0 it gives the contact (1+4ζ²)/6. -/
theorem physical_gap_tower (m:ℕ)(ζ:ℝ):
    ((2*(m:ℂ)+2)*(2*m+3))*normalizedGap (m+1) ζ=
    ((2*(m:ℂ)+1)^2+4*(ζ:ℂ)^2)*normalizedGap m ζ:=by
  have h:=center_recurrence m (-2*ζ)
  unfold normalizedGap;rw [physical_chart,physical_chart]
  push_cast at h
  linear_combination (densityScale:ℂ)/(partition 1 2 (2*ζ))*h

theorem first_physical_gap (ζ:ℝ):normalizedGap 1 ζ=(1+4*(ζ:ℂ)^2)/6:=by
  have h:=physical_gap_tower 0 ζ
  rw [tower_base] at h;norm_num at h
  linear_combination (1/6:ℂ)*h

#print axioms physical_gap_tower
#print axioms first_physical_gap
end AdS4CFT3.M2FIRankTwo
