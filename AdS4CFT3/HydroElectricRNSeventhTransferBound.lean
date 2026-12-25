import AdS4CFT3.HydroElectricRNSixthPressureCoefficient

/-!
# Uniform remainder after the sixth physical retarded coefficient

A little-o sixth-order remainder is not enough to integrate the density
ω⁴Δρ minus its limiting constant. Here the *bounded* fifth-order error
in the true normalized radial current yields an O(|s|⁻⁷) remainder after
Robin source division. No seventh coefficient, and no uncontrolled
interchange of a radial expansion and a spectral integral, is needed.
-/
noncomputable section
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer

def masterHead (a k m t : ℂ) := -k-m*t+k^2/2*t^2+3*k*m/4*t^3-(3*k^3/8+a*k)*t^4

def sixthSlope (B k m a t : ℂ) := (16*B*a*m-6*B*k^2*m+8*a*k^2+3*k^4)/16+
  t*(B*k*(4*k^3+3*m^2)/16+t*(-B*a*k*m+t*(B*k*(8*a-k^2)*(8*a+3*k^2)/64)))

def withCurrentError (a k m t h : ℂ) := localCurrent a k m t+currentFourth a k m*t^4+t^5*h

def denominatorSlope (B a k m t h : ℂ) := B+k/2*t-B*t*withCurrentError a k m t h

def seventhResidual (B a k m t h : ℂ) := sixthSlope B k m a t+B*masterHead a k m t*currentFourth a k m+
  (k+B*masterJet a k m t)*h-modalSixth a k m*denominatorSlope B a k m t h

theorem source_decomposition (B a k m t h : ℂ) :
    reducedSource B k (withCurrentError a k m t h) t=1+t*denominatorSlope B a k m t h := by
  unfold reducedSource denominatorSlope;ring

theorem exact_seventh_residual {B a k m : ℂ} (bm : B*m=k^2/2) (sh : m^2=3*(1+a)*m+4*a*k) (t h : ℂ) :
    let w:=withCurrentError a k m t h
    reducedResponse B k m w t-reducedSource B k w t*(masterJet a k m t+modalSixth a k m*t^6)=
      t^7*seventhResidual B a k m t h := by
  let w:=withCurrentError a k m t h; let d:=denominatorSlope B a k m t h
  let M:=masterJet a k m t; let H:=masterHead a k m t; let c:=currentFourth a k m; let z:=modalSixth a k m
  have g:sixthTail B k m a t=sixthTail B k m a 0+t*sixthSlope B k m a t := by unfold sixthTail sixthSlope;ring
  have e:M=t*H := by unfold M H masterJet masterHead;ring
  have s:=physical_sixth bm sh; change sixthTail B k m a 0+k*c=z at s
  have p:=perturbed_rational bm a w t
  change reducedResponse B k m w t-reducedSource B k w t*M=_ at p
  rw [g,show w-localCurrent a k m t=c*t^4+t^5*h by unfold w withCurrentError c; abel] at p
  change reducedResponse B k m w t-reducedSource B k w t*(M+z*t^6)=_
  rw [show reducedSource B k w t=1+t*d from source_decomposition ..] at p ⊢
  change _=t^7*(sixthSlope B k m a t+B*H*c+(k+B*M)*h-z*d)
  linear_combination (norm:=ring) p + t^6*s + B*c*t^6*e

/-- For a bounded normalized remainder |h|≤A the source stays uniformly
separated from zero, not just separately along individual spectral rays. -/
theorem seventh_bound {B a k m : ℂ} (bm : B*m=k^2/2) (sh : m^2=3*(1+a)*m+4*a*k)
    {A : ℝ} (ap : 0≤A) : ∃C≥0,∃δ>0,∀t h:ℂ,‖t‖<δ → ‖h‖≤A →
    let w:=withCurrentError a k m t h
    ‖reducedResponse B k m w t/reducedSource B k w t-(masterJet a k m t+modalSixth a k m*t^6)‖≤C*‖t‖^7 := by
  let K:=Metric.closedBall (0:ℂ) 1 ×ˢ Metric.closedBall (0:ℂ) A
  have comp:IsCompact K := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  have sc:Continuous (fun z:Prod ℂ ℂ=>denominatorSlope B a k m z.1 z.2) := by unfold denominatorSlope withCurrentError localCurrent;fun_prop
  have rc:Continuous (fun z:Prod ℂ ℂ=>seventhResidual B a k m z.1 z.2) := by unfold seventhResidual sixthSlope masterHead masterJet denominatorSlope withCurrentError localCurrent;fun_prop
  obtain ⟨D,sd⟩:=comp.exists_bound_of_continuousOn sc.continuousOn
  obtain ⟨R,sr⟩:=comp.exists_bound_of_continuousOn rc.continuousOn
  let L:=1+|D|; let δ:=1/(2*L); let C:=max 0 R; have lp:0<L := by unfold L;positivity
  refine ⟨2*C,by positivity,δ,by unfold δ;positivity,?_⟩; intro t h small hh
  have dl:δ≤1 := (div_le_iff₀ (by positivity : 0<2*L)).mpr (by unfold L; linarith [abs_nonneg D])
  have mem:(t,h)∈K := ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using small.le.trans dl,by simpa [Metric.mem_closedBall,dist_zero_right] using hh⟩
  let w:=withCurrentError a k m t h; let S:=reducedSource B k w t; let P:=masterJet a k m t+modalSixth a k m*t^6
  have sd':‖denominatorSlope B a k m t h‖≤L := (sd _ mem).trans (by unfold L;linarith [le_abs_self D])
  have tiny:‖t*denominatorSlope B a k m t h‖<1/2 := by
    rw [norm_mul]; apply (mul_le_mul_of_nonneg_left sd' (norm_nonneg _)).trans_lt
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (by linarith only [(lt_div_iff₀ (show 0<2*L by positivity)).mp small] : ‖t‖*L*2<1)
  have tri:=norm_sub_le S (t*denominatorSlope B a k m t h)
  rw [show S-t*denominatorSlope B a k m t h=1 by change reducedSource B k w t-_=1; rw [source_decomposition];ring,norm_one] at tri
  have ly:1/2<‖S‖ := by linarith only [tiny,tri]
  have sn:S≠0 := norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ)<1/2) ly)
  have p:reducedResponse B k m w t-S*P=t^7*seventhResidual B a k m t h := exact_seventh_residual bm sh t h
  have alg:reducedResponse B k m w t/S-P=(reducedResponse B k m w t-S*P)/S := by rw [sub_div,mul_div_cancel_left₀ _ sn]
  change ‖reducedResponse B k m w t/S-P‖≤_; rw [alg,p,norm_div,norm_mul (t^7) _,norm_pow t 7]
  have b:‖t‖^7*‖seventhResidual B a k m t h‖≤C*‖t‖^7 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right ((sr _ mem).trans (le_max_right ..)) (pow_nonneg (norm_nonneg t) 7)
  rw [div_le_iff₀ (norm_pos_iff.mpr sn)]; apply b.trans
  calc C*‖t‖^7≤(C*‖t‖^7)*(2*‖S‖) := le_mul_of_one_le_right (by positivity) (by linarith only [ly])
       _=_ := by ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer
