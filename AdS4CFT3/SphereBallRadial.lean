import AdS4CFT3.SphereAngularTransfer
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Projected field equation of the actual regular spherical Witten solution.
The radial derivative crosses the compact angular integral twice, while the
angular Laplacian is transferred by its endpoint-vanishing Wronskian. -/
namespace AdS4CFT3.Scalar.SphereFlow
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

private abbrev Kt:=Icc (0:ℝ) π
private abbrev Ur:=Ioo (0:ℝ) 1
private def wAngle (l:ℕ)(x:ℝ):ℝ:=2/(π*((l:ℝ)+1))*sin (((l:ℝ)+1)*x)*sin x
private def radInt (G:ℝ→ℝ→ℝ)(r:ℝ):ℝ:=∫x in Kt,G r x
private def rp (G:ℝ→ℝ→ℝ)(r x:ℝ):ℝ:=deriv (fun y=>G y x) r

private theorem angularLinear_eq (l:ℕ)(f:ℝ→ℝ):angularLinear l f=∫x in Kt,wAngle l x*f x:=by
  unfold angularLinear;rw[←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le pi_pos.le,integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae;filter_upwards with x;unfold wAngle;ring

private theorem rjet {G:ℝ→ℝ→ℝ}(h:ContDiffOn ℝ 1 G.uncurry (Ur ×ˢ Kt)){r:ℝ}(hr:r∈Ur):
    deriv (radInt G) r=radInt (rp G) r:=by
  have F:=hasFDerivAt_integral_of_contDiffOn (𝕜:=ℝ) (μ:=volume) (f:=G) (isOpen_Ioo.mem_nhds hr) (isCompact_Icc (a:=(0:ℝ)) (b:=π)) isCompact_Icc.measure_lt_top.ne (Subset.rfl : Kt⊆Kt) h
  have C:ContinuousOn (fun p:ℝ×ℝ=>fderiv ℝ (fun y=>G y p.2) p.1) (Ur ×ˢ Kt):=((h.fderiv_left (n:=0) isOpen_Ioo).continuousOn)
  have J:IntegrableOn (fun x=>fderiv ℝ (fun y=>G y x) r) Kt:=(ContinuousOn.uncurry_left (f:=fun a x=>fderiv ℝ (fun y=>G y x) a) r hr C).integrableOn_compact isCompact_Icc
  change deriv (fun u=>∫x in Kt,G u x) r=_
  rw[F.hasDerivAt.deriv,ContinuousLinearMap.integral_apply J];rfl

private theorem radial_jets {G:ℝ→ℝ→ℝ}(h:ContDiffOn ℝ 2 G.uncurry (Ur ×ˢ Kt)){r:ℝ}(hr:r∈Ur):
    deriv (radInt G) r=radInt (rp G) r ∧ deriv (deriv (radInt G)) r=radInt (rp (rp G)) r ∧
    IntegrableOn (G r) Kt ∧ IntegrableOn (rp G r) Kt ∧ IntegrableOn (rp (rp G) r) Kt:=by
  have C:ContDiffOn ℝ 1 (rp G).uncurry (Ur ×ˢ Kt):=(h.fderiv_left (n:=1) isOpen_Ioo).clm_apply contDiffOn_const
  have D:ContDiffOn ℝ 0 (rp (rp G)).uncurry (Ur ×ˢ Kt):=(C.fderiv_left (n:=0) isOpen_Ioo).clm_apply contDiffOn_const
  have E:deriv (radInt G) =ᶠ[𝓝 r] radInt (rp G):=(show ∀ᶠ q in 𝓝 r,q∈Ur from isOpen_Ioo.mem_nhds hr).mono fun q hq=>rjet (h.of_le (by norm_num)) hq
  exact ⟨E.self_of_nhds,E.deriv_eq.trans (rjet C hr),(h.continuousOn.uncurry_left r hr).integrableOn_compact isCompact_Icc,(C.continuousOn.uncurry_left r hr).integrableOn_compact isCompact_Icc,(D.continuousOn.uncurry_left r hr).integrableOn_compact isCompact_Icc⟩

private theorem nonzeroB {r:ℝ}(hr:r∈Ur):1-r^2≠0:=by
  have P:=mul_pos (sub_pos.mpr hr.2) (show 0<1+r by linarith[hr.1]);nlinarith

private theorem theta_smooth (d:ℝ)(l:ℕ):
    ContDiffOn ℝ 2 (fun p:ℝ×ℝ=>wAngle l p.2*ballPoint d p.1 (cos p.2)) (Ur ×ˢ Kt):=by
  apply ContDiffOn.mul
  · unfold wAngle;fun_prop
  · apply ContDiffOn.rpow_const_of_ne
    · unfold horo;apply ContDiffOn.div (by fun_prop) (by fun_prop)
      intro p hp;exact nonzeroB hp.1
    · intro p hp;exact (horo_positive hp.1.1 hp.1.2 (cos_le_one p.2)).ne'

private theorem theta_profile_smooth (d:ℝ){r:ℝ}(hr:r∈Ur)(x:ℝ):
    ContDiffAt ℝ 2 (ballPoint d r) (cos x):=by
  apply ContDiffAt.rpow_const_of_ne
  · unfold horo;fun_prop
  · exact (horo_positive hr.1 hr.2 (cos_le_one x)).ne'

/-- Genuine unit-radius radial Klein–Gordon equation for arbitrary m²L². -/
def sphericalKG (mu:ℝ)(l:ℕ)(u:ℝ→ℝ)(r:ℝ):ℝ:=(ballX r)^2*(deriv (deriv u) r+3/r*deriv u r-(l:ℝ)*(l+2)/r^2*u r)+2*ballX r*r*deriv u r-mu*u r

set_option maxHeartbeats 900000 in
theorem angularMode_KG (d:ℝ)(l:ℕ){r:ℝ}(hr:0<r)(hR:r<1):
    sphericalKG (d*(d-3)) l (angularMode d l) r=0:=by
  let G:=fun a x:ℝ=>wAngle l x*ballPoint d a (cos x)
  let A:ℝ:=(ballX r)^2
  let B:ℝ:=(ballX r)^2*3/r+2*ballX r*r
  let C:ℝ:= -(ballX r)^2*(l:ℝ)*(l+2)/r^2-d*(d-3)
  have hj:=radial_jets (G:=G) (theta_smooth d l) (show r∈Ur from ⟨hr,hR⟩)
  obtain ⟨j1,j2,i0,i1,i2⟩:=hj
  have M:angularMode d l=radInt G:=funext fun a=>angularLinear_eq l _
  have P:∀x:ℝ,A*rp (rp G) r x+B*rp G r x+C*G r x=
      (-(ballX r)^2/r^2)*(wAngle l x*(sphericalL (ballPoint d r) (cos x)+(l:ℝ)*(l+2)*ballPoint d r (cos x))):=by
    intro x;have kg:=ballPoint_KG d hr hR (cos_le_one x)
    unfold ballLap at kg;dsimp only[A,B,C,rp,G,sphericalL]
    simp only[deriv_const_mul_field',deriv_const_mul_field]
    linear_combination wAngle l x*kg
  have E:=integral_congr_ae (μ:=volume.restrict Kt) (Eventually.of_forall P)
  rw[integral_const_mul,←angularLinear_eq,angular_defect_zero l _ (theta_profile_smooth d ⟨hr,hR⟩),mul_zero] at E
  have T:(∫x in Kt,A*rp (rp G) r x+B*rp G r x+C*G r x)=A*radInt (rp (rp G)) r+B*radInt (rp G) r+C*radInt G r:=by
    have S:=integral_add ((i2.const_mul A).add (i1.const_mul B)) (i0.const_mul C)
    simp only[Pi.add_apply] at S
    rw[S,integral_add (i2.const_mul A) (i1.const_mul B),integral_const_mul,integral_const_mul,integral_const_mul];rfl
  rw[T] at E
  rw[M];unfold sphericalKG;rw[j1,j2]
  dsimp only[A,B,C] at E;linear_combination E

/-- One mode has a proved interior equation *and* both absolute asymptotic data;
the radial eigenproblem, not only a boundary convolution, is formally connected. -/
theorem sphere_scalar_correspondence {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):
    (∀ r : ℝ, (0 < r) → (r < 1) → sphericalKG (d*(d-3)) l (angularMode d l) r=0) ∧
    (∀ z : ℝ, (0 < z) → z^d*ballHarmonic d l z=angularMode d l (radius z)) ∧
    Tendsto (unitBallMode d l) (𝓝[>]0) (𝓝 1) ∧
    Tendsto (fun z:ℝ=> -z^(2*d-2)*deriv (unitBallMode d l) z) (𝓝[>]0)
      (𝓝 ((2:ℝ)^(2*d-2)*Gamma (d-1/2)/Gamma (3/2-d)*Gamma ((l:ℝ)+3-d)/Gamma ((l:ℝ)+d))) :=
  ⟨fun _ hr hR=>angularMode_KG d l hr hR,fun _ hz=>ballHarmonic_projection d l hz,unitBallMode_trace hd hD l,full_ball_scattering hd hD l⟩

#print axioms sphere_scalar_correspondence
end
end AdS4CFT3.Scalar.SphereFlow
