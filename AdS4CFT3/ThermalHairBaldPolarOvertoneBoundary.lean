import AdS4CFT3.ThermalHairBaldPolarOvertoneHorizon
import AdS4CFT3.ThermalHairBaldPolarFundamentalMode
import AdS4CFT3.ThermalHairPolarSpectralEndTransfers

/-!
# Einstein boundary metric and nonvanishing stress for every even overtone

The regular-even polynomial has no linear term at x=0; its second
derivative is fixed by the Gauss equation. This determines the actual
subleading metric and current for every mode. In particular the
solutions do not just satisfy an arbitrarily chosen master boundary
condition: the source of the boundary conformal metric vanishes and
the renormalized momentum density is nonzero. This constructs the whole
even tower, not a completeness theorem for all quasinormal frequencies.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Overtone
open Set Filter Complex
open scoped Topology

def boundarySlope (lam z : ℂ) := -(lam+z^2)
def boundaryH (lam z : ℂ) :=(4*z^2+2*lam)/(lam+2)
def boundaryJ (lam z : ℂ) :=4*z*(boundarySlope lam z-1)/(lam+2)

theorem curvature_at_zero (n : ℕ) {lam z : ℂ} (root : (z+2*n)*(z+2*n+1)+lam=0) :
    2*(kernel n z).derivative.eval 0=lam+z*(z+1) := by
  have e:=Gegenbauer n root 0
  rw [(regular_zero n z).1] at e
  simpa [radialDD,sub_eq_zero] using e

theorem first_normal_falloff (n : ℕ) {lam z : ℂ} (root : (z+2*n)*(z+2*n+1)+lam=0) :
    Tendsto (fun r : ℝ=>(r:ℂ)*masterMomentum n z r) atTop (𝓝 (boundarySlope lam z)) := by
  have I:Tendsto x atTop (𝓝 0):=inverse_radius
  have P:=((kernel n z).derivative.hasDerivAt (0:ℂ)).continuousAt.tendsto
  have D:Tendsto (fun r=>(kernel n z).derivative.eval ((x r)^2)) atTop
      (𝓝 ((kernel n z).derivative.eval 0)):=P.comp (by simpa using I.pow 2)
  have F:Tendsto (fun r=>radial n z (x r)) atTop (𝓝 1):=by
    rw [←(regular_zero n z).1];exact (complex_jets n z 0).1.continuousAt.tendsto.comp I
  have LD:=((tendsto_const_nhds (x:=(1:ℂ))).sub (I.pow 2)).mul (D.const_mul 2)
  have k:=curvature_at_zero n root
  apply (show Tendsto (fun r=>amplitude z r*(z*radial n z (x r)-(1-(x r)^2)*
      (2*(kernel n z).derivative.eval ((x r)^2)))) atTop (𝓝 (boundarySlope lam z)) by
    convert (amplitude_infinity z).mul ((F.const_mul z).sub LD) using 2
    dsimp [boundarySlope];rw [zero_pow (by decide : 2≠0),sub_zero,one_mul,one_mul,mul_one,k];ring).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r er
  dsimp [masterMomentum,normalShape,radialD,x]
  field_simp [nonzero_radius er] <;> ring

theorem metric_trace (n : ℕ) {z lam : ℂ} (root : (z+2*n)*(z+2*n+1)+lam=0) :
    MetricTrace z (overtoneMetric n lam z) 0 (boundaryH lam z) (boundaryJ lam z) := by
  let u:=masterField n z;let p:=masterMomentum n z
  obtain ⟨uLim,pLim⟩:=master_infinity n z
  have rp:=first_normal_falloff n root
  have H:Tendsto (fun r : ℝ=>(r:ℂ)*overtoneMetric n lam z r 0) atTop (𝓝 (boundaryH lam z)):=by
    have t:=(ratio_boundary.const_mul (4*z^2)).add_const (2*lam)
    apply (show Tendsto (fun r : ℝ=>((4*z^2*((r:ℂ)^2/f r)+2*lam)*u r-
        4*(p r*((r:ℂ)^2/f r)*(r:ℂ)⁻¹))/(lam+2)) atTop (𝓝 (boundaryH lam z)) by
      simpa [boundaryH,u,p] using ((t.mul uLim).sub (((pLim.mul ratio_boundary).mul inverse_radius).const_mul 4)).div_const (lam+2)).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r er
    dsimp [overtoneMetric,reconstruct,decode,hCoeff,pack,u,p]
    field_simp [nonzero_radius er,speed_nonzero er] <;> ring
  have C:Tendsto (fun r : ℝ=>(r:ℂ)*overtoneMetric n lam z r 2) atTop
      (𝓝 (-boundaryH lam z/2)):=by
    apply (show Tendsto (fun r : ℝ=>(2*((r:ℂ)*p r)+lam*u r)/(lam+2)) atTop
      (𝓝 (-boundaryH lam z/2)) by
        convert (((rp.const_mul 2).add (uLim.const_mul lam)).div_const (lam+2)) using 2
        dsimp [boundaryH,boundarySlope];ring).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r er
    dsimp [overtoneMetric,reconstruct,decode,pack,p,u]
    field_simp [nonzero_radius er] <;> ring
  apply Window.physical_metric_trace H
  · apply (show Tendsto (fun r : ℝ=>(r:ℂ)*overtoneMetric n lam z r 2+
      ((r:ℂ)*overtoneMetric n lam z r 0)/2) atTop (𝓝 0) by
        convert C.add (H.div_const 2) using 2 <;> ring).congr'
    filter_upwards with r;ring
  · apply (show Tendsto (fun r : ℝ=>(4*z*((r:ℂ)*p r-u r))*((r:ℂ)^2/f r)/(lam+2)) atTop
        (𝓝 (boundaryJ lam z)) by
      simpa [boundaryJ,u,p] using ((((rp.sub uLim).const_mul (4*z)).mul ratio_boundary).div_const (lam+2))).congr'
    filter_upwards with r;dsimp [overtoneMetric,reconstruct,decode,pack,u,p];ring

theorem stress_normalization {lam z : ℂ} (ln : lam+2≠0) (zn : z≠0) :
    boundaryMaster z (boundaryH lam z) (boundaryJ lam z)=1 ∧
    -(boundaryJ lam z+z*boundaryH lam z)/2=z := by
  dsimp [boundaryMaster,boundaryH,boundaryJ,boundarySlope]
  constructor <;> field_simp [ln,zn] <;> ring

theorem physical_tower (n : ℕ) {lam : ℝ} {z : ℂ} (lp : 0<lam)
    (root : (z+2*n)*(z+2*n+1)+(lam:ℂ)=0) (γ : ℂ) (M : ℝ→ℂ) :
    let w:=overtoneMetric n lam z
    z.re < -(2*(n:ℝ)) ∧ Einstein M γ lam z w ∧
    Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ lam z w
      (phase z) (ingoing n lam z) (ingoing n lam z 1) ∧
    (∃c : ℂ,c≠0 ∧ Tendsto (fun r=>masterField n z r/phase z r) (𝓝[>]1) (𝓝 c)) ∧
    MetricTrace z w 0 (boundaryH lam z) (boundaryJ lam z) ∧
    boundaryMaster z (boundaryH lam z) (boundaryJ lam z)=1 ∧
    -(boundaryJ lam z+z*boundaryH lam z)/2=z ∧ z≠0 := by
  have a:(z+2*n)^2+(z+2*n)+(lam:ℂ)=0:=by linear_combination (norm:=ring) root
  have neg:=(root_conditions lp a).2.2.2
  simp only [Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,
    Complex.im_ofNat,Complex.natCast_im,zero_mul,sub_zero] at neg
  have nz:z≠0:=by intro e;rw [e,Complex.zero_re] at neg;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ln:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  obtain ⟨s,j⟩:=stress_normalization ln nz
  exact ⟨by linarith,true_overtone n ln nz root γ M,regular_at_horizon n ln nz root γ,
    nonzero_ingoing_master n lp root,metric_trace n root,s,j,nz⟩

#print axioms physical_tower
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Overtone
