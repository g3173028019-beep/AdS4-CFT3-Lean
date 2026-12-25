import AdS4CFT3.ThermalHairBaldPolarEulerTraces
import AdS4CFT3.ThermalHairBaldPolarFundamentalMode
import AdS4CFT3.ThermalHairSchwarzPolarAnalyticChart

/-!
# A driven nonuniform Einstein stress tensor from the actual two beta integrals

No choice of metric counterterm data is supplied: shoot the explicit
solution from an ordinary radius on f=r²−1 and obtain its five strong
asymptotic traces. The two beta integrals then fix its actual metric
source and every nonlocal Brown–York readout. The explicit z² in the
shear cancels against the momentum piece in the Codazzi pressure. This
yields λ(λ+2) times one common gamma quotient, retaining the compact
curvature shift rather than a planar wave number. All expressions here
are the geometric stress coefficients; the EH normalization is separate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
open AdS4CFT3.Scalar.Thermal Set Filter Complex Window FiniteTransfer
open scoped Topology

theorem derive_full_trace {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (zn : z≠0) :
    ∃m h j : ℂ,MetricTrace z (metric lam z) m h j :=by
  have ra:(1:ℝ)<2:=by norm_num
  have hot:(1:ℝ)<3*1^2:=by norm_num
  let H:=Schwarz.exactExterior zero_lt_one hot ra 0
  let v:ℂ→Cell:=fun _=>metric lam z 2
  have eq: OnShell 1 (reField (fun _=>1)) (reField (Schwarz.f 1)) (reField (Schwarz.drift 1))
      (reField (fun _=>0)) (reField (fun _=>quarticPrime 0 0)) (reField (fun _=>quarticHessian 0 0))
      (0:ℂ) (lam:ℂ) z (metric lam z) :=by
    have o:reField (fun _ : ℝ=>1)=(fun _ : ℝ=>(1:ℂ)):=by funext r;simp [reField]
    have x:reField (fun _ : ℝ=>0)=(fun _ : ℝ=>(0:ℂ)):=by funext r;simp [reField]
    have t:reField (fun _ : ℝ=>quarticPrime 0 0)=(fun _ : ℝ=>(0:ℂ)):=by funext r;norm_num [reField,quarticPrime]
    have u:reField (fun _ : ℝ=>quarticHessian 0 0)=(fun _ : ℝ=> -(9/4:ℂ)):=by funext r;norm_num [reField,quarticHessian]
    have f:reField (Schwarz.f 1)=speed:=by funext r;simp [reField,Schwarz.f,Schwarz.mass,speed,Bald.f]
    have d:reField (Schwarz.drift 1)=(fun r : ℝ=>2*(r:ℂ)):=by funext r;simp [reField,Schwarz.drift,Schwarz.mass]
    rw [o,x,t,u,f,d];exact on_shell lp zp zn 0 (fun _=> -(9/4:ℂ))
  have T:=H.boundaries_at_center (γ:=0) (lam:=lam) ra (Schwarz.physical_density zero_lt_one hot ra 0)
    (Schwarz.physical_rates 1) (v:=v) (analyticAt_const) rfl eq (μ:=1) zero_lt_one
  exact ⟨_,_,_,T.1⟩

theorem stress_identification {lam : ℝ} {z m h j : ℂ} (lp : 0<lam) (zp : 0≤z.re) (zn : z≠0)
    (T : MetricTrace z (metric lam z) m h j) :
    (1+(lam:ℂ)/2)*m= -BUV lam z ∧ boundaryMaster z h j=AUV lam z ∧
    h=(4*z^2+2*(lam:ℂ))*AUV lam z/((lam:ℂ)+2) :=by
  let u:=ψ lam z;let p:=momentum lam z
  obtain ⟨U,P⟩:=physical_master_traces lp zp
  have ln:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  have eq:∀ᶠ r : ℝ in atTop,wave z (metric lam z) r=u r ∧ push lam z (metric lam z) r=p r:=
    (eventually_gt_atTop (1:ℝ)).mono (fun r e=>master_roundtrip (nonzero_radius e) (speed_nonzero e) ln zn ..)
  obtain ⟨b,n⟩:=boundary_inputs T zn lam
  refine ⟨tendsto_nhds_unique (n.congr' (eq.mono (fun _ j=>j.2))) P,
    tendsto_nhds_unique (b.congr' (eq.mono (fun _ j=>j.1))) U,?_⟩
  have k:=(((ratio_boundary.const_mul (4*z^2)).add_const (2*(lam:ℂ))).mul U).sub
    (((P.mul ratio_boundary).mul inverse_radius).const_mul 4)
  have rr:=k.div_const ((lam:ℂ)+2)
  simp only [mul_one,mul_zero,sub_zero] at rr
  apply tendsto_nhds_unique T.lapse (rr.congr' ?_)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r er
  dsimp [metric,reconstruct,decode,hCoeff,pack]
  field_simp [nonzero_radius er,speed_nonzero er,ln] <;> ring

structure GeometricResponse (lam : ℝ) (z m h j : ℂ) : Prop where
  source : m≠0
  shear : (h/2)/m=((2*z^2+(lam:ℂ))/4)*ratio lam z
  current : (-(j+z*h)/2)/m=(z*((lam:ℂ)+2)/4)*ratio lam z
  pressure : metricPressure lam z h j/m=((lam:ℂ)*((lam:ℂ)+2)/8)*ratio lam z
  energy : 2*metricPressure lam z h j/m=((lam:ℂ)*((lam:ℂ)+2)/4)*ratio lam z

theorem stress_per_source {lam : ℝ} {z m h j : ℂ} (lp : 0<lam) (zp : 0≤z.re) (zn : z≠0)
    (T : MetricTrace z (metric lam z) m h j) : GeometricResponse lam z m h j :=by
  obtain ⟨M,J,H⟩:=stress_identification lp zp zn T
  obtain ⟨_,bn,r⟩:=exact_UV_ratio lp zp
  have mn:m≠0:=by intro e;rw [e,mul_zero] at M;exact neg_ne_zero.mpr bn M.symm
  have ln:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  have q:AUV lam z= -ratio lam z/2*BUV lam z:=(div_eq_iff bn).mp r
  have b:BUV lam z= -(1+(lam:ℂ)/2)*m:=by linear_combination (norm:=ring) M
  have j₀:-(j+z*h)/2=z*AUV lam z:=by
    rw [←J];dsimp [boundaryMaster];field_simp [zn] <;> ring
  have h₀:h=((2*z^2+(lam:ℂ))/2)*ratio lam z*m:=by
    rw [H,q,b];field_simp [ln] <;> ring
  have j₁:-(j+z*h)/2=(z*((lam:ℂ)+2)/4)*ratio lam z*m:=by rw [j₀,q,b];ring
  refine ⟨mn,?_,?_,?_,?_⟩
  · rw [h₀];field_simp [mn] <;> ring
  · rw [j₁];field_simp [mn] <;> ring
  · unfold metricPressure;rw [j₁,h₀];field_simp [mn] <;> ring
  · unfold metricPressure;rw [j₁,h₀];field_simp [mn] <;> ring

theorem actual_stress {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (zn : z≠0) :
    ∃m h j : ℂ,MetricTrace z (metric lam z) m h j ∧ GeometricResponse lam z m h j :=by
  obtain ⟨m,h,j,t⟩:=derive_full_trace lp zp zn
  exact ⟨m,h,j,t,stress_per_source lp zp zn t⟩

#print axioms actual_stress
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
