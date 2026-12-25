import AdS4CFT3.MABJMGaugeKinetic
/-! Cartan SU(3) Maxwell directions have zero hypermultiplet charge
(the actual gauging K1=K2=K3, B.23), and their kinetic matrix at
both critical points is diagonal in the same section basis.
With the established AdS4 Maxwell/current and SCFT F-curvature
dictionary the ratio is independently equal to √3. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Matrix
open scoped BigOperators Topology
open Filter Set

theorem warner_flavor_factor:(1-warner)/(1+warner)=sqrt 3:=by
  have h:0<1+warner:=by linarith [warner_range.1]
  apply (div_eq_iff h.ne').mpr
  unfold warner
  nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤3)]

def gaugeFlavorQuadratic (t a b c:ℝ):ℝ:=
    -periodImag (sectionRoot t) (sections t) 1 1*a^2
    -periodImag (sectionRoot t) (sections t) 2 2*b^2
    -periodImag (sectionRoot t) (sections t) 3 3*c^2

theorem gauge_flavor_form {t:ℝ}(h:|t|<1)(a b c:ℝ):
    gaugeFlavorQuadratic t a b c=(1-t)/(1+t)*chargeNorm a b c:=by
  unfold gaugeFlavorQuadratic chargeNorm
  have e1:=flavor_coupling h (i:=1) (by decide)
  have e2:=flavor_coupling h (i:=2) (by decide)
  have e3:=flavor_coupling h (i:=3) (by decide)
  linarith [congrArg (fun z:ℝ=>z*a^2) e1,congrArg (fun z:ℝ=>z*b^2) e2,congrArg (fun z:ℝ=>z*c^2) e3]

theorem gauge_uv_exact (a b c:ℝ):gaugeFlavorQuadratic 0 a b c=chargeNorm a b c:=by
  rw [gauge_flavor_form (by norm_num)];norm_num

theorem gauge_ir_exact (a b c:ℝ):gaugeFlavorQuadratic warner a b c=sqrt 3*chargeNorm a b c:=by
  rw [gauge_flavor_form (abs_lt.mpr ⟨warner_range.1,warner_range.2.trans (by norm_num)⟩),warner_flavor_factor]

theorem gauge_neutral {a b c:ℝ}(h:a+b+c=0): (0:ℝ)-a-b-c=0:=by linarith

theorem current_response_match {a b c:ℝ}(h:a+b+c=0):
    Tendsto (fun s=>(flavorTrial (1/2) (1/2) a b c s-flavorTrial (1/2) (1/2) a b c 0)/s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-gaugeFlavorQuadratic 0 a b c)) ∧
    Tendsto (fun s=>(flavorTrial (1/3) 1 a b c s-flavorTrial (1/3) 1 a b c 0)/s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-gaugeFlavorQuadratic warner a b c)):=by
  rw [gauge_uv_exact,gauge_ir_exact]
  exact ⟨UV_flavor_response h,by simpa [neg_mul] using IR_flavor_response h⟩

#print axioms current_response_match
end AdS4CFT3.MABJM
