import AdS4CFT3.MABJMHypUV
/-! The z=e^{-r} UV jets dictated by the actual bulk interactions.
For boundary data t=a z+b z² and y=c z+d z², the dimensionless
BPS residuals vanish to second order precisely for b=−a²+c²/2
and d=3ac. This is a necessary matching condition on such jets,
not an assertion of full nonperturbative shooting existence. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

def uvJet (a b z:ℝ):ℝ:=a*z+b*z^2

theorem uvJet_deriv (a b:ℝ):HasDerivAt (uvJet a b) a 0:=by
  have h:=((hasDerivAt_id' (0:ℝ)).const_mul a).fun_add (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul b)
  convert h using 1 <;> first | rfl | simp

def vecResidual (a b c d z:ℝ):ℝ:=
  flowT (uvJet a b z) ((uvJet c d z)^2)+a*z+2*b*z^2

def hypResidual (a b c d z:ℝ):ℝ:=
  flowY (uvJet a b z) (uvJet c d z)+c*z+2*d*z^2

theorem vec_residual_limit (a b c d:ℝ):
    Tendsto (fun z=>vecResidual a b c d z/z^2) (𝓝[≠] (0:ℝ)) (𝓝 (a^2-c^2/2+b)):=by
  have hh:=vec_quadratic_limit (T:=uvJet a b) (Y:=uvJet c d)
    (by simp [uvJet]) (by simp [uvJet]) (uvJet_deriv a b) (uvJet_deriv c d)
  apply (hh.add tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h:z≠0:=by simpa using hz
  unfold vecResidual uvJet
  field_simp [h]
  ring

theorem hyp_residual_limit (a b c d:ℝ):
    Tendsto (fun z=>hypResidual a b c d z/z^2) (𝓝[≠] (0:ℝ)) (𝓝 (-3*a*c+d)):=by
  have hh:=hyp_quadratic_limit (T:=uvJet a b) (Y:=uvJet c d)
    (by simp [uvJet]) (by simp [uvJet]) (uvJet_deriv a b) (uvJet_deriv c d)
  apply (hh.add tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h:z≠0:=by simpa using hz
  unfold hypResidual uvJet
  field_simp [h]
  ring

theorem physical_uv_coefficients (a b c d:ℝ):
    (Tendsto (fun z=>vecResidual a b c d z/z^2) (𝓝[≠] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun z=>hypResidual a b c d z/z^2) (𝓝[≠] (0:ℝ)) (𝓝 0))
      ↔ b= -a^2+c^2/2 ∧ d=3*a*c:=by
  constructor
  · rintro ⟨h₁,h₂⟩
    have e₁:=tendsto_nhds_unique (vec_residual_limit a b c d) h₁
    have e₂:=tendsto_nhds_unique (hyp_residual_limit a b c d) h₂
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    have e₁:a^2-c^2/2+(-a^2+c^2/2)=0:=by ring
    have e₂: -3*a*c+3*a*c=0:=by ring
    constructor
    · convert vec_residual_limit a (-a^2+c^2/2) c (3*a*c) using 2 <;> ring
    · simpa only [e₂] using hyp_residual_limit a (-a^2+c^2/2) c (3*a*c)

#print axioms physical_uv_coefficients
end AdS4CFT3.MABJM
