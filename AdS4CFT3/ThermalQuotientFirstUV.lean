import AdS4CFT3.ThermalQuotientFirstFlux
/-! The BF inverse-log counterterm and radial surface charge combine
into the *finite* work term −β δα. The logarithmic flux remainder times
one logarithm must vanish; leading falloffs alone do not suffice. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
def qBCSum (Q L X Y Z:ℝ):ℝ:=Q*(Y-3*X/2)*Z+(3/2-1/L)*X*Z
lemma qBCSum_split (Q X Y Z α:ℝ){L:ℝ}(A:L≠0):
    qBCSum Q L X Y Z=(L*(Y-α)-(X-α*L))*(Z/L)+((Q-1)*L^2)*((Y-3*X/2)/L)*(Z/L):=by
  unfold qBCSum;field_simp[A] <;> ring
lemma qBC_limit {ι:Type*}{l:Filter ι}{L X Y Z Q:ι→ℝ}{α β δ:ℝ}
    (H:Tendsto L l atTop)(B:Tendsto (fun i=>X i-α*L i) l (𝓝 β))
    (F:Tendsto (fun i=>L i*(Y i-α)) l (𝓝 0))(D:Tendsto (fun i=>Z i/L i) l (𝓝 δ))
    (G:Tendsto (fun i=>(Q i-1)*L i^2) l (𝓝 0)):
    Tendsto (fun i=>qBCSum (Q i) (L i) (X i) (Y i) (Z i)) l (𝓝 (-β*δ)):=by
  have I:=tendsto_inv_atTop_zero.comp H;have NZ:∀ᶠ i in l,L i≠0:=H.eventually (eventually_ne_atTop 0)
  have X0:Tendsto (fun i=>X i/L i) l (𝓝 α):=by
    apply (show Tendsto (fun i=>(X i-α*L i)*(L i)⁻¹+α) l (𝓝 α) by simpa only[mul_zero,zero_add,Function.comp_apply] using (B.mul I).add_const α).congr'
    filter_upwards[NZ] with i N;field_simp[N] <;> ring
  have Y0:Tendsto (fun i=>(Y i-3*X i/2)/L i) l (𝓝 (-(3*α/2))):=by
    have J:=(((F.mul I).add_const α).mul I).sub ((X0.const_mul 3).div_const 2)
    apply (show Tendsto (fun i=>(L i*(Y i-α)*(L i)⁻¹+α)*(L i)⁻¹-3*(X i/L i)/2) l (𝓝 (-(3*α/2))) by simpa only[mul_zero,zero_add,zero_sub,Function.comp_apply] using J).congr'
    filter_upwards[NZ] with i N;field_simp[N] <;> ring
  have K:=((F.sub B).mul D).add ((G.mul Y0).mul D)
  apply (show Tendsto (fun i=>(L i*(Y i-α)-(X i-α*L i))*(Z i/L i)+((Q i-1)*L i^2)*((Y i-3*X i/2)/L i)*(Z i/L i)) l (𝓝 (-β*δ)) by simpa only[zero_sub,zero_mul,add_zero] using K).congr'
  filter_upwards[NZ] with i N using (qBCSum_split _ _ _ _ α N).symm
def qRadBF (v:ℝ→ℝ)(r:ℝ):ℝ:=r^(3/2:ℝ)*v r
def qRadBFY (v:ℝ→ℝ)(r:ℝ):ℝ:=3*qRadBF v r/2+r*r^(3/2:ℝ)*deriv v r
def qRadLog (μ r:ℝ):ℝ:=Real.log (r/μ)
def qVarMassCut (μ γ:ℝ)(φ dm w:ℝ→ℝ)(r:ℝ):ℝ:=dm r/γ+(3/2-1/qRadLog μ r)*qRadBF φ r*qRadBF w r
lemma qRadForm_split (μ:ℝ){γ r:ℝ}(Y:γ≠0)(P:0<r)(M χ φ dm w:ℝ→ℝ):
    qVarMassCut μ γ φ dm w r=Real.exp (χ r)*qFirstFlux γ M χ φ dm w r/γ+
    qBCSum (qAF M r/r^2) (qRadLog μ r) (qRadBF φ r) (qRadBFY φ r) (qRadBF w r):=by
  have A:(r^(3/2:ℝ))^2=r^3:=by rw[←Real.rpow_mul_natCast P.le];norm_num
  have K:(qAF M r/r^2)*(qRadBFY φ r-3*qRadBF φ r/2)*qRadBF w r=r^2*qAF M r*deriv φ r*w r:=by
    unfold qRadBFY;rw[show 3*qRadBF φ r/2+r*r^(3/2:ℝ)*deriv φ r-3*qRadBF φ r/2=r*r^(3/2:ℝ)*deriv φ r by ring,qRadBF]
    field_simp[P.ne'];linear_combination (norm:=ring_nf) (qAF M r*deriv φ r*w r)*A
  unfold qVarMassCut qBCSum;rw[K,qFirstFlux,qKGSurface,Real.exp_neg]
  have E:=Real.exp_ne_zero (χ r)
  field_simp[Y,E] <;> ring
theorem first_mass_at_infinity {μ γ R α β δ J:ℝ}(U:0<μ)(Y:γ≠0){M χ φ dm w:ℝ→ℝ}
    (S:∀r,R<r→qFirstFlux γ M χ φ dm w r=J)
    (C:Tendsto χ atTop (𝓝 0))
    (B:Tendsto (fun r=>qRadBF φ r-α*qRadLog μ r) atTop (𝓝 β))
    (F:Tendsto (fun r=>qRadLog μ r*(qRadBFY φ r-α)) atTop (𝓝 0))
    (D:Tendsto (fun r=>qRadBF w r/qRadLog μ r) atTop (𝓝 δ))
    (G:Tendsto (fun r=>(qAF M r/r^2-1)*(qRadLog μ r)^2) atTop (𝓝 0)):
    Tendsto (qVarMassCut μ γ φ dm w) atTop (𝓝 (J/γ-β*δ)):=by
  have L:Tendsto (qRadLog μ) atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const U)
  have H:=qBC_limit L B F D G
  have K:=(((Real.continuous_exp.continuousAt.tendsto.comp C).mul_const J).div_const γ).add H
  apply (show Tendsto (fun r=>Real.exp (χ r)*J/γ+qBCSum (qAF M r/r^2) (qRadLog μ r) (qRadBF φ r) (qRadBFY φ r) (qRadBF w r)) atTop (𝓝 (J/γ-β*δ)) by convert K using 1 <;> first|rfl|norm_num <;> ring_nf).congr'
  filter_upwards[eventually_gt_atTop R,eventually_gt_atTop (0:ℝ)] with r A P
  rw[←S r A];exact (qRadForm_split μ Y P M χ φ dm w).symm
#print axioms first_mass_at_infinity
end
end AdS4CFT3.Scalar.Thermal
