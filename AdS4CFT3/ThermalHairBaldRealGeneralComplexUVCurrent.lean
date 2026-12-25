import AdS4CFT3.ThermalHairBaldRealGeneralComplexCurrent

/-!
# Actual strong BF endpoint of the complex original KG current

The physical original scalar current equals (f/r²) Im(conj X N)
where X is the physical BF scaled field and N the normal reading.
Using the true strong trace, the apparent logarithmic growth of X
cancels identically in the imaginary part, while the logarithmic
normal remainder is precisely what makes the limit finite. The
limit is Im(conj β α), at any positive nonextremal R.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real Complex ComplexConjugate
open scoped Topology

theorem actual_current_BF_reading {R : ℝ} {ψ : ℝ→ℂ}
    (rp : 0<R) {r : ℝ} (h : R<r):
    kgCurrent R ψ r=RealWeyl.f R r/r^2*
      (conj (Jost.bfX ψ r)*Jost.bfY ψ r).im:=by
  have p:=rp.trans h
  unfold kgCurrent Jost.momentum Jost.principal Jost.bfY Jost.bfX
  rw [weight_is_canonical p]
  have e:(3:ℂ)*((↑(r*sqrt r):ℂ)*ψ r)/2=((3/2:ℝ):ℂ)*((↑(r*sqrt r):ℂ)*ψ r):=by push_cast;ring
  rw [e]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_im,Complex.conj_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
  field_simp [p.ne']
  ring_nf;rw [sq_sqrt p.le];ring

theorem strong_BF_pair_limit {ψ : ℝ→ℂ} {α β : ℂ} (H : Jost.BFTrace ψ α β):
    Tendsto (fun r=>(conj (Jost.bfX ψ r)*Jost.bfY ψ r).im) atTop (𝓝 ((conj β*α).im)):=by
  let X:=Jost.bfX ψ
  let N:=Jost.bfY ψ
  let L:=Jost.logC
  have C:=Complex.continuous_conj.continuousAt.tendsto.comp H.response
  have D:=Complex.continuous_conj.continuousAt.tendsto.comp H.leading
  have T: Tendsto (fun r=>
      (conj (X r-α*L r)*α+conj (X r/L r)*(L r*(N r-α))).im) atTop (𝓝 ((conj β*α).im)):=by
    have j:= (C.mul_const α).add (D.mul H.slope)
    have m:=Complex.continuous_im.continuousAt.tendsto.comp j
    simpa [X,N,L,Function.comp_def] using m
  apply T.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
  have n:((Real.log r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.log_pos h).ne'
  dsimp [L]
  have e:conj (X r-α*Jost.logC r)*α+conj (X r/Jost.logC r)*(Jost.logC r*(N r-α))=
      conj (X r)*N r-conj α*α*Jost.logC r:=by
    unfold Jost.logC
    rw [map_sub,map_mul,map_div₀,Complex.conj_ofReal]
    field_simp [n] <;> ring
  change (conj (X r-α*Jost.logC r)*α+conj (X r/Jost.logC r)*(Jost.logC r*(N r-α))).im=(conj (X r)*N r).im
  rw [e,Complex.sub_im]
  have a:(conj α*α*Jost.logC r).im=0:=by
    unfold Jost.logC
    simp only [Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [a,sub_zero]

theorem actual_current_BF_limit {R : ℝ} {ψ : ℝ→ℂ} {α β : ℂ}
    (rp : 0<R) (H : Jost.BFTrace ψ α β):
    Tendsto (kgCurrent R ψ) atTop (𝓝 ((conj β*α).im)):=by
  have T: Tendsto (fun r=>RealWeyl.f R r/r^2*(conj (Jost.bfX ψ r)*Jost.bfY ψ r).im)
      atTop (𝓝 ((conj β*α).im)):=by
    simpa using (RealWeyl.speed_relative_limit R).mul (strong_BF_pair_limit H)
  apply T.congr'
  filter_upwards [eventually_gt_atTop R] with r h
  exact (actual_current_BF_reading rp h).symm

#print axioms actual_current_BF_reading
#print axioms actual_current_BF_limit
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
