import AdS4CFT3.ThermalHairPolarDynamicMixedUVRates

/-!
# Mixed Robin imaginary energy of the actual scalar master coordinate

The nonzero logarithmic source changes the real boundary energy,
but the physically relevant imaginary energy for spectral reality
is unchanged by a real counterterm. Exact metric corrections in W
and Π_W vanish in this imaginary limit. The surviving limit is
2γ Im(conj β α), so real double-trace β=κ α gives zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Filter
open scoped Topology

theorem scalar_master_energy_split (r:ℝ) (d s Z p b γ lam z weight:ℂ) (w:Cell)
    (rn:r≠0) (wn:weight≠0) (real:conj weight=weight) (eq:weight^2=(r:ℂ)^3):
    let u:=read r s p z w
    let X:=weight*w 3
    let N:=weight*((3/2)*w 3+w 4/((r:ℂ)*s))
    let K:=formK r d s Z p γ lam
    let D:=formD r d s Z p b γ lam
    s≠0 →
    conj u.scalar*(scalarMomentum r d s Z p b γ lam u+3*γ*(r:ℂ)*s*u.scalar)=
      conj (weight*u.scalar)*(K*(s/(r:ℂ)^2)*N+(3*γ-(3/2)*K)*(s/(r:ℂ)^2)*X)-
        conj ((r:ℂ)*u.scalar)*(D/(r:ℂ)^2*((r:ℂ)*w 2)+3*γ*((r:ℂ)*w 2*(p*s))):=by
  dsimp only
  intro sn
  rw [map_mul,map_mul,real,Complex.conj_ofReal]
  dsimp only [read,scalarMomentum]
  field_simp [Complex.ofReal_ne_zero.mpr rn,wn,sn]
  ring_nf
  rw [eq]
  ring

theorem mixed_scalar_weighted_pairs {d s Z p log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:LogBoundaryWeight log weight) {z h j α β:ℂ} {w:ℝ→Cell}
    (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w α β):
    let W:=fun r:ℝ=>(read r (s r) (p r) z (w r)).scalar
    Tendsto (fun r=>(conj (weight r*W r)*fieldN weight s w r).im) atTop (𝓝 ((conj β*α).im)) ∧
    Tendsto (fun r=>(conj (weight r*W r)*fieldX weight w r).im) atTop (𝓝 0):=by
  dsimp only
  let W:=fun r:ℝ=>(read r (s r) (p r) z (w r)).scalar
  let E:=metricMatterError weight p w
  have Eq(r:ℝ):weight r*W r=fieldX weight w r-E r:=by
    dsimp [W,read,fieldX,E,metricMatterError];ring
  obtain ⟨H,J⟩:=mixed_BF_metric_error G L M
  have N:=strong_BF_normal_limit L.toBoundaryWeight BF
  have X:=BF.scaled L.toBoundaryWeight.toScale
  have Ec:Tendsto (fun r=>conj (E r)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,map_zero] using (Complex.continuous_conj.tendsto (0:ℂ)).comp H
  have Jc:Tendsto (fun r=>conj (log r*E r)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,map_zero] using (Complex.continuous_conj.tendsto (0:ℂ)).comp J
  have Nerr:Tendsto (fun r=>conj (E r)*fieldN weight s w r) atTop (𝓝 0):=by simpa using Ec.mul N
  have Xerr:Tendsto (fun r=>conj (E r)*fieldX weight w r) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>conj (log r*E r)*(fieldX weight w r/log r)) atTop (𝓝 0)
      by simpa using Jc.mul X).congr'
    filter_upwards [L.logReal,L.nonzero] with r real rn
    rw [map_mul,real];field_simp [rn] <;> ring
  have A:=complex_BF_imaginary_pair_limit L.toBoundaryWeight L.logReal BF
  have B:= (Complex.continuous_im.tendsto (0:ℂ)).comp Nerr
  have C:= (Complex.continuous_im.tendsto (0:ℂ)).comp Xerr
  constructor
  · apply (show Tendsto (fun r=>(conj (fieldX weight w r)*fieldN weight s w r).im-
      (conj (E r)*fieldN weight s w r).im) atTop (𝓝 ((conj β*α).im)) by
      simpa only [Function.comp_def,Complex.zero_im,sub_zero] using A.sub B).congr'
    filter_upwards with r
    rw [Eq,map_sub,sub_mul,Complex.sub_im]
  · apply (show Tendsto (fun r=> -(conj (E r)*fieldX weight w r).im) atTop (𝓝 0) by
      simpa only [Function.comp_def,Complex.zero_im,neg_zero] using C.neg).congr'
    filter_upwards with r
    rw [Eq,map_sub,sub_mul,Complex.sub_im]
    have e:(conj (fieldX weight w r)*fieldX weight w r).im=0:=by
      rw [mul_comm,Complex.mul_conj,Complex.ofReal_im]
    rw [e,zero_sub]

theorem scalar_master_imaginary_split (r d s Z p b γ lam:ℝ) (z weight:ℂ) (w:Cell)
    (rn:r≠0) (wn:weight≠0) (real:conj weight=weight) (eq:weight^2=(r:ℂ)^3) (sn:(s:ℂ)≠0):
    let u:=read r s p z w
    let X:=weight*w 3
    let N:=weight*((3/2)*w 3+w 4/((r:ℂ)*(s:ℂ)))
    let K:=formK r d s Z p γ lam
    let D:=formD r d s Z p b γ lam
    (conj u.scalar*scalarMomentum r d s Z p b γ lam u).im=
      (K*((s:ℂ)/(r:ℂ)^2)).re*(conj (weight*u.scalar)*N).im+
      ((3*(γ:ℂ)-(3/2)*K)*((s:ℂ)/(r:ℂ)^2)).re*(conj (weight*u.scalar)*X).im-
        (conj ((r:ℂ)*u.scalar)*(D/(r:ℂ)^2*((r:ℂ)*w 2)+3*(γ:ℂ)*((r:ℂ)*w 2*((p:ℂ)*(s:ℂ))))).im:=by
  let u:=read r s p z w
  let X:=weight*w 3
  let N:=weight*((3/2)*w 3+w 4/((r:ℂ)*(s:ℂ)))
  let K:=formK r d s Z p γ lam
  let D:=formD r d s Z p b γ lam
  let a:=K*((s:ℂ)/(r:ℂ)^2)
  let c:=(3*(γ:ℂ)-(3/2)*K)*((s:ℂ)/(r:ℂ)^2)
  let E:=conj ((r:ℂ)*u.scalar)*(D/(r:ℂ)^2*((r:ℂ)*w 2)+3*(γ:ℂ)*((r:ℂ)*w 2*((p:ℂ)*(s:ℂ))))
  change _=a.re*(conj (weight*u.scalar)*N).im+c.re*(conj (weight*u.scalar)*X).im-E.im
  have e:conj u.scalar*(scalarMomentum r d s Z p b γ lam u+3*(γ:ℂ)*(r:ℂ)*(s:ℂ)*u.scalar)=
      conj (weight*u.scalar)*(a*N+c*X)-E:=
    scalar_master_energy_split r d s Z p b γ lam z weight w rn wn real eq sn
  have H:conj u.scalar*scalarMomentum r d s Z p b γ lam u+
      conj u.scalar*(3*(γ:ℂ)*(r:ℂ)*(s:ℂ)*u.scalar)=
      a*(conj (weight*u.scalar)*N)+c*(conj (weight*u.scalar)*X)-E:=by
    rw [mul_add] at e
    linear_combination e
  have kr:conj K=K:=by
    dsimp [K,formK,total,ell]
    simp only [map_add,map_sub,map_mul,map_div₀,map_pow,map_ofNat,Complex.conj_ofReal]
  have ai:a.im=0:=by
    apply Complex.conj_eq_iff_im.mp
    dsimp only [a]
    simp only [map_mul,map_div₀,map_pow,Complex.conj_ofReal,kr]
  have ci:c.im=0:=by
    apply Complex.conj_eq_iff_im.mp
    dsimp only [c]
    simp only [map_mul,map_div₀,map_pow,map_sub,map_ofNat,Complex.conj_ofReal,kr]
  have Z0:(conj u.scalar*(3*(γ:ℂ)*(r:ℂ)*(s:ℂ)*u.scalar)).im=0:=by
    simp only [Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
    norm_num <;> ring
  have j:=congrArg Complex.im H
  rw [Complex.add_im,Complex.sub_im,Complex.add_im,Z0,add_zero] at j
  have ae:(a*(conj (weight*u.scalar)*N)).im=a.re*(conj (weight*u.scalar)*N).im:=by rw [Complex.mul_im,ai,zero_mul,add_zero]
  have ce:(c*(conj (weight*u.scalar)*X)).im=c.re*(conj (weight*u.scalar)*X).im:=by rw [Complex.mul_im,ci,zero_mul,add_zero]
  rw [ae,ce] at j
  exact j

theorem mixed_scalar_physical_imaginary_end {d s Z p b:ℝ→ℝ} {log weight:ℝ→ℂ}
    (G:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (L:LogBoundaryWeight log weight) {γ lam:ℝ} {z h j α β:ℂ} (ln:(lam:ℂ)+2≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight (realLift s) w α β)
    (sn:∀ᶠ r in atTop,(s r:ℂ)≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*(b r:ℂ)) atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>(conj (read r (s r) (p r) z (w r)).scalar*
      (scalarMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam (read r (s r) (p r) z (w r)))).im)
      atTop (𝓝 (2*γ*(conj β*α).im)):=by
  let W:=fun r:ℝ=>(read r (s r) (p r) z (w r)).scalar
  let K:=fun r:ℝ=>formK r (d r) (s r) (Z r) (p r) γ lam
  let D:=fun r:ℝ=>formD r (d r) (s r) (Z r) (p r) (b r) γ lam
  obtain ⟨X,Y⟩:=mixed_scalar_weighted_pairs G L M BF
  have V:=mixed_BF_coordinate_decay G L M BF
  have K0:=uv_formK_limit G (γ:ℂ) (lam:ℂ) ln
  have D0:=uv_formD_scaled_limit G (γ:ℂ) (lam:ℂ) ln B
  have C:Tendsto (fun r:ℝ=>(r:ℂ)*w r 2) atTop (𝓝 (-h/2)):=by simpa using M.size
  obtain ⟨ps,P,Zr⟩:=uv_scalar_speed_products G
  have Vc:Tendsto (fun r:ℝ=>conj ((r:ℂ)*W r)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,map_zero,realLift,W] using (Complex.continuous_conj.tendsto (0:ℂ)).comp V
  have E:=Vc.mul ((D0.mul C).add ((C.mul ps).const_mul (3*(γ:ℂ))))
  have E0:Tendsto (fun r:ℝ=>(conj ((r:ℂ)*W r)*(D r/(r:ℂ)^2*((r:ℂ)*w r 2)+
      3*(γ:ℂ)*((r:ℂ)*w r 2*((p r:ℂ)*(s r:ℂ))))).im) atTop (𝓝 0):=by
    have e:Tendsto (fun r:ℝ=>conj ((r:ℂ)*W r)*(D r/(r:ℂ)^2*((r:ℂ)*w r 2)+
      3*(γ:ℂ)*((r:ℂ)*w r 2*((p r:ℂ)*(s r:ℂ))))) atTop (𝓝 0):=by simpa [D,realLift] using E
    simpa only [Function.comp_def,Complex.zero_im] using (Complex.continuous_im.tendsto (0:ℂ)).comp e
  have F:=K0.mul G.speed
  have A0:Tendsto (fun r:ℝ=>(K r*((s r:ℂ)/(r:ℂ)^2)).re) atTop (𝓝 (2*γ)):=by
    simpa [K,realLift,Function.comp_def] using (Complex.continuous_re.tendsto (2*(γ:ℂ)*1)).comp F
  have H:Tendsto (fun r:ℝ=>3*(γ:ℂ)-(3/2)*K r) atTop (𝓝 0):=by
    have c0:Tendsto (fun _:ℝ=>3*(γ:ℂ)) atTop (𝓝 (3*(γ:ℂ))):=tendsto_const_nhds
    convert (c0.sub (K0.const_mul (3/2))) using 1 <;> first | (funext r;rfl) | ring
  have B0:Tendsto (fun r:ℝ=>((3*(γ:ℂ)-(3/2)*K r)*((s r:ℂ)/(r:ℂ)^2)).re) atTop (𝓝 0):=by
    have h:=H.mul G.speed
    simpa [Function.comp_def,realLift] using (Complex.continuous_re.tendsto (0*1:ℂ)).comp h
  have Q: Tendsto (fun r:ℝ=>(K r*((s r:ℂ)/(r:ℂ)^2)).re*
      (conj (weight r*W r)*fieldN weight (realLift s) w r).im+
      ((3*(γ:ℂ)-(3/2)*K r)*((s r:ℂ)/(r:ℂ)^2)).re*
      (conj (weight r*W r)*fieldX weight w r).im-
      (conj ((r:ℂ)*W r)*(D r/(r:ℂ)^2*((r:ℂ)*w r 2)+
      3*(γ:ℂ)*((r:ℂ)*w r 2*((p r:ℂ)*(s r:ℂ))))).im)
      atTop (𝓝 (2*γ*(conj β*α).im)):=by simpa [W,realLift] using ((A0.mul X).add (B0.mul Y)).sub E0
  apply Q.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ),sn,L.real,L.square,L.toBoundaryWeight.nonzero_weight] with r rn sr wr eq wn
  exact (scalar_master_imaginary_split r (d r) (s r) (Z r) (p r) (b r) γ lam z (weight r) (w r)
    rn wn wr eq sr).symm

#print axioms mixed_scalar_weighted_pairs
#print axioms mixed_scalar_physical_imaginary_end
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
