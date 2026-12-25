import AdS4CFT3.ThermalHairPolarDynamicUVWeightedBound

/-!
# Two-parameter UV quotient: strict differentiability improves boundedness to zero

A function that vanishes on the zero-angle slice has derivative
zero in all slice-tangent directions at that point. When two
physical sequences have the same inverse harmonic and their
separation is O(rho), strict differentiability makes the
difference o(rho), jointly as rho and the inverse harmonic go
to their UV limits. This is the strengthened analytic tool
needed for the high-angular BF scalar remainder.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Set Filter Asymptotics
open scoped Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivative_vanishes_on_angle_slice {f:E×ℝ→ℝ} {a:E}
    (h:ContDiffAt ℝ 1 f (a,0)) (Z:∀ᶠ x in 𝓝 a,f (x,0)=0):
    ∀x:E,fderiv ℝ f (a,0) (x,0)=0:=by
  let L:=fderiv ℝ f (a,0)
  let i:E→L[ℝ] E×ℝ:=ContinuousLinearMap.inl ℝ E ℝ
  have D:HasFDerivAt f L (a,0):=(h.differentiableAt one_ne_zero).hasFDerivAt
  have C:HasFDerivAt (fun x:E=>f (x,0)) (L.comp i) a:=by
    exact D.comp a i.hasFDerivAt
  have U:HasFDerivAt (fun x:E=>f (x,0)) (0:E→L[ℝ] ℝ) a:=by
    apply (hasFDerivAt_const (x:=a) (c:=(0:ℝ))).congr_of_eventuallyEq
    exact Z
  have eq:=C.unique U
  intro x
  exact DFunLike.congr_fun eq x

set_option maxHeartbeats 700000 in
theorem strict_face_quotient_zero {ι:Type*} {l:Filter ι}
    {f:E×ℝ→ℝ} {a:E} {x y:ι→E×ℝ} {rho:ι→ℝ} {C:ℝ}
    (h:ContDiffAt ℝ 1 f (a,0)) (Z0:∀ᶠ u in 𝓝 a,f (u,0)=0)
    (X:Tendsto x l (𝓝 (a,0))) (Y:Tendsto y l (𝓝 (a,0)))
    (Z:∀ᶠ i in l,f (y i)=0)
    (angle:∀ᶠ i in l,(x i).2=(y i).2)
    (P:∀ᶠ i in l,0<rho i)
    (B:∀ᶠ i in l,‖x i-y i‖≤C*rho i) (cp:0≤C):
    Tendsto (fun i=>f (x i)/rho i) l (𝓝 0):=by
  let L:=fderiv ℝ f (a,0)
  have D:=derivative_vanishes_on_angle_slice h Z0
  have H:HasStrictFDerivAt f L (a,0):=h.hasStrictFDerivAt_fderiv one_ne_zero
  have S:HasStrictFDerivAt (fun u:E×ℝ=>f u-L u) (0:(E×ℝ)→L[ℝ]ℝ) (a,0):=by
    simpa only [sub_self,Pi.sub_def] using H.sub L.hasStrictFDerivAt
  rw [Metric.tendsto_nhds]
  intro eps ep
  have cp':0<C+1:=by linarith
  let k:NNReal:=⟨eps/(C+1),(div_pos ep cp').le⟩
  have kp:0<k:=by exact_mod_cast div_pos ep cp'
  obtain ⟨s,hs,K⟩:=S.exists_lipschitzOnWith_of_nnNorm_lt k (by simpa using kp)
  filter_upwards [X.eventually hs,Y.eventually hs,Z,angle,P,B] with i xi yi zi eq rp b
  have v:(x i-y i)=((x i).1-(y i).1,0):=by ext <;> simp [eq]
  have L0:L (x i-y i)=0:=by rw [v];exact D _
  have Lxy:L (x i)=L (y i):=by rw [map_sub,sub_eq_zero] at L0;exact L0
  have bound:=K.dist_le_mul (x i) xi (y i) yi
  rw [dist_eq_norm,dist_eq_norm] at bound
  change ‖f (x i)-L (x i)-(f (y i)-L (y i))‖≤_ at bound
  rw [zi,Lxy] at bound
  have eq':f (x i)-L (y i)-(0-L (y i))=f (x i):=by ring
  rw [eq'] at bound
  have h' : ‖f (x i)‖≤(k:ℝ)*‖x i-y i‖:=bound
  have h'' : ‖f (x i)‖≤(k:ℝ)*(C*rho i):=h'.trans (mul_le_mul_of_nonneg_left b k.coe_nonneg)
  have hh:‖f (x i)/rho i‖≤(k:ℝ)*C:=by
    rw [norm_div,Real.norm_of_nonneg rp.le]
    apply (div_le_iff₀ rp).mpr
    simpa [mul_assoc] using h''
  have ke:(k:ℝ)*C<eps:=by
    change eps/(C+1)*C<eps
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ cp').mpr (by nlinarith)
  rw [Real.dist_eq,sub_zero,←Real.norm_eq_abs]
  exact hh.trans_lt ke

/-- For two physical UV sequences approaching the same point,
the scalar numerator may be split into its leading angular
term 2dγρ plus a remainder vanishing on both relevant slices.
The strict face mechanism controls precisely the normalized
remainder. -/
theorem scalar_high_angular_quotient_limit {ι:Type*} {l:Filter ι}
    {f rem:E×ℝ→ℝ} {a:E} {x y:ι→E×ℝ} {rho d g:ι→ℝ} {C d0 g0:ℝ}
    (decomp:∀ᶠ i in l,f (x i)=2*d i*g i*rho i+rem (x i))
    (h:ContDiffAt ℝ 1 rem (a,0)) (Z0:∀ᶠ u in 𝓝 a,rem (u,0)=0)
    (X:Tendsto x l (𝓝 (a,0))) (Y:Tendsto y l (𝓝 (a,0)))
    (Z:∀ᶠ i in l,rem (y i)=0)
    (angle:∀ᶠ i in l,(x i).2=(y i).2)
    (P:∀ᶠ i in l,0<rho i)
    (B:∀ᶠ i in l,‖x i-y i‖≤C*rho i) (cp:0≤C)
    (D:Tendsto d l (𝓝 d0)) (G:Tendsto g l (𝓝 g0)):
    Tendsto (fun i=>f (x i)/rho i) l (𝓝 (2*d0*g0)):=by
  have R:=strict_face_quotient_zero h Z0 X Y Z angle P B cp
  apply (show Tendsto (fun i=>2*d i*g i+rem (x i)/rho i) l (𝓝 (2*d0*g0)) by
    simpa only [add_zero] using ((D.const_mul 2).mul G).add R).congr'
  filter_upwards [decomp,P] with i e p
  rw [e]
  field_simp [p.ne']

#print axioms strict_face_quotient_zero
#print axioms scalar_high_angular_quotient_limit
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
