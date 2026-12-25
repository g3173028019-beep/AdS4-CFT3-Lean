import AdS4CFT3.ThermalHairPolarDynamicTipWeightedScale

/-!
# Exact finite-hair horizon cancellation of the deformed potential

In the weighted potential the physical horizon poles of all
three entries vanish. The graviton cancellation uses d³ in the
deformation a, not the asymptotic d=1 value. The mixed and scalar
cancellations retain the autonomous KG regular relation
d Q=P E rho. No small-amplitude approximation or hypothetical
sign of a finite-hair potential is invoked.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Tip

theorem horizon_frame_zero (q:Data) (f:q.F=0)
    (reg:q.d*q.Q=q.P*E q*q.rho):
    Bhat q=0 ∧ Dhat q=0 ∧ qforce q=0 ∧ Cunit q=0 ∧ Punit q=0:=by
  have x:q.P*(4*q.F+E q*q.rho)-q.d*q.Q=0:=by rw [f,reg];ring
  have Y:Dload q=0:=by
    unfold Dload
    rw [f]
    linear_combination -q.L*reg
  have B:Bhat q=0:=by unfold Bhat;rw [x];simp
  have D:Dhat q=0:=by
    have e:Dhat q= -2*q.gamma*Dload q/T q:=rfl
    rw [e,Y];simp
  have qf:qforce q=0:=by unfold qforce;rw [f,reg];ring
  refine ⟨B,D,qf,?_,?_⟩ <;> simp [Cunit,Punit,B,D]

theorem horizon_shift_zero (q:Data) (f:q.F=0):
    cHat q=0 ∧ correctedBhat q=0 ∧ cDotW q=0 ∧ extraDotW q=0:=by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [cHat,correctedBhat,bHat,extraBhat,extraBload,
    cDotW,extraDotW,extraLoadDotW,f]

theorem horizon_scalar_velocity_weight_zero (q:Data) (f:q.F=0)
    (reg:q.d*q.Q=q.P*E q*q.rho):
    hU q=0 ∧ areaW q=0 ∧ normalW q=0:=by
  obtain ⟨B,D,Q,C,P⟩:=horizon_frame_zero q f reg
  have H:hU q=0:=by unfold hU;rw [f,C];ring
  refine ⟨H,?_,?_⟩ <;> simp [areaW,normalW,H,C,f]

theorem horizon_grav_weighted_zero (q:Data) (f:q.F=0)
    (d:q.d≠0) (l:q.L≠0) (ln:q.lam≠0) (l2:q.lam+2≠0)
    (reg:q.d*q.Q=q.P*E q*q.rho):
    gravV q=0:=by
  obtain ⟨B,D,Q,C,P⟩:=horizon_frame_zero q f reg
  have c:(cHat q)=0:=(horizon_shift_zero q f).1
  unfold gravV gNormalW
  rw [Q,c]
  dsimp only [gAreaW,d11W,k11W,aHat,T]
  rw [f]
  simp only [zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_pow (by norm_num:2≠0)]
  field_simp [d,l,ln,l2] <;> ring

theorem horizon_mixed_weighted_zero (q:Data) (f:q.F=0)
    (reg:q.d*q.Q=q.P*E q*q.rho):
    mixedV q=0:=by
  obtain ⟨B,D,Q,C,P⟩:=horizon_frame_zero q f reg
  obtain ⟨c,b,jc,jb⟩:=horizon_shift_zero q f
  unfold mixedV gNormalW d12W
  rw [Q,D,c,b,jc,B,f]
  ring

theorem horizon_scalar_weighted_zero (q:Data) (f:q.F=0)
    (reg:q.d*q.Q=q.P*E q*q.rho):
    scalarV q=0:=by
  obtain ⟨B,D,Q,C,P⟩:=horizon_frame_zero q f reg
  obtain ⟨c,b,jc,jb⟩:=horizon_shift_zero q f
  obtain ⟨H,A,N⟩:=horizon_scalar_velocity_weight_zero q f reg
  unfold scalarV
  rw [P,N,C,D,A,f,jb,b,c]
  ring

theorem all_horizon_weighted_zero (q:Data) (f:q.F=0)
    (d:q.d≠0) (l:q.L≠0) (ln:q.lam≠0) (l2:q.lam+2≠0)
    (reg:q.d*q.Q=q.P*E q*q.rho):
    gravV q=0 ∧ mixedV q=0 ∧ scalarV q=0:=
  ⟨horizon_grav_weighted_zero q f d l ln l2 reg,
    horizon_mixed_weighted_zero q f reg,horizon_scalar_weighted_zero q f reg⟩

#print axioms all_horizon_weighted_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Tip
