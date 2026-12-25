import AdS4CFT3.ThermalHairPolarIngoingGlobalModes

/-!
# Actual regularity of the ingoing metric, not only of the two wave values

On its near-horizon slab the constructed solution has continuous
one-sided limits of the shift difference, scalar normal, and angular
normal. The advanced time-time metric field SH/exp(zτ) has a finite
limit fixed by the angular wave alone, even when z lies on the
imaginary axis and the optical phase has no limit of its own.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Hamilton Set Filter
open scoped Topology

def pullActual (S τ : ℝ→ℝ) (z : ℂ) (w : ℝ→Vec) (r : ℝ) := pullMetric (S r) (Jost.clockFactor z τ r) (w r)

theorem GlobalSeed.horizon_normals {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z C V : ℂ} {w : ℝ→Vec}
    (T : GlobalSeed g γ R lam D S φ τ z C V w) :
    ∃ Y u b : ℂ,
      Tendsto (fun r=>projectActual S τ z w r 2) (𝓝[>]R) (𝓝 Y) ∧
      Tendsto (fun r=>projectActual S τ z w r 3) (𝓝[>]R) (𝓝 u) ∧
      Tendsto (deriv (fun r=>projectActual S τ z w r 0)) (𝓝[>]R) (𝓝 b) ∧
      Tendsto (deriv (fun r=>projectActual S τ z w r 1)) (𝓝[>]R) (𝓝 u) := by
  obtain ⟨t,et,h,a,F,H⟩:=T.matched
  have eq (i : Fin 4) (x : ℝ) (e : x∈Ioo R t) :
      (fun r=>projectActual S τ z w r i)=ᶠ[𝓝 x] (fun r=>seedQuad h a r i):=by
    filter_upwards [isOpen_Ioo.mem_nhds e] with r er using congrFun (H er) i
  have q (i : Fin 4) : (fun r=>projectActual S τ z w r i)=ᶠ[𝓝[>]R] (fun r=>seedQuad h a r i):=by
    filter_upwards [Ioo_mem_nhdsGT et] with r er using congrFun (H er) i
  have n (i : Fin 3) : Tendsto (a i) (𝓝[>]R) (𝓝 (a i R)):=(F.normalContinuous i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨a 2 R,a 1 R,a 0 R,(n 2).congr' (q 2).symm,(n 1).congr' (q 3).symm,?_,?_⟩
  · apply (n 0).congr';filter_upwards [Ioo_mem_nhdsGT et] with r er
    exact ((F.sizeJet r er).congr_of_eventuallyEq (eq 0 r er)).deriv.symm
  · apply (n 1).congr';filter_upwards [Ioo_mem_nhdsGT et] with r er
    exact ((F.scalarJet r er).congr_of_eventuallyEq (eq 1 r er)).deriv.symm

def solveFromShift (r d s n p γ lam z c v Y b : ℂ) :=
  (xDrive r d s n p γ lam z c v Y+2*z*s*b)/xCoef r d lam z

theorem shift_solve {r d s n p γ lam z : ℂ} (xn : xCoef r d lam z≠0) (c v Y X b : ℂ)
    (row : shift r d s n p γ lam z c v Y X b=0) : X=solveFromShift r d s n p γ lam z c v Y b := by
  unfold solveFromShift;apply (eq_div_iff xn).mpr
  unfold shift at row;linear_combination row

theorem solved_metric_tip {g γ R k d p v0 lam : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (G : Shear.ArealData R k d D S τ) (dp : 0<d) (lp : 0<lam) (Z : ∀ r,R<r → 0<qOrbitSlope D S r)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r) (vh : Tendsto φ (𝓝[>]R) (𝓝 v0)) (ph : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    {z C V : ℂ} (hz : 0≤z.re) {w : ℝ→Vec} (T : GlobalSeed g γ R lam D S φ τ z C V w) :
    Tendsto (pullActual S τ z w) (𝓝[>]R) (𝓝 (incomingX R d lam k z C)) := by
  obtain ⟨t,et,h,a,F,H⟩:=T.matched
  let q:=projectActual S τ z w;let E:=actualPoint g D S φ;let E0:=tipPoint g γ R k d v0 p
  have Q:=actual_point_tip A G dp P vh ph
  have slot (i : Fin 8) : Tendsto (fun r=>E r i) (𝓝[>]R) (𝓝 (E0 i)) := ((continuous_apply i).tendsto _).comp Q
  have rn:E0 0≠0:=Complex.ofReal_ne_zero.mpr A.radius.ne'
  have cn:xCoef (E0 0) (E0 1) lam z≠0:=by
    change xCoef R d lam z≠0
    simpa [xCoef,shiftDen,add_comm] using shift_den_ne A.radius dp lp hz
  have coeff:Tendsto (fun r=>xCoef (E r 0) (E r 1) lam z) (𝓝[>]R) (𝓝 (xCoef (E0 0) (E0 1) lam z)):=
    (((slot 1).const_mul (lam:ℂ)).div ((slot 0).pow 2 |>.const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ rn))).add
      ((tendsto_const_nhds (x:=z)).div (slot 0) rn)
  have normal (i : Fin 3) : Tendsto (a i) (𝓝[>]R) (𝓝 (a i R)):=(F.normalContinuous i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ct,vt⟩:=T.traces
  have yy:Tendsto (fun r=>q r 2) (𝓝[>]R) (𝓝 (a 2 R)):=by
    apply (normal 2).congr';filter_upwards [Ioo_mem_nhdsGT et] with r e using (congrFun (H e) 2).symm
  have v (c : ℂ):Tendsto (fun _ : ℝ=>c) (𝓝[>]R) (𝓝 c):=tendsto_const_nhds
  have ds:=((((v (2*z)).sub (slot 3)).add (((slot 2).const_mul 2).div (slot 0) rn)).const_mul z).mul ct
  have ms:=((((slot 2).const_mul (2*(γ:ℂ)*z)).mul (slot 4)).mul vt)
  have ys:=((((slot 1).const_mul (lam:ℂ)).mul ((slot 2).pow 2)).mul yy).div
    (((slot 0).pow 2).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ rn))
  have b:=((slot 2).const_mul (2*z)).mul (normal 0)
  have drive:=(((ds.add ms).sub ys).add b).div coeff cn
  have tip:solveFromShift R d 0 k p γ lam z C V (a 2 R) (a 0 R)=incomingX R d lam k z C:=by
    simp [solveFromShift,xDrive,incomingX,xCoef,shiftDen,add_comm]
  rw [←tip]
  apply (show Tendsto (fun r=>solveFromShift (E r 0) (E r 1) (E r 2) (E r 3) (E r 4) γ lam z
      (q r 0) (q r 1) (q r 2) (a 0 r)) (𝓝[>]R) (𝓝 (solveFromShift R d 0 k p γ lam z C V (a 2 R) (a 0 R))) from drive).congr'
  obtain ⟨t',et',de⟩:=true_chart_nonsingular A G dp ph lp hz
  filter_upwards [Ioo_mem_nhdsGT et,Ioo_mem_nhdsGT et',coeff.eventually_ne cn] with r e er en
  have rr:=Complex.ofReal_ne_zero.mpr (A.radius.trans e.1).ne'
  have ss:=Complex.ofReal_ne_zero.mpr (A.speed r e.1).ne'
  have zz:=Complex.ofReal_ne_zero.mpr (Z r e.1).ne'
  have hn:Jost.clockFactor z τ r≠0:=Complex.exp_ne_zero _
  have det:=de r ⟨er.1,er.2.le⟩
  have X:=kernel_recovers_coordinates rr ss zz hn (D r) (deriv φ r:ℝ) (qPotentialD g (φ r)) γ lam z det (w r) (T.kernel r e.1)
  have row:=(chart_iff det (qPotentialD g (φ r)) (q r 0) (q r 1) (q r 2) (q r 3) (pullActual S τ z w r)
    (regularB r (D r) (S r) (qOrbitSlope D S r) (deriv φ r:ℝ) (qPotentialD g (φ r)) γ lam z (q r) (pullActual S τ z w r))).mpr X
  have bj:a 0 r=regularB r (D r) (S r) (qOrbitSlope D S r) (deriv φ r:ℝ) (qPotentialD g (φ r)) γ lam z (q r) (pullActual S τ z w r):=by
    refine Eq.trans ?_ X.2.symm
    have hq:q r=seedQuad h a r:=H e
    change a 0 r=solvedB _ _ _ _ _ _ _ _ _ (q r 0) (q r 1) (q r 2) (q r 3)
    rw [hq];exact F.sizeDrive r ⟨e.1,e.2.le⟩
  exact (shift_solve en (q r 0) (q r 1) (q r 2) (pullActual S τ z w r) (a 0 r) (by rw [bj];exact row.1)).symm

#print axioms solved_metric_tip
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
