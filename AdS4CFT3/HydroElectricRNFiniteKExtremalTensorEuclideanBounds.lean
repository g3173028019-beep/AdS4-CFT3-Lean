import AdS4CFT3.HydroElectricRNFiniteKExtremalEuclideanActualJets
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalOpticalPhase
/-!
# The homogeneous tensor zero-mode Euclidean boundary layer

At K=0,c=12 the static axial wave u is a Dirichlet zero
mode, so the previous finite-K coercive comparison cannot
be applied with a fictitious positive K. For r>0 the
shift u+r/6 yields a strictly positive effective load.
For the stress tensor source Y(0)=r (rather than unit axial
source), the true Euclidean wave is nonnegative and bounded
by 2u+r. Its actual optical-weighted radial momentum is
nonincreasing toward zero, giving both nonnegative slope
and the finite uniform bound D≤18 for 0<r≤1.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma tensor_shift_load {r u:ℝ} (r0:0<r) (U:u∈Icc 0 1):
    0<shiftedLoad 0 12 r (r/6) u:=by
  have h:0<u+r/6:=by linarith [U.1]
  have E:shiftedLoad 0 12 r (r/6) u=
      (2*r-12*u*(1-u)*(r/6))/(u+r/6):=by
    unfold shiftedLoad V fp
    have h6:u*6+r≠0:=by linarith [U.1]
    field_simp [h.ne',h6] <;>ring
  rw [E]
  have M:u*(1-u)≤1/4:=by nlinarith [sq_nonneg (u-1/2)]
  have T:=mul_le_mul_of_nonneg_right M r0.le
  exact div_pos (by nlinarith) h

theorem tensor_zero_mode_comparison {r:ℝ} (r0:0<r)
    {H D Z:ℝ→ℝ} (C:ContinuousOn H (Icc 0 1))
    (P:∀u∈Ioo (0:ℝ) 1,HasDerivAt H (D u) u)
    (Q:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u)
    (UV:H 0≤0) (T:HasDerivWithinAt H (D 1) (Iic 1) 1) (IR:D 1≤0)
    (E:∀u∈Ioo (0:ℝ) 1,0≤RNRealOp 0 12 r H D Z u):
    ∀u∈Icc (0:ℝ) 1,H u≤0:=by
  let ε:=r/6
  have ε0:0<ε:=by dsimp [ε];positivity
  let F:=deformedField ε H
  let G:=deformedSlope ε H D
  let W:=deformedSecond ε H D Z
  have C0:ContinuousOn F (Icc 0 1):=C.div (continuous_id.add_const ε).continuousOn
    (fun u U=>ne_of_gt (by linarith [U.1]))
  have P0:∀u∈Ioo (0:ℝ) 1,HasDerivAt F (G u) u:=fun u U=>
    deformed_field_deriv (ne_of_gt (by linarith [U.1])) (P u U)
  have Q0:∀u∈Ioo (0:ℝ) 1,HasDerivAt G (W u) u:=fun u U=>
    deformed_slope_deriv (ne_of_gt (by linarith [U.1])) (P u U) (Q u U)
  obtain ⟨m,M,A⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) C0
  have fmax:F m≤0:=by
    by_contra h
    have pos:0<F m:=lt_of_not_ge h
    rcases M.1.eq_or_lt with h0|h0
    · subst m
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg UV (by linarith))) pos
    rcases M.2.eq_or_lt with h1|h1
    · subst m
      have d:=actual_left_deriv_at_max_nonneg A (deformed_field_tip ε0 T)
      have load:=tensor_shift_load r0 (show (1:ℝ)∈Icc 0 1 by norm_num)
      have e:=shifted_tip_identity 12 0 r ε (by positivity) H D
      change (1+ε)*(2*r*G 1+shiftedLoad 0 12 r ε 1*F 1)=_ at e
      norm_num [V] at e
      have neg:2*r*G 1+shiftedLoad 0 12 r ε 1*F 1≤0:=
        nonpos_of_mul_nonpos_right (e.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) IR)) (by positivity)
      nlinarith [mul_nonneg (show 0≤2*r by positivity) d,mul_pos load pos]
    · have U:m∈Ioo 0 1:=⟨h0,h1⟩
      have d0:G m=0:=(A.isLocalMax (Icc_mem_nhds h0 h1)).hasDerivAt_eq_zero (P0 m U)
      have w0:=actual_second_nonpos_at_max U A C0 P0 (Q0 m U)
      have fp0:=ExtremeOuter.extreme_f_pos ⟨h0.le,h1⟩
      have lp:=tensor_shift_load r0 M
      have E0:=shifted_deformed_identity 0 12 r ε m (by positivity) H D Z
      change (m+ε)*(f 3 m*W m+(fp 3 m-2*r+2*f 3 m/(m+ε))*G m-
        shiftedLoad 0 12 r ε m*F m)=_ at E0
      rw [d0,mul_zero,add_zero] at E0
      have N:0≤f 3 m*W m-shiftedLoad 0 12 r ε m*F m:=
        nonneg_of_mul_nonneg_right (E0.symm ▸ E m U) (by linarith)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos fp0.le w0,mul_pos lp pos]
  intro u U
  have L:deformedField ε H u≤0:=(A U).trans fmax
  simpa using (div_le_iff₀ (show 0<u+ε by linarith [U.1])).mp L

theorem tensor_zero_mode_field_bound {r:ℝ} (r0:0<r) {Y D Z:ℝ→ℝ}
    (J:RealExteriorWave 0 12 r Y D Z) (src:Y 0=r)
    (T:HasDerivWithinAt Y (D 1) (Iic 1) 1) (tip:D 1=0):
    ∀u∈Icc (0:ℝ) 1,0≤Y u∧Y u≤2*u+r:=by
  have P:=tensor_zero_mode_comparison r0 J.fieldC.neg (fun u U=>(J.fieldD u U).neg)
    (fun u U=>(J.slopeD u U).neg) (by change -Y 0≤0;rw [src];linarith) T.neg (by rw [tip];norm_num)
    (fun u U=>by
      change 0≤RNRealOp 0 12 r (fun v=>-Y v) (fun v=>-D v) (fun v=>-Z v) u
      have H:RNRealOp 0 12 r (fun v=>-Y v) (fun v=>-D v) (fun v=>-Z v) u=
        -RNRealOp 0 12 r Y D Z u:=by unfold RNRealOp;ring
      rw [H,J.eqn u U,neg_zero])
  let B:=fun u:ℝ=>2*u+r
  let H:=fun u=>Y u-B u
  let Hd:=fun u=>D u-2
  have Bp:∀u:ℝ,HasDerivAt B 2 u:=by
    intro u;simpa [B] using (((hasDerivAt_id' u).const_mul (2:ℝ)).add_const r)
  have C:ContinuousOn H (Icc 0 1):=J.fieldC.sub (fun u _=>(Bp u).continuousAt.continuousWithinAt)
  have PD:∀u∈Ioo (0:ℝ) 1,HasDerivAt H (Hd u) u:=fun u U=>(J.fieldD u U).fun_sub (Bp u)
  have QD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Hd (Z u) u:=fun u U=>(J.slopeD u U).sub_const 2
  have UV:H 0≤0:=by simp [H,B,src]
  have IR:Hd 1≤0:=by simp [Hd,tip]
  have E:∀u∈Ioo (0:ℝ) 1,0≤RNRealOp 0 12 r H Hd Z u:=by
    intro u U
    have L:=J.eqn u U
    have E:RNRealOp 0 12 r H Hd Z u=RNRealOp 0 12 r Y D Z u+r*(4+V 3 0 12 u):=by
      unfold RNRealOp H Hd B V fp
      ring
    rw [E,L,zero_add]
    have N:0≤4+V 3 0 12 u:=by unfold V;nlinarith [sq_nonneg (u-1/2)]
    exact mul_nonneg r0.le N
  have W:=tensor_zero_mode_comparison r0 C PD QD UV (T.fun_sub (Bp 1).hasDerivWithinAt) IR E
  intro u U
  have L:=W u U
  dsimp [H,B] at L
  exact ⟨neg_nonpos.mp (P u U),by linarith⟩

def tensorEuclideanWeight (r:ℝ) (u:ℝ):ℝ:=Real.exp (-2*r*depth 3 u)
def tensorEuclideanMomentum (r:ℝ) (D:ℝ→ℝ) (u:ℝ):ℝ:=f 3 u*D u*tensorEuclideanWeight r u

lemma tensor_weight_deriv (r:ℝ) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (tensorEuclideanWeight r) (-2*r*(f 3 u)⁻¹*tensorEuclideanWeight r u) u:=by
  apply (((Polar.Extremal.ext_depthD ⟨U.1.le,U.2⟩).const_mul (-2*r))).exp.congr_deriv
  unfold tensorEuclideanWeight
  ring

lemma tensor_momentum_deriv {r:ℝ} {Y D Z:ℝ→ℝ} (J:RealExteriorWave 0 12 r Y D Z)
    {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (tensorEuclideanMomentum r D) (V 3 0 12 u*Y u*tensorEuclideanWeight r u) u:=by
  have f0: f 3 u≠0:=(ExtremeOuter.extreme_f_pos ⟨U.1.le,U.2⟩).ne'
  apply (((fp_is_deriv 3 u).fun_mul (J.slopeD u U)).fun_mul (tensor_weight_deriv r U)).congr_deriv
  have E:=J.eqn u U
  unfold RNRealOp at E
  field_simp [f0]
  linear_combination (norm:=ring) tensorEuclideanWeight r u*E

theorem tensor_zero_mode_slope_bound {r:ℝ} (r0:0<r) (r1:r≤1)
    {Y D Z:ℝ→ℝ} (J:RealExteriorWave 0 12 r Y D Z)
    (DC:ContinuousOn D (Icc 0 1)) (src:Y 0=r)
    (T:HasDerivWithinAt Y (D 1) (Iic 1) 1) (tip:D 1=0):
    ∀u∈Ioo (0:ℝ) 1,0≤D u∧D u≤18:=by
  have P:=tensor_zero_mode_field_bound r0 J src T tip
  have M:AntitoneOn (tensorEuclideanMomentum r D) (Ioo 0 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · intro u U;exact (tensor_momentum_deriv J U).continuousAt.continuousWithinAt
    · intro u U;exact (tensor_momentum_deriv J (interior_subset U)).differentiableAt.differentiableWithinAt
    · intro u U
      have W:u∈Ioo (0:ℝ) 1:=interior_subset U
      rw [(tensor_momentum_deriv J W).deriv]
      have v0:V 3 0 12 u≤0:=by unfold V;nlinarith [mul_nonneg W.1.le (sub_nonneg.mpr W.2.le)]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg v0 (P u ⟨W.1.le,W.2.le⟩).1)
        (Real.exp_pos _).le
  have rightFilter:𝓝[<](1:ℝ)≤𝓝[Icc 0 1] 1:=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self))
  have dl:Tendsto D (𝓝[<](1:ℝ)) (𝓝 0):=by simpa [tip] using (DC 1 (by norm_num)).tendsto.mono_left rightFilter
  have fl:Tendsto (f 3) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa [f] using (fp_is_deriv 3 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have wl:Tendsto (tensorEuclideanWeight r) (𝓝[<](1:ℝ)) (𝓝 0):=by
    unfold tensorEuclideanWeight
    exact Real.tendsto_exp_atBot.comp (Polar.Extremal.ext_depth_tip.const_mul_atTop_of_neg (by linarith))
  have ml:Tendsto (tensorEuclideanMomentum r D) (𝓝[<](1:ℝ)) (𝓝 0):=by
    have H: Tendsto (tensorEuclideanMomentum r D) _ (𝓝 ((0:ℝ)*0*0)):=(fl.mul dl).mul wl
    simpa only [zero_mul] using H
  have dp:∀u∈Ioo (0:ℝ) 1,0≤D u:=by
    intro u U
    have H:0≤tensorEuclideanMomentum r D u:=by
      apply le_of_tendsto ml
      filter_upwards [Ioo_mem_nhdsLT U.2] with v V
      exact M U ⟨U.1.trans V.1,V.2⟩ V.1.le
    unfold tensorEuclideanMomentum at H
    have E:0<f 3 u:=ExtremeOuter.extreme_f_pos ⟨U.1.le,U.2⟩
    have R:=nonneg_of_mul_nonneg_left H (Real.exp_pos _)
    exact nonneg_of_mul_nonneg_right R E
  let F:=fun u=>f 3 u*D u-18*(1-u)^2
  have Fd:∀u∈Ioo (0:ℝ) 1,HasDerivAt F
      (2*r*D u+V 3 0 12 u*Y u+36*(1-u)) u:=by
    intro u U
    have S:=((hasDerivAt_id' u).const_sub 1).fun_pow 2 |>.const_mul 18
    apply (((fp_is_deriv 3 u).fun_mul (J.slopeD u U)).fun_sub S).congr_deriv
    have E:=J.eqn u U
    unfold RNRealOp at E
    linear_combination (norm:=ring) E
  have FM:MonotoneOn F (Ioo 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · intro u U;exact (Fd u U).continuousAt.continuousWithinAt
    · intro u U;exact (Fd u (interior_subset U)).differentiableAt.differentiableWithinAt
    · intro u U
      have W:u∈Ioo (0:ℝ) 1:=interior_subset U
      rw [(Fd u W).deriv]
      obtain ⟨Y0,Y1⟩:=P u ⟨W.1.le,W.2.le⟩
      have b:Y u≤3:=by linarith [W.2]
      have ub:u*Y u≤3:=by nlinarith [mul_le_mul_of_nonneg_right W.2.le Y0]
      have E:0≤12*(1-u)*(3-u*Y u):=by positivity [sub_nonneg.mpr W.2.le,sub_nonneg.mpr ub]
      unfold V
      nlinarith [mul_nonneg (by positivity:0≤2*r) (dp u W)]
  have Fl:Tendsto F (𝓝[<](1:ℝ)) (𝓝 0):=by
    have x:Tendsto (fun u:ℝ=>u) (𝓝[<](1:ℝ)) (𝓝 1):=nhdsWithin_le_nhds
    simpa [F] using (fl.mul dl).sub (((tendsto_const_nhds.sub x).pow 2).const_mul 18 :
      Tendsto (fun u:ℝ=>18*(1-u)^2) (𝓝[<](1:ℝ)) (𝓝 (18*(1-1)^2)))
  intro u U
  have H:F u≤0:=by
    apply ge_of_tendsto Fl
    filter_upwards [Ioo_mem_nhdsLT U.2] with v V
    exact FM U ⟨U.1.trans V.1,V.2⟩ V.1.le
  have f0:=ExtremeOuter.extreme_f_pos ⟨U.1.le,U.2⟩
  have f1:(1-u)^2≤f 3 u:=by
    rw [exact_extreme_factor]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [U.1.le,sq_nonneg u])
  have N:f 3 u*D u≤f 3 u*18:=by
    dsimp [F] at H
    nlinarith
  exact ⟨dp u U,le_of_mul_le_mul_left N f0⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
