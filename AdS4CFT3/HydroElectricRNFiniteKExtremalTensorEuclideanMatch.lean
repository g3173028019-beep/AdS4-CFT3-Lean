import AdS4CFT3.HydroElectricRNFiniteKExtremalTensorEuclideanBounds
/-!
# Actual extremal homogeneous tensor Euclidean Kubo matching

The stress source normalization Y₀=r selects the
zero-mode limit Y→u. The exact Wronskian G=f(uY'−Y)−2ruY
has derivative −2rY, giving uniform control of Y/u on
every compact interior interval. The proven uniform
slope bound controls the two endpoint strips. A second
Wronskian endpoint estimate fixes the otherwise undetermined
multiple of u. The canonical momentum equation then fixes
the actual UV slope D₀→1, with no formal exchange of the
extremal throat and frequency limits.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma real_radial_Lipschitz {F D:ℝ→ℝ} {a b B:ℝ} (B0:0≤B)
    (C:ContinuousOn F (Icc a b)) (P:∀u∈Ioo a b,HasDerivAt F (D u) u)
    (E:∀u∈Ioo a b,|D u|≤B) {u v:ℝ} (U:u∈Icc a b) (V:v∈Icc a b):
    |F u-F v|≤B*|u-v|:=by
  have M:MonotoneOn (fun u=>F u+B*u) (Icc a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact C.add (continuous_id.const_mul B).continuousOn
    · intro u U
      rw [interior_Icc] at U
      exact ((P u U).fun_add ((hasDerivAt_id' u).const_mul B)).differentiableAt.differentiableWithinAt
    · intro u U
      rw [interior_Icc] at U
      rw [((P u U).fun_add ((hasDerivAt_id' u).const_mul B)).deriv]
      linarith [(abs_le.mp (E u U)).1]
  have N:MonotoneOn (fun u=>B*u-F u) (Icc a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_id.const_mul B).continuousOn.sub C
    · intro u U
      rw [interior_Icc] at U
      exact (((hasDerivAt_id' u).const_mul B).fun_sub (P u U)).differentiableAt.differentiableWithinAt
    · intro u U
      rw [interior_Icc] at U
      rw [(((hasDerivAt_id' u).const_mul B).fun_sub (P u U)).deriv]
      linarith [(abs_le.mp (E u U)).2]
  rcases le_total u v with h|h
  · have l:=M U V h
    have r:=N U V h
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_le];dsimp at l r
    constructor <;>linarith
  · have l:=M V U h
    have r:=N V U h
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le];dsimp at l r
    constructor <;>linarith

def tensorZeroWronskian (Y D:ℝ→ℝ) (u:ℝ):ℝ:=f 3 u*(u*D u-Y u)
def tensorZeroG (r:ℝ) (Y D:ℝ→ℝ) (u:ℝ):ℝ:=tensorZeroWronskian Y D u-2*r*u*Y u

lemma tensor_zero_G_deriv {r:ℝ} {Y D Z:ℝ→ℝ} (J:RealExteriorWave 0 12 r Y D Z)
    {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (tensorZeroG r Y D) (-2*r*Y u) u:=by
  have H:HasDerivAt (fun v:ℝ=>2*r*v) (2*r) u:=by simpa using (hasDerivAt_id' u).const_mul (2*r)
  have A:=((fp_is_deriv 3 u).fun_mul (((hasDerivAt_id' u).fun_mul (J.slopeD u U)).fun_sub (J.fieldD u U)))
  apply (A.fun_sub (H.fun_mul (J.fieldD u U))).congr_deriv
  have E:=J.eqn u U
  unfold RNRealOp fp V at E
  unfold fp
  linear_combination (norm:=ring) u*E

lemma tensor_zero_G_cont {r:ℝ} {Y D Z:ℝ→ℝ} (J:RealExteriorWave 0 12 r Y D Z)
    (DC:ContinuousOn D (Icc 0 1)):ContinuousOn (tensorZeroG r Y D) (Icc 0 1):=by
  have FC:ContinuousOn (f 3) (Icc 0 1):=fun u _=>(fp_is_deriv 3 u).continuousAt.continuousWithinAt
  exact (FC.mul ((continuous_id.continuousOn.mul DC).sub J.fieldC)).sub
    ((continuous_id.const_mul (2*r)).continuousOn.mul J.fieldC)

lemma tensor_zero_W_bound {r:ℝ} (r0:0<r) (r1:r≤1) {Y D Z:ℝ→ℝ}
    (J:RealExteriorWave 0 12 r Y D Z) (DC:ContinuousOn D (Icc 0 1)) (src:Y 0=r)
    (T:HasDerivWithinAt Y (D 1) (Iic 1) 1) (tip:D 1=0):
    ∀u∈Icc (0:ℝ) 1,|tensorZeroWronskian Y D u|≤13*r:=by
  let G:=tensorZeroG r Y D
  have P:=tensor_zero_mode_field_bound r0 J src T tip
  have M:∀u∈Icc (0:ℝ) 1,0≤Y u∧Y u≤3:=fun u U=>⟨(P u U).1,by linarith [(P u U).2,U.2]⟩
  have L:∀u∈Icc (0:ℝ) 1,|G u-G 0|≤6*r*|u-0|:=by
    intro u U
    exact real_radial_Lipschitz (by positivity) (tensor_zero_G_cont J DC)
      (fun v V=>tensor_zero_G_deriv J V) (fun v V=>by
        have H:=M v ⟨V.1.le,V.2.le⟩
        rw [abs_of_nonpos (by nlinarith [mul_nonneg r0.le H.1])]
        nlinarith [mul_le_mul_of_nonneg_left H.2 r0.le]) U (by norm_num)
  have G0:G 0= -r:=by simp [G,tensorZeroG,tensorZeroWronskian,f,src]
  intro u U
  have H:=L u U
  rw [G0,sub_zero,sub_neg_eq_add,abs_of_nonneg U.1,abs_le] at H
  have R:0≤2*r*u*Y u:=by positivity [(M u U).1,U.1]
  have R':2*r*u*Y u≤6*r:=by
    have W:=mul_le_mul U.2 (M u U).2 (M u U).1 (by norm_num:0≤(1:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left W r0.le]
  rw [abs_le]
  dsimp [G,tensorZeroG] at H
  constructor <;>nlinarith [mul_le_mul_of_nonneg_left U.2 r0.le]

lemma tensor_zero_ratio_deriv {Y D:ℝ→ℝ} {u:ℝ} (u0:u≠0) (f0:f 3 u≠0)
    (J:HasDerivAt Y (D u) u):
    HasDerivAt (fun v=>Y v/v) (tensorZeroWronskian Y D u/(f 3 u*u^2)) u:=by
  apply (J.fun_div (hasDerivAt_id' u) u0).congr_deriv
  unfold tensorZeroWronskian
  field_simp [u0,f0] <;>ring

theorem tensor_zero_mode_quantitative_match {r δ:ℝ} (r0:0<r) (r1:r≤1) (δ0:0<δ) (δ1:δ≤1/2)
    {Y D Z:ℝ→ℝ} (J:RealExteriorWave 0 12 r Y D Z) (DC:ContinuousOn D (Icc 0 1))
    (src:Y 0=r) (T:HasDerivWithinAt Y (D 1) (Iic 1) 1) (tip:D 1=0):
    let e:=22*δ+13*r/δ^4
    (∀u∈Icc (0:ℝ) 1,|Y u-u|≤5*e)∧|D 0-1|≤15*e+36*r:=by
  let e:=22*δ+13*r/δ^4
  have e0:0≤e:=by dsimp [e];positivity
  have bounds:=tensor_zero_mode_field_bound r0 J src T tip
  have d:=tensor_zero_mode_slope_bound r0 r1 J DC src T tip
  have wb:=tensor_zero_W_bound r0 r1 J DC src T tip
  let a:=2*Y (1/2)
  have mid:(1/2:ℝ)∈Icc 0 1:=by norm_num
  have a0:0≤a:=by dsimp [a];linarith [(bounds _ mid).1]
  have a1:a≤4:=by dsimp [a];linarith [(bounds _ mid).2]
  have CL:ContinuousOn (fun u=>Y u/u) (Icc δ (1-δ)):=
    (J.fieldC.mono (fun u (U:u∈Icc δ (1-δ))=>⟨δ0.le.trans U.1,by linarith [U.2]⟩)).div
      continuous_id.continuousOn (fun u (U:u∈Icc δ (1-δ))=>ne_of_gt (δ0.trans_le U.1))
  have Rder:∀u∈Ioo δ (1-δ),
      HasDerivAt (fun v=>Y v/v) (tensorZeroWronskian Y D u/(f 3 u*u^2)) u:=by
    intro u U
    have V:u∈Ioo (0:ℝ) 1:=⟨δ0.trans U.1,by linarith [U.2]⟩
    exact tensor_zero_ratio_deriv V.1.ne' (ExtremeOuter.extreme_f_pos ⟨V.1.le,V.2⟩).ne' (J.fieldD u V)
  have Rbound:∀u∈Ioo δ (1-δ),|tensorZeroWronskian Y D u/(f 3 u*u^2)|≤13*r/δ^4:=by
    intro u U
    have V:u∈Ioo (0:ℝ) 1:=⟨δ0.trans U.1,by linarith [U.2]⟩
    have f0:=ExtremeOuter.extreme_f_pos ⟨V.1.le,V.2⟩
    have E:(1-u)^2≤f 3 u:=by
      rw [exact_extreme_factor]
      exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [V.1.le,sq_nonneg u])
    have u2:δ^2≤u^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr U.1.le) (show 0≤u+δ by linarith [V.1])]
    have v2:δ^2≤(1-u)^2:=by nlinarith [mul_nonneg (show 0≤1-u-δ by linarith [U.2.le]) (show 0≤1-u+δ by linarith [V.2])]
    have h:δ^4≤f 3 u*u^2:=by nlinarith [mul_le_mul (v2.trans E) u2 (sq_nonneg δ) f0.le]
    rw [abs_div,abs_of_pos (mul_pos f0 (sq_pos_of_pos V.1))]
    exact (div_le_div_of_nonneg_right (wb u ⟨V.1.le,V.2.le⟩) (mul_nonneg f0.le (sq_nonneg u))).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h)
  have interior:∀u∈Icc δ (1-δ),|Y u-a*u|≤13*r/δ^4:=by
    intro u U
    have M:(1/2:ℝ)∈Icc δ (1-δ):=⟨δ1,by linarith⟩
    have H:=real_radial_Lipschitz (by positivity) CL Rder Rbound U M
    have G:|u-(1/2:ℝ)|≤1:=by rw [abs_le];constructor <;>linarith [U.1,U.2]
    have B:|Y u/u-a|≤13*r/δ^4:=by
      have A:Y (1/2)/(1/2:ℝ)=a:=by unfold a;ring
      rw [A] at H
      exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left G (show 0≤13*r/δ^4 by positivity)])
    have u0:0<u:=δ0.trans_le U.1
    have E:Y u-a*u=(Y u/u-a)*u:=by field_simp [u0.ne'] <;>ring
    rw [E,abs_mul,abs_of_pos u0]
    exact (mul_le_mul_of_nonneg_right B u0.le).trans
      (by nlinarith [mul_le_mul_of_nonneg_left (show u≤1 by linarith [U.2]) (show 0≤13*r/δ^4 by positivity)])
  have Lip:∀u v:ℝ,u∈Icc 0 1→v∈Icc 0 1→|Y u-Y v|≤18*|u-v|:=by
    intro u v U V
    apply real_radial_Lipschitz (by norm_num) J.fieldC J.fieldD _ U V
    intro x X
    rw [abs_of_nonneg (d x X).1]
    exact (d x X).2
  have global:∀u∈Icc (0:ℝ) 1,|Y u-a*u|≤e:=by
    intro u U
    let v:=max δ (min u (1-δ))
    have V:v∈Icc δ (1-δ):=⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
    have V':v∈Icc (0:ℝ) 1:=⟨δ0.le.trans V.1,by linarith [V.2]⟩
    have dist:|u-v|≤δ:=by
      unfold v
      by_cases L:u<δ
      · have N:min u (1-δ)=u:=min_eq_left (by linarith)
        rw [N,max_eq_left L.le,abs_of_nonpos (sub_nonpos.mpr L.le)]
        linarith [U.1]
      · by_cases R:1-δ<u
        · rw [min_eq_right R.le,max_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr R.le)]
          linarith [U.2]
        · rw [min_eq_left (le_of_not_gt R),max_eq_right (le_of_not_gt L),sub_self,abs_zero]
          exact δ0.le
    calc
      |Y u-a*u|=|(Y u-Y v)+(Y v-a*v)-a*(u-v)|:=by congr 1;ring
      _≤|Y u-Y v|+|Y v-a*v|+|a*(u-v)|:=by
        have H:=abs_sub ((Y u-Y v)+(Y v-a*v)) (a*(u-v))
        linarith [abs_add_le (Y u-Y v) (Y v-a*v)]
      _≤e:=by
        rw [abs_mul,abs_of_nonneg a0]
        have H:=Lip u v U V'
        have J:=interior v V
        have N:=mul_le_mul a1 dist (abs_nonneg _) (by norm_num:0≤(4:ℝ))
        dsimp [e]
        linarith
  let H:=fun u=>tensorZeroG r Y D u/(2*r)+a*u^2/2
  have HC:ContinuousOn H (Icc 0 1):=
    ((tensor_zero_G_cont J DC).div_const _).add
      (((continuous_id.pow 2).const_mul a).div_const 2).continuousOn
  have Hd:∀u∈Ioo (0:ℝ) 1,HasDerivAt H (a*u-Y u) u:=by
    intro u U
    have H0:=((tensor_zero_G_deriv J U).div_const (2*r)).fun_add
      (((hasDerivAt_id' u).fun_pow 2).const_mul a |>.div_const 2)
    apply H0.congr_deriv
    field_simp [r0.ne'] <;>ring
  have HL:=real_radial_Lipschitz e0 HC Hd (fun u U=>by rw [abs_sub_comm];exact global u ⟨U.1.le,U.2.le⟩)
    (show (1:ℝ)∈Icc 0 1 by norm_num) (show (0:ℝ)∈Icc 0 1 by norm_num)
  have H0:H 0= -1/2:=by
    unfold H tensorZeroG tensorZeroWronskian
    simp [f,src];field_simp [r0.ne']
  have H1:H 1= -Y 1+a/2:=by
    unfold H tensorZeroG tensorZeroWronskian
    norm_num [f];field_simp [r0.ne'] <;>ring
  rw [H0,H1] at HL
  norm_num at HL
  have Y1:=global 1 (by norm_num)
  rw [mul_one,abs_le] at Y1
  have ac:|a-1|≤4*e:=by
    rw [abs_le] at HL ⊢
    constructor <;>linarith
  have limit:∀u∈Icc (0:ℝ) 1,|Y u-u|≤5*e:=by
    intro u U
    calc
      |Y u-u|=|(Y u-a*u)+(a-1)*u|:=by congr 1;ring
      _≤|Y u-a*u|+|(a-1)*u|:=abs_add_le _ _
      _≤5*e:=by
        rw [abs_mul,abs_of_nonneg U.1]
        have H:=mul_le_mul ac U.2 U.1 (show 0≤4*e by positivity)
        linarith [global u U]
  let F:=fun u=>f 3 u*D u-f 3 u
  have fC:ContinuousOn (f 3) (Icc 0 1):=fun u _=>(fp_is_deriv 3 u).continuousAt.continuousWithinAt
  have FC:ContinuousOn F (Icc 0 1):=(fC.mul DC).sub fC
  have FD:∀u∈Ioo (0:ℝ) 1,HasDerivAt F
      (V 3 0 12 u*(Y u-u)+2*r*D u) u:=by
    intro u U
    apply (((fp_is_deriv 3 u).fun_mul (J.slopeD u U)).fun_sub (fp_is_deriv 3 u)).congr_deriv
    have E:=J.eqn u U
    unfold RNRealOp V fp at E
    unfold V fp
    linear_combination (norm:=ring) E
  have Fb:∀u∈Ioo (0:ℝ) 1,|V 3 0 12 u*(Y u-u)+2*r*D u|≤15*e+36*r:=by
    intro u U
    have P:|V 3 0 12 u|≤3:=by
      unfold V
      rw [abs_le]
      constructor <;>nlinarith [sq_nonneg (u-1/2),mul_nonneg U.1.le (sub_nonneg.mpr U.2.le)]
    have H:=abs_add_le (V 3 0 12 u*(Y u-u)) (2*r*D u)
    rw [abs_mul,abs_of_nonneg (by positivity [(d u U).1]:0≤2*r*D u)] at H
    have W:=mul_le_mul P (limit u ⟨U.1.le,U.2.le⟩) (abs_nonneg _) (by norm_num:0≤(3:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left (d u U).2 r0.le]
  have Fb0:=real_radial_Lipschitz (by positivity:0≤15*e+36*r) FC FD Fb
    (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
  have F0:F 0=D 0-1:=by simp [F,f]
  have F1:F 1=0:=by norm_num [F,f]
  rw [F0,F1] at Fb0
  norm_num at Fb0
  exact ⟨limit,Fb0⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
