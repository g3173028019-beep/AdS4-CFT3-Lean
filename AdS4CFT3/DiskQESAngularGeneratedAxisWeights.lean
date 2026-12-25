import AdS4CFT3.DiskQESAngularRegularFirstAxisSource

/-!
# Both full physical branch weights of the actual generated cubic source

For n≥2, the singular n companion multiplies the first source
by at most B_n²/(1-t²)²=(1-t)^(n-2)/(1+t)^(n+2), finite at
the axis. The third harmonic exact cancellation makes its singular
3n companion product proportional to a regular polynomial and
B_n^6. Both axis-side and rim-side weights therefore admit
finite limits for the actual noncompact generated source.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk Harmonic

def axialSquareRatio (n t : ℝ) := (1-t)^(n-2)/(1+t)^(n+2)

theorem axial_square_ratio_identity (n : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (B n t)^2/(axisGap t)^2=axialSquareRatio n t := by
  have A:0<1-t:=sub_pos.mpr T.2
  have C:0<1+t:=by linarith only [T.1]
  unfold B ratio axialSquareRatio axisGap
  rw [←rpow_two,←rpow_mul (div_nonneg A.le C.le),show n/2*(2:ℝ)=n by ring,
    div_rpow A.le C.le,show 1-t^2=(1-t)*(1+t) by ring,
    rpow_sub A,rpow_add C,rpow_two,rpow_two]
  field_simp [(rpow_pos_of_pos C n).ne',A.ne',C.ne'] <;>ring

theorem regular_B_cube (n : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    B (3*n) t=(B n t)^3 := by
  unfold B
  rw [←rpow_natCast,←rpow_mul (pos T.1.le T.2).le]
  congr 1;push_cast;ring

theorem first_axis_weight_formula {n : ℝ} (N : 2≤n) (c : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    anchorMode n t*((c^3*n^3/8)*axisFirstSourceFactor n t*(B n t)^3/(axisGap t)^2)=
      (c^3*n^3/8)*axisFirstSourceFactor n t*
        ((1+n*t)*(B n t)^2-(1-n*t))/wr n*axialSquareRatio n t ∧
    U n t*((c^3*n^3/8)*axisFirstSourceFactor n t*(B n t)^3/(axisGap t)^2)=
      (c^3*n^3/8)*axisFirstSourceFactor n t*(1+n*t)*(B n t)^2*axialSquareRatio n t := by
  have N1:1<n:=by linarith only [N]
  have V:0<B n t:=rpow_pos_of_pos (pos T.1.le T.2) _
  have E:axisGap t≠0:=(gap T.1.le T.2).ne'
  rw [←axial_square_ratio_identity n T]
  unfold anchorMode U
  rw [reciprocal_power n T]
  constructor <;> field_simp [V.ne',E,(wr_pos N1).ne'] <;>ring

theorem third_axis_weight_formula {n : ℝ} (N : 1<n) (c : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    anchorMode (3*n) t*(-(c^3*n^3/8)*(axisF' n t+3*n*axisPoly n t/t^2)*(B n t)^3)=
      -(c^3*n^3/8)*(axisF' n t+3*n*axisPoly n t/t^2)*
        ((1+3*n*t)*(B n t)^6-(1-3*n*t))/wr (3*n) ∧
    U (3*n) t*(-(c^3*n^3/8)*(axisF' n t+3*n*axisPoly n t/t^2)*(B n t)^3)=
      -(c^3*n^3/8)*(axisF' n t+3*n*axisPoly n t/t^2)*(1+3*n*t)*(B n t)^6 := by
  have N3:1<3*n:=by linarith
  have V:0<B n t:=rpow_pos_of_pos (pos T.1.le T.2) _
  unfold anchorMode U
  rw [reciprocal_power (3*n) T,regular_B_cube n T]
  constructor <;>field_simp [V.ne',(wr_pos N3).ne'] <;>ring

theorem B_axis_continuous {n : ℝ} (N : 0<n):ContinuousAt (B n) 1 := by
  unfold B
  exact (ratioD (x:=1) (by norm_num)).continuousAt.rpow_const (Or.inr (by positivity))

theorem axial_square_ratio_continuous {n : ℝ} (N : 2≤n):ContinuousAt (axialSquareRatio n) 1 := by
  unfold axialSquareRatio
  have A:ContinuousAt (fun t:ℝ=>(1-t)^(n-2)) 1:=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (sub_nonneg.mpr N))
  have C:ContinuousAt (fun t:ℝ=>(1+t)^(n+2)) 1:=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (show (1:ℝ)+1≠0 by norm_num))
  exact A.div C (rpow_pos_of_pos (by norm_num) _).ne'

theorem first_axis_weight_limits {n : ℝ} (N : 2≤n) {j : ℝ→ℝ} (J : InteriorSource j):
    (∃L:ℝ,Tendsto (fun t=>anchorMode n t*sourceOne n (response n j) (responseSlope n j) t) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
    (∃L:ℝ,Tendsto (fun t=>U n t*sourceOne n (response n j) (responseSlope n j) t) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  let c:=exteriorAmplitude n j
  let f:=fun t:ℝ=>(c^3*n^3/8)*axisFirstSourceFactor n t*((1+n*t)*(B n t)^2-(1-n*t))/wr n*axialSquareRatio n t
  let g:=fun t:ℝ=>(c^3*n^3/8)*axisFirstSourceFactor n t*(1+n*t)*(B n t)^2*axialSquareRatio n t
  have A:=axis_first_factor_continuous n
  have C:=B_axis_continuous (show 0<n by linarith only [N])
  have R:=axial_square_ratio_continuous N
  have F:ContinuousAt f 1:=by unfold f;fun_prop
  have G:ContinuousAt g 1:=by unfold g;fun_prop
  constructor
  · refine ⟨f 1,?_⟩
    apply (F.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr'
    filter_upwards [actual_axis_first_source n J,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [E];exact (first_axis_weight_formula N c T).1.symm
  · refine ⟨g 1,?_⟩
    apply (G.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr'
    filter_upwards [actual_axis_first_source n J,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [E];exact (first_axis_weight_formula N c T).2.symm

theorem third_axis_weight_limits {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    (∃L:ℝ,Tendsto (fun t=>anchorMode (3*n) t*sourceThree n (response n j) (responseSlope n j) t) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
    (∃L:ℝ,Tendsto (fun t=>U (3*n) t*sourceThree n (response n j) (responseSlope n j) t) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  let c:=exteriorAmplitude n j
  let f:=fun t:ℝ=> -(c^3*n^3/8)*(axisF' n t+3*n*axisPoly n t/t^2)*((1+3*n*t)*(B n t)^6-(1-3*n*t))/wr (3*n)
  let g:=fun t:ℝ=> -(c^3*n^3/8)*(axisF' n t+3*n*axisPoly n t/t^2)*(1+3*n*t)*(B n t)^6
  have C:=B_axis_continuous (show 0<n by linarith only [N])
  have F:ContinuousAt f 1:=by unfold f axisF' axisPoly;fun_prop (disch:=norm_num)
  have G:ContinuousAt g 1:=by unfold g axisF' axisPoly;fun_prop (disch:=norm_num)
  constructor
  · refine ⟨f 1,?_⟩
    apply (F.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr'
    filter_upwards [actual_axis_third_source n J,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [E];exact (third_axis_weight_formula N c T).1.symm
  · refine ⟨g 1,?_⟩
    apply (G.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr'
    filter_upwards [actual_axis_third_source n J,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [E];exact (third_axis_weight_formula N c T).2.symm

#print axioms first_axis_weight_limits
#print axioms third_axis_weight_limits
end AdS4CFT3.DiskQES.Angular
