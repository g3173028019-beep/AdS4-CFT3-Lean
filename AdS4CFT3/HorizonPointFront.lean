import AdS4CFT3.HorizonButterfly
import AdS4CFT3.HorizonPointKernel
/-! # The same butterfly threshold for a spatially localized shell
For nonzero observation speed no sheet approximation is used: on a ray,
the inverse Fourier integral of the unit point-source modes decays outside
κ/m and grows inside κ/m. No boundary four-point function is assumed. -/
noncomputable section
open Filter Real
open scoped Topology
namespace AdS4CFT3.Planar.Hor.PointShock
theorem mode_normalization{m:ℝ}(hm:0<m)(p:ℝ):
 let z:=screenExp m p
 rightMode z 0=leftMode z 0 ∧ deriv (rightMode z) 0-deriv (leftMode z) 0= -1 ∧
 (∀x,deriv (deriv (rightMode z)) x=(m^2+p^2)*rightMode z x) ∧
 (∀x,deriv (deriv (leftMode z)) x=(m^2+p^2)*leftMode z x):=by
  dsimp only
  have n:screenExp m p≠0:=(pos hm p).ne'
  have h:(screenExp m p)^2=m^2+p^2:=Real.sq_sqrt (by positivity)
  exact ⟨(mode_jump n).1,(mode_jump n).2,fun x=>by rw [rightODE n,h],fun x=>by rw [leftODE n,h]⟩
def strength(κ m v t:ℝ):=Real.exp (κ*t)*axis m (v*t)
theorem outside {κ m v:ℝ}(hm:0<m)(hv:0<v)(out:κ<m*v):
    Tendsto (strength κ m v) atTop (𝓝 0):=by
  have k:κ-m*v<0:=by linarith
  have t:Tendsto (fun t:ℝ=>Real.exp ((κ-m*v)*t)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg k)
  have h:Tendsto (fun t:ℝ=>Real.exp ((κ-m*v)*t)*(Real.exp m*axis m 1)) atTop (𝓝 0):=by simpa using t.mul_const (Real.exp m*axis m 1)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun t=>mul_nonneg (Real.exp_pos _).le (axis_nonneg ..))) _ h
  filter_upwards [(tendsto_id.const_mul_atTop hv).eventually_ge_atTop 1] with t ht
  calc
    strength κ m v t ≤ Real.exp (κ*t)*(Real.exp (-m*(v*t-1))*axis m 1):=mul_le_mul_of_nonneg_left (upper hm ht) (Real.exp_pos _).le
    _ = _:=by rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add];congr 2;ring
theorem inside {κ m v:ℝ}(hm:0<m)(hv:0<v)(hin:m*v<κ):
    Tendsto (strength κ m v) atTop atTop:=by
  let M:=(m+κ/v)/2
  have a:m<M:=by unfold M;have := (lt_div_iff₀ hv).2 hin;linarith
  have b:0<κ-M*v:=by unfold M;field_simp [hv.ne'];nlinarith 
  let C:=(M-m)/(2*M*π)
  have c:0<C:=by unfold C;have p:0<M:=hm.trans a;exact div_pos (sub_pos.mpr a) (by positivity)
  have h:Tendsto (fun t:ℝ=>C*Real.exp ((κ-M*v)*t)) atTop atTop:=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop b)).const_mul_atTop c
  apply tendsto_atTop_mono' atTop _ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  calc
    C*Real.exp ((κ-M*v)*t)=Real.exp (κ*t)*(C*Real.exp (-M*(v*t))):=by
      rw [mul_left_comm,←Real.exp_add];congr 2;ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (lower hm (mul_pos hv ht) a) (Real.exp_pos _).le
theorem threshold {a v:ℝ}(ha:a<3)(hv:0<v):
  (vB a<v→Tendsto (strength (kap a) (screening a) v) atTop (𝓝 0)) ∧
  (v<vB a→Tendsto (strength (kap a) (screening a) v) atTop atTop):=by
  have m:0<screening a:=Real.sqrt_pos.2 (by linarith)
  constructor
  · intro h;apply outside m hv;simpa [mul_comm] using (div_lt_iff₀ m).mp h
  · intro h;apply inside m hv;simpa [mul_comm] using (lt_div_iff₀ m).mp h
end AdS4CFT3.Planar.Hor.PointShock
