import AdS4CFT3.ThermalRobinCatalan
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! The coalescing spatial curvature is a genuine absolutely controlled
Hurwitz series, with half-integer cubic moment exactly 7 ζ(3). -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology BigOperators
noncomputable section

def invCube (x:ℝ)(j:ℕ):ℝ:=1/(x+j)^3
def aperyZ:ℝ:=∑' j:ℕ,invCube 1 j
lemma invCube_sum {x:ℝ}(X:0<x):Summable (invCube x):=by
  apply ((Real.summable_one_div_nat_add_rpow x (3:ℝ)).mpr (by norm_num)).congr
  intro j;simp only[Real.rpow_ofNat,invCube,add_comm];rw[abs_of_pos (by positivity)]
lemma aperyZ_pos:0<aperyZ:=(invCube_sum one_pos).tsum_pos (fun j=>by unfold invCube;positivity) 0 (by norm_num [invCube])
lemma aperyZ_eq_zeta:(aperyZ:ℂ)=riemannZeta 3:=by
  rw[aperyZ,Complex.ofReal_tsum,zeta_eq_tsum_one_div_nat_add_one_cpow (s:=(3:ℂ)) (by norm_num)]
  apply tsum_congr;intro j;unfold invCube;push_cast;rw[Complex.cpow_ofNat];ring

lemma half_cubic_moment:(∑' j:ℕ,invCube (1/2) j)=7*aperyZ:=by
  let f:=invCube 1
  have E:(fun j:ℕ=>f (2*j))=fun j=>invCube (1/2) j/8:=by
    funext j;unfold f invCube;push_cast;field_simp [show (0:ℝ)<1+2*j by positivity,show (0:ℝ)<1/2+j by positivity] <;> ring
  have O:(fun j:ℕ=>f (2*j+1))=fun j=>f j/8:=by
    funext j;unfold f invCube;push_cast;field_simp [show (0:ℝ)<1+(2*j+1) by positivity,show (0:ℝ)<1+j by positivity] <;> ring
  have H:=tsum_even_add_odd (f:=f) (E ▸ (invCube_sum (by norm_num : (0:ℝ)<1/2)).div_const 8) (O ▸ (invCube_sum one_pos).div_const 8)
  rw[E,O,tsum_div_const,tsum_div_const] at H
  change _+aperyZ/8=aperyZ at H;linarith only [H]

def bfDiffCube (s:ℝ)(j:ℕ):ℝ:=let t:ℝ:=1/2+j; 2*t/((t-s/2)^2*(t+s/2)^2)
lemma bfDiffCube_bound {s:ℝ}(S:0<s)(U:s<1/2)(j:ℕ):‖bfDiffCube s j‖≤8*invCube (1/2) j:=by
  let t:ℝ:=1/2+j
  have T:1/2≤t:=by unfold t;linarith [show (0:ℝ)≤j by positivity]
  have P:0<t:=by linarith
  have A:0<t-s/2:=by linarith
  have B:0<t+s/2:=by linarith
  have L:(t/2)^2*t^2≤(t-s/2)^2*(t+s/2)^2:=by
    gcongr <;> linarith
  change ‖2*t/((t-s/2)^2*(t+s/2)^2)‖≤8*(1/t^3)
  rw[Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [L]
lemma bfDiffCube_zero (j:ℕ):bfDiffCube 0 j=2*invCube (1/2) j:=by
  unfold bfDiffCube invCube;dsimp;ring_nf
  field_simp [show (0:ℝ)<1/2+j by positivity] <;> ring
lemma bfDiffCube_cont (j:ℕ):ContinuousAt (fun s=>bfDiffCube s j) 0:=by
  unfold bfDiffCube;dsimp
  fun_prop (disch:=norm_num <;> positivity)
lemma triGap_quotient {s:ℝ}(S:0<s)(U:s<1):
    triGap s/s=∑' j:ℕ,bfDiffCube s j:=by
  rw[triGap_series S U,←(invSquare_sum _).tsum_sub (invSquare_sum _),←tsum_div_const]
  apply tsum_congr;intro j;let t:ℝ:=1/2+j
  have Z:0≤(j:ℝ):=by positivity
  have A:0<t-s/2:=by unfold t;linarith
  have B:0<t+s/2:=by unfold t;linarith
  have X:abscissa s 0+j=t-s/2:=by unfold t abscissa;ring
  have Y:abscissa s 0+s+j=t+s/2:=by unfold t abscissa;ring
  simp only[invSquare,X,Y];change (1/(t-s/2)^2-1/(t+s/2)^2)/s=2*t/((t-s/2)^2*(t+s/2)^2)
  let a:=t-s/2;let b:=t+s/2
  have H:b^2-a^2=2*t*s:=by unfold a b;ring
  have N:a≠0:=A.ne';have M:b≠0:=B.ne'
  change (1/a^2-1/b^2)/s=2*t/(a^2*b^2)
  field_simp[N,M,S.ne'];linear_combination H

theorem bf_triGap_limit:Tendsto (fun s:ℝ=>triGap s/s) (𝓝[>]0) (𝓝 (14*aperyZ)):=by
  have H:=tendsto_tsum_of_dominated_convergence (𝓕:=𝓝[>](0:ℝ)) (f:=bfDiffCube) (g:=fun j=>2*invCube (1/2) j)
    ((invCube_sum (by norm_num:(0:ℝ)<1/2)).mul_left 8)
    (fun j=>by rw[←bfDiffCube_zero];exact (bfDiffCube_cont j).continuousWithinAt.tendsto)
    (by filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1/2)] with s S using bfDiffCube_bound S.1 S.2)
  rw[tsum_mul_left,half_cubic_moment,show 2*(7*aperyZ)=14*aperyZ by ring] at H
  apply H.congr';filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with s S using (triGap_quotient S.1 S.2).symm

#print axioms bf_triGap_limit
end
end AdS4CFT3.Scalar.Thermal
