import AdS4CFT3.MellinEinsteinTree
import AdS4CFT3.MellinLoopTail
/-! # Rigorous trigamma remainders and the pure-Einstein tree derivative tail
The rational upper/lower bounds telescope against the exact Basel tail.
The leading large-spin derivative needs the third reciprocal power, and
the error is controlled before multiplying by the growing quadratic factor. -/
namespace AdS4CFT3.MellinEinsteinBasel
open Real Filter Finset MellinInversionZeta
open scoped Topology
noncomputable section
def U (x:ℝ):=1/x-1/(2*x^2)+1/(6*x^3)
def L (x:ℝ):=U x-1/(6*x^4)
theorem gapU {x:ℝ}(hx:0<x):U x-U (x+1)-1/(x+1)^2=1/(6*x^3*(x+1)^3):=by unfold U;field_simp <;>ring
theorem gapL {x:ℝ}(hx:0<x):1/(x+1)^2-(L x-L (x+1))=(4*x^3+5*x^2+3*x+1)/(6*x^4*(x+1)^4):=by unfold L U;field_simp <;>ring
theorem limits:Tendsto U atTop (𝓝 0) ∧ Tendsto L atTop (𝓝 0):=by
  have inv:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have u:U=fun x:ℝ=>x⁻¹-(1/2)*x⁻¹^2+(1/6)*x⁻¹^3:=by funext x;unfold U;simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];ring
  have l:L=fun x:ℝ=>U x-(1/6)*x⁻¹^4:=by funext x;unfold L;simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];ring
  have hu:Tendsto U atTop (𝓝 0):=by rw [u];simpa using (inv.sub ((inv.pow 2).const_mul (1/2:ℝ))).add ((inv.pow 3).const_mul (1/6:ℝ))
  exact ⟨hu,by rw [l];simpa using hu.sub ((inv.pow 4).const_mul (1/6:ℝ))⟩
def T (j:ℕ):ℝ:=π^2/6-(H j:ℝ)
theorem tel (f:ℝ→ℝ)(j N:ℕ):∑k∈range N,(f (j+k)-f (j+k+1))=f j-f (j+N):=by
  induction N with
  | zero=>simp
  | succ N ih=>rw [sum_range_succ,ih];push_cast;ring_nf
theorem bounds (j:ℕ)(hj:0<j):L j≤T j ∧ T j≤U j:=by
  have z:= (tail j).tendsto_sum_nat
  have c:Tendsto (fun N:ℕ=>(j:ℝ)+N) atTop atTop:=tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have ll:= (tendsto_const_nhds (x:=L (j:ℝ))).sub (limits.2.comp c)
  have uu:= (tendsto_const_nhds (x:=U (j:ℝ))).sub (limits.1.comp c)
  simp only [sub_zero,Function.comp_def] at ll uu
  constructor
  · apply le_of_tendsto_of_tendsto' ll z;intro N;rw [←tel]
    apply sum_le_sum;intro k _;have j':0<(j:ℝ):=by exact_mod_cast hj
    have h:0<(j:ℝ)+k:=by positivity
    have g:=gapL h;unfold zeta;push_cast;rw [show (k:ℝ)+(j+1)=j+k+1 by ring]
    have p:0≤(4*((j:ℝ)+k)^3+5*((j:ℝ)+k)^2+3*((j:ℝ)+k)+1)/(6*((j:ℝ)+k)^4*((j:ℝ)+k+1)^4):=by positivity
    linarith
  · apply le_of_tendsto_of_tendsto' z uu;intro N;rw [←tel]
    apply sum_le_sum;intro k _;have j':0<(j:ℝ):=by exact_mod_cast hj
    have h:0<(j:ℝ)+k:=by positivity
    have g:=gapU h;unfold zeta;push_cast;rw [show (k:ℝ)+(j+1)=j+k+1 by ring]
    have p:0≤1/(6*((j:ℝ)+k)^3*((j:ℝ)+k+1)^3):=by positivity
    linarith
def x (j:ℕ):ℝ:=j+6
def v (j:ℕ):ℝ:=1/x j
theorem xp (j:ℕ):0<x j:=by unfold x;positivity
theorem v0:Tendsto v atTop (𝓝 0):=by
  have l:=(tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1).comp (tendsto_add_atTop_nat 6)
  change Tendsto (fun j:ℕ=>1/((j:ℝ)+6)) atTop (𝓝 0)
  simpa [Function.comp_def] using l
def approx (t:ℝ):=64*(88+708*t+1879*t^2+1746*t^3+175*t^4-78*t^5+216*t^6)/
    (3*(1+t)*(1+2*t)*(1+3*t)*(1+4*t))
def err (t:ℝ):=(64/6)*(2*t+10*t^2+18*t^3)
def treeD (k:ℕ):ℝ:=deriv (MellinEinsteinTree.path k) 0
theorem th (j:ℕ):approx (v j)-err (v j)≤x j*treeD (j+6) ∧ x j*treeD (j+6)≤approx (v j):=by
  let k:=j+6
  have id:(k:ℝ)=x j:=by simp [k,x]
  have k0:0<k:=by dsimp [k];omega
  have h:=bounds k k0;have xx:=xp j
  let a:ℝ:=(2*x j+1)*(1+(MellinEinsteinTree.s4 k:ℝ))
  let b:ℝ:=MellinEinsteinTree.z k
  have bpos:0<b:=by dsimp [b,MellinEinsteinTree.z];push_cast;positivity
  have q:treeD k= -64*(a-b*T k):=by unfold treeD a b T;rw [(MellinEinsteinTree.measured _).deriv];unfold MellinEinsteinTree.rational;push_cast;rw [id];ring
  have vhi:approx (v j)=x j*(-64)*(a-b*U (x j)):=by
    unfold approx v a b U MellinEinsteinTree.s4 MellinEinsteinTree.z;push_cast;rw [id];field_simp [xx.ne'] <;>ring
  have vlo:err (v j)=x j*(64*b)/(6*(x j)^4):=by unfold err v b MellinEinsteinTree.z;push_cast;rw [id];field_simp [xx.ne'] <;>ring
  change _≤x j*treeD k ∧ x j*treeD k≤_
  rw [q,vhi,vlo];unfold L at h;rw [id] at h
  have mon (s t:ℝ)(hs:s≤t):x j*(-64)*(a-b*s)≤x j*(-64)*(a-b*t):=by
    have b':0≤64*x j*b:=by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hs b']
  constructor
  · calc
      _ = x j*(-64)*(a-b*(U (x j)-1/(6*(x j)^4))):=by simp only [div_eq_mul_inv,mul_inv_rev];ring
      _ ≤ x j*(-64)*(a-b*T k):=mon _ _ h.1
      _ = _:=by ring
  · convert! mon (T k) (U (x j)) h.2 using 1;ring
set_option maxHeartbeats 900000 in
theorem tree_slope:Tendsto (fun j=>x j*treeD (j+6)) atTop (𝓝 (5632/3)):=by
  have c:ContinuousAt approx 0:=by unfold approx;fun_prop (disch:=norm_num)
  have a:Tendsto (fun j=>approx (v j)) atTop (𝓝 (5632/3)):=by
    have l:=c.tendsto.comp v0;norm_num [approx] at l ⊢;exact l
  have ce:ContinuousAt err 0:=by unfold err;fun_prop
  have e:Tendsto (fun j=>err (v j)) atTop (𝓝 0):=by
    have l:=ce.tendsto.comp v0;rw [show err 0=0 by norm_num [err]] at l;exact l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using a.sub e) a (fun j=>(th j).1) (fun j=>(th j).2)
#print axioms bounds
#print axioms tree_slope
end
end AdS4CFT3.MellinEinsteinBasel
