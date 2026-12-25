import AdS4CFT3.MABJMEndpoints
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Physical UV variables: t and the real hypermultiplet scalar y
(X=y²). Both have unit BPS falloff, and the interaction fixes their
quadratic UV coefficients. The result is an asymptotic residual
identity of the actual bulk BPS vector field, not a power-counting model. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

def flowY (t y:ℝ):ℝ:=y*H t

theorem lift_hyp_flow {T Y:ℝ→ℝ}{r:ℝ}
    (hy:HasDerivAt Y (flowY (T r) (Y r)) r):
    HasDerivAt (fun z=>(Y z)^2) (flowX (T r) ((Y r)^2)) r:=by
  convert hy.pow 2 using 1
  unfold flowY flowX;ring

def uvMultiplier (t y:ℝ):ℝ:=(1-t^2)*K t/(1-y^2)

theorem uv_multiplier_deriv {T Y:ℝ→ℝ}{a c:ℝ}
    (t0:T 0=0)(y0:Y 0=0)(dt:HasDerivAt T a 0)(dy:HasDerivAt Y c 0):
    HasDerivAt (fun z=>uvMultiplier (T z) (Y z)) 0 0:=by
  have A:HasDerivAt K 0 0:=by simpa [K] using K_deriv (t:=0) (by norm_num)
  have A':HasDerivAt K 0 (T 0):=by simpa [t0] using A
  have B:=((dt.pow 2).const_sub 1).fun_mul (A'.comp 0 dt)
  have C:HasDerivAt (fun z=>1-(Y z)^2) 0 0:=by
    simpa [y0] using (dy.pow 2).const_sub 1
  have D:=B.fun_div C (by simp [y0])
  simpa [uvMultiplier,t0,y0,K] using D

theorem uv_h_deriv {T:ℝ→ℝ}{a:ℝ}(t0:T 0=0)(dt:HasDerivAt T a 0):
    HasDerivAt (fun z=>H (T z)+1) (-3*a) 0:=by
  have A:HasDerivAt H (-3) 0:=by simpa [htD,H,K] using h_t (t:=0) (by norm_num)
  have A':HasDerivAt H (-3) (T 0):=by simpa [t0] using A
  simpa [t0,Function.comp_def] using (A'.comp 0 dt).const_add 1

theorem uv_slope {T:ℝ→ℝ}{a:ℝ}(h0:T 0=0)(h:HasDerivAt T a 0):
    Tendsto (fun z=>T z/z) (𝓝[≠] (0:ℝ)) (𝓝 a):=by
  simpa [h0,div_eq_mul_inv,mul_comm] using h.tendsto_slope_zero

theorem hyp_quadratic_limit {T Y:ℝ→ℝ}{a c:ℝ}
    (t0:T 0=0)(y0:Y 0=0)(dt:HasDerivAt T a 0)(dy:HasDerivAt Y c 0):
    Tendsto (fun z=>(flowY (T z) (Y z)+Y z)/z^2) (𝓝[≠] (0:ℝ)) (𝓝 (-3*a*c)):=by
  have hh:=uv_slope (T:=fun z=>H (T z)+1) (by norm_num [t0,H,K]) (uv_h_deriv t0 dt)
  have yy:=uv_slope y0 dy
  convert hh.mul yy using 1
  · funext z
    unfold flowY
    simp only [div_eq_mul_inv,← inv_pow]
    ring

theorem vec_quadratic_limit {T Y:ℝ→ℝ}{a c:ℝ}
    (t0:T 0=0)(y0:Y 0=0)(dt:HasDerivAt T a 0)(dy:HasDerivAt Y c 0):
    Tendsto (fun z=>(flowT (T z) ((Y z)^2)+T z)/z^2) (𝓝[≠] (0:ℝ)) (𝓝 (a^2-c^2/2)):=by
  have dm:=uv_multiplier_deriv t0 y0 dt dy
  have ds:HasDerivAt (fun z=>1-uvMultiplier (T z) (Y z)) 0 0:=by simpa using dm.const_sub 1
  have m0:uvMultiplier (T 0) (Y 0)=1:=by norm_num [uvMultiplier,t0,y0,K]
  have ms:=uv_slope (T:=fun z=>1-uvMultiplier (T z) (Y z)) (by rw [m0];ring) ds
  have mm:Tendsto (fun z=>uvMultiplier (T z) (Y z)) (𝓝[≠] (0:ℝ)) (𝓝 1):=by
    rw [←m0]
    exact dm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have tt:=uv_slope t0 dt
  have yy:=uv_slope y0 dy
  have s1:Tendsto T (𝓝[≠] (0:ℝ)) (𝓝 0):=by
    simpa only [t0] using dt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=0) (s:={0}ᶜ))
  have s2: Tendsto (fun z:ℝ=>1-T z) (𝓝[≠] (0:ℝ)) (𝓝 (1-0)):=tendsto_const_nhds.sub s1
  have L: Tendsto (fun z=>T z/z*((1-uvMultiplier (T z) (Y z))/z)+
      uvMultiplier (T z) (Y z)*((T z/z)^2-(Y z/z)^2/2*(1-T z)^3)) (𝓝[≠] (0:ℝ)) (𝓝 (a*0+1*(a^2-c^2/2*(1-0)^3))) :=
    (tt.mul ms).add (mm.mul ((tt.pow 2).sub (((yy.pow 2).div_const 2).mul (s2.pow 3))))
  convert L using 1
  · funext z
    unfold flowT F uvMultiplier
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  · ring

#print axioms lift_hyp_flow
#print axioms vec_quadratic_limit
#print axioms hyp_quadratic_limit
end AdS4CFT3.MABJM
