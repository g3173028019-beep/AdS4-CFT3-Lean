import AdS4CFT3.MABJMLocalFlow
/-! Leading planar localization flavor-current response at the UV and
mass-deformed IR extrema. The SU(3) Cartan directions preserve the
superpotential constraint by varying the three equivalent R charges
with sum zero. We differentiate the genuine square-root free energy,
and obtain the normalized response ratio √3. The conversion to
current two-point normalization is the standard SCFT Ward input. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

def flavorTrial (D C a b c s:ℝ):ℝ:=boundaryRatio C (D+a*s) (D+b*s) (D+c*s)
def chargeNorm (a b c:ℝ):ℝ:=a^2+b^2+c^2

theorem flavor_product_expansion {D C a b c:ℝ}(h:a+b+c=0)(s:ℝ):
    C*(D+a*s)*(D+b*s)*(D+c*s)-C*D^3=
      -(C*D/2)*chargeNorm a b c*s^2+C*a*b*c*s^3:=by
  unfold chargeNorm
  have q:a*b+a*c+b*c=-(a^2+b^2+c^2)/2:=by nlinarith [congrArg (fun z:ℝ=>z^2) h]
  calc
    _=C*D^2*(a+b+c)*s+C*D*(a*b+a*c+b*c)*s^2+C*a*b*c*s^3:=by ring
    _=_:=by rw [h,q];ring

theorem flavor_quadratic_limit {D C a b c:ℝ}(h:a+b+c=0)(hD:0<D)(hC:0<C):
    Tendsto (fun s=>(flavorTrial D C a b c s-flavorTrial D C a b c 0)/s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-(C*D)*chargeNorm a b c/sqrt (C*D^3))) :=by
  let P:=fun s:ℝ=>C*(D+a*s)*(D+b*s)*(D+c*s)
  have P0:P 0=C*D^3:=by unfold P;ring
  have pc:Continuous P:=by unfold P;fun_prop
  have pl:Tendsto P (𝓝[≠] (0:ℝ)) (𝓝 (C*D^3)):=by simpa [P0] using pc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=0) (s:={0}ᶜ))
  have q0:0<C*D^3:=by positivity
  have den:Tendsto (fun s=>sqrt (P s)+sqrt (C*D^3)) (𝓝[≠] (0:ℝ))
    (𝓝 (sqrt (C*D^3)+sqrt (C*D^3))):=pl.sqrt.add tendsto_const_nhds
  have denpos:0<sqrt (C*D^3)+sqrt (C*D^3):=by positivity
  have ee:Tendsto (fun s:ℝ=>4*(-(C*D/2)*chargeNorm a b c+C*a*b*c*s))
    (𝓝[≠] (0:ℝ)) (𝓝 (4*(-(C*D/2)*chargeNorm a b c+C*a*b*c*0))):=
    (continuousAt_const.add (continuousAt_id.const_mul (C*a*b*c))).const_mul 4 |>.tendsto.mono_left nhdsWithin_le_nhds
  have rr:=ee.div den denpos.ne'
  have ev:∀ᶠ s in 𝓝[≠] (0:ℝ), 0<P s:=pl.eventually (eventually_gt_nhds q0)
  have eq:∀ᶠ s in 𝓝[≠] (0:ℝ),
      (4*(-(C*D/2)*chargeNorm a b c+C*a*b*c*s))/(sqrt (P s)+sqrt (C*D^3))=
      (flavorTrial D C a b c s-flavorTrial D C a b c 0)/s^2:=by
    filter_upwards [ev,self_mem_nhdsWithin (a:=0) (s:={0}ᶜ)] with s hp hs
    have hn:s≠0:=by simpa using hs
    have dp:0<sqrt (P s)+sqrt (C*D^3):=by positivity
    have ep:=flavor_product_expansion (C:=C) (D:=D) h s
    change P s-C*D^3=_ at ep
    have sq:=Real.sq_sqrt hp.le
    have sq0:=Real.sq_sqrt q0.le
    have bv:flavorTrial D C a b c s=4*sqrt (P s):=rfl
    have b0:flavorTrial D C a b c 0=4*sqrt (C*D^3):=by rw [show flavorTrial D C a b c 0=4*sqrt (P 0) by rfl,P0]
    rw [bv,b0]
    field_simp [hn,dp.ne']
    nlinarith [congrArg (fun z:ℝ=>4*z) ep]
  have zz:=rr.congr' eq
  convert zz using 1
  have n:sqrt (C*D^3)≠0:=(sqrt_pos.mpr q0).ne'
  field_simp [n]
  ring

theorem UV_flavor_response {a b c:ℝ}(h:a+b+c=0):
    Tendsto (fun s=>(flavorTrial (1/2) (1/2) a b c s-flavorTrial (1/2) (1/2) a b c 0)/s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-chargeNorm a b c)) :=by
  have e:sqrt ((1/2:ℝ)*(1/2)^3)=1/4:=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by norm_num)).mp
    rw [sq_sqrt (by norm_num)];norm_num
  have hh:=flavor_quadratic_limit (D:=1/2) (C:=1/2) h (by norm_num) (by norm_num)
  rw [e] at hh
  convert hh using 2 <;> ring

theorem IR_flavor_response {a b c:ℝ}(h:a+b+c=0):
    Tendsto (fun s=>(flavorTrial (1/3) 1 a b c s-flavorTrial (1/3) 1 a b c 0)/s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-sqrt 3*chargeNorm a b c)) :=by
  have p:0<sqrt (3:ℝ):=sqrt_pos.mpr (by norm_num)
  have e:sqrt ((1:ℝ)*(1/3)^3)=1/(3*sqrt 3):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by norm_num),div_pow,div_pow,mul_pow,sq_sqrt (by norm_num)]
    norm_num
  have hh:=flavor_quadratic_limit (D:=1/3) (C:=1) h (by norm_num) (by norm_num)
  rw [e] at hh
  convert hh using 2
  field_simp [p.ne']

theorem response_ratio {a b c:ℝ}(hn:chargeNorm a b c≠0):
    (-sqrt 3*chargeNorm a b c)/(-chargeNorm a b c)=sqrt 3:=by field_simp [hn]

#print axioms UV_flavor_response
#print axioms IR_flavor_response
#print axioms flavor_quadratic_limit
end AdS4CFT3.MABJM
