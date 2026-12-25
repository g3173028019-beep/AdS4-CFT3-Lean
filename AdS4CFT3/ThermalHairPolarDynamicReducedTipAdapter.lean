import AdS4CFT3.ThermalHairPolarDynamicAdvancedPacketAdapter

/-!
# Nonextremal tip formation of the shifted canonical packet

At the real future horizon R>0, s→0, lapse D>0 and
speed slope k>0 the actual common chart denominator
is R k + λD, strictly positive for a positive compact
harmonic. The incoming packet needs no separate
denominator assumption at such a tip.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

def ReducedPhysicalTip.fromNonextremalRealLimits {P:PhysicalWeylProblem} (B:WeylBackground P)
    {D k p₀ b₀:ℝ} (Dp:0<D) (kp:0<k)
    (dl:Tendsto P.d (𝓝[>]P.R) (𝓝 D)) (sl:Tendsto P.s (𝓝[>]P.R) (𝓝 0))
    (zl:Tendsto P.Z (𝓝[>]P.R) (𝓝 k)) (pl:Tendsto P.p (𝓝[>]P.R) (𝓝 p₀))
    (bl:Tendsto P.b (𝓝[>]P.R) (𝓝 b₀)):ReducedPhysicalTip P where
  D:=D
  k:=k
  p₀:=p₀
  b₀:=b₀
  lapse:=Complex.continuous_ofReal.continuousAt.tendsto.comp dl
  speed:=by
    change Tendsto (fun r:ℝ=>(P.s r:ℂ)) (𝓝[>]P.R) (𝓝 (0:ℂ))
    have T:Tendsto (fun r:ℝ=>(P.s r:ℂ)) (𝓝[>]P.R) (𝓝 ((0:ℝ):ℂ)):=
      Complex.continuous_ofReal.continuousAt.tendsto.comp sl
    simpa only [Complex.ofReal_zero] using T
  slope:=Complex.continuous_ofReal.continuousAt.tendsto.comp zl
  grad:=Complex.continuous_ofReal.continuousAt.tendsto.comp pl
  force:=Complex.continuous_ofReal.continuousAt.tendsto.comp bl
  denominator:=by
    have nn:0<P.R*k+P.lam*D:=add_pos (mul_pos B.exterior.radius kp) (mul_pos B.lampos Dp)
    dsimp [total,ell]
    simp only [mul_zero,sub_zero,add_zero]
    exact_mod_cast nn.ne'
  exteriorSpeed:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have f:=B.exterior.speed r hr
    change 0<P.s r/r^2 at f
    have sn:=((div_pos_iff_of_pos_right (sq_pos_of_pos (B.exterior.radius.trans hr))).mp f).ne'
    exact Complex.ofReal_ne_zero.mpr sn

end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
