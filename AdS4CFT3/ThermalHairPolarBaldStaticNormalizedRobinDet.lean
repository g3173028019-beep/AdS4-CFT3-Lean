import AdS4CFT3.ThermalHairPolarBaldStaticCurrentLinearity

/-! # Nonzero actual static physical source matrix at the bald reference

The two original advanced size/matter-normalized
physical static columns have independent tip amplitudes.
If the true static metric/Robin source determinant
vanishes, take a nonzero linear combination in its
kernel. This remains a genuine static regular solution
of the undivided equations. The actual scalar angular
gap and graviton static positivity force the whole
column zero, contradicting its normalized tip data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology
open AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced

theorem bald_static_normalized_actual_robin_det_nonzero
    {red flux:ℝ→ℝ} (Ref:UnitConstantBFReference red flux)
    {lam γ μ κ:ℝ} (lp:0<lam) (mp:0<μ)
    (kp:3*Real.log 2+Real.log μ≤κ)
    {w v:ℝ→Cell} {U V:ℝ→Advanced} {u0 v0:Advanced}
    (W:Bald.Static.Equations lam γ (fun _=> -(9/4:ℂ)) w)
    (Veq:Bald.Static.Equations lam γ (fun _=> -(9/4:ℂ)) v)
    (A:Bald.Static.Regular w U u0) (B:Bald.Static.Regular v V v0)
    (sizeU:u0.size=1) (matterU:u0.matter=0)
    (sizeV:v0.size=0) (matterV:v0.matter=1)
    {m1 m2 h1 h2 j1 j2 α1 α2 β1 β2:ℂ}
    (M1:MetricTrace 0 w m1 h1 j1) (M2:MetricTrace 0 v m2 h2 j2)
    (F1:BFPacket (dynBFLog μ) dynBFWeight Bald.speed w α1 β1)
    (F2:BFPacket (dynBFLog μ) dynBFWeight Bald.speed v α2 β2):
    (κ:ℂ)*(m1*α2-m2*α1)-(m1*β2-m2*β1)≠0:=by
  intro d
  have D:m1*((κ:ℂ)*α2-β2)-m2*((κ:ℂ)*α1-β1)=0:=by linear_combination d
  obtain ⟨a,b,nz,M,F⟩:=static_two_source_kernel D
  have E:=bald_static_equations_linear W Veq a b
  have R:=bald_static_advanced_regular_linear A B a b
  have MT:=metric_trace_linear M1 M2 a b
  rw [M] at MT
  have BF:=BF_packet_linear F1 F2 a b
  have robin:(κ:ℂ)*(a*α1+b*α2)=a*β1+b*β2:=by linear_combination F
  have Z:=bald_current_full_static_no_Robin Ref lp mp kp E R MT BF robin
  obtain ⟨H1,H2⟩:=bald_static_advanced_size_matter_limits R
  have za:Tendsto (fun r=>waveCombine a b w v r 2) (𝓝[>](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with r hr
    rw [Z r hr]
    rfl
  have zb:Tendsto (fun r=>waveCombine a b w v r 3) (𝓝[>](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with r hr
    rw [Z r hr]
    rfl
  have ea:=tendsto_nhds_unique H1 za
  have eb:=tendsto_nhds_unique H2 zb
  change a*u0.size+b*v0.size=0 at ea
  change a*u0.matter+b*v0.matter=0 at eb
  rw [sizeU,sizeV,mul_one,mul_zero,add_zero] at ea
  rw [matterU,matterV,mul_zero,mul_one,zero_add] at eb
  exact nz.elim (fun n=>n ea) (fun n=>n eb)

#print axioms bald_static_normalized_actual_robin_det_nonzero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

