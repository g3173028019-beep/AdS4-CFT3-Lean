import AdS4CFT3.ThermalHairPolarDynamicRobinResponseRange
import AdS4CFT3.ThermalHairPolarDynamicHighAngularDirichletPacket
import AdS4CFT3.ThermalHairPolarDynamicPhysicalAngularFamily

/-!
# Finite static Weyl threshold follows from a single stable Robin coupling

A Dirichlet-free physical growing sector has genuine
strictly decreasing Weyl χ and true high-growth tail
−∞. If a particular real Robin coupling κ₀ has no
growing mode, the exact range theorem forces χ(r)≤κ₀
for all r>0. Consequently χ has a finite supremum
and finite static one-sided limit, without assuming
a nonsingular analytic static determinant. For genuine
sufficiently large compact harmonics, actual Dirichlet
and fixed Robin stability establish that hypothesis.
The exact critical Robin coupling there is hence finite.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem actual_finite_static_Weyl_from_stable_Robin (B:WeylBackground P)
    (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    {κ₀:ℝ} (stable:∀z:ℂ,0<z.re→¬RealRobinMode P κ₀ z):
    ∃χ₀:ℝ,χ₀≤κ₀∧Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 χ₀):=by
  let f:=fun r:ℝ=>(C.response (r:ℂ)).re
  let S:=f '' Ioi 0
  have S0:S.Nonempty:=⟨f 1,⟨1,by norm_num,rfl⟩⟩
  have bound(r:ℝ)(rp:0<r):f r≤κ₀:=by
    by_contra! h
    obtain ⟨z,⟨zp,W⟩,_⟩:=(C.actual_robin_growing_range B free bgQ κ₀).mpr ⟨r,rp,h⟩
    exact stable z zp W
  have Sbdd:BddAbove S:=⟨κ₀,by rintro _ ⟨r,hr,rfl⟩;exact bound r hr⟩
  let χ₀:=sSup S
  have upper:χ₀≤κ₀:=csSup_le S0 (by rintro _ ⟨r,hr,rfl⟩;exact bound r hr)
  have anti:=C.actual_positive_axis_weyl_strict_antitone B free
  refine ⟨χ₀,upper,?_⟩
  apply tendsto_order.2
  constructor
  · intro y hy
    obtain ⟨v,⟨r,rp,rfl⟩,yr⟩:=exists_lt_of_lt_csSup S0 hy
    filter_upwards [Ioo_mem_nhdsGT (show 0<r from rp)] with t ht
    exact yr.trans (anti ht.1 rp ht.2)
  · intro y hy
    filter_upwards [self_mem_nhdsWithin] with r rp
    exact (le_csSup Sbdd (show f r∈S from ⟨r,rp,rfl⟩)).trans_lt hy

theorem actual_stable_reference_Robin_gives_finite_threshold (B:WeylBackground P)
    (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    {κ₀:ℝ} (stable:∀z:ℂ,0<z.re→¬RealRobinMode P κ₀ z):
    ∃χ₀:ℝ,χ₀≤κ₀∧
      Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 χ₀)∧
      ∀κ:ℝ,(∃!z:ℂ,0<z.re∧RealRobinMode P κ z)↔κ<χ₀:=by
  obtain ⟨χ₀,upper,left⟩:=C.actual_finite_static_Weyl_from_stable_Robin B free bgQ stable
  exact ⟨χ₀,upper,left,fun κ=>C.actual_finite_hair_robin_threshold_dirichlet_free B free bgQ left⟩

end AnalyticIncomingSource

theorem actual_high_angular_finite_critical_Robin {P:PhysicalWeylProblem} (B:WeylBackground P)
    (dp:∀r>P.R,0<P.d r)
    {h:ℝ} (tip:Tendsto (fun r=>Angular.Tip.forceRatio
      (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r)) (𝓝[>]P.R) (𝓝 h))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (κ₀:ℝ):
    ∃L:ℝ,0<L∧∀l>L,∀(W:WeylBackground (P.withHarmonic l)) (C:AnalyticIncomingSource (P.withHarmonic l)),
      ∃χ₀:ℝ,χ₀≤κ₀∧Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 χ₀)∧
      ∀κ:ℝ,(∃!z:ℂ,0<z.re∧RealRobinMode (P.withHarmonic l) κ z)↔κ<χ₀:=by
  obtain ⟨Ld,Ld0,D⟩:=high_angular_actual_dirichlet_free B dp tip bgQ
  obtain ⟨a,ra,ap,cut⟩:=robin_choose_cut (R:=P.R) (κ:=κ₀) B.mupos
  obtain ⟨Lr,Lr0,R⟩:=actual_high_angular_real_Robin_entire_halfplane B ra cut dp tip bgQ
  let L:=max Ld Lr
  have L0:0<L:=Ld0.trans_le (le_max_left Ld Lr)
  refine ⟨L,L0,?_⟩
  intro l hl W C
  have hd:Ld<l:=(le_max_left Ld Lr).trans_lt hl
  have hr:Lr<l:=(le_max_right Ld Lr).trans_lt hl
  have free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0:=by
    intro r rp
    have X : DirichletFree (P.withHarmonic l) (r:ℂ) := D l hd W (r:ℂ) rp
    exact (C.dirichlet_free_iff W rp).mp X
  have Gq:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates (P.withHarmonic l).d (P.withHarmonic l).s
      (P.withHarmonic l).Z (P.withHarmonic l).p (P.withHarmonic l).b (P.withHarmonic l).M
      (P.withHarmonic l).g (P.withHarmonic l).lam r 4)) atTop (𝓝 0):=by
    apply bgQ.congr'
    filter_upwards with r
    rfl
  exact C.actual_stable_reference_Robin_gives_finite_threshold W free Gq (R l hr W)

#print axioms AnalyticIncomingSource.actual_finite_static_Weyl_from_stable_Robin
#print axioms actual_high_angular_finite_critical_Robin
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
