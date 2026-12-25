import AdS4CFT3.ThermalHairPolarDynamicPhysicalWeylPackets
import AdS4CFT3.ThermalHairPolarWeylRealMonotone

/-!
# True finite-hair pole-free real Weyl bands and Robin roots

A band consists of a finite analytic unit-source family
of *genuine* physical coupled ingoing modes, with no
Dirichlet homogeneous mode on the band. Local existence of
such a family is an explicit input; the earlier physical
ingoing-source determinant construction yields these
families where it is invertible. Here all response signs,
reality, monotonicity and Robin-root equivalences follow
from the actual physical fields and their source traces.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

structure PhysicalWeylBand (P:PhysicalWeylProblem) (a b:ℝ) (f:ℂ→ℂ):Prop where
  positive : 0≤a
  interval : a<b
  analytic : ∀r∈Ioo a b,AnalyticAt ℂ f (r:ℂ)
  localFamily : ∀r∈Ioo a b,∃ eps:ℝ,0<eps ∧
    ∀z∈Metric.ball (r:ℂ) eps,0<z.re→UnitWeylSolved P z (f z)
  dirichletFree : ∀r∈Ioo a b,DirichletFree P (r:ℂ)

theorem PhysicalWeylBand.real_solved {P:PhysicalWeylProblem} {a b:ℝ} {f:ℂ→ℂ}
    (B:PhysicalWeylBand P a b f) {r:ℝ} (hr:r∈Ioo a b):
    UnitWeylSolved P (r:ℂ) (f (r:ℂ)):=by
  obtain ⟨eps,ep,F⟩:=B.localFamily r hr
  exact F r (Metric.mem_ball_self ep) (B.positive.trans_lt hr.1)

theorem PhysicalWeylBand.real_response {P:PhysicalWeylProblem} {a b:ℝ} {f:ℂ→ℂ}
    (H:WeylBackground P) (B:PhysicalWeylBand P a b f) {r:ℝ} (hr:r∈Ioo a b):
    (f (r:ℂ)).im=0:=
  (unit_solved_response_sign H (B.positive.trans_lt hr.1) (B.real_solved hr)).1 (Complex.ofReal_im r)

theorem PhysicalWeylBand.upper_sign {P:PhysicalWeylProblem} {a b:ℝ} {f:ℂ→ℂ}
    (H:WeylBackground P) (B:PhysicalWeylBand P a b f) {r:ℝ} (hr:r∈Ioo a b):
    ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(f ((r:ℂ)+Complex.I*(t:ℂ))).im<0:=by
  obtain ⟨eps,ep,F⟩:=B.localFamily r hr
  let z:=fun t:ℝ=>(r:ℂ)+Complex.I*(t:ℂ)
  have C:Continuous z:=by unfold z;fun_prop
  have T:Tendsto z (𝓝[>] (0:ℝ)) (𝓝 (r:ℂ)):=by
    simpa [z] using (C.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,T.eventually (Metric.ball_mem_nhds _ ep)] with t tp h
  change z t∈Metric.ball (r:ℂ) eps at h
  have zr:0<(z t).re:=by simpa [z,Complex.add_re,Complex.mul_re] using B.positive.trans_lt hr.1
  have zi:(z t).im=t:=by simp [z,Complex.add_im,Complex.mul_im]
  have s:=unit_solved_response_sign H zr (F (z t) h zr)
  have pos:0<(z t).im:=by rw [zi];exact tp
  exact neg_of_mul_neg_right (s.2 pos.ne') pos.le

theorem PhysicalWeylBand.strict_antitone {P:PhysicalWeylProblem} {a b:ℝ} {f:ℂ→ℂ}
    (H:WeylBackground P) (B:PhysicalWeylBand P a b f):
    StrictAntiOn (fun r:ℝ=>(f (r:ℂ)).re) (Ioo a b):=
  real_weyl_strict_antitone B.analytic (fun _ hr=>B.real_response H hr)
    (fun _ hr=>B.upper_sign H hr)

theorem PhysicalWeylBand.robin_iff {P:PhysicalWeylProblem} {a b κ:ℝ} {f:ℂ→ℂ}
    (H:WeylBackground P) (B:PhysicalWeylBand P a b f) {r:ℝ} (hr:r∈Ioo a b):
    RealRobinMode P κ (r:ℂ) ↔ (f (r:ℂ)).re=κ:=by
  rw [real_robin_mode_iff_weyl H.mupos (B.dirichletFree r hr) (B.real_solved hr)]
  constructor
  · intro e;rw [e,Complex.ofReal_re]
  · intro e;apply Complex.ext
    · exact e
    · exact B.real_response H hr

theorem PhysicalWeylBand.robin_unique {P:PhysicalWeylProblem} {a b κ:ℝ} {f:ℂ→ℂ}
    (H:WeylBackground P) (B:PhysicalWeylBand P a b f)
    {x y:ℝ} (hx:x∈Ioo a b) (hy:y∈Ioo a b)
    (X:RealRobinMode P κ (x:ℂ)) (Y:RealRobinMode P κ (y:ℂ)):x=y:=
  at_most_one_Weyl_Robin_root (B.strict_antitone H) x hx y hy ((B.robin_iff H hx).mp X) ((B.robin_iff H hy).mp Y)

theorem PhysicalWeylBand.robin_exists_between {P:PhysicalWeylProblem} {a b κ:ℝ} {f:ℂ→ℂ}
    (H:WeylBackground P) (B:PhysicalWeylBand P a b f) {r s:ℝ}
    (rr:r∈Ioo a b) (ss:s∈Ioo a b) (rs:r<s)
    (high:κ<(f (r:ℂ)).re) (low:(f (s:ℂ)).re<κ):
    ∃! t:ℝ,t∈Ioo r s∧RealRobinMode P κ (t:ℂ):=by
  let F:=fun t:ℝ=>(f (t:ℂ)).re
  have sub:Icc r s⊆Ioo a b:=fun t ht=>⟨rr.1.trans_le ht.1,ht.2.trans_lt ss.2⟩
  have C:ContinuousOn F (Icc r s):=by
    intro t ht
    exact (Complex.continuous_re.continuousAt.comp ((B.analytic t (sub ht)).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨t,ht,e⟩:=intermediate_value_Icc' rs.le C ⟨low.le,high.le⟩
  have rt:r<t:=lt_of_le_of_ne ht.1 (by
    intro e'
    subst t
    exact high.ne e.symm)
  have ts:t<s:=lt_of_le_of_ne ht.2 (by
    intro e'
    subst t
    exact low.ne e)
  have R:RealRobinMode P κ (t:ℂ):=(B.robin_iff H (sub ht)).mpr e
  refine ⟨t,⟨⟨rt,ts⟩,R⟩,?_⟩
  intro y hy
  exact B.robin_unique H (sub ⟨hy.1.1.le,hy.1.2.le⟩) (sub ht) hy.2 R

#print axioms PhysicalWeylBand.strict_antitone
#print axioms PhysicalWeylBand.robin_iff
#print axioms PhysicalWeylBand.robin_exists_between
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
