import AdS4CFT3.ThermalHairTensorModuliTransfer
import AdS4CFT3.ThermalHairOpticalClock

/-!
# Complete static classification of the true tensor deformation

Weakening regularity to a *finite field limit alone* suffices: the only
other independent solution is the integral of 1/(r²S), which diverges
at a nonextreme horizon. No finite derivative, finite action or assumed
zero momentum condition is used to discard it.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open Filter Set
open scoped Topology
variable {R k D0 : ℝ} {D S τ : ℝ→ℝ}

def staticPrimitive (R : ℝ) (S : ℝ→ℝ) :=
  qArealTortoise R (fun _=>1) (Jost.principal S)

lemma static_optical (G : Shear.ArealData R k D0 D S τ) :
    QArealOpticalEnd R (fun _=>1) (Jost.principal S) := by
  refine ⟨G.optical.radius,?_,?_,R^2*k,?_⟩
  · intro r p
    simpa [qArealSpeed,Jost.principal] using mul_pos (sq_pos_of_pos (G.optical.radius.trans p)) (G.optical.positive r p)
  · apply ((continuousOn_id.pow 2).mul G.optical.speed).congr
    intro x p;simp [qArealSpeed,Jost.principal]
  · simpa [qArealSpeed] using G.optical.principal_normal

lemma primitive_jet (G : Shear.ArealData R k D0 D S τ) {r : ℝ} (p : R<r) :
    HasDerivAt (staticPrimitive R S) (r^2*S r)⁻¹ r := by
  simpa [staticPrimitive,qArealSpeed,Jost.principal] using qArealTortoise_jet (static_optical G) p

theorem static_classification (G : Shear.ArealData R k D0 D S τ) {h : ℝ→ℂ}
    (M : Wave R S 0 h) : ∃ c b : ℂ, (∀ r,R<r → momentum S h r=c) ∧
      ∀ r,R<r → h r=c*(staticPrimitive R S r:ℂ)+b := by
  have K (r : ℝ) (p : R<r) : HasDerivAt (momentum S h) 0 r:=by simpa using M.eom r p
  obtain ⟨c,hc⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r p=>(K r p).differentiableAt.differentiableWithinAt) (fun r p=>(K r p).deriv)
  have J (r : ℝ) (p : R<r) :
      HasDerivAt (fun x=>h x-c*(staticPrimitive R S x:ℂ)) 0 r := by
    apply ((M.smooth r p).hasDerivAt.fun_sub ((primitive_jet G p).ofReal_comp.const_mul c)).congr_deriv
    have e:=hc r p;unfold momentum at e
    rw [←e];push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (G.optical.radius.trans p).ne',Complex.ofReal_ne_zero.mpr (G.optical.positive r p).ne'] <;> ring
  obtain ⟨b,hb⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r p=>(J r p).differentiableAt.differentiableWithinAt) (fun r p=>(J r p).deriv)
  exact ⟨c,b,hc,fun r p=>by linear_combination hb r p⟩

theorem finite_static_constant (G : Shear.ArealData R k D0 D S τ) {h : ℝ→ℂ} {a : ℂ}
    (M : Wave R S 0 h) (tip : Tendsto h (𝓝[>]R) (𝓝 a)) :
    (∀ r,R<r → h r=a) ∧ (∀ r,R<r → momentum S h r=0) := by
  obtain ⟨c,b,P,H⟩:=static_classification G M
  have c0:c=0:=by
    by_contra nc
    have T:=Complex.continuous_re.continuousAt.tendsto.comp ((tip.sub_const b).div_const c)
    have E:Tendsto (staticPrimitive R S) (𝓝[>]R) (𝓝 ((a-b)/c).re):=by
      apply T.congr'
      filter_upwards [self_mem_nhdsWithin] with r p
      change ((h r-b)/c).re=_
      rw [H r p];simp [nc]
    have N:Tendsto (staticPrimitive R S) (𝓝[>]R) atBot:=qArealTortoise_tip (static_optical G)
    have bound:=E.eventually (Ioi_mem_nhds (show ((a-b)/c).re-1<((a-b)/c).re by linarith))
    obtain ⟨r,l,u⟩:=(bound.and ((tendsto_atBot.mp N) (((a-b)/c).re-1))).exists
    exact (not_lt_of_ge u) l
  simp only [c0,zero_mul,zero_add] at H P
  have T:Tendsto h (𝓝[>]R) (𝓝 b):=tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r p using (H r p).symm)
  exact ⟨tendsto_nhds_unique tip T ▸ H,P⟩

theorem constant_is_static (R : ℝ) (S : ℝ→ℝ) (a : ℂ) : Wave R S 0 (fun _=>a) := by
  refine ⟨fun r _=>differentiableAt_const a,?_⟩
  intro r p
  rw [show momentum S (fun _=>a)=(fun _=>0) by funext x;simp [momentum]]
  simpa using hasDerivAt_const r (0:ℂ)

theorem finite_static_source {h : ℝ→ℂ} {a b : ℂ} (G : Shear.ArealData R k D0 D S τ)
    (M : Wave R S 0 h) (tip : Tendsto h (𝓝[>]R) (𝓝 a)) (uv : Tendsto h atTop (𝓝 b)) :
    a=b := by
  apply tendsto_nhds_unique _ uv
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop R] with r p using ((finite_static_constant G M tip).1 r p).symm

#print axioms finite_static_constant
end AdS4CFT3.Scalar.Thermal.TensorModuli
