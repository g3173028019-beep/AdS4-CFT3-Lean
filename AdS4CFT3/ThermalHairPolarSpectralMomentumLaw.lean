import AdS4CFT3.ThermalHairPolarUVTruePencil
import AdS4CFT3.ThermalHairPolarUVRealInputs

/-!
# Uniform longitudinal momentum: cancellation before the ultraviolet limit

The mixed Einstein row is the physical identity (DS J)' = 2 z D m
for the unscaled angular source coordinate m=C+H/2. Subtracting
2z r D m at finite radius removes the order-one derivative exactly.
The remaining lapse term is integrable because the Einstein lapse flow
D′/D=γ r(φ′)² and the established scalar falloff give rD′=O(r^{-2}).
Neither a boundary Ward identity nor a bounded momentum is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real
open scoped Topology

variable {Ω : Set ℂ} {c M L : ℝ} {q : ℝ→Geo} {γ lam : ℂ} {y : ℂ→ℝ→Cell}

def momentumCut (D S : ℝ→ℝ) (y : ℂ→ℝ→Cell) (r : ℝ) (z : ℂ) :=
  ((D r*S r:ℝ):ℂ)*y z r 1-2*z*(r:ℂ)*(D r:ℂ)*y z r 2

theorem mixed_indicial_row (q : Geo) (γ lam z : ℂ) (y : Cell) :
    damp y 1+residual q γ lam z y 1=2*z*q 0/q 2*y 2-q 3/q 2*y 1 := by
  dsimp [damp,residual,euler,jordan,unJordan,pack];ring

theorem WindowFlow.shift_normal (F : WindowFlow Ω c M L q γ lam y) {r d s Z : ℝ} {z : ℂ} (hz : z∈Ω) (h : c≤r)
    (s0 : s≠0) (q0 : q r 0=(r:ℂ)⁻¹) (q2 : q r 2=(s:ℂ)/(r:ℂ)^2) (q3 : q r 3=(Z:ℂ)/(r:ℂ)) :
    HasDerivAt (fun t=>y z t 1) ((2*z*y z r 2-(Z:ℂ)*y z r 1)/(s:ℂ)) r := by
  have rp:=zero_lt_one.trans (F.cutoff.trans_le h)
  apply (hasDerivAt_pi.mp (F.radial z hz r h) 1).congr_deriv
  change (r:ℂ)⁻¹*(damp (y z r) 1+residual (q r) γ lam z (y z r) 1)=_
  rw [mixed_indicial_row,q0,q2,q3]
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr s0] <;> ring

theorem WindowFlow.momentum_cut_jet (F : WindowFlow Ω c M L q γ lam y) {D S : ℝ→ℝ} {r Z dp : ℝ} {z : ℂ}
    (hz : z∈Ω) (h : c≤r) (sp : 0<S r) (q0 : q r 0=(r:ℂ)⁻¹) (q2 : q r 2=(S r:ℂ)/(r:ℂ)^2) (q3 : q r 3=(Z:ℂ)/(r:ℂ))
    (d' : HasDerivAt D dp r) (h' : HasDerivAt (fun t=>D t*S t) (D r*Z) r) :
    HasDerivAt (fun t=>momentumCut D S y t z)
      (-2*z*((r:ℂ)*(dp:ℂ)*y z r 2+(D r:ℂ)*cutRemainder q γ lam y r z 2)) r := by
  have rp:=zero_lt_one.trans (F.cutoff.trans_le h)
  have t:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have j:=F.shift_normal (d:=D r) hz h sp.ne' q0 q2 q3
  have v:HasDerivAt (fun t=>y z t 2) (cutRemainder q γ lam y r z 2/(r:ℂ)) r:=(F.subtracted_jets hz h).1
  have n:=((t.const_mul (2*z)).fun_mul d'.ofReal_comp).fun_mul v
  apply ((h'.ofReal_comp.fun_mul j).fun_sub n).congr_deriv
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr sp.ne'] <;> ring

theorem GeometricRates.lapse_envelope {d s Z φ p : ℝ→ℝ} (F : GeometricRates d s Z φ p) (g : ℝ)
    (law : ∀ᶠ r : ℝ in atTop,deriv d r=g*r*(p r)^2*d r) :
    ∃K : ℝ,0≤K ∧ ∀ᶠ r in atTop,|d r|≤K ∧ |r*deriv d r|≤K/r^2 := by
  have d0:=remove_radius F.lapse
  have d1:Tendsto d atTop (𝓝 1):=by simpa only [zero_add,sub_add_cancel] using d0.add_const 1
  have k:=((F.slope.pow 2).mul d1).const_mul g
  have u:Tendsto (fun r : ℝ=>r^3*deriv d r) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>g*((r*(r*p r))^2*d r)) atTop (𝓝 0) by simpa using k).congr'
    filter_upwards [law] with r h;rw [h];ring
  have db:=d1.abs.eventually (Iio_mem_nhds (by norm_num : |(1:ℝ)|<2))
  have dd:=u.abs.eventually (Iio_mem_nhds (by norm_num : |(0:ℝ)|<2))
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [db,dd,eventually_gt_atTop (0:ℝ)] with r da dz rp
  refine ⟨da.le,(le_div_iff₀ (sq_pos_of_pos rp)).mpr ?_⟩
  calc |r*deriv d r| * r^2=|r^3*deriv d r|:=by rw [abs_mul,abs_mul,abs_of_pos rp,abs_of_pos (pow_pos rp _)];ring
       _ ≤ 2:=dz.le

#print axioms WindowFlow.momentum_cut_jet
#print axioms GeometricRates.lapse_envelope
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
