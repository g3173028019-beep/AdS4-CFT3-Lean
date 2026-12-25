import AdS4CFT3.ThermalHairPolarMellinRebase

/-!
# The true KG and shift simple horizon reductions

Only ordinary one-sided limits of S/(r−R), S′ and (log D)′ are
needed. The two center indices are **different**: 1+2z/k and
2+2z/k. On Re z≥0 each has strictly positive real part, so the
Mellin inverse applies also at an oscillatory horizon. No integral
of the optical phase or analytic background in r is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R b k : ℝ} {d s : ℝ→ℝ}

def closeAtTip (C : ℂ) (f : ℝ→ℂ) (r : ℝ) := if r=R then C else f r

theorem closeAtTip_cont (C : ℂ) (f : ℝ→ℂ) (left : Tendsto f (𝓝[>]R) (𝓝 C))
    (cont : ∀r,R<r → ContinuousAt f r) : ContinuousOn (closeAtTip (R:=R) C f) (Ici R) := by
  intro r e
  rcases (show R≤r from e).eq_or_lt with q|q
  · subst r;apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (closeAtTip (R:=R) C f) (𝓝[>]R) (𝓝 (if R=R then C else f R))
    rw [if_pos rfl]
    apply left.congr'
    filter_upwards [self_mem_nhdsWithin] with r h using (if_neg (show R<r from h).ne').symm
  · apply ContinuousAt.continuousWithinAt
    apply (cont r q).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds q] with t h using if_neg (show R<t from h).ne'

def closedPath {R b : ℝ} (C : ℂ) (f : ℝ→ℂ) (left : Tendsto f (𝓝[>]R) (𝓝 C))
    (cont : ∀r,R<r → ContinuousAt f r) : SlabPath R b :=
  ⟨fun x=>closeAtTip (R:=R) C f x,continuousOn_iff_continuous_restrict.mp
    ((closeAtTip_cont C f left cont).mono Icc_subset_Ici_self)⟩

structure HorizonMetric (R b k : ℝ) (d s : ℝ→ℝ) where
  Rpos : 0<R
  kpos : 0<k
  interval : R<b
  speed : SlabPath R b
  speedPrime : SlabPath R b
  densitySlope : SlabPath R b
  normalInverse : SlabPath R b
  normalNZ : ∀x,normalInverse x≠0
  speedTip : speed ⟨R,⟨le_rfl,interval.le⟩⟩=0
  primeTip : speedPrime ⟨R,⟨le_rfl,interval.le⟩⟩=(k:ℂ)
  inverseTip : normalInverse ⟨R,⟨le_rfl,interval.le⟩⟩=(k:ℂ)⁻¹
  exterior : ∀x : Icc R b,R<x.val →
    speed x=(s x:ℂ) ∧ speedPrime x=((deriv s x:ℝ):ℂ) ∧
    densitySlope x=((deriv d x:ℝ):ℂ)/(d x:ℂ) ∧ normalInverse x*(s x:ℂ)=((x.val-R:ℝ):ℂ)

def inverseRadius (Rpos : 0<R) (b : ℝ) : SlabPath R b :=
  ⟨fun x=>(x.val:ℂ)⁻¹,Complex.continuous_ofReal.comp continuous_subtype_val |>.inv₀
    (fun x=>Complex.ofReal_ne_zero.mpr (Rpos.trans_le x.2.1).ne')⟩

def HorizonMetric.kg (H : HorizonMetric R b k d s) (z : ℂ) : SimpleReduction (scalarNormal H.interval s k) z where
  scale:=H.normalInverse*(inverseRadius H.Rpos b)^2
  scaledDrift:=H.normalInverse*(2*H.speed*inverseRadius H.Rpos b+H.speedPrime+2*lift z)
  nonzero x:=mul_ne_zero (H.normalNZ x) (pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.mpr (H.Rpos.trans_le x.2.1).ne')))
  principal r e:=by
    let x : Icc R b:=⟨r,Ioo_subset_Icc_self e⟩
    have rn: (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (H.Rpos.trans e.1).ne'
    obtain ⟨_,_,_,w⟩:=H.exterior x e.1
    change H.normalInverse x*(r:ℂ)⁻¹^2*((r:ℂ)^2*(s r:ℂ))=_
    rw [←w];change _=H.normalInverse x*(s r:ℂ)
    field_simp [rn]
  load r e:=by
    let x : Icc R b:=⟨r,Ioo_subset_Icc_self e⟩
    have rn: (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (H.Rpos.trans e.1).ne'
    obtain ⟨a,b',_,_⟩:=H.exterior x e.1
    change H.normalInverse x*(r:ℂ)⁻¹^2*(2*(r:ℂ)*(s r:ℂ)+(r:ℂ)^2*((deriv s r:ℝ):ℂ)+z*(2*(r:ℂ)^2))=
      H.normalInverse x*(2*H.speed x*(r:ℂ)⁻¹+H.speedPrime x+2*z)
    rw [a,b'];field_simp [rn];ring
  indicial:=by
    let x:Icc R b:=⟨R,⟨le_rfl,H.interval.le⟩⟩
    have rn: (R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr H.Rpos.ne'
    change H.normalInverse x*(R:ℂ)⁻¹^2*((R:ℂ)^2*(k:ℂ)+z*(2*(R:ℂ)^2))=
      H.normalInverse x*(2*H.speed x*(R:ℂ)⁻¹+H.speedPrime x+2*z)
    rw [H.speedTip,H.primeTip];field_simp [rn];ring

def HorizonMetric.longitudinal (H : HorizonMetric R b k d s) (z : ℂ) : SimpleReduction (shiftNormal H.interval d s k) z where
  scale:=H.normalInverse
  scaledDrift:=H.normalInverse*(2*H.speedPrime+H.speed*H.densitySlope+2*lift z)
  nonzero:=H.normalNZ
  principal r e:=(H.exterior ⟨r,Ioo_subset_Icc_self e⟩ e.1).2.2.2
  load r e:=by
    let x : Icc R b:=⟨r,Ioo_subset_Icc_self e⟩
    obtain ⟨a,b',q,_⟩:=H.exterior x e.1
    change H.normalInverse x*(2*((deriv s r:ℝ):ℂ)+(s r:ℂ)*((deriv d r:ℝ):ℂ)/(d r:ℂ)+z*2)=
      H.normalInverse x*(2*H.speedPrime x+H.speed x*H.densitySlope x+2*z)
    rw [a,b',q];ring
  indicial:=by
    let x:Icc R b:=⟨R,⟨le_rfl,H.interval.le⟩⟩
    change H.normalInverse x*(2*(k:ℂ)+z*2)=H.normalInverse x*(2*H.speedPrime x+H.speed x*H.densitySlope x+2*z)
    rw [H.speedTip,H.primeTip];ring

theorem HorizonMetric.spectral_indices (H : HorizonMetric R b k d s) (z : ℂ) :
    (H.kg z).index=1+2*z/(k:ℂ) ∧ (H.longitudinal z).index=2+2*z/(k:ℂ) := by
  have kn:=Complex.ofReal_ne_zero.mpr H.kpos.ne'
  let x:Icc R b:=⟨R,⟨le_rfl,H.interval.le⟩⟩
  constructor
  · change H.normalInverse x*(2*H.speed x*(R:ℂ)⁻¹+H.speedPrime x+2*z)=_
    rw [H.inverseTip,H.speedTip,H.primeTip];field_simp [kn];ring
  · change H.normalInverse x*(2*H.speedPrime x+H.speed x*H.densitySlope x+2*z)=_
    rw [H.inverseTip,H.speedTip,H.primeTip];field_simp [kn];ring

theorem HorizonMetric.indices_admissible (H : HorizonMetric R b k d s) {z : ℂ} (hz : 0≤z.re) :
    0<(H.kg z).index.re ∧ 0<(H.longitudinal z).index.re := by
  have j:=H.spectral_indices z
  rw [j.1,j.2];simp [Complex.add_re,Complex.div_ofReal_re,Complex.mul_re]
  have kpos:=H.kpos
  constructor <;> positivity

#print axioms HorizonMetric.spectral_indices
#print axioms HorizonMetric.indices_admissible
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
