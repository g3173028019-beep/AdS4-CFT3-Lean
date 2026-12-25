import AdS4CFT3.ThermalHairHomogeneousDynamicalMasterReduction

/-!
# Exact homogeneous finite-hair Schrödinger master in the true optical clock

Writing psi=r v and eta=S d psi/dr, the genuine homogeneous master
has first-order equations psi'=eta/S and eta'=(z²+U)psi/S,
where the effective potential is

    U = S S'/r + S D V'' + 2 gamma S (r³ S p²)'/r².

The last term is the true Einstein backreaction, not a probe mass
shift. The equivalence is exact, including reconstruction of the
scalar gradient from the canonical first-order pair. It uses only
the physical exterior nonzero lapse/speed, not a positive lambda
chart or a stability assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

def effectivePotential (γ:ℂ) (d s p M:ℝ→ℂ) (r:ℝ):ℂ:=
  s r*deriv s r/(r:ℂ)+s r*d r*M r+
    2*γ*s r*deriv (backreaction s p) r/(r:ℂ)^2

def masterField (v:ℝ→ℂ) (r:ℝ):ℂ:=(r:ℂ)*v r

def masterOpticalNormal (s v u:ℝ→ℂ) (r:ℝ):ℂ:=
  s r*v r+scalarMomentum s u r/(r:ℂ)

def scalarFromMaster (ψ:ℝ→ℂ) (r:ℝ):ℂ:=ψ r/(r:ℂ)

def scalarGradientFromMaster (s ψ η:ℝ→ℂ) (r:ℝ):ℂ:=
  η r/(s r*(r:ℂ))-ψ r/(r:ℂ)^2

structure OpticalMasterRows (R:ℝ) (γ z:ℂ) (d s p M ψ η:ℝ→ℂ):Prop where
  field : ∀r>R,HasDerivAt ψ (η r/s r) r
  normal : ∀r>R,HasDerivAt η ((z^2+effectivePotential γ d s p M r)/s r*ψ r) r

theorem homogeneous_master_to_optical
    {R:ℝ} {γ z:ℂ} {d s p b M v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (V:∀r>R,HasDerivAt v (u r) r)
    (K:HomogeneousMasterRow R γ z d s p M v u):
    OpticalMasterRows R γ z d s p M (masterField v) (masterOpticalNormal s v u):=by
  constructor
  · intro r hr
    have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    apply (I.fun_mul (V r hr)).congr_deriv
    unfold masterOpticalNormal scalarMomentum
    field_simp [(G.speed_ne r hr),Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'] <;> ring
  · intro r hr
    have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
    have E:=(((G.speedDiff r hr).hasDerivAt).fun_mul (V r hr)).fun_add ((K r hr).div I rn)
    apply E.congr_deriv
    unfold effectivePotential masterLoad scalarMomentum masterField
    field_simp [rn,G.speed_ne r hr] <;> ring

theorem scalar_master_readout_inverse {R:ℝ} {γ:ℂ} {d s p b v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) {r:ℝ} (hr:R<r):
    scalarFromMaster (masterField v) r=v r∧
    scalarGradientFromMaster s (masterField v) (masterOpticalNormal s v u) r=u r:=by
  unfold scalarFromMaster masterField scalarGradientFromMaster masterOpticalNormal scalarMomentum
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
  constructor <;> field_simp [rn,G.speed_ne r hr] <;> ring

theorem master_scalar_readout_inverse {R:ℝ} {γ:ℂ} {d s p b ψ η:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) {r:ℝ} (hr:R<r):
    masterField (scalarFromMaster ψ) r=ψ r∧
    masterOpticalNormal s (scalarFromMaster ψ) (scalarGradientFromMaster s ψ η) r=η r:=by
  unfold masterField scalarFromMaster masterOpticalNormal scalarGradientFromMaster scalarMomentum
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
  constructor <;> field_simp [rn,G.speed_ne r hr] <;> ring

theorem optical_master_to_homogeneous
    {R:ℝ} {γ z:ℂ} {d s p b M ψ η:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (K:OpticalMasterRows R γ z d s p M ψ η):
    (∀r>R,HasDerivAt (scalarFromMaster ψ) (scalarGradientFromMaster s ψ η r) r)∧
      HomogeneousMasterRow R γ z d s p M (scalarFromMaster ψ) (scalarGradientFromMaster s ψ η):=by
  constructor
  · intro r hr
    have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
    apply ((K.field r hr).div I rn).congr_deriv
    unfold scalarGradientFromMaster
    field_simp [rn,G.speed_ne r hr] <;> ring
  · intro r hr
    have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
    have E:scalarMomentum s (scalarGradientFromMaster s ψ η)=ᶠ[𝓝 r]
        (fun t:ℝ=>(t:ℂ)*η t-s t*ψ t):=by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      unfold scalarMomentum scalarGradientFromMaster
      field_simp [Complex.ofReal_ne_zero.mpr (G.radius.trans ht).ne',G.speed_ne t ht] <;> ring
    have J:=((I.fun_mul (K.normal r hr)).fun_sub
      (((G.speedDiff r hr).hasDerivAt).fun_mul (K.field r hr)))
    apply (J.congr_of_eventuallyEq E).congr_deriv
    unfold effectivePotential masterLoad scalarFromMaster
    field_simp [rn,G.speed_ne r hr] <;> ring

/-- Actual nonstatic Einstein–KG fields give the scalar optical
master, rather than merely a formal scalar equation. -/
theorem actual_nonstatic_homogeneous_optical_master
    {R:ℝ} {γ z:ℂ} {d s p b M f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (H:NonstaticConstraintRows R γ z d s p f ρ v u) (zn:z≠0)
    (K:ActualLinearKGRow R γ z d s p b M f ρ v u):
    OpticalMasterRows R γ z d s p M (masterField v) (masterOpticalNormal s v u):=
  homogeneous_master_to_optical G H.scalar ((true_nonstatic_homogeneous_master_equivalence G H zn).mp K)

#print axioms homogeneous_master_to_optical
#print axioms optical_master_to_homogeneous
#print axioms actual_nonstatic_homogeneous_optical_master
end AdS4CFT3.Scalar.Thermal.Homogeneous
