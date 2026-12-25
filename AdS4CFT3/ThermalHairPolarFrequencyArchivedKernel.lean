import AdS4CFT3.ThermalHairPolarIngoingKernelMap
import AdS4CFT3.ThermalHairPolarNormalUniqueness

/-!
# The original one-frequency optical kernel gives the required genuine inverse

Import the archived weighted oscillator kernel by its real project name.
Its closure is nine modules, independent of the large background-family
tree. The only identification conditions are pointwise formulas for
the principal, drift and endpoint in the row. The same normal operator
has the original sup-norm cap on every interval where that kernel is supplied.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R b l k : ℝ} {w m : ℝ→ℂ} {p : ℝ→ℝ} {mH z₀ : ℂ}

theorem optical_weight_zero (A : Ingoing.InverseData R b l k w p m mH) :
    Tendsto (fun r=>w r*(p r:ℂ)) (𝓝[>]R) (𝓝 0) := by
  have c:Tendsto (fun t=>((p t/(t-R):ℝ):ℂ)) (𝓝[>]R) (𝓝 (k:ℂ)):=
    (Complex.continuous_ofReal.tendsto k).comp A.normalTrace
  have t:=(Jost.vanishing_weighted_radius A.slab.width A.slab.order).mul c
  rw [zero_mul] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r er
  have h:=sub_ne_zero.mpr (show R<r from er).ne'
  push_cast
  field_simp [show (r:ℂ)-(R:ℂ)≠0 by exact_mod_cast h]

/-- A center-frequency optical integral inverse; no hypothesis of linear
response of the integral with respect to frequency is needed. -/
structure KernelMatch (A : Ingoing.InverseData R b l k w p m mH) (N : NormalData R b) (z : ℂ) : Prop where
  principal : ∀ t,N.principal t=(p t:ℂ)
  load : ∀ t : ℝ,∀ et : t∈Ioo R b,N.drift t+z*N.weight ⟨t,Ioo_subset_Icc_self et⟩=m t
  indicial : N.indicial+z*N.weight ⟨R,⟨le_rfl,N.interval.le⟩⟩=mH

theorem KernelMatch.factor {A : Ingoing.InverseData R b l k w p m mH} {N : NormalData R b}
    (j : KernelMatch A N z₀) : IntegratingFactor N z₀ w := by
  constructor
  · intro t e;rw [j.principal]
    exact mul_ne_zero (A.slab.nonzero t ⟨e.1,e.2.le⟩) (ofReal_ne_zero.mpr (A.slab.positive ⟨e.1,e.2.le⟩).ne')
  · simpa only [j.principal] using optical_weight_zero A
  · intro t e;simpa only [j.principal,j.load t e] using A.weighted t e

theorem KernelMatch.original_row {A : Ingoing.InverseData R b l k w p m mH} {N : NormalData R b}
    (j : KernelMatch A N z₀) (f : SlabPath R b) : RegularRow N z₀ f (A.applyPath f) := by
  apply row_from_weighted j.factor
  · dsimp only;rw [j.indicial,A.apply_tip]
    field_simp [A.inversion]
  · intro t et;have h:=A.weighted_jet f et
    have eq:Jost.lift A.slab.width.le f t=f ⟨t,Ioo_subset_Icc_self et⟩:=extend_at f _
    simpa only [j.principal,eq] using h

theorem KernelMatch.bounded_inverse {A : Ingoing.InverseData R b l k w p m mH} {N : NormalData R b}
    (j : KernelMatch A N z₀) :
    ∃ T : Op (SlabPath R b),Represents N z₀ T ∧ ‖T‖≤Ingoing.inverseCap l mH ∧ ∀f,T f=A.applyPath f := by
  let L:SlabPath R b→ₗ[ℂ]SlabPath R b:=
    { toFun:=A.applyPath
      map_add':=fun f g=>j.factor.unique (j.original_row (f+g)) ((j.original_row f).add (j.original_row g))
      map_smul':=fun c f=>j.factor.unique (j.original_row (c • f)) ((j.original_row f).scale c) }
  have z:L 0=0:=map_zero L
  have n (f : SlabPath R b) : ‖L f‖≤Ingoing.inverseCap l mH*‖f‖:=by
    have e:=A.lipschitz_bound f 0
    change ‖L f-L 0‖≤_ at e
    simpa [z] using e
  let T:=L.mkContinuous (Ingoing.inverseCap l mH) n
  refine ⟨T,?_,L.mkContinuous_norm_le A.cap_nonneg n,fun _=>rfl⟩
  intro f u;constructor
  · intro e;exact j.factor.unique e (j.original_row f)
  · intro e;rw [e];exact j.original_row f

def kgPrincipal (s : ℝ→ℝ) (r : ℝ) := r^2*s r
def kgLoad (s : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  2*(r:ℂ)*(s r:ℂ)+(r:ℂ)^2*((deriv s r:ℝ):ℂ)+2*z*(r:ℂ)^2
def hShiftLoad (d s : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  2*((deriv s r:ℝ):ℂ)+(s r:ℂ)*((deriv d r:ℝ):ℂ)/(d r:ℂ)+2*z

theorem actual_kg_match {s τ : ℝ→ℝ} {k₀ : ℝ} {z : ℂ}
    (A : Ingoing.InverseData R b l (R^2*k₀) (Jost.phase z τ) (Jost.principal s)
      (kgLoad s z) ((R:ℂ)^2*((k₀:ℂ)+2*z))) :
    KernelMatch A (scalarNormal A.slab.width s k₀) z := by
  constructor
  · intro t;dsimp [scalarNormal,Jost.principal];push_cast;rfl
  · intro t e;dsimp [scalarNormal,scalarWeightPath,kgLoad];ring
  · dsimp [scalarNormal,scalarWeightPath];ring

theorem actual_shift_match {d s τ : ℝ→ℝ} {k₀ : ℝ} {z : ℂ}
    (A : Ingoing.InverseData R b l k₀ (fun r=>Jost.phase z τ r*(d r:ℂ)*(s r:ℂ)) s
      (hShiftLoad d s z) (2*((k₀:ℂ)+z))) :
    KernelMatch A (shiftNormal A.slab.width d s k₀) z := by
  constructor
  · intro _;rfl
  · intro t _;dsimp [shiftNormal,hShiftLoad];ring
  · dsimp [shiftNormal];ring

#print axioms KernelMatch.bounded_inverse
#print axioms actual_kg_match
#print axioms actual_shift_match
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
