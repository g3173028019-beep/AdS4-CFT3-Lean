import AdS4CFT3.ThermalHairTensorModuliUniqueness
import AdS4CFT3.ThermalHairTensorModuliStatic

/-!
# A nonsingular incoming family through zero tensor frequency

The dual formula used for the retarded tensor divides by z, hiding the
static limit. Construct a second, independently normalized Jost family
for the unforced *scalar* operator with the TT radial weight r²S. Strong
ingoing uniqueness identifies it with the physical tensor at every z≠0.
The direct seed remains continuous at zero without dividing by z.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open Set Filter
open scoped Topology
variable {R k D0 : ℝ} {D S τ : ℝ→ℝ} {z : ℂ}

def vacuumSeed (G : Shear.ArealData R k D0 D S τ) : Jost.Background R k 0 S (fun _=>0) τ :=
  ⟨G.optical.radius,G.optical.nonextreme,G.optical.speed,G.optical.positive,G.optical.normal,
    continuousOn_const,tendsto_const_nhds,G.optical.clock⟩
def direct (G : Shear.ArealData R k D0 D S τ) (z : ℂ) :=
  Jost.staticField z τ (Jost.selected (vacuumSeed G) 1 z)

lemma equal_momentum (h : ℝ→ℂ) (S : ℝ→ℝ) :
    momentum S h=Jost.momentum (Jost.principal S) h := by
  funext r;simp [momentum,Jost.momentum,Jost.principal]

lemma direct_wave (G : Shear.ArealData R k D0 D S τ) (p : 0≤z.re) :
    Wave R S z (direct G z) := by
  let B:=vacuumSeed G
  have J:=(Jost.selected_spec B 1 p).2.static B
  refine ⟨J.field,?_⟩
  intro r e;rw [equal_momentum]
  apply (J.kg r e).congr_deriv
  unfold Jost.density direct;push_cast;ring

lemma direct_ir (G : Shear.ArealData R k D0 D S τ) (p : 0≤z.re) :
    Ingoing R S τ z 1 (direct G z) := by
  let B:=vacuumSeed G;let h:=Jost.selected B 1 z
  obtain ⟨E,M⟩:=Jost.selected_spec B 1 p
  have t:Tendsto h (𝓝[>]R) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have I:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have Ic:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp I
  have pr:Tendsto (fun r=>(Jost.principal S r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    have y:=Complex.continuous_ofReal.continuousAt.tendsto.comp ((I.pow 2).mul G.tip_zero)
    simpa [Jost.principal,Function.comp_def] using y
  refine ⟨t.congr' (Eventually.of_forall (fun r=>by
    dsimp [direct,Jost.staticField,h,B];field_simp [show Jost.clockFactor z τ r≠0 from Complex.exp_ne_zero _])),?_⟩
  have F:=(pr.mul (E.regular_derivative B p)).add (((Ic.pow 2).const_mul z).mul t)
  have h':0*Jost.indicial R k 0 z 1+z*(R:ℂ)^2*1=(R:ℂ)^2*z*1:=by ring
  rw [h'] at F;apply F.congr'
  filter_upwards [self_mem_nhdsWithin] with r e
  rw [direct,equal_momentum,Jost.staticField_momentum B M e]
  dsimp [Jost.momentum,h,B]
  field_simp [show Jost.clockFactor z τ r≠0 from Complex.exp_ne_zero _]

lemma direct_at_zero (G : Shear.ArealData R k D0 D S τ) {r : ℝ} (e : R<r) : direct G 0 r=1 := by
  have I:Ingoing R S τ 0 1 (direct G 0):=direct_ir G (by norm_num)
  have t:Tendsto (direct G 0) (𝓝[>]R) (𝓝 1):=by simpa [Jost.clockFactor] using I.field
  exact (finite_static_constant G (direct_wave G (by norm_num)) t).1 r e

theorem direct_matches_retarded (G : Shear.ArealData R k D0 D S τ) (pos : ∀ r,R<r → 0≤D r)
    (p : 0≤z.re) (n : z≠0) {r : ℝ} (e : R<r) :
    direct G z r=incoming G z r := by
  simpa using incoming_solution_line G pos p n (direct_wave G p) (direct_ir G p) r e

theorem direct_zero_frequency_limit (G : Shear.ArealData R k D0 D S τ) {r : ℝ} (e : R<r) :
    Tendsto (fun z=>direct G z r) (𝓝[Jost.retardedDomain]0) (𝓝 1) := by
  have c:=Jost.static_selected_continuous_spectrum (vacuumSeed G) 1 e
  have k:ContinuousWithinAt (fun z=>direct G z r) Jost.retardedDomain 0:=c 0 (by simp [Jost.retardedDomain])
  rw [ContinuousWithinAt,direct_at_zero G e] at k
  exact k

#print axioms direct_matches_retarded
end AdS4CFT3.Scalar.Thermal.TensorModuli
