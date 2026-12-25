import AdS4CFT3.HydroElectricRNDyonicTensorBoundaryLinearity
/-!
# Full complex spin-two response away from a dyonic normal frequency

The result is an implication about the actual two-channel ingoing EF
boundary problem. A unit scalar solution is enough; the absence of a
normal mode is used only to exclude other stresses for the same strain.
No finite-frequency existence or pole-free assumption is hidden in a
definition of viscosity. The parity-even, source-linear gravitational
counterterm is applied separately to plus and cross.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.Polarizations

theorem scaled {h n b:ℝ} {z S F:ℂ} {counter:ℝ→ℂ} (a:ℂ)
    (w:trace h n b z S counter F):
    trace h n b z (a*S) (fun r=>a*counter r) (a*F):=by
  have e:mix a 0 counter counter=(fun r=>a*counter r):=by funext r;simp [mix]
  simpa only [e,zero_mul,add_zero] using trace_mix a 0 w w

theorem unique_trace {h n b:ℝ} {z S F G:ℂ} {counter:ℝ→ℂ}
    (reg:¬normal h n b z) (p:trace h n b z S counter F)
    (q:trace h n b z S counter G):F=G:=by
  have gap:=trace_mix 1 (-1) p q
  have e:(mix 1 (-1) counter counter)=fun _=>(0:ℂ):=by funext r;simp [mix]
  rw [e] at gap
  have w:trace h n b z 0 (fun _=>0) (F-G):=by simpa [sub_eq_add_neg] using gap
  exact sub_eq_zero.mp (zero_source reg w)

/-- Plus and cross are independent Fourier amplitudes; spin-two geometry
shows they obey the same sourced scalar radial problem. -/
def twoTrace (h n b:ℝ) (z:ℂ) (counter:ℝ→ℂ) (source stress:ℂ × ℂ):Prop:=
  trace h n b z source.1 (fun r=>source.1*counter r) stress.1 ∧
    trace h n b z source.2 (fun r=>source.2*counter r) stress.2

theorem diagonal_graph {h n b:ℝ} {z F:ℂ} {counter:ℝ→ℂ} (reg:¬normal h n b z)
    (unit:trace h n b z 1 counter F) (source stress:ℂ × ℂ):
    twoTrace h n b z counter source stress ↔ stress=(source.1*F,source.2*F):=by
  have P:trace h n b z source.1 (fun r=>source.1*counter r) (source.1*F):=by
    simpa only [mul_one] using scaled source.1 unit
  have C:trace h n b z source.2 (fun r=>source.2*counter r) (source.2*F):=by
    simpa only [mul_one] using scaled source.2 unit
  constructor
  · rintro ⟨p,c⟩;exact Prod.ext (unique_trace reg p P) (unique_trace reg c C)
  · rintro rfl;exact ⟨P,C⟩

/-- The two helicity-two circular eigenstrains see the same complex
retarded stress; the conductivity Hall rotation does not rotate gravity. -/
theorem helicity_independent {h n b:ℝ} {z F:ℂ} {counter:ℝ→ℂ}
    (reg:¬normal h n b z) (unit:trace h n b z 1 counter F) (a:ℂ):
    twoTrace h n b z counter (a,Complex.I*a) (a*F,Complex.I*(a*F)) ∧
    twoTrace h n b z counter (a,-Complex.I*a) (a*F,-Complex.I*(a*F)):=by
  constructor <;>apply (diagonal_graph reg unit _ _).mpr <;>apply Prod.ext <;>simp [mul_assoc]

/-- At any charge angle with the same total charge and horizon radius,
the same retarded matrix follows from a *single* reference unit solution
and a verified normal-mode exclusion at the reference angle. -/
theorem angular_transfer {h n b m c:ℝ} {z F:ℂ} {counter:ℝ→ℂ}
    (circle:n^2+b^2=m^2+c^2) (reg:¬normal h n b z)
    (unit:trace h n b z 1 counter F) (source stress:ℂ × ℂ):
    twoTrace h m c z counter source stress ↔ stress=(source.1*F,source.2*F):=by
  have nm:¬normal h m c z:=by
    intro j;apply reg
    change z∈{x:ℂ|normal h n b x}
    rw [equal_normal_spectrum circle h];exact j
  exact diagonal_graph nm ((same_observations circle h z 1 F counter).mp unit) source stress

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.Polarizations
