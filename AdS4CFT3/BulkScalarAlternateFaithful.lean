import AdS4CFT3.BulkScalarAlternateDisk
import AdS4CFT3.BulkScalarPacketCoercivity
import AdS4CFT3.BulkScalarCoherentUnitaryPair

/-!
# Faithful alternate-quantization relative entropy down to the unitarity bound

For 1/2<d<1 the improved density itself can diverge as z approaches
zero. Faithfulness is therefore proved using continuity on the *open*
wedge, integrability, and the uniform ray estimate, never continuity
of the limiting density on the closed disk. A modular-generator match
must use the actual cutoff-plane counterterm, not the finite BF endpoint.
-/
noncomputable section
open Real Set Filter MeasureTheory Matrix
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket
open WeylRelative

theorem alt_zero_forces_amplitude (U : CauchyData) {d H z : ℝ} (dp : 0<d) (q : Plane)
    (zp : 0<z) (zh : z<H) (N : squareDensity U d H q z=0) :
    U.amp (q,z)=0 ∧ U.vel (q,z)=0 := by
  have h : 0<H^2-z^2 := sub_pos.mpr ((sq_lt_sq₀ zp.le (zp.trans zh).le).2 zh)
  have s : 0≤horizontalTerms U (q,z)+(U.direction eZ (q,z))^2 := by unfold horizontalTerms; positivity
  have T:=((mul_eq_zero.mp N).resolve_left (rpow_pos_of_pos zp _).ne')
  have Hh:=add_eq_zero_iff_of_nonneg (mul_nonneg h.le s) (mul_nonneg (mul_nonneg (by norm_num) dp.le) (sq_nonneg (U.amp (q,z)))) |>.mp T
  have z0:=sq_eq_zero_iff.mp ((mul_eq_zero.mp Hh.2).resolve_left (mul_pos (by norm_num) dp).ne')
  have q0:=(mul_eq_zero.mp Hh.1).resolve_left h.ne'
  refine ⟨z0,sq_eq_zero_iff.mp ?_⟩
  unfold horizontalTerms at q0
  nlinarith only [q0,sq_nonneg (U.vel (q,z)),sq_nonneg (U.direction eX (q,z)),sq_nonneg (U.direction eY (q,z)),sq_nonneg (U.direction eZ (q,z))]

theorem alt_zero_forces_ray (U : CauchyData) {d H : ℝ} (D : 1/2<d) (hp : 0<H) (q : Plane)
    (N : squareRay U d H 0 q=0) {z : ℝ} (zp : 0<z) (zh : z<H) :
    U.amp (q,z)=0 ∧ U.vel (q,z)=0 := by
  have dp : 0<d := by linarith
  let g:=squareDensity U d H q
  have I : IntegrableOn g (Ioo 0 H) := (alt_integrable U D H q 0 H).1.mono_set Ioo_subset_Ioc_self
  have J : ∫r in Ioo 0 H,g r=0 := by
    unfold squareRay at N; rw [zero_bottom hp.le,intervalIntegral.integral_of_le hp.le,integral_Ioc_eq_integral_Ioo] at N; exact N
  have pos : 0≤ᵐ[volume.restrict (Ioo 0 H)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using alt_square_nonnegative U dp.le q hr.1.le hr.2.le
  have Z:= (integral_eq_zero_iff_of_nonneg_ae pos I).mp J
  have C : ContinuousOn g (Ioo 0 H) := fun r hr=>(square_at_positive U d H q hr.1).continuousWithinAt
  have V:=Measure.eqOn_open_of_ae_eq Z isOpen_Ioo C continuousOn_const
  exact alt_zero_forces_amplitude U dp q zp zh (V ⟨zp,zh⟩)

theorem alt_faithful (U : CauchyData) {d L R : ℝ} (D : 1/2<d) (lp : 0<L) (rp : 0<R) (a b : ℝ) :
    squareEnergy U L R d a b=0 ↔ ∀p∈openWedge a b R,U.amp p=0 ∧ U.vel p=0 := by
  refine ⟨?_,energy_zero_of_data U L R a b⟩
  intro N
  let h:=capHeight a b R
  let g:=fun q:Plane=>squareRay U d (h q) 0 q
  have C : ContinuousOn g (span a b R) := uncut_ray_continuousOn U D rp.le a b
  have Z : (∫q in span a b R,g q)=0 := (mul_eq_zero.mp N).resolve_left (norm_pos lp rp).ne'
  have gpos (q:Plane) : 0≤g q := by
    unfold g squareRay; rw [zero_bottom (show 0≤h q from height_nonnegative a b R q)]
    exact intervalIntegral.integral_nonneg (height_nonnegative a b R q)
      (fun z hz=>alt_square_nonnegative U (by linarith) q hz.1 hz.2)
  have eq:= (integral_eq_zero_iff_of_nonneg gpos (C.integrableOn_compact (show IsCompact (span a b R) from isCompact_Icc))).mp Z
  have J:=Measure.eqOn_of_ae_eq eq C continuousOn_const (span_regular rp a b).symm.subset
  intro p hp
  exact alt_zero_forces_ray U D (hp.1.trans hp.2) p.1 (J (inside_square rp hp)) hp.1 hp.2

structure ImprovedWeylCuts (U : CauchyData) (L R d a b : ℝ) where
  dim : ℝ→ℕ
  values : (ε:ℝ)→Fin (dim ε)→ℝ
  positive : ∀ε i,0<values ε i
  normalized : ∀ε,∑i,values ε i=1
  displacement : (ε:ℝ)→Matrix (Fin (dim ε)) (Fin (dim ε)) ℂ
  unitary : ∀ε,(displacement ε).conjTranspose*displacement ε=1
  matching : Tendsto (fun ε=>modularShift (values ε) (displacement ε)-finiteHamiltonian U L R d a b ε)
    (𝓝[>] 0) (𝓝 0)

def ImprovedWeylCuts.rel {U : CauchyData} {L R d a b : ℝ} (F : ImprovedWeylCuts U L R d a b) (ε:ℝ) :=
  traceRelative (F.values ε) (F.displacement ε)

theorem improved_ume_limit {U : CauchyData} {L R d a b : ℝ} (F : ImprovedWeylCuts U L R d a b)
    (D : 1/2<d) (lp : 0<L) (rp : 0<R) :
    Tendsto F.rel (𝓝[>] 0) (𝓝 (squareEnergy U L R d a b)) := by
  have J:=F.matching.add (alternate_disk_limit U D lp rp a b)
  rw [zero_add] at J; apply J.congr; intro ε
  unfold ImprovedWeylCuts.rel; rw [exact_modular_shift _ _ (F.unitary ε)]; ring

theorem improved_relative_zero_iff {U : CauchyData} {L R d a b E : ℝ} (F : ImprovedWeylCuts U L R d a b)
    (D : 1/2<d) (lp : 0<L) (rp : 0<R) (lim : Tendsto F.rel (𝓝[>] 0) (𝓝 E)) :
    E=0 ↔ ∀p∈openWedge a b R,U.amp p=0 ∧ U.vel p=0 := by
  rw [tendsto_nhds_unique lim (improved_ume_limit F D lp rp),alt_faithful U D lp rp]

#print axioms alt_faithful
#print axioms improved_ume_limit
end AdS4CFT3.ScalarPacket
