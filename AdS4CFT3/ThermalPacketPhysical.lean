import AdS4CFT3.ThermalPacketGrowth
import AdS4CFT3.ThermalPolarWave

/-! An actual finite-norm growing physical-space packet, conditional only
on the ordinary scalar radial Mehler–Fock Plancherel identity on H². Its
synthesis kernel, both measures, finite spectral band and integrated bulk
norm are explicit; the interface contains no KG, Robin, temporal-growth
or AdS/CFT claim. Classical transform: NIST DLMF §14.20(vi). -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def polarArea (r:ℝ):ℝ:=2*Real.pi*Real.sinh r
def canonWeight (u:ℝ):ℝ:=u^(-1/2:ℝ)/(u*(1-u))
def hSynthesis (b:ℝ)(f:ℝ→ℂ)(r:ℝ):ℂ:=∫k in Ioo (0:ℝ) b,(plWeight k:ℂ)*f k*sphericalMode k r
/-- Standard finite-band zonal H² Plancherel theorem, with the standard
geodesic-radius area and the *actual* zonal eigenfunction defined by the
angle integral. Specifying an arbitrary Hilbert-space isometry would
not identify this physical-space field. -/
structure H2RadialPlancherel : Prop where
  finiteBand : ∀b:ℝ,0<b→∀f:ℝ→ℂ, Measurable f→(∃C:ℝ,∀k∈Ioo (0:ℝ) b,‖f k‖≤C)→
    IntegrableOn (fun r=>polarArea r*‖hSynthesis b f r‖^2) (Ioi 0) ∧
    (∫r in Ioi (0:ℝ),polarArea r*‖hSynthesis b f r‖^2)=∫k in Ioo (0:ℝ) b,plWeight k*‖f k‖^2

def physicalPacket (s κ b t u r:ℝ):ℂ:=hSynthesis b (fun k=>packSpec s κ t k u) r
def positionNormDensity (s κ b t u:ℝ):ℝ:=canonWeight u*(∫r in Ioi (0:ℝ),polarArea r*‖physicalPacket s κ b t u r‖^2)
def positionNormSq (s κ b t:ℝ):ℝ:=∫u in Ioo (0:ℝ) 1,positionNormDensity s κ b t u
def jointDensity (s κ t:ℝ)(p:ℝ×ℝ):ℝ:=plWeight p.1*radialDensity (packSpec s κ t p.1) p.2
lemma radial_scale (F:ℝ→ℂ)(c:ℂ)(u:ℝ):radialDensity (fun z=>c*F z) u=‖c‖^2*radialDensity F u:=by
  simp only[radialDensity,Complex.normSq_eq_norm_sq,norm_mul,mul_pow];ring
lemma joint_meas {s:ℝ}(S:0<s)(U:s<1)(κ t:ℝ):Measurable (jointDensity s κ t):=by
  have F:= packSpec_meas S U κ (measurable_fst (β:=ℝ)) measurable_snd (measurable_const (a:=t))
  unfold jointDensity radialDensity;apply (plWeight_cont.measurable.comp measurable_fst).mul
  apply Measurable.mul _ (Complex.continuous_normSq.measurable.comp F);fun_prop
lemma packet_joint_int {s κ a b:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b){t:ℝ}(T:0≤t):
    Integrable (jointDensity s κ t) ((volume.restrict (Ioo (0:ℝ) b)).prod (volume.restrict (Ioo 0 1))):=by
  apply (integrable_prod_iff (joint_meas S U κ t).aestronglyMeasurable).mpr;constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with k K
    have I:=grow_radial_integrable S U k (W.1.trans_le (W.2.2 k K).1)
    let c:ℂ:=Real.exp (bandRate s κ k*t)
    apply ((I.const_mul (‖c‖^2)).const_mul (plWeight k)).congr
    exact Eventually.of_forall fun u=>by change plWeight k*(‖c‖^2*radialDensity (growField s k (bandRate s κ k)) u)=plWeight k*radialDensity (fun z=>c*growField s k (bandRate s κ k) z) u;rw[radial_scale]
  · apply (packWeight_int S U W T).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with k K
    rw[←pack_mass_formula];unfold radialMass;rw[←integral_const_mul];apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u V
    exact (abs_of_nonneg (mul_nonneg (plWeight_pos K.1).le (radialDensity_nonneg _ V))).symm
lemma compare_slice {s κ a b:ℝ}(P:H2RadialPlancherel)(S:0<s)(U:s<1)(W:Win s κ a b){t:ℝ}(T:0≤t){u:ℝ}(V:u∈Ioo 0 1):
    positionNormDensity s κ b t u=∫k in Ioo (0:ℝ) b,jointDensity s κ t (k,u):=by
  have A:=P.finiteBand b W.2.1 (fun k=>packSpec s κ t k u) (packSpec_meas S U κ measurable_id measurable_const measurable_const) (by
    refine ⟨Real.exp (bandRate s κ 0*t)*fieldCap s,?_⟩;intro k K
    rw[packSpec,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((bandRate_anti S U κ) K.1.le) T)) (field_uniform S U k (W.1.trans_le (W.2.2 _ K).1).le V) (norm_nonneg _) (Real.exp_pos _).le)
  unfold positionNormDensity physicalPacket;rw[A.2,←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioo;intro k _
  simp only[jointDensity,canonWeight,radialDensity,Complex.normSq_eq_norm_sq];ring
/-- No 'finite' conclusion is inferred from Lean's total integral: actual
integrability of the radial physical norm density is established separately. -/
theorem physical_parseval {s κ a b:ℝ}(P:H2RadialPlancherel)(S:0<s)(U:s<1)(W:Win s κ a b){t:ℝ}(T:0≤t):
    IntegrableOn (positionNormDensity s κ b t) (Ioo (0:ℝ) 1) ∧ positionNormSq s κ b t=packSq s κ b t:=by
  have I:=packet_joint_int S U W T
  have E:positionNormDensity s κ b t =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun u=>∫k in Ioo (0:ℝ) b,jointDensity s κ t (k,u):=
    ae_restrict_mem measurableSet_Ioo |>.mono fun _ V=>compare_slice P S U W T V
  refine ⟨I.integral_prod_right.congr E.symm,?_⟩
  unfold positionNormSq;rw[integral_congr_ae E,←integral_integral_swap (f:=fun k u=>jointDensity s κ t (k,u)) I]
  apply setIntegral_congr_fun measurableSet_Ioo;intro k _;change (∫u in Ioo (0:ℝ) 1,plWeight k*radialDensity (packSpec s κ t k) u)=packWeight s κ t k
  rw[integral_const_mul];exact pack_mass_formula s κ t k

/-- Existence of an exponentially growing finite-norm radial physical
packet, not just a delta-normalized generalized H² eigenfunction. -/
theorem finite_norm_growing_packet {s κ:ℝ}(P:H2RadialPlancherel)(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    ∃a b:ℝ,Win s κ a b ∧ 0<positionNormSq s κ b 0 ∧ ∀t:ℝ,0≤t→
      IntegrableOn (positionNormDensity s κ b t) (Ioo (0:ℝ) 1) ∧
      Real.exp (2*a*t)*positionNormSq s κ b 0≤positionNormSq s κ b t ∧
      positionNormSq s κ b t≤Real.exp (2*bandRate s κ 0*t)*positionNormSq s κ b 0:=by
  have G:=edge_positive S U K
  obtain ⟨b,W⟩:=packet_window S U K (half_pos G) (half_lt_self G)
  have Z:=physical_parseval P S U W (le_refl 0);refine ⟨_,b,W,Z.2 ▸ packSq_pos S U W (le_refl 0),?_⟩
  intro t T;have J:=physical_parseval P S U W T;refine ⟨J.1,?_⟩;rw[J.2,Z.2];exact packSq_growth S U W T

#print axioms finite_norm_growing_packet
end
end AdS4CFT3.Scalar.Thermal
