import AdS4CFT3.ThermalPacketBounds

/-! A finite-width unstable packet in the actual H² spectral measure.
The separated flux norm is finite and strictly positive, and its
time-dependent growth bounds are proved by integration, not by multiplying
the fastest generalized mode by a formal spatial volume. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def plWeight (k:ℝ):ℝ:=k*Real.tanh (Real.pi*k)/(2*Real.pi)
lemma plWeight_cont:Continuous plWeight:=by 
  unfold plWeight;simp_rw[Real.tanh_eq_sinh_div_cosh]
  have F:Continuous (fun x:ℝ=>Real.pi*x):=by fun_prop
  exact (continuous_id.mul ((Real.continuous_sinh.comp F).div (Real.continuous_cosh.comp F) (fun x=>(Real.cosh_pos _).ne'))).div_const _
lemma plWeight_pos {k:ℝ}(K:0<k):0<plWeight k:=by
  unfold plWeight;rw[Real.tanh_eq_sinh_div_cosh];exact div_pos (mul_pos K (div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos K)) (Real.cosh_pos _))) (by positivity)
lemma plWeight_bound {k b:ℝ}(K:0≤k)(B:k≤b):plWeight k≤b/(2*Real.pi):=by
  unfold plWeight;apply div_le_div_of_nonneg_right _ (by positivity);exact (mul_le_of_le_one_right K (Real.tanh_lt_one _).le).trans B

def Win (s κ a b:ℝ):Prop:=0<a ∧ 0<b ∧ ∀k∈Ioo (0:ℝ) b,a≤bandRate s κ k ∧ robinDen s κ k (imaginaryMode (bandRate s κ k))=0
lemma packet_window {s κ a:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s)(A:0<a)(Y:a<bandRate s κ 0):∃b:ℝ,Win s κ a b:=by
  have T:= (edge_rate_germ S U K).eventually_const_lt Y
  obtain ⟨b,P,H⟩:=(mem_nhdsGT_iff_exists_Ioo_subset' (show (0:ℝ)<1 by norm_num)).mp T
  refine ⟨b,A,P,?_⟩;intro k V;have Q:=H V
  have R:κ<euclidRobin s k a:=(rate_superlevel S U V.1.le A.le).mp Q
  have C:=(mode_euclid_strict S U k).antitoneOn (show (0:ℝ)∈Ici 0 from le_refl (0:ℝ)) A.le A.le
  exact ⟨Q.le,(bandRate_spec S U V.1.le (R.trans_le C)).2⟩

def packSpec (s κ t k:ℝ)(u:ℝ):ℂ:=(Real.exp (bandRate s κ k*t):ℂ)*growField s k (bandRate s κ k) u
def packWeight (s κ t k:ℝ):ℝ:=plWeight k*radialMass (growField s k (bandRate s κ k))*Real.exp (2*bandRate s κ k*t)
def packSq (s κ b t:ℝ):ℝ:=∫k in Ioo (0:ℝ) b,packWeight s κ t k
lemma packSpec_meas {α:Type*}[MeasurableSpace α]{s:ℝ}(S:0<s)(U:s<1)(κ:ℝ){k u t:α→ℝ}(K:Measurable k)(V:Measurable u)(T:Measurable t):
    Measurable (fun i=>packSpec s κ (t i) (k i) (u i)):=by
  unfold packSpec;apply Measurable.mul _ (param_growing_meas s K ((bandRate_meas S U κ).comp K) V)
  exact Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (((bandRate_meas S U κ).comp K).mul T))
lemma packWeight_meas {s:ℝ}(S:0<s)(U:s<1)(κ t:ℝ):Measurable (packWeight s κ t):=by
  let r:=bandRate s κ;have R:Measurable r:=bandRate_meas S U κ
  exact (plWeight_cont.measurable.mul (growMass_meas s measurable_id R)).mul (Real.continuous_exp.measurable.comp ((measurable_const.mul R).mul_const t))
lemma packWeight_pos {s κ a b:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b)(t:ℝ){k:ℝ}(K:k∈Ioo 0 b):
    0<packWeight s κ t k:=mul_pos (mul_pos (plWeight_pos K.1) (grow_radial_mass_pos S U k (W.1.trans_le (W.2.2 k K).1))) (Real.exp_pos _)
lemma packWeight_upper {s κ a b:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b){t:ℝ}(T:0≤t){k:ℝ}(K:k∈Ioo 0 b):
    packWeight s κ t k≤b/(2*Real.pi)*(rbMass (1-s) a*(fieldCap s)^2)*Real.exp (2*bandRate s κ 0*t):=by
  have G:=(W.2.2 k K).1
  have P:=mul_le_mul (plWeight_bound K.1.le K.2.le) (grow_mass_uniform S U k W.1 G) (grow_radial_mass_pos S U k (W.1.trans_le G)).le (div_nonneg W.2.1.le (by positivity))
  exact mul_le_mul P (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((bandRate_anti S U κ) K.1.le) (by norm_num)) T)) (Real.exp_pos _).le (P.trans' (mul_pos (plWeight_pos K.1) (grow_radial_mass_pos S U k (W.1.trans_le G))).le)
lemma packWeight_int {s κ a b:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b){t:ℝ}(T:0≤t):IntegrableOn (packWeight s κ t) (Ioo 0 b):=by
  have H:volume (Ioo (0:ℝ) b)≠⊤:=by simp [Real.volume_Ioo]
  apply (integrableOn_const (C:=b/(2*Real.pi)*(rbMass (1-s) a*(fieldCap s)^2)*Real.exp (2*bandRate s κ 0*t)) H).mono' (packWeight_meas S U κ t).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with k K
  rw[Real.norm_eq_abs,abs_of_pos (packWeight_pos S U W t K)];exact packWeight_upper S U W T K
lemma packSq_pos {s κ a b:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b){t:ℝ}(T:0≤t):0<packSq s κ b t:=by
  have H:0≤ᵐ[volume.restrict (Ioo (0:ℝ) b)] (packWeight s κ t):=ae_restrict_mem measurableSet_Ioo |>.mono fun _ K=>(packWeight_pos S U W t K).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae H (packWeight_int S U W T)).mpr
  apply lt_of_lt_of_le (show 0<volume (Ioo (0:ℝ) b) from by rw[Real.volume_Ioo,sub_zero];exact ENNReal.ofReal_pos.mpr W.2.1) (measure_mono ?_)
  exact fun k K=>⟨(packWeight_pos S U W t K).ne',K⟩
theorem packSq_growth {s κ a b:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b){t:ℝ}(T:0≤t):
    Real.exp (2*a*t)*packSq s κ b 0≤packSq s κ b t ∧ packSq s κ b t≤Real.exp (2*bandRate s κ 0*t)*packSq s κ b 0:=by
  unfold packSq;rw[←integral_const_mul,←integral_const_mul]
  have I:=packWeight_int S U W (le_refl 0);have J:=packWeight_int S U W T
  constructor
  · apply setIntegral_mono_on (I.const_mul _) J measurableSet_Ioo;intro k K
    have R:0≤plWeight k*radialMass (growField s k (bandRate s κ k)):=mul_nonneg (plWeight_pos K.1).le (grow_radial_mass_pos S U k (W.1.trans_le (W.2.2 _ K).1)).le
    simp only[packWeight,mul_zero,Real.exp_zero,mul_one];rw[mul_comm (Real.exp _)];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (W.2.2 _ K).1 (by norm_num)) T)) R
  · apply setIntegral_mono_on J (I.const_mul _) measurableSet_Ioo;intro k K
    have R:0≤plWeight k*radialMass (growField s k (bandRate s κ k)):=mul_nonneg (plWeight_pos K.1).le (grow_radial_mass_pos S U k (W.1.trans_le (W.2.2 _ K).1)).le
    simp only[packWeight,mul_zero,Real.exp_zero,mul_one];rw[mul_comm (Real.exp _)];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((bandRate_anti S U κ) K.1.le) (by norm_num)) T)) R
lemma pack_mass_formula (s κ t k:ℝ): plWeight k*radialMass (packSpec s κ t k)=packWeight s κ t k:=by
  change plWeight k*radialMass (fun u=>(Real.exp (bandRate s κ k*t):ℂ)*growField s k (bandRate s κ k) u)=_
  rw[radialMass_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),sq,←Real.exp_add]
  unfold packWeight;rw[show bandRate s κ k*t+bandRate s κ k*t=2*bandRate s κ k*t by ring];ring
lemma packet_mode_KG {s κ a b:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b)(t:ℝ){k u:ℝ}(K:k∈Ioo 0 b)(V:u∈Ioo 0 1):
    compactKG (imaginaryMode (bandRate s κ k)) (thermalMass s) (angularSpec k) (packSpec s κ t k) u=0 ∧
    robinDen s κ k (imaginaryMode (bandRate s κ k))=0:=by
  have Y:=W.1.trans_le (W.2.2 _ K).1;refine ⟨?_,(W.2.2 _ K).2⟩
  unfold packSpec growField;rw[compactKG_scale,thermal_compact_solution S U ((imaginary_im _).symm ▸ Y) V,mul_zero]

#print axioms packSq_growth
#print axioms packet_mode_KG
end
end AdS4CFT3.Scalar.Thermal
