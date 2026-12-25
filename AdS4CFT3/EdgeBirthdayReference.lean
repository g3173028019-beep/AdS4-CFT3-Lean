import AdS4CFT3.EdgeBirthdayIndependence
/-! # The actual normalized product reference law and its local moments -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Birthday
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter Edge.Virial
open scoped Topology
def law(n:ℕ)(T:ℝ):Measure (Vec n):=volume.withDensity (fun x=>ENNReal.ofReal (sites T x/U T^n))
lemma sites_cont(n:ℕ)(T:ℝ):Continuous (@sites n T):=by unfold sites soft;fun_prop (disch:=intros;positivity)
lemma raw_law(n:ℕ){T:ℝ}(hT:1≤T)(F:Vec n→ℝ):(∫x,F x ∂law n T)=E T F:=by
  have hu:=U_pos hT
  have h:Measurable (fun x:Vec n=>ENNReal.ofReal (sites T x/U T^n)):=ENNReal.measurable_ofReal.comp ((sites_cont n T).div_const _).measurable
  unfold law E W;rw [integral_withDensity_eq_integral_toReal_smul h (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (sites_nonneg hT _) (pow_nonneg hu.le _)),smul_eq_mul]
  have he(x:Vec n):sites T x/U T^n*F x=(sites T x*F x)/U T^n:=by ring
  simp_rw [he,integral_div]
lemma probability(n:ℕ){T:ℝ}(hT:1≤T):IsProbabilityMeasure (law n T) where
  measure_univ:=by
    unfold law;rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,←ofReal_integral_eq_lintegral_ofReal ((sites_int n hT).div_const _) (.of_forall fun y=>div_nonneg (sites_nonneg hT y) (pow_nonneg (U_pos hT).le n)),integral_div,site_mass,div_self (pow_ne_zero n (U_pos hT).ne'),ENNReal.ofReal_one]
abbrev Link(n:ℕ):=Fin n×Fin n
def val {n:ℕ}(k a T:ℝ)(e:Link n):Vec n→ℝ:=edgeF k a T e.1 e.2
lemma val_int {n:ℕ}(k a:ℝ){T:ℝ}(hT:1≤T)(e:Link n):Integrable (val k a T e) (law n T):=by
  letI:=probability n hT
  exact (integrable_const (μ:=law n T) (1:ℝ)).mono' (edge_cont ..).aestronglyMeasurable (.of_forall fun x=>edge_abs ..)
lemma first {n:ℕ}{k T:ℝ}(hk:0<k)(hT:1≤T)(a:ℝ){e:Link (n+2)}(he:e.1<e.2):
    (∫x,val k a T e x ∂law (n+2) T)=chance k a T:=by
  rw [raw_law _ hT];unfold E val;rw [show W T (edgeF k a T e.1 e.2)=U T^n*lost k a T from tagged hk hT a he.ne]
  unfold chance;rw [pow_add];field_simp [(U_pos hT).ne']
lemma second {n:ℕ}{k T:ℝ}(hk:0<k)(hT:1≤T)(a:ℝ){e d:Link (n+2)}(he:e.1<e.2)(hd:d.1<d.2)(hne:e≠d):
    (∫x,val k a T e x*val k a T d x ∂law (n+2) T)≤bound k a T^2:=by
  have hu:=U_pos hT;rw [raw_law _ hT];unfold E
  apply (div_le_div_of_nonneg_right (double_bound hk hT a he hd hne) (pow_nonneg hu.le _)).trans_eq
  unfold bound;rw [pow_add];field_simp [hu.ne']
lemma chance_bounds {k T:ℝ}(hk:0<k)(hT:1≤T)(a:ℝ):
    0≤chance k a T ∧ chance k a T≤1 ∧ chance k a T≤bound k a T:=by
  have hu:=U_pos hT
  let e:Link 2:=(0,1)
  have he:e.1<e.2:=by decide
  have hf:=first (n:=0) hk hT a he
  letI:=probability 2 hT
  have hn:0≤∫x,val k a T e x ∂law 2 T:=integral_nonneg fun x=>(edge_range ..).1
  have h1: (∫x,val k a T e x ∂law 2 T)≤1:=by
    have h:=integral_mono (val_int k a hT e) (integrable_const (μ:=law 2 T) (1:ℝ)) (fun x=>(edge_range k a T e.1 e.2 x).2)
    simpa using h
  refine ⟨hf ▸ hn,hf ▸ h1,?_⟩
  have htag:=tagged (n:=0) hk hT a he.ne
  have hsingle:=single_bound (n:=1) hk hT a he.ne
  change W T (edgeF k a T e.1 e.2) = _ at htag
  rw [htag,pow_zero,one_mul,pow_one] at hsingle
  unfold chance bound;apply (div_le_div_of_nonneg_right hsingle (sq_nonneg _)).trans_eq
  field_simp [hu.ne']
end AdS4CFT3.MassGas.Edge.Birthday
