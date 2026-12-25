import AdS4CFT3.ThermalHairJostWeightedBound

/-!
# Existence and uniqueness of a normalized ingoing seed on a finite exterior

The exponential conjugation is undone in the field itself. The output
has an arbitrary prescribed horizon amplitude and satisfies the
unconjugated optical integral equation, rather than being a fixed
point for an abstract Lipschitz map supplied as input.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory Real
open scoped Topology Interval NNReal

variable {R b c M : ℝ} {w V : ℝ→ℂ} {p : ℝ→ℝ}

def amplify (hr : R≤b) (L : ℝ) (f : Path R b) (x : ℝ) := (weight L R x:ℂ)*lift hr f x
lemma amplify_cont (hr : R≤b) (L : ℝ) (f : Path R b) : Continuous (amplify hr L f) :=
  (Complex.continuous_ofReal.comp (weight_cont L R)).mul (lift_cont hr f)

lemma amplify_dist (hr : R≤b) (L : ℝ) (f g : Path R b) (x : ℝ) :
    ‖amplify hr L f x-amplify hr L g x‖≤‖f-g‖*weight L R x := by
  unfold amplify lift; rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..),mul_comm]
  exact mul_le_mul_of_nonneg_right ((f-g).norm_coe_le_norm _) (weight_pos ..).le

def step (A : Patch R b c M w V p) (a : ℂ) (L : ℝ) (f : Path R b) : Path R b :=
  ⟨fun x=>(a+integral R b w V p (amplify A.width.le L f) x)/(weight L R x:ℂ),
    (continuous_const.add ((A.primitive_continuous (amplify_cont ..)).comp continuous_subtype_val)).div
      ((Complex.continuous_ofReal.comp (weight_cont L R)).comp continuous_subtype_val)
      (fun x=>Complex.ofReal_ne_zero.mpr (weight_pos ..).ne')⟩

lemma step_dist (A : Patch R b c M w V p) (a : ℂ) {L : ℝ} (l : 0<L) (f g : Path R b) :
    dist (step A a L f) (step A a L g)≤M/(c*L)*dist f g := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg A.cap (mul_pos A.lower l).le) (norm_nonneg _))).mpr
  intro r
  change ‖(a+integral R b w V p (amplify A.width.le L f) r)/(weight L R r:ℂ)-
    (a+integral R b w V p (amplify A.width.le L g) r)/(weight L R r:ℂ)‖≤_
  rw [←sub_div,add_sub_add_left_eq_sub,←A.integral_sub (amplify_cont ..) (amplify_cont ..)]
  exact A.conjugated_bound l (norm_nonneg _) (fun x _=>amplify_dist A.width.le L f g x) r.property

def damping (M c : ℝ) := 1+2*M/c
lemma Patch.damping_pos (A : Patch R b c M w V p) : 0<damping M c :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (by norm_num) A.cap) A.lower.le)

lemma contracting (A : Patch R b c M w V p) (a : ℂ) : ContractingWith (1/2:ℝ≥0) (step A a (damping M c)) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun f g=>?_⟩
  apply (step_dist A a A.damping_pos f g).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply (div_le_iff₀ (mul_pos A.lower A.damping_pos)).mpr
  unfold damping; field_simp [A.lower.ne']; linarith [A.lower]

/-- Interior and horizon are both included in the integral equation.
The arbitrary extension above b has no physical significance. -/
structure Solves (R b : ℝ) (w V : ℝ→ℂ) (p : ℝ→ℝ) (a : ℂ) (h : ℝ→ℂ) : Prop where
  continuous : Continuous h
  equation : ∀ x∈Icc R b,h x=a+integral R b w V p h x

lemma Solves.horizon {a : ℂ} {h : ℝ→ℂ} (S : Solves R b w V p a h) (hr : R≤b) : h R=a := by
  simpa [integral] using S.equation R ⟨le_rfl,hr⟩

theorem Patch.exists_slab (A : Patch R b c M w V p) (a : ℂ) : ∃ h,Solves R b w V p a h := by
  let L:=damping M c
  let T:=step A a L
  have C:=contracting A a
  let f:Path R b:=C.fixedPoint T
  have fix:T f=f:=C.fixedPoint_isFixedPt
  let h:=amplify A.width.le L f
  refine ⟨h,amplify_cont ..,?_⟩
  intro x e
  have E:=congrArg (fun v : Path R b=>v ⟨x,e⟩) fix
  change (a+integral R b w V p h x)/(weight L R x:ℂ)=f ⟨x,e⟩ at E
  change (weight L R x:ℂ)*f (projIcc R b A.width.le x)=_
  rw [projIcc_of_mem A.width.le e,←E]
  field_simp [Complex.ofReal_ne_zero.mpr (weight_pos L R x).ne']

lemma integral_local {f g : ℝ→ℂ} (e : EqOn f g (Ioc R b)) :
    integral R b w V p f=integral R b w V p g := by
  have d:driving R b w V f=driving R b w V g:=by
    funext x; unfold driving trim; split_ifs with hx
    · dsimp only; rw [e hx]
    · rfl
  unfold integral flux inner; rw [d]

def encode (R b L : ℝ) (h : ℝ→ℂ) (H : Continuous h) : Path R b :=
  ⟨fun x=>h x/(weight L R x:ℂ),(H.comp continuous_subtype_val).div
    ((Complex.continuous_ofReal.comp (weight_cont L R)).comp continuous_subtype_val)
    (fun x=>Complex.ofReal_ne_zero.mpr (weight_pos ..).ne')⟩

lemma amplify_encode {h : ℝ→ℂ} (H : Continuous h) (hr : R≤b) (L : ℝ) :
    EqOn (amplify hr L (encode R b L h H)) h (Icc R b) := by
  intro x e; unfold amplify lift; rw [projIcc_of_mem hr e]
  change (weight L R x:ℂ)*(h x/(weight L R x:ℂ))=h x
  field_simp [Complex.ofReal_ne_zero.mpr (weight_pos L R x).ne']

lemma encode_fixed (A : Patch R b c M w V p) {a : ℂ} {h : ℝ→ℂ} (S : Solves R b w V p a h) (L : ℝ) :
    step A a L (encode R b L h S.continuous)=encode R b L h S.continuous := by
  ext x
  have E:=integral_local (w:=w) (V:=V) (p:=p) ((amplify_encode S.continuous A.width.le L).mono Ioc_subset_Icc_self)
  change (a+integral R b w V p _ x)/(weight L R x:ℂ)=h x/(weight L R x:ℂ)
  rw [E,←S.equation x x.property]

theorem Patch.unique_on_slab (A : Patch R b c M w V p) {a : ℂ} {f g : ℝ→ℂ}
    (F : Solves R b w V p a f) (G : Solves R b w V p a g) : EqOn f g (Icc R b) := by
  let L:=damping M c
  have E:= (contracting A a).fixedPoint_unique' (encode_fixed A F L) (encode_fixed A G L)
  intro x hx
  have j:=congrArg (fun v : Path R b=>v ⟨x,hx⟩) E
  change f x/(weight L R x:ℂ)=g x/(weight L R x:ℂ) at j
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (weight_pos L R x).ne')).mp j

#print axioms Patch.exists_slab
#print axioms Patch.unique_on_slab
end AdS4CFT3.Scalar.Thermal.Jost
