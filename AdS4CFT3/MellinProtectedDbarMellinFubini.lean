import AdS4CFT3.MellinProtectedDbarRealMellin
/-!
# Recover the actual double Mellin transform after the position-space integral

The real-strip identity is not just the formal evaluation in a
convenient order: fix the Schwinger parameter, prove finite positive
radial and angular integrals, then integrate this majorant over
the remaining logit. Fubini now permits the order in which the
Witten diagram is constructed first, before the two scale transforms.
-/
namespace AdS4CFT3.MellinProtectedDbarMellinFubini
open Real MeasureTheory
open MellinProtectedDbarPositiveRadial (original)
open MellinProtectedDbarRealMellin (κ positive diagram)
open MellinContactPhysicalBetaProfile (h h_int mass)
noncomputable section
abbrev area:Measure (ℝ×ℝ):=volume.prod volume
def integrand (a b x y t v u:ℝ):=exp (y*v)*(exp (-x*u)*original a b (exp u*κ t v))
def betaRad (a b x:ℝ):=Gamma (a-x)*Gamma (b-x)*Gamma x^2
def betaAng (x y:ℝ):=Gamma (x-y)*Gamma y/Gamma x

theorem coordinate_meas (a b:ℝ):Measurable (original a b):=by
  have H:Measurable (fun p:ℝ×ℝ=>(sigmoid p.2)^a*(sigmoid (log p.1-p.2))^b):=by fun_prop
  exact (measurable_const.mul (H.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable)

theorem joint (a b x y:ℝ):Measurable (fun w:ℝ×(ℝ×ℝ)=>integrand a b x y w.1 w.2.1 w.2.2):=by
  unfold integrand
  have H:=coordinate_meas a b
  unfold κ;fun_prop

theorem positive_input {a b x:ℝ} (x0:0<x) (ha:x<a) (hb:x<b) (y t v u:ℝ):
    0≤integrand a b x y t v u:=by
  have A:=Gamma_pos_of_pos (lt_trans x0 ha)
  have B:=Gamma_pos_of_pos (lt_trans x0 hb)
  unfold integrand original
  have H (r:ℝ):0≤∫w:ℝ,(sigmoid w)^a*(sigmoid (log r-w))^b:=integral_nonneg fun w=>
    mul_nonneg (rpow_nonneg (sigmoid_pos _).le _) (rpow_nonneg (sigmoid_pos _).le _)
  positivity

theorem radial_section {a b x:ℝ} (hx:0<x) (ha:x<a) (hb:x<b) (y t v:ℝ):
    (∫u,integrand a b x y t v u)=exp (y*v)*(κ t v)^x*betaRad a b x:=by
  unfold integrand betaRad;rw [integral_const_mul,MellinProtectedDbarRealMellin.shifted_radial hx ha hb (positive _ _)];ring

theorem radial_abs {a b x:ℝ} (hx:0<x) (ha:x<a) (hb:x<b) (y t v:ℝ):
    Integrable (integrand a b x y t v):=by
  apply Integrable.of_integral_ne_zero
  rw [radial_section hx ha hb]
  have A:=Gamma_pos_of_pos (sub_pos.mpr ha);have B:=Gamma_pos_of_pos (sub_pos.mpr hb)
  have C:=Gamma_pos_of_pos hx;have D:=positive t v
  unfold betaRad;positivity

theorem partial {a b x y:ℝ} (hy:0<y) (hxy:y<x) (ha:x<a) (hb:x<b) (t:ℝ):
    Integrable (fun q:ℝ×ℝ=>integrand a b x y t q.1 q.2) area ∧
    (∫q:ℝ×ℝ,integrand a b x y t q.1 q.2 ∂area)=h (x-y) y (-t)*betaAng x y*betaRad a b x:=by
  have hx:=lt_trans hy hxy
  have I:Integrable (fun v:ℝ=>h (x-y) y (-t)*h (x-y) y (t-v)*betaRad a b x):=
    (((h_int (sub_pos.mpr hxy) hy).comp_sub_left t).const_mul _).mul_const _
  have J:Integrable (fun q:ℝ×ℝ=>integrand a b x y t q.1 q.2) area:=by
    apply (integrable_prod_iff ((joint a b x y).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2
    refine ⟨.of_forall fun v=>radial_abs hx ha hb _ _ _,?_⟩
    simp_rw [Real.norm_of_nonneg (positive_input hx ha hb _ _ _ _),radial_section hx ha hb,
      MellinProtectedDbarRealMellin.shape_tilt]
    exact I
  refine ⟨J,?_⟩
  rw [integral_prod _ J]
  simp_rw [radial_section hx ha hb,MellinProtectedDbarRealMellin.shape_tilt,integral_mul_const,integral_const_mul]
  rw [integral_sub_left_eq_self (h (x-y) y) volume t,mass (sub_pos.mpr hxy) hy,sub_add_cancel]
  rfl

theorem full_abs {a b x y:ℝ} (hy:0<y) (hxy:y<x) (ha:x<a) (hb:x<b):
    Integrable (fun w:ℝ×(ℝ×ℝ)=>integrand a b x y w.1 w.2.1 w.2.2) (volume.prod area):=by
  apply (integrable_prod_iff (joint a b x y).aestronglyMeasurable).2
  refine ⟨.of_forall fun t=>(partial hy hxy ha hb t).1,?_⟩
  simp_rw [Real.norm_of_nonneg (positive_input (lt_trans hy hxy) ha hb _ _ _ _),(partial hy hxy ha hb _).2]
  exact ((((h_int (sub_pos.mpr hxy) hy).comp_neg).mul_const _).mul_const _)

def doubleMellin (a b x y:ℝ):ℝ:=∫q:ℝ×ℝ,
  exp (y*q.1)*exp (-x*q.2)*diagram a b (exp q.2) (exp q.1) ∂area

/-- A double weighted integral of the actual *assembled* positive
D̄ in log(U),log(V), on every interior point of the real strip. -/
theorem genuine {a b x y:ℝ} (hy:0<y) (hxy:y<x) (ha:x<a) (hb:x<b):
    doubleMellin a b x y=Gamma (a-x)*Gamma (b-x)*Gamma y^2*Gamma (x-y)^2:=by
  have E (q:ℝ×ℝ):exp (y*q.1)*exp (-x*q.2)*diagram a b (exp q.2) (exp q.1)=
      ∫t:ℝ,integrand a b x y t q.1 q.2:=by
    unfold diagram integrand
    rw [log_exp,←integral_const_mul];congr 1;funext t;ring
  unfold doubleMellin
  simp_rw [E]
  rw [←integral_integral_swap (full_abs hy hxy ha hb)]
  simp_rw [(partial hy hxy ha hb _).2,integral_mul_const,integral_neg_eq_self,
    mass (sub_pos.mpr hxy) hy,sub_add_cancel]
  unfold betaRad betaAng
  have G:Gamma x≠0:=(Gamma_pos_of_pos (lt_trans hy hxy)).ne'
  field_simp <;> ring
#print axioms full_abs
#print axioms genuine
end
end AdS4CFT3.MellinProtectedDbarMellinFubini
