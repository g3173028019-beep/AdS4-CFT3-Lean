import AdS4CFT3.GravitonCurvature
import AdS4CFT3.ScalarDictionary
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Euclidean transverse graviton: regular mode and renormalized flux
Angular momentum is q≥0 along r and the metric source is unit normalized.
The z³ normalizable coefficient and the finite flux follow from the exact
radial solution; subtracting the local q²/z divergence is made explicit.
-/
noncomputable section
namespace AdS4CFT3.Graviton
open Real Set Filter
open scoped Topology

lemma cos_has (q r : ℝ) : HasDerivAt (fun t => Real.cos (q*t)) (-q*Real.sin (q*r)) r := by
  convert ((hasDerivAt_id' r).const_mul q).cos using 1; ring

lemma cos_second (q r : ℝ) : HasDerivAt (fun t => -q*Real.sin (q*t)) (-q^2*Real.cos (q*r)) r := by
  convert (((hasDerivAt_id' r).const_mul q).sin.const_mul (-q)) using 1; ring

/-- A genuine C² plane-wave metric family, including its spatial second derivative. -/
def plane (q : ℝ) (u : ℝ→ℝ) (hu : ∀ z, 0<z → DifferentiableAt ℝ u z)
    (hd : ∀ z, 0<z → DifferentiableAt ℝ (deriv u) z) : Field where
 jet z r := ⟨u z*Real.cos (q*r),deriv u z*Real.cos (q*r),u z*(-q*Real.sin (q*r)),
   deriv (deriv u) z*Real.cos (q*r),deriv u z*(-q*Real.sin (q*r)),deriv u z*(-q*Real.sin (q*r)),
   u z*(-q^2*Real.cos (q*r))⟩
 firstZ z _r h := ((hu z h).hasDerivAt.mul_const _)
 firstR _z r _ := (cos_has q r).const_mul _
 zz z _r h := (hd z h).hasDerivAt.mul_const _
 zr z _r h := (hu z h).hasDerivAt.mul_const _
 rz _z r _ := (cos_has q r).const_mul _
 rr _z r _ := (cos_second q r).const_mul _

def radialTT (q : ℝ) (u : ℝ→ℝ) (z : ℝ) :=
  deriv (deriv u) z-2*deriv u z/z-q^2*u z

theorem plane_Einstein (q : ℝ) (u : ℝ→ℝ) (hu : ∀ z, 0<z → DifferentiableAt ℝ u z)
    (hd : ∀ z, 0<z → DifferentiableAt ℝ (deriv u) z) {z : ℝ} (hz : 0<z) (r : ℝ) :
    HasDerivAt (fun e => einstein (eval (perturbed (plane q u hu hd) e) z r) 1 1)
      (-radialTT q u z*Real.cos (q*r)/2) 0 := by
  apply (tt_linearized (plane q u hu hd) hz r).congr_deriv
  dsimp [plane,radialTT]; ring

def solution (q z : ℝ) : ℝ := (1+q*z)*Scalar.profile q z

lemma solution_has (q z : ℝ) :
    HasDerivAt (solution q) (-q^2*z*Scalar.profile q z) z := by
  apply (((hasDerivAt_const z (1:ℝ)).fun_add ((hasDerivAt_id' z).const_mul q)).fun_mul
    (Scalar.profile_hasDerivAt q z)).congr_deriv
  ring

lemma solution_deriv (q : ℝ) : deriv (solution q) = fun z => -q^2*z*Scalar.profile q z :=
   funext (fun z => (solution_has q z).deriv)

lemma solution_second (q z : ℝ) :
    HasDerivAt (deriv (solution q)) ((q^3*z-q^2)*Scalar.profile q z) z := by
  rw [solution_deriv]
  apply (((hasDerivAt_id' z).const_mul (-q^2)).fun_mul (Scalar.profile_hasDerivAt q z)).congr_deriv
  ring

lemma solution_ode (q : ℝ) {z : ℝ} (hz : 0<z) : radialTT q (solution q) z=0 := by
  rw [radialTT,(solution_second q z).deriv,(solution_has q z).deriv,solution]
  field_simp [hz.ne']; ring

lemma solution_decay {q : ℝ} (hq : 0<q) : Tendsto (solution q) atTop (𝓝 0) := by
  have h : Tendsto (fun z => z*Scalar.profile q z) atTop (𝓝 0) := by
    simpa [Scalar.profile,neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 q hq
  convert (Scalar.profile_decay hq).add (h.const_mul q) using 1
  · funext z; unfold solution; ring
  · ring

def waveField (q : ℝ) := plane q (solution q) (fun z _ => (solution_has q z).differentiableAt)
  (fun z _ => (solution_second q z).differentiableAt)

/-- All 16 linearized gravitational equations vanish for this source mode. -/
theorem regular_Einstein (q : ℝ) {z : ℝ} (hz : 0<z) (r : ℝ) (i j : I) :
    HasDerivAt (fun e => einstein (eval (perturbed (waveField q) e) z r) i j) 0 0 := by
  apply (tt_full_linearized (waveField q) hz r i j).congr_deriv
  have ho := solution_ode q hz
  have he : ((waveField q).jet z r).z/z-(((waveField q).jet z r).zz+((waveField q).jet z r).rr)/2=0 := by
    dsimp only [waveField,plane]
    unfold radialTT at ho
    linear_combination -Real.cos (q*r)/2 * ho
  simp [he]

lemma regular_boundary (q : ℝ) : solution q 0=1 := by simp [solution,Scalar.profile]

lemma profile_slope (q : ℝ) :
    Tendsto (fun z : ℝ => (Scalar.profile q z-1)/z) (𝓝[>] 0) (𝓝 (-q)) := by
  have h := (Scalar.profile_hasDerivAt q 0).tendsto_slope_zero_right
  simpa [Scalar.profile,div_eq_inv_mul] using h

/-- Finite part of the outward radial derivative after the specified local
    subtraction. No tensor-operator normalization is inferred here. -/
theorem finite_flux (q : ℝ) :
    Tendsto (fun z : ℝ => -deriv (solution q) z/z^2-q^2/z) (𝓝[>] 0) (𝓝 (-q^3)) := by
  have h := (profile_slope q).const_mul (q^2)
  rw [show -q^3=q^2*(-q) by ring]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn := (show 0<z from hz).ne'
  rw [(solution_has q z).deriv]
  field_simp [hn]

/-- Fefferman–Graham normalizable coefficient: h=1−q²z²/2+q³z³/3+o(z³). -/
theorem coefficient_three (q : ℝ) :
    Tendsto (fun z : ℝ => (solution q z-1+q^2*z^2/2)/z^3) (𝓝[>] 0) (𝓝 (q^3/3)) := by
  let F := fun z : ℝ => solution q z-1+q^2*z^2/2
  let F' := fun z : ℝ => -q^2*z*Scalar.profile q z+q^2*z
  have hF (z : ℝ) : HasDerivAt F (F' z) z := by
    apply (((solution_has q z).sub_const 1).fun_add ((((hasDerivAt_id' z).fun_pow 2).const_mul (q^2)).div_const 2)).congr_deriv
    dsimp [F']; ring
  apply HasDerivAt.lhopital_zero_right_on_Ico (b:=1) (by norm_num) (fun z _=>hF z)
    (g':=fun z=>3*z^2) (fun z _=>by simpa using (hasDerivAt_id' z).fun_pow 3)
  · exact (continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt).continuousOn
  · fun_prop
  · intro z hz; positivity [hz.1]
  · simp [F,regular_boundary]
  · norm_num
  · have h := (profile_slope q).const_mul (-q^2/3)
    rw [show q^3/3=(-q^2/3)*(-q) by ring]
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn := (show 0<z from hz).ne'
    dsimp [F']; field_simp [hn]; ring

/-- Conserved Wronskian of two solutions divided by the radial weight z². -/
def wr (u v : ℝ→ℝ) (z : ℝ) :=
  (deriv u z*v z-u z*deriv v z)/z^2

lemma wr_conserved {q : ℝ} {u v : ℝ→ℝ}
    (hu : ∀ z, 0<z → DifferentiableAt ℝ u z) (hdu : ∀ z, 0<z → DifferentiableAt ℝ (deriv u) z)
    (hv : ∀ z, 0<z → DifferentiableAt ℝ v z) (hdv : ∀ z, 0<z → DifferentiableAt ℝ (deriv v) z)
    (heu : ∀ z, 0<z → radialTT q u z=0) (hev : ∀ z, 0<z → radialTT q v z=0) {z : ℝ} (hz : 0<z) :
    wr u v z=wr u v 1 := by
  have hf (t : ℝ) (ht : 0<t) : HasDerivAt (wr u v) 0 t := by
    apply ((((hdu t ht).hasDerivAt.fun_mul (hv t ht).hasDerivAt).fun_sub
      ((hu t ht).hasDerivAt.fun_mul (hdv t ht).hasDerivAt)).fun_div ((hasDerivAt_id' t).fun_pow 2)
      (by simpa using (sq_pos_of_pos ht).ne')).congr_deriv
    have U := heu t ht
    have V := hev t ht
    unfold radialTT at U V
    field_simp [ht.ne'] at U V ⊢
    linear_combination (t*v t) * U - (t*u t) * V
  exact (isOpen_Ioi (a:=(0:ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).deriv) hz (by norm_num : (1:ℝ)∈Ioi 0)

lemma profiles_inverse (q z : ℝ) : Scalar.profile q z*Scalar.profile (-q) z=1 := by
  unfold Scalar.profile; rw [← Real.exp_add]; convert Real.exp_zero using 2; ring

lemma eigen_wr (q z : ℝ) :
    deriv (solution q) z*solution (-q) z - deriv (solution (-q)) z*solution q z = 2*q^3*z^2 := by
  rw [(solution_has q z).deriv,(solution_has (-q) z).deriv]
  calc
    _ = 2*q^3*z^2*(Scalar.profile q z*Scalar.profile (-q) z) := by unfold solution; ring
    _ = _ := by rw [profiles_inverse,mul_one]

lemma radial_basis {q : ℝ} {u : ℝ→ℝ}
    (hu : ∀ z, 0<z → DifferentiableAt ℝ u z) (hd : ∀ z, 0<z → DifferentiableAt ℝ (deriv u) z)
    (he : ∀ z, 0<z → radialTT q u z=0) {z : ℝ} (hz : 0<z) :
    wr u (solution (-q)) 1*solution q z-wr u (solution q) 1*solution (-q) z=2*q^3*u z := by
  have W (a : ℝ) (ha : a^2=q^2) : wr u (solution a) z=wr u (solution a) 1 := by
    apply wr_conserved hu hd (fun t _ => (solution_has a t).differentiableAt)
      (fun t _ => (solution_second a t).differentiableAt) he _ hz
    intro t ht; have h := solution_ode a ht
    simpa only [radialTT,ha] using h
  rw [← W (-q) (by ring),← W q rfl]
  calc
    _ = u z*(deriv (solution q) z*solution (-q) z-deriv (solution (-q)) z*solution q z)/z^2 := by
      unfold wr; ring
    _ = _ := by rw [eigen_wr]; field_simp [hz.ne']

/-- IR decay of the metric perturbation itself (no ad hoc decay for its
    derivative) eliminates the independent growing mode. Source continuity
    at z=0 fixes the unique remaining coefficient. -/
theorem regular_unique {q : ℝ} (hq : 0<q) {u : ℝ→ℝ}
    (hu : ∀ z, 0<z → DifferentiableAt ℝ u z) (hd : ∀ z, 0<z → DifferentiableAt ℝ (deriv u) z)
    (hEin : ∀ z, 0<z → HasDerivAt (fun e => einstein (eval (perturbed (plane q u hu hd) e) z 0) 1 1) 0 0)
    (h0 : ContinuousWithinAt u (Ici 0) 0) (hir : Tendsto u atTop (𝓝 0)) :
    ∀ z, 0≤z → u z=u 0*solution q z := by
  have he (z : ℝ) (hz : 0<z) : radialTT q u z=0 := by
    have h := (hEin z hz).unique (plane_Einstein q u hu hd hz 0)
    simp only [mul_zero,Real.cos_zero,mul_one] at h
    linarith
  let A := wr u (solution (-q)) 1
  let B := wr u (solution q) 1
  have idp (z : ℝ) (hz : 0<z) : A*solution q z-B*solution (-q) z=2*q^3*u z :=
    radial_basis hu hd he hz
  let test := fun z : ℝ => Scalar.profile q z/z
  have ht : Tendsto test atTop (𝓝 0) := by
    simpa [test,div_eq_mul_inv] using (Scalar.profile_decay hq).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have hc (z : ℝ) (hz : 0<z) : solution (-q) z*test z = z⁻¹-q := by
    calc
      _ = (1-q*z)/z*(Scalar.profile q z*Scalar.profile (-q) z) := by unfold solution test; ring
      _ = _ := by rw [profiles_inverse]; field_simp [hz.ne']
  have hv : Tendsto (fun z : ℝ => (A*solution q z)*test z-B*(z⁻¹-q)) atTop (𝓝 (B*q)) := by
    convert (((solution_decay hq).const_mul A).mul ht).sub
      (((tendsto_inv_atTop_zero (𝕜:=ℝ)).sub_const q).const_mul B) using 1
    ring
  have hw : Tendsto (fun z : ℝ => (A*solution q z)*test z-B*(z⁻¹-q)) atTop (𝓝 0) := by
    have H := (hir.const_mul (2*q^3)).mul ht
    have H' : Tendsto (fun z => 2*q^3*u z*test z) atTop (𝓝 0) := by simpa using H
    apply H'.congr'
    filter_upwards [Ioi_mem_atTop 0] with z (hz : 0<z)
    rw [← idp z hz,← hc z hz]; ring
  have hB : B=0 := (mul_eq_zero.mp (tendsto_nhds_unique hv hw)).resolve_right hq.ne'
  have eqpos (z : ℝ) (hz : 0<z) : u z=(A/(2*q^3))*solution q z := by
    have h := idp z hz
    rw [hB,zero_mul,sub_zero] at h
    field_simp [hq.ne']; linarith
  have eaz : u 0=A/(2*q^3) := by
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := h0.mono Ioi_subset_Ici_self
    have hsol : Tendsto (solution q) (𝓝[>] 0) (𝓝 1) := by
      simpa only [regular_boundary] using ((solution_has q 0).continuousAt.continuousWithinAt (s:=Ioi 0)).tendsto
    apply tendsto_nhds_unique hu0
    have HA := hsol.const_mul (A/(2*q^3))
    simp only [mul_one] at HA
    apply HA.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (eqpos z hz).symm
  intro z hz
  rcases hz.eq_or_lt with rfl|hz
  · simp [regular_boundary]
  · rw [eqpos _ hz,eaz]

end AdS4CFT3.Graviton
