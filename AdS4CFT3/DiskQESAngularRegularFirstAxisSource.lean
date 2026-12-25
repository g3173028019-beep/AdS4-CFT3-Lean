import AdS4CFT3.DiskQESAngularActualAxisExterior

/-!
# Exact regular-branch n source and its finite axial prefactor

On the regular branch c U_n the first harmonic cubic flux has
B_n³/(1−t²), whereas its radial derivative and angular divergence
have B_n³/(1−t²)². The remaining coefficient is a genuine
rational function regular at the physical axis t=1. This is
sufficient to control the singular n companion when n≥2.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic Renyi.Disk AnnularRT

def axisGap (t : ℝ) := 1-t^2
def axisFirstRPoly (n t : ℝ) := 3*(n+t)^2*t^2+(1+n*t)^2
def axisFirstAPoly (n t : ℝ) := (n+t)^2*t^2+3*(1+n*t)^2
def axisFirstR (n t : ℝ) := (n+t)/t*axisFirstRPoly n t
def axisFirstA (n t : ℝ) := (1+n*t)/t^2*axisFirstAPoly n t
def axisFirstRJet (n t : ℝ) :=
  -n/t^2*axisFirstRPoly n t+(n+t)/t*
    (6*(n+t)*t^2+6*(n+t)^2*t+2*n*(1+n*t))
def axisFirstSourceFactor (n t : ℝ) :=
  axisGap t*axisFirstRJet n t+(2*t-3*n)*axisFirstR n t+n*axisFirstA n t

theorem regular_first_radial_flux (n c : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radOne n (fun x=>c*U n x) (fun x=>c*vel n x) t=
      (c^3*n^3/8)*axisFirstR n t*(B n t)^3/axisGap t := by
  unfold radOne modeRadialEnergy modeAngularEnergy radialWeight ang vel U axisFirstR axisFirstRPoly axisGap
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem regular_first_angular_flux (n c : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    angOne n (fun x=>c*U n x) (fun x=>c*vel n x) t=
      (c^3*n^3/8)*axisFirstA n t*(B n t)^3/(axisGap t)^2 := by
  unfold angOne modeRadialEnergy modeAngularEnergy angularWeight ang vel U axisFirstA axisFirstAPoly axisGap
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem axis_first_R_d (n : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (axisFirstR n) (axisFirstRJet n t) t := by
  have D:=hasDerivAt_id' t
  have P := ((((D.const_add n).fun_pow 2).fun_mul (D.fun_pow 2)).const_mul 3).fun_add
    (((D.const_mul n).const_add 1).fun_pow 2)
  unfold axisFirstR axisFirstRJet axisFirstRPoly
  convert ((D.const_add n).fun_div D T.1.ne').fun_mul P using 1
  · funext x;ring
  · field_simp [T.1.ne'] <;>ring

theorem axis_gap_d (t : ℝ):HasDerivAt axisGap (-2*t) t := by
  unfold axisGap;apply (((hasDerivAt_id' t).fun_pow 2).const_sub 1).congr_deriv
  ring

theorem regular_first_source_exact (n c : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    sourceOne n (fun x=>c*U n x) (fun x=>c*vel n x) t=
      (c^3*n^3/8)*axisFirstSourceFactor n t*(B n t)^3/(axisGap t)^2 := by
  have D := (((axis_first_R_d n T).fun_mul ((BD n T.1.le T.2).fun_pow 3)).const_mul (c^3*n^3/8)).fun_div
    (axis_gap_d t) (gap T.1.le T.2).ne'
  have E : deriv (radOne n (fun x=>c*U n x) (fun x=>c*vel n x)) t =
      deriv (fun x=>(c^3*n^3/8)*(axisFirstR n x*(B n x)^3)/axisGap x) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    rw [regular_first_radial_flux n c X];ring
  unfold sourceOne
  rw [E,D.deriv,regular_first_angular_flux n c T]
  unfold axisFirstSourceFactor axisGap
  field_simp [(gap T.1.le T.2).ne'] <;>ring

theorem axis_first_factor_continuous (n : ℝ):ContinuousAt (axisFirstSourceFactor n) 1 := by
  unfold axisFirstSourceFactor axisGap axisFirstRJet axisFirstR axisFirstA axisFirstRPoly axisFirstAPoly
  fun_prop (disch:=norm_num)

theorem actual_axis_first_source (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j):
    ∀ᶠ t in 𝓝[<] (1:ℝ),
      sourceOne n (response n j) (responseSlope n j) t=
        (exteriorAmplitude n j^3*n^3/8)*axisFirstSourceFactor n t*(B n t)^3/(axisGap t)^2 := by
  obtain ⟨a,A,H⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (actual_axis_exterior n S)
  filter_upwards [Ioo_mem_nhdsLT (show max 0 a<1 from max_lt zero_lt_one A)] with t T
  have V:t∈Ioo (0:ℝ) 1:=⟨(le_max_left _ _).trans_lt T.1,T.2⟩
  have W:t∈Ioo a 1:=⟨(le_max_right _ _).trans_lt T.1,T.2⟩
  have E:deriv (radOne n (response n j) (responseSlope n j)) t=
      deriv (radOne n (fun x=>exteriorAmplitude n j*U n x) (fun x=>exteriorAmplitude n j*vel n x)) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds W.1 W.2] with x X
    obtain ⟨A,B⟩:=H X
    unfold radOne modeRadialEnergy modeAngularEnergy;rw [A,B]
  have F:angOne n (response n j) (responseSlope n j) t=
      angOne n (fun x=>exteriorAmplitude n j*U n x) (fun x=>exteriorAmplitude n j*vel n x) t:=by
    obtain ⟨A,B⟩:=H W
    unfold angOne modeRadialEnergy modeAngularEnergy;rw [A,B]
  unfold sourceOne;rw [E,F]
  exact regular_first_source_exact n (exteriorAmplitude n j) V

#print axioms actual_axis_first_source
end AdS4CFT3.DiskQES.Angular
