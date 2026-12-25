import AdS4CFT3.BulkScalarAlternateFaithful
import AdS4CFT3.BulkScalarCoherentFisher

/-!
# The Fisher form at alternate quantization, including singular endpoints

Superposition is proved under the actual ray and disk integrals. For
d<1 the lower endpoint is not continuous, so a continuity-only
argument for Gaussian information geometry would exclude physical
masses. The positive power integrability and uniform common-cutoff
estimates supply the required domination. No renormalized cross term
is postulated as an independent boundary subtraction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket

def polarizedCutoffPair (U V : CauchyData) (L R d a b : ℝ) :=
  (squareEnergy (U.mix V 1 1) L R d a b-squareEnergy U L R d a b-squareEnergy V L R d a b)/2

theorem basis_density (U V : CauchyData) (d H x y : ℝ) (q : Plane) (z : ℝ) :
    squareDensity (U.mix V x y) d H q z=(x^2-x*y)*squareDensity U d H q z+
      x*y*squareDensity (U.mix V 1 1) d H q z+(y^2-x*y)*squareDensity V d H q z := by
  rw [density_polarized U V d H x y,density_polarized U V d H 1 1]; ring

theorem alternate_ray_basis (U V : CauchyData) {d H : ℝ} (D : 1/2<d) (h : 0≤H) (x y : ℝ) (q : Plane) :
    squareRay (U.mix V x y) d H 0 q=(x^2-x*y)*squareRay U d H 0 q+
      x*y*squareRay (U.mix V 1 1) d H 0 q+(y^2-x*y)*squareRay V d H 0 q := by
  unfold squareRay; rw [zero_bottom h]
  simp_rw [basis_density U V d H x y]
  have A:= (alt_integrable U D H q 0 H).const_mul (x^2-x*y)
  have B:= (alt_integrable (U.mix V 1 1) D H q 0 H).const_mul (x*y)
  have C:= (alt_integrable V D H q 0 H).const_mul (y^2-x*y)
  have J:=intervalIntegral.integral_add (A.add B) C
  have K:=intervalIntegral.integral_add A B
  try simp only [Pi.add_apply] at J
  rw [J,K]; simp only [intervalIntegral.integral_const_mul]

theorem alternate_polarization (U V : CauchyData) {d R : ℝ} (D : 1/2<d) (rp : 0<R) (L a b x y : ℝ) :
    squareEnergy (U.mix V x y) L R d a b=x^2*squareEnergy U L R d a b+
      2*x*y*polarizedCutoffPair U V L R d a b+y^2*squareEnergy V L R d a b := by
  let reg:=span a b R
  have comp : IsCompact reg := isCompact_Icc
  have I (W:CauchyData) : IntegrableOn (fun q=>squareRay W d (capHeight a b R q) 0 q) reg :=
    (uncut_ray_continuousOn W D rp.le a b).integrableOn_compact comp
  have A : IntegrableOn (fun q=>(x^2-x*y)*squareRay U d (capHeight a b R q) 0 q) (span a b R) := (I U).const_mul _
  have B : IntegrableOn (fun q=>x*y*squareRay (U.mix V 1 1) d (capHeight a b R q) 0 q) (span a b R) := (I _).const_mul _
  have C : IntegrableOn (fun q=>(y^2-x*y)*squareRay V d (capHeight a b R q) 0 q) (span a b R) := (I V).const_mul _
  have J:=integral_add (A.add B) C
  have K:=integral_add A B
  try simp only [Pi.add_apply] at J
  unfold polarizedCutoffPair squareEnergy
  simp_rw [fun q=>alternate_ray_basis U V D (height_nonnegative a b R q) x y q]
  rw [J,K]; simp only [integral_const_mul]; ring

theorem ordinary_pair_matches (U V : CauchyData) {d : ℝ} (D : 1≤d) (L R a b : ℝ) :
    polarizedCutoffPair U V L R d a b=crossEnergy U V L R d a b := by
  unfold polarizedCutoffPair; rw [energy_polarized U V D]; ring

theorem alternate_pair_schwarz (U V : CauchyData) {d L R : ℝ} (D : 1/2<d) (lp : 0<L) (rp : 0<R) (a b : ℝ) :
    (polarizedCutoffPair U V L R d a b)^2≤squareEnergy U L R d a b*squareEnergy V L R d a b := by
  have H (t:ℝ) : 0≤squareEnergy V L R d a b*(t*t)+2*polarizedCutoffPair U V L R d a b*t+squareEnergy U L R d a b := by
    have J:=alternate_nonnegative (U.mix V 1 t) D lp rp a b
    rw [alternate_polarization U V D rp] at J; linarith only [J]
  have T:=discrim_le_zero H; unfold discrim at T; nlinarith only [T]

theorem alternate_fisher (U V : CauchyData) {d L R a b : ℝ} (D : 1/2<d) (lp : 0<L) (rp : 0<R)
    {S : ℝ→ℝ→ℝ} (F : ∀x y,ImprovedWeylCuts (U.mix V x y) L R d a b)
    (readout : ∀x y,Tendsto (F x y).rel (𝓝[>] 0) (𝓝 (S x y))) :
    deriv (fun x=>deriv (S x) 0) 0=2*polarizedCutoffPair U V L R d a b := by
  let c:=polarizedCutoffPair U V L R d a b
  have exact_profile (x y:ℝ) : S x y=x^2*squareEnergy U L R d a b+2*x*y*c+y^2*squareEnergy V L R d a b := by
    rw [tendsto_nhds_unique (readout x y) (improved_ume_limit (F x y) D lp rp),alternate_polarization U V D rp]
  have H (x:ℝ) : deriv (S x) 0=2*x*c := by
    rw [funext (exact_profile x)]
    have Y:=hasDerivAt_id' (0:ℝ)
    have A:=((Y.const_mul (2*x)).mul_const c).const_add (x^2*squareEnergy U L R d a b)
    convert (A.fun_add ((Y.fun_pow 2).mul_const (squareEnergy V L R d a b))).deriv using 1 <;> ring
  simp_rw [H]
  convert (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const c).deriv using 1 <;> ring

#print axioms alternate_polarization
#print axioms alternate_fisher
end AdS4CFT3.ScalarPacket
