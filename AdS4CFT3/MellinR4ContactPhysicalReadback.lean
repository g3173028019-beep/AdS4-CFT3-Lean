import AdS4CFT3.MellinR4SixSuperblockMatrix
import AdS4CFT3.MellinProtectedWickHead
/-!
# Direct six-channel comparison on the physical twist-two pole

This combines the actual ancillary polynomial, unreplaced vertical
Gamma integrals in each physical harmonic, the known block heads and
the scalar-long/short multiplet matrix. The output is coefficientwise
at arbitrary nonnegative order in 1−V. At p=2 it applies only to
U log U; a simple-residue assertion for that case would be false.
-/
namespace AdS4CFT3.MellinR4ContactPhysicalReadback
open Real MeasureTheory Filter
open scoped Topology
open MellinR4SixActualHarmonics (Rep kernel raw charge weight continuous_original)
open MellinR4HarmonicMomentTransform (Spin trace eval coefficients degree den)
open MellinR4SixSuperblockMatrix (five content super radius long)
open MellinProtectedR4SemishortAmputation (head wave)
open MellinProtectedScalarBarnesMoments (y shifted)
noncomputable section

theorem scale {p:ℝ} (hp:2<p):
    (MellinProtectedMixedPrimaryResidues.radiusB p:ℂ)*Complex.Gamma ((p:ℂ)/2-1)=radius p:=by
  have h:0<p/2-1:=by linarith
  have E:=Gamma_add_one h.ne'
  rw [show p/2-1+1=p/2 by ring] at E
  have H:(Gamma (p/2-1):ℂ)≠0:=by exact_mod_cast (Gamma_pos_of_pos h).ne'
  have P:(p:ℂ)-2≠0:=by exact_mod_cast (sub_pos.mpr hp).ne'
  rw [show (p:ℂ)/2-1=((p/2-1:ℝ):ℂ) by push_cast;rfl,Complex.Gamma_ofReal]
  unfold MellinProtectedMixedPrimaryResidues.radiusB radius
  rw [E];push_cast
  rw [show (p:ℂ)/2-1=((p:ℂ)-2)/2 by ring]
  field_simp [P,H] <;> ring

theorem pole (c:Rep) {p:ℝ} (hp:2<p) (ξ:ℝ):
    Tendsto (fun z:ℂ=>z*kernel c p (y ξ) z) (𝓝[≠] 0)
      (𝓝 (radius p*charge c p*weight c (y ξ))):=by
  have P:0<((p:ℂ)/2-1).re:=by simp;linarith
  have G:=((tendsto_const_nhds (x:=(MellinProtectedMixedPrimaryResidues.radiusB p:ℂ))).mul
    ((MellinProtectedDbarPrimaryPole.gpos P).continuousWithinAt (s:={0}ᶜ)).tendsto).mul
    Complex.tendsto_self_mul_Gamma_nhds_zero
  have R:=((continuous_original c p (((p:ℂ)+2)/2-2*y ξ)).continuousAt (x:=0)).continuousWithinAt (s:={0}ᶜ)
  have E:=G.mul R.tendsto
  simp only [add_zero,mul_one,mul_zero,sub_zero] at E
  rw [scale hp,MellinR4SixActualHarmonics.all_originals c
    (by exact_mod_cast (show p+3≠0 by linarith)) (by exact_mod_cast (show p+5≠0 by linarith)),←mul_assoc] at E
  convert E using 1
  funext z;unfold kernel;ring

def angular (c:Rep) (n:ℕ):ℂ:=(∫ξ,weight c (y ξ)*shifted n ξ)/(n.factorial:ℂ)
def normalizedWave (j:Spin) (n:ℕ):ℂ:=((wave (degree j) n/den j:ℝ):ℂ)

theorem all_barnes (c:Rep) (n:ℕ):
    angular c n=five (fun j=>(content c j:ℂ)*normalizedWave j n):=by
  let term (j:Spin) (ξ:ℝ):ℂ:=(content c j:ℂ)*trace (coefficients j) n ξ
  have I (j:Spin):Integrable (term j):=
    (MellinR4HarmonicMomentTransform.exact_integral _ _).1.const_mul _
  have E (ξ:ℝ):weight c (y ξ)*shifted n ξ=five (fun j=>term j ξ):=by
    rw [MellinR4SixSuperblockMatrix.original_weight]
    unfold five term trace;ring
  have V (j:Spin):(∫ξ,term j ξ)=(content c j:ℂ)*((n.factorial:ℂ)*normalizedWave j n):=by
    unfold term;rw [integral_const_mul,MellinR4HarmonicMomentTransform.projected];rfl
  unfold angular
  simp_rw [E,five]
  rw [integral_add ((((I .scalar).add (I .vector)).add (I .tensor)).add (I .three)) (I .four),
    integral_add (((I .scalar).add (I .vector)).add (I .tensor)) (I .three),
    integral_add ((I .scalar).add (I .vector)) (I .tensor),integral_add (I .scalar) (I .vector)]
  simp_rw [V]
  have F:(n.factorial:ℂ)≠0:=by exact_mod_cast n.factorial_ne_zero
  field_simp [F] <;> ring

def full (c:Rep) (u t l:ℂ) (n:ℕ):ℂ:=five (fun j=>
  (head (degree j):ℂ)*super c j u t l*(wave (degree j) n:ℂ))

theorem five_scale (A:ℂ) (f:Spin→ℂ):A*five f=five (fun j=>A*f j):=by
  unfold five;ring

theorem before_collision (c:Rep) {p:ℝ} (hp:2<p) (n:ℕ):
    radius p*charge c p*angular c n=
      full c (MellinR4SixSuperblockMatrix.u p) (MellinR4SixSuperblockMatrix.t p) (long p) n:=by
  rw [all_barnes,five_scale]
  unfold full;congr 1;funext j
  rw [←MellinR4SixSuperblockMatrix.mixed hp c j]
  unfold normalizedWave;push_cast;ring

theorem repeated (c:Rep) (n:ℕ):-(1120:ℂ)*charge c 2*angular c n=full c 0 0 (-98304) n:=by
  rw [all_barnes,five_scale]
  unfold full;congr 1;funext j
  rw [←MellinR4SixSuperblockMatrix.stress_log c j]
  unfold normalizedWave;push_cast;ring

/-- At order zero the *true* singlet integral is twelve in the
dimensionless tensor convention. Its minus gives −6144 in U log U
before dividing by b0 or by the free long scalar norm. -/
theorem measured_singlet:angular .singlet 0=12 ∧
    -(1120:ℂ)*charge .singlet 2*angular .singlet 0= -6144:=by
  have H:=all_barnes Rep.singlet 0
  norm_num [five,content,normalizedWave,degree,den,wave,MellinProtectedR4SemishortAmputation.hyper] at H
  rw [H];norm_num [charge]

/-- Distinct-charge simple poles and identical-charge log poles obey
a residue relation in the *explicit bulk function*. It assumes no
continuous physical spectrum of external CFT charges. -/
theorem relative_residue :
    Tendsto (fun p:ℝ=>((p:ℂ)-2)*long p) (𝓝[>] 2) (𝓝 (196608:ℂ)):=by
  have E:(fun p:ℝ=>((p:ℂ)-2)*long p)=ᶠ[𝓝[>] 2]
      (fun p:ℝ=>(65536/35)*((p:ℂ)^2-1)*(p+3)*(p+5)):=by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have H:(p:ℂ)-2≠0:=by exact_mod_cast (sub_pos.mpr (show 2<p from hp)).ne'
    unfold long;field_simp [H]
  apply Tendsto.congr' E.symm
  have C:Continuous (fun p:ℝ=>(65536/35)*((p:ℂ)^2-1)*(p+3)*(p+5)):=by fun_prop
  convert C.continuousAt.continuousWithinAt.tendsto using 1 <;> norm_num

#print axioms pole
#print axioms before_collision
#print axioms repeated
end
end AdS4CFT3.MellinR4ContactPhysicalReadback
