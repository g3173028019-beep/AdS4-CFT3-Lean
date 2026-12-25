import AdS4CFT3.WilsonAiryContour
import AdS4CFT3.WilsonMatching
/-! # Grand-canonical Wilson insertion and the canonical contour transform
The cubic grand potential and exponential winding insertion are standard
perturbative localization inputs, *not* the result of summing an unspecified
N-particle ensemble. We evaluate their inverse Laplace integrals on an
actual complex vertical contour. Canonical subleading terms can therefore
come from the ensemble change even when the grand-canonical Wilson factor
has no algebraic corrections. See Gautason–van Muiden, arXiv:2505.21633;
Beccaria–Kurlyand–Tseytlin–van Muiden, arXiv:2609.14497. -/
noncomputable section
namespace AdS4CFT3.Wilson
open Complex Filter MeasureTheory Set
open scoped Topology
def cubicGrand (c A B:ℝ)(μ:ℂ):ℂ:=Complex.exp ((μ/c)^3/3+B*μ+A)
def grandInsertion (p d:ℝ)(μ:ℂ):ℂ:=p*Complex.exp (d*μ)
def canonical (c n:ℝ)(Z:ℂ→ℂ):ℝ:=(∫t:ℝ,(Z (vert c t)*Complex.exp (-(n:ℂ)*vert c t)).re)/(2*Real.pi)
private theorem scale_vert (c t:ℝ)(hc:c≠0):
    vert c t / c=vert 1 (c⁻¹*t) := by
  unfold vert;push_cast;field_simp [hc] <;> ring
private theorem grand_wave (c A B n p d t:ℝ)(hc:c≠0):
    ((cubicGrand c A B (vert c t)*grandInsertion p d (vert c t))*
        Complex.exp (-(n:ℂ)*vert c t)).re =
      p*Real.exp A*(awave (c*(n-(B+d))) (vert 1 (c⁻¹*t))).re := by
  have hc':(c:ℂ)≠0:=by exact_mod_cast hc
  let μ:=vert c t
  have h:μ=(c:ℂ)*vert 1 (c⁻¹*t):=by rw [←scale_vert c t hc];dsimp [μ];field_simp
  have H: (cubicGrand c A B μ*grandInsertion p d μ)*Complex.exp (-(n:ℂ)*μ)=
      (p:ℂ)*Complex.exp (A:ℂ)*awave (c*(n-(B+d))) (vert 1 (c⁻¹*t)):=by
    unfold cubicGrand grandInsertion awave
    rw [show Complex.exp ((μ / ↑c) ^ 3 / 3 + ↑B * μ + ↑A) * (↑p * Complex.exp (↑d * μ)) *
            Complex.exp (-↑n * μ)=
          (p:ℂ)*(Complex.exp ((μ / ↑c) ^ 3 / 3 + ↑B * μ + ↑A) * Complex.exp (↑d * μ) *
            Complex.exp (-↑n * μ)) by ring,←Complex.exp_add,←Complex.exp_add,mul_assoc,←Complex.exp_add]
    congr 2
    rw [h];push_cast;field_simp [hc'] <;> ring
  have H':=congrArg Complex.re H
  simpa only [μ,←Complex.ofReal_exp,←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using H'
/-- The normalized inverse Laplace integral of the inserted grand potential
is an *Airy function with a shifted argument*, with the Jacobian retained. -/
theorem canonical_insert {c:ℝ}(hc:0<c)(A B n p d:ℝ)(hn:B+d<n):
    canonical c n (fun μ=>cubicGrand c A B μ*grandInsertion p d μ)=
      c*p*Real.exp A*airy (c*(n-(B+d))) := by
  unfold canonical;simp_rw [grand_wave c A B n p d _ hc.ne',integral_const_mul]
  have hsc:=Measure.integral_comp_mul_left (fun t:ℝ=>(awave (c*(n-(B+d))) (vert 1 t)).re) c⁻¹
  simp only [abs_of_pos hc,inv_inv,smul_eq_mul] at hsc
  rw [hsc,airy_fixed_contour (mul_pos hc (sub_pos.mpr hn))];unfold airyLine;ring
theorem canonical_empty {c:ℝ}(hc:0<c)(A B n:ℝ)(hn:B<n):
    canonical c n (cubicGrand c A B) =c*Real.exp A*airy (c*(n-B)) := by
  simpa [grandInsertion] using canonical_insert hc A B n 1 0 (by simpa)
theorem canonical_wilson {k:ℝ}(hk:2<k)(A n:ℝ)(hn:baseShift k+windingShift k<n):
    canonical (airyScale k) n (fun μ=>cubicGrand (airyScale k) A (baseShift k) μ*
        grandInsertion (loopFactor k) (windingShift k) μ) /
      canonical (airyScale k) n (cubicGrand (airyScale k) A (baseShift k))=pertWilson k n := by
  have hk0:0<k:=by linarith
  have hd:0<windingShift k:=by unfold windingShift;positivity
  have hs:0<airyScale k:=Real.rpow_pos_of_pos (by positivity) _
  rw [canonical_insert hs _ _ _ _ _ hn,canonical_empty hs _ _ _ (by linarith),pertWilson]
  by_cases hz:airy (airyScale k*(n-baseShift k))=0
  · rw [hz];simp
  · field_simp [hs.ne',(Real.exp_pos A).ne',hz] <;> ring
#print axioms canonical_insert
#print axioms canonical_wilson
end AdS4CFT3.Wilson
