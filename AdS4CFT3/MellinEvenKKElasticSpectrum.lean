import AdS4CFT3.MellinEvenKKLowCoefficients
import AdS4CFT3.MellinEvenKKElasticRecursion
import AdS4CFT3.MellinEinsteinGFFT
/-! # Normalized elastic low-spin D⁶R⁴ data through twist eight

ACR 2107.10274 (2.14) supplies the GFFT normalization. At a degenerate
twist this is the OPE-squared-weighted *mean*, not each individual
eigenvalue of the perturbative dilatation matrix. Coefficients have the
same common 6^(2/3)/(π^(10/3) k^(4/3)) removed as the elastic Mellin input. -/
namespace AdS4CFT3.MellinEvenKKElasticSpectrum
open Finset Real MellinEvenKKDescendantKinematics MellinEvenKKElasticRecursion
open MellinEvenKKOPE MellinEvenKKLowCoefficients MellinTwistFourOPE
noncomputable section
theorem cert (m i:ℕ)(hm:m<4)(hi:i<2):check m i:=by
  interval_cases m <;> interval_cases i
  · exact row00
  · exact row01
  · exact row10
  · exact row11
  · exact row20
  · exact row21
  · exact row30
  · exact row31
theorem weighted (E:Expansion 0 MellinEvenKKElastic.logAt)(hw:E.w=phys)(m i:ℕ)(hm:m<4)(hi:i<2):
    E.a m i=(data m i:ℂ):=by
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih=>
    have R:=phys_row E hw m i
    have Q:=cert m i hm hi;unfold check at Q
    have Q':=(congrArg (fun v:ℚ=>(v:ℂ)) Q);push_cast at Q'
    have H: (∑t∈range m,(E.a t 0*(sub t m 0 (2*i):ℂ)+E.a t 1*(sub t m 2 (2*i):ℂ)))=
        ∑t∈range m,((data t 0:ℂ)*(sub t m 0 (2*i):ℂ)+(data t 1:ℂ)*(sub t m 2 (2*i):ℂ)):=by
      apply sum_congr rfl;intro t ht;have ht':t<m:=mem_range.mp ht
      rw [ih t ht' 0 (by omega) (by omega),ih t ht' 1 (by omega) (by omega)]
    rw [H] at R;exact mul_left_cancel₀ (lead_ne m (2*i)) (add_right_cancel (R.symm.trans Q'))
def free (m j:ℕ):ℚ:=(2*(j:ℚ)+1)*hf m*(j+m).factorial*(j+2*m+4).factorial/
  (8*hf (j+2*m+4)*hf (j+m+1)*m.factorial)
theorem gfft (m j:ℕ):MellinEinsteinGFFT.norm (2*m+2) j=(free m j:ℝ):=by
  unfold MellinEinsteinGFFT.norm free
  rw [show 2*(m:ℝ)+2+(j:ℝ)+3=((j+2*m+4:ℕ):ℝ)+1 by push_cast;ring,
    show 2*(m:ℝ)+2+(j:ℝ)+5/2=((j+2*m+4:ℕ):ℝ)+1/2 by push_cast;ring,
    show (2*(m:ℝ)+2-1)/2=(m:ℝ)+1/2 by ring,show (2*(m:ℝ)+2)/2=(m:ℝ)+1 by ring,
    show (j:ℝ)+((m:ℝ)+1)=((j+m:ℕ):ℝ)+1 by push_cast;ring,
    show (j:ℝ)+(2*(m:ℝ)+2+1)/2=((j+m+1:ℕ):ℝ)+1/2 by push_cast;ring,
    Gamma_nat_eq_factorial (j+2*m+4),Gamma_nat_eq_factorial m,Gamma_nat_eq_factorial (j+m),
    halfG m,halfG (j+2*m+4),halfG (j+m+1)]
  push_cast;field_simp [(MellinProtectedTower.hf_pos (j+2*m+4)).ne',
    (MellinProtectedTower.hf_pos (j+m+1)).ne',(sqrt_pos.mpr pi_pos).ne'] <;>ring
def mean (E:Expansion 0 MellinEvenKKElastic.logAt)(m i:ℕ):ℂ:=
  E.a m i/(MellinEinsteinGFFT.norm (2*m+2) ((2*i:ℕ):ℝ):ℂ)
theorem normalized (E:Expansion 0 MellinEvenKKElastic.logAt)(hw:E.w=phys)(m i:ℕ)(hm:m<4)(hi:i<2):
    mean E m i=((data m i/free m (2*i):ℚ):ℂ):=by
  unfold mean;rw [weighted E hw m i hm hi,gfft];push_cast;rfl
theorem twist_six_eight (E:Expansion 0 MellinEvenKKElastic.logAt)(hw:E.w=phys):
    mean E 2 0= -46873559040 ∧ mean E 2 1=196312596480 ∧
    mean E 3 0= -1204854210560 ∧ mean E 3 1=2810369802240:=by
  rw [normalized E hw 2 0 (by decide) (by decide),normalized E hw 2 1 (by decide) (by decide),
    normalized E hw 3 0 (by decide) (by decide),normalized E hw 3 1 (by decide) (by decide)]
  exact_mod_cast (by decide +kernel: data 2 0/free 2 0= -46873559040 ∧ data 2 1/free 2 2=196312596480 ∧
    data 3 0/free 3 0= -1204854210560 ∧ data 3 1/free 3 2=2810369802240)
#print axioms twist_six_eight
end
end AdS4CFT3.MellinEvenKKElasticSpectrum
