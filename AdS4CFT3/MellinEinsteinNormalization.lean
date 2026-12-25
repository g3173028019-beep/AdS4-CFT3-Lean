import AdS4CFT3.MellinEinsteinGFFT
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
/-! # The normalization corrections in the c_T⁻² pole matching
The ordinary conformal block and the nonconstant long superblock
coefficient contribute respectively A₂ℓ and −7/12. Both come from actual
directional derivatives with dimension and spin varied separately. -/
namespace AdS4CFT3.MellinEinsteinNormalization
open Real Finset Filter Set
open scoped Topology
noncomputable section
def alt (j:ℕ):ℚ:=∑r∈range j,(1/(2*(r:ℚ)+1)-1/(2*r+2))
/-- Log ratio of Γ(ℓ+1/2)/(4^Δ√πΓ(ℓ+1)) along (Δ−s,ℓ+s),
up to an additive constant independent of s. -/
def lnOrd (j:ℕ)(s:ℝ):=s*log 4+log (Gamma ((j:ℝ)+1/2+s))-log (Gamma ((j:ℝ)+1+s))
theorem zero:HasDerivAt (lnOrd 0) 0 0:=by
  have h:0<sqrt π:=sqrt_pos.mpr pi_pos
  have a:HasDerivAt (fun s:ℝ=>log (Gamma (1/2+s))) ((-sqrt π*(eulerMascheroniConstant+2*log 2))/sqrt π) 0:=by
    apply HasDerivAt.comp_const_add (f:=fun s:ℝ=>log (Gamma s)) (1/2:ℝ) (0:ℝ)
    simpa only [add_zero,Gamma_one_half_eq] using (Real.hasDerivAt_Gamma_one_half.log (by rw [Gamma_one_half_eq];exact h.ne'))
  have b:HasDerivAt (fun s:ℝ=>log (Gamma (1+s))) (-eulerMascheroniConstant) 0:=by
    apply HasDerivAt.comp_const_add (f:=fun s:ℝ=>log (Gamma s)) (1:ℝ) (0:ℝ)
    simpa only [add_zero,Gamma_one,div_one] using (Real.hasDerivAt_Gamma_one.log (by simp))
  have l:log 4=2*log 2:=by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  convert! (((hasDerivAt_id (0:ℝ)).mul_const (log 4)).add a).sub b using 1
  · funext s;simp [lnOrd]
  · rw [l];field_simp [h.ne'] <;>ring
theorem next (j:ℕ):lnOrd (j+1)=ᶠ[𝓝 0] fun s=>lnOrd j s+log ((j:ℝ)+1/2+s)-log ((j:ℝ)+1+s):=by
  filter_upwards [lt_mem_nhds (show (-1/2:ℝ)<0 by norm_num)] with s hs
  have j0:0≤(j:ℝ):=Nat.cast_nonneg j
  have a:0<(j:ℝ)+1/2+s:=by linarith
  have b:0<(j:ℝ)+1+s:=by linarith
  unfold lnOrd;push_cast
  rw [show (j:ℝ)+1+1/2+s=(j+1/2+s)+1 by ring,show (j:ℝ)+1+1+s=(j+1+s)+1 by ring,
    Gamma_add_one a.ne',Gamma_add_one b.ne',log_mul a.ne' (Gamma_pos_of_pos a).ne',log_mul b.ne' (Gamma_pos_of_pos b).ne'];ring
theorem ord (j:ℕ):HasDerivAt (lnOrd j) (2*(alt j:ℝ)) 0:=by
  induction j with
  | zero=>simpa [alt] using zero
  | succ j ih=>
    have p:0<(j:ℝ)+1/2:=by positivity
    have a:=((hasDerivAt_id (0:ℝ)).const_add ((j:ℝ)+1/2)).log (by simpa using p.ne')
    have b:=((hasDerivAt_id (0:ℝ)).const_add ((j:ℝ)+1)).log (by simp;positivity)
    apply HasDerivAt.congr_of_eventuallyEq _ (next j)
    convert! (ih.add a).sub b using 1
    unfold alt;rw [sum_range_succ];push_cast;simp only [id_eq,add_zero];field_simp <;>ring
def f (d l:ℝ):=128*((d-l+1)*(d-l-1))/((3:ℝ)*(d-l+2)*(d-l))*
  ((d+l)*(d+l+2)/((d+l+1)*(d+l+3)))
def sf (j:ℕ)(s:ℝ):=f (j+2-s) (j+s)
def t (s:ℝ):=(3-2*s)*(1-2*s)/((4-2*s)*(2-2*s))
theorem true_sf (j:ℕ):HasDerivAt (sf j) (2*(-7/12)*(sf j 0)) 0:=by
  let k:ℝ:=128/3*((2*(j:ℝ)+2)*(2*j+4)/((2*j+3)*(2*j+5)))
  have e:sf j=fun s=>k*t s:=by
    funext s;unfold k t sf f
    rw [show (j:ℝ)+2-s-(j+s)=2-2*s by ring,show (j:ℝ)+2-s+(j+s)=2*j+2 by ring]
    rw [show 2-2*s+1=3-2*s by ring,show 2-2*s-1=1-2*s by ring,show 2-2*s+2=4-2*s by ring,
        show 2*(j:ℝ)+2+2=2*j+4 by ring,show 2*(j:ℝ)+2+1=2*j+3 by ring,show 2*(j:ℝ)+2+3=2*j+5 by ring]
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  have lin (x:ℝ):HasDerivAt (fun s:ℝ=>x-2*s) (-2) 0:=by simpa using ((hasDerivAt_id (0:ℝ)).const_mul 2).const_sub x
  have d:=((lin 3).mul (lin 1)).div ((lin 4).mul (lin 2)) (by norm_num)
  rw [e];convert! d.const_mul k using 1 <;>norm_num [t] <;>ring
#print axioms ord
#print axioms true_sf
end
end AdS4CFT3.MellinEinsteinNormalization
