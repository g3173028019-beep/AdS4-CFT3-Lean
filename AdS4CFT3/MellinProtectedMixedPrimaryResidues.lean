import AdS4CFT3.MellinProtectedRawHarmonics
import AdS4CFT3.MellinProtectedDbarPrimaryPole
/-!
# Both true twist-two primary poles from the full mixed R⁴ Mellin polynomial

The independently flat-space-fixed normalization B^{R⁴}(p) carries
the factor (p²−1)(p+3)(p+5)/Γ(p/2). Keep the common positive
ABJM units outside, as they do not affect the sign audit. Both
polarizations require a double-to-simple limiting calculation at
p=2; no interpolation in the integer Kaluza–Klein charge is used.
-/
namespace AdS4CFT3.MellinProtectedMixedPrimaryResidues
open Filter
open scoped Topology
open MellinProtectedRawHarmonics (plus two)
noncomputable section

inductive Channel | plus | two deriving DecidableEq

def shape : Channel→ℂ→ℂ
  | .plus,_=>1
  | .two,y=>3*y^2-3*y+2

def angularCharge : Channel→ℝ→ℝ
  | .plus,p=>(256/3)*p*(p^2-1)
  | .two,p=>(512/3)*(p^2-1)*(p+3)

/-- Divide out 2^{1/3}/(3^{2/3}π^{8/3} k^{2/3}) only. -/
def radiusB (p:ℝ):ℝ:=32*(p^2-1)*(p+3)*(p+5)/(3*Real.Gamma (p/2))
def tensor : Channel→ℂ→ℂ→ℂ→ℂ
  | .plus=>plus
  | .two=>two
def kernel (s:Channel) (p:ℝ) (y h:ℂ):ℂ:=(radiusB p:ℂ)*
  Complex.Gamma ((p:ℂ)/2-1+h)*Complex.Gamma h*
    (-tensor s p (2-2*h) (((p:ℂ)+2)/2-2*y))

theorem tensor_cont (s:Channel) (p y:ℂ):Continuous (fun z:ℂ=>tensor s p (2-2*z) ((p+2)/2-2*y)):=by
  have quartic (A B C D E den:ℂ):Continuous (fun z:ℂ=>
      (A*(2-2*z)^4+B*(2-2*z)^3+C*(2-2*z)^2+D*(2-2*z)^1+E*(2-2*z)^0)/den):=by
    fun_prop
  cases s
  · simp only [tensor,MellinProtectedRawHarmonics.plus_exact,MellinProtectedRawHarmonics.plusN]
    exact quartic _ _ _ _ _ _
  · simp only [tensor,MellinProtectedRawHarmonics.two_exact,MellinProtectedRawHarmonics.twoN]
    exact quartic _ _ _ _ _ _

theorem bulk_p_gt_two (s:Channel) {p:ℝ} (hp:2<p) (y:ℂ):
    (radiusB p:ℂ)*Complex.Gamma ((p:ℂ)/2-1)*
      (-tensor s p 2 (((p:ℂ)+2)/2-2*y))=(angularCharge s p:ℂ)*shape s y:=by
  have a:0<p/2-1:=by linarith
  have A:(p:ℂ)+3≠0:=by exact_mod_cast (show p+3≠0 by linarith)
  have B:(p:ℂ)+5≠0:=by exact_mod_cast (show p+5≠0 by linarith)
  have G0:Real.Gamma (p/2-1)≠0:=(Real.Gamma_pos_of_pos a).ne'
  have G:=Real.Gamma_add_one a.ne'
  rw [show p/2-1+1=p/2 by ring] at G
  have C:((Real.Gamma (p/2-1):ℝ):ℂ)≠0:=by exact_mod_cast G0
  have P1:(p:ℂ)/2-1≠0:=by exact_mod_cast a.ne'
  rw [show (p:ℂ)/2-1=((p/2-1:ℝ):ℂ) by push_cast;rfl,Complex.Gamma_ofReal]
  have pc:(p:ℂ)-2≠0:=by exact_mod_cast (sub_pos.mpr hp).ne'
  cases s
  · rw [tensor,MellinProtectedRawHarmonics.plus_head A B]
    unfold angularCharge shape radiusB;rw [G];push_cast;rw [show (p:ℂ)/2-1=((p:ℂ)-2)/2 by ring];field_simp [C,pc,A,B] <;> ring
  · rw [tensor,MellinProtectedRawHarmonics.two_head A B]
    unfold angularCharge shape radiusB;rw [G];push_cast;rw [show (p:ℂ)/2-1=((p:ℂ)-2)/2 by ring];field_simp [C,pc,A,B] <;> ring

theorem prefactor (s:Channel) {p:ℝ} (hp:2<p) (y:ℂ):
    Tendsto (fun h:ℂ=>h*kernel s p y h) (𝓝[≠] 0) (𝓝 ((angularCharge s p:ℂ)*shape s y)):=by
  have P:0<((p:ℂ)/2-1).re:=by simp;linarith
  have L:=((tendsto_const_nhds (x:=(radiusB p:ℂ))).mul
    ((MellinProtectedDbarPrimaryPole.gpos P).continuousWithinAt (s:={0}ᶜ)).tendsto).mul
      Complex.tendsto_self_mul_Gamma_nhds_zero
  have T:=((tensor_cont s p y).neg.continuousAt (x:=0)).continuousWithinAt (s:={0}ᶜ)
  have F:=L.mul T.tendsto
  simp only [Pi.neg_apply,add_zero,mul_one,mul_zero,sub_zero] at F
  rw [←bulk_p_gt_two s hp y]
  convert F using 1
  funext z;unfold kernel;ring

def fixed (s:Channel) (z y:ℂ):ℂ:=
  match s with
  | .plus=>8/35+z*(-(35*z^2-180*z+244)/210)
  | .two=>8*(3*y^2-3*y+2)/7+z*(-(420*y^2-210*y*z-240*y+35*z^2+300*z-44)/105)

theorem fixed_identity (s:Channel) (z y:ℂ):tensor s 2 (2+z) (2-2*y)=z*fixed s z y:=by
  cases s
  · exact MellinProtectedRawHarmonics.stress_plus _ _
  · exact MellinProtectedRawHarmonics.stress_two _ _

theorem identical (s:Channel) (y:ℂ):
    Tendsto (fun z:ℂ=>z*kernel s 2 y z) (𝓝[≠] 0) (𝓝 ((angularCharge s 2:ℂ)*shape s y)):=by
  have C:Continuous (fun z:ℂ=>fixed s (-2*z) y):=by cases s <;> unfold fixed <;> fun_prop
  have H:radiusB 2=1120:=by norm_num [radiusB]
  have J:((1120*2:ℂ)*1^2)*fixed s 0 y=(angularCharge s 2:ℂ)*shape s y:=by
    cases s <;> unfold fixed angularCharge shape <;> push_cast <;> ring
  have F:=((tendsto_const_nhds (x:=(1120*2:ℂ))).mul
    (Complex.tendsto_self_mul_Gamma_nhds_zero.pow 2)).mul
    (C.continuousAt (x:=0)).continuousWithinAt.tendsto
  simp only [mul_zero] at F
  rw [←J]
  convert F using 1
  funext z
  unfold kernel
  rw [H,show (2-2*z:ℂ)=2+(-2*z) by ring]
  norm_num only [Complex.ofReal_ofNat,show ((2:ℂ)+2)/2=2 by norm_num,show (2:ℂ)/2-1=0 by norm_num,zero_add]
  rw [fixed_identity];ring

theorem all_charges (s:Channel) {p:ℝ} (hp:2≤p) (y:ℂ):
    Tendsto (fun h:ℂ=>h*kernel s p y h) (𝓝[≠] 0) (𝓝 ((angularCharge s p:ℂ)*shape s y)):=by
  rcases eq_or_lt_of_le hp with e|e
  · subst p;exact identical s _
  · exact prefactor s e _

#print axioms identical
#print axioms all_charges
end
end AdS4CFT3.MellinProtectedMixedPrimaryResidues
