import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic
/-!
# The first protected scalar pole of the 22pp R⁴ Witten contact diagram

ACR 2207.11138v3, Eq. (2.29): U^(p/2) D̄_{p/2,p/2,m,m}.
Writing h=1−s/2, the two radial Gamma factors are Γ(p/2−1+h)Γ(m−1+h).
The shared angular kernel is smooth at h=0 for 0<Re y<1. We compute
the coefficient of the simple pole per angular point before any U
contour shift. No asymptotic statement about the far contour is
silently used. The identical-charge case is computed separately:
one must not multiply zero times Γ(0).
-/
namespace AdS4CFT3.MellinProtectedDbarPrimaryPole
open Complex Filter
open scoped Topology
noncomputable section
def A (p:ℂ):=6*(p-2)*p
def B (p:ℂ):=4*(p-3)*(p-2)*(p+2)
def C (p:ℂ):=192+p*(p-1)*((p-1)*p-26)
def D (p:ℂ):= -312+4*p*(p*(p+2)-29)
def E (p:ℂ):=4*p*(p+8)+60

def regular (p h:ℂ):=B p*Gamma (1+h)+C p*Gamma (2+h)+D p*Gamma (3+h)+E p*Gamma (4+h)
def source (p h:ℂ):=Gamma (p/2-1+h)*(A p*Gamma h+regular p h)

theorem gpos {a:ℂ} (ha:0<a.re):ContinuousAt (fun z:ℂ=>Gamma (a+z)) 0:=
  (Complex.hasDerivAt_Gamma_of_re_pos ha).continuousAt.comp_of_eq (by fun_prop) (by simp)

theorem regular_at (p:ℂ):ContinuousAt (regular p) 0:=
  (((continuousAt_const.mul (gpos (a:=1) (by norm_num))).add
    (continuousAt_const.mul (gpos (a:=2) (by norm_num)))).add
    (continuousAt_const.mul (gpos (a:=3) (by norm_num)))).add
    (continuousAt_const.mul (gpos (a:=4) (by norm_num)))

theorem vanish (p:ℂ):Tendsto (fun z:ℂ=>z*regular p z) (𝓝[≠] 0) (𝓝 0):=by
  have H:=continuousAt_id.mul (regular_at p)
  simpa only [Pi.mul_def,id_eq,zero_mul] using (H.continuousWithinAt (s:={0}ᶜ)).tendsto

theorem m_one (p:ℂ):
    Tendsto (fun z:ℂ=>z*(A p*Gamma z+regular p z)) (𝓝[≠] 0) (𝓝 (A p)):=by
  have H:=((tendsto_const_nhds (x:=A p)).mul Complex.tendsto_self_mul_Gamma_nhds_zero).add (vanish p)
  simpa only [mul_one,add_zero, mul_add, mul_left_comm] using H

theorem fresh_pole {p:ℝ} (hp:2<p):
    Tendsto (fun z:ℂ=>z*source p z) (𝓝[≠] 0) (𝓝 ((12*p*Real.Gamma (p/2):ℝ):ℂ)):=by
  have a:0<p/2-1:=by linarith
  have P:0<((p:ℂ)/2-1).re:=by simpa [Complex.div_ofNat_re] using a
  have F: (Complex.Gamma ((p:ℂ)/2-1))*A p=((12*p*Real.Gamma (p/2):ℝ):ℂ):=by
    have R:=Real.Gamma_add_one a.ne'
    rw [show p/2-1+1=p/2 by ring] at R
    rw [R,show (p:ℂ)/2-1=((p/2-1:ℝ):ℂ) by push_cast;rfl,Complex.Gamma_ofReal]
    unfold A;push_cast;ring
  have H:=((gpos P).continuousWithinAt (s:={0}ᶜ)).tendsto.mul (m_one p)
  simpa only [source,add_zero,mul_left_comm,F] using H

theorem p2_terms: A 2=0 ∧ B 2=0 ∧ C 2=144 ∧ D 2= -480 ∧ E 2=140:=by
  norm_num [A,B,C,D,E]

theorem p2_regular : regular 2 0=24:=by
  have G2:Gamma 2=1:=by simpa using Gamma_nat_eq_factorial 1
  have G3:Gamma 3=2:=by simpa using Gamma_nat_eq_factorial 2
  have G4:Gamma 4=6:=by convert! Gamma_nat_eq_factorial 3 using 1 <;> norm_num
  norm_num [regular,A,B,C,D,E,G2,G3,G4]

/-- At p=2 the nominal doubled Gamma pole is multiplied by zero as
a function on the entire contour. Three surviving D̄ components
instead contribute 144−960+840=24 to the simple pole. -/
theorem p_two :
    Tendsto (fun z:ℂ=>z*source 2 z) (𝓝[≠] 0) (𝓝 24):=by
  have H:=Complex.tendsto_self_mul_Gamma_nhds_zero.mul
    ((regular_at 2).continuousWithinAt (s:={0}ᶜ)).tendsto
  simpa [source,p2_terms.1,p2_regular,mul_assoc] using H

theorem all_physical {p:ℝ} (hp:2≤p):
    Tendsto (fun z:ℂ=>z*source p z) (𝓝[≠] 0) (𝓝 ((12*p*Real.Gamma (p/2):ℝ):ℂ)):=by
  rcases eq_or_lt_of_le hp with e|e
  · subst p;norm_num;exact p_two
  · exact fresh_pole e

def angular (y h:ℂ):=Gamma y^2*Gamma (1-h-y)^2

/-- Ordinary pointwise pole, including both angular Gamma pairs. -/
theorem full_point {p:ℝ} (hp:2≤p) {y:ℂ} (hy:y.re<1):
    Tendsto (fun z:ℂ=>z*(source p z*angular y z)) (𝓝[≠] 0)
      (𝓝 (((12*p*Real.Gamma (p/2):ℝ):ℂ)*(Gamma y^2*Gamma (1-y)^2))):=by
  have H:ContinuousAt (fun z:ℂ=>Gamma (1-z-y)) 0:=
    (Complex.hasDerivAt_Gamma_of_re_pos (s:=1-y) (by simp;linarith)).continuousAt.comp_of_eq
      (by fun_prop) (by simp)
  have F:ContinuousAt (angular y) 0:=continuousAt_const.mul (H.pow 2)
  simpa only [angular,sub_zero,mul_assoc] using
    (all_physical hp).mul (F.continuousWithinAt (s:={0}ᶜ)).tendsto

#print axioms fresh_pole
#print axioms p_two
#print axioms full_point
end
end AdS4CFT3.MellinProtectedDbarPrimaryPole
