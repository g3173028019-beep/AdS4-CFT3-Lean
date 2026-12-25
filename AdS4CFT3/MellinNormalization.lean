import AdS4CFT3.BarnesMoments
import AdS4CFT3.MellinTreePole

/-! # Absolute tree Mellin coupling from the independently normalized stress OPE
At s=1, t=3/2+2iy the full spin-0/1/2 residue is integrated against the
external Gamma factors. The two spinning terms vanish by the actual Barnes
moments. The sole physical extraction input is inverse Mellin's clockwise
right-residue convention ds/(4πi). No assumed value of λ enters. -/
namespace AdS4CFT3.MellinNormalization
open Real MeasureTheory Filter BarnesProfile BarnesMoments MellinScalarTower
open MellinSpin MellinTree MellinTreePole
open scoped Topology ComplexConjugate
noncomputable section

def tline (v:ℝ):ℂ:=3/2+2*(v:ℂ)*Complex.I
lemma t_re (v:ℝ) : (tline v).re=3/2 :=by norm_num [tline,Complex.add_re,Complex.mul_re]
lemma lineReg {t:ℂ} (h:t.re=3/2) : Regular t ∧ t≠0 ∧ t+2≠0 :=by
  constructor
  · intro m he
    rw [he,Complex.ofReal_re,pole] at h
    cases m with
    | zero=>norm_num at h
    | succ m=>push_cast at h;linarith [Nat.cast_nonneg (α:=ℝ) m]
  · constructor <;>intro e
    · rw [e,Complex.zero_re] at h;norm_num at h
    · have hh:=congrArg Complex.re e;norm_num [Complex.add_re,h] at hh
lemma pzero : p 0=1:=by norm_num [p,pole]
lemma weightzero : weight 0=1:=by simp [weight,BallJacobi.rising]
lemma uline (v:ℝ) : 4-p 0-tline v=tline (-v):=by rw [pzero];unfold tline;push_cast;ring
lemma wline (v:ℝ) : tline v-tline (-v)=4*Complex.I*(v:ℂ):=by unfold tline;push_cast;ring

lemma relabel {a b r q:ℂ} (A:ℂ→ℂ) (ep:a=b) (er:r=q)
    (h:Tendsto (fun s=>(s-a)*A s) (𝓝[≠] a) (𝓝 r)) :
    Tendsto (fun s=>(s-b)*A s) (𝓝[≠] b) (𝓝 q):=by subst b q;exact h

/-- The pole integrated below is the genuine residue of the entire tree,
with no coincident channel pole anywhere on the t contour. -/
theorem whole_pole (v:ℝ) (l x y z:ℂ) :
    Tendsto (fun s:ℂ=>(s-1)*amplitude l s (tline v) (4-s-tline v) x y z)
      (𝓝[≠] 1) (𝓝 (l*resColor 0 (4*Complex.I*(v:ℂ)) x y z)) :=by
  have ht:=lineReg (t_re v)
  have hu:=lineReg (t:=4-p 0-tline v) (by rw [uline,t_re])
  have e:=congrArg (fun w=>l*resColor 0 w x y z) ((congrArg (fun a=>tline v-a) (uline v)).trans (wline v))
  exact relabel (fun s=>amplitude l s (tline v) (4-s-tline v) x y z) pzero e
    (residue_all 0 l (tline v) x y z ht.1 ht.2.1 ht.2.2 hu.1 hu.2.1 hu.2.2)

theorem gamma_kernel (v:ℝ) :
    Complex.Gamma (1-tline v/2)^2*Complex.Gamma (1-tline (-v)/2)^2=(W v:ℂ) :=by
  have hPlus:1-tline (-v)/2=z (1/4) v:=by unfold tline BarnesProfile.z;push_cast;ring
  have hc (a:ℝ):z a (-v)=conj (z a v):=by simp [BarnesProfile.z]
  have hMinus:1-tline v/2=conj (z (1/4) v):=by rw [←hc];unfold tline BarnesProfile.z;push_cast;ring
  rw [hPlus,hMinus,Complex.Gamma_conj,mul_comm,←mul_pow,Complex.mul_conj',W];push_cast;ring

theorem quadratic (A B C:ℂ) :
    ((1/(2*π):ℝ):ℂ)*(∫ v:ℝ,A*(W v:ℂ)+B*((v*W v:ℝ):ℂ)+C*((v^2*W v:ℝ):ℂ))
    =A*(π:ℂ)^2+C*(π:ℂ)^2/32 :=by
  have hi : Integrable (fun v:ℝ=>A*(W v:ℂ)+B*((v*W v:ℝ):ℂ)):=(Wint.ofReal.const_mul A).add (int_linear.ofReal.const_mul B)
  have e : (∫ v:ℝ,A*(W v:ℂ)+B*((v*W v:ℝ):ℂ)+C*((v^2*W v:ℝ):ℂ))
      =(∫v:ℝ,A*(W v:ℂ)+B*((v*W v:ℝ):ℂ))+(∫v:ℝ,C*((v^2*W v:ℝ):ℂ)) :=
    integral_add hi (int_sq.ofReal.const_mul C)
  have e' : (∫v:ℝ,A*(W v:ℂ)+B*((v*W v:ℝ):ℂ))=(∫v:ℝ,A*(W v:ℂ))+(∫v:ℝ,B*((v*W v:ℝ):ℂ)) :=
    integral_add (Wint.ofReal.const_mul A) (int_linear.ofReal.const_mul B)
  rw [e,e']
  simp only [integral_const_mul,integral_complex_ofReal,BarnesMoments.moments.2.1,Complex.ofReal_zero,mul_zero,add_zero]
  have h₀:=congrArg Complex.ofReal BarnesMoments.moments.1
  have h₂:=congrArg Complex.ofReal BarnesMoments.moments.2.2
  push_cast at h₀ h₂ ⊢
  linear_combination A*h₀+C*h₂

def coeff (l x y z:ℂ):= -((Real.Gamma (1/2):ℂ)^2)/2*
  (((1/(2*π):ℝ):ℂ)*(∫v:ℝ,(W v:ℂ)*(l*resColor 0 (4*Complex.I*(v:ℂ)) x y z)))

theorem extracted (l x y z:ℂ) : coeff l x y z= -(π:ℂ)^3*l/2*scalarColor x y z :=by
  let A:=l*(scalarColor x y z+x^2/3)
  let B:=l*vectorColor x y z*4*Complex.I
  let C:= -32*l*x^2/3
  have e (v:ℝ) : (W v:ℂ)*(l*resColor 0 (4*Complex.I*(v:ℂ)) x y z)=
      A*(W v:ℂ)+B*((v*W v:ℝ):ℂ)+C*((v^2*W v:ℝ):ℂ) :=by
    simp only [A,B,C,resColor,weightzero,pzero,Nat.cast_zero,Complex.ofReal_one,
      Complex.ofReal_mul,Complex.ofReal_pow];ring_nf
    rw [Complex.I_sq];ring
  rw [coeff];simp_rw [e];rw [quadratic,Real.Gamma_one_half_eq]
  have hs:=congrArg Complex.ofReal (Real.sq_sqrt pi_pos.le)
  push_cast at hs;rw [hs];dsimp only [A,C];ring

def coupling (cT:ℝ):ℝ := -32/(π^3*cT)
theorem unique (cT:ℝ) (l:ℂ) :
    (∀σ τ:ℂ,coeff l 1 σ τ=(64/cT:ℝ)*StressGlue.Y₁₁ σ τ) ↔ l=(coupling cT:ℂ) :=by
  constructor
  · intro h
    have H:=h 0 0
    simp only [extracted,scalarColor,StressGlue.Y₁₁] at H
    unfold coupling;push_cast at H ⊢
    field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero] at H ⊢ <;> linear_combination -H/4
  · rintro rfl;intro σ τ
    rw [extracted,scalarColor,StressGlue.Y₁₁,coupling];push_cast
    field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero] <;>ring

open StressRadialBridge StressGlue
/-- Same separated stress exchange as sequentially gluing the independently
computed SUSY boundary three-point functions, for arbitrary polarizations. -/
theorem meets_cubic {L G C:ℝ} (hL:L≠0) (hG:G≠0) (hC:C≠0) (a b c d:StressGlue.V ℂ)
    (hab:dot a b*dot c d≠0) :
    coeff (coupling (STUContact.bootstrapCT L G)) 1
      (dot a c*dot b d/(dot a b*dot c d)) (dot a d*dot b c/(dot a b*dot c d))=strippedCurrent L G C a b c d :=by
  rw [normalized hL hG hC a b c d hab,Y]
  exact (unique _ _).2 rfl _ _

#print axioms whole_pole
#print axioms extracted
#print axioms meets_cubic
end
end AdS4CFT3.MellinNormalization
