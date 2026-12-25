import AdS4CFT3.MellinProtectedDbarPrimaryPole
/-!
# The entire five-component [0040] radial kernel before specializing the charge

The physical D̄ combination, as a meromorphic germ in x=s/2, is a
product of Γ(1−x)Γ(p/2+2−x) times a quadratic polynomial in x.
This describes the ordinary integer poles as well as explaining the
separately known cancellation of the first two fractional/logarithmic
shells. Equality is not asserted at an artificially totalized Γ pole.
-/
namespace AdS4CFT3.MellinProtectedDbarRadialCompression
open Complex Filter
open scoped Topology
open MellinProtectedDbarPrimaryPole (A B C D E)
noncomputable section

def H (p x:ℂ):=x^2*p^2+8*x^2*p+15*x^2-3*x*p^2-28*x*p-57*x+2*p^2+20*p+48

def radial (p x:ℂ):=Gamma (p/2-x)*(A p*Gamma (1-x)+B p*Gamma (2-x)+
  C p*Gamma (3-x)+D p*Gamma (4-x)+E p*Gamma (5-x))

def reduced (p x:ℂ):=4*Gamma (1-x)*Gamma (p/2+2-x)*H p x

theorem polynomial (p x:ℂ):
    A p+B p*(1-x)+C p*((2-x)*(1-x))+D p*((3-x)*(2-x)*(1-x))+
      E p*((4-x)*(3-x)*(2-x)*(1-x))=4*(p/2-x)*(p/2+1-x)*H p x:=by
  unfold A B C D E H;ring

theorem off_poles (p x:ℂ)
    (h1:1-x≠0) (h2:2-x≠0) (h3:3-x≠0) (h4:4-x≠0)
    (h5:p/2-x≠0) (h6:p/2+1-x≠0):
    radial p x=reduced p x:=by
  have step (n:ℂ) (nz:n-x≠0):Gamma (n+1-x)=(n-x)*Gamma (n-x):=by
    rw [show n+1-x=(n-x)+1 by ring,Gamma_add_one _ nz]
  have e2:Gamma (2-x)=(1-x)*Gamma (1-x):=by convert! step 1 h1 using 1 <;> ring
  have e3:Gamma (3-x)=(2-x)*Gamma (2-x):=by convert! step 2 h2 using 1 <;> ring
  have e4:Gamma (4-x)=(3-x)*Gamma (3-x):=by convert! step 3 h3 using 1 <;> ring
  have e5:Gamma (5-x)=(4-x)*Gamma (4-x):=by convert! step 4 h4 using 1 <;> ring
  have q2:Gamma (p/2+2-x)=(p/2+1-x)*Gamma (p/2+1-x):=by convert! step (p/2+1) h6 using 1 <;> ring
  unfold radial reduced
  rw [e5,e4,e3,e2,q2,step (p/2) h5]
  linear_combination (Gamma (p/2-x)*Gamma (1-x))*polynomial p x

theorem away (c:ℂ):∀ᶠ z:ℂ in 𝓝[≠] 0,z≠c:=by
  by_cases p:c=0
  · subst c;exact self_mem_nhdsWithin
  · exact (eventually_ne_nhds (Ne.symm p)).filter_mono nhdsWithin_le_nhds

theorem germ (p x:ℂ): (fun z:ℂ=>radial p (x-z))=ᶠ[𝓝[≠] 0] (fun z=>reduced p (x-z)):=by
  filter_upwards [away (x-1),away (x-2),away (x-3),away (x-4),
    away (x-p/2),away (x-(p/2+1))] with z a b c d e f
  apply off_poles <;> intro j
  · apply a;linear_combination j
  · apply b;linear_combination j
  · apply c;linear_combination j
  · apply d;linear_combination j
  · apply e;linear_combination j
  · apply f;linear_combination j

theorem quartic_shells (p:ℂ):
    H p 1=6 ∧ H p 2= -2*(2*p+3) ∧ H p 3=2*(p^2+4*p+6):=by
  unfold H;constructor
  · ring
  constructor <;> ring

/-- Residue of Γ(z−j) in the inward radial coordinate z=n−x.
The sign of the log coefficient at a doubled pole is separate. -/
theorem pole (n:ℕ):Tendsto (fun z:ℂ=>z*Gamma (z-n)) (𝓝[≠] 0) (𝓝 ((-1:ℂ)^n/n.factorial)):=by
  induction n with
  | zero=>simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih=>
    have δ:(-(n+1:ℕ):ℂ)≠0:=by exact neg_ne_zero.mpr (by exact_mod_cast n.succ_ne_zero)
    have D:Tendsto (fun z:ℂ=>z-(n+1:ℕ)) (𝓝[≠] 0) (𝓝 (-(n+1:ℕ):ℂ)):=by
      have HH:ContinuousAt (fun z:ℂ=>z-((n+1:ℕ):ℂ)) 0:=by fun_prop
      simpa only [zero_sub] using (HH.continuousWithinAt (s:={0}ᶜ)).tendsto
    have F:=ih.div D δ
    have Fine:(fun z:ℂ=>z*Gamma (z-(n+1:ℕ)))=ᶠ[𝓝[≠] 0]
        (fun z=>z*Gamma (z-n)/(z-(n+1:ℕ))):=by
      filter_upwards [away (n+1:ℕ)] with z nz
      have D':z-(n+1:ℕ)≠0:=sub_ne_zero.mpr nz
      have H:Gamma (z-n)=(z-(n+1:ℕ))*Gamma (z-(n+1:ℕ)):=by
        rw [show z-(n:ℂ)=z-(n+1:ℕ)+1 by push_cast;ring,Gamma_add_one _ D']
      rw [H];field_simp
    have numeric:((-1:ℂ)^n/n.factorial)/(-(n+1:ℕ):ℂ)=(-1:ℂ)^(n+1)/(n+1).factorial:=by
      rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
      generalize (n.factorial:ℂ)=F;generalize ((n+1:ℕ):ℂ)=u
      simp only [div_eq_mul_inv,mul_inv_rev,inv_neg];ring
    rw [←numeric];exact F.congr' Fine.symm

/-- General simple member of the ordinary power branch y=s/2=j+1
strictly before its first coincident pole p/2+2. The two extra
levels extend beyond the naive minimum of the individual D̄ terms. -/
theorem integer_branch {p:ℝ} (j:ℕ) (inside:(j:ℝ)+1<p/2+2):
    Tendsto (fun z:ℂ=>z*radial p ((j+1:ℕ)-z)) (𝓝[≠] 0)
      (𝓝 (4*((-1:ℂ)^j/j.factorial)*Gamma ((p:ℂ)/2+2-(j+1:ℕ))*H p (j+1:ℕ))):=by
  have G:ContinuousAt (fun z:ℂ=>Gamma ((p:ℂ)/2+2-((j+1:ℕ)-z))) 0:=by
    apply (Complex.hasDerivAt_Gamma_of_re_pos (s:=(p:ℂ)/2+2-(j+1:ℕ)) ?_).continuousAt.comp_of_eq (by fun_prop) (by simp)
    simp;push_cast;linarith
  have K:ContinuousAt (fun z:ℂ=>H p ((j+1:ℕ)-z)) 0:=by unfold H;fun_prop
  have F:=(((tendsto_const_nhds (x:=(4:ℂ))).mul (pole j)).mul
    (G.continuousWithinAt (s:={0}ᶜ)).tendsto).mul (K.continuousWithinAt (s:={0}ᶜ)).tendsto
  simp only [sub_zero] at F
  apply F.congr'
  filter_upwards [germ p (j+1:ℕ)] with z E
  rw [E,reduced,show (1:ℂ)-((j+1:ℕ)-z)=z-j by push_cast;ring]
  ring

/-- All even charges have a first *actual* doubled radial pole at
x=p/2+2, not at p/2, before multiplication by a nonzero angular
factor. At the endpoint the reduced polynomial is explicitly
nonzero for every nonnegative physical integer charge index. -/
theorem resonance_shape (a:ℕ): H (2*a) (a+2)=
    ((a:ℂ)+2)*(a+3)*(2*a-1)*(2*a+1):=by
  unfold H;push_cast;ring
#print axioms germ
#print axioms integer_branch
end
end AdS4CFT3.MellinProtectedDbarRadialCompression
