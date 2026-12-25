import AdS4CFT3.MellinOddKKR4
import AdS4CFT3.MellinEvenKKDbAngular
/-! # Odd R⁴ rows directly from five bulk D-bar integrals

The source here is ACR 2207.11138v3 (2.18), not its OPE result (2.19).
On the fractional branch every radial pole is simple. Its independently
computed residue times a convergent, positive-line-parameter Barnes
integral gives all U^(p/2+m) (1−V)^n coefficients of this [0040] channel.
The first two shells vanish identically in the combination. -/
namespace AdS4CFT3.MellinOddKKSource
open Real Filter Finset BarnesFirst MeasureTheory MellinOddKKR4 MellinEvenKKR4Physical
open scoped Topology
noncomputable section
def c (p:ℝ):Fin 5→ℝ
  | 0=>6*(p-2)*p
  | 1=>4*(p-3)*(p-2)*(p+2)
  | 2=>192+p*(p-1)*((p-1)*p-26)
  | 3=> -312+4*p*(p*(p+2)-29)
  | 4=>4*p*(p+8)+60
def a (b m:ℕ):ℝ:=o b/2+m
def amp (b:ℕ):ℝ:=64/3*C₄ 1*((o b)^2-1)/Gamma (o b/2)
def radialVal (b m:ℕ)(j:Fin 5):ℝ:=(-1)^m/(m.factorial:ℝ)*Gamma (1-a b m+j.val)
theorem half_avoid (b m j n:ℕ):1-a b m+(j:ℝ)≠-(n:ℝ):=by
  intro h;unfold a o at h
  have u:2*j+2*n+2=2*b+2*m+3:=by exact_mod_cast (show 2*(j:ℝ)+2*n+2=2*b+2*m+3 by linarith)
  omega
theorem simple_pole (b m:ℕ)(j:Fin 5):
    Tendsto (fun z:ℂ=>z*Complex.Gamma (z-m)*Complex.Gamma (z+((1-a b m+j.val:ℝ):ℂ)))
      (𝓝[≠] 0) (𝓝 (radialVal b m j:ℂ)):=by
  let x:=1-a b m+j.val
  have h:∀n:ℕ,(x:ℂ)≠-n:=by intro n;exact_mod_cast half_avoid b m j.val n
  have c:ContinuousAt (fun z:ℂ=>Complex.Gamma (z+(x:ℂ))) 0:=by
    apply ContinuousAt.comp (g:=Complex.Gamma) (f:=fun z:ℂ=>z+(x:ℂ))
    · simpa using Complex.continuousAt_Gamma _ h
    · fun_prop
  have q:=(MellinEvenKKPole.primary m).mul (c.continuousWithinAt.tendsto (s:={0}ᶜ))
  change Tendsto _ _ (𝓝 (MellinEvenKKPole.res m*Complex.Gamma (0+(x:ℂ)))) at q
  rw [zero_add,Complex.Gamma_ofReal] at q
  simpa [x,MellinEvenKKPole.res,radialVal] using q
def kernel (b m n:ℕ):ℝ→ℂ:=P (a b m/2) (a b m/2) (a b m/2+n) (a b m/2)
def angular (b m n:ℕ):ℝ:=Gamma (a b m+n)^2*Gamma (a b m)^2/(Gamma (2*a b m+n)*(n.factorial:ℝ))
theorem line (b m n:ℕ):Integrable (kernel b m n) ∧ B (kernel b m n)/(n.factorial:ℂ)=(angular b m n:ℂ):=by
  have h:0<a b m/2:=by unfold a o;positivity
  have k:0<a b m/2+n:=by positivity
  refine ⟨BarnesFirst.integrable h h k h,?_⟩
  unfold kernel angular;rw [barnes h h k h];unfold BarnesFirst.val
  rw [show a b m/2+(a b m/2+n)=a b m+n by ring,show a b m/2+a b m/2=a b m by ring,
    show a b m+(a b m/2+n)+a b m/2=2*a b m+n by ring];push_cast;ring
def rising : ℕ→ℝ→ℝ
  | 0,_=>1
  | j+1,x=>(x+j)*rising j x
theorem step (b m j:ℕ):Gamma (1-a b m+j)=rising j (1-a b m)*Gamma (1-a b m):=by
  induction j with
  | zero=>simp [rising]
  | succ j ih=>
    have h:=half_avoid b m j 0;norm_num at h
    rw [Nat.cast_succ,←add_assoc,Gamma_add_one h,ih,rising];ring
def polynomial (p m:ℝ):ℝ:=m*(m-1)*(4*m^2*p^2+32*m^2*p+60*m^2+4*m*p^3+20*m*p^2-
  52*m*p-228*m+p^4+2*p^3-33*p^2-34*p+192)
theorem cancel (p m:ℝ):∑j:Fin 5,c p j*rising j.val (1-p/2-m)=polynomial p m:=by
  norm_num [Fin.sum_univ_succ,c,rising,polynomial];ring
/-- Measured coefficient of the log-free odd branch from the actual five
radial residues and their Barnes angular integrals. -/
def measured (b m n:ℕ):ℂ:=(amp b:ℂ)*∑j:Fin 5,(c (o b) j:ℂ)*(radialVal b m j:ℂ)*
    (B (kernel b m n)/(n.factorial:ℂ))
theorem direct (b m n:ℕ):measured b m n=(amp b*((-1)^m/m.factorial)*Gamma (1-a b m)*
      polynomial (o b) m*angular b m n:ℝ):=by
  unfold measured
  have e (j:Fin 5):(c (o b) j:ℂ)*(radialVal b m j:ℂ)*(B (kernel b m n)/(n.factorial:ℂ))=
      ((-1:ℂ)^m/m.factorial*(Gamma (1-a b m):ℂ)*(angular b m n:ℂ))*
      (c (o b) j*rising j.val (1-o b/2-m):ℝ):=by
    rw [(line b m n).2,radialVal,step]
    rw [show 1-o b/2-m=1-a b m by unfold a;ring];push_cast;ring
  simp_rw [e];rw [←mul_sum,←Complex.ofReal_sum,cancel];push_cast;ring
theorem first_two (b n:ℕ):measured b 0 n=0 ∧ measured b 1 n=0:=by
  constructor <;>rw [direct] <;>norm_num [polynomial]
theorem polys (p:ℝ):polynomial p 2=2*(p-1)*(p+1)*(p+4)*(p+6):=by unfold polynomial;ring
theorem first (b:ℕ):measured b 2 0=(amp b*Gamma (-1-o b/2)*(o b-1)*(o b+1)*(o b+4)*(o b+6)*
    (Gamma (o b/2+2))^4/Gamma (o b+4):ℝ):=by
  rw [direct];norm_num only [Nat.cast_ofNat,Nat.factorial,polys,angular,Nat.cast_zero,add_zero,
    one_pow,neg_sq,mul_one,Nat.cast_one];unfold a;norm_num only [Nat.cast_ofNat]
  rw [show 1-(o b/2+2)= -1-o b/2 by ring,show 2*(o b/2+2)=o b+4 by ring];push_cast;ring
#print axioms simple_pole
#print axioms direct
end
end AdS4CFT3.MellinOddKKSource
