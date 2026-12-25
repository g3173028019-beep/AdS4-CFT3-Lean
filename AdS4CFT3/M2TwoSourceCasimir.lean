import AdS4CFT3.M2ComplexReduction
import AdS4CFT3.M2FICasimir
import AdS4CFT3.DoubleRankZeros
/-! # Universal complex-level Casimir classes and the removable two-source normalization
These are operator identities in the quantum reduction; every actual descended
two-source trace inherits them, including unnormalized insertions at Z=0. -/
namespace AdS4CFT3.M2TwoSourceCasimir
noncomputable section
open Finset M2ColorTestAlgebra M2NonabelianWard M2GaugeCovariants M2GaugeReduction M2CasimirTower M2ComplexReduction
open M2FICasimir (moment mixed ratio)
open M2MassiveWick (raw correlation)
open scoped BigOperators
variable {n:ℕ}
lemma eadd (c:ℂ)(a b:gauge n):emb c n (a+b)=emb c n a+emb c n b:=(emb c n).map_add a b
lemma emul (c:ℂ)(a b:gauge n):emb c n (a*b)=emb c n a*emb c n b:=(emb c n).map_mul a b
lemma sadd (c:ℂ)(n:ℕ)(a b:ℂ):sca c n (a+b)=sca c n a+sca c n b:=(sca c n).map_add a b
lemma smult (c:ℂ)(n:ℕ)(a b:ℂ):sca c n (a*b)=sca c n a*sca c n b:=(sca c n).map_mul a b
lemma sone (c:ℂ)(n:ℕ):sca c n 1=1:=(sca c n).map_one
lemma enat (c:ℂ)(n k:ℕ):emb c n (k:gauge n)=sca c n (k:ℂ):=by
  induction k with
  | zero=>simp only [Nat.cast_zero,(emb c n).map_zero,(sca c n).map_zero]
  | succ k ih=>simp only [Nat.cast_succ,eadd,sadd,(emb c n).map_one,(sca c n).map_one,ih]
lemma eint (c:ℂ)(n:ℕ)(k:ℤ):emb c n (k:gauge n)=sca c n (k:ℂ):=by
  cases k with
  | ofNat k=>exact enat c n k
  | negSucc k=>
    have h:=congrArg (emb c n) (add_neg_cancel ((k+1:ℕ):gauge n))
    have z:=congrArg (sca c n) (add_neg_cancel ((k+1:ℕ):ℂ))
    rw [eadd,(emb c n).map_zero,enat] at h
    rw [sadd,(sca c n).map_zero] at z
    simp only [Int.cast_negSucc];exact add_left_cancel (h.trans z.symm)
lemma trace_identity (n:ℕ):traceInv (sing (1:E n)) cov_unit=(n:gauge n):=by
  apply Subtype.ext;change tr (sing (1:E n))=(n:E n);simp [tr,sing]
lemma number_class (c:ℂ)(n:ℕ):emb c n (num n)=sca c n ((n:ℂ)*c):=by
  have h:=imposed c (cov_unit (n:=n))
  simp only [body_eq,trace_identity,eadd,enat] at h
  have e:=congrArg (sca c n) (show (n:ℂ)*c+n=(c+1)*n by ring)
  simp only [sadd,smult,sone] at e
  rw [sadd,sone] at h
  rw [smult];linear_combination (norm:=abel) h-e
lemma T_step (c:ℂ)(n m:ℕ):emb c n (T n (m+1))+emb c n (S n m)+emb c n (T n m)=
    sca c n (c+1)*emb c n (T n m):=by
  have h:=(kinematic c (M2FICasimir.rawT n m)).symm.trans (imposed c (cu n m))
  rw [show traceInv (U n m) (cu n m)=T n m from rfl] at h
  simpa only [eadd] using h
lemma S_step (c:ℂ)(n m:ℕ):emb c n (S n (m+1))+emb c n (S n m)*emb c n (num n)+
    sca c n (kap n:ℂ)*emb c n (S n m)+emb c n (S n m)=sca c n (c+1)*emb c n (S n m):=by
  have h:=(kinematic c (M2FICasimir.rawS n m)).symm.trans (imposed c (cv n m))
  rw [show traceInv (V n m) (cv n m)=S n m from rfl] at h
  simpa only [eadd,emul,eint] using h
/-- All orders and all complex levels, before any mass or trace is selected. -/
theorem classes (c:ℂ)(n m:ℕ):emb c n (T n m)=sca c n (moment c n m)∧emb c n (S n m)=sca c n (mixed c n m):=by
  induction m with
  | zero=>rw [Tzero,Szero,number_class];simp only [moment,mixed,pow_zero,mul_one,enat];trivial
  | succ m ih=>
    have ht:=T_step c n m;rw [ih.1,ih.2] at ht
    have hs:=S_step c n m;rw [ih.2,number_class] at hs
    have et:=congrArg (sca c n) (show moment c n (m+1)+mixed c n m+moment c n m=(c+1)*moment c n m by rw [moment];ring)
    have es:=congrArg (sca c n) (show mixed c n (m+1)+mixed c n m*(n*c)+(kap n:ℂ)*mixed c n m+mixed c n m=(c+1)*mixed c n m by simp [mixed,ratio,pow_succ,kap];ring)
    simp only [sadd,smult,sone] at et es
    rw [sadd,sone] at ht hs
    rw [smult] at hs
    constructor
    · linear_combination (norm:=abel) ht-et
    · linear_combination (norm:=abel) hs-es
/-- Unnormalized inserted correlator with arbitrary, possibly complex, quantum observables on both sides. -/
theorem inserted (d:ℝ)(t:ℂ)(ht:|t.im|<1)(l r:QR (level t) n)(m:ℕ):
    observe d t ht n (l*emb (level t) n (T n m)*r)=moment (level t) n m*observe d t ht n (l*r):=by
  rw [(classes _ n m).1,←(central (level t) (moment (level t) n m) l).eq,mul_assoc (sca (level t) n (moment (level t) n m)) l r,scalar_test]
theorem raw_tower (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n m:ℕ):
    raw d t ((T n m):E n)=moment (level t) n m*MassGas.Mixed.fredholm 1 n d t:=by
  have e:=inserted d t ht (1:QR (level t) n) 1 m
  rw [one_mul (emb (level t) n (T n m)),mul_one (emb (level t) n (T n m)),one_mul (1:QR (level t) n),original,at_one] at e;exact e
theorem normalized (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n m:ℕ)(hz:MassGas.Mixed.fredholm 1 n d t≠0):
    correlation d t hz ((T n m):E n)=moment (level t) n m:=by rw [correlation,raw_tower d t ht,mul_div_cancel_right₀ _ hz]
theorem quadratic (t:ℂ)(n:ℕ):moment (level t) n 2= -(n:ℂ)*((n:ℂ)-1)*(1+t^2):=by
  have h:(level t)*(level t+2)=-(1+t^2):=by unfold level;ring_nf;simp [Complex.I_sq];ring
  calc moment (level t) n 2=(n:ℂ)*((n:ℂ)-1)*((level t)*(level t+2)):=by norm_num [moment,mixed,ratio];ring
       _=_:=by rw [h];ring
#print axioms classes
#print axioms inserted
#print axioms raw_tower
theorem complex_resonance (t:ℂ)(n:ℕ):level t=ratio (level t) n ↔ (n:ℂ)*Complex.I*t=(n:ℂ)-2:=by
  unfold level ratio;constructor <;>intro h <;>linear_combination -h
lemma resonant_value (c:ℂ)(n m:ℕ)(h:c=ratio c n):moment c n m=(n:ℂ)*(1-(m:ℂ))*c^m:=by
  induction m with
  | zero=>simp [moment]
  | succ m ih=>rw [moment,ih];simp only [mixed,←h,Nat.cast_succ,pow_succ];ring
theorem entire (n m:ℕ):Differentiable ℂ (fun t:ℂ=>moment (level t) n m):=by
  induction m with
  | zero=>exact differentiable_const _
  | succ m ih=>
    have hc:Differentiable ℂ level:=by unfold level;fun_prop
    have hr:Differentiable ℂ (fun t=>ratio (level t) n):=by unfold ratio;fun_prop
    change Differentiable ℂ (fun t=>level t*moment (level t) n m-mixed (level t) n m)
    unfold mixed;fun_prop
/-- Where the physical denominator is nonzero, the measured ratio equals an entire
polynomial. Hence its limit at an interference zero is fixed, independent of the path. -/
theorem removable {X:Type*}{l:Filter X}(f:X→ℂ)(t₀:ℂ)(d:ℝ)(n m:ℕ)(h:Filter.Tendsto f l (nhds t₀))
    (hs:∀ᶠx in l,|(f x).im|<1)(hz:∀ᶠx in l,MassGas.Mixed.fredholm 1 n d (f x)≠0):
    Filter.Tendsto (fun x=>raw d (f x) ((T n m):E n)/MassGas.Mixed.fredholm 1 n d (f x)) l (nhds (moment (level t₀) n m)):=by
  apply ((entire n m).continuous.continuousAt.tendsto.comp h).congr'
  filter_upwards [hs,hz] with x hg hz
  exact (normalized d (f x) hg n m hz).symm
theorem at_interference {m t:ℝ}(hm:m≠0)(ht:t≠0)(h:∃j:ℤ,m*t=2*(j:ℝ))(r:ℕ):raw (-Real.pi*m) t ((T 2 r):E 2)=0:=by
  rw [raw_tower _ _ (by simp),←MassGas.Mixed.source_eq (by decide:0<1) 2 m (by simp), (MassGas.Double.zero_locus hm ht).mpr h,mul_zero]
#print axioms complex_resonance
#print axioms removable
#print axioms at_interference

end
end AdS4CFT3.M2TwoSourceCasimir
