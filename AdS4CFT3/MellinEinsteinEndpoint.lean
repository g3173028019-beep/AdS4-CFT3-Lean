import AdS4CFT3.MellinEinsteinAnomalous
import AdS4CFT3.MellinLoopReciprocity
/-! # Endpoint limits of the pure-Einstein cut
Bound the logarithm by x and the arctangent resolvent by its integral.
The only surviving high-spin terms of the crossed cut are its constant
pure and constant angular term: 11577/1024+135/1024=183/16. -/
namespace AdS4CFT3.MellinEinsteinEndpoint
open Real MeasureTheory Set Filter Finset MellinInversionZeta MellinInversionResolvent
open MellinInversionSequence (P Q W u ui up)
open MellinEinsteinProjection (aa bb p q l)
open MellinEinsteinMoments (L w wi wp)
open MellinLoopTail (weight ang)
open scoped Topology
noncomputable section
theorem logbound (n m:ℕ)(hm:m+1<n):0≤(L n m:ℝ) ∧ (L n m:ℝ)≤(P n (m+1):ℝ):=by
  rw [←wp n m (by omega),←up n (m+1) hm]
  constructor
  · apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h:0<x:=hx;exact mul_nonneg (MellinAngularRemainder.u_nonneg n m h) (log_nonneg (by linarith))
  · apply integral_mono_ae (wi n m (by omega)) (ui n (m+1) hm);filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h:0<x:=hx;have b:log (1+x)≤x:=by simpa using log_le_sub_one_of_pos (show 0<1+x by positivity)
    have c:=mul_le_mul_of_nonneg_left b (MellinAngularRemainder.u_nonneg n m h);unfold w u at *;rw [pow_succ];linear_combination c
theorem logvanish (m:ℕ)(hm:m≤1):Tendsto (fun j=>weight j*(L (j+8) m:ℝ)) atTop (𝓝 0):=by
  exact squeeze_zero (fun j=>mul_nonneg (sq_nonneg _) (logbound _ _ (by omega)).1)
    (fun j=>mul_le_mul_of_nonneg_left (logbound _ _ (by omega)).2 (sq_nonneg _)) (MellinLoopTail.high _ (by omega) (by omega))
theorem angularLeading:Tendsto (fun j=>weight j*ang (j+8) 0) atTop (𝓝 1):=by
  have b (j:ℕ):0≤(P (j+8) 0:ℝ)-ang (j+8) 0 ∧
      (P (j+8) 0:ℝ)-ang (j+8) 0≤(P (j+8) 1:ℝ)/3:=by
    have r:=MellinAngularRemainder.adjacent (j+8) 0 0 (by omega)
    rw [MellinAngularRemainder.identity (j+8) 0 (by omega)] at r;change ang (j+8) 0+_=_ at r;norm_num at r
    have z:=MellinAngularRemainder.bounds (j+8) 1 1 (by omega);norm_num at z
    constructor <;>linarith [r,z.1,z.2]
  have e:=squeeze_zero (fun j:ℕ=>mul_nonneg (sq_nonneg (j+6:ℝ)) (b j).1)
    (fun j=>mul_le_mul_of_nonneg_left (b j).2 (sq_nonneg (j+6:ℝ)))
    (by simpa [weight,mul_div_assoc] using (MellinLoopTail.high 1 (by decide) (by decide)).div_const 3)
  have a:=MellinLoopTail.leading.sub e
  convert! a using 1
  · funext j;unfold weight;ring
  · ring
theorem raw (j:ℕ):(aa (j+8):ℝ)+(bb (j+8):ℝ)*π^2=
    (∑i:Fin 4,(p i:ℝ)*(P (j+8) i.val:ℝ))+(∑i:Fin 5,(q i:ℝ)*ang (j+8) i.val)+
    (∑i:Fin 2,(l i:ℝ)*(L (j+8) i.val:ℝ)):=by
  simp only [aa,bb,ang,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,sum_mul,mul_add,sum_add_distrib,mul_assoc];ring
theorem value:Tendsto (fun j=>weight j*((aa (j+8):ℝ)+(bb (j+8):ℝ)*π^2)) atTop (𝓝 (183/16)):=by
  have a (i:Fin 4):Tendsto (fun j=>(p i:ℝ)*(weight j*(P (j+8) i.val:ℝ))) atTop (𝓝 (if i=0 then (p i:ℝ) else 0)):=by
    by_cases h:i=0
    · subst i;simpa using MellinLoopTail.leading.const_mul (p 0:ℝ)
    · have hi : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr (fun z=>h (Fin.ext z))
      simpa [h] using (MellinLoopTail.high _ hi (by omega)).const_mul (p i:ℝ)
  have b (i:Fin 5):Tendsto (fun j=>(q i:ℝ)*(weight j*ang (j+8) i.val)) atTop (𝓝 (if i=0 then (q i:ℝ) else 0)):=by
    by_cases h:i=0
    · subst i;simpa using angularLeading.const_mul (q 0:ℝ)
    · have hi : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr (fun z=>h (Fin.ext z))
      simpa [h] using (MellinLoopTail.higherAngular _ hi (by omega)).const_mul (q i:ℝ)
  have c (i:Fin 2):Tendsto (fun j=>(l i:ℝ)*(weight j*(L (j+8) i.val:ℝ))) atTop (𝓝 0):=by simpa using (logvanish i.val (by omega)).const_mul (l i:ℝ)
  have LL:=((tendsto_finsetSum univ (fun i _=>a i)).add (tendsto_finsetSum univ (fun i _=>b i))).add (tendsto_finsetSum univ (fun i _=>c i))
  simp only [sum_ite_eq',mem_univ,ite_true,sum_const_zero,add_zero] at LL
  convert! LL using 1
  · funext j;rw [raw];simp only [mul_add,mul_sum];congr 1
    · congr 1 <;>apply sum_congr rfl <;>intro i _ <;>ring
    · apply sum_congr rfl;intro i _;ring
  · norm_num [p,q]
#print axioms value
end
end AdS4CFT3.MellinEinsteinEndpoint
