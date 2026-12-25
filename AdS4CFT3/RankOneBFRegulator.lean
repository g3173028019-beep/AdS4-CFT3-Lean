import AdS4CFT3.RankOneBFHaar
/-! A finite, positive Fejér regulator for the common integer magnetic flux.
Its character multipliers are finite triangle counts, not a distributional
delta identity. -/
noncomputable section
namespace AdS4CFT3.RankOneBF
open MeasureTheory Complex Filter
open scoped BigOperators Topology ComplexConjugate

def bin (M d:ℕ):ℂ:=∑a∈Finset.range M,∑b∈Finset.range M,if b=a+d then 1 else 0
theorem bin_count (M d:ℕ):bin M d=((M-d:ℕ):ℂ):=by
  unfold bin
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  have h:(Finset.range M).filter (fun a=>a+d<M)=Finset.range (M-d):=by ext a;simp;omega
  rw [←Finset.sum_filter,h];simp
def diagonalCount (M:ℕ) (q:ℤ):ℂ:=∑a∈Finset.range M,∑b∈Finset.range M,if (b:ℤ)-a=q then 1 else 0
theorem diagonal_count (M:ℕ) (q:ℤ):diagonalCount M q=((M-q.natAbs:ℕ):ℂ):=by
  unfold diagonalCount;rcases q with d|d
  · change _=((M-d:ℕ):ℂ)
    rw [←bin_count];unfold bin
    apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
    change (if (b:ℤ)-a=(d:ℤ) then (1:ℂ) else 0)=(if b=a+d then 1 else 0)
    split_ifs <;>first | rfl | omega
  · simp only [Int.natAbs_negSucc];rw [←bin_count,Finset.sum_comm];unfold bin
    apply Finset.sum_congr rfl;intro b _;apply Finset.sum_congr rfl;intro a _
    split_ifs <;>first | rfl | omega

def modes (k M:ℕ) (t:T):ℂ:=∑a∈Finset.range (M+1),ch (k*a:ℤ) t
def fejer (k M:ℕ) (u t:T):ℝ:=((M:ℝ)+1)⁻¹*‖modes k M (t-u)‖^2
theorem positive_kernel (k M:ℕ) (u t:T):0≤fejer k M u t:=by unfold fejer;positivity
theorem cont_kernel (k M:ℕ) (u:T):Continuous (fejer k M u):=by
  unfold fejer modes;fun_prop
theorem finite_flux_sum (k M:ℕ) (u t:T):(fejer k M u t:ℂ)=
    ((M:ℂ)+1)⁻¹*∑a∈Finset.range (M+1),∑b∈Finset.range (M+1),ch (k*((a:ℤ)-b)) (t-u):=by
  unfold fejer;rw [Complex.ofReal_mul,Complex.sq_norm,←Complex.mul_conj];push_cast
  unfold modes;rw [map_sum,Finset.sum_mul];simp_rw [Finset.mul_sum,←AddCircle.fourier_neg,←AddCircle.fourier_add]
  simp only [mul_sub,sub_eq_add_neg,mul_add,mul_neg,ch]
def project (k M:ℕ) (u:T) (f:C(T,ℂ)):ℂ:=∫t:T,(fejer k M u t:ℂ)*f t ∂μ

theorem shift_mode_integral (j n:ℤ) (u:T):
    (∫t:T,ch j (t-u)*ch n t ∂μ)=if n+j=0 then ch n u else 0:=by
  have id (t:T):ch j (t-u)*ch n t=ch (n+j) t*ch (-j) u:=by rw [ch_sub,AddCircle.fourier_add];ring
  simp_rw [id];rw [integral_mul_const,ch_mean]
  split_ifs with h
  · have e:n= -j:=by omega
    simp [e]
  · simp
theorem project_character_expand (k M:ℕ) (u:T) (n:ℤ):project k M u (ch n)=
    ((M:ℂ)+1)⁻¹*∑a∈Finset.range (M+1),∑b∈Finset.range (M+1),
      if n+k*((a:ℤ)-b)=0 then ch n u else 0:=by
  unfold project;simp_rw [finite_flux_sum,mul_assoc,Finset.sum_mul];rw [integral_const_mul]
  rw [integral_finsetSum];rotate_left
  · intro a _;apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  congr 1;apply Finset.sum_congr rfl;intro a _
  rw [integral_finsetSum];rotate_left
  · intro b _;apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _);fun_prop
  simp_rw [shift_mode_integral]
theorem divisible_multiplier (k M:ℕ) [NeZero k] (u:T) (q:ℤ):
    project k M u (ch (k*q))=(((M+1-q.natAbs:ℕ):ℂ)/((M:ℂ)+1))*ch (k*q) u:=by
  rw [project_character_expand,←diagonal_count]
  have nz:(k:ℤ)≠0:=by exact_mod_cast NeZero.ne k
  have eqn (a b:ℕ):((k:ℤ)*q+k*((a:ℤ)-b)=0)↔(b:ℤ)-a=q:=by
    rw [←mul_add,mul_eq_zero];constructor
    · rintro (e|e);exact (nz e).elim;omega
    · intro e;right;omega
  simp_rw [eqn]
  rw [show ∀x y z:ℂ,x/y*z=y⁻¹*(x*z) by intros;ring];unfold diagonalCount;simp only [Finset.sum_mul,ite_mul,one_mul,zero_mul]
theorem nondivisible_multiplier (k M:ℕ) (u:T) (n:ℤ) (hn:¬(k:ℤ)∣n):
    project k M u (ch n)=0:=by
  rw [project_character_expand]
  have e (a b:ℕ):n+k*((a:ℤ)-b)≠0:=by intro z;apply hn;exact ⟨(b:ℤ)-a,by linear_combination z⟩
  simp [e]
theorem unit_mass (k M:ℕ) [NeZero k] (u:T):(∫t:T,fejer k M u t ∂μ)=1:=by
  have e:=divisible_multiplier k M u 0
  simp only [mul_zero,Int.natAbs_zero,Nat.sub_zero,Nat.cast_add,Nat.cast_one,ch,AddCircle.fourier_zero,project,mul_one] at e
  have nz:((M:ℂ)+1)≠0:=by exact_mod_cast (show (M:ℕ)+1≠0 by omega)
  rw [div_self nz,integral_complex_ofReal] at e;exact_mod_cast e
theorem triangle_limit (d:ℕ):Tendsto (fun M:ℕ=>((M+1-d:ℕ):ℂ)/((M:ℂ)+1)) atTop (𝓝 1):=by
  have h:Tendsto (fun M:ℕ=>((M:ℝ)+1)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have t:=(tendsto_const_nhds (x:=(1:ℂ))).sub ((tendsto_const_nhds (x:=(d:ℂ))).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h))
  apply Filter.Tendsto.congr' _ (show Tendsto (fun M:ℕ=>(1:ℂ)-(d:ℂ)*(((M:ℝ)+1)⁻¹:ℝ)) atTop (𝓝 1) by simpa using t)
  filter_upwards [eventually_ge_atTop d] with M hM
  rw [Nat.cast_sub (by omega :d≤M+1)];push_cast
  have nz:((M:ℂ)+1)≠0:=by exact_mod_cast (show (M:ℕ)+1≠0 by omega)
  field_simp [nz]
theorem mode_limit (k:ℕ) [NeZero k] (u:T) (n:ℤ):
    Tendsto (fun M=>project k M u (ch n)) atTop (𝓝 (rootMean k u (ch n))):=by
  rw [mean_character];by_cases h:(k:ℤ)∣n
  · obtain ⟨q,rfl⟩:=h;rw [if_pos (dvd_mul_right _ _)]
    simp_rw [divisible_multiplier];simpa using (triangle_limit q.natAbs).mul (tendsto_const_nhds (x:=ch ((k:ℤ)*q) u))
  · rw [if_neg h];simp_rw [nondivisible_multiplier k _ u n h];exact tendsto_const_nhds
end AdS4CFT3.RankOneBF
#print axioms AdS4CFT3.RankOneBF.mode_limit
#print axioms AdS4CFT3.RankOneBF.finite_flux_sum
