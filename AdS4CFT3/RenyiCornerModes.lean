import AdS4CFT3.RenyiDiskModes
/-! # Full circle Hessian for actual finite Fourier curves, including the zero mode
Distinct modes are orthogonal in the *double-angle* shape integral, before
the singular Abel limit. Thus a cusp can be approached by genuine smooth
curves and not by summing an unproved mode ansatz. -/
noncomputable section
namespace AdS4CFT3.Renyi.Disk.Fourier
open AddCircle MeasureTheory Filter Complex Set
open scoped ComplexConjugate Topology
def wave(k:ℤ)(a b:ℂ)(t:T):ℂ:=a*ch k t+b*ch (-k) t
lemma waveC(k:ℤ)(a b:ℂ):Continuous (wave k a b):=(continuous_const.mul (ch_cont k)).add (continuous_const.mul (ch_cont (-k)))
lemma harmonicC(k:ℤ)(c:ℂ):Continuous (harmonic k c):=(waveC k c (conj c)).div_const 2
lemma waveMean {k:ℤ}(hk:k≠0)(a b:ℂ):(∫t:T,wave k a b t ∂haarAddCircle)=0:=by
  simpa [wave] using mean3 hk a b 0
lemma cross {n m:ℕ}(h:n≠m)(c d:ℂ)(u:T):
    (∫t:T,harmonic n c t*harmonic m d (t+u) ∂haarAddCircle)=0:=by
  let k:ℤ:=(n:ℤ)+(m:ℤ);let j:ℤ:=(n:ℤ)-(m:ℤ)
  have kn:k≠0:=by dsimp [k];omega
  have jn:j≠0:=by dsimp [j];omega
  let a:=c*d*ch (m:ℤ) u
  let b:=conj c*conj d*ch (-(m:ℤ)) u
  let e:=c*conj d*ch (-(m:ℤ)) u
  let f:=conj c*d*ch (m:ℤ) u
  have eq(t:T):harmonic n c t*harmonic m d (t+u)=(1/4:ℂ)*(wave k a b t+wave j e f t):=by
    dsimp [harmonic,wave,k,j,a,b,e,f];simp only [ch_shift,sub_eq_add_neg,neg_add,neg_neg,mulCh];ring
  simp_rw [eq];rw [integral_const_mul,integral_add ((waveC ..).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((waveC ..).integrable_of_hasCompactSupport (.of_compactSpace _)),waveMean kn,waveMean jn];ring
def curve(s:Finset ℕ)(c:ℕ→ℂ)(t:T):ℂ:=∑n∈s,harmonic n (c n) t
def auto(n:ℕ)(c:ℂ)(u:T):ℂ:=∫t:T,harmonic n c t*harmonic n c (t+u) ∂haarAddCircle
def pairCurve(a:ℝ)(s:Finset ℕ)(c:ℕ→ℂ):ℂ:=(2*(Real.pi:ℂ))^2*∫u:T,evenKernel a u*
    (∫t:T,curve s c t*curve s c (t+u) ∂haarAddCircle) ∂haarAddCircle
lemma autoC(n:ℕ)(c:ℂ):Continuous (auto n c):=by
  by_cases e:n=0
  · subst n;have id:auto 0 c=fun _:T=>((c+conj c)/2)^2:=by funext t;simp [auto,harmonic,ch,AddCircle.fourier_zero,pow_two]
    rw [id];exact continuous_const
  · have k:(n:ℤ)≠0:=by exact_mod_cast e
    have id:auto n c=fun t:T=>c*conj c/4*(ch (n:ℤ) t+ch (-(n:ℤ)) t):=funext (correlation k c)
    rw [id];exact continuous_const.mul ((ch_cont _).add (ch_cont _))
theorem diagonal(s:Finset ℕ)(c:ℕ→ℂ)(u:T):
    (∫t:T,curve s c t*curve s c (t+u) ∂haarAddCircle)=∑n∈s,auto n (c n) u:=by
  let term:=fun (n m:ℕ)(t:T)=>harmonic n (c n) t*harmonic m (c m) (t+u)
  have I(n m:ℕ):Integrable (term n m) haarAddCircle:=((harmonicC ..).mul ((harmonicC ..).comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have eq(t:T):curve s c t*curve s c (t+u)=∑n∈s,∑m∈s,term n m t:=by simp [curve,term,Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm]
  simp_rw [eq]
  rw [integral_finsetSum s (fun n _=>integrable_finsetSum s (fun m _=>I n m))]
  apply Finset.sum_congr rfl;intro n hn
  rw [integral_finsetSum s (fun m _=>I n m),Finset.sum_eq_single n]
  · rfl
  · intro m _ hmn;exact cross (Ne.symm hmn) (c n) (c m) u
  · exact fun h=>(h hn).elim
theorem finite_projection {a:ℝ}(ha:0≤a)(h1:a<1)(s:Finset ℕ)(c:ℕ→ℂ):
    pairCurve a s c=∑n∈s,paired a n (c n):=by
  unfold pairCurve;simp_rw [diagonal,Finset.mul_sum]
  have i(n:ℕ):Integrable (fun u:T=>evenKernel a u*auto n (c n) u) haarAddCircle:=
    ((evenC ha h1).mul (autoC n (c n))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum s (fun n _=>i n),Finset.mul_sum];rfl
end AdS4CFT3.Renyi.Disk.Fourier
