import AdS4CFT3.D4FluxAbelianIndexGauss
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # All-order charge conjugation of the physical monopole index

The two orientations interchange the positive and negative SU(2)
flavors, including the *opposite* flavor carried by each Pauli
fermion. The oscillator determinant is invariant on reversing
the relative gauge holonomy while interchanging the two flavor
Cartans. Haar projection consequently exchanges m and −m. It
also vanishes unless d≡km mod 2: the index has integer spacing
above its half-integral matter charge, at every derivative level. -/
noncomputable section
namespace AdS4CFT3.D4FluxAbelianChargeConjugation
open MeasureTheory
open RankOneBF (T μ ch ch_neg)
open D4FluxAbelianAllOrderFock
open D4FluxAbelianIndexOneLoop (amp kind line range_line determinant shell)
open D4FluxAbelianIndexGauss (index relative fixed_sector)
def flip {d:ℕ}:Local d≃Local d where
  toFun a:=(!a.1,a.2)
  invFun a:=(!a.1,a.2)
  left_inv a:=by cases a;simp
  right_inv a:=by cases a;simp
theorem flipped {d:ℕ} (a:Local d) (r s:ℂ) (x:T):
    amp (includeAtom (flip a)) r s x=amp (includeAtom a) s r (-x) := by
  rcases a with ⟨o,f,c,n⟩
  cases o <;>cases f <;>cases c <;>simp [amp,kind,flav,charge1,includeAtom,fermion,flip,ch_neg]
theorem contribution {d:ℕ} (a:Local d) (r s:ℂ) (x:T):
    line (flip a) r s x=line a s r (-x) := by
  rw [range_line,range_line];simp only [flipped]
  rfl
theorem one_loop (d:ℕ) (r s:ℂ) (x:T):determinant d r s x=determinant d s r (-x) := by
  unfold determinant
  rw [←Equiv.prod_comp (flip (d:=d)) (fun a=>line a r s x)]
  simp only [contribution]
theorem symmetry (d k:ℕ) (m:ℤ) (r s:ℂ):
    index d k m r s=index d k (-m) s r := by
  rw [←fixed_sector,←fixed_sector];unfold relative
  have pt (t:T):ch ((k:ℤ)*m) (-t)*(determinant d r s (-(-t))).coeff d=
      ch ((k:ℤ)*(-m)) t*(determinant d s r (-t)).coeff d:=by
    rw [ch_neg,neg_neg,one_loop d r s t,mul_neg]
  have expand (t:T): ch ((k:ℤ)*m) t*(determinant d r s (-t)).coeff d=
      ∑v∈shell d,(sign v*spin r s v)*ch ((k:ℤ)*m+ -electric v) t:=by
    rw [D4FluxAbelianIndexOneLoop.coefficient,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro v _;rw [ch_neg,AddCircle.fourier_add];ring
  have I (q:ℤ) (c:ℂ):Integrable (fun t:T=>c*ch q t) μ:=(ch q).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) |>.const_mul c
  simp_rw [←pt,expand,ch_neg]
  rw [integral_finsetSum _ (fun v _=>I _ _),integral_finsetSum _ (fun v _=>I _ _)]
  apply Finset.sum_congr rfl;intro v _;rw [integral_const_mul,integral_const_mul,RankOneBF.ch_mean,RankOneBF.ch_mean];simp only [neg_eq_zero]
theorem even_atom (a:Atom):(2:ℤ)∣(deg a:ℤ)-charge1 a := by
  rcases a with ⟨o,f,c,n⟩;cases o <;>cases f <;>simp [deg,charge1,fermion] <;>omega
theorem even_state {d:ℕ} (v:State d): (2:ℤ)∣(degree v:ℤ)-electric v := by
  unfold degree electric;push_cast;rw [←Finset.sum_sub_distrib];apply Finset.dvd_sum
  intro a _;rw [←mul_sub];exact dvd_mul_of_dvd_right (even_atom _) _
theorem forbidden (d k:ℕ) (m:ℤ) (r s:ℂ) (h:¬(2:ℤ)∣(d:ℤ)-(k:ℤ)*m):index d k m r s=0 := by
  unfold index;apply Finset.sum_eq_zero;intro v hv
  have deg:degree v=d:=(Finset.mem_filter.mp hv).2
  have ne:electric v≠(k:ℤ)*m:=by intro q;apply h;simpa [←q,←deg] using even_state v
  simp [ne]
end AdS4CFT3.D4FluxAbelianChargeConjugation
#print axioms AdS4CFT3.D4FluxAbelianChargeConjugation.symmetry
