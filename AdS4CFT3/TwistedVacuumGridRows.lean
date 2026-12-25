import AdS4CFT3.TwistedVacuumMesh
import AdS4CFT3.TwistedVacuumComparator
/-! # All-row error including missing boundary neighbours
For a uniformly spaced finite cloud each complete frozen row equals twice
the corresponding half-line mass divided by the mesh, up to its diagonal,
quadrature and its two exponentially localized endpoint defects. The
aggregate estimate is uniform even for row-dependent kernels. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set MeasureTheory
def gridGap {N:ℕ}(h:ℝ)(i j:Fin N):ℝ:=|(j:ℝ)-(i:ℝ)| * h
theorem grid_row {N:ℕ}(f:ℝ→ℝ)(h:ℝ)(i:Fin N):
    (∑j:Fin N,f (gridGap h i j))=f 0+armSum f h i+armSum f h i.rev:=by
  let ix:ℕ:=i;let k:ℕ:=i.rev
  have n:N=(ix+1)+k:=by dsimp [ix,k];have:=i.isLt;omega
  let g:=fun j:ℕ=>f (|(j:ℝ)-(ix:ℝ)| * h)
  have L:(∑j∈range ix,g j)=armSum f h ix:=by
    rw [←sum_range_reflect g ix];apply sum_congr rfl;intro l hl
    have lx : l < ix :=mem_range.mp hl;have pos : 1 ≤ ix :=by omega
    dsimp [g]
    have cv:((ix-1-l:ℕ):ℝ)=(ix:ℝ)-1-l:=by rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];norm_num
    rw [cv,abs_of_nonpos (by have q:=Nat.cast_nonneg (α:=ℝ) l;linarith)]
    congr 1 <;>ring
  have R:(∑j∈range k,g (ix+1+j))=armSum f h k:=by
    apply sum_congr rfl;intro l _;dsimp [g];push_cast
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) l])]
    congr 1 <;>ring
  have D:g ix=f 0:=by simp [g]
  change (∑j:Fin N,g j)=f 0+armSum f h ix+armSum f h k
  rw [Fin.sum_univ_eq_sum_range g N];conv_lhs=>rw [n,sum_range_add,sum_range_succ]
  rw [L,D,R];ring
theorem grid_row_error {N:ℕ}{f d:ℝ→ℝ}{C h:ℝ}(cp:0≤C)(hp:0<h)(D:∀x,HasDerivAt f (d x) x)
    (v:∀x,|f x|≤C*Real.exp (-x))(b:∀x,|d x|≤C*Real.exp (-x))(i:Fin N):
    |h*(∑j:Fin N,f (gridGap h i j))-2*(∫s:ℝ in Ioi 0,f s)|
    ≤3*h*C+C*Real.exp (-((i:ℝ)*h))+C*Real.exp (-((i.rev:ℝ)*h)):=by
  let M:=∫s:ℝ in Ioi 0,f s
  have l:=arm_infty_error cp hp D v b i;have r:=arm_infty_error cp hp D v b i.rev
  have a:|h*f 0|≤h*C:=by rw [abs_mul,abs_of_pos hp];apply mul_le_mul_of_nonneg_left _ hp.le;simpa using v 0
  rw [grid_row];change |h*(f 0+armSum f h i+armSum f h i.rev)-2*M|≤_
  rw [show h*(f 0+armSum f h i+armSum f h i.rev)-2*M=h*f 0+(h*armSum f h i-M)+(h*armSum f h i.rev-M) by ring]
  change |h*armSum f h i-M|≤_ at l;change |h*armSum f h i.rev-M|≤_ at r
  linarith [abs_add_le (h*f 0) (h*armSum f h i-M),abs_add_le (h*f 0+(h*armSum f h i-M)) (h*armSum f h i.rev-M)]
private theorem end_sum (N:ℕ){h:ℝ}(hp:0<h):(∑i:Fin N,Real.exp (-((i:ℝ)*h)))≤1+1/h:=by
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>Real.exp (-((i:ℝ)*h))) N];cases N with
  | zero=>simp;positivity
  | succ n=>
    rw [sum_range_succ'];simp only [Nat.cast_zero,zero_mul,neg_zero,Real.exp_zero,Nat.cast_succ]
    have m:=(mesh_bounds (b:=1) (h:=h) (by norm_num) hp n).2;rw [mesh_as_exponentials] at m
    have e(j:ℕ):-1*h*(j+1)= -(((j:ℝ)+1)*h):=by ring
    simp_rw [e] at m;simp only [div_one] at m
    have z:(∑j∈range n,Real.exp (-(((j:ℝ)+1)*h)))≤1/h:=by apply (le_div_iff₀ hp).mpr;linarith
    linarith
theorem grid_total_error {N:ℕ}{f d:Fin N→ℝ→ℝ}{C h:ℝ}(cp:0≤C)(hp:0<h)(D:∀i x,HasDerivAt (f i) (d i x) x)
    (v:∀i x,|f i x|≤C*Real.exp (-x))(b:∀i x,|d i x|≤C*Real.exp (-x)):
    (∑i:Fin N,|h*(∑j:Fin N,f i (gridGap h i j))-2*(∫s:ℝ in Ioi 0,f i s)|)≤3*h*C*N+2*C*(1+1/h):=by
  have H:=sum_le_sum (s:=univ) (fun i _=>grid_row_error cp hp (D i) (v i) (b i) i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at H
  have rev:(∑i:Fin N,Real.exp (-((i.rev:ℝ)*h)))=∑i:Fin N,Real.exp (-((i:ℝ)*h)):=Equiv.sum_comp Fin.revPerm (fun i:Fin N=>Real.exp (-((i:ℝ)*h)))
  rw [rev] at H;linarith [mul_le_mul_of_nonneg_left (end_sum N hp) cp]
#print axioms grid_total_error
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

