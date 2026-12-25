import AdS4CFT3.D4FluxHalfBPSGroundDeterminant
import AdS4CFT3.D4FluxHalfBPSManyParticleNorm
import Mathlib.Order.Interval.Finset.Fin

/-! # Homogeneous full ground-state radial size density

The physical filled sea Slater determinant equals a Vandermonde of the
squared radii times the Gaussian. Including every radial rᵢdrᵢ gives
homogeneous exponent N+4·N(N−1)/2 before the N-dimensional coordinate
Jacobian. Their sum is exactly 2N², not N or 2N. This is the
ground-measure identity behind the complete size Laplace transform. -/
noncomputable section
namespace AdS4CFT3.D4FluxGroundM2SizeHomogeneity
open D4FluxHalfBPSRadialJacobian (Pair)
open D4FluxHalfBPSGroundDeterminant (vand factors pair_product)
open D4FluxHalfBPSSlaterSpectrum (V slater)
open D4FluxHalfBPSFermiSea (staircase)
open D4FluxHalfBPSRadialLaguerre (gaussian)
def reversedPair (N:ℕ):(Σj:Fin N,{i:Fin N // i<j})≃Pair N where
  toFun x:=⟨(x.2.val,x.1),x.2.property⟩
  invFun p:=⟨p.val.2,⟨p.val.1,p.property⟩⟩
  left_inv _:=rfl
  right_inv _:=rfl
theorem count (N:ℕ):Fintype.card (Pair N)=staircase N :=by
  rw [←Fintype.card_congr (reversedPair N),Fintype.card_sigma];unfold staircase
  apply Finset.sum_congr rfl;intro j _
  let I:{i:Fin N // i<j}≃↥(Finset.Iio j):=
    ⟨fun x=>⟨x.val,Finset.mem_Iio.mpr x.property⟩,fun x=>⟨x.val,Finset.mem_Iio.mp x.property⟩,fun _=>rfl,fun _=>rfl⟩
  rw [Fintype.card_congr I,Fintype.card_coe,Fin.card_Iio]
def degree (N:ℕ):ℕ:=N+4*Fintype.card (Pair N)
theorem dimension (N:ℕ):N+degree N=2*N^2 :=by
  have h:2*staircase N=N*(N-1):=by
    rw [staircase,Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) N,mul_comm,Finset.sum_range_id_mul_two]
  rw [degree,count];cases N with
  | zero=>simp [staircase]
  | succ n=>simp only [Nat.succ_sub_one] at h;calc
              _=2*(n+1)+2*(2*staircase (n+1)):=by ring
              _=_:=by rw [h];ring
def size {N:ℕ} (x:V N):ℝ:=∑i,(x i)^2
def jacobian {N:ℕ} (x:V N):ℝ:=(∏i,x i)*(factors N)^2*(vand x)^2
def density {N:ℕ} (ρ:ℝ) (x:V N):ℝ:=Real.exp (-ρ*size x)*jacobian x
theorem scale_size {N:ℕ} (s:ℝ) (x:V N):size (s • x)=s^2*size x :=by
  simp [size,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
theorem scale_vand {N:ℕ} (s:ℝ) (x:V N):vand (s • x)=(s^2)^Fintype.card (Pair N)*vand x:=by
  rw [pair_product,pair_product]
  have h (p:Pair N):((s • x) p.val.2)^2-((s • x) p.val.1)^2=
      s^2*((x p.val.2)^2-(x p.val.1)^2):=by simp [Pi.smul_apply,smul_eq_mul];ring
  simp_rw [h];rw [Finset.prod_mul_distrib];simp
theorem scale_jacobian {N:ℕ} (s:ℝ) (x:V N):jacobian (s • x)=s^degree N*jacobian x :=by
  rw [jacobian,scale_vand];unfold jacobian degree
  simp only [Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,pow_add,mul_pow,←pow_mul]
  rw [show 2*Fintype.card (Pair N)*2=4*Fintype.card (Pair N) by ring];ring
theorem scale_density {N:ℕ} (s:ℝ) (x:V N):density 1 (s • x)=s^degree N*density (s^2) x:=by
  rw [density,scale_size,scale_jacobian,density];norm_num;ring
theorem gaussians {N:ℕ} (x:V N):(∏i,gaussian ((x i)^2))^2=Real.exp (-size x):=by
  rw [←Finset.prod_pow];simp_rw [pow_two,D4FluxHalfBPSLaguerreMeasure.two_factors]
  rw [←Real.exp_sum];congr 1;unfold size;rw [Finset.sum_neg_distrib];simp [pow_two]
theorem original {N:ℕ} (x:V N):
    (∏i,x i)*slater (fun i:Fin N=>i.val) x*slater (fun i:Fin N=>i.val) x=density 1 x :=by
  rw [D4FluxHalfBPSGroundDeterminant.ground]
  unfold density jacobian;rw [neg_one_mul,←gaussians];ring
end AdS4CFT3.D4FluxGroundM2SizeHomogeneity
#print axioms AdS4CFT3.D4FluxGroundM2SizeHomogeneity.original
