import AdS4CFT3.RenyiDiskJacobi
/-! # Holographic shape Hessian of the disk from a renormalized RT area
The perimeter is evaluated on exactly the same cutoff curve as the area,
including the value of the actual Jacobi profile there. The real number n
will be a nonnegative integer on periodic Fourier harmonics. The angular
integral ∫cos²(nφ)dφ=π for nonzero integer n is separated out of per-mode energies. -/
noncomputable section
namespace AdS4CFT3.Renyi.Disk
open Real Filter Set
open scoped Topology
/-- Euclidean spatial AdS on the time-symmetric slice. Tangents are
computed in (z,ρ,φ), for z=e^u x and ρ=e^u√(1-x²). The common scale e^u
cancels in the hyperbolic inner product. a=u_x, b=u_φ. -/
def gxx(x a:ℝ):=((1+x*a)^2+(sqrt (1-x^2)*a-x/sqrt (1-x^2))^2)/x^2
def gxφ(x a b:ℝ):=((1+x*a)*(x*b)+(sqrt (1-x^2)*a-x/sqrt (1-x^2))*(sqrt (1-x^2)*b))/x^2
def gφφ(x b:ℝ):=((x*b)^2+(sqrt (1-x^2)*b)^2+(1-x^2))/x^2
def grad(x a b:ℝ):=(1-x^2)*a^2+b^2/(1-x^2)
lemma metric {x:ℝ}(hx:0<x)(h1:x<1)(a b:ℝ):
    gxx x a=(a^2+1/(1-x^2))/x^2 ∧ gxφ x a b=a*b/x^2 ∧ gφφ x b=(1-x^2+b^2)/x^2:=by
  have h:=gap hx.le h1
  set S:=sqrt (1-x^2) with eqS
  have sq:S^2=1-x^2:=sq_sqrt h.le
  have nz:S≠0:=(sqrt_pos.mpr h).ne'
  unfold gxx gxφ gφφ;rw [←eqS]
  have x2:x^2=1-S^2:=by linarith
  constructor
  · apply congrArg (fun t:ℝ=>t/x^2);rw [←sq];field_simp [nz];ring_nf;rw [x2];ring
  constructor
  · apply congrArg (fun t:ℝ=>t/x^2);field_simp [nz];ring_nf;rw [x2];ring
  · apply congrArg (fun t:ℝ=>t/x^2);ring_nf;rw [x2];ring
lemma determinant {x:ℝ}(hx:0<x)(h1:x<1)(a b:ℝ):
    gxx x a*gφφ x b-(gxφ x a b)^2=(1+grad x a b)/x^4:=by
  obtain ⟨X,Y,Z⟩:=metric hx h1 a b;rw [X,Y,Z,grad];field_simp [hx.ne',(gap hx.le h1).ne'] <;> ring
lemma grad_nonneg {x:ℝ}(h0:0≤x)(h1:x<1)(a b:ℝ):0≤grad x a b:=by
  unfold grad;have h:=gap h0 h1;positivity
def areaDensity(x a b ε:ℝ):=sqrt (gxx x (ε*a)*gφφ x (ε*b)-(gxφ x (ε*a) (ε*b))^2)
def lengthDensity(x b ε:ℝ):=sqrt (gφφ x (ε*b))
lemma area_eval {x:ℝ}(hx:0<x)(h1:x<1)(a b ε:ℝ):
    areaDensity x a b ε=sqrt (1+ε^2*grad x a b)/x^2:=by
  unfold areaDensity;rw [determinant hx h1,show grad x (ε*a) (ε*b)=ε^2*grad x a b by unfold grad;ring]
  rw [Real.sqrt_div (by have:=grad_nonneg hx.le h1 a b;positivity),show x^4=(x^2)^2 by ring,sqrt_sq (sq_nonneg x)]
lemma length_eval {x:ℝ}(hx:0<x)(h1:x<1)(b ε:ℝ):
    lengthDensity x b ε=sqrt (1-x^2+ε^2*b^2)/x:=by
  unfold lengthDensity;rw [(metric hx h1 0 (ε*b)).2.2,Real.sqrt_div (by have:=gap hx.le h1; positivity),sqrt_sq hx.le];ring_nf
lemma sqrtJet {d v:ℝ}(hd:0<d)(hv:0≤v):
    Tendsto (fun t:ℝ=>(sqrt (d+t^2*v)-sqrt d)/t^2) (𝓝[≠] 0) (𝓝 (v/(2*sqrt d))):=by
  have cc:ContinuousAt (fun t:ℝ=>sqrt (d+t^2*v)+sqrt d) 0:=by fun_prop
  have e:sqrt (d+(0:ℝ)^2*v)+sqrt d=2*sqrt d:=by simp;ring
  have l:=tendsto_const_nhds (x:=v) (f:=𝓝[≠] (0:ℝ))
  have D:=cc.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ));rw [e] at D
  apply (l.div D (mul_ne_zero (by norm_num) (sqrt_pos.mpr hd).ne')).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have t0:t≠0:=ht;have y:0<d+t^2*v:=by positivity
  have z:0<sqrt (d+t^2*v)+sqrt d:=by positivity
  apply (div_eq_div_iff z.ne' (pow_ne_zero 2 t0)).2
  calc v*t^2=(sqrt (d+t^2*v))^2-(sqrt d)^2:=by rw [sq_sqrt y.le,sq_sqrt hd.le];ring
       _=_:=by ring
theorem area_jet {x:ℝ}(hx:0<x)(h1:x<1)(a b:ℝ):
    Tendsto (fun ε=>(areaDensity x a b ε-areaDensity x a b 0)/ε^2) (𝓝[≠] 0)
      (𝓝 ((p x*a^2+w x*b^2)/2)):=by
  have j:=(sqrtJet (d:=1) (by norm_num) (grad_nonneg hx.le h1 a b)).div_const (x^2)
  rw [sqrt_one] at j;convert j using 1
  · ext ε;rw [area_eval hx h1,area_eval hx h1];simp only [zero_pow (by decide:2≠0),zero_mul,add_zero,sqrt_one];ring
  · congr 1;unfold p w grad;field_simp [hx.ne',(gap hx.le h1).ne'] <;> ring
theorem perimeter_jet {x:ℝ}(hx:0<x)(h1:x<1)(b:ℝ):
    Tendsto (fun ε=>(lengthDensity x b ε-lengthDensity x b 0)/ε^2) (𝓝[≠] 0)
      (𝓝 (b^2/(2*x*sqrt (1-x^2)))):=by
  have j:=(sqrtJet (d:=1-x^2) (gap hx.le h1) (sq_nonneg b)).div_const x
  convert j using 1
  · ext ε;rw [length_eval hx h1,length_eval hx h1];simp only [zero_pow (by decide:2≠0),zero_mul,add_zero];ring
  · congr 1;ring
/-- Twice the per-angular-normalization perimeter quadratic coefficient at the actual cutoff. -/
def perimeter(n x:ℝ):=n^2*(U n x)^2/(x*sqrt (1-x^2))
def numerator(n x:ℝ):=n*(n+x)*(1+n*x)-n^2*(1+n*x)^2/sqrt (1-x^2)
lemma numeratorD(n:ℝ):HasDerivAt (numerator n) (n-n^3) 0:=by
  have d:=hasDerivAt_id' (0:ℝ)
  have A:HasDerivAt (fun t:ℝ=>1+n*t) n 0:=by simpa using (d.const_mul n).const_add 1
  have S:=((d.fun_pow 2).const_sub 1).sqrt (by dsimp;norm_num)
  apply ((((d.const_add n).const_mul n).fun_mul A).fun_sub (((A.fun_pow 2).const_mul (n^2)).fun_div S (by norm_num))).congr_deriv
  norm_num;ring
lemma cutoff_formula(n:ℝ){x:ℝ}(hx:0<x)(h1:x<1):
    endFlux n x-perimeter n x=(B n x)^2*(numerator n x/x):=by
  unfold endFlux J perimeter U numerator;field_simp [hx.ne',(sqrt_pos.mpr (gap hx.le h1)).ne'] <;> ring
theorem finite_part(n:ℝ):
    Tendsto (fun x=>endFlux n x-perimeter n x) (𝓝[>] 0) (𝓝 (n-n^3)):=by
  have h:=(hasDerivAt_iff_tendsto_slope_left_right.mp (numeratorD n)).2
  have z:numerator n 0=0:=by simp [numerator];ring
  have k:_root_.slope (numerator n) 0=fun x=>numerator n x/x:=by funext x;rw [_root_.slope_def_field,z];ring
  rw [k] at h
  have c:=((BD n (x:=0) le_rfl (by norm_num)).continuousAt.pow 2).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have c':Tendsto (fun t:ℝ=>B n t^2) (𝓝[>] 0) (𝓝 1):=by
    convert c using 1;norm_num [B,ratio]
  have t:=c'.mul h;rw [one_mul] at t
  apply t.congr';filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with x hx h1
  exact (cutoff_formula n hx h1).symm
/-- Coefficient of ε² for a unit-amplitude real angular harmonic (∫Y²=π).
The 1/2 from the area Taylor series and the 1/(4G) from RT are explicit. -/
def rtCoefficient(n L G:ℝ):=π*L^2/(8*G)*(n-n^3)
theorem renormalized_RT(n L G:ℝ):
    Tendsto (fun x=>π*L^2/(8*G)*(endFlux n x-perimeter n x)) (𝓝[>] 0) (𝓝 (rtCoefficient n L G)):=by
  exact (finite_part n).const_mul _
end AdS4CFT3.Renyi.Disk
