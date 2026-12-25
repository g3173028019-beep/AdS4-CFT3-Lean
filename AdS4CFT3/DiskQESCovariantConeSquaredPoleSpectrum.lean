import AdS4CFT3.DiskQESCovariantConePoissonSpectrum

/-!
# Complete angular transfer function of the physical null-cone Dirichlet kernel

Testing the periodic drift against every sine/cosine mode changes the
ordinary Poisson decay rⁿ to (1+nt)rⁿ. In particular the n=1
coefficient is √(1−t²); the n=0 coefficient remains exactly one.
This follows from the *integral operator* at arbitrary finite depth,
rather than assuming it agrees with the separated Jacobi solution.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel.Spectrum

def tested (t : ℝ) (n : ℕ) (x : ℝ) := 2*drift t x*probe (n+1) x
def testedSlope (t : ℝ) (n : ℕ) (x : ℝ) :=
  2*(bulk t x*probe (n+1) x-simple t x*probe (n+1) x)+(-((n:ℝ)+1)*lat t)*
    (simple t x*probe n x-simple t x*probe (n+2) x)

theorem drift_factored (t x : ℝ) : drift t x=lat t*sin x*simple t x := by unfold drift simple; ring

theorem tested_jet {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℕ) (x : ℝ) :
    HasDerivAt (tested t n) (testedSlope t n x) x := by
  have C:=(((hasDerivAt_id' x).const_mul ((n+1:ℕ):ℝ)).cos)
  apply (((drift_jet T x).const_mul 2).fun_mul C).congr_deriv
  have N:=(neighbors n x).2
  unfold testedSlope; rw [←mul_sub,N,drift_factored]
  change _=2*(bulk t x*cos (((n+1:ℕ):ℝ)*x)-simple t x*cos (((n+1:ℕ):ℝ)*x))+_
  push_cast; ring

theorem mean_minus {f g : ℝ→ℝ} (F : Continuous f) (G : Continuous g) :
    meanRim (fun x=>f x-g x)=meanRim f-meanRim g := by
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using mean_linear F G 1 (-1)

theorem enhanced_moments {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℕ) :
    2*(moment (bulk t) (n+1)-moment (simple t) (n+1))=
      ((n:ℝ)+1)*lat t*(moment (simple t) n-moment (simple t) (n+2)) := by
  let f:=fun (k:ℕ) x=>bulk t x*probe k x
  let g:=fun (k:ℕ) x=>simple t x*probe k x
  have F (k:ℕ) : Continuous (f k) := (bulk_cont T).mul (probe_cont k)
  have G (k:ℕ) : Continuous (g k) := (simple_cont T).mul (probe_cont k)
  have C : Continuous (testedSlope t n) := (((F _).sub (G _)).const_mul 2).add
    (((G n).sub (G (n+2))).const_mul (-((n:ℝ)+1)*lat t))
  have D:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:= -π) (b:=π)
    (fun x _=>tested_jet T n x) (C.intervalIntegrable (μ:=volume) ..)
  have Z : meanRim (testedSlope t n)=0 := by
    unfold meanRim; rw [D]; simp [tested,drift,sin_pi]
  change meanRim (fun x=>2*(f (n+1) x-g (n+1) x)+(-((n:ℝ)+1)*lat t)*(g n x-g (n+2) x))=0 at Z
  rw [mean_linear (f:=fun x=>f (n+1) x-g (n+1) x) (g:=fun x=>g n x-g (n+2) x) ((F _).sub (G _)) ((G n).sub (G (n+2))),
    mean_minus (F _) (G _),mean_minus (G n) (G (n+2))] at Z
  change 2*(meanRim (f (n+1))-meanRim (g (n+1)))=((n:ℝ)+1)*lat t*(meanRim (g n)-meanRim (g (n+2)))
  linarith only [Z]

theorem true_transfer {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℕ) :
    moment (bulk t) n=(1+(n:ℝ)*t)*attenuation t^n := by
  cases n with
  | zero => simpa only [moment,probe,Nat.cast_zero,zero_mul,cos_zero,mul_one,pow_zero,add_zero] using bulk_mass T
  | succ n =>
    have E:=enhanced_moments T n
    simp_rw [simple_multipliers T] at E
    rw [pow_add (attenuation t) n 2,pow_succ] at E
    rw [Nat.cast_succ,pow_succ]
    have M:=(attenuation_laws T).2.2.2
    linear_combination (norm:=ring_nf) E/2 + (((n:ℝ)+1)*(attenuation t)^n/2)*M

theorem transfer_is_regular_mode {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℕ) :
    moment (bulk t) n=Renyi.Disk.U (n:ℝ) t := by
  rw [true_transfer T]; unfold Renyi.Disk.U Renyi.Disk.B
  have A:=attenuation_laws T; have z : 0<1+t:=by linarith only [T.1]
  have R : Renyi.Disk.ratio t=attenuation t^2 := by
    unfold Renyi.Disk.ratio attenuation; field_simp [z.ne']; nlinarith only [(lat_data T).2.2]
  rw [R,←Real.rpow_natCast_mul A.1.le,show ((2:ℕ):ℝ)*((n:ℝ)/2)=(n:ℝ) by ring,Real.rpow_natCast]; ring

#print axioms enhanced_moments
#print axioms transfer_is_regular_mode
end AdS4CFT3.DiskQES.ConeKernel.Spectrum
