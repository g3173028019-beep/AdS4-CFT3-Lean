import AdS4CFT3.HydroSpectralGlobalRNOptics
import AdS4CFT3.HydroDensityRNPassivity

/-!
# Global two-source RN boundary response and matching of the existing germ

Both spectral roots are defined explicitly on the entire positive real
momentum axis. Global axial and polar traces agree with the two actual
sourced project solutions on their common chart, including the chart
axes, where the equality concerns the same totalized response convention.
At strictly nonzero momentum/frequency the Robin sources are genuinely
nonzero; the resulting absorptive form is strictly positive definite.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN
open Mixed Sound
open Optical (vertex fraction)

def traceRoot (a : ℝ) := 3*(1+a)
def rootGap (a k : ℝ) := Real.sqrt ((traceRoot a)^2+16*a*k)
def rightRoot (a k : ℝ) := (traceRoot a+rootGap a k)/2
def leftRoot (a k : ℝ) := (traceRoot a-rootGap a k)/2

theorem root_pair {a k : ℝ} (ap : 0<a) (kp : 0≤k) :
    rightRoot a k+leftRoot a k=traceRoot a ∧ rightRoot a k*leftRoot a k= -(4*a*k) ∧
    0<rightRoot a k-leftRoot a k := by
  have T : 0<traceRoot a := by unfold traceRoot; positivity
  have D : 0<(traceRoot a)^2+16*a*k :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos T) (by positivity)
  have e : (rootGap a k)^2=(traceRoot a)^2+16*a*k := Real.sq_sqrt D.le
  have p : 0<rootGap a k := Real.sqrt_pos.mpr D
  unfold rightRoot leftRoot
  refine ⟨by ring,?_,?_⟩
  · linear_combination (norm:=ring) -e/4
  · linarith

theorem orientation {a k m n : ℝ} (ap : 0<a) (kp : 0≤k)
    (su : m+n=traceRoot a) (pr : m*n= -(4*a*k)) :
    (m=rightRoot a k ∧ n=leftRoot a k) ∨
    (n=rightRoot a k ∧ m=leftRoot a k) := by
  obtain ⟨s,p,_⟩ := root_pair ap kp
  have z : (m-rightRoot a k)*(m-leftRoot a k)=0 := by
    linear_combination (norm:=ring) m*su - m*s -pr+p
  rcases mul_eq_zero.mp z with r|l
  · left; exact ⟨sub_eq_zero.mp r,by linarith only [su,s,r]⟩
  · right; exact ⟨by linarith only [su,s,l],sub_eq_zero.mp l⟩

theorem axial_agreement {a k m : ℝ} (ha : a<3) {p : E} (hs : 0≤p.2.re)
    (U : IsUnit (S ha p)) (K0 : K a p.1=(k:ℂ)) (M0 : mix a p.1=(m:ℂ)) :
    source ha k m hs=src ha p ∧ normal ha k m hs=Double.Jsrc ha p := by
  have V0 : V a p=potential a k m := by unfold V potential; rw [K0,M0]
  have E : radial ha hs (potential a k m)=Hydro.Y ha p := by
    rw [←V0]; exact agrees_with_local ha hs U
  have tr : source ha k m hs=src ha p := by
    unfold source; rw [←radial_field ha hs _ (u:=0) (by norm_num),E]; rfl
  have f0 : current ha hs (potential a k m) 0=flux ha p 0 := by
    rw [current,E,←V0]
    exact (interior_flux ha hs (local_wave ha U) (u:=0) (by norm_num)).symm
  have uv : flux ha p 0=derivUV ha p := by
    simpa only [Planar.f0,Complex.ofReal_one,one_mul,derivUV] using
      (flux_eq ha U (u:=0) (by norm_num)).symm
  exact ⟨tr,by rw [normal,f0,uv,tr]; rfl⟩

theorem polar_agreement {a k m : ℝ} (ha : a<3) {p : E} (hs : 0≤p.2.re)
    (U : IsUnit (S ha p)) (K0 : K a p.1=(k:ℂ)) (M0 : mix a p.1=(m:ℂ)) :
    robin ha k m hs=ev ha p ∧ numerator ha k m hs=W ha p 0 ∧
      master ha k m hs=mode ha p := by
  obtain ⟨so,jn⟩ := axial_agreement ha hs U K0 M0
  have b : beta a p=(Optical.B k m:ℂ) := by unfold beta Optical.B; rw [K0,M0]; push_cast; rfl
  have e : robin ha k m hs=ev ha p := by rw [robin,so,jn,ev,K0,b]
  have w : numerator ha k m hs=W ha p 0 := by
    rw [numerator,so,jn,W0 ha U,b,K0,M0]; push_cast; rfl
  exact ⟨e,w,by rw [master,mode,e,w]⟩

def row {a : ℝ} (ha : a<3) (k m n ν : ℝ) {s : ℂ} (hs : 0≤s.re) (u v : Source) :=
  ((n*vertex m ν u*vertex m ν v/(ν^2*(m-n)):ℝ):ℂ)*master ha k m hs-
    ((m*vertex n ν u*vertex n ν v/(ν^2*(m-n)):ℝ):ℂ)*master ha k n hs

theorem row_swap {a : ℝ} (ha : a<3) (k m n ν : ℝ) {s : ℂ} (hs : 0≤s.re) (u v : Source) :
    row ha k n m ν hs u v=row ha k m n ν hs u v := by
  unfold row
  rw [show n-m= -(m-n) by ring,mul_neg,div_neg,div_neg]
  push_cast; ring

def boundary {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q ω : ℝ) :=
  row ha (q^2) (rightRoot a (q^2)) (leftRoot a (q^2)) ν (realAxis ω) u v

private theorem master_time {a : ℝ} (ha : a<3) (k m : ℝ) {s t : ℂ}
    (hs : 0≤s.re) (ht : 0≤t.re) (e : s=t) : master ha k m hs=master ha k m ht := by
  subst t; rfl

theorem row_agrees {a k m n ν ω : ℝ} (ap : 0<a) (ha : a<3) {p : E}
    (R : Optical.RealData a p k m ω) (C : Optical.RealData a (Double.other a p) k n ω)
    (U : IsUnit (S ha p)) (O : IsUnit (S ha (Double.other a p)))
    (dif : m-n≠0) (vn : ν≠0) (u v : Source) :
    row ha k m n ν (realAxis ω) u v=Optical.pairing ha p ν u v := by
  have hs : 0≤p.2.re := by rw [R.freq]; exact realAxis ω
  have h₁ := (@polar_agreement a k m ha p hs U R.momentum R.mixing).2.2
  have h₂ := (@polar_agreement a k n ha (Double.other a p) hs O C.momentum C.mixing).2.2
  have t₁ : master ha k m (realAxis ω)=mode ha p :=
    (master_time ha k m (realAxis ω) hs R.freq.symm).trans h₁
  have t₂ : master ha k n (realAxis ω)=mode ha (Double.other a p) :=
    (master_time ha k n (realAxis ω) hs R.freq.symm).trans h₂
  have g : gap a p=((m-n:ℝ):ℂ) := by
    change mix a p.1-mix a (Double.other a p).1=_
    rw [R.mixing,C.mixing]; push_cast; rfl
  have cp : cplus a p=(m:ℂ) := R.mixing
  have cm : cminus a p=(n:ℂ) := C.mixing
  rw [row,t₁,t₂,Optical.pairing,Mixed.exact_pair ap ha (Complex.ofReal_ne_zero.mpr vn) _ _ _
    (g ▸ Complex.ofReal_ne_zero.mpr dif)]
  unfold Mixed.spectralPair
  rw [cp,cm,g,Optical.cast_vertex,Optical.cast_vertex,Optical.cast_vertex,Optical.cast_vertex]
  push_cast; ring

/-- The global physical spectrum is an extension of the old mixed
radial germ, *not* an arbitrary response with the same leading poles.
Source and stress/electric amplitudes agree exactly throughout a
neighbourhood, including contact normalization. -/
theorem exact_germ {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source) :
    ∀ᶠ x : Source in 𝓝 0,
      boundary ha ν u v x.1 x.2=measuredResponse ap ha ν u v x.1 x.2 := by
  filter_upwards [Optical.physical_chart ap ha] with x D
  set p:=Optical.axis ap ha x
  let m:=(mix a p.1).re
  let n:=3*(1+a)-m
  have R : Optical.RealData a p (x.1^2) m x.2 := D.2.2
  obtain ⟨C,prod⟩ := @Optical.companion a (x.1^2) m x.2 ap p R
  have ord := @orientation a (x.1^2) m n ap (sq_nonneg x.1) (by unfold traceRoot n; ring) prod
  have gap := (root_pair ap (sq_nonneg x.1)).2.2
  have d : m-n≠0 := by
    rcases ord with ⟨e,z⟩|⟨e,z⟩
    · rw [e,z]; exact gap.ne'
    · rw [e,z]; exact (sub_neg.mpr (sub_pos.mp gap)).ne
  have T := @row_agrees a (x.1^2) m n ν x.2 ap ha p R C D.1 D.2.1 d vn u v
  change row ha (x.1^2) _ _ ν (realAxis x.2) u v=Optical.pairing ha p ν u v
  rcases ord with ⟨e,z⟩|⟨e,z⟩
  · rwa [←e,←z]
  · rw [←e,←z,row_swap]; exact T

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
