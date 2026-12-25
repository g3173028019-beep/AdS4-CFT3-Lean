import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinal
/-!
# Exact two-source longitudinal spectral positivity

The two actual polar master weights yield the spectral matrix
in the EJL invariant physical energy/electric-density source
convention. After the necessary local contact subtraction
and positive relative density normalization, the spectral
quadrature is a sum of two positive independent master
weights, with source combinations z+c_± h/(8ν).
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def energyScale (a ν:ℝ):ℝ:=3*a/(8*ν^2)
def weightP (c e:ℝ):ℝ:= -e/(c-e)
def weightM (c e:ℝ):ℝ:= c/(c-e)
def sourceMode (c ν:ℝ) (h z:ℂ):ℂ:=z+(c/(8*ν):ℝ)*h
def subtractedCharge (a K ν:ℝ) (R:Readout) (h z:ℂ):ℂ:=R.charge h z-(a/(2*ν*K):ℝ)*h

lemma density_rank_two {a K ν c e:ℝ} (K0:K≠0) (ν0:ν≠0) (ce:c≠e)
    (prod:c*e= -4*a*K) (x y h z:ℂ):
    let R:=Longitudinal.response (a:ℂ) (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ) x y
    (energyScale a ν:ℝ)*R.energy h z=
      (weightP c e:ℝ)*(c/(8*ν):ℝ)*x*sourceMode c ν h z+
      (weightM c e:ℝ)*(e/(8*ν):ℝ)*y*sourceMode e ν h z ∧
    subtractedCharge a K ν R h z=
      (weightP c e:ℝ)*x*sourceMode c ν h z+
      (weightM c e:ℝ)*y*sourceMode e ν h z:=by
  have k:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0
  have n:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have d:(c:ℂ)-(e:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast ce)
  have p:(c:ℂ)*(e:ℂ)=-4*(a:ℂ)*(K:ℂ):=by exact_mod_cast prod
  dsimp [Longitudinal.response,Readout.energy,Readout.charge,energyScale,
    weightP,weightM,sourceMode,subtractedCharge]
  push_cast
  constructor
  · field_simp [k,n,d]
    linear_combination (norm:=ring) 6*(c:ℂ)*x*h*p-6*(e:ℂ)*y*h*p+48*(x-y)*z*(ν:ℂ)*p
  · field_simp [k,n,d]
    ring

def spectralWork (a K ν:ℝ) (R:Readout) (h z:ℂ):ℝ:=
  -cross h ((energyScale a ν:ℝ)*R.energy h z)-cross z (subtractedCharge a K ν R h z)

lemma cross_add_sources (α β q r:ℝ) (h z X Y:ℂ):
    cross h ((α:ℂ)*(q:ℂ)*X+(β:ℂ)*(r:ℂ)*Y)+cross z ((α:ℂ)*X+(β:ℂ)*Y)=
      α*cross (z+(q:ℂ)*h) X+β*cross (z+(r:ℂ)*h) Y:=by
  simp [cross,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im];ring

lemma source_cross (z x:ℂ):cross z (x*z)=x.im*normSq z:=by
  simp [cross,normSq_apply,Complex.mul_re,Complex.mul_im];ring

theorem spectral_rank_two {a K ν c e:ℝ} (K0:K≠0) (ν0:ν≠0) (ce:c≠e)
    (prod:c*e= -4*a*K) (x y h z:ℂ):
    spectralWork a K ν (Longitudinal.response (a:ℂ) (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ) x y) h z=
      -weightP c e*x.im*normSq (sourceMode c ν h z)-
       weightM c e*y.im*normSq (sourceMode e ν h z):=by
  have R:=density_rank_two K0 ν0 ce prod x y h z
  unfold spectralWork
  rw [R.1,R.2,show -cross h _-cross z _= -(cross h _+cross z _) by ring]
  have E:=cross_add_sources (weightP c e) (weightM c e) (c/(8*ν)) (e/(8*ν)) h z
    (x*sourceMode c ν h z) (y*sourceMode e ν h z)
  unfold sourceMode at *
  simp only [mul_assoc] at E ⊢
  rw [E,source_cross,source_cross];ring

lemma mode_injective {c e ν:ℝ} (ce:c≠e) (ν0:ν≠0) {h z:ℂ}
    (p:sourceMode c ν h z=0) (m:sourceMode e ν h z=0):
    h=0 ∧ z=0:=by
  have d:(c:ℂ)-(e:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast ce)
  have e0:((c:ℂ)-(e:ℂ))*h=0:=by
    unfold sourceMode at p m
    push_cast at p m
    have n:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
    field_simp [n] at p m
    linear_combination (norm:=ring) p-m
  have h0: h=0:=(mul_eq_zero.mp e0).resolve_left d
  exact ⟨h0,by simpa [sourceMode,h0] using p⟩

theorem physical_spectral_positive {a K ν ω:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (ν0:ν≠0) (ω0:ω≠0) {h z:ℂ} (src:h≠0∨z≠0):
    0<spectralWork a K ν (densityResponse ha.le hot K0
      (s:=-I*(ω:ℂ)) (by simp [Complex.mul_re]) ν) h z/ω:=by
  let c:=rootP a K
  let e:=rootM a K
  let s:ℂ:= -I*(ω:ℂ)
  have S:0≤s.re:=by simp [s,Complex.mul_re]
  have signs:=root_signs ha K0
  have ce:c≠e:=ne_of_gt (show e<c by linarith [signs.1,signs.2])
  have C:0<c-e:=sub_pos.mpr (show e<c by linarith [signs.1,signs.2])
  have α:0<weightP c e:=div_pos (neg_pos.mpr signs.2) C
  have β:0<weightM c e:=div_pos signs.1 C
  have P:=positive_absorption ha.le hot K0 (roots ha.le K0.le).1 ω0
  have M:=positive_absorption ha.le hot K0 (roots ha.le K0.le).2 ω0
  have p:-((polarPlus ha.le hot K0 S).im)/ω>0:=by simpa [polarPlus,response,s] using P
  have m:-((polarMinus ha.le hot K0 S).im)/ω>0:=by simpa [polarMinus,response,s] using M
  have E:=spectral_rank_two K0.ne' ν0 ce (root_product ha.le K0.le)
    (polarPlus ha.le hot K0 S) (polarMinus ha.le hot K0 S) h z
  change 0<spectralWork a K ν
    (Longitudinal.response (a:ℂ) (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ)
      (polarPlus ha.le hot K0 S) (polarMinus ha.le hot K0 S)) h z/ω
  rw [E]
  have q:((-weightP c e*(polarPlus ha.le hot K0 S).im*normSq (sourceMode c ν h z)-
    weightM c e*(polarMinus ha.le hot K0 S).im*normSq (sourceMode e ν h z))/ω)=
      weightP c e*(-(polarPlus ha.le hot K0 S).im/ω)*normSq (sourceMode c ν h z)+
      weightM c e*(-(polarMinus ha.le hot K0 S).im/ω)*normSq (sourceMode e ν h z):=by ring
  rw [q]
  have nz:sourceMode c ν h z≠0∨sourceMode e ν h z≠0:=by
    by_contra! n
    have h0:=mode_injective ce ν0 n.1 n.2
    exact src.elim (fun h=>h h0.1) (fun z=>z h0.2)
  rcases nz with p0|m0
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos α p)
      (lt_of_le_of_ne (normSq_nonneg _) (fun e=>p0 (normSq_eq_zero.mp e.symm))))
      (mul_nonneg (mul_nonneg β.le m.le) (normSq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg α.le p.le) (normSq_nonneg _))
      (mul_pos (mul_pos β m) (lt_of_le_of_ne (normSq_nonneg _) (fun e=>m0 (normSq_eq_zero.mp e.symm))))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
