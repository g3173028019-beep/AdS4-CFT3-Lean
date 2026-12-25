import AdS4CFT3.AngularDiagonalization
import AdS4CFT3.S3AngularCopies
/-! # Multiplicity-resolved **eigenbases** for the geometric angular blocks
The finite spectral statements return a basis and every repeated eigenvalue.
Multiplicities are not being inferred merely by identifying zeros as sets. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular
open Matrix Polynomial
theorem dirac_charpoly (l:ℕ) : (diracMatrix l).charpoly=
    (X-C ((l:ℂ)+3/2))^(l+2)*(X+C ((l:ℂ)+1/2))^l := by
  apply Polynomial.funext;intro t
  rw [Matrix.eval_charpoly];change (spectralMatrix t (diracMatrix l)).det=_
  simp [dirac_spectral_polynomial]
theorem curl_charpoly (l:ℕ) : (Vector.curlMatrix l).charpoly=
    (X-C ((l:ℂ)+2))^(l+3)*X^(if l=0 then 0 else l+1)*(X+C (l:ℂ))^(l-1) := by
  apply Polynomial.funext;intro t
  rw [Matrix.eval_charpoly];change (spectralMatrix t (Vector.curlMatrix l)).det=_
  by_cases h:l=0 <;> simp [Vector.curl_spectral_polynomial,h]
def dSpectrum (l:ℕ) : Multiset ℂ :=
  (l+2) • {((l:ℂ)+3/2)} + l • { -((l:ℂ)+1/2)}
def cSpectrum (l:ℕ) : Multiset ℂ :=
  (l+3) • {((l:ℂ)+2)} + (if l=0 then 0 else l+1) • {(0:ℂ)} + (l-1) • {-(l:ℂ)}
private theorem plus_C (z:ℂ) : (X:ℂ[X])+C z=X-C (-z) := by rw [map_neg,sub_neg_eq_add]
theorem d_roots (l:ℕ) : (diracMatrix l).charpoly.roots=dSpectrum l := by
  rw [dirac_charpoly,plus_C]
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)))]
  simp only [roots_pow,roots_X_sub_C,dSpectrum]
theorem c_roots (l:ℕ) : (Vector.curlMatrix l).charpoly.roots=cSpectrum l := by
  rw [curl_charpoly,plus_C]
  have hp : (X-C ((l:ℂ)+2))^(l+3)≠0:=pow_ne_zero _ (X_sub_C_ne_zero _)
  have hm : (X:ℂ[X])^(if l=0 then 0 else l+1)≠0:=pow_ne_zero _ X_ne_zero
  have hn : (X-C (-(l:ℂ)))^(l-1)≠0:=pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [roots_mul (mul_ne_zero (mul_ne_zero hp hm) hn),roots_mul (mul_ne_zero hp hm)]
  simp only [roots_pow,roots_X_sub_C,roots_X,cSpectrum]
private theorem diagonal_roots {ι:Type*} [Fintype ι] [DecidableEq ι] (U:(Matrix ι ι ℂ)ˣ) (v:ι→ℝ) :
    (U.val*diagonal (fun i=>(v i:ℂ))*U.inv).charpoly.roots=
    Finset.univ.val.map (fun i=>(v i:ℂ)) := by
  let D:=diagonal fun i=>(v i:ℂ)
  have he : (U.val*D*U.inv).charpoly=D.charpoly := by
    rw [Matrix.charpoly_mul_comm,←mul_assoc];simp
  rw [he,charpoly_diagonal]
  rw [Polynomial.roots_prod]
  · simp
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
theorem dirac_full_block (l:ℕ) :
    ∃ U:(Matrix (Raw l) (Raw l) ℂ)ˣ,∃ v:Raw l→ℝ,
      diracMatrix l=U.val*diagonal (fun i=>(v i:ℂ))*U.inv ∧
      Finset.univ.val.map (fun i=>(v i:ℂ))=dSpectrum l := by
  obtain ⟨U,v,h⟩:=dirac_eigenbasis l
  exact ⟨U,v,h,(diagonal_roots U v).symm.trans ((congrArg (fun X:Matrix (Raw l) (Raw l) ℂ=>X.charpoly.roots) h.symm).trans (d_roots l))⟩
theorem curl_full_block (l:ℕ) :
    ∃ U:(Matrix (Vector.RawV l) (Vector.RawV l) ℂ)ˣ,∃ v:Vector.RawV l→ℝ,
      Vector.curlMatrix l=U.val*diagonal (fun i=>(v i:ℂ))*U.inv ∧
      Finset.univ.val.map (fun i=>(v i:ℂ))=cSpectrum l := by
  obtain ⟨U,v,h⟩:=curl_eigenbasis l
  exact ⟨U,v,h,(diagonal_roots U v).symm.trans ((congrArg (fun X:Matrix (Vector.RawV l) (Vector.RawV l) ℂ=>X.charpoly.roots) h.symm).trans (c_roots l))⟩
end AdS4CFT3.OneLoop.Angular
namespace AdS4CFT3.OneLoop.MatrixModes
open MeasureTheory
local instance : MeasurableSpace Frame.H := borel Frame.H
local instance : BorelSpace Frame.H := ⟨rfl⟩
local instance : area.IsOpenPosMeasure := by unfold area;infer_instance
theorem shell_L2_independent (l:ℕ) :
    LinearIndependent ℂ (fun j:Ind l=>ContinuousMap.toLp 2 area ℂ (Y l j)) := by
  let T: CC →L[ℂ] Lp ℂ 2 area:=ContinuousMap.toLp 2 area ℂ
  have hh : Function.Injective T:=ContinuousMap.toLp_injective area
  exact (shell_independent l).map' T.toLinearMap (LinearMap.ker_eq_bot.mpr hh)
end AdS4CFT3.OneLoop.MatrixModes
#print axioms AdS4CFT3.OneLoop.Angular.dirac_full_block
#print axioms AdS4CFT3.OneLoop.Angular.curl_full_block
#print axioms AdS4CFT3.OneLoop.MatrixModes.shell_L2_independent
