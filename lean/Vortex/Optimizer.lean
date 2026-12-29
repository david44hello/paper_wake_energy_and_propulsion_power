-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Vortex.Imports

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped RealInnerProductSpace Topology

namespace Vortex

def bestRadius (p Z M : ℝ) : ℝ := ((2*p-5)/5 * M/Z)^(1/(2*p))
def scaleBound (p Z M R : ℝ) : ℝ :=
  π^2/(3*p*sin (5*π/(2*p))) * R^5 * (Z + M / R^(2*p))

private lemma sin_five_pi_div_two_p_pos {p : ℝ} (hp : 5 / 2 < p) :
    0 < Real.sin (5 * π / (2 * p)) := by
  have h2p : 0 < 2 * p := by linarith
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos (by norm_num) Real.pi_pos) h2p
  · rw [div_lt_iff₀ h2p]
    nlinarith [Real.pi_pos]

private lemma bestRadius_pos {p Z M : ℝ} (hp : 5 / 2 < p) (hz : 0 < Z) (hm : 0 < M) :
    0 < bestRadius p Z M := by
  unfold bestRadius
  apply Real.rpow_pos_of_pos
  have hq : 0 < 2 * p - 5 := by linarith
  exact div_pos (mul_pos (div_pos hq (by norm_num)) hm) hz

private lemma bestRadius_rpow_two_mul {p Z M : ℝ} (hp : 5 / 2 < p) (hz : 0 < Z) (hm : 0 < M) :
    (bestRadius p Z M) ^ (2 * p) = (2 * p - 5) / 5 * M / Z := by
  unfold bestRadius
  have hq : 0 < 2 * p - 5 := by linarith
  have hbase : 0 < (2 * p - 5) / 5 * M / Z :=
    div_pos (mul_pos (div_pos hq (by norm_num)) hm) hz
  have h2p : 2 * p ≠ 0 := by linarith
  rw [← Real.rpow_mul hbase.le, one_div_mul_cancel h2p, Real.rpow_one]

private lemma bestRadius_pow_five {p Z M : ℝ} (hp : 5 / 2 < p) (hz : 0 < Z) (hm : 0 < M) :
    (bestRadius p Z M) ^ (5 : ℕ) =
      (2 * p - 5) ^ (5 / (2 * p)) / (5 : ℝ) ^ (5 / (2 * p)) *
      M ^ (5 / (2 * p)) / Z ^ (5 / (2 * p)) := by
  unfold bestRadius
  have hq : 0 < 2 * p - 5 := by linarith
  have h5pos : (0 : ℝ) < 5 := by norm_num
  have hq5 : 0 < (2 * p - 5) / 5 := div_pos hq h5pos
  have hq5M : 0 < (2 * p - 5) / 5 * M := mul_pos hq5 hm
  have hbase : 0 < (2 * p - 5) / 5 * M / Z := div_pos hq5M hz
  have h5 : (((2 * p - 5) / 5 * M / Z) ^ (1 / (2 * p))) ^ (5 : ℕ) =
      (((2 * p - 5) / 5 * M / Z) ^ (1 / (2 * p))) ^ (5 : ℝ) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
  rw [h5, ← Real.rpow_mul hbase.le]
  have hexp : 1 / (2 * p) * (5 : ℝ) = 5 / (2 * p) := by ring
  rw [hexp]
  rw [Real.div_rpow hq5M.le hz.le]
  rw [Real.mul_rpow hq5.le hm.le]
  rw [Real.div_rpow hq.le h5pos.le]

private lemma bestRadius_div_term {p Z M : ℝ} (hp : 5 / 2 < p) (hz : 0 < Z) (hm : 0 < M) :
    M / (bestRadius p Z M) ^ (2 * p) = 5 * Z / (2 * p - 5) := by
  rw [bestRadius_rpow_two_mul hp hz hm]
  have hq : 0 < 2 * p - 5 := by linarith
  have hq' : 2 * p - 5 ≠ 0 := hq.ne'
  have hm' : M ≠ 0 := hm.ne'
  have hz' : Z ≠ 0 := hz.ne'
  field_simp

private lemma bestRadius_sum_term {p Z M : ℝ} (hp : 5 / 2 < p) (hz : 0 < Z) (hm : 0 < M) :
    Z + M / (bestRadius p Z M) ^ (2 * p) = 2 * p * Z / (2 * p - 5) := by
  rw [bestRadius_div_term hp hz hm]
  have hq : 0 < 2 * p - 5 := by linarith
  have hq' : 2 * p - 5 ≠ 0 := hq.ne'
  field_simp; ring

private lemma weighted_pow_ineq {p t : ℝ} (hp : 5 / 2 < p) (ht : 0 < t) :
    1 ≤ (2 * p - 5) / (2 * p) * t ^ (5 : ℝ) + 5 / (2 * p) * t ^ (5 - 2 * p) := by
  have h2p : 0 < 2 * p := by linarith
  have hq : 0 < 2 * p - 5 := by linarith
  have h5 : (0 : ℝ) < 5 := by norm_num
  have hw1 : 0 ≤ (2 * p - 5) / (2 * p) := (div_pos hq h2p).le
  have hw2 : 0 ≤ 5 / (2 * p) := (div_pos h5 h2p).le
  have hp1 : 0 ≤ t ^ (5 : ℝ) := (Real.rpow_pos_of_pos ht 5).le
  have hp2 : 0 ≤ t ^ (5 - 2 * p) := (Real.rpow_pos_of_pos ht (5 - 2 * p)).le
  have hw : (2 * p - 5) / (2 * p) + 5 / (2 * p) = 1 := by
    rw [← add_div]
    have hnum : 2 * p - 5 + 5 = 2 * p := by ring
    rw [hnum, div_self h2p.ne']
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hp1 hp2 hw
  have hlhs :
      (t ^ (5 : ℝ)) ^ ((2 * p - 5) / (2 * p)) *
      (t ^ (5 - 2 * p)) ^ (5 / (2 * p)) = 1 := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    have hexp : 5 * ((2 * p - 5) / (2 * p)) + (5 - 2 * p) * (5 / (2 * p)) = 0 := by
      have h2p' : 2 * p ≠ 0 := h2p.ne'
      field_simp; ring
    rw [hexp, Real.rpow_zero]
  rwa [hlhs] at hgm

theorem best_radius {p Z M : ℝ} (hp : 5/2 < p) (hz : 0 < Z) (hm : 0 < M) :
    0 < bestRadius p Z M ∧
    scaleBound p Z M (bestRadius p Z M) =
      (2 * π^2 / (3 * sin (5*π/(2*p)) * (5:ℝ)^(5/(2*p)) * (2*p-5)^(1-5/(2*p)))) *
      Z^((2*p-5)/(2*p)) * M^(5/(2*p)) := by
  refine ⟨bestRadius_pos hp hz hm, ?_⟩
  unfold scaleBound
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 * p := by linarith
  have hq : 0 < 2 * p - 5 := by linarith
  have h5 : (0 : ℝ) < 5 := by norm_num
  have hsin : 0 < Real.sin (5 * π / (2 * p)) := sin_five_pi_div_two_p_pos hp
  have hR5 := bestRadius_pow_five hp hz hm
  have hsum := bestRadius_sum_term hp hz hm
  have hq_rpow :
      (2 * p - 5) ^ (1 - 5 / (2 * p)) = (2 * p - 5) / (2 * p - 5) ^ (5 / (2 * p)) := by
    rw [Real.rpow_sub hq, Real.rpow_one]
  have hz_exp : (2 * p - 5) / (2 * p) = 1 - 5 / (2 * p) := by
    rw [sub_div, div_self h2p.ne']
  have hz_rpow : Z ^ ((2 * p - 5) / (2 * p)) = Z / Z ^ (5 / (2 * p)) := by
    rw [hz_exp, Real.rpow_sub hz, Real.rpow_one]
  rw [hR5, hsum, hq_rpow, hz_rpow]
  have h5a_pos : 0 < (5 : ℝ) ^ (5 / (2 * p)) := Real.rpow_pos_of_pos h5 _
  have hqa_pos : 0 < (2 * p - 5) ^ (5 / (2 * p)) := Real.rpow_pos_of_pos hq _
  have hZa_pos : 0 < Z ^ (5 / (2 * p)) := Real.rpow_pos_of_pos hz _
  have hp' : p ≠ 0 := hp0.ne'
  have hq' : 2 * p - 5 ≠ 0 := hq.ne'
  have hsin' : Real.sin (5 * π / (2 * p)) ≠ 0 := hsin.ne'
  have h5a : (5 : ℝ) ^ (5 / (2 * p)) ≠ 0 := h5a_pos.ne'
  have hqa : (2 * p - 5) ^ (5 / (2 * p)) ≠ 0 := hqa_pos.ne'
  have hZa : Z ^ (5 / (2 * p)) ≠ 0 := hZa_pos.ne'
  field_simp

theorem min_radius {p Z M R : ℝ} (hp : 5/2 < p) (hz : 0 < Z) (hm : 0 < M) (hr : 0 < R) :
    scaleBound p Z M (bestRadius p Z M) ≤ scaleBound p Z M R := by
  set Rstar := bestRadius p Z M
  have hRstar : 0 < Rstar := bestRadius_pos hp hz hm
  set t := R / Rstar
  have ht : 0 < t := div_pos hr hRstar
  have hR : R = Rstar * t := by
    dsimp [t]
    have hne : Rstar ≠ 0 := hRstar.ne'
    field_simp
  have h2p : 0 < 2 * p := by linarith
  have hq : 0 < 2 * p - 5 := by linarith
  have hp0 : 0 < p := by linarith
  have hsin : 0 < Real.sin (5 * π / (2 * p)) := sin_five_pi_div_two_p_pos hp
  have hRpow5 : R ^ (5 : ℕ) = Rstar ^ (5 : ℕ) * t ^ (5 : ℝ) := by
    rw [hR, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
  have hRpow2p : R ^ (2 * p) = Rstar ^ (2 * p) * t ^ (2 * p) := by
    rw [hR, Real.mul_rpow hRstar.le ht.le]
  have ht_sub : t ^ (5 : ℝ) / t ^ (2 * p) = t ^ (5 - 2 * p) := by
    rw [Real.rpow_sub ht]
  have hsum_star : Z + M / Rstar ^ (2 * p) = 2 * p * Z / (2 * p - 5) :=
    bestRadius_sum_term hp hz hm
  have hM_div : M / Rstar ^ (2 * p) = 5 * Z / (2 * p - 5) :=
    bestRadius_div_term hp hz hm
  have hscale :
      scaleBound p Z M R =
        scaleBound p Z M Rstar *
          ((2 * p - 5) / (2 * p) * t ^ (5 : ℝ) + 5 / (2 * p) * t ^ (5 - 2 * p)) := by
    unfold scaleBound
    rw [hRpow5, hRpow2p]
    have hinner :
        t ^ (5 : ℝ) * (Z + M / (Rstar ^ (2 * p) * t ^ (2 * p))) =
          (Z + M / Rstar ^ (2 * p)) *
            ((2 * p - 5) / (2 * p) * t ^ (5 : ℝ) + 5 / (2 * p) * t ^ (5 - 2 * p)) := by
      have h1 :
          t ^ (5 : ℝ) * (Z + M / (Rstar ^ (2 * p) * t ^ (2 * p))) =
            Z * t ^ (5 : ℝ) + (M / Rstar ^ (2 * p)) * (t ^ (5 : ℝ) / t ^ (2 * p)) := by
        have hR2p_pos : 0 < Rstar ^ (2 * p) := Real.rpow_pos_of_pos hRstar _
        have ht2p_pos : 0 < t ^ (2 * p) := Real.rpow_pos_of_pos ht _
        have hR2p_ne : Rstar ^ (2 * p) ≠ 0 := hR2p_pos.ne'
        have ht2p_ne : t ^ (2 * p) ≠ 0 := ht2p_pos.ne'
        field_simp
      rw [h1, ht_sub, hsum_star, hM_div]
      have h2p' : 2 * p ≠ 0 := h2p.ne'
      have hq' : 2 * p - 5 ≠ 0 := hq.ne'
      field_simp
    calc
      π ^ 2 / (3 * p * Real.sin (5 * π / (2 * p))) * (Rstar ^ (5 : ℕ) * t ^ (5 : ℝ)) *
          (Z + M / (Rstar ^ (2 * p) * t ^ (2 * p)))
        = π ^ 2 / (3 * p * Real.sin (5 * π / (2 * p))) * Rstar ^ (5 : ℕ) *
            (t ^ (5 : ℝ) * (Z + M / (Rstar ^ (2 * p) * t ^ (2 * p)))) := by ring
      _ = π ^ 2 / (3 * p * Real.sin (5 * π / (2 * p))) * Rstar ^ (5 : ℕ) *
            ((Z + M / Rstar ^ (2 * p)) *
              ((2 * p - 5) / (2 * p) * t ^ (5 : ℝ) + 5 / (2 * p) * t ^ (5 - 2 * p))) := by
          rw [hinner]
      _ = π ^ 2 / (3 * p * Real.sin (5 * π / (2 * p))) * Rstar ^ (5 : ℕ) *
            (Z + M / Rstar ^ (2 * p)) *
            ((2 * p - 5) / (2 * p) * t ^ (5 : ℝ) + 5 / (2 * p) * t ^ (5 - 2 * p)) := by ring
  have hsb_pos : 0 ≤ scaleBound p Z M Rstar := by
    unfold scaleBound
    have hc : 0 < π ^ 2 / (3 * p * Real.sin (5 * π / (2 * p))) :=
      div_pos (pow_pos Real.pi_pos 2) (mul_pos (mul_pos (by norm_num) hp0) hsin)
    have hr5 : 0 < Rstar ^ (5 : ℕ) := pow_pos hRstar 5
    have hzm : 0 < Z + M / Rstar ^ (2 * p) :=
      add_pos hz (div_pos hm (Real.rpow_pos_of_pos hRstar _))
    exact (mul_pos (mul_pos hc hr5) hzm).le
  rw [hscale]
  calc
    scaleBound p Z M Rstar = scaleBound p Z M Rstar * 1 := (mul_one _).symm
    _ ≤ scaleBound p Z M Rstar *
          ((2 * p - 5) / (2 * p) * t ^ (5 : ℝ) + 5 / (2 * p) * t ^ (5 - 2 * p)) :=
        mul_le_mul_of_nonneg_left (weighted_pow_ineq hp ht) hsb_pos

end Vortex
end
