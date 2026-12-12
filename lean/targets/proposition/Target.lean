import Mathlib

def wishpool_target_prop : Prop :=
  let K := fun order x : ℝ =>
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
      (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (order * t))
  ∀ n ν : ℝ, n < 1 → 1 - n + Real.sqrt (2 * (1 - n)) ≤ ν →
    ∀ x : ℝ, 0 < x →
      let α := ν + n - Real.sqrt ((ν + n) ^ 2 - 2 * ν - 1);
      -(x ^ (-ν) * K (ν + n) x) <
        deriv (fun t : ℝ => t ^ (-ν) * K (ν + n - α) t) x
