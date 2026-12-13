# Resolution of Audenaert and Kittaneh's Power Mean Monotonicity Conjecture, Schatten-$q$ Rigidity, and the $2 \times 2$ Euclidean Phase Diagram

Companion five-layer verification repository for the manuscript:

> **Lluís Eriksson**, *Resolution of Audenaert and Kittaneh's Power Mean Monotonicity Conjecture, Schatten-$q$ Rigidity, and the $2 \times 2$ Euclidean Phase Diagram*, December 2026 (`paper/main.pdf`).

## Summary of Main Results

For positive definite matrices $X, Y \in \mathbb{P}_n$ and $p \in \mathbb{R}$, let $M_p(t; X, Y) = (t X^p + (1 - t) Y^p)^{1/p}$ ($p \neq 0$) and $M_0(t; X, Y) = \exp(t \log X + (1 - t) \log Y)$.

1. **Theorem 1 (Global Equivalence):** For every $n \ge 2$, $q \in [1, \infty]$, and $p \in \mathbb{R}$, distance monotonicity of $t \mapsto \|Y - M_p(t; X, Y)\|_q$, weighted in-betweenness $\|Y - M_p(t; X, Y)\|_q \le \|Y - X\|_q$, and positivity of the infinitesimal Loewner-gradient functional $\widetilde{g}_{p,q}(Z, Y) \ge 0$ on $\mathbb{P}_n \times \mathbb{P}_n$ are equivalent.
2. **Theorem 2 (Complete Refutation of Audenaert and Kittaneh Conjecture 2):** For every $n \ge 2$ and every $p > 2$, Euclidean ($q = 2$) distance monotonicity and weighted in-betweenness fail, establishing $p_{\max}(2) = 2$.
3. **Theorem 3 (Schatten-$q$ Rigidity):** For every $n \ge 2$, every $q \in [1, \infty] \setminus \{2\}$, and every $p > 1$, Schatten-$q$ monotonicity and weighted in-betweenness fail ($p_{\max}(q) = 1$ for $q \neq 2$; $q = 2$ is unique).
4. **Theorem 4 (Exact Euclidean Lower Threshold $p_*$ and Complete $2 \times 2$ Classification):**
   - $p_* \in [0.18023710934283062873,\, 0.18023710934283062874]$
   - $r_* = 1/p_* \in [5.5482469933419260229,\, 5.5482469933419260233]$
   - Global failure in all $n \ge 2$ for $p < p_*$ ($q = 2$) and for all $p \le 0$ (including log-Euclidean $p = 0$ and harmonic $p = -1$) in every Schatten norm $q \in [1, \infty]$.
   - All-dimension rank-one characterization on $[p_*, 2]$ and complete $2 \times 2$ characterization: Euclidean monotonicity holds on $\mathbb{P}_2$ if and only if $p \in [p_*, 2]$.
5. **Theorem 5 (Universal $p = 1/2$ Monotonicity and Operator-Norm Obstruction):**
   - Universal unitarily invariant norm monotonicity at $p = 1/2$ in all $n \ge 1$ with sharp contraction factor $1 - (1 - s/t)^2$.
   - Exact operator-norm lower obstruction $((1 - p)/p)^{1 - p} = 2$: $p_{\mathrm{op}} \in [0.27710791881685220446,\, 0.27710791881685220447]$, with global failure for all $p < p_{\mathrm{op}}$ in every $n \ge 2$.

## Five-Layer Verification Commands

```bash
# Layer 1: Zero-float AST (0,0,0) exact-Q + 256-bit FLINT-Arb certification
python3 verify/verify_zero_float.py

# Layer 2: Independent 120-digit mpmath verification
python3 verify/hp_check.py

# Layer 3: Pytest suite with adversarial negative controls
pytest -W error -v tests/test_suite.py

# Layer 4: Init-only Lean 4.36.0 formalization (49 theorems, 32 audited main theorems)
cd lean
lake build PowerMeanMonotonicity
lake env lean -DwarningAsError=true AuditAxioms.lean

# Layer 5: Cryptographic file integrity
sha256sum -c SHA256SUMS
```

## License

MIT License. See [LICENSE](LICENSE).
