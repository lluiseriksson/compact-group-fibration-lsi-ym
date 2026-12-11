# Compact Group Fibration Log-Sobolev Inequalities & Strong-Coupling Lattice Yang–Mills

Companion zero-float exact-$\mathbb{Q}/\mathbb{Z}$ verifier and pure-`Init` constructive **Lean 4.36.0** formalization for:

> **Lluis Eriksson**, *Schur-Averaged Fibration Log-Sobolev Inequalities for Classical Compact Lie Groups, Stiefel Manifolds, and Strong-Coupling Lattice Yang–Mills Theory* (2026).

## Verified Summary of Certified Results

1. **Classical Compact Lie Groups & Stiefel Manifolds (Theorem 1.1):**
   - **$SO(N)$ ($\forall N \ge 2$, HS metric $\operatorname{Tr}(X^T Y)$):** $\rho_{\mathrm{LSI}}(SO(N)) \ge \frac{N}{4} > \frac{N-2}{4} = \mathrm{Ric}(SO(N))$ ($3\times$ Bakry–Émery and $2\times$ $\mathbb{S}^3$ double cover at $SO(3)$).
   - **$SU(N)$ ($\forall N \ge 2$, HS metric $\operatorname{Tr}(X^* Y)$):**
     $$\rho_{\mathrm{LSI}}(SU(N)) \ge \frac{N^2 - 1}{2(N - 1) - \sum_{k=3}^N \frac{k - 2}{(2k - 1)(k - 1)}} \ge \frac{N + 1}{2} > \frac{N}{2} = \mathrm{Ric}(SU(N)),$$
     reaching $\frac{80}{39} \approx 2.0513$ at $SU(3)$ ($+36.8\%$ over Bakry–Émery) and $\frac{N}{2} + \frac{1}{8}\ln N + O(1)$ as $N \to \infty$.
   - **$U(N)$ ($\forall N \ge 2$):** $\rho_{\mathrm{LSI}}(U(N)) \ge \rho_{\mathrm{LSI}}(SU(N)) \ge \frac{N+1}{2} > 3 \cdot \frac{N}{6}$, surpassing Meckes's (2013, 2019) benchmark $\frac{N}{6}$ by **strictly $> 3\times$** for every $N \ge 2$ ($4.50\times$ at $U(2)$, $4.10\times$ at $U(3)$).
   - **$Sp(N)$ ($\forall N \ge 1$, quaternionic HS metric $\operatorname{Re}\operatorname{Tr}_{\mathbb{H}}(X^* Y)$):**
     $$\rho_{\mathrm{LSI}}(Sp(N)) \ge \frac{N(2N + 1)}{2N - 1 - 3\sum_{k=2}^N \frac{1}{4k - 1}} > N + \frac{7}{4} > N + 1 = \mathrm{Ric}(Sp(N)),$$
     reaching $\frac{35}{9} \approx 3.8889$ at $Sp(2)$ and $N + \frac{3}{8}\ln N + O(1)$ as $N \to \infty$.
   - **Stiefel Manifolds $V_{k,N}(\mathbb{F})$ & Grassmannians $\mathrm{Gr}_{k,N}(\mathbb{F})$:** Direct $1$-Lipschitz Riemannian submersion pushforward of all four bounds.

2. **First 't Hooft-Uniform Strong-Coupling $U(N)$ Lattice Yang–Mills Continuous Riemannian Langevin LSI (Theorem 1.2):**
   - For all $d \ge 2$, all $N \ge 2$, and all $|\beta| \le \frac{1}{18(d - 1)}$ (where Bakry–Émery fails since $\mathrm{Ric}_{\min}(U(N)) = 0$), the $U(N)$ lattice Yang–Mills measure satisfies $\rho_{\mathrm{LSI}}(\mu_{\Lambda, U(N), \beta}) \ge \frac{N}{60} > 0$ uniformly in volume $|\Lambda|$ and rank $N$.

3. **Improved Strong-Coupling $SU(N)$ and $SO(N)$ Lattice Yang–Mills Thresholds vs Shen–Zhu–Zhu (*CMP* 2023) (Theorem 1.3):**
   - **Continuous Riemannian Langevin LSI (ungauged):** $SU(2)$ beats SZZ by $\frac{4}{3}\times$ ($|\beta| < \frac{1}{12(d-1)}$).
   - **Axial-Gauge Continuous Riemannian Langevin LSI (free boundary, all gauge-invariant observables):** strictly improves SZZ for every $d \ge 2$: $|\beta| < \frac{1}{16d - 24}$ ($SU(N)$), $|\beta| < \frac{N-2}{(32d - 48)N}$ ($SO(N)$), and $|\beta| < \frac{1}{12d - 20}$ ($SU(2)$, $1.714\times$ SZZ in $d=4$).
   - **Geodesic-$W_2$ Contraction / Uniqueness / $O(|E|\log|E|)$ Heat-Bath Mixing / Exponential Decay / $\mathrm{WI}$:** $SU(2)$ $|\beta| < \frac{1}{6\sqrt{2}(d-1)}$ ($1.886\times$ SZZ); $SO(N)$ ($N \ge 3$) strictly beats $\frac{N-2}{24(d-1)N}$ ($\frac{4}{3}\times$ SZZ for all $N \ge 3$, $1.714\times$ at $SO(3)$); $SU(N)$ ($N \ge 3$) uniformly beats $\frac{1}{15(d-1)}$ via the one-line bound and reaches $\frac{7}{100(d-1)}$ at $SU(3)$ ($1.120\times$ SZZ) up to $\frac{795}{10000(d-1)}$ at $SU(100)$ ($1.272\times$ SZZ).

4. **Casimir Bracketing & Bimodal $SU(N \ge 3)$ Matrix-vMF Obstruction (Theorem 1.4):**
   - Exact separating energy barrier $\Delta_N = N\cos(\pi/N) - (N - 2) \ge \frac{1}{2}$ for all $N \ge 3$ on $SU(N)$ with $A = \kappa e^{i\pi/N} I_N$, proving exponential collapse of both spectral gap and LSI constant as $\kappa \to \infty$.

## Reproducing All Verification Checks

```bash
# 1. Zero-float exact-Q/Z certificate audit (V01-V07, AST-audited 0 floats)
python3 -u scripts/verify_zero_float.py

# 2. Adversarial test suite with negative controls
pytest -q -W error

# 3. Pure-Init constructive Lean 4.36.0 build & 53-theorem axiom audit
cd lean && lake build && lake env lean AuditAxioms.lean
```

All 53 public exported Lean 4.36.0 theorems compile with `-DwarningAsError=true`, zero `Mathlib`, zero `sorryAx`, zero `Classical.choice`, and zero `native_decide`. (These verify the exact algebraic identities, rational certificates, and discrete inequalities; all analytic proofs are self-contained in the manuscript.)

## License

MIT License — see [`LICENSE`](LICENSE).
