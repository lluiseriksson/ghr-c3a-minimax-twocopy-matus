# Exact Minimax Duality and Sharp World Records for the Two-Copy Matúš–Csirmaz Sum–Difference Hierarchy

Companion verification repository for **ARR-2026-4W1AYWVB5V8819ZB** (*Exact Minimax Duality and Sharp World Records for the Two-Copy Matúš–Csirmaz Sum–Difference Hierarchy*, Lluís Eriksson, 2026).

## Headline Results

1. **Universal two-set sum–difference inequality** (all abelian groups $G$, all finite subsets $X, Y \subset G$):
   $$|X - Y| \le |X + Y|^{\lambda_\infty}, \qquad \lambda_\infty = \frac{814\,e - 237}{455\,e + 122} = 1.453970341222218\ldots$$
2. **Gyarmati–Hennecart–Ruzsa (GHR) constant $C_{3a}$**:
   $$C_{3a} \le 2 - \frac{1}{\lambda_\infty} = \frac{1173\,e - 596}{814\,e - 237} = 1.312228061571467\ldots$$
3. **Exact Closed-Form Infinite Grid Extremizer**: $g^\ast(i,j) = L^\ast - \alpha p_{j-1} + i \alpha p_j$ ($0 \le i \le j$, $j \ge 2$), with $\alpha = \frac{359}{455e+122}$ and $p_j = \sum_{m=j+1}^\infty (m-j)/m!$.
4. **Exact Minimax Duality Closure & ALL-$k$ Barrier on $K_{\mathrm{sym}}$**: Unique rank-`181/181` symbolic primal polymatroid $h^\ast(\beta) \in (\mathbb{Q} + \mathbb{Q}\beta)^{181}$ ($\beta = (455e+122)^{-1}$, common denominator $D = 7{,}371{,}000$), certified with zero floating-point operations across all `462` rank-$\le 3$ subspaces and ALL $k \in \mathbb{N}$ ($13{,}046{,}880$ five-tuples checked, `0` failures).

## Verification Pipelines

### 1. AST-Audited Pure-Stdlib Zero-Float Verifier (`verify_zero_float.py`)
```bash
python3 verify_zero_float.py
```
Runs all 5 suites using strictly `fractions.Fraction` and exact arbitrary-precision integers (zero floats, zero external libraries):
- **Suite 1:** Pure-$\mathbb{Z}$ HNF verification of the 32-row direct-symmetric two-copy certificate (`cert_9cut_sym_exact.json`).
- **Suite 2:** Exact $\mathbb{Q}[e]$ infinite grid lemma + strict world-record gaps with 55-term Taylor bracket for $e$.
- **Suite 3:** Exact $\mathbb{Q}(e)$ verification of the closed-form infinite grid extremizer $g^\ast(i,j)$.
- **Suite 4:** Exact $\mathbb{Q}(\beta)$ verification of all 7 (R4) equalities, all 3,521 elemental Shannon rows (624 tight, 2,897 strict), and all 9 active non-Shannon cuts on $h^\ast(\beta)$ (`primal_Ksym_Qe_EXACT.json`).
- **Suite 5:** AST self-audit confirming zero floating-point literals, calls, or imports.

### 2. Exhaustive Pure-Integer 128-Bit ALL-$k$ Primal Barrier Proof (`verify_allk_exact_int128.py`)
```bash
python3 verify_allk_exact_int128.py
```
Builds the complete 588-subspace $\mathbb{Z}$-span + (R2) lattice $K_{\mathrm{sym}}$ from scratch and exhaustively certifies every Matúš $\mathsf{M}_k$ and Csirmaz–Csirmaz $\mathsf{C}_k$ inequality over ALL $k \in \mathbb{N}$ ($0 \le k < \infty$) across all 462 rank-$\le 3$ subspaces in exact `__int128` $\mathbb{Q}(\beta)$ arithmetic (zero floats).

### 3. Standalone `Init`-Only Lean 4.36.0 Formalization (`lean/`)
```bash
cd lean
lean -DwarningAsError=true -o GhrSumDiffExact.olean GhrSumDiffExact.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
```
Zero Mathlib dependencies, zero `sorryAx`, zero `Lean.ofReduceBool`, zero compiler-trust axioms.

## License
MIT License.
