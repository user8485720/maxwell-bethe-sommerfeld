# Computational supplements

Run these commands from the repository root. The Galerkin comparison requires NumPy and SciPy. The two certificate scripts use only the Python standard library.

```sh
python3 supplement/diagnostics/check-separation.py
python3 supplement/diagnostics/seed_certificate.py --demo
python3 supplement/diagnostics/scalar_certificate.py demo
```

The [diagnostic audit](../audit/supplements.md) gives the test parameters, numerical and rational results, and the distinction between a single-fiber certificate and a complete gap. A successful demo means its controls behaved as specified, including requests designed to be inconclusive. The [formalization](../Maxwell/Counterexample.lean) proves existence independently of these scripts.

The reproduced outputs are the [Galerkin comparison](galerkin-demo.txt), [separated tensor controls](seed-demo.json), [single-fiber and grid controls](scalar-demo.jsonl), and a [homogeneous input](seed-homogeneous-input.json) with its [inconclusive result](seed-homogeneous-output.json).
