"""Compare vector and separated Galerkin spectra on a period-2pi cubic torus."""

from itertools import product

import numpy as np
from scipy.linalg import eigvalsh
from scipy.optimize import brentq


POLES = np.array([-1.0, 0.0, 1.0])
# (mean, cos x, sin x, cos 2x, sin 2x), one profile for each axis.
PROFILES = (
    (0.002, 0.043, 0.019, -0.013, 0.007),
    (-0.006, -0.009, 0.031, 0.012, -0.017),
    (0.004, 0.028, -0.025, -0.019, -0.009),
)
BLOCH_VECTORS = (
    (0.31, -0.27, 0.42),
    (-0.37, 0.46, 0.23),
    (0.41, 0.29, -0.36),
)


def scalar_potential(modes, profile):
    mean, c1, s1, c2, s2 = profile
    coeff = {0: mean, 1: (c1 - 1j * s1) / 2, 2: (c2 - 1j * s2) / 2}
    coeff.update({-j: coeff[j].conjugate() for j in (1, 2)})
    return np.array([[coeff.get(n - m, 0) for m in modes] for n in modes])


def direct_matrix(modes, k, potentials):
    momenta = np.array(list(product(*(modes + x for x in k))))
    size = len(momenta)
    squared = np.sum(momenta**2, axis=1)
    matrix = np.zeros((3 * size, 3 * size), dtype=complex)
    for i in range(3):
        rows = slice(i * size, (i + 1) * size)
        for j in range(3):
            cols = slice(j * size, (j + 1) * size)
            diagonal = -momenta[:, i] * momenta[:, j]
            if i == j:
                diagonal = squared + diagonal
            matrix[rows, cols] = np.diag(diagonal)
        for j, potential in enumerate(potentials):
            factors = [np.eye(len(modes))] * 3
            factors[j] = potential
            embedded = np.kron(np.kron(factors[0], factors[1]), factors[2])
            matrix[rows, rows] -= (POLES[i] - POLES[j]) * embedded
    return matrix


def separated_energies(modes, k, potentials):
    kinetic = [np.diag((modes + component)**2) for component in k]
    result = []
    for indices in product(range(len(modes)), repeat=3):
        def levels(t):
            return np.array([
                np.linalg.eigvalsh(kinetic[i] - (t - POLES[i]) * potentials[i])[j]
                for i, j in enumerate(indices)
            ])

        def secular(t):
            return np.sum(levels(t) / (t - POLES))

        for left, right in zip(POLES[:-1], POLES[1:]):
            # All k_i are nonzero, so each kinetic operator is strictly positive.
            t = brentq(secular, left + 1e-10, right - 1e-10, xtol=2e-14)
            result.append(sum(levels(t)))
    return np.sort(result)


def check_pole_modes(modes, potentials, floor):
    """Test the independent electric component when its own Bloch phase is zero."""
    for m, pole in enumerate(POLES):
        wavevector = np.array([0.47, 0.41, -0.46])
        wavevector[m] = 0
        direct = eigvalsh(direct_matrix(modes, wavevector, potentials))
        other_levels = []
        for j in range(3):
            if j != m:
                kinetic = np.diag((modes + wavevector[j]) ** 2)
                other_levels.append(eigvalsh(kinetic - (pole - POLES[j]) * potentials[j]))
        pair_sums = np.add.outer(*other_levels).ravel()
        pair_sums = np.sort(pair_sums[pair_sums > floor])
        # Sorted matching consumes each reference eigenvalue once, so repeated
        # eigenvalues must have matching multiplicity in the direct calculation.
        remaining = list(direct)
        largest_error = 0
        for energy in pair_sums:
            nearest = np.argmin(np.abs(np.asarray(remaining) - energy))
            largest_error = max(largest_error, abs(remaining.pop(nearest) - energy))
        assert largest_error < 1e-10
        print(f"pole={pole:g} predicted modes={len(pair_sums)} "
              f"max embedded-mode mismatch={largest_error:.3g}")


def main():
    # Above this point each E I + material perturbation is positive and the
    # direct matrix's longitudinal cluster lies below the comparison window.
    peak_bounds = np.array([sum(abs(x) for x in p) for p in PROFILES])
    floor = max(np.abs(pole - POLES) @ peak_bounds for pole in POLES)
    print(f"Positive-material comparison above E={floor:.6f}")
    for n in (1, 2):
        modes = np.arange(-n, n + 1)
        potentials = tuple(scalar_potential(modes, p) for p in PROFILES)
        for k in BLOCH_VECTORS:
            matrix = direct_matrix(modes, k, potentials)
            assert np.max(np.abs(matrix - matrix.conj().T)) < 1e-14
            direct = eigvalsh(matrix)
            separated = separated_energies(modes, k, potentials)
            physical = direct[direct > floor]
            regular = separated[separated > floor]
            assert len(regular) == len(physical) == 2 * len(modes)**3
            err = np.max(np.abs(physical - regular))
            print(f"n={n} k={k} modes={len(regular)} "
                  f"E=[{regular[0]:.6f},{regular[-1]:.6f}] "
                  f"max ordered mismatch={err:.3g}")
            assert err < 1e-10
        if n == 2:
            check_pole_modes(modes, potentials, floor)


if __name__ == "__main__":
    main()
