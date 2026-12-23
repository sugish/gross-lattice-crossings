"""Finite coefficient checks for a change of tilt.

Run python3 -B -O paper/directional/pairs/check_poisson_retilt.py

Use the first m odd primes. Here b_k is the coefficient of t^k in
prod (p+t)/(p+1), and q_k(w) is proportional to b_k w^k. The offsets
from theta illustrate coefficient behavior only. No width of a window
for rare disk probabilities is identified or tested by these examples.
"""

from math import fsum, isclose, isqrt, log, log1p, pi, prod


def near(x, y):
    if not isclose(x, y, rel_tol=1e-10, abs_tol=1e-11):
        raise ArithmeticError("comparison", x, y)


def solve(increasing, value):
    left, right = 0.0, 1.0
    while increasing(right) < value:
        right *= 2
    for _ in range(60):
        middle = (left+right)/2
        if increasing(middle) < value:
            left = middle
        else:
            right = middle
    return (left+right)/2


def mean(d):
    return d*log1p(1/d)


def f(d):
    return log1p(d) + mean(d)


def rate(alpha, star):
    d = solve(mean, alpha)
    I = f(star)-f(d)+alpha*log(d/star)
    # Integrate the relative entropy of the two Bernoulli marginals
    # with success probabilities d/(x+d) and star/(x+star).
    def entropy(x):
        if x == 0:
            return 0.0
        p, q = d/(x+d), star/(x+star)
        return p*log(p/q)+(1-p)*log((1-p)/(1-q))
    n = 2048
    integral = fsum((1 if i in (0, n) else 4 if i%2 else 2)*entropy(i/n)
                    for i in range(n+1))/(3*n)
    near(I, integral)
    return d, I


def data(r, m):
    # The first integer at or below D=1 in the odd-prime list.
    w = 2**(r-1)
    ps = [p for p in range(3, 10000, 2)
          if all(p%d for d in range(3, isqrt(p)+1, 2))][:m]
    normalizer = prod(p+w for p in ps)
    D = 6*r/(pi*pi*(r-3)) * (normalizer / (2**(m-1)*prod(p+1 for p in ps)))
    if len(ps) != m or not D < 1 < D*2*(ps[-1]+1)/(ps[-1]+w):
        raise ArithmeticError("crossing", r, m)
    # Exact coefficients before division by prod(p+1).
    coeff = [1]
    for p in ps:
        coeff = [p*x+y for x, y in zip(coeff+[0], [0]+coeff)]
    return ps, coeff, normalizer


def finite(r, m, alpha, ps, coeff, normalizer):
    w, k = 2**(r-1), round(alpha*m)
    ratio = coeff[k+1]/coeff[k]
    cost = (log(normalizer)-log(coeff[k]*w**k))/m

    # Compute the same quantities without using integer coefficients.
    # Choose the finite tilt v so that its mean is exactly k.
    v = solve(lambda x: fsum(x/(x+p) for p in ps), k)
    q = [1.]
    for p in ps:
        b = v/(v+p)
        q = [x*(1-b)+y*b for x, y in zip(q+[0.], [0.]+q)]
    near(fsum(q), 1.)
    near(fsum(j*t for j, t in enumerate(q)), k)
    near(v*ratio, q[k+1]/q[k])
    price = fsum(log((p+w)/(p+v)) for p in ps)+k*log(v/w)
    near(cost, (price-log(q[k]))/m)
    return k, cost, m*log(m)*ratio, w*ratio, v*ratio


def main():
    star = solve(f, log(2))
    theta = mean(star)
    near(theta, log(2)-log1p(star))
    samples = {(r, m): data(r, m) for r, m in ((10, 334), (12, 1094))}
    print("Coefficients only. R=b_(k+1)/b_k, v is the finite recentering tilt.")
    print("R0 uses k=round(theta*m), which may differ from the finite mean.")
    print(f"d*={star:.9f} theta={theta:.9f}")
    for offset in (-0.05, 0., 0.05):
        alpha = theta+offset
        d, I = rate(alpha, star)
        if offset == 0:
            near(I, 0.)
            near(d, star)
        print(f"alpha={alpha:.6f} d_alpha={d:.7f}")
        print(" r    m   k  -log(q_k(w))/m  m*log(m)*R    w*R        v*R       R/R0")
        for (r, m), inputs in samples.items():
            k, cost, scaled, ordinary, centered = finite(r, m, alpha, *inputs)
            coeff, j = inputs[1], round(theta*m)
            relative = (coeff[k+1]*coeff[j])/(coeff[k]*coeff[j+1])
            print(f"{r:2} {m:4} {k:3}     {cost:11.7f}  {scaled:11.7f} "
                  f"{ordinary:10.7f} {centered:10.7f} {relative:10.7f}")
        print(f"limit           {I:11.7f}  {1/d:11.7f} {star/d:10.7f} {1.:10.7f} {star/d:10.7f}")


if __name__ == "__main__":
    main()
