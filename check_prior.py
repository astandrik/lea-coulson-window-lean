"""Independent arithmetic checks of selected claims from the Left to Solve board.

Problem luria-delbruck-dsd-threshold. Original arguments by @psmcbat-debug
(notes 4304, 4330). This script is separate from the Lean proof. In particular
it does not certify the contour deformation, choice of analytic branch, or
the passage to a positive Laplace transform. Python 3.10+ standard library.
"""
from fractions import Fraction as F
from math import comb, factorial, atan2, log, hypot


def require(cond, label):
    if not cond:
        raise ValueError(label)


def plus(*polys):
    return [sum((p[i] for p in polys if i < len(p)), F(0))
            for i in range(max(map(len, polys)))]


def times(*polys):
    out = [F(1)]
    for p in polys:
        result = [F()] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(p):
                result[i+j] += a*b
        out = result
    return out


def derivative(p):
    return [j*p[j] for j in range(1, len(p))]


def value(p, x):
    y = F(0)
    for c in reversed(p):
        y = y*x + c
    return y


def transformed(p, skip, degree):
    # x = t/(2+2t). Multiply by (1+t)^degree after factoring x^skip.
    require(not any(p[:skip]) and not any(p[skip+degree+1:]), "orders")
    coeff = (p[skip:] + [F()]*degree)[:degree+1]
    return [sum(coeff[j]*comb(degree-j, i-j)/2**j for j in range(i+1))
            for i in range(degree+1)]


def series():
    # Taylor coefficients of B, A and log A, respectively.
    b = [F(1)]
    for n in range(1, 39):
        b.append((b[-1] - sum(b[n-j-1]/j for j in range(1, n)))/n)
    a = [-2*y for y in b[3:]]
    c = [F(0)]
    for n in range(1, len(a)):
        c.append(a[n] - sum(j*c[j]*a[n-j] for j in range(1, n))/n)
    return b, a, c


def check_4304():
    b = series()[0]
    t = b[:12]
    p = b[:6]
    u = [F(1), F(-1)]
    x = [F(0), F(1)]
    neg = [F(-1)]
    require(sum(min(v, 0)/2**j for j, v in enumerate(t)) > -1, "T sign")
    tp = derivative(t)
    first = plus(times(t, t), times(u, t, derivative(tp)), times(neg, u, tp, tp))
    # jpoly = (1-x) times the lower bound for 1+log(1-x).
    jpoly = plus(times(u, [F(1)] + [F(-1, v) for v in range(1, 11)]),
                 [F()]*11 + [F(-1, 11)])
    r = [(42-12*i+i*(i-1))*v for i, v in enumerate(p)]
    h = plus(times([42], u, u), times([-12], x, u, jpoly),
             times(x, x, plus(times(jpoly, jpoly), times(neg, u))))
    second = plus(times(r, u, u), times(neg, h, t))
    m1 = min(transformed(first, 10, 12))
    m2 = min(transformed(second, 8, 27))
    require((m1, m2) == (F(106397,151200), F(1,126)), "4304 transformed minima")

    def interval(v):
        lo = sum(v**i/i for i in range(1,57))
        hi = lo + v**57/(57*(1-v))
        def exp_series(y):
            return sum(y**i/factorial(i) for i in range(22))
        y = (1-v)*hi
        bl = exp_series((1-v)*lo)
        bu = exp_series(y) + y**22/(factorial(22)*(1-y/23))
        base = value(p, v)
        fixed = 6*base-v*value(derivative(p), v)
        s_lo = (fixed - (6-v+v*hi)*bu)/v**7
        s_hi = (fixed - (6-v+v*lo)*bl)/v**7
        return (bl-base)/v**6, (bu-base)/v**6, s_lo, s_hi

    a, b = F(36108542608684,10**14), F(36108542608685,10**14)
    la, ua, da, ea = interval(a)
    db = interval(b)[3]
    require(db < 0 < da, "derivative bracket")
    require(F(1025598092105,10**14) < la < ua + (b-a)*ea < F(1025598092106,10**14),
            "continuous maximum bracket")
    print(f"PASS 4304: transformed minima {m1}, {m2}; stationary point and value brackets")


def product(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def normsq(a):
    return a[0]**2 + a[1]**2


def exp_pair(numerator, denominator, n):
    # Horner form of the degree n exponential polynomial at a Gaussian rational.
    pair, d = (1, 0), 1
    for i in range(n, 0, -1):
        pair = product(pair, numerator)
        d *= i*denominator
        pair = (pair[0]+d, pair[1])
    return pair, d


def check_4330():
    _, a, c = series()
    require(len(a)==len(c)==36 and min(a[5:])>0 and min(c[4:])>0, "Taylor signs")
    require(F(10,11)**37/12000 > 4*F(2,3)**36, "tail threshold")
    coeff = [c[i+1]/factorial(i) for i in range(5)]
    for j in range(5):
        require(sum(coeff[i]*comb(i,j)*6**(i-j) for i in range(j,5))>0, "shifted")
        require(sum(coeff[i]*6**i*comb(4-i,j-i) for i in range(j+1))>0, "rescaled")

    # The floating log ONLY proposes integer coordinates. Accept or reject them
    # by exact comparisons. Write z = (x+iy)/d and w = 1-z.
    scale = 10**10
    for j in range(1024):
        t, h = 2*j+1, 2048
        d = 2*(h*h+t*t)
        for sign in (-1, 1):
            z = (sign*3*(h*h-t*t), 6*h*t)
            w = (d-z[0], -z[1])
            p = (round(scale*log(hypot(*w)/d)), round(scale*atan2(w[1],w[0])))
            require(normsq(p)<16*scale**2 and -31415900000<p[1]<0, "log candidate")
            a32, d32 = exp_pair(p, scale, 32)
            diff = (a32[0]*d-w[0]*d32, a32[1]*d-w[1]*d32)
            require(normsq(diff)*(2*10**9)**2 < (d*d32)**2, "exp32")
            minus_wp = product((-w[0],-w[1]),p)
            require(normsq(minus_wp) < 100*(scale*d)**2, "product")
            a48, d48 = exp_pair(minus_wp, scale*d, 48)
            num = (2*d*d*((d+z[0])*d48-d*a48[0]), 2*d*d*(z[1]*d48-d*a48[1]))
            cube = product(product(z,z),z)
            real = num[0]*cube[0]+num[1]*cube[1]
            den = d48*normsq(cube)
            require(100*real > 32*den, "real part")
            require(100*normsq(num) < 529*d48**2*normsq(cube), "magnitude")
    print("PASS 4330: finite coefficients, tail comparison, two polynomial signs and 2048 centers")


if __name__ == "__main__":
    check_4304()
    check_4330()

