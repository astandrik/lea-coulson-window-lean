"""Reproduce the paper's grid, decimal bounds and decisions with rational arithmetic.

Fractions encode both ends of each interval. No floating-point powers or
transcendental functions are used. The universal claims are checked by Lean.
"""
import argparse
from fractions import Fraction as F
from math import floor, ceil
import json
from pathlib import Path

HERE = Path(__file__).parent.resolve()
SCALE = 10**18
KS = tuple(range(2, 13)) + (16, 20, 24, 32, 48, 64, 100)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def polynomial(x):
    return 1 + x - x**3/2 - x**4/3 - x**5/12


def main_term(x):
    return x*x/2 + x**3/3 + x**4/12


def bracket(x):
    # For x=p/n, B(x)^n = (n/(n-p))^(n-p). Thus both tests are rational.
    p, n = x.numerator, x.denominator
    require(0 < x <= F(1, 2), "sample outside range")
    rhs = F(n, n-p)**(n-p)
    const, step = polynomial(x), x**6/SCALE
    lo, hi = 0, SCALE//50
    while lo+1 < hi:
        mid = (lo+hi)//2
        if (const+step*mid)**n < rhs:
            lo = mid
        else:
            hi = mid
    require(0 < (const+step*lo)**n < rhs < (const+step*hi)**n, f"power test at {x}")
    return F(lo, SCALE), F(hi, SCALE)


def fmt(v, places=12):
    sign = "-" if v < 0 else ""
    v = abs(v)
    integer = round(v * 10**places)
    return sign + str(integer // 10**places) + "." + str(integer % 10**places).zfill(places)


def text(interval, places=12):
    a, b = interval
    require(a <= b and fmt(a, places) == fmt(b, places), f"undecided rounding at {interval}")
    return fmt(a, places)


def sample(k, d):
    x = F(1,k)
    a, c, r = F(8840875056, 10**12), F(2669317090, 10**12), F(507542, 10**9)
    mid = 1 - main_term(x) + (a + c*x)*x**5
    low, high = mid-r*x**5, mid+r*x**5
    decision = "no" if d <= low else "yes" if d > high else "power"
    truth = "yes" if (1+d/k)**k > F(k,k-1)**(k-1) else "no"
    require(decision == "power" or decision == truth, "invalid screening result")
    scale = 10**15
    lower = F(floor(low*scale), scale)
    upper = F(ceil(high*scale), scale)
    require(lower <= low < high <= upper, "inward rounding")
    return dict(d=fmt(d,9), lower=fmt(lower,15), upper=fmt(upper,15),
                screen=decision, exact=truth)


def records():
    q = {k: bracket(F(1, k)) for k in KS}
    b = F(1,120)
    m = tuple(2*(y-b) for y in q[2])
    E = tuple((q[3][i]-b-m[1-i]/3)/2 for i in (0,1))
    A = tuple(b+e for e in E)
    E5 = tuple((y-b)/2 for y in q[3])
    ratio = (E[0]/E5[1], E[1]/E5[0])
    require(F(5328,10000) < ratio[0] < ratio[1] < F(533,1000), "degree comparison")
    require(q[5][0] > q[2][1] > q[2][0] > q[6][1], "exceptional ordering")
    require(all(q[i][0]>q[j][1] for i,j in zip(KS[1:],KS[2:])), "ordering")
    floors = [int(q[i][0]*10**12) for i in range(2,7)]
    require(floors == [9667991878,10238189142,10003842933,9761524159,9567487115], "floors")
    grid = []
    for k in KS:
        x = F(1,k)
        errors = tuple(q[k][i] - A[1-i] - m[1-i]*x for i in (0,1))
        if k >= 4:
            require(-E[0] < errors[0] <= errors[1] < E[0], f"inactive point {k}")
        else:
            target = (-E[1],-E[0]) if k == 2 else E
            require(errors[0] <= target[1] and target[0] <= errors[1], "contacts")
        grid.append(dict(K=k, q=text(q[k]), signed_error=text(errors),
                         floor_1e12=int(q[k][0]*10**12)))
    off = bracket(F(3,10))
    offerr = tuple(off[i]-A[1-i]-m[1-i]*F(3,10) for i in (0,1))
    offlower = (off[0]-b-m[1]*F(3,10))/2
    require(offlower>F(51993,10**8)>E[1], "off-grid separation")
    screen = [sample(10, F(t, 10**9)) for t in (994658400,994658424,994658425,994658500)]
    require([(r["screen"],r["exact"]) for r in screen] ==
            [("no","no"),("power","no"),("power","yes"),("yes","yes")], "examples")
    return dict(grid=grid, a=text(A), slope=text(m), E6=text(E), E5=text(E5),
                ratio=text(ratio), reduction_percent=text(((1-ratio[1])*100,(1-ratio[0])*100),6),
                off_q=text(off), off_error=text(offerr), extra_point_lower_floor_1e10=int(offlower*10**10),
                K10=screen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", action="store_true", dest="show")
    args = parser.parse_args()
    data = records()
    if args.show:
        print(json.dumps(data, indent=2))
    else:
        require(data==json.loads((HERE/"numbers.json").read_text()), "numbers.json mismatch")
        print(f"PASS: {len(KS)} grid brackets, both radii, off-grid control and four K=10 examples")
        print(f"E6={data['E6']}, E5={data['E5']}, reduction={data['reduction_percent']}%")


if __name__ == "__main__":
    main()
