# Exact checks of strict interlacing (Section 7 of the paper).
# f strictly interlaces g: f interlaces g and gcd(f, g) is a power of x (no common negative root).
# Usage: julia Strict.jl N NQ N0   (all statements for N0 <= n <= N, pairs of Q_{n-1} for n <= NQ; N0 = 2 by default)
include(joinpath(@__DIR__, "Antiprism.jl"))
using .Antiprism
const A = Antiprism

xpower(c) = all(iszero, c[1:end-1])                    # monic gcd equal to x^k
coprime(f, g) = A.deg(A.pgcd(f, g)) == 0
squarefree(f) = A.deg(A.pgcd(f, A.deriv(f))) == 0
strict(f, g) = interlaces(f, g) && xpower(A.pgcd(f, g))

function apoly(n)                                        # a_n = h_n - x b_n
    A.psub(hpoly(n), A.shift(bpoly(n), 1))
end

function run_strict(N, NQ, N0 = 2; io = stdout)
    nchk = 0
    ok(b, msg) = (b || error("FAILED: " * msg); nchk += 1)
    # negative controls: a common negative root must be detected
    ok(interlaces([1, 1], [2, 3, 1]) && !strict([1, 1], [2, 3, 1]), "negative control (x+1, (x+1)(x+2))")
    ok(interlaces([1, 1], [1, 2, 1]) && !strict([1, 1], [1, 2, 1]), "negative control (x+1, (x+1)^2)")
    ok(strict([0, 1], [0, 1, 1]), "positive control (x, x(x+1))")
    for n in N0:N
        h = hpoly(n); R = rev(h, n - 1); b = bpoly(n + 1)
        if n <= NQ
            f = [j < n ? qpoly(n - 1 - j, j) : qpoly(0, n) for j in 0:n]
            for j in 0:n-1, l in j+1:n
                ok(strict(f[j+1], f[l+1]), "Q_{n-1} strict ($j,$l), n=$n")
            end
        end
        ok(squarefree(h), "h_n simple roots, n=$n")
        ok(coprime(h, R), "gcd(h_n, rev h_n) = 1, n=$n")
        ok(strict(hpoly(n - 1), h), "h_{n-1} strictly interlaces h_n, n=$n")
        ok(coprime(h, b) && squarefree(b), "gcd(h_n, b_{n+1}) = 1 and b_{n+1} simple, n=$n")
        ok(strict(b, h), "b_{n+1} strictly interlaces h_n, n=$n")
        ok(coprime(h, A.shift(b, 1)), "MAIN: h_n and theta_{n+1} share no root, n=$n")
        ok(coprime(hpoly(n - 1), apoly(n)), "h_{n-1} and a_n share no root, n=$n")
        ok(interlaces(hpoly(n - 1), apoly(n)), "h_{n-1} interlaces a_n, n=$n")
        println(io, "n = $n  ok  (checks so far: $nchk)"); flush(io)
    end
    nchk
end

N = length(ARGS) > 0 ? parse(Int, ARGS[1]) : 20
NQ = length(ARGS) > 1 ? parse(Int, ARGS[2]) : 18
N0 = length(ARGS) > 2 ? parse(Int, ARGS[3]) : 2
total = run_strict(N, NQ, N0)
println("ALL $total STRICT CHECKS PASSED for $N0 <= n <= $N (pairs of Q_{n-1} for n <= $NQ)")
