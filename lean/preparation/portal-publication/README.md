# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do means at least as large as the geometric mean yield class A matrices?

## Original statement

    Let $m:(0,\infty)\times(0,\infty)\to(0,\infty)$ be a mean in the sense specified in the assumptions. Suppose that $m(a,b)\ge \sqrt{ab}$ for every $a,b>0$.
    
    For each positive integer $n$ and each family of positive real numbers $\lambda_1,\ldots,\lambda_n$, let $M=[m(\lambda_i,\lambda_j)]_{i,j=1}^n$. A real symmetric matrix belongs to class $\mathcal A$ if all its entries are strictly positive and it has exactly one strictly positive eigenvalue, counted with multiplicity.
    
    Must $M$ belong to class $\mathcal A$ for every such mean, every $n$, and every such family?

## Source or original work

    Rajendra Bhatia and Tanvi Jain, Mean matrices and conditional negativity, Electronic Journal of Linear Algebra, volume 29, pages 206 to 222, March 2016 journal PDF. Section One, first question on printed page 208 and PDF page 3.

## Definitions and assumptions

    A mean $m$ is symmetric, satisfies $\min(a,b)\le m(a,b)\le\max(a,b)$ for every $a,b>0$, and satisfies $m(ca,cb)=c\,m(a,b)$ for every $a,b,c>0$. It is nondecreasing in each variable and jointly continuous on the positive quadrant. The inputs $\lambda_1,\ldots,\lambda_n$ may repeat.
