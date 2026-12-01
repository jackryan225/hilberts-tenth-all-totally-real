\\ Run with gp -fq examples/marked_rank_one.gp. See marked_rank_one.md.
check(ok, msg) = if(!ok, error(msg));

prime_factors(g,z) = {
  my(rho = -2 + 3*g - 4*z + 2*g*z, m = 1 + g + 2*z);
  my(n = 2 - 2*g + z - 2*g*z);
  [rho,m,n,rho*m-n];
};

curve_point(s) = [s[1]*s[2]*s[3], s[1]*s[2]*s[3]^2];

certificate() = {
  my(f = x^4 - x^3 + 2*x^2 + x + 1, t = Mod(x,f));
  my(g = -(t^3 + 1)/2, z = (t^3 - 2*t^2 + 2*t - 1)/2);
  my(bn = bnfinit(f,1), nf = bn.nf);
  check(g^2 == g + 1 && z^2 + z + 1 == 0, "field generators");
  check(bnfcertify(bn) && bn.no == 1, "certified class number one");
  check(#bn.fu == 1 && bn.tu[1] == 6, "unit group structure");
  check(abs(bnfisunit(bn,g)[1]) == 1, "generator modulo torsion");

  my(s = prime_factors(g,z), primes = [241,19,31,3691]);
  check(apply(a -> norm(a),s) == primes && vecmin(apply(isprime,primes)), "prime norms");
  my(P = apply(a -> idealfactor(nf,a)[1,1],s));
  my(B = vecprod(s), above = idealprimedec(nf,241));
  my(mark = vecsort(apply(v -> idealval(nf,B,v),above)));
  check(mark == [0,0,0,1], "marked fibre");

  my(gens = concat([z,g],s), rows = matrix(4,6));
  for(i=1,4,
    my(root = nfmodpr(nf,z,P[i]));
    for(j=1,6,
      my(unit = if(j==i+2, gens[j]/B, gens[j]));
      my(value = nfmodpr(nf,unit,P[i])^((primes[i]-1)/3));
      my(k = select(h -> root^h == value, [0,1,2]));
      check(#k == 1, "cubic residue character");
      rows[i,j] = k[1];
    );
  );
  my(A = Mod(rows,3));
  my(E = ellinit([0,0,B,0,0],nf), point = curve_point(s));
  check(ellisoncurve(E,point) && ellisoncurve(E,[0,-B]), "curve points");
  my(coords = matrix(6,2));
  coords[,1] = [0,0,1,1,1,1]~;
  coords[,2] = [0,0,1,1,2,0]~;
  check(B == prod(i=3,6,gens[i]^coords[i,1]), "torsion Kummer class");
  check(point[2] == prod(i=3,6,gens[i]^coords[i,2]), "point Kummer class");
  check(matrank(A)==4 && A*coords==0 && matrank(Mod(coords,3))==2, "upper and lower bounds");

  my(orders = List());
  foreach(idealprimedec(nf,61),v,
    my(b = nfmodpr(nf,B,v));
    check(v.e==1 && v.f==1 && b!=0, "good reduction over Q_61");
    listput(orders,ellcard(ellinit([0,0,b,0,0])));
  );
  check(gcd(Vec(orders))==3, "prime-to-61 torsion bound");
  my(v79 = idealprimedec(nf,79)[1], b79 = nfmodpr(nf,B,v79));
  check(v79.f==1 && b79!=0, "good reduction at 79");
  my(order79 = ellcard(ellinit([0,0,b79,0,0])));
  check(order79 % 61 != 0, "61-primary torsion bound");
  print("Prime norms: ", primes, "\nCubic character matrix: ", rows);
  print("Selmer upper bound: ", 6-matrank(A), ". Independent point classes: ", matrank(Mod(coords,3)));
  print("Reduction orders at 61: ", vecsort(Vec(orders)), ". GCD: 3. Reduction order at a place over 79: ",order79);
};

\\ Apply a = u + v*w to an affine point, with w acting by (x,y) -> (zx,y).
cm_mul(E,P,z,a) = {
  my(poly = lift(a), rotated = [z*P[1],P[2]]);
  elladd(E,ellmul(E,P,polcoef(poly,0)),ellmul(E,rotated,polcoef(poly,1)));
};

parameter(P) = -P[1]/P[2];

frobenius(p,trace,z) = {
  my(bound = sqrtint(4*p\3), omega = Mod(w,w^2+w+1));
  for(v=-bound,bound,
    my(u = (trace+v)/2);
    if(denominator(u)==1 && u^2-u*v+v^2==p && (u+v*z)%p==0, return(u+v*omega));
  );
  error("missing Frobenius");
};

local_squares(g,z,p) = {
  my(s = prime_factors(g,z), conjugate_s = prime_factors(1-g,z));
  my(B = vecprod(s), conjugate_B = vecprod(conjugate_s));
  my(residue_B = Mod(B,p), residue_z = lift(Mod(z,p)));
  my(trace = p+1-ellcard(ellinit([0,0,residue_B,0,0])));
  my(pi = frobenius(p,trace,residue_z), omega = Mod(w,w^2+w+1));
  my(twist = lift((Mod(conjugate_B,p)/residue_B)^(2*(p-1)/3)));
  my(mu = if(twist==residue_z, omega, if(twist==residue_z^2%p, omega^2, error("trivial twist"))));
  my(a = -mu*(1-mu^2)*(1-pi), b = (1-mu^2)*(1-mu*pi));
  check(a+b==3, "splitting multipliers");

  my(E = ellinit([0,0,B,0,0]), conjugate_E = ellinit([0,0,conjugate_B,0,0]));
  my(U = cm_mul(E,ellmul(E,curve_point(s),3),z,a));
  my(V = cm_mul(conjugate_E,ellmul(conjugate_E,curve_point(conjugate_s),3),z,b));
  check(valuation(parameter(U),p)==1 && valuation(parameter(V),p)==1, "formal guards");

  my(h = 2+omega, indices = [h,h^2,h^2+1], left = vector(3), right = vector(3));
  for(i=1,3,
    left[i] = parameter(cm_mul(E,U,z,indices[i]))/parameter(U);
    right[i] = parameter(cm_mul(conjugate_E,V,z,indices[i]))/parameter(V);
    check(padicprec(left[i],p)>=3 && padicprec(right[i],p)>=3, "ratio precision");
    check(valuation(left[i]-right[i],p)>=3, "matching ratios");
  );
  my(square = left[1]^2-left[2], off_by_one = left[1]^2-left[3]);
  check(Mod(square,p^3)==0 && Mod(off_by_one,p^3)==Mod(-1,p^3), "square and negative control");
  print("At (g,z) = ", [lift(Mod(g,p)),residue_z], ", square errors modulo ",p,"^3 are 0 and -1.");
};

run() = {
  certificate();
  my(p = 601);
  foreach(polrootspadic(x^2-x-1,p,30),g,
    foreach(polrootspadic(x^2+x+1,p,30),z,local_squares(g,z,p))
  );
};
iferr(run(),err,print(err);quit(1));
quit;
