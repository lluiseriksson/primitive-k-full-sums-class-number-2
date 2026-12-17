import H2
open H2
#eval [splitCost,arch12,arch6,smallArch,massLimit,feeSaving,yCost]
#eval ([(2,1,0),(3,1,1),(5,1,2),(7,1,2),(11,1,3),(13,1,3),(17,1,4),(19,1,4),(27,2,3),
        (archArg,10^10,2),(513,512,0),(100,1,6),(62831852,10^7,2),(4,3,0),(9,8,0),(3,2,0)] :
      List (Nat × Nat × Nat)).map (fun (a,b,e) => [a,b,lo a b e,up a b e])
#eval entries.map (fun x => [x.D,bits x.D,x.last,x.reciprocal,thinNum x,thinDen x*q] ++
    [5,6,7,8].flatMap (fun k => [x.heightUp k,x.binaryUp k,num x k,den k]))
#eval ([(2,2,436,0),(2,2,331,1),(6,4,1233,0),(6,4,1000,1),
        (10,8,2135,0),(10,8,1622,1),(12,10,2578,0),(12,10,1959,1),
        (14,12,3020,0),(14,12,2294,1),(16,14,3460,0),(16,14,2628,1),
        (7,5,1462,0),(9,7,1453,1),(4,2,750,0),(4,2,750,0)] :
      List (Nat × Nat × Nat × Nat)).map (fun (c,d,w,e) =>
  let a := d^2*(2*c-d)^2*1000^4
  let b := 384*w^4
  [a,b,lo a b e,up a b e])
#eval [sqrtLo, sqrtLo+1, plusArg, minusArg, cubeUp plusArg, cubeUp minusArg,
       zUp plusArg, zUp minusArg]
