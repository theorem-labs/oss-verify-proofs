(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import PblShare.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition pbl_P128_q : list Z := [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 726; 726; 726; 726; 1750; 1750; 1750; 2734; 6048; 6048; 6048; 6048; 16].
Definition pbl_P128_r : list Z := [16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 16; 957; 957; 1981; 1981; 5053; 5053; 11365; 11365].
Definition pbl_P128_u : list Z := [0; 0; 0; 0; 0; 0; 0; 0; 0; 594; 1618; 2642; 3666; 4690; 5714; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0].
Definition pbl_P128_v : list Z := [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 430; 1454; 2478; 3502; 4526; 5550; 6574; 0; 0; 0; 0; 0; 0; 0; 0].
Definition pbl_P128 : pbl_prices := {|
  pP1 := 346; pP2 := 1126; pP3 := 1126; pK1 := 39322; pK2 := 6234;
  pN := 4916; pM := (-1832); pE := 3994;
  pq := fun k => nth (Z.to_nat (k - 257)) pbl_P128_q 0; pr := fun d => nth (Z.to_nat d) pbl_P128_r 0;
  pu := fun a => nth (Z.to_nat a) pbl_P128_u 0; pv := fun b => nth (Z.to_nat b) pbl_P128_v 0 |}.

 
Definition pbl_P256_q : list Z := [0; 0; 0; 0; 0; 0; 0; 0; 630; 630; 630; 630; 1654; 1654; 1654; 1654; 2883; 2883; 2883; 2883; 6774; 6774; 6774; 8397; 16921; 16921; 16921; 16921; 80].
Definition pbl_P256_r : list Z := [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 492; 492; 1516; 1516; 2591; 2591; 6221; 6221; 10963; 10963; 25792; 25792].
Definition pbl_P256_u : list Z := [0; 0; 0; 0; 0; 0; 66; 0; 0; 760; 1784; 2808; 3832; 4856; 5880; 6904; 7928; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0].
Definition pbl_P256_v : list Z := [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 43; 0; 0; 264; 1288; 2312; 3336; 4360; 5384; 6408; 7432; 8456; 0; 0; 0; 0; 0; 0].
Definition pbl_P256 : pbl_prices := {|
  pP1 := 565; pP2 := 1229; pP3 := 1229; pK1 := 44939; pK2 := 10029;
  pN := 4412; pM := (-1626); pE := 3593;
  pq := fun k => nth (Z.to_nat (k - 257)) pbl_P256_q 0; pr := fun d => nth (Z.to_nat d) pbl_P256_r 0;
  pu := fun a => nth (Z.to_nat a) pbl_P256_u 0; pv := fun b => nth (Z.to_nat b) pbl_P256_v 0 |}.
