(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA DefQueryScopeA DefQueryPairA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Module P := DefQueryPairA.
Module LK := ArmLocalKitSA.

Lemma shadow_writable FB m s : FB mod 64=0 ->
  LK.dfk_rest2A FB 496 20 62 3 m -> P.shp FB m s ->
  shw psegsAUS m FB SAU_DS_FKN.
Proof.
  intros aligned (_ & _ & _ & first & last) sh. apply P.sh_cells in sh.
  destruct first as [_ one]. destruct sh as [_ two]. destruct last as [_ three].
  change (Mem.wr_at psegsAUS m (shadow_of FB) 62) in one.
  change (Mem.wr_at psegsAUS m (shadow_of FB+62) 3) in two.
  replace (shadow_of FB+62+3) with (shadow_of FB+65) in three by lia.
  change (Mem.wr_at psegsAUS m (shadow_of FB+65) 43) in three.
  destruct one as (lo & h1 & a). destruct two as (_ & h2 & b). destruct three as (_ & h3 & c).
  unfold shw. replace (Z.of_nat (nshz FB SAU_DS_FKN)) with 108 by
    (unfold nshz,SAU_DS_FKN;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  split;[lia|]. split;[lia|]. intros i hi.
  destruct (Z_lt_dec i 62) as [x|x];[apply a;lia|].
  destruct (Z_lt_dec i 65) as [y|y].
  - replace (shadow_of FB+i) with (shadow_of FB+62+(i-62)) by lia. apply b;lia.
  - replace (shadow_of FB+i) with (shadow_of FB+65+(i-65)) by lia. apply c;lia.
Qed.
