(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/B/R_cache_defs_x.v, AUX lemmas the compress-both R_cache_defs has and P3 W5B/A/R_cache_defs
   lacks, copied byte for byte from compress-both B/R_cache_defs.v (md5                                 ) lines 71-76 *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Open Scope Z_scope.

Lemma shl32_shr32 : forall x, (0 <= x < 2^32)%Z -> Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 32 = x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia.
  change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia. apply Z.div_mul. lia.
Qed.
