(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzGrowS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGrowArmsS.
Open Scope Z_scope.

Lemma gz_write_arm_cap : GzGrowArmsS.gz_write_arm_cap_stmt.
Proof.
  intros len H. unfold GzGrowS.gzwrite_bound, GzBoundS.GZ_STEP.
  destruct (Z.leb_spec (2 ^ 31) len); lia.
Qed.

Lemma gz_fwrite_arm_cap : GzGrowArmsS.gz_fwrite_arm_cap_stmt.
Proof.
  intros size nitems Hs Hn H. unfold GzGrowS.gzfwrite_bound, GzBoundS.GZ_STEP.
  destruct (Z.eqb_spec size 0) as [E|E]; cbn [orb]; [lia|].
  destruct (Z.leb_spec (2 ^ 64) (size * nitems)); cbn [orb]; lia.
Qed.

Lemma gz_puts_arm_cap : GzGrowArmsS.gz_puts_arm_cap_stmt.
Proof. intros str H. unfold GzBoundS.GZ_STEP. lia. Qed.

Lemma gz_direct_arm_cap : GzGrowArmsS.gz_direct_arm_cap_stmt.
Proof. unfold GzGrowArmsS.gz_direct_arm_cap_stmt, GzGrowS.GZ_B2, GzBoundS.GZ_STEP. lia. Qed.
