(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM GzBoundS GzGrowS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGrowArmsS.
Open Scope Z_scope.

Lemma gz_read_arm_cap : GzGrowArmsS.gz_read_arm_cap_stmt.
Proof. intros len H. unfold GzGrowS.GZ_B2, GzBoundS.GZ_STEP. lia. Qed.
Lemma gz_getc_arm_cap : GzGrowArmsS.gz_getc_arm_cap_stmt.
Proof. unfold GzGrowArmsS.gz_getc_arm_cap_stmt, GzGrowS.GZ_B2, GzBoundS.GZ_STEP. lia. Qed.
Lemma gz_fread_arm_cap : GzGrowArmsS.gz_fread_arm_cap_stmt.
Proof.
  intros size nitems Hs Hn H. unfold GzGrowS.gzfread_bound, GzGrowS.GZ_B2, GzBoundS.GZ_STEP.
  destruct (Z.eqb_spec size 0) as [E|E]; cbn [negb andb].
  - subst size. rewrite Z.mul_0_l. lia.
  - destruct (Z.leb_spec (2 ^ 64) (size * nitems)) as [O|O]; cbn [andb]; [lia |].
    destruct H as [H|[H|H]]; lia.
Qed.
Lemma gz_seek_arm_cap : GzGrowArmsS.gz_seek_arm_cap_stmt.
Proof.
  intros g offset whence mag Hm H. unfold GzGrowS.gzseek_bound, GzGrowS.GZ_B2, GzBoundS.GZ_STEP.
  destruct H as [H|H].
  - destruct (GzSeekM.gzseek64_plan g offset whence); lia.
  - rewrite H. lia.
Qed.
