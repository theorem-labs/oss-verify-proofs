(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Open Scope Z_scope.

Section GzErrorCellsSAU.
  Variable segs : list Segment.

   
  Lemma ge_cells_split : forall (m : word -> option byte) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    rw_cells segs m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat ->
    rw_cells segs m p (firstn 6 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
    /\ rw_cells segs m (p + 32) [C8 (Z_to_bv 64 pa)]
    /\ rw_cells segs m (p + 40) (firstn 16 (skipn 7 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))
    /\ rw_cells segs m (p + 120) [C4 (Z_to_bv 64 (gz_err g))]
    /\ rw_cells segs m (p + 124) [CB 4 pad2]
    /\ rw_cells segs m (p + 128) [C8 (Z_to_bv 64 ma)]
    /\ rw_cells segs m (p + 136) (skipn 26 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
  Proof.
    intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 H L1 L2.
    set (cs := GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
    assert (E : cs = firstn 6 cs ++ [C8 (Z_to_bv 64 pa)] ++ firstn 16 (skipn 7 cs) ++ [C4 (Z_to_bv 64 (gz_err g))]
                     ++ [CB 4 pad2] ++ [C8 (Z_to_bv 64 ma)] ++ skipn 26 cs) by (subst cs; reflexivity).
    rewrite E in H.
    assert (S0 : Z.of_nat (cells_size (firstn 6 cs)) = 32).
    { subst cs. reflexivity. }
    assert (S2 : Z.of_nat (cells_size (firstn 16 (skipn 7 cs))) = 80) by (subst cs; reflexivity).
    destruct (proj1 (Startup_kit.rw_cells_app segs m p _ _) H) as [K0 R0]. rewrite S0 in R0.
    destruct (proj1 (Startup_kit.rw_cells_app segs m _ _ _) R0) as [K1 R1]. cbn [cells_size csize Nat.add] in R1.
    replace (p + 32 + Z.of_nat 8) with (p + 40) in R1 by lia.
    destruct (proj1 (Startup_kit.rw_cells_app segs m _ _ _) R1) as [K2 R2]. rewrite S2 in R2.
    replace (p + 40 + 80) with (p + 120) in R2 by lia.
    destruct (proj1 (Startup_kit.rw_cells_app segs m _ _ _) R2) as [K3 R3]. cbn [cells_size csize Nat.add] in R3.
    replace (p + 120 + Z.of_nat 4) with (p + 124) in R3 by lia.
    destruct (proj1 (Startup_kit.rw_cells_app segs m _ _ _) R3) as [K4 R4]. cbn [cells_size csize Nat.add] in R4.
    replace (p + 124 + Z.of_nat 4) with (p + 128) in R4 by lia.
    destruct (proj1 (Startup_kit.rw_cells_app segs m _ _ _) R4) as [K5 R5]. cbn [cells_size csize Nat.add] in R5.
    replace (p + 128 + Z.of_nat 8) with (p + 136) in R5 by lia.
    exact (conj K0 (conj K1 (conj K2 (conj K3 (conj K4 (conj K5 R5)))))).
  Qed.

  

  Lemma ge_cells_join : forall (m : word -> option byte) p g g' pa ma ma' ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    GzStateP.gz_cells g' pa ma' ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    = firstn 6 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      ++ [C8 (Z_to_bv 64 pa)]
      ++ firstn 16 (skipn 7 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      ++ [C4 (Z_to_bv 64 (gz_err g'))] ++ [CB 4 pad2] ++ [C8 (Z_to_bv 64 ma')]
      ++ skipn 26 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat ->
    rw_cells segs m p (firstn 6 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) ->
    rw_cells segs m (p + 32) [C8 (Z_to_bv 64 pa)] ->
    rw_cells segs m (p + 40) (firstn 16 (skipn 7 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))) ->
    rw_cells segs m (p + 120) [C4 (Z_to_bv 64 (gz_err g'))] ->
    rw_cells segs m (p + 124) [CB 4 pad2] ->
    rw_cells segs m (p + 128) [C8 (Z_to_bv 64 ma')] ->
    rw_cells segs m (p + 136) (skipn 26 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) ->
    rw_cells segs m p (GzStateP.gz_cells g' pa ma' ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
  Proof.
    intros m p g g' pa ma ma' ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 E L1 K0 K1 K2 K3 K4 K5 K6.
    rewrite E.
    set (cs := GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
    assert (S0 : Z.of_nat (cells_size (firstn 6 cs)) = 32).
    { subst cs. reflexivity. }
    assert (S2 : Z.of_nat (cells_size (firstn 16 (skipn 7 cs))) = 80) by (subst cs; reflexivity).
    apply (proj2 (Startup_kit.rw_cells_app segs m p _ _)). split; [exact K0|]. rewrite S0.
    apply (proj2 (Startup_kit.rw_cells_app segs m _ _ _)). split; [exact K1|]. cbn [cells_size csize Nat.add].
    replace (p + 32 + Z.of_nat 8) with (p + 40) by lia.
    apply (proj2 (Startup_kit.rw_cells_app segs m _ _ _)). split; [exact K2|]. rewrite S2.
    replace (p + 40 + 80) with (p + 120) by lia.
    apply (proj2 (Startup_kit.rw_cells_app segs m _ _ _)). split; [exact K3|]. cbn [cells_size csize Nat.add].
    replace (p + 120 + Z.of_nat 4) with (p + 124) by lia.
    apply (proj2 (Startup_kit.rw_cells_app segs m _ _ _)). split; [exact K4|]. cbn [cells_size csize Nat.add].
    replace (p + 124 + Z.of_nat 4) with (p + 128) by lia.
    apply (proj2 (Startup_kit.rw_cells_app segs m _ _ _)). split; [exact K5|]. cbn [cells_size csize Nat.add].
    replace (p + 128 + Z.of_nat 8) with (p + 136) by lia.
    exact K6.
  Qed.

   
  Lemma ge_cells_errmsg : forall g e mg pa ma ma' ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    GzStateP.gz_cells (gz_set_errmsg e mg g) pa ma' ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    = firstn 6 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      ++ [C8 (Z_to_bv 64 pa)]
      ++ firstn 16 (skipn 7 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      ++ [C4 (Z_to_bv 64 (gz_err (gz_set_errmsg e mg g)))] ++ [CB 4 pad2] ++ [C8 (Z_to_bv 64 ma')]
      ++ skipn 26 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
  Proof. intros. reflexivity. Qed.
End GzErrorCellsSAU.
