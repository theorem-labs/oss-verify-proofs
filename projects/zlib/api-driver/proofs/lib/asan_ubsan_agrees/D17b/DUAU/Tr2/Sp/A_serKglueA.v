(*                         (                   ;                     ): the C-SER compositions' shared helpers, between
            's ENT (A_serEntAW.ser_setupA's post) and the K kit (A_serKkitA r2). Tree path D17b/DUAU/Tr2/Sp/A_serKglueA.v.
   - kframe_ofA: the class-1 frame as ser_setupA leaves it (the three header words, the 96 local bytes at F0 + 24, the flag
     word at F0 + 120, the 16 shadow bytes A_serEntA.ser_shpat) gives kframeA with every local out of scope (-8): the tags
     at F0 + 32 / + 48 and the words at F0 + 64 / + 80 / + 96 / + 112 cut out of the 96 bytes.
       copies (11-15 Both A_serKsplitA.v l.60 / l.79 / l.88, word for word at AU paths): ks_cb_subA, ks_cb1_c1A, ks_cb4_c4A. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serEntA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKhdA A_serKkitA.
Import ListNotations.
Open Scope Z_scope.

(** 11-15 A_serKsplitA.v l.60: a part of a byte blob, the k bytes at offset off, as a blob of their own *)
Lemma ks_cb_subA : forall (m : word -> option byte) (A : Z) (n : nat) (bs : list byte) (off k : nat),
  rw_cells psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB n bs] -> (off + k <= n)%nat ->
  rw_cells psegs m (A + Z.of_nat off) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB k (firstn k (skipn off bs))].
Proof.
  intros m A n bs off k H LE.
  assert (HL : length bs = n) by (destruct H as [[[W _] _] _]; exact W).
  assert (R : rw_cells psegs m A ([OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB off (firstn off bs)]
                                  ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB k (firstn k (skipn off bs))]
                                  ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (n - off - k) (skipn k (skipn off bs))])).
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | | ].
    - cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell_wf]. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes]. rewrite !app_nil_r. rewrite firstn_skipn. apply firstn_skipn.
    - cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]. lia. }
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A _ _)) in R. destruct R as [_ R].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in R. destruct R as [R _].
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in R. rewrite Nat.add_0_r in R. exact R.
Qed.

(** 11-15 A_serKsplitA.v l.79: one byte of a blob as a byte cell *)
Lemma ks_cb1_c1A : forall (m : word -> option byte) (A : Z) (bs : list byte),
  rw_cells psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 1 bs] ->
  exists t : byte, rw_cells psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 t].
Proof.
  intros m A bs H. assert (LN : length bs = 1%nat) by (destruct H as [[[W _] _] _]; exact W).
  destruct bs as [|t [|? ?]]; cbn [length] in LN; try discriminate. exists t.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; tauto| reflexivity| reflexivity].
Qed.

(** 11-15 A_serKsplitA.v l.88: four bytes of a blob as a 4-byte cell (of the word they encode) *)
Lemma ks_cb4_c4A : forall (m : word -> option byte) (A : Z) (bs : list byte),
  rw_cells psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 4 bs] ->
  exists d : word, rw_cells psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 d].
Proof.
  intros m A bs H. assert (LN : length bs = 4%nat) by (destruct H as [[[W _] _] _]; exact W).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.le4_of_bytes bs LN) as E.
  lazymatch type of E with _ ?w = _ => exists w end.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes]. rewrite !app_nil_r. exact E.
Qed.

(** the class-1 frame as ser_setupA leaves it, as the K walks' frame facts *)
Lemma kframe_ofA : forall (m : word -> option byte) (F0 : Z) (w0 w1 w2 FLW : word) (jk : list byte),
  rw_cells psegs m F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 96 jk;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 FLW] ->
  rw_cells psegs m (shadow_of F0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_shpat ->
  kframeA m F0 FLW (-8) (-8) (-8) (-8) (-8) (-8).
Proof.
  intros m F0 w0 w1 w2 FLW jk H SH.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m F0
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w0]
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w2;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 96 jk; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 FLW])) in H.
  destruct H as (HD & H). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w2]
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 96 jk; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 FLW])) in H.
  destruct H as (_ & H). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 96 jk] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 FLW])) in H.
  destruct H as (JK & TL). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in TL.
  replace (F0 + 8 + 16) with (F0 + 24) in JK by lia.
  replace (F0 + 8 + 16 + 96) with (F0 + 120) in TL by lia.
  pose proof (ks_cb_subA m (F0 + 24) 96 jk 8 1 JK ltac:(lia)) as P32.
  pose proof (ks_cb_subA m (F0 + 24) 96 jk 24 1 JK ltac:(lia)) as P48.
  pose proof (ks_cb_subA m (F0 + 24) 96 jk 40 4 JK ltac:(lia)) as P64.
  pose proof (ks_cb_subA m (F0 + 24) 96 jk 56 4 JK ltac:(lia)) as P80.
  pose proof (ks_cb_subA m (F0 + 24) 96 jk 72 4 JK ltac:(lia)) as P96.
  pose proof (ks_cb_subA m (F0 + 24) 96 jk 88 4 JK ltac:(lia)) as P112.
  replace (F0 + 24 + Z.of_nat 8) with (F0 + 32) in P32 by lia.
  replace (F0 + 24 + Z.of_nat 24) with (F0 + 48) in P48 by lia.
  replace (F0 + 24 + Z.of_nat 40) with (F0 + 64) in P64 by lia.
  replace (F0 + 24 + Z.of_nat 56) with (F0 + 80) in P80 by lia.
  replace (F0 + 24 + Z.of_nat 72) with (F0 + 96) in P96 by lia.
  replace (F0 + 24 + Z.of_nat 88) with (F0 + 112) in P112 by lia.
  unfold kframeA.
  split; [exists w0; exact HD|].
  split; [exact (ks_cb1_c1A m _ _ P32)|].
  split; [exact (ks_cb1_c1A m _ _ P48)|].
  split; [exact (ks_cb4_c4A m _ _ P64)|].
  split; [exact (ks_cb4_c4A m _ _ P80)|].
  split; [exact (ks_cb4_c4A m _ _ P96)|].
  split; [exact (ks_cb4_c4A m _ _ P112)|].
  split; [exact TL|].
  exact SH.
Qed.
