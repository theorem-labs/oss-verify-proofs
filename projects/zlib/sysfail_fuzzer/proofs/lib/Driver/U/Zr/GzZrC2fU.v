(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzWriteRun GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrW4U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.

Lemma rw_cells_nth : forall (m : mem) A (cs : list cell) (k : nat) (c : cell),
  nth_error cs k = Some c -> rw_cells PS m A cs -> rw_cells PS m (A + Z.of_nat (cells_size (firstn k cs))) [c].
Proof.
  intros m A cs k c E [[Hwf Hb] Hw].
  destruct (nth_error_split cs k c E) as (l1 & l2 & Ecs & Hl1). subst cs.
  rewrite <- Hl1, firstn_app_exact.
  apply cells_wf_app in Hwf. destruct Hwf as [W1 [Wc W2]].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes] in Hb.
  apply bytes_at_app in Hb. destruct Hb as [_ Hb]. apply bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite cells_bytes_length in Hb by exact W1.
  split; [split; [cbn [cells_wf]; split; [exact Wc| exact I]|]|].
  - cbn [cells_bytes]. rewrite app_nil_r. exact Hb.
  - rewrite cells_size_app in Hw. cbn [cells_size] in Hw |- *.
    apply (wr_at_sub PS m A _ _ _ Hw); lia.
Qed.

 
Lemma gz_cells_ni : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells PS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  rw_cells PS m (p + 136) [c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 H L1 L2.
  pose proof (rw_cells_nth m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 26
                (c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))) eq_refl H) as H'.
  replace (Z.of_nat (cells_size (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))))
    with 136 in H' by reflexivity.
  exact H'.
Qed.

 
Lemma wokx_frame : forall g g', gz_err g' = gz_err g -> gz_msg g' = gz_msg g -> gz_strm g' = gz_strm g ->
  gz_path g' = gz_path g -> GzWriteRun.gz_wokx g -> GzWriteRun.gz_wokx g'.
Proof.
  intros g g' E1 E2 E3 E4 (XA & XB & XC). unfold GzWriteRun.gz_wokx. rewrite E1, E2, E3.
  split; [exact XA|]. split; [exact XB|]. unfold GzPathS.gz_path_ok in *. rewrite E4. exact XC.
Qed.

Lemma wok_set_in : forall g b bs s1, gz_wok g -> gz_in g = Some (b, bs) -> length s1 = length bs -> byte_list s1 ->
  gz_wok (gz_set_in (Some (b, s1)) g).
Proof.
  intros g b bs s1 W Ein Hl Hbl. unfold gz_wok in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_in gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size gz_in gz_out gz_strm gz_avail_in
       gz_next_in gz_next_out gz_next gz_avail_out].
  do 8 (split; [assumption|]). split.
  - intros Hs. destruct (W9 Hs) as (? & ? & ? & _). congruence.
  - intros Hs. destruct (W10 Hs) as (E1 & (b0 & bs0 & Ei0 & Hz0 & Hb0) & E3 & E4 & E5).
    rewrite Ein in Ei0. injection Ei0 as <- <-.
    split; [exact E1|]. split; [exists b, s1; split; [reflexivity| split; [unfold zlen in *; rewrite Hl; exact Hz0| exact Hbl]]|].
    split; [exact E3|]. split; [exact E4| exact E5].
Qed.

Lemma wok_pass : forall g n, gz_wok g -> gz_size g <> 0 -> 0 < n <= gz_size g ->
  gz_wok (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g)).
Proof.
  intros g n W Hs Hn. unfold gz_wok in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_in gz_set_next_in gz_set_avail_in gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size
       gz_in gz_out gz_strm gz_avail_in gz_next_in gz_next_out gz_next gz_avail_out].
  do 8 (split; [assumption|]). split; [intros H; exfalso; exact (Hs H)|].
  intros _. destruct (W10 Hs) as (E1 & E2 & _ & E4 & E5).
  split; [exact E1|]. split; [exact E2|]. split; [| split; [exact E4| exact E5]].
  right. exists 0. split; [reflexivity|]. lia.
Qed.

Lemma wok_zupd : forall g n, gz_wok g -> 0 <= n - gz_avail_in g <= gz_skip g -> gz_wok (GzZrW4U.zupd n g).
Proof.
  intros g n W Hk. unfold gz_wok, GzZrW4U.zupd in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_skip gz_set_pos gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size
       gz_in gz_out gz_strm gz_avail_in gz_next_in gz_next_out gz_next gz_avail_out].
  do 4 (split; [assumption|]). split; [lia|]. do 3 (split; [assumption|]). split; assumption.
Qed.

Lemma wok_fail : forall g, gz_wok g -> gz_size g <> 0 -> gz_wok (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)).
Proof.
  intros g W Hs. unfold gz_wok in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_next_in gz_set_avail_in gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size
       gz_in gz_out gz_strm gz_avail_in gz_next_in gz_next_out gz_next gz_avail_out].
  do 8 (split; [assumption|]). split; [intros H; exfalso; exact (Hs H)|].
  intros _. destruct (W10 Hs) as (E1 & E2 & _ & E4 & E5).
  split; [exact E1|]. split; [exact E2|]. split; [| split; [exact E4| exact E5]].
  left. split; [reflexivity|]. right. exists 0. split; [reflexivity|]. lia.
Qed.
