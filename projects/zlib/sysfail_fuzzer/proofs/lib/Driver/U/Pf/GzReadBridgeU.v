(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Notation mem := (word -> option byte) (only parsing).

 
Lemma rw_cells_rebytes : forall m A cs cs', rw_cells psegsUS m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells psegsUS m A cs'.
Proof.
  intros m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

Lemma rw_cells_split2 : forall m A cs1 cs2, rw_cells psegsUS m A (cs1 ++ cs2) ->
  rw_cells psegsUS m A cs1 /\ rw_cells psegsUS m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[Hwf Hb] Hw]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [B1 B2].
  rewrite (cells_bytes_length cs1 W1) in B2.
  rewrite cells_size_app, Nat2Z.inj_add in Hw. destruct Hw as (Hw0 & Hw1 & Hw2).
  split; (split; [split; assumption|]); unfold wr_at; (split; [lia|]); (split; [lia|]); intros i Hi.
  - apply Hw2. lia.
  - replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply Hw2. lia.
Qed.

Lemma rw_cells_join2 : forall m A cs1 cs2, rw_cells psegsUS m A cs1 ->
  rw_cells psegsUS m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells psegsUS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (Ha0 & Ha1 & Ha2)] [[W2 B2] (Hb0 & Hb1 & Hb2)].
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
  - rewrite cells_size_app, Nat2Z.inj_add. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))) as [L|L]; [apply Ha2; lia|].
    replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply Hb2. lia.
Qed.

 
Definition pad0_of (pad1 : list byte) (jk ag : Z) (pad2 : list byte) : list byte := pad1 ++ le4 (wz jk) ++ le4 (wz ag) ++ pad2.

Lemma pad0_parts : forall pad1 jk ag pad2, length pad1 = 4%nat -> length pad2 = 4%nat ->
  firstn 4 (pad0_of pad1 jk ag pad2) = pad1
  /\ firstn 4 (skipn 4 (pad0_of pad1 jk ag pad2)) = le4 (wz jk)
  /\ firstn 4 (skipn 8 (pad0_of pad1 jk ag pad2)) = le4 (wz ag)
  /\ firstn 4 (skipn 12 (pad0_of pad1 jk ag pad2)) = pad2.
Proof.
  intros pad1 jk ag pad2 L1 L2. unfold pad0_of.
  assert (LJ : length (le4 (wz jk)) = 4%nat) by reflexivity.
  assert (LA : length (le4 (wz ag)) = 4%nat) by reflexivity.
  split; [| split; [| split]].
  - rewrite firstn_app, L1. replace (4 - 4)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. apply firstn_all2. lia.
  - rewrite skipn_app, L1. replace (4 - 4)%nat with 0%nat by lia. rewrite skipn_all2 by lia. cbn [app]. rewrite skipn_O.
    rewrite firstn_app, LJ. replace (4 - 4)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. apply firstn_all2. lia.
  - rewrite skipn_app, L1. rewrite skipn_all2 by lia. cbn [app]. rewrite skipn_app, LJ.
    replace (8 - 4 - 4)%nat with 0%nat by lia. rewrite skipn_all2 by lia. cbn [app]. rewrite skipn_O.
    rewrite firstn_app, LA. replace (4 - 4)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. apply firstn_all2. lia.
  - rewrite skipn_app, L1. rewrite skipn_all2 by lia. cbn [app]. rewrite skipn_app, LJ. rewrite skipn_all2 by lia.
    cbn [app]. rewrite skipn_app, LA. replace (12 - 4 - 4 - 4)%nat with 0%nat by lia. rewrite skipn_all2 by lia.
    cbn [app]. rewrite skipn_O. apply firstn_all2. lia.
Qed.

 
Definition rd_head (g : gzst) (pa ma ia oa nxw st jk hw ef rs fn : Z) (pad1 pad2 : list byte) : list cell :=
  RehostTac.gz_head (gz_have g) nxw (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
    hw st ef (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
    (pad0_of pad1 jk (gz_again g) pad2) (le4 (wz fn)).

 
Definition zs_cur (ni ai no ao : Z) (zr1 zr2 : list byte) : list cell :=
  [GzStateP.c8 ni; GzStateP.c4 ai; CB 12 zr1; GzStateP.c8 no; GzStateP.c4 ao; CB 76 zr2].

Lemma gz_cells_view : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m p
    (rd_head g pa ma ia oa (if GzStateP.gz_next_live g then oa + gz_next g else nx)
       (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st) (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk)
       (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw) (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef)
       (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs) (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn)
       pad1 pad2)
  /\ rw_cells psegsUS m (p + 136)
       (zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
          (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
          (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 H.
  unfold GzStateP.gz_cells in H.
  match type of H with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?c11 :: ?c12
       :: ?c13 :: ?c14 :: ?c15 :: ?c16 :: ?c17 :: ?c18 :: ?c19 :: ?c20 :: ?c21 :: ?c22 :: ?c23 :: ?c24 :: ?c25 :: ?c26
       :: ?rest) =>
    change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: c12 :: c13 :: c14 :: c15 :: c16 :: c17
            :: c18 :: c19 :: c20 :: c21 :: c22 :: c23 :: c24 :: c25 :: c26 :: rest)
      with ([c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14; c15; c16; c17; c18; c19; c20; c21; c22; c23;
             c24; c25; c26] ++ rest) in H end.
  apply rw_cells_split2 in H. destruct H as [H1 H2].
  pose proof H1 as [[W1 _] _]. cbn [cells_wf cell_wf] in W1.
  split.
  - eapply rw_cells_rebytes; [exact H1| |].
    + unfold rd_head, RehostTac.gz_head. destruct (pad0_parts pad1 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk)
                                                     (gz_again g) pad2 L1 L2) as (E1 & E2 & E3 & E4).
      rewrite E1, E2, E3, E4. cbn [cells_wf cell_wf]. rewrite L1, L2. repeat split; reflexivity.
    + unfold rd_head, RehostTac.gz_head. destruct (pad0_parts pad1 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk)
                                                     (gz_again g) pad2 L1 L2) as (E1 & E2 & E3 & E4).
      rewrite E1, E2, E3, E4. reflexivity.
  - unfold zs_cur. exact H2.
Qed.

 
Lemma gz_cells_unview : forall (m : mem) p (have nxw pos mode fd pa size want ia oa direct hw st ef past level strategy
                                  rs skip err ma jk ag fn : Z) (pad1 pad2 : list byte) (cur : list cell),
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  rw_cells psegsUS m p
    (RehostTac.gz_head have nxw pos mode fd pa size want ia oa direct hw st ef past level strategy rs skip 0 err ma
       (pad0_of pad1 jk ag pad2) (le4 (wz fn))) ->
  rw_cells psegsUS m (p + 136) cur ->
  rw_cells psegsUS m p
    ([GzStateP.c4 have; CB 4 pad1; GzStateP.c8 nxw; GzStateP.c8 pos; GzStateP.c4 mode; GzStateP.c4 fd; GzStateP.c8 pa;
      GzStateP.c4 size; GzStateP.c4 want; GzStateP.c8 ia; GzStateP.c8 oa; GzStateP.c4 direct; GzStateP.c4 jk;
      GzStateP.c4 hw; GzStateP.c4 ag; GzStateP.c8 st; GzStateP.c4 ef; GzStateP.c4 past; GzStateP.c4 level;
      GzStateP.c4 strategy; GzStateP.c4 rs; GzStateP.c4 fn; GzStateP.c8 skip; GzStateP.c4 err; CB 4 pad2;
      GzStateP.c8 ma] ++ cur).
Proof.
  intros m p have nxw pos mode fd pa size want ia oa direct hw st ef past level strategy rs skip err ma jk ag fn pad1 pad2
    cur L1 L2 H1 H2.
  apply rw_cells_join2; [| exact H2].
  destruct (pad0_parts pad1 jk ag pad2 L1 L2) as (E1 & E2 & E3 & E4).
  unfold RehostTac.gz_head in H1. rewrite E1, E2, E3, E4 in H1.
  eapply rw_cells_rebytes; [exact H1| |].
  - cbn [cells_wf cell_wf]. rewrite L1, L2. repeat split; reflexivity.
  - reflexivity.
Qed.
