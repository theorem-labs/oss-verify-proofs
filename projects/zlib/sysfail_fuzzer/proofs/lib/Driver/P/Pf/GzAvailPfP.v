(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallP GzReadP GzReadPW2 GzReadPW2C ZliftSKitP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzAvailSegP GzAvailSegGP GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzWriteDS GzBmapLawsP ZliftThenP GzCstoreP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStrErrCalleeS GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation wz := (Z_to_bv 64).

 
Lemma pf_rw_cells_rebytes : forall (segs : list Segment) (m : mem) (A : Z) (cs cs' : list cell),
  rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

Lemma pf_rw_cells_split2 : forall (segs : list Segment) (m : mem) (A : Z) (cs1 cs2 : list cell),
  rw_cells segs m A (cs1 ++ cs2) ->
  rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2 [[Hwf Hb] Hw]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [B1 B2].
  rewrite (cells_bytes_length cs1 W1) in B2.
  rewrite cells_size_app, Nat2Z.inj_add in Hw. destruct Hw as (Hw0 & Hw1 & Hw2).
  split; (split; [split; assumption|]); unfold wr_at; (split; [lia|]); (split; [lia|]); intros i Hi.
  - apply Hw2. lia.
  - replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply Hw2. lia.
Qed.

Lemma pf_rw_cells_firstn : forall (segs : list Segment) (m : mem) (A : Z) (cs : list cell) (n : nat),
  rw_cells segs m A cs ->
  rw_cells segs m A (firstn n cs) /\ rw_cells segs m (A + Z.of_nat (cells_size (firstn n cs))) (skipn n cs).
Proof.
  intros segs m A cs n H. apply pf_rw_cells_split2. rewrite firstn_skipn. exact H.
Qed.

Lemma pf_pad16_parts : forall a b c d : list byte,
  length a = 4%nat -> length b = 4%nat -> length c = 4%nat -> length d = 4%nat ->
  firstn 4 (a ++ b ++ c ++ d) = a /\ firstn 4 (skipn 4 (a ++ b ++ c ++ d)) = b
  /\ firstn 4 (skipn 8 (a ++ b ++ c ++ d)) = c /\ firstn 4 (skipn 12 (a ++ b ++ c ++ d)) = d.
Proof.
  intros a b c d Ha Hb Hc Hd.
  destruct a as [|a0 [|a1 [|a2 [|a3 [|a4 a5]]]]]; cbn in Ha; try discriminate Ha.
  destruct b as [|b0 [|b1 [|b2 [|b3 [|b4 b5]]]]]; cbn in Hb; try discriminate Hb.
  destruct c as [|c0 [|c1 [|c2 [|c3 [|c4' c5]]]]]; cbn in Hc; try discriminate Hc.
  destruct d as [|d0 [|d1 [|d2 [|d3 [|d4 d5]]]]]; cbn in Hd; try discriminate Hd.
  cbn. repeat split.
Qed.



Lemma pf_head_of_cells : forall (segs : list Segment) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  rw_cells segs m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells segs m p
    (RehostTac.gz_head (gz_have g) (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g) (gz_fd g) pa
       (gz_size g) (gz_want g) ia oa (gz_direct g) (pick (gz_rd g) (gz_how g) hw) (pick (gz_rd g) (gz_start g) st)
       (pick (gz_rd g) (gz_eof g) ef) (gz_past g) (gz_level g) (gz_strategy g) (pick (negb (gz_rd g)) (gz_reset g) rs)
       (gz_skip g) 0 (gz_err g) ma
       (pad1 ++ le4 (wz (pick (gz_rd g) (gz_junk g) jk)) ++ le4 (wz (gz_again g)) ++ pad2)
       (le4 (wz (pick (negb (gz_rd g)) (gz_finish g) fn)))).
Proof.
  intros segs m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 HC.
  destruct (pf_rw_cells_firstn segs m p _ 26 HC) as [H1 _]. clear HC.
  unfold gz_cells in H1. cbn [firstn] in H1.
  destruct (pf_pad16_parts pad1 (le4 (wz (pick (gz_rd g) (gz_junk g) jk))) (le4 (wz (gz_again g))) pad2
              L1 (RehostTac.le4_length14 _) (RehostTac.le4_length14 _) L2) as (E1 & E2 & E3 & E4).
  apply (pf_rw_cells_rebytes segs m p _ _ H1).
  - unfold RehostTac.gz_head. rewrite E1, E2, E3, E4. cbn [cells_wf cell_wf].
    repeat split; first [assumption | reflexivity].
  - unfold RehostTac.gz_head. rewrite E1, E2, E3, E4. reflexivity.
Qed.

Lemma pf_rw_cells_join2 : forall (segs : list Segment) (m : mem) (A : Z) (cs1 cs2 : list cell),
  rw_cells segs m A cs1 -> rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells segs m A (cs1 ++ cs2).
Proof.
  intros segs m A cs1 cs2 [[W1 B1] (Ha0 & Ha1 & Ha2)] [[W2 B2] (Hb0 & Hb1 & Hb2)].
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
  - rewrite cells_size_app, Nat2Z.inj_add. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))) as [L|L]; [apply Ha2; lia|].
    replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply Hb2. lia.
Qed.

 
Lemma pf_c8_bytes : forall bs : list byte, length bs = 8%nat -> cbytes (C8 (Z_to_bv 64 (bytes_le_to_Z bs))) = bs.
Proof. intros bs H. cbn [cbytes]. exact (GzDpostSeqP.gzpn_le8_inv bs H). Qed.

Lemma pf_zs_bytes : forall (ni ai no ao : Z) (q1 t1 q2 t2 r2 : list byte), length t1 = 8%nat -> length t2 = 8%nat ->
  cells_bytes (RehostTac.zs_head ni ai (bytes_le_to_Z t1) no ao (bytes_le_to_Z t2) q1 q2 ++ [CB 64 r2])
  = cells_bytes [c8 ni; c4 ai; CB 12 (q1 ++ t1); c8 no; c4 ao; CB 76 (q2 ++ t2 ++ r2)].
Proof.
  intros ni ai no ao q1 t1 q2 t2 r2 H1 H2.
  unfold RehostTac.zs_head, c8, c4. cbn [app cells_bytes].
  rewrite (pf_c8_bytes t1 H1), (pf_c8_bytes t2 H2). cbn [cbytes].
  rewrite !app_nil_r, <- !app_assoc. reflexivity.
Qed.

Lemma pf_zs_of_cells : forall (segs : list Segment) (m : mem) (A ni ai no ao : Z) (q1 t1 q2 t2 r2 : list byte),
  length q1 = 4%nat -> length t1 = 8%nat -> length q2 = 4%nat -> length t2 = 8%nat -> length r2 = 64%nat ->
  rw_cells segs m A [c8 ni; c4 ai; CB 12 (q1 ++ t1); c8 no; c4 ao; CB 76 (q2 ++ t2 ++ r2)] ->
  rw_cells segs m A (RehostTac.zs_head ni ai (bytes_le_to_Z t1) no ao (bytes_le_to_Z t2) q1 q2)
  /\ rw_cells segs m (A + 48) [CB 64 r2].
Proof.
  intros segs m A ni ai no ao q1 t1 q2 t2 r2 L1 L2 L3 L4 L5 HC.
  assert (H' : rw_cells segs m A (RehostTac.zs_head ni ai (bytes_le_to_Z t1) no ao (bytes_le_to_Z t2) q1 q2
                                  ++ [CB 64 r2])).
  { apply (pf_rw_cells_rebytes segs m A _ _ HC).
    - unfold RehostTac.zs_head. cbn [app cells_wf cell_wf]. repeat split; assumption.
    - apply pf_zs_bytes; assumption. }
  destruct (pf_rw_cells_split2 _ _ _ _ _ H') as [Z1 Z2]. split; [exact Z1|].
  unfold RehostTac.zs_head in Z2. cbn [cells_size csize] in Z2. exact Z2.
Qed.

Lemma pf_cells_of_zs : forall (segs : list Segment) (m : mem) (A ni ai no ao : Z) (q1 t1 q2 t2 r2 : list byte),
  length q1 = 4%nat -> length t1 = 8%nat -> length q2 = 4%nat -> length t2 = 8%nat -> length r2 = 64%nat ->
  rw_cells segs m A (RehostTac.zs_head ni ai (bytes_le_to_Z t1) no ao (bytes_le_to_Z t2) q1 q2) ->
  rw_cells segs m (A + 48) [CB 64 r2] ->
  rw_cells segs m A [c8 ni; c4 ai; CB 12 (q1 ++ t1); c8 no; c4 ao; CB 76 (q2 ++ t2 ++ r2)].
Proof.
  intros segs m A ni ai no ao q1 t1 q2 t2 r2 L1 L2 L3 L4 L5 Z1 Z2.
  assert (H' : rw_cells segs m A (RehostTac.zs_head ni ai (bytes_le_to_Z t1) no ao (bytes_le_to_Z t2) q1 q2
                                  ++ [CB 64 r2])).
  { apply pf_rw_cells_join2; [exact Z1|]. unfold RehostTac.zs_head. cbn [cells_size csize]. exact Z2. }
  apply (pf_rw_cells_rebytes segs m A _ _ H').
  - cbn [cells_wf cell_wf]. rewrite !length_app. repeat split; lia.
  - symmetry. apply pf_zs_bytes; assumption.
Qed.

 
Ltac pf_bool_split :=
  match goal with
  | |- context [Z.ltb ?a ?b] =>
      lazymatch a with context [match _ with true => _ | false => _ end] => fail | _ =>
      lazymatch b with context [match _ with true => _ | false => _ end] => fail | _ =>
      destruct (Z.ltb_spec a b) end end
  | |- context [Z.leb ?a ?b] =>
      lazymatch a with context [match _ with true => _ | false => _ end] => fail | _ =>
      lazymatch b with context [match _ with true => _ | false => _ end] => fail | _ =>
      destruct (Z.leb_spec a b) end end
  | |- context [Z.eqb ?a ?b] =>
      lazymatch a with context [match _ with true => _ | false => _ end] => fail | _ =>
      lazymatch b with context [match _ with true => _ | false => _ end] => fail | _ =>
      destruct (Z.eqb_spec a b) end end
  end.

Lemma pf_short_count_pos : forall m arg, 2 <= m -> 1 <= SysState.short_count m arg.
Proof.
  intros m arg Hm. unfold SysState.short_count. cbv zeta. rewrite ?Z.gtb_ltb.
  repeat (pf_bool_split; cbv beta iota). all: lia.
Qed.

Lemma pf_sys_read_neg : forall (s : SysState.sysS) (e fd n : Z) (bn : bool) (r e' : Z) (bs : list Z) (s' : SysState.sysS),
  0 <= n -> SysState.sys_read s e fd n bn = (r, e', bs, s') -> r < 0 -> r = -1 /\ 0 < e' < 4096.
Proof.
  intros s e fd n bn r e' bs s' Hn HR Hr. revert HR.
  unfold SysState.sys_read. destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|].
  2: { intros HR. injection HR as <- <- _ _. unfold SysState.EBADF. lia. }
  cbv zeta. rewrite ?Z.gtb_ltb, ?Z.geb_leb.
  destruct bn; destruct (SysState.nonblock d); destruct (SysState.rw_overflows (SysState.d_off d) n).
   
  

  8: pf_bool_split; cbn [andb negb].
  9: pf_bool_split; cbn [andb negb].
  10: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'.
  9: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'.
  8: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'.
  7: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'.
  6: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'.
  5: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'.
  4: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'.
  3: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'.
  2: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'.
  1: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'.
  all: unfold SysState.EBADF, SysState.EFAULT, SysState.EINVAL, SysState.EIO, SysState.EINTR, SysState.EAGAIN,
         SysState.MAX_RW_COUNT in *.
  all: try lia.
  all: match goal with H : context [SysState.short_count ?m ?a] |- _ =>
         pose proof (pf_short_count_pos m a ltac:(lia)); lia end.
Qed.

 
Lemma pf_sys_read_nonneg : forall (s : SysState.sysS) (e fd n : Z) (bn : bool) (r e' : Z) (bs : list Z)
    (s' : SysState.sysS),
  SysState.sys_read s e fd n bn = (r, e', bs, s') -> 0 <= r -> e' = e.
Proof.
  intros s e fd n bn r e' bs s' HR Hr. revert HR.
  unfold SysState.sys_read. destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|].
  2: { intros HR. injection HR as <- _ _ _. lia. }
  cbv zeta. rewrite ?Z.gtb_ltb, ?Z.geb_leb.
  destruct bn; destruct (SysState.nonblock d); destruct (SysState.rw_overflows (SysState.d_off d) n).
   
  8: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
  7: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
  6: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
  5: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
  4: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
  3: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
  2: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
  1: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
Qed.

Lemma pf_file_copy_out0 : forall (s : SysState.sysS) (pos : Z), SysState.file_copy_out s pos 0 = [].
Proof.
  intros s pos. unfold SysState.file_copy_out, SysState.zmin.
  destruct (Z.ltb_spec pos SysState.FILE_MAX) as [H1|H1].
  - destruct (Z.ltb_spec (SysState.FILE_MAX - pos) 0) as [H2|H2]; [lia|]. unfold SysState.slice. reflexivity.
  - unfold SysState.slice. reflexivity.
Qed.

Lemma pf_sys_read_nopos : forall (s : SysState.sysS) (e fd n : Z) (bn : bool) (r e' : Z) (bs : list Z)
    (s' : SysState.sysS),
  0 <= n -> SysState.sys_read s e fd n bn = (r, e', bs, s') -> r <= 0 -> bs = [].
Proof.
  intros s e fd n bn r e' bs s' Hn HR Hr. revert HR.
  unfold SysState.sys_read. destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|].
  2: { intros HR. injection HR as _ _ <- _. reflexivity. }
  cbv zeta. rewrite ?Z.gtb_ltb, ?Z.geb_leb.
  destruct bn; destruct (SysState.nonblock d); destruct (SysState.rw_overflows (SysState.d_off d) n).
   
  8: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  7: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  6: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  5: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  4: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  3: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  2: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  1: repeat (pf_bool_split; cbn [andb negb]); intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  all: unfold SysState.MAX_RW_COUNT in *.
  all: try (match goal with H : SysState.short_count ?m ?a <= 0 |- _ =>
              pose proof (pf_short_count_pos m a ltac:(lia)); lia end).
  all: match goal with |- SysState.file_copy_out _ _ ?k = [] => replace k with 0 by lia end.
  all: apply pf_file_copy_out0.
Qed.

Lemma pf_ret_pc_read : ret_pc (wz GzAvailSegP.PC_GAV_READ_RET) = wz GzAvailSegP.PC_GAV_READ_RET.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma pf_cb2 : forall (segs : list Segment) (m : mem) (B : Z) (a b : nat) (x y : list byte),
  rw_cells segs m B [CB a x; CB b y] -> rw_cells segs m B [CB (a + b) (x ++ y)].
Proof.
  intros segs m B a b x y H. pose proof H as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as (Wx & Wy & _).
  apply (pf_rw_cells_rebytes segs m B _ _ H).
  - cbn [cells_wf cell_wf]. rewrite length_app. split; [lia | exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

Lemma pf_rw_cells_eq : forall (segs : list Segment) (m : mem) (A A' : Z) (cs cs' : list cell),
  rw_cells segs m A cs -> A = A' -> cs = cs' -> rw_cells segs m A' cs'.
Proof. intros segs m A A' cs cs' H E1 E2. subst. exact H. Qed.

 
Lemma pf_acc_grow : forall (segs : list Segment) (m : mem) (P : Z) (acc bs : list Z) (k : nat) (rest : list byte),
  rw_cells segs m P [CB (length acc) (zbytes acc)] ->
  rw_cells segs m (P + Z.of_nat (length acc))
    [CB (length bs) (map (Z_to_bv 8) bs); CB (k - length bs) (skipn (length bs) rest)] ->
  rw_cells segs m P [CB (length (acc ++ bs)) (zbytes (acc ++ bs))]
  /\ rw_cells segs m (P + Z.of_nat (length (acc ++ bs))) [CB (k - length bs) (skipn (length bs) rest)].
Proof.
  intros segs m P acc bs k rest H0 H1.
  destruct (pf_rw_cells_split2 segs m _ [CB (length bs) (map (Z_to_bv 8) bs)] _ H1) as [B1 B2].
  cbn [cells_size csize] in B2. rewrite Nat.add_0_r in B2.
  split.
  - assert (J : rw_cells segs m P ([CB (length acc) (zbytes acc)] ++ [CB (length bs) (map (Z_to_bv 8) bs)])).
    { apply pf_rw_cells_join2; [exact H0|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact B1. }
    cbn [app] in J. pose proof (pf_cb2 segs m P _ _ _ _ J) as J2.
    rewrite length_app. unfold zbytes in *. rewrite map_app. exact J2.
  - rewrite length_app, Nat2Z.inj_add, Z.add_assoc. exact B2.
Qed.

 
Section PfLoop.
  Hypothesis TSR : TrampSysStmt.tramp_sys_read_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_read.
  Variables (A lo spc : Z) (gp tp : word) (fd inp n len : Z) (s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
            (fc : bv 32).
  Variables (have nxt pos mode path size want outp direct how start past level strategy reset skip seek err msg : Z)
            (pad0 pad1 : list byte).
   
  Variables (m0 : mem) (D0 : list byte).
  #[local] Abbreviation HEAD := (RehostTac.gz_head have nxt pos mode fd path size want inp outp direct how start 0 past level
                            strategy reset skip seek err msg (RehostTac.pad0_ag 0 pad0) pad1).
  #[local] Abbreviation PT := (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent).
  #[local] Abbreviation SE := (TrampSysStmt.SYS_END AddrPS.d_fabsent).
  #[local] Abbreviation EA := (bv_unsigned tp + -164).
   
  Definition pf_W : list (Z * Z) := [(spc - 96, spc - 48); (PT, SE); (inp + n, inp + n + len); (EA, EA + 4)].
  Hypothesis HEAD0 : rw_cells psegsS m0 A HEAD.
  Hypothesis HDJ : Frame.disjoint_from pf_W A 136.
  Hypothesis HSP : lo <= spc - 96 /\ spc < 2 ^ 63.
  Hypothesis HLEN : 0 <= len < 2 ^ 30.
  Hypothesis HN : 0 <= n.
  Hypothesis HINP : 0 < inp /\ inp + n + len <= spc - 96.
  Hypothesis HFD : - 2 ^ 31 <= fd < 2 ^ 31.
  Hypothesis HTP : 164 <= bv_unsigned tp /\ EA + 4 <= spc - 96.
  Hypothesis HSYF : SE <= spc - 96 \/ spc - 48 <= PT.
  Hypothesis HESY : SE <= EA \/ EA + 4 <= PT.
  Hypothesis HISY : inp + n + len <= PT \/ SE <= inp + n.
  Hypothesis HIE : inp + n + len <= EA \/ EA + 4 <= inp + n.

   
  Definition pf_I (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state) : Prop :=
    exists (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m1 : mem),
      ms = MS (mkR ra' (wz (spc + -48)) gp tp t0 t1 t2 (wz A) (wz EA) a0 a1 a2 a3 a4 a5 a6 a7
                   (wz (Z.of_nat (length acc))) (wz (inp + n)) (wz len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz GzAvailSegGP.PC_GAV_LOOP) fc None m1 (seg_rom psegsS)
      /\ Frame.munch pf_W m0 m1 /\ Frame.wmono psegsS m0 m1 /\ mem_inv psegsS m1 /\ stk psegsS m1 lo (spc + -48)
      /\ TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m1 s /\ rw_cells psegsS m1 EA [C4 (wz e)]
      /\ rw_cells psegsS m1 (inp + n) [CB (length acc) (zbytes acc)]
      /\ rw_cells psegsS m1 (inp + n + Z.of_nat (length acc))
           [CB (Z.to_nat (len - Z.of_nat (length acc))) (skipn (Z.to_nat (n + Z.of_nat (length acc))) D0)]
      /\ 0 <= e < 2 ^ 31 /\ Z.of_nat (length acc) <= len /\ Forall (fun b => 0 <= b < 256) acc.

   
  Definition pf_E (r : Z) (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m1 : mem) (g0 : Z),
      ms = MS (mkR (wz GzAvailSegP.PC_GAV_READ_RET) (wz (spc + -48)) gp tp t0 t1 t2 (wz A) (wz EA) (wz r)
                   a1 a2 a3 a4 a5 a6 a7 (wz g0) (wz (inp + n)) (wz len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz GzAvailSegP.PC_GAV_READ_RET) fc None m1 (seg_rom psegsS)
      /\ (r <= 0 -> g0 = Z.of_nat (length acc)) /\ (0 < r -> g0 + r = Z.of_nat (length acc) /\ len <= g0 + r)
      /\ 0 <= g0
      /\ Frame.munch pf_W m0 m1 /\ Frame.wmono psegsS m0 m1 /\ mem_inv psegsS m1 /\ stk psegsS m1 lo (spc + -48)
      /\ TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m1 s /\ rw_cells psegsS m1 EA [C4 (wz e)]
      /\ rw_cells psegsS m1 (inp + n) [CB (length acc) (zbytes acc)]
      /\ rw_cells psegsS m1 (inp + n + Z.of_nat (length acc))
           [CB (Z.to_nat (len - Z.of_nat (length acc))) (skipn (Z.to_nat (n + Z.of_nat (length acc))) D0)]
      /\ (r < 0 -> r = -1 /\ 0 < e < 4096) /\ (0 <= r -> 0 <= e < 2 ^ 31)
      /\ Z.of_nat (length acc) <= len /\ Forall (fun b => 0 <= b < 256) acc.

  Lemma pf_turn : forall (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state),
    pf_I acc s e ms -> SysState.sys_wf s -> Z.of_nat (length acc) <= len ->
    let '(r, e', bs, s') :=
      SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false in
    evt psegsS (fun ms' => if r <=? 0 then pf_E r acc s' e' ms'
                           else if Z.of_nat (length acc) + r <? len then pf_I (acc ++ bs) s' e' ms'
                           else pf_E r (acc ++ bs) s' e' ms') ms.
  Proof.
    intros acc s e ms HI Hwf Hlt.
    destruct HI as (ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & Ems & MU & WM
                    & MI & STK & SC & ER & ACC & FREE & Erng & Hle & Hby).
    subst ms.
    set (got := Z.of_nat (length acc)) in *.
    assert (Emin : Z.min (len - got) GzReadM.GZ_LOAD_MAX = len - got) by (unfold GzReadM.GZ_LOAD_MAX; lia).
    rewrite Emin.
    destruct (SysState.sys_read s e fd (len - got) false) as [[[r e'] bs] s'] eqn:ER'.
    cbv beta iota.
    pose proof (GzReadFacts.sys_read_len s e fd (len - got) false ltac:(lia)) as HLB.
    rewrite ER' in HLB. cbn [fst snd] in HLB.
    pose proof (GzReadFacts.sys_read_ret_len s e fd (len - got) false Hwf) as HRL.
    rewrite ER' in HRL. cbv beta iota in HRL.
    pose proof (pf_sys_read_neg s e fd (len - got) false r e' bs s' ltac:(lia) ER') as HNEG.
    pose proof (pf_sys_read_nonneg s e fd (len - got) false r e' bs s' ER') as HNN.
    pose proof (pf_sys_read_nopos s e fd (len - got) false r e' bs s' ltac:(lia) ER') as HNP.
    pose proof (GzReadRunPf.sys_read_bytes s e fd (len - got) false Hwf) as HBY.
    rewrite ER' in HBY. cbn [fst snd] in HBY.
    assert (HD1 : rw_cells psegsS m1 A HEAD).
    { apply (rw_cells_transport psegsS pf_W m0 m1 A _ HEAD0 MU WM). unfold RehostTac.gz_head.
      cbn [cells_size csize]. exact HDJ. }
     
    eapply evt_cut.
    { apply (GzAvailSegGP.gavg_loop_read A have nxt pos mode fd path size want inp outp direct how start past level
               strategy reset skip seek msg pad0 pad1 err n got len (wz EA) ra' (wz (spc + -48)) gp tp t0 t1 t2 a0 a1
               a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 HD1);
        [lia | lia | lia | lia | lia | lia | exact MI]. }
    intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ems1). subst ms1.
    replace (Z.min (len - got) 1073741824) with (len - got) by lia.
     
    assert (U1 : bv_unsigned (wz (spc + -48)) = spc + -48) by (apply unsigned_lit; lia).
    assert (U2 : bv_unsigned (wz e) = e) by (apply unsigned_lit; lia).
    assert (U3 : bv_unsigned (wz (inp + n + got)) = inp + n + got) by (apply unsigned_lit; lia).
    assert (RDL : TrampSysStmt.read_dst_len (len - got) = len - got).
    { unfold TrampSysStmt.read_dst_len, SysState.zmin, SysState.SSIZE_MAX, SysState.MAX_RW_COUNT.
      rewrite Z.gtb_ltb. destruct (Z.ltb_spec (2 ^ 63 - 1) (len - got)); [lia|].
      destruct (Z.ltb_spec (len - got) 2147479552); lia. }
    pose proof (TSR (wz GzAvailSegP.PC_GAV_READ_RET) (wz (spc + -48)) gp tp t0' t1' t2' (wz A) (wz EA) (wz fd)
                  (wz (inp + n + got)) (wz (len - got)) a3' a4' a5' a6' a7' (wz got) (wz (inp + n)) (wz len)
                  s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1 s (wz e) fd (len - got)
                  (skipn (Z.to_nat (n + got)) D0) lo SC ER) as HT.
    rewrite U1, U2, U3, RDL in HT.
    specialize (HT STK ltac:(unfold TrampSysStmt.READ_DEPTH; lia) eq_refl ltac:(lia) eq_refl ltac:(lia)
                  (fun _ => FREE) MI ltac:(unfold TrampSysStmt.READ_DEPTH; lia)
                  ltac:(unfold TrampSysStmt.READ_DEPTH; lia) HESY
                  (fun _ => ltac:(unfold TrampSysStmt.READ_DEPTH; lia)) (proj1 HTP)).
    replace (inp + n + got =? 0) with false in HT by (symmetry; apply Z.eqb_neq; lia).
    rewrite ER' in HT.
    eapply evt_cut; [exact HT|]. clear HT.
    intros ms2 (t0'' & t1'' & t2'' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3'' & t4'' & t5'' & t6'' & m2 & Ems2 & MU2
                & WM2 & MI2 & STK2 & SC2 & ER2 & DST).
    subst ms2. rewrite pf_ret_pc_read.
    specialize (DST ltac:(lia)). rewrite U1 in STK2.
     
    assert (MUW : Frame.munch pf_W m0 m2).
    { apply (Frame.munch_trans pf_W m0 m1 m2 MU). eapply Frame.munch_weaken; [| exact MU2].
      intros x Hx. unfold pf_W in Hx. destruct Hx as (H1 & H2 & H3 & H4 & _). rewrite U1.
      unfold TrampSysStmt.READ_DEPTH. assert (G0 : 0 <= got) by (unfold got; lia).
      clear - H1 H2 H3 H4 G0. repeat split; lia. }
    assert (WMW : Frame.wmono psegsS m0 m2) by exact (Frame.wmono_trans psegsS m0 m1 m2 WM WM2).
    assert (ACC2 : rw_cells psegsS m2 (inp + n) [CB (length acc) (zbytes acc)]).
    { apply (rw_cells_transport psegsS _ m1 m2 _ _ ACC MU2 WM2). cbn [cells_size csize].
      rewrite Nat.add_0_r. fold got. rewrite U1. unfold TrampSysStmt.READ_DEPTH. repeat split; lia. }
    destruct (Z.leb_spec r 0) as [Hr0|Hr0].
    -  
      cbv beta iota. apply evt_done.
      rewrite (HNP Hr0) in DST. cbn [length map] in DST.
      exists t0'', t1'', t2'', b1, b2, b3, b4, b5, b6, b7, t3'', t4'', t5'', t6'', m2, got.
      split; [reflexivity|].
      split; [intros _; reflexivity|]. split; [lia|]. split; [lia|].
      split; [exact MUW|]. split; [exact WMW|]. split; [exact MI2|]. split; [exact STK2|].
      split; [exact SC2|]. split; [exact ER2|]. split; [exact ACC2|].
      split.
      { fold got. pose proof (pf_cb2 psegsS m2 (inp + n + got) _ _ _ _ DST) as D2. cbn [app] in D2.
        replace (Z.to_nat (len - got)) with (0 + (Z.to_nat (len - got) - 0))%nat by (clear; lia). cbn [skipn] in D2.
        exact D2. }
      split; [exact HNEG|]. split; [intros H0; rewrite (HNN H0); lia|]. split; [lia|]. exact Hby.
    -  
      pose proof (HRL Hr0) as Lbs.
      assert (Ee : e' = e) by (apply HNN; lia). subst e'.
      destruct (pf_acc_grow psegsS m2 (inp + n) acc bs (Z.to_nat (len - got)) (skipn (Z.to_nat (n + got)) D0) ACC2 DST)
        as [ACC3 FREE3].
      assert (FREE4 : rw_cells psegsS m2 (inp + n + Z.of_nat (length (acc ++ bs)))
                        [CB (Z.to_nat (len - Z.of_nat (length (acc ++ bs))))
                            (skipn (Z.to_nat (n + Z.of_nat (length (acc ++ bs)))) D0)]).
      { apply (pf_rw_cells_eq psegsS m2 _ _ _ _ FREE3); [reflexivity|].
        rewrite skipn_skipn, length_app. f_equal. f_equal.
        - fold got. lia.
        - f_equal. fold got. lia. }
      assert (LEN3 : Z.of_nat (length (acc ++ bs)) = got + r) by (rewrite length_app; fold got; lia).
      assert (BY3 : Forall (fun b => 0 <= b < 256) (acc ++ bs)) by (apply Forall_app; split; assumption).
      destruct (Z.ltb_spec (got + r) len) as [Hmore|Hdone].
      +  
        cbv beta iota.
        eapply evt_mono.
        { apply (GzAvailSegGP.gavg_more A inp n got len r (wz EA) (wz (spc + -48)) gp tp t0'' t1'' t2'' b1 b2 b3 b4 b5 b6
                   b7 s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'' F fc m2); [lia | lia | lia | lia | lia | lia | lia
                                                                                    | exact MI2]. }
        intros ms3 (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4' & c5 & c6 & c7 & u3 & u4 & u5 & u6 & Ems3). subst ms3.
        exists (wz GzAvailSegP.PC_GAV_READ_RET), u0, u1, u2, c0, c1, c2, c3, c4', c5, c6, c7, u3, u4, u5, u6, m2.
        rewrite LEN3.
        split; [reflexivity|].
        split; [exact MUW|]. split; [exact WMW|]. split; [exact MI2|]. split; [exact STK2|].
        split; [exact SC2|]. split; [exact ER2|]. split; [exact ACC3|].
        split; [rewrite <- LEN3; exact FREE4|].
        split; [exact Erng|]. split; [lia | exact BY3].
      +  
        cbv beta iota. apply evt_done.
        exists t0'', t1'', t2'', b1, b2, b3, b4, b5, b6, b7, t3'', t4'', t5'', t6'', m2, got.
        split; [reflexivity|].
        split; [intros; lia|]. split; [intros _; rewrite LEN3; lia|]. split; [lia|].
        split; [exact MUW|]. split; [exact WMW|]. split; [exact MI2|]. split; [exact STK2|].
        split; [exact SC2|]. split; [exact ER2|]. split; [exact ACC3|]. split; [exact FREE4|].
        split; [intros; lia|]. split; [intros _; exact Erng|]. split; [rewrite LEN3; lia | exact BY3].
  Qed.

   
  Lemma pf_loop : forall (s : SysState.sysS) (e : Z) (ms : machine_state),
    pf_I [] s e ms -> SysState.sys_wf s ->
    evt psegsS (fun ms' => let '(r, acc', s', e') := GzLoadKitP.load_run (S (Z.to_nat len)) fd len [] s e in
                           pf_E r acc' s' e' ms') ms.
  Proof.
    intros s e ms HI Hwf.
    destruct (Z.eq_dec len 0) as [L0|L0].
    -  
      pose proof (pf_turn [] s e ms HI Hwf ltac:(cbn [length]; lia)) as T.
      cbn [GzLoadKitP.load_run].
      destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length (@nil Z))) GzReadM.GZ_LOAD_MAX) false)
        as [[[r e'] bs] s'] eqn:ER.
      destruct (Z.leb_spec r 0) as [Hr|Hr]; [exact T|].
      destruct (Z.ltb_spec (Z.of_nat (length (@nil Z)) + r) len) as [Hq|Hq]; [cbn [length Z.of_nat] in Hq; lia | exact T].
    - eapply (GzLoadKitP.load_loop_evt psegsS fd len pf_I pf_E).
      + intros acc s1 e1 ms1 H1 W1 L1. exact (pf_turn acc s1 e1 ms1 H1 W1 ltac:(lia)).
      + exact HI.
      + exact Hwf.
      + cbn [length Z.of_nat]. lia.
  Qed.
End PfLoop.

Lemma pf_rw_cells_nil : forall (segs : list Segment) (m : mem) (A : Z), 0 <= A <= 2 ^ 64 -> rw_cells segs m A [CB 0 []].
Proof.
  intros segs m A HA. split; [split|].
  - cbn [cells_wf cell_wf length]. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes app]. split; [lia|]. split; [cbn [length]; lia|]. intros i Hi. cbn [length] in Hi. lia.
  - cbn [cells_size csize Nat.add]. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Lemma pf_cb_skip : forall (segs : list Segment) (m : mem) (A : Z) (k j : nat) (x : list byte),
  (j <= k)%nat -> rw_cells segs m A [CB k x] -> rw_cells segs m (A + Z.of_nat j) [CB (k - j) (skipn j x)].
Proof.
  intros segs m A k j x Hjk H.
  replace k with (j + (k - j))%nat in H by lia.
  pose proof H as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as (Wx & _).
  assert (H2 : rw_cells segs m A ([CB j (firstn j x)] ++ [CB (k - j) (skipn j x)])).
  { apply (pf_rw_cells_rebytes segs m A _ _ H).
    - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
  destruct (pf_rw_cells_split2 _ _ _ _ _ H2) as [_ H4]. cbn [cells_size csize] in H4. rewrite Nat.add_0_r in H4.
  exact H4.
Qed.

Lemma pf_split3 : forall (l : list byte), l = firstn 4 l ++ firstn 8 (skipn 4 l) ++ skipn 12 l.
Proof.
  intros l. replace (skipn 12 l) with (skipn 8 (skipn 4 l)) by (rewrite skipn_skipn; reflexivity).
  rewrite firstn_skipn, firstn_skipn. reflexivity.
Qed.



Section PfPrefix.
  Hypothesis TSR : TrampSysStmt.tramp_sys_read_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_read.
  Variables (A lo : Z)
            (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek err msg : Z)
            (pad0 pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte) (n off : Z) (data Sl : list byte)
            (ev ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : mem) (sy : SysState.sysS).
  #[local] Abbreviation PT := (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent).
  #[local] Abbreviation SE := (TrampSysStmt.SYS_END AddrPS.d_fabsent).
  #[local] Abbreviation EA := (bv_unsigned tp + -164).
  #[local] Abbreviation SP := (bv_unsigned sp).
  Hypothesis HAlo : A + 248 <= lo.
  Hypothesis STK : stk psegsS m lo SP.
  Hypothesis L96 : lo <= SP - 96.
  Hypothesis S63 : SP < 2 ^ 63.
  Hypothesis GH : rw_cells psegsS m A (RehostTac.gz_head have nxt pos mode fd path size want inp outp direct how start 0
                                         past level strategy reset skip seek err msg pad0 pad1).
  Hypothesis ZP : rw_cells psegsS m (A + 136) (RehostTac.zs_head ni n ti no ao to zp1 zp2).
  Hypothesis HE : err = ZIface.Z_OK \/ err = ZIface.Z_BUF_ERROR.
  Hypothesis HSZ : 0 < size < 2 ^ 30.
  Hypothesis HN : 0 <= n <= size.
  Hypothesis HOFF : 0 < n -> ni = inp + off /\ 0 <= off /\ off + n <= size.
  Hypothesis U8 : u8arr psegsS m inp data.
  Hypothesis HLD : Z.of_nat (length data) = size.
  Hypothesis HNTH : forall j, 0 <= j < n -> nth_error data (Z.to_nat (off + j)) = nth_error Sl (Z.to_nat j).
  Hypothesis HINP : 0 < inp /\ inp + size <= lo.
  Hypothesis HIA : inp + size <= A \/ A + 248 <= inp.
  Hypothesis ER : rw_cells psegsS m EA [C4 ev].
  Hypothesis HTP : 164 <= bv_unsigned tp /\ EA + 4 <= lo.
  Hypothesis HEA : EA + 4 <= A \/ A + 248 <= EA.
  Hypothesis HEI : EA + 4 <= inp \/ inp + size <= EA.
  Hypothesis MI : mem_inv psegsS m.
  Hypothesis SC : TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m sy.
  Hypothesis HFD : - 2 ^ 31 <= fd < 2 ^ 31.
  Hypothesis HSYF : SE <= SP - 96 \/ SP <= PT.
  Hypothesis HESY : SE <= EA \/ EA + 4 <= PT.
  Hypothesis HISY : inp + size <= PT \/ SE <= inp.
  Hypothesis HASY : A + 248 <= PT \/ SE <= A.

  Lemma pf_prefix :
    evt psegsS (fun ms' => exists (m0 : mem) (D0 : list byte),
        Frame.munch [(SP - 48, SP); (A, A + 136); (inp, inp + size); (EA, bv_unsigned tp + -160)] m m0
        /\ Frame.wmono psegsS m m0
        /\ rw_cells psegsS m0 (SP + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
        /\ rw_cells psegsS m0 A (RehostTac.gz_head have nxt pos mode fd path size want inp outp direct how start 0 past
                                  level strategy reset skip seek err msg (RehostTac.pad0_ag 0 pad0) pad1)
        /\ rw_cells psegsS m0 (A + 136) (RehostTac.zs_head ni n ti no ao to zp1 zp2)
        /\ u8arr psegsS m0 inp D0
        /\ length D0 = length data
        /\ (forall j, 0 <= j < n -> nth_error D0 (Z.to_nat j) = nth_error Sl (Z.to_nat j))
        /\ (forall j, n <= j -> nth_error D0 (Z.to_nat j) = nth_error data (Z.to_nat j))
        /\ let '(r, acc, sy', e') := GzLoadKitP.load_run (Datatypes.S (Z.to_nat (size - n))) fd (size - n) [] sy 0 in
           pf_E A lo SP gp tp inp n (size - n) s5 s6 s7 s8 s9 s10 s11 F fc m0 D0 r acc sy' e' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz GzAvailSegP.GZ_AVAIL) fc None m (seg_rom psegsS)).
  Proof.
    pose proof (SysCellsP.sys_cells_wf _ _ _ _ SC) as WF.
    eapply evt_cut.
    { apply (GzAvailSegGP.gavg_entry A lo have nxt pos mode fd path size want inp outp direct how start past level
               strategy reset skip seek msg pad0 pad1 ni ti no ao to zp1 zp2
               ltac:(unfold RehostTac.GZ_STATE_SIZE; lia)
               err n off data Sl ev ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6 F fc m STK ltac:(lia) S63 GH ZP HE HSZ ltac:(lia) HOFF U8 HLD HNTH ltac:(lia) ltac:(lia) ltac:(lia)
               ER (proj1 HTP) ltac:(lia) ltac:(unfold RehostTac.GZ_STATE_SIZE; lia) ltac:(lia) MI). }
    intros ms1 (ra' & t7 & t8 & t9 & b0 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & t10 & t11 & t12 & t13 & m0 & D0 & Ems1
                & FR & STK0 & HD0 & ZS0 & ER0 & U80 & HLD0 & HN0 & HN1 & MU0 & WM0 & MI0).
    subst ms1.
     
    assert (SC0 : TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m0 sy).
    { apply (SysCellsP.sys_cells_magree psegsS _ _ m m0 sy (DrvAgree.magree_of_munch psegsS _ m m0 MU0 WM0));
        [| exact SC].
      intros a Ha. repeat split; lia. }
    assert (ACC0 : rw_cells psegsS m0 (inp + n) [CB (length (@nil Z)) (zbytes [])]) by (apply pf_rw_cells_nil; lia).
    assert (FREE0 : rw_cells psegsS m0 (inp + n + Z.of_nat (length (@nil Z)))
                      [CB (Z.to_nat ((size - n) - Z.of_nat (length (@nil Z))))
                          (skipn (Z.to_nat (n + Z.of_nat (length (@nil Z)))) D0)]).
    { pose proof (rw_cells_of_u8arr psegsS m0 inp D0 U80) as C0.
      pose proof (pf_cb_skip psegsS m0 inp (length D0) (Z.to_nat n) D0 ltac:(lia) C0) as C1.
      apply (pf_rw_cells_eq psegsS m0 _ _ _ _ C1); [cbn [length Z.of_nat]; clear - HN; lia|].
      cbn [length Z.of_nat]. rewrite Z.sub_0_r, Z.add_0_r. do 2 f_equal. clear - HLD0 HLD HN. lia. }
    assert (HI0 : pf_I A lo SP gp tp inp n (size - n) s5 s6 s7 s8 s9 s10 s11 F fc m0 D0 [] sy 0
                    (MS (mkR ra' (wz (SP + -48)) gp tp t7 t8 t9 (wz A) (wz EA) b0 b8 b9 b10 b11 b12 b13 b14 (wz 0)
                             (wz (inp + n)) (wz (size - n)) s5 s6 s7 s8 s9 s10 s11 t10 t11 t12 t13)
                        F (wz GzAvailSegGP.PC_GAV_LOOP) fc None m0 (seg_rom psegsS))).
    { exists ra', t7, t8, t9, b0, b8, b9, b10, b11, b12, b13, b14, t10, t11, t12, t13, m0.
      split; [reflexivity|]. split; [apply Frame.munch_refl|]. split; [apply Frame.wmono_refl|].
      split; [exact MI0|]. split; [exact STK0|]. split; [exact SC0|]. split; [exact ER0|]. split; [exact ACC0|].
      split; [exact FREE0|]. split; [lia|]. split; [cbn [length Z.of_nat]; lia | constructor]. }
    assert (HDJ : Frame.disjoint_from (pf_W SP tp inp n (size - n)) A 136) by (unfold pf_W; repeat split; lia).
    eapply evt_mono.
    { apply (pf_loop TSR A lo SP gp tp fd inp n (size - n) s5 s6 s7 s8 s9 s10 s11 F fc have nxt pos mode path size want
               outp direct how start past level strategy reset skip seek err msg pad0 pad1 m0 D0 HD0 HDJ (conj L96 S63)
               ltac:(lia) ltac:(lia) ltac:(lia) HFD ltac:(lia) ltac:(lia) HESY ltac:(lia) ltac:(lia) sy 0 _ HI0 WF). }
    intros ms' HE'. exists m0, D0.
    split; [exact MU0|]. split; [exact WM0|]. split; [exact FR|]. split; [exact HD0|]. split; [exact ZS0|].
    split; [exact U80|]. split; [exact HLD0|]. split; [exact HN0|]. split; [exact HN1|]. exact HE'.
  Qed.
End PfPrefix.
About pf_prefix.

 
Lemma pf_implM_run : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (gs : ZHooksS.zgS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, gs) -> ZHooksS.gs_log gs = [] ->
  evt psegsS (Q (r, ZliftSKitP.zexit gs d) st) ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d gs st Q ms HR HL HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS A ZHooksD.G0 model d r gs st Q ms HR)).
  rewrite HL. cbn [rev ZHooksD.replayD].
  change (implM psegsS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit gs)) (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. exact HE.
Qed.

 
Lemma pf_cb_take : forall (segs : list Segment) (m : mem) (A : Z) (k j : nat) (x : list byte),
  (j <= k)%nat -> rw_cells segs m A [CB k x] -> rw_cells segs m A [CB j (firstn j x)].
Proof.
  intros segs m A k j x Hjk H.
  replace k with (j + (k - j))%nat in H by lia.
  pose proof H as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as (Wx & _).
  assert (H2 : rw_cells segs m A ([CB j (firstn j x)] ++ [CB (k - j) (skipn j x)])).
  { apply (pf_rw_cells_rebytes segs m A _ _ H).
    - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
  exact (proj1 (pf_rw_cells_split2 _ _ _ _ _ H2)).
Qed.

Lemma pf_firstn_nth_error : forall (A : Type) (l l' : list A) (k : nat), length l' = k -> (k <= length l)%nat ->
  (forall j, (j < k)%nat -> nth_error l j = nth_error l' j) -> firstn k l = l'.
Proof.
  intros A l l'. revert l. induction l' as [|x l' IH]; intros l k E Hk H; cbn in E; subst k; [reflexivity|].
  destruct l as [|y l]; [cbn in Hk; lia|]. cbn [firstn].
  pose proof (H 0%nat ltac:(lia)) as H0. cbn in H0. injection H0 as ->. f_equal.
  apply IH; [reflexivity | cbn in Hk; lia |]. intros j Hj. exact (H (S j) ltac:(lia)).
Qed.

Lemma pf_upd_at_bytes : forall (l : list Z) (i : nat) (v : Z), Forall (fun c => 0 <= c < 256) l -> 0 <= v < 256 ->
  Forall (fun c => 0 <= c < 256) (GzReadM.upd_at l i v).
Proof.
  induction l as [|h t IH]; intros i v Hl Hv; [constructor|].
  destruct i as [|k]; cbn [GzReadM.upd_at]; inversion Hl; subst.
  - constructor; assumption.
  - constructor; [assumption| apply IH; assumption].
Qed.

Lemma pf_nth_bytes : forall (l : list Z) (i : nat), Forall (fun c => 0 <= c < 256) l -> 0 <= nth i l 0 < 256.
Proof.
  intros l i Hl. destruct (Nat.lt_ge_cases i (length l)) as [Hi|Hi].
  - rewrite Forall_forall in Hl. apply Hl. apply nth_In. exact Hi.
  - rewrite nth_overflow by exact Hi. lia.
Qed.

Lemma pf_fwd_copy_bytes : forall (n : nat) (l : list Z) (s d : nat), Forall (fun c => 0 <= c < 256) l ->
  Forall (fun c => 0 <= c < 256) (GzReadM.fwd_copy l s d n).
Proof.
  induction n as [|k IH]; intros l s d Hl; cbn [GzReadM.fwd_copy]; [exact Hl|].
  apply IH. apply pf_upd_at_bytes; [exact Hl| apply pf_nth_bytes; exact Hl].
Qed.

Lemma pf_ii_bytes : forall (g : gzst) (ii : list Z), Forall (fun c => 0 <= c < 256) ii ->
  Forall (fun c => 0 <= c < 256) (GzReadFacts.gz_avail_ii g ii).
Proof.
  intros g ii H. unfold GzReadFacts.gz_avail_ii.
  destruct (gz_avail_in g =? 0); [exact H|].
  destruct (gz_next_in g) as [q|q]; cbv beta iota; try (destruct (q =? 0));
    first [exact H | apply pf_fwd_copy_bytes; exact H].
Qed.

Lemma pf_write_at_bytes : forall (bs l : list Z) (i : nat), Forall (fun c => 0 <= c < 256) l ->
  Forall (fun c => 0 <= c < 256) bs -> Forall (fun c => 0 <= c < 256) (GzReadM.write_at l i bs).
Proof.
  induction bs as [|b r IH]; intros l i Hl Hb; cbn [GzReadM.write_at]; [exact Hl|].
  inversion Hb; subst. apply IH; [apply pf_upd_at_bytes; assumption | assumption].
Qed.

 
Lemma pf_pad0_ag4 : forall (v : Z) (a b c d : list byte), length a = 4%nat -> length b = 4%nat -> length c = 4%nat ->
  RehostTac.pad0_ag v (a ++ b ++ c ++ d) = a ++ b ++ le4 (wz v) ++ d.
Proof.
  intros v a b c d Ha Hb Hc.
  destruct a as [|a0 [|a1 [|a2 [|a3 [|a4 a5]]]]]; cbn in Ha; try discriminate Ha.
  destruct b as [|b0 [|b1 [|b2 [|b3 [|b4 b5]]]]]; cbn in Hb; try discriminate Hb.
  destruct c as [|c0 [|c1 [|c2 [|c3 [|c4' c5]]]]]; cbn in Hc; try discriminate Hc.
  reflexivity.
Qed.

 
Lemma pf_head_back : forall (segs : list Segment) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (have nxt pos mode fd size want direct how start eof past level strategy reset skip err : Z) (bj ba bf : list byte),
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  have = gz_have g -> nxt = (if gz_next_live g then oa + gz_next g else nx) -> pos = gz_pos g -> mode = gz_mode g ->
  fd = gz_fd g -> size = gz_size g -> want = gz_want g -> direct = gz_direct g ->
  how = pick (gz_rd g) (gz_how g) hw -> start = pick (gz_rd g) (gz_start g) st ->
  eof = pick (gz_rd g) (gz_eof g) ef -> past = gz_past g -> level = gz_level g -> strategy = gz_strategy g ->
  reset = pick (negb (gz_rd g)) (gz_reset g) rs -> skip = gz_skip g -> err = gz_err g ->
  bj = le4 (wz (pick (gz_rd g) (gz_junk g) jk)) -> ba = le4 (wz (gz_again g)) ->
  bf = le4 (wz (pick (negb (gz_rd g)) (gz_finish g) fn)) ->
  rw_cells segs m p (RehostTac.gz_head have nxt pos mode fd pa size want ia oa direct how start eof past level strategy
                       reset skip 0 err ma (pad1 ++ bj ++ ba ++ pad2) bf) ->
  rw_cells segs m p (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
Proof.
  intros segs m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 have nxt pos mode fd size want direct how
    start eof past level strategy reset skip err bj ba bf L1 L2 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16
    E17 E18 E19 E20 H.
  subst.
  destruct (pf_pad16_parts pad1 (le4 (wz (pick (gz_rd g) (gz_junk g) jk))) (le4 (wz (gz_again g))) pad2
              L1 (RehostTac.le4_length14 _) (RehostTac.le4_length14 _) L2) as (P1 & P2 & P3 & P4).
  apply (pf_rw_cells_rebytes segs m p _ _ H).
  - unfold gz_cells. cbn [firstn cells_wf cell_wf]. repeat split; first [assumption | reflexivity].
  - unfold gz_cells, RehostTac.gz_head. cbn [firstn]. rewrite P1, P2, P3, P4. reflexivity.
Qed.

 
Lemma pf_implM_ret : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  evt psegsS (Q (r, d) st) ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM psegsS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                           (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

 
Lemma pf_err_zlift_gs0 : forall (segs : list Segment) (A : Type) garb (m m' : GH -> SMG A) (d : DS) (s : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  m (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = m' (ZHooksS.hooksS garb) (ZHooksS.gs0 d) ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free garb m' d) s Q ms ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free garb m d) s Q ms.
Proof.
  intros segs A garb m m' d s Q ms E H.
  rewrite (ZliftSKitP.zliftS_gs0 raw_malloc raw_free A garb m d).
  rewrite (ZliftSKitP.zliftS_gs0 raw_malloc raw_free A garb m' d) in H.
  rewrite E. exact H.
Qed.

 
Lemma pf_err_set_in_comm : forall garb (X : option (N * list Z)) (g : gzst) (err : Z) (msg : option (list Z))
    (gh : ZHooksS.zgS) (g2 : gzst) (gh2 : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (g2, gh2) ->
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) (gz_set_in X g) err msg gh = Prog.MRet (gz_set_in X g2, gh2).
Proof.
  intros garb X g err msg gh g2 gh2 H.
  assert (FR : gz_msg_freed (gz_set_in X g) = gz_msg_freed g) by (destruct g; reflexivity).
  assert (SZ : forall s, gz_msg_size (gz_set_in X g) s = gz_msg_size g s) by (intros s; destruct g; reflexivity).
  assert (EM : forall e ms r, gz_error_m (gz_set_in X g) e ms r = gz_set_in X (gz_error_m g e ms r)).
  { intros e ms r. unfold gz_error_m.
    destruct ms as [s|]; [destruct (e =? ZIface.Z_MEM_ERROR); [| destruct r]|]; destruct g; reflexivity. }
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in *. rewrite FR.
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|];
    try destruct (err =? ZIface.Z_MEM_ERROR); rewrite ?SZ;
    unfold ZIface.sbind, ZIface.sret in *;
    cbn -[gz_error_m gz_set_in gz_msg_size] in *;
    try (injection H as E1 E2; subst; rewrite EM; reflexivity).
  all: revert H;
    match goal with |- context [ZHooksS.tramp_alloc ?a ?b ?c] =>
      destruct (ZHooksS.tramp_alloc a b c) as [[r gs']|bs k|c0|k] end;
    intros H; cbn [Prog.mbind] in H |- *; try discriminate H;
    injection H as E1 E2; subst; rewrite EM; reflexivity.
Qed.

Section GzAvailPfP.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variable GZAVAIL_D : Z.
  Hypothesis HD64 : 96 <= GZAVAIL_D.
   
  Hypothesis TSR : TrampSysStmt.tramp_sys_read_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_read.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
   
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.
   
  Hypothesis BMAP_IN : forall (bl : list (N * (bptr * Z))) (LBL : list block) (b : N) (k : block),
    bmapS bl LBL b = Some k -> In k LBL.
  

  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrPS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_TLS_BELOW : @GzCallP.GZ_TLS_BELOW rc RATPS.

   
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS psegsS AddrPS.d_fabsent RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS psegsS AddrPS.d_fabsent RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS AddrPS.d_fabsent sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : GzCallP.GZ_TSYS_BELOW AddrPS.d_fabsent RATPS.

   
  Hypothesis HD_ERR : 48 + GzWriteDS.GZERROR_DEPTH_P <= GZAVAIL_D.
  Hypothesis STRERR_S : @GzStrErrCalleeS.strerror_gz_spec_S_stmt rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS
    sched_rep sched_fp rauxv_okS RATPS prelro0S AddrPS.f_strerror.
  Hypothesis GZE_D : @GzOpenS.gz_error_spec_s_stmtD rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS (fun _ _ => True) RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep
    GzWriteDS.GZERROR_DEPTH_P.
  Hypothesis RNR : GzMsgRoKitP.RHEAP_NOT_RO psegsS RHEAP.
   
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrPS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrPS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_PRELRO_FRAME : GzCallP.GZ_PRELRO_FRAME psegsS prelro0S.
  Hypothesis GZ_TLS_BELOW_D : GzDpostSeqP.GZ_TLS_BELOW RATPS.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
   
  Hypothesis GZ_RCLIENT_BLK : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

  

  Lemma pf_post : forall (D TICKS : Z) (m mF : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp : word)
      (fc : bv 32) (lo B : Z) (gh : ZHooksS.zgS) (X : Z -> Prop),
    0 <= D ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra sp (Z_to_bv 64 RATPS) fc lo B ->
    (forall a, X a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ (lo <= bv_unsigned x < bv_unsigned sp) -> ~ X (bv_unsigned x) ->
       ~ GzCallP.gz_tsys AddrPS.d_fabsent (Z_to_bv 64 RATPS) (bv_unsigned x) -> mF x = m x) ->
    Frame.wmono psegsS m mF -> mem_inv psegsS mF -> stk psegsS mF lo (bv_unsigned sp) ->
    TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent mF (ZHooksS.gs_sys gh) ->
    rw_cells psegsS mF (errno_addr (Z_to_bv 64 RATPS)) [C4 (Z_to_bv 64 (ZHooksS.gs_errno gh))] ->
    ZHooksS.gs_tick gh = DState.d_alloc_n d -> ZHooksS.gs_sched32 gh = DState.d_sched32 d ->
    ZHooksS.gs_cfg gh = DState.d_cfg d ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp
      (Z_to_bv 64 RATPS) LB LBL X lo m st (ZliftSKitP.zexit gh d) mF LBL fc B.
  Proof using rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_BELOW GZ_SCHED_FRAME
    GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE
    GZ_TSYS_BELOW.
    intros D TICKS m mF st d LB LBL ra sp fc lo B gh X HD0 Hpre HX MU WM MI STK SC ER E1 E2 E3.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (_ & _ & HLOD & _ & _ & _).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    destruct (ZliftSKitP.zexit_fields gh d) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HR Hk)))).
    assert (XB : forall a, X a -> a < ATOP).
    { intros a Ha. destruct (HX a Ha) as (k & Hk & Hr). pose proof (BLW k Hk). lia. }
    assert (AGR : forall x : word, bv_unsigned x < ATOP -> ~ GzCallP.gz_in_blks (LB ++ LBL) (bv_unsigned x) ->
                  ~ GzCallP.gz_tsys AddrPS.d_fabsent (Z_to_bv 64 RATPS) (bv_unsigned x) -> mF x = m x).
    { intros x Hx Hb Ht. apply MU; [lia | intros HXx; exact (Hb (HX _ HXx)) | exact Ht]. }
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    split; [| split; [exact (conj HFRM HBRK)| rewrite F4, F3, E1; exact (conj HND HIDS)]].
    split; [exact MI|]. split; [exact STK|].
    split.
    { eapply GZ_RAUXV_TSYS; [exact HAUX| exact HR| exact WM|].
      intros x [(Hx & Hb & Ht)|Hx]; [exact (AGR x Hx Hb Ht)|].
      apply MU; [lia| intros HXx; pose proof (XB _ HXx); lia|].
      intros Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
    split. { eapply GZ_RHEAP_TSYS; [exact HR| exact WM|]. exact AGR. }
    split. { rewrite F4. exact HL. }
    split.
    { eapply GZ_RPRES_X; [exact HATOP| exact BLW| exact WM|].
      intros x Hlo Hn. apply MU; [exact Hlo| intros HXx; apply Hn; left; exact HXx|].
      intros Ht. apply Hn. right. destruct Ht as [Ht|Ht]; [left; exact Ht| right; left; exact Ht]. }
    split. { rewrite F1. exact SC. }
    split. { rewrite F2. exact ER. }
    split.
    { eapply GZ_SCHED_DSTATE; [| rewrite F5; reflexivity | rewrite F3; exact E1 | rewrite F6; reflexivity].
      eapply GZ_SCHED_FRAME; [exact HSCH| exact WM|].
      intros x Hx. pose proof (GZ_SCHED_BELOW _ Hx) as Hxb. apply AGR; [lia| |exact (GZ_SCHED_APART_TSYS _ Hx)].
      intros Hb. apply (GZ_HEAP_APART_XSYS _ _ _ _ HR Hb). right. right. exact Hx. }
    intros k Hk. left. exact Hk.
  Qed.

  

  Lemma pf_rep_refill : forall (m mF : mem) (L : N -> option block) (p : Z) (g gF : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (bi : N) (ii ii2 : list Z),
    blk_is L (gz_self g) p 248 ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa ->
    (gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
    gz_apart L g p ->
    gz_in g = Some (bi, ii) ->
    gz_self gF = gz_self g -> gz_path_blk gF = gz_path_blk g -> gz_path gF = gz_path g -> gz_in gF = Some (bi, ii2) ->
    gz_out gF = gz_out g -> gz_strm gF = gz_strm g -> gz_msg gF = gz_msg g -> gz_mode gF = gz_mode g ->
    gz_size gF = gz_size g -> gz_out_live gF = gz_out_live g -> gz_err gF = gz_err g ->
    gz_ranges gF ->
    Frame.wmono psegsS m mF ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned (gz_set_in None g)) a) -> ~ gz_state_w p a ->
       mF (wa a) = m (wa a)) ->
    rw_cells psegsS mF p (gz_cells gF pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    buf_ok psegsS mF L (gz_in gF) ia (fst (gz_in_live gF)) (snd (gz_in_live gF)) ->
    gzrep psegsS gz_defrep gz_infrep mF L p gF.
  Proof using gz_defrep gz_infrep FDH FIH.
    intros m mF L p g gF pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 bi ii ii2 Hself L1 L2 L3 L4
      Hrest Hbf Hmd Hap Hin E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 Hrg WM Ha HC HB.
    set (g0 := gz_set_in None g).
    assert (R0 : gzrest psegsS gz_defrep gz_infrep m L p g0 pa ma ia oa).
    { destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst). split; [exact Hpb|]. split; [exact Hpc|].
      split; [exact Hmsg|]. split; [| exact Hst].
      intros Hb. destruct (Hbuf Hb) as [_ Ho]. split; [exact I | exact Ho]. }
    assert (OW0 : forall b, In b (gz_owned g0) -> In b (gz_owned g)).
    { intros b Hb. unfold g0, gz_owned, gz_blks in *. cbn [tl app gz_set_in gz_in gz_out gz_msg gz_strm gz_path_blk]
        in Hb |- *.
      rewrite Hin. destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply in_or_app; right; exact Hb]. }
    assert (AP0 : gz_apart L g0 p) by (intros b k Hb Hk; exact (Hap b k (OW0 b Hb) Hk)).
    pose proof (GzStateRebuildP.gzrest_munch_fp psegsS gz_defrep gz_infrep m mF L p g0 pa ma ia oa FDH FIH R0 AP0 WM Ha)
      as RF.
    destruct RF as (Fpb & Fpc & Fmsg & Fbuf & Fst).
    assert (OWF : forall b, In b (gz_owned gF) -> In b (gz_owned g)).
    { intros b Hb. unfold gz_owned, gz_blks in *. rewrite E2, E4, E5, E6, E7 in Hb. rewrite Hin. exact Hb. }
    assert (BF : gz_bufs gF = gz_bufs g) by (unfold gz_bufs; rewrite E9; reflexivity).
    exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [rewrite E1; exact Hself|]. split; [exact HC|].
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
    split; [exact Hrg|].
    split.
    { split; [rewrite E2, E3; exact Fpb|]. split; [rewrite E3; exact Fpc|].
      split; [unfold msg_ok in *; rewrite E7, E11; exact Fmsg|].
      split; [| unfold gz_strm_ok in *; rewrite E6; exact Fst].
      intros Hb. rewrite BF in Hb. destruct (Fbuf Hb) as [_ Fo]. split; [exact HB|]. rewrite E5, E10. exact Fo. }
    split; [intros Hb; rewrite BF in Hb; destruct (Hbf Hb) as [Hn _]; rewrite Hin in Hn; discriminate|].
    split; [rewrite E8; exact Hmd|].
    intros b k Hb Hk. exact (Hap b k (OWF b Hb) Hk).
  Qed.

   
  Lemma pf_blk_apart_xsys : forall (st : PState) (LB : list block) (m : mem) (k : block) (lo' hi' : Z),
    RHEAP st LB m -> In k LB -> 0 < blk_size k -> lo' < hi' ->
    (forall a, lo' <= a < hi' -> GzCallP.gz_xsys AddrPS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a) ->
    blk_addr k + blk_size k <= lo' \/ hi' <= blk_addr k.
  Proof using RHEAP sched_fp RATPS GZ_HEAP_APART_XSYS.
    intros st LB m k lo' hi' HR Hk Hs Hlh Hx.
    destruct (Z_le_gt_dec (blk_addr k + blk_size k) lo') as [H|H]; [left; exact H|].
    destruct (Z_le_gt_dec hi' (blk_addr k)) as [H'|H']; [right; exact H'|]. exfalso.
    apply (GZ_HEAP_APART_XSYS st LB m (Z.max (blk_addr k) lo') HR); [exists k; split; [exact Hk| lia] | apply Hx; lia].
  Qed.

   
  Lemma pf_rep_munch : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (st : PState) (LB : list block)
      (q h : Z),
    ATOP <= q -> q <= 2 ^ 64 -> RHEAP st LB m -> GzStateP.gz_in_heap L g LB ->
    GzReadP.rep psegsS gz_defrep gz_infrep m L p g ->
    Frame.munch [(q, h)] m m' -> Frame.wmono psegsS m m' ->
    GzReadP.rep psegsS gz_defrep gz_infrep m' L p g.
  Proof using rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH.
    intros m m' L p g st LB q h HQ HQ64 HR HIH Hrep MU WM.
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & _).
    assert (HPB : 0 <= p /\ p + 248 <= ATOP).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (HA0 & _ & HBk). lia. }
    assert (UFP : forall a, gzfp L p g a -> m' (wa a) = m (wa a)).
    { intros a Ha.
      assert (HB : 0 <= a < ATOP).
      { destruct Ha as [Ha | (b & k0 & Hb & Hbs & Hk & Ha)]; [lia|].
        destruct HIH as (_ & HIN & _). destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (HA0 & _ & HBk). lia. }
      apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I]. }
    exact (gzrep_agree psegsS gz_defrep gz_infrep m m' L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP).
  Qed.

   
  Lemma pf_keep_below : forall (m m' : mem) (q h a : Z),
    ATOP <= q -> q <= 2 ^ 64 -> Frame.munch [(q, h)] m m' -> 0 <= a < ATOP -> m' (wa a) = m (wa a).
  Proof using rc.
    intros m m' q h a HQ HQ64 MU Ha. apply MU. rewrite wa_unsigned by (clear - HQ HQ64 Ha; lia).
    cbn [Frame.outside]. split; [clear - HQ Ha; lia | exact I].
  Qed.

   
  Lemma pf_out_owned : forall (g : gzst) bo oo, gz_out g = Some (bo, oo) -> In bo (gz_owned g).
  Proof.
    intros g bo oo E. unfold gz_owned, gz_blks. rewrite E. cbn [tl app].
    right. apply in_or_app. right. left. reflexivity.
  Qed.

  

  Local Lemma gz_avail_walkP_errc : forall p g a1 a2,
    @GzReadPW2.rdo_contractBKDH rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S rclientS bmapS gz_defrep gz_infrep _ GZAVAIL_D GzReadP.GZAVAIL_TICKS_S AddrPS.f_gz_avail
      (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
      fst p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      (fun g => GzReadM.gz_rhinv g /\ 0 < gz_size g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ gz_how g <> COPY)
      (fun d => (gz_err g = 0 \/ gz_err g = -5) /\ gz_eof g = 0
         /\ let '(r, bytes, sy1, e1) := GzLoadKitP.load_run (Datatypes.S (Z.to_nat (gz_size g - gz_avail_in g))) (gz_fd g)
                                     (gz_size g - gz_avail_in g) [] (DslZlibS.zt_sys (DState.d_t d)) 0 in
            r < 0 /\ (e1 <> SysState.EAGAIN \/ bytes = []))
      (fun _ _ _ => True) GzReadP.no_buf
      snd (fun _ _ => True)
      (fun r m L m' L' => GzReadPW2.rd_hpostW2 psegsS gz_defrep gz_infrep snd p r m' L'
         /\ GzReadPW2.blk_mkeep g (snd r) L L'
         /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
         /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
               forall a, blk_addr k <= a < blk_addr k + blk_size k -> m' (Mem.wa a) = m (Mem.wa a))).
  Proof using BMAP_IN FDH FIH GZE_D GZ_BMAP_KEEP GZ_BMAP_LOOKUP GZ_HEAP_APART_XSYS GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RAUXV_TSYS GZ_RCLIENT_ABOVE GZ_RCLIENT_BLK GZ_RHEAP_BELOW GZ_RHEAP_DISJ GZ_RHEAP_FRAME GZ_RHEAP_NODUP GZ_RHEAP_POS GZ_RHEAP_TLS GZ_RHEAP_TSYS GZ_RPRES_CLIENT GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_BELOW GZ_SCHED_DSTATE GZ_SCHED_FRAME GZ_TLS_BELOW GZ_TLS_BELOW_D GZ_TLS_CLIENT GZ_TSYS_BELOW HD64 HD_ERR RNR STRERR_S TSR.
    intros p g a1 a2.
    unfold GzReadPW2.rdo_contractBKDH.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B (Ha0 & Ha1 & Ha2) Hpre Hrep Hheap (Hrh & Hsz & Hwq & Hui & Hnc) (EOK & EF0 & ERRC0) _ _ _.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (HMODE & HHOW & HSZC & HHV & HHN & HAI & HNI & HSK & HAG & HEOF & HPAST & HGZ & HSI & HWANT & HSZM &
                      HS0 & HCAR & HERR & HPATH).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & HC & HL1 & HL2 & HL3 & HL4 & HRG & Hrest & Hbf & Hmd & Hap).
    assert (HPB : p + 248 <= ATOP).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (_ & _ & HBk). clear - Ha Hsz' HBk. lia. }
    assert (HP0 : 0 <= p).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (HA0 & _ & _). clear - Ha HA0. lia. }
    pose proof (@ATOP_range rc) as HAR. unfold ATOP_MIN, ATOP_MAX in HAR.
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    assert (EA0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    assert (E32 : - 2 ^ 31 <= gz_err g < 2 ^ 31).
    { cbn [In] in HERR.
      unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR,
             ZIface.Z_MEM_ERROR in HERR.
      clear - HERR. lia. }
    assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite HMODE; apply Z.eqb_refl).
     
    assert (ALO : p + RehostTac.GZ_STATE_SIZE <= lo) by (unfold RehostTac.GZ_STATE_SIZE; clear - HPB HATOP; lia).
    assert (L64 : lo <= bv_unsigned sp - 64) by (clear - HLOD HD64; lia).
    assert (S63 : bv_unsigned sp < 2 ^ 63) by (clear - HSPB HB47; lia).
    assert (EF32 : - 2 ^ 31 <= gz_eof g < 2 ^ 31) by (clear - HEOF; lia).
    pose proof (pf_head_of_cells psegsS m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HL1 HL2 HC)
      as HH.
    rewrite RD in HH. cbn [pick negb] in HH.
    match goal with |- implM _ _ _ ?Q _ => set (QP := Q) end.
     
    destruct HSZC as [(HS00 & _ & _) | (_ & bi & ii & bo & oo & Hin & Hlen & Hout & Hlo)]; [clear - HS00 Hsz; lia|].
    destruct (GzReadFacts.gz_avail_m_load StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g bi ii
                (ZHooksS.gs0 d) EOK EF0 Hin) as (kk & EM & EK).
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hstrm).
    assert (BU : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; clear - Hsz; lia).
    destruct (Hbuf BU) as [Hi Ho].
    pose proof Hi as Hi0. unfold buf_ok in Hi0. rewrite Hin in Hi0.
    destruct Hi0 as ((kin & Hkin & HA & Hn) & Hlh & Hh & j1 & j2 & Ci).
    pose proof (in_owned_in g bi ii Hin) as HOwn.
    assert (HBi : In bi (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HOwn).
    pose proof Hheap as Hheap0. destruct Hheap0 as (HNDb & HIN & HIDu).
    destruct (HIN bi HBi) as (kin' & Hkin' & HinL). rewrite Hkin in Hkin'. injection Hkin' as <-.
    pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m kin HR HinL) as (HK0 & HK1 & HK2).
    pose proof (GZ_RHEAP_POS st (LB ++ LBL) m kin HR HinL) as HKP.
    pose proof (Hap bi kin HOwn Hkin) as APk.
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (kp & Hkp & HinP).
    pose proof Hself as Hself0. destruct Hself0 as (kp' & Hkp' & HAp & Hnp). rewrite Hkp in Hkp'. injection Hkp' as <-.
    subst tp.
    destruct HERRP as (HERE & HEAP1 & HEAP2).
     
    assert (SZP : 0 < blk_size kp) by (clear - Hnp; lia).
    assert (SZI : 0 < blk_size kin) by (clear - Hn Hlen Hsz; lia).
    assert (PTSE : TrampSysStmt.PLAN_TAB AddrPS.d_fabsent < TrampSysStmt.SYS_END AddrPS.d_fabsent)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; clear; lia).
    assert (EA4 : errno_addr (Z_to_bv 64 RATPS) < errno_addr (Z_to_bv 64 RATPS) + 4) by (clear; lia).
    assert (PSY : p + 248 <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent \/ TrampSysStmt.SYS_END AddrPS.d_fabsent <= p).
    { destruct (pf_blk_apart_xsys st (LB ++ LBL) m kp (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent)
                  (TrampSysStmt.SYS_END AddrPS.d_fabsent) HR HinP SZP PTSE (fun a Ha => or_introl Ha)) as [H|H];
        clear - H HAp Hnp; lia. }
    assert (ISY : ia + gz_size g <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent
                  \/ TrampSysStmt.SYS_END AddrPS.d_fabsent <= ia).
    { destruct (pf_blk_apart_xsys st (LB ++ LBL) m kin (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent)
                  (TrampSysStmt.SYS_END AddrPS.d_fabsent) HR HinL SZI PTSE (fun a Ha => or_introl Ha)) as [H|H];
        clear - H HA Hn Hlen; lia. }
    assert (PER : p + 248 <= errno_addr (Z_to_bv 64 RATPS) \/ errno_addr (Z_to_bv 64 RATPS) + 4 <= p).
    { destruct (pf_blk_apart_xsys st (LB ++ LBL) m kp (errno_addr (Z_to_bv 64 RATPS)) (errno_addr (Z_to_bv 64 RATPS) + 4)
                  HR HinP SZP EA4 (fun a Ha => or_intror (or_introl Ha))) as [H|H]; clear - H HAp Hnp; lia. }
    assert (IER : ia + gz_size g <= errno_addr (Z_to_bv 64 RATPS) \/ errno_addr (Z_to_bv 64 RATPS) + 4 <= ia).
    { destruct (pf_blk_apart_xsys st (LB ++ LBL) m kin (errno_addr (Z_to_bv 64 RATPS))
                  (errno_addr (Z_to_bv 64 RATPS) + 4) HR HinL SZI EA4
                  (fun a Ha => or_intror (or_introl Ha))) as [H|H]; clear - H HA Hn Hlen; lia. }
    assert (TLS : bv_unsigned (Z_to_bv 64 RATPS) + -160 <= lo)
      by (unfold GzCallP.GZ_TLS_BELOW in GZ_TLS_BELOW; clear - GZ_TLS_BELOW HATOP; lia).
    assert (L96 : lo <= bv_unsigned sp - 96) by (clear - HLOD HD64; lia).
    assert (HFD32 : - 2 ^ 31 <= gz_fd g < 2 ^ 31) by (destruct HRG as (_ & _ & _ & H4 & _); unfold gz_s32 in H4; exact H4).
    assert (HSZ30 : 0 < gz_size g < 2 ^ 30) by (clear - Hsz HSZM; lia).
     
    destruct (pf_rw_cells_firstn psegsS m p _ 26 HC) as [_ HT0].
    unfold gz_cells in HT0. cbn [firstn skipn] in HT0.
    change (p + Z.of_nat (cells_size _)) with (p + 136) in HT0.
    assert (L1z : length (firstn 4 zr1) = 4%nat) by (rewrite length_firstn; clear - HL3; lia).
    assert (L2z : length (skipn 4 zr1) = 8%nat) by (rewrite length_skipn; clear - HL3; lia).
    assert (L3z : length (firstn 4 zr2) = 4%nat) by (rewrite length_firstn; clear - HL4; lia).
    assert (L4z : length (firstn 8 (skipn 4 zr2)) = 8%nat) by (rewrite length_firstn, length_skipn; clear - HL4; lia).
    assert (L5z : length (skipn 12 zr2) = 64%nat) by (rewrite length_skipn; clear - HL4; lia).
    rewrite <- (firstn_skipn 4 zr1) in HT0. rewrite (pf_split3 zr2) in HT0.
    destruct (pf_zs_of_cells psegsS m (p + 136) _ _ _ _ _ _ _ _ _ L1z L2z L3z L4z L5z HT0) as [ZSm R64].
    rewrite EF0 in HH.
     
    set (lo' := fst (gz_in_live g)) in *. set (hi' := snd (gz_in_live g)) in *.
    pose proof Ci as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as (CW1 & CW2 & CW3 & _).
    set (Sl := zbytes (gz_slice ii lo' hi')) in *.
    assert (CIN : rw_cells psegsS m ia [CB (length ii) (j1 ++ Sl ++ j2)]).
    { apply (pf_rw_cells_rebytes psegsS m ia _ _ Ci).
      - cbn [cells_wf cell_wf]. rewrite !length_app. split; [clear - CW1 CW2 CW3 Hlh Hh; lia | exact I].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity. }
    pose proof (u8arr_of_rw_cells psegsS m ia _ _ CIN) as U8.
    set (q := match gz_next_in g with GpBuf q0 => q0 | GpAt _ => 0 end).
    assert (LV : 0 < gz_avail_in g -> gz_next_in g = GpBuf q /\ lo' = q /\ hi' = q + gz_avail_in g /\ 0 <= q
                                      /\ q + gz_avail_in g <= gz_size g).
    { intros Hp. destruct (HNI Hp) as (q0 & E1 & E2 & E3). unfold q, lo', hi', gz_in_live. rewrite E1.
      replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hp; lia). cbv beta iota.
      repeat split; first [reflexivity | clear - E2 E3; lia]. }
    assert (HOFF : 0 < gz_avail_in g ->
                   (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) = ia + q /\ 0 <= q
                   /\ q + gz_avail_in g <= gz_size g).
    { intros Hp. destruct (LV Hp) as (E1 & _ & _ & E4 & E5).
      replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hp; lia). rewrite E1.
      cbn [gz_ptr_val]. repeat split; first [reflexivity | clear - E4 E5; lia]. }
    assert (HNTH : forall j, 0 <= j < gz_avail_in g ->
                   nth_error (j1 ++ Sl ++ j2) (Z.to_nat (q + j)) = nth_error Sl (Z.to_nat j)).
    { intros j Hj. destruct (LV ltac:(clear - Hj; lia)) as (_ & E2 & E3 & E4 & E5).
      rewrite nth_error_app2 by (clear - CW1 E2 E4 Hj; lia).
      replace (Z.to_nat (q + j) - length j1)%nat with (Z.to_nat j) by (clear - CW1 E2 E4 Hj; lia).
      apply nth_error_app1. clear - CW2 E2 E3 E4 Hj. lia. }
     
    destruct (GzLoadKitP.load_run (Datatypes.S (Z.to_nat (gz_size g - gz_avail_in g))) (gz_fd g)
                (gz_size g - gz_avail_in g) [] (DslZlibS.zt_sys (DState.d_t d)) 0) as [[[r bytes] sy1] e1] eqn:ELR.
     
    assert (ALO2 : p + 248 <= lo) by (clear - HPB HATOP; lia).
    assert (HLDD : Z.of_nat (length (j1 ++ Sl ++ j2)) = gz_size g)
      by (rewrite !length_app; clear - CW1 CW2 CW3 Hlh Hh Hlen; lia).
    assert (HINPf : 0 < ia /\ ia + gz_size g <= lo) by (clear - HKP HA HK2 Hn Hlen HATOP; lia).
    assert (HIAf : ia + gz_size g <= p \/ p + 248 <= ia) by (clear - APk HA Hn Hlen; lia).
    assert (HTPf : 164 <= bv_unsigned (Z_to_bv 64 RATPS) /\ errno_addr (Z_to_bv 64 RATPS) + 4 <= lo)
      by (clear - HTP TLS; lia).
    assert (HEAf : errno_addr (Z_to_bv 64 RATPS) + 4 <= p \/ p + 248 <= errno_addr (Z_to_bv 64 RATPS))
      by (clear - PER; lia).
    assert (HEIf : errno_addr (Z_to_bv 64 RATPS) + 4 <= ia \/ ia + gz_size g <= errno_addr (Z_to_bv 64 RATPS))
      by (clear - IER; lia).
    assert (HSYFf : TrampSysStmt.SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 96
                    \/ bv_unsigned sp <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) by (clear - HSAP HD64; lia).
    pose proof (pf_prefix TSR p lo
                    
                   _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _  _ _  _ _ _ _ _  _ _  _ _
                   (j1 ++ Sl ++ j2) Sl _ ra sp gp (Z_to_bv 64 RATPS) t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4
                   s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (DslZlibS.zt_sys (DState.d_t d))
                   ALO2 HSTK L96 S63 HH ZSm EOK HSZ30 HAI HOFF U8 HLDD HNTH HINPf HIAf HERE HTPf HEAf HEIf HMI HSYS HFD32
                   HSYFf HEAP2 ISY PSY) as PRE.
    rewrite ELR in PRE.
     
    set (ii1 := GzReadFacts.gz_avail_ii g ii) in *.
    set (gin := gz_set_in (Some (bi, ii1)) g) in *.
    set (gh1 := ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 []).
    assert (ERRC : r < 0 /\ (e1 <> SysState.EAGAIN \/ bytes = []))
      by (first [rewrite ELR in ERRC0 | idtac]; exact ERRC0).
    clear ERRC0.
     
    destruct ERRC as [RN EGOT].
    match goal with |- implM _ ?C _ _ _ => set (CC := C) end.
    apply (implM_evt psegsS CC st QP (fun ms1 => implM psegsS CC st QP ms1)); [| intros ms1 H; exact H].
     
    eapply evt_cut; [exact PRE|]. clear PRE.
    intros ms1 (m0 & D0 & MU0 & WM0 & FR0 & HD0 & ZS0 & U80 & HLD0 & HN0 & HN1 & HE1).
    cbv beta iota in HE1.
    destruct HE1 as (u0 & u1 & u2 & c1 & c2 & c3 & c4' & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m1 & g0 & Ems1 & HG1 & HG2
                     & HG3 & MU1 & WM1 & MI1 & STK1 & SC1 & ER1 & ACC1 & FREE1 & HNEG1 & HNN1 & HLE1 & HBY1).
    subst ms1.
    assert (FR1 : rw_cells psegsS m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_transport psegsS _ m0 m1 _ _ FR0 MU1 WM1). unfold pf_W. cbn [cells_size csize Nat.add].
      clear - L96 HINPf HTPf HSYFf. repeat split; lia. }
    assert (HD1 : rw_cells psegsS m1 p (RehostTac.gz_head (gz_have g)
                    (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g)
                    (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) 0 (gz_past g) (gz_level g)
                    (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
                    (RehostTac.pad0_ag 0 (pad1 ++ le4 (wz (gz_junk g)) ++ le4 (wz (gz_again g)) ++ pad2))
                    (le4 (wz fn)))).
    { apply (rw_cells_transport psegsS _ m0 m1 _ _ HD0 MU1 WM1). unfold pf_W, RehostTac.gz_head.
      cbn [cells_size csize Nat.add]. clear - L96 HINPf HTPf HSYFf PSY PER HIAf ALO2 HAI. repeat split; lia. }
    pose proof (rw_cells_transport psegsS _ m0 m1 _ _ ZS0 MU1 WM1
                  ltac:(unfold pf_W, RehostTac.zs_head; cbn [cells_size csize Nat.add];
                        clear - L96 HINPf HTPf HSYFf PSY PER HIAf ALO2 HAI; repeat split; lia)) as ZS1.
    destruct (HNEG1 RN) as (Rm1 & HE1R). subst r.
    assert (G0E : g0 = Z.of_nat (length bytes)) by exact (HG1 ltac:(clear; lia)).
    assert (EG11 : e1 <> 11 \/ g0 = 0).
    { rewrite G0E. destruct EGOT as [E|E]; [left; exact E | right; subst bytes; reflexivity]. }
     
    eapply evt_cut.
    { eapply (GzAvailSegGP.gavg_err p);
        [ exact HD1 | rewrite !length_app, HL1, HL2, !RehostTac.le4_length14; clear; lia | exact ER1
        | unfold RehostTac.GZ_STATE_SIZE; clear - PER; lia | exact HE1R | exact EG11
        | rewrite G0E; clear - HLE1 HSZ30 HAI; lia | exact MI1 ]. }
    intros ms2 (a1x & m2 & Ems2 & HD2 & MU2 & WM2 & MI2).
    subst ms2.
     
    assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_transport psegsS _ m1 m2 _ _ FR1 MU2 WM2). cbn [cells_size csize Nat.add].
      clear - L96 ALO2. repeat split; lia. }
    assert (STK2 : stk psegsS m2 lo (bv_unsigned sp + -48)).
    { apply (Frame.stk_transport_disjoint psegsS _ m1 m2 _ _ STK1 MU2 WM2). cbn [Frame.disjoint_from].
      clear - ALO2. split; [lia| exact I]. }
    assert (STK2s : stk psegsS m2 lo (bv_unsigned sp)).
    { pose proof (Frame.stk_release psegsS m2 lo _ _ STK2 FR2 ltac:(clear - L96; lia)) as H.
      assert (E48 : bv_unsigned sp + -48 + Z.of_nat (cells_size [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
                    = bv_unsigned sp) by (cbn [cells_size csize Nat.add]; clear; lia).
      rewrite E48 in H. exact H. }
    assert (SC2 : TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m2 sy1).
    { apply (SysCellsP.sys_cells_magree psegsS _ _ m1 m2 sy1 (DrvAgree.magree_of_munch psegsS _ m1 m2 MU2 WM2));
        [| exact SC1].
      intros a Ha. clear - Ha PSY. repeat split; lia. }
    assert (ER2 : rw_cells psegsS m2 (errno_addr (Z_to_bv 64 RATPS)) [C4 (Z_to_bv 64 e1)]).
    { apply (rw_cells_transport psegsS _ m1 m2 _ _ ER1 MU2 WM2). cbn [cells_size csize Nat.add].
      clear - PER. repeat split; lia. }
    destruct (ZliftSKitP.zexit_fields gh1 d) as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & _).
     
    assert (XSUB : forall a, GzStateP.gzfp L p g a -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct Ha as [Ha | (b & k0 & Hb & Hbs & Hk & Ha)].
      - exists kp. split; [exact HinP| clear - Ha HAp Hnp; lia].
      - destruct (HIN b Hb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
        exists k0. split; [exact Hin' | exact Ha]. }
     
    assert (CP1 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp
                    (Z_to_bv 64 RATPS) LB LBL (fun a => GzStateP.gzfp L p g a) lo m st (ZliftSKitP.zexit gh1 d) m2
                    LBL fc B).
    { apply (pf_post GZAVAIL_D GzReadP.GZAVAIL_TICKS_S m m2 st d LB LBL ra sp fc lo B gh1 _
               ltac:(clear - HD64; lia) Hpre).
      - exact XSUB.
      - intros x H1 H2 H3.
        assert (Hp : ~ (p <= bv_unsigned x < p + 248)) by (intros Hc; apply H2; left; exact Hc).
        assert (Hbs : bi <> gz_self g).
        { intros E. rewrite E, Hkp in Hkin. injection Hkin as Ek. subst kin. clear - APk HAp Hnp. lia. }
        assert (Hix : ~ (ia <= bv_unsigned x < ia + gz_size g)).
        { intros Hc. apply H2. right. exists bi, kin. split; [exact HBi|]. split; [exact Hbs|].
          split; [exact Hkin| clear - Hc HA Hn Hlen; lia]. }
        assert (Ht1 : ~ (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= bv_unsigned x
                         < TrampSysStmt.SYS_END AddrPS.d_fabsent)) by (intros Hc; apply H3; left; exact Hc).
        assert (Ht2 : ~ (errno_addr (Z_to_bv 64 RATPS) <= bv_unsigned x < errno_addr (Z_to_bv 64 RATPS) + 4))
          by (intros Hc; apply H3; right; exact Hc).
        rewrite (MU2 x) by (clear - Hp; repeat split; lia).
        rewrite (MU1 x) by (unfold pf_W; clear - H1 Ht1 Ht2 Hix L96 HAI; repeat split; lia).
        apply MU0. clear - H1 Hp Hix Ht2 L96. repeat split; lia.
      - exact (Frame.wmono_trans psegsS m m1 m2 (Frame.wmono_trans psegsS m m0 m1 WM0 WM1) WM2).
      - exact MI2.
      - exact STK2s.
      - exact SC2.
      - exact ER2.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
     
    assert (CPRE1 : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                      GZAVAIL_D GzReadP.GZAVAIL_TICKS_S m2 st (ZliftSKitP.zexit gh1 d) LB LBL ra sp (Z_to_bv 64 RATPS)
                      fc lo B).
    { eapply GzDpostSeqP.gz_call_pre_next;
        [ exact GZ_PRELRO_RPRES | exact GZ_RPRES_CLIENT | exact GZ_TLS_CLIENT | exact Hpre | exact CP1 | exact XSUB
        | | clear; lia | exact HRA2 | exact Z5 | exact Z6 | rewrite Z3; unfold gh1; cbn [ZHooksS.gs_tick]; apply Z.le_refl
        | rewrite Z3; exact HANT ].
      intros iL HiL. eapply GzDpostSeqP.gz_tls_off_X; [exact GZ_RHEAP_TLS | exact HR | exact XSUB | exact HiL]. }
     
    assert (RA_S : bv_unsigned (wz GzAvailSegGP.PC_GAV_STRERR_RET) mod 2 = 0) by (vm_compute; reflexivity).
    assert (RA_E : bv_unsigned (wz GzAvailSegGP.PC_GAV_GZERR_RET) mod 2 = 0) by (vm_compute; reflexivity).
    assert (MUr : Frame.munch [(bv_unsigned sp + -48, bv_unsigned sp)] m2 m2) by (intros x _; reflexivity).
    assert (M16 : (bv_unsigned sp - (bv_unsigned sp + -48)) mod 16 = 0)
      by (replace (bv_unsigned sp - (bv_unsigned sp + -48)) with 48 by (clear; lia); reflexivity).
    assert (DE0 : 0 <= GzWriteDS.GZERROR_DEPTH_P) by (vm_compute; intro HDE; discriminate HDE).
    assert (CPRE_S : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                       0 0 m2 st (ZliftSKitP.zexit gh1 d) LB LBL (wz GzAvailSegGP.PC_GAV_STRERR_RET)
                       (Z_to_bv 64 (bv_unsigned sp + -48)) (Z_to_bv 64 RATPS) fc lo B).
    { eapply GzDpostSeqP.gz_call_pre_push;
        [ exact GZ_RHEAP_FRAME | exact GZ_RAUXV_FRAME | exact GZ_SCHED_FRAME | exact GZ_SCHED_BELOW
        | exact GZ_PRELRO_FRAME | exact GZ_TLS_BELOW_D | exact CPRE1 | clear; lia | clear - HD64; lia | clear; lia
        | clear - L96; lia | exact M16 | unfold GzReadP.GZAVAIL_TICKS_S; clear; lia | exact RA_S | exact MUr
        | exact (Frame.wmono_refl psegsS m2) | exact MI2 | exact STK2 ]. }
    assert (CPRE_E : GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                       GzWriteDS.GZERROR_DEPTH_P GzOpenS.GZERROR_TICKS m2 st (ZliftSKitP.zexit gh1 d) LB LBL
                       (wz GzAvailSegGP.PC_GAV_GZERR_RET) (Z_to_bv 64 (bv_unsigned sp + -48)) (Z_to_bv 64 RATPS) fc lo B).
    { eapply GzDpostSeqP.gz_call_pre_push;
        [ exact GZ_RHEAP_FRAME | exact GZ_RAUXV_FRAME | exact GZ_SCHED_FRAME | exact GZ_SCHED_BELOW
        | exact GZ_PRELRO_FRAME | exact GZ_TLS_BELOW_D | exact CPRE1 | exact DE0 | clear - HD_ERR; lia | clear; lia
        | clear - L96; lia | exact M16 | unfold GzReadP.GZAVAIL_TICKS_S, GzOpenS.GZERROR_TICKS; clear; lia
        | exact RA_E | exact MUr | exact (Frame.wmono_refl psegsS m2) | exact MI2 | exact STK2 ]. }
     
    eapply evt_cut.
    { eapply STRERR_S; [reflexivity | clear - HE1R; lia | exact CPRE_S]. }
    intros ms3 (a0s & a1s & a2s & Ems3 & CPS & ROC).
    subst ms3.
    assert (RPS : ret_pc (wz GzAvailSegGP.PC_GAV_STRERR_RET) = wz GzAvailSegGP.PC_GAV_STRERR_RET)
      by (apply bv_eq; vm_compute; reflexivity).
    rewrite RPS.
    set (M := bv_unsigned a0s) in *.
    assert (EA0 : a0s = wz M) by (unfold M; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite EA0.
     
    eapply evt_cut; [eapply (GzAvailSegGP.gavg_err_strerr M); exact MI2|].
    intros ms4 Ems4. cbv beta in Ems4. subst ms4.
    apply evt_done.
     
    set (W := GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes).
    set (gE := if e1 =? SysState.EAGAIN then gz_set_again 1 (gz_set_again 0 gin) else gz_set_again 0 gin).
    set (msg := Some (StrError.strerror_m e1)).
    assert (ELM : GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) gin
                    (gz_size g - gz_avail_in g) (ZHooksS.gs0 d)
                  = ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) gE ZIface.Z_ERRNO msg)
                      (fun g2 => ZIface.sret (-1, bytes, g2)) gh1).
    { unfold ZHooksS.gs0, gh1, gE, msg.
      destruct (Z.eq_dec e1 SysState.EAGAIN) as [EA|NEA].
      - rewrite (proj2 (Z.eqb_eq e1 SysState.EAGAIN) EA).
        assert (BN : bytes = []) by (destruct EGOT as [E|E]; [contradiction | exact E]).
        exact (GzLoadKitP.gz_load_m_run_again_err StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 gin
                 _ _ _ _ _ _ _ (-1) bytes sy1 e1 ELR ltac:(clear; lia) EA BN).
      - rewrite (proj2 (Z.eqb_neq e1 SysState.EAGAIN) NEA).
        exact (GzLoadKitP.gz_load_m_run_err StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 gin
                 _ _ _ _ _ _ _ (-1) bytes sy1 e1 ELR ltac:(clear; lia) NEA). }
    destruct (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) gE ZIface.Z_ERRNO msg gh1) as [[g2 gh2]|x1 x2|x1|x1]
      eqn:RE.
    2-4:  
      (unfold CC, ZHooksS.zliftS; apply ZcLift.implMD_get_l; cbv beta; rewrite EM, ELM;
       unfold ZIface.sbind at 1; rewrite RE; cbn [Prog.mbind]; apply implM_unr).
     
    assert (RUNA : GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g
                     (ZHooksS.gs0 d) = Prog.MRet ((-1, gz_set_in (Some (bi, W)) g2), gh2)).
    { rewrite EM, ELM. unfold ZIface.sbind, ZIface.sret. rewrite RE. cbn [Prog.mbind]. rewrite EK. reflexivity. }
     
    unfold CC.
    apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS _ ZHooksD.G0
                    (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) d
                    (-1, gz_set_in (Some (bi, W)) g2) gh2 st QP _ RUNA)).
    apply (ZliftSKitP.replayD_zexit raw_malloc raw_free psegsS (rev (ZHooksS.gs_log gh2))
             (-1, gz_set_in (Some (bi, W)) g2) gh1 gh2 d st QP _).
    set (d1 := ZliftSKitP.zexit gh1 d) in *.
    assert (GS1 : ZHooksS.gs0 d1 = gh1).
    { unfold ZHooksS.gs0. rewrite Z1, Z2, Z3, Z5, Z6. reflexivity. }
    set (gE' := gz_set_in (Some (bi, W)) gE).
    pose (MERR := fun hk : GH => ZIface.sbind (GzErrorS.gz_error_h hk gE' ZIface.Z_ERRNO msg)
                                   (fun g3 => ZIface.sret (-1, g3))).
    assert (RE' : GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) gE' ZIface.Z_ERRNO msg gh1
                  = Prog.MRet (gz_set_in (Some (bi, W)) g2, gh2)) by exact (pf_err_set_in_comm _ _ _ _ _ _ _ _ RE).
    assert (RUN2 : MERR (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1)
                   = Prog.MRet ((-1, gz_set_in (Some (bi, W)) g2), gh2)).
    { unfold MERR, ZIface.sbind. rewrite GS1, RE'. reflexivity. }
    apply (proj1 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS _ ZHooksD.G0 MERR d1
                    (-1, gz_set_in (Some (bi, W)) g2) gh2 st QP _ RUN2)).
     
    assert (EQS : gz_self gE' = gz_self g /\ gz_path_blk gE' = gz_path_blk g /\ gz_path gE' = gz_path g
                  /\ gz_in gE' = Some (bi, W) /\ gz_out gE' = gz_out g /\ gz_strm gE' = gz_strm g
                  /\ gz_msg gE' = gz_msg g /\ gz_mode gE' = gz_mode g /\ gz_size gE' = gz_size g
                  /\ gz_out_live gE' = gz_out_live g /\ gz_err gE' = gz_err g).
    { unfold gE', gE, gin. destruct (e1 =? SysState.EAGAIN); repeat split; reflexivity. }
    destruct EQS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
     
    assert (NDI : forall b, In b (gz_owned (gz_set_in None g)) -> b <> bi).
    { clear - HNDb Hin. intros b Hb E. subst b. pose proof HNDb as N0. unfold gz_blks in N0. rewrite Hin in N0. cbn [app] in N0.
      unfold gz_owned, gz_blks in Hb. cbn [tl app gz_set_in gz_in gz_out gz_msg gz_strm gz_path_blk] in Hb.
      inversion N0 as [|x0 l0 H1 H2]; subst. inversion H2 as [|x1 l1 H3 H4]; subst.
      inversion H4 as [|x2 l2 H5 H6]; subst.
      destruct Hb as [E|Hb].
      - apply H3. rewrite E. first [apply elem_of_list_In; left; reflexivity | left; reflexivity | constructor].
      - apply H5. clear - Hb.
        match type of Hb with In _ ?l => revert Hb; generalize l end.
        intros l Hb. induction l as [|y l IH]; [destruct Hb|].
        destruct Hb as [Hb|Hb]; [subst y; constructor | constructor 2; exact (IH Hb)]. }
    pose proof (GZ_RHEAP_BELOW _ _ _ kp HR HinP) as (KP0 & _ & _).
    assert (AGR2 : forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned (gz_set_in None g)) a) ->
                   ~ gz_state_w p a -> m2 (wa a) = m (wa a)).
    { intros a [Ha|(b & k & Hb & Hk & Hr)] Hw.
      - unfold gz_state_w in Hw.
        assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - Ha ALO2 L96 S63 KP0 HAp; lia).
        rewrite (MU2 (wa a)) by (rewrite Hwa; clear - Ha Hw; repeat split; lia).
        rewrite (MU1 (wa a)) by (rewrite Hwa; unfold pf_W; clear - Ha Hw L96 ALO2 PSY PER HIAf HAI;
                                   repeat split; lia).
        apply MU0. rewrite Hwa. clear - Ha Hw L96 ALO2 HIAf PER. repeat split; lia.
      - assert (Hbi : b <> bi) by exact (NDI b Hb).
        assert (HbO : In b (gz_owned g)).
        { unfold gz_owned, gz_blks in Hb |- *.
          cbn [tl app gz_set_in gz_in gz_out gz_msg gz_strm gz_path_blk] in Hb |- *. rewrite Hin.
          destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply in_or_app; right; exact Hb]. }
        assert (HbB : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HbO).
        destruct (HIN b HbB) as (k' & Hk' & HinK). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW _ _ _ k HR HinK) as (K0 & K1 & K2).
        pose proof (Hap b k HbO Hk) as AK.
        assert (DK : blk_addr k + blk_size k <= blk_addr kin \/ blk_addr kin + blk_size kin <= blk_addr k).
        { apply (GZ_RHEAP_DISJ _ _ _ k kin HR HinK HinL). intros Eid. apply Hbi.
          exact (HIDu b bi k kin HbB HBi Hk Hkin Eid). }
        assert (NX : ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a)
          by (apply (GZ_HEAP_APART_XSYS _ _ _ a HR); exists k; split; [exact HinK | exact Hr]).
        unfold GzCallP.gz_xsys in NX.
        assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - Hr K0 K2 HAR; lia).
        rewrite (MU2 (wa a)) by (rewrite Hwa; clear - Hr AK; repeat split; lia).
        rewrite (MU1 (wa a)) by (rewrite Hwa; unfold pf_W; clear - Hr K2 HATOP L96 NX DK HA Hn Hlen HAI;
                                   repeat split; lia).
        apply MU0. rewrite Hwa. clear - Hr K2 HATOP L96 NX DK HA Hn Hlen AK. repeat split; lia. }
     
    eapply (ZliftThenP.zliftS_then raw_malloc raw_free psegsS _ _ ZHooksD.G0 MERR
              (fun hk => GzErrorS.gz_error_h hk gE' ZIface.Z_ERRNO msg)
              (fun r => Prog.MRet ((-1, fst r), snd r)) (fun g3 => (-1, g3)) d1 st _ QP _).
    - unfold MERR, ZIface.sbind. rewrite GS1, RE'. reflexivity.
    - intros aa3 gg3. reflexivity.
    - change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => GzErrorS.gz_error_h hk gE' ZIface.Z_ERRNO msg) d1)
        with (GzOpenS.gz_error_z gE' ZIface.Z_ERRNO msg d1).
       
      assert (EBE : gz_blks gE' = gz_blks g).
      { unfold gE', gE, gin. destruct (e1 =? SysState.EAGAIN); unfold gz_blks;
          cbn [gz_self gz_path_blk gz_in gz_out gz_msg gz_strm gz_set_in gz_set_again]; rewrite Hin; reflexivity. }
      assert (HIN2 : GzStateP.gz_in_heap L gE' LBL).
      { pose proof Hheap as (N1 & N2 & N3). unfold GzStateP.gz_in_heap. rewrite EBE.
        split; [exact N1|]. split; [| exact N3].
        intros b Hb. destruct (N2 b Hb) as (k & Hk & _). exists k. split; [exact Hk | exact (BMAP_IN _ _ _ _ Hk)]. }
      pose proof CPRE_E as ((HR2 & _) & _).
      assert (REP2 : GzStateP.gzrep psegsS gz_defrep gz_infrep m2 L p gE').
      {  
        pose proof HD2 as HD2'.
        rewrite (pf_pad0_ag4 (if e1 =? 11 then 1 else 0) pad1 _ _ pad2 HL1 (RehostTac.le4_length14 _)
                   (RehostTac.le4_length14 _)) in HD2'.
        change (e1 =? 11) with (e1 =? SysState.EAGAIN) in HD2'.
        set (zr1' := firstn 4 zr1 ++ skipn 4 zr1).
        set (zr2' := firstn 4 zr2 ++ firstn 8 (skipn 4 zr2) ++ skipn 12 zr2).
        assert (L12 : length zr1' = 12%nat) by (unfold zr1'; rewrite length_app; clear - L1z L2z; lia).
        assert (L76 : length zr2' = 76%nat) by (unfold zr2'; rewrite !length_app; clear - L3z L4z L5z; lia).
        assert (C26 : rw_cells psegsS m2 p
                        (firstn 26 (gz_cells gE' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1' zr2'))).
        { refine (pf_head_back psegsS m2 p gE' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1' zr2'
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL1 HL2
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD2').
          all: unfold gE', gE, gin; destruct (e1 =? SysState.EAGAIN); unfold pick, gz_rd;
            cbn [gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_how gz_start gz_eof gz_past gz_level
                 gz_strategy gz_reset gz_skip gz_err gz_junk gz_again gz_finish gz_set_in gz_set_again];
            rewrite ?HMODE, ?EF0; reflexivity. }
         
        assert (R64E : rw_cells psegsS m2 (p + 136 + 48) [CB 64 (skipn 12 zr2)]).
        { pose proof (rw_cells_transport psegsS _ m m0 _ _ R64 MU0 WM0
                        ltac:(cbn [cells_size csize Nat.add]; clear - L96 HINPf HTPf HIAf ALO2 PER; repeat split; lia))
            as T0r.
          pose proof (rw_cells_transport psegsS _ m0 m1 _ _ T0r MU1 WM1
                        ltac:(unfold pf_W; cbn [cells_size csize Nat.add];
                              clear - L96 HINPf HTPf HSYFf PSY PER HIAf ALO2 HAI; repeat split; lia)) as T1r.
          exact (rw_cells_transport psegsS _ m1 m2 _ _ T1r MU2 WM2
                   ltac:(cbn [cells_size csize Nat.add]; clear; repeat split; lia)). }
        pose proof (rw_cells_transport psegsS _ m1 m2 _ _ ZS1 MU2 WM2
                      ltac:(unfold RehostTac.zs_head; cbn [cells_size csize Nat.add]; clear; repeat split; lia)) as ZS2.
        pose proof (pf_cells_of_zs psegsS m2 (p + 136) _ _ _ _ _ _ _ _ _ L1z L2z L3z L4z L5z ZS2 R64E) as SIX.
        assert (C6 : rw_cells psegsS m2 (p + Z.of_nat (cells_size (firstn 26 (gz_cells gE' pa ma ia oa nx st0 jk hw ef rs
                                                 fn ni no ao pad1 pad2 zr1' zr2'))))
                       (skipn 26 (gz_cells gE' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1' zr2'))).
        { apply (pf_rw_cells_eq psegsS m2 _ _ _ _ SIX); [reflexivity|].
          unfold gz_cells, gE', gE, gin. destruct (e1 =? SysState.EAGAIN); reflexivity. }
        pose proof (pf_rw_cells_join2 psegsS m2 p _ _ C26 C6) as CF2. rewrite firstn_skipn in CF2.
         
        assert (RG2 : gz_ranges gE').
        { pose proof HRG as R0. unfold gz_ranges, gz_bytes_ok in R0 |- *. rewrite Hin in R0.
          destruct R0 as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17
                          & R18 & R19 & R20 & R21 & (B1 & B2 & B3 & B4) & R23).
          assert (BW : Forall (fun c => 0 <= c < 256) W)
            by (unfold W; apply pf_write_at_bytes; [unfold ii1; apply pf_ii_bytes; exact B3 | exact HBY1]).
          unfold gE', gE, gin. destruct (e1 =? SysState.EAGAIN);
            cbn [gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start
                 gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out
                 gz_path gz_msg gz_in gz_out gz_set_in gz_set_again];
            repeat match goal with |- _ /\ _ => split end;
            first [assumption | (unfold gz_s32; clear; lia)]. }
         
        assert (BUF2 : buf_ok psegsS m2 L (gz_in gE') ia (fst (gz_in_live gE')) (snd (gz_in_live gE'))).
        { assert (LIVE2 : gz_in_live gE' = gz_in_live g)
            by (unfold gE', gE, gin; destruct (e1 =? SysState.EAGAIN); reflexivity).
          rewrite LIVE2. change (fst (gz_in_live g)) with lo'. change (snd (gz_in_live g)) with hi'.
          rewrite Q4. cbn [buf_ok].
          assert (LI2 : length W = length ii)
            by (unfold W; rewrite GzReadFacts.write_at_length; unfold ii1; apply GzReadFacts.gz_avail_ii_length).
          assert (LI1 : length ii1 = length ii) by (unfold ii1; apply GzReadFacts.gz_avail_ii_length).
          assert (LD0 : Z.of_nat (length D0) = gz_size g) by (rewrite HLD0; exact HLDD).
          rewrite LI2.
          split; [exists kin; split; [exact Hkin|]; split; [exact HA| exact Hn]|].
          split; [exact Hlh|]. split; [exact Hh|].
           
          assert (FN : zbytes (firstn (Z.to_nat (gz_avail_in g)) ii1)
                       = firstn (Z.to_nat (gz_avail_in g)) D0).
          { destruct (Z.eq_dec (gz_avail_in g) 0) as [N0|N0].
            - rewrite N0. reflexivity.
            - destruct (LV ltac:(clear - HAI N0; lia)) as (E1 & E2 & E3 & E4 & E5).
              assert (FS : firstn (Z.to_nat (gz_avail_in g)) ii1 = gz_slice ii lo' hi').
              { unfold ii1, GzReadFacts.gz_avail_ii. rewrite E1.
                replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
                unfold gz_slice. rewrite E2, E3. replace (q + gz_avail_in g - q) with (gz_avail_in g) by (clear; lia).
                destruct (Z.eqb_spec q 0) as [Q0|Q0].
                - rewrite Q0. reflexivity.
                - apply GzReadFacts.fwd_copy_firstn0. clear - E4 E5 Hlen HAI. lia. }
              rewrite FS. fold Sl. symmetry.
              apply pf_firstn_nth_error.
              + rewrite CW2, E2, E3. clear - E4. f_equal. lia.
              + rewrite HLD0. clear - HAI HLDD. lia.
              + intros j Hj. pose proof (HN0 (Z.of_nat j) ltac:(clear - Hj; lia)) as H0.
                rewrite Nat2Z.id in H0. exact H0. }
           
          pose proof (pf_cb_take psegsS m0 ia (length D0) (Z.to_nat (gz_avail_in g)) D0
                        ltac:(rewrite HLD0; clear - HLDD HAI; lia) (rw_cells_of_u8arr psegsS m0 ia D0 U80)) as P0.
          pose proof (rw_cells_transport psegsS _ m0 m1 _ _ P0 MU1 WM1
                        ltac:(unfold pf_W; cbn [cells_size csize Nat.add];
                              clear - L96 HINPf HTPf HSYFf ISY IER HAI HLD0 HLDD; repeat split; lia)) as P1a.
          pose proof (rw_cells_transport psegsS _ m1 m2 _ _ P1a MU2 WM2
                        ltac:(cbn [cells_size csize Nat.add];
                              clear - HIAf HAI HLD0 HLDD; repeat split; lia)) as P1.
          pose proof (rw_cells_transport psegsS _ m1 m2 _ _ ACC1 MU2 WM2
                        ltac:(cbn [cells_size csize Nat.add]; clear - HIAf HAI HLE1; repeat split; lia)) as P2.
          pose proof (rw_cells_transport psegsS _ m1 m2 _ _ FREE1 MU2 WM2
                        ltac:(cbn [cells_size csize Nat.add]; clear - HIAf HAI HLE1; repeat split; lia)) as P3.
          assert (J12 : rw_cells psegsS m2 ia ([CB (Z.to_nat (gz_avail_in g)) (firstn (Z.to_nat (gz_avail_in g)) D0)]
                                              ++ [CB (length bytes) (zbytes bytes)])).
          { apply pf_rw_cells_join2; [exact P1|]. cbn [cells_size csize]. rewrite Nat.add_0_r.
            rewrite Z2Nat.id by (clear - HAI; lia). exact P2. }
          assert (J123 : rw_cells psegsS m2 ia (([CB (Z.to_nat (gz_avail_in g)) (firstn (Z.to_nat (gz_avail_in g)) D0)]
                                              ++ [CB (length bytes) (zbytes bytes)])
                          ++ [CB (Z.to_nat (gz_size g - gz_avail_in g - Z.of_nat (length bytes)))
                                 (skipn (Z.to_nat (gz_avail_in g + Z.of_nat (length bytes))) D0)])).
          { apply pf_rw_cells_join2; [exact J12|]. cbn [app cells_size csize]. rewrite Nat.add_0_r.
            replace (ia + Z.of_nat (Z.to_nat (gz_avail_in g) + length bytes))
              with (ia + gz_avail_in g + Z.of_nat (length bytes)) by (clear - HAI; lia).
            exact P3. }
          set (Bl := firstn (Z.to_nat (gz_avail_in g)) D0 ++ zbytes bytes
                     ++ skipn (Z.to_nat (gz_avail_in g + Z.of_nat (length bytes))) D0).
          assert (LBl : length Bl = length ii).
          { unfold Bl. rewrite !length_app, length_firstn, length_skipn. unfold zbytes. rewrite length_map.
            clear - LD0 HAI HLE1 Hlen. lia. }
           
          assert (NF : forall (T : Type) (l : list T) (k i : nat), (i < k)%nat -> nth_error (firstn k l) i = nth_error l i).
          { clear. intros T l. induction l as [|h l IH]; intros [|k] [|i] Hik; cbn; try reflexivity; try lia.
            apply IH. lia. }
          assert (SK : forall (T : Type) (l : list T) (k i : nat), nth_error (skipn k l) i = nth_error l (k + i)).
          { clear. intros T l. induction l as [|h l IH]; intros [|k] i; cbn;
              [reflexivity | destruct i; reflexivity | reflexivity | apply IH]. }
          assert (APP1 : forall (T : Type) (l l' : list T) (i : nat), (i < length l)%nat ->
                         nth_error (l ++ l') i = nth_error l i) by (intros; apply nth_error_app1; assumption).
          assert (APP2 : forall (T : Type) (l l' : list T) (i : nat), (length l <= i)%nat ->
                         nth_error (l ++ l') i = nth_error l' (i - length l)) by (intros; apply nth_error_app2; assumption).
          assert (NN : forall (l : list Z) (i : nat), (i < length l)%nat -> nth_error l i = Some (nth i l 0))
            by (intros; apply nth_error_nth'; assumption).
          assert (BS : forall (T : Type) (l : list T) (a c : nat), firstn a l ++ firstn c (skipn a l) ++ skipn (a + c) l = l).
          { clear. intros T l. induction l as [|h l IH]; intros [|a] c; cbn;
              [destruct c; reflexivity | destruct c; reflexivity | apply firstn_skipn | f_equal; apply IH]. }
           
          assert (SLW : firstn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') Bl) = zbytes (gz_slice W lo' hi')).
          { destruct (Z.eq_dec (gz_avail_in g) 0) as [AV0|AV0].
            - assert (LE1 : lo' = 0) by (unfold lo', gz_in_live; rewrite AV0; destruct (gz_next_in g); reflexivity).
              assert (LE2 : hi' = 0) by (unfold hi', gz_in_live; rewrite AV0; destruct (gz_next_in g); reflexivity).
              rewrite LE1, LE2. reflexivity.
            - destruct (LV ltac:(clear - HAI AV0; lia)) as (E1 & E2 & E3 & E4 & E5).
              assert (WE : W = firstn (Z.to_nat (gz_avail_in g)) ii1 ++ bytes
                               ++ skipn (Z.to_nat (gz_avail_in g) + length bytes) ii1).
              { unfold W. apply GzReadFacts.write_at_eq. rewrite LI1. clear - HLE1 HAI Hlen. lia. }
              assert (II1 : forall x, (Z.to_nat (gz_avail_in g) <= x)%nat -> (x < length ii)%nat ->
                              nth_error ii1 x = nth_error ii x).
              { intros x Hx Hxl. unfold ii1, GzReadFacts.gz_avail_ii.
                replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact AV0).
                rewrite E1. cbv beta iota. destruct (q =? 0); [reflexivity|].
                rewrite (NN _ x) by (rewrite GzReadFacts.fwd_copy_length; exact Hxl).
                rewrite (NN ii x Hxl).
                rewrite GzReadFacts.fwd_copy_nth0 by (clear - E4 E5 Hlen HAI AV0; lia).
                destruct (Nat.ltb_spec x (Z.to_nat (gz_avail_in g))) as [Hlt|_]; [clear - Hx Hlt; lia | reflexivity]. }
              assert (LF0 : length (firstn (Z.to_nat (gz_avail_in g)) D0) = Z.to_nat (gz_avail_in g))
                by (rewrite length_firstn; clear - LD0 E5 HAI; lia).
              assert (LF1 : length (firstn (Z.to_nat (gz_avail_in g)) ii1) = Z.to_nat (gz_avail_in g))
                by (rewrite length_firstn, LI1; clear - Hlen E5 HAI; lia).
              assert (LZB : length (zbytes bytes) = length bytes) by (unfold zbytes; apply length_map).
              rewrite E2, E3. replace (q + gz_avail_in g - q) with (gz_avail_in g) by (clear; lia).
              apply pf_firstn_nth_error.
              + unfold zbytes, gz_slice. rewrite length_map, length_firstn, length_skipn, LI2.
                replace (q + gz_avail_in g - q) with (gz_avail_in g) by (clear; lia).
                clear - E4 E5 Hlen HAI. lia.
              + rewrite length_skipn, LBl. clear - E4 E5 Hlen HAI. lia.
              + intros j Hj. rewrite SK.
                unfold zbytes, gz_slice. rewrite nth_error_map.
                rewrite NF by (clear - Hj; lia). rewrite SK.
                remember (Z.to_nat q + j)%nat as x0 eqn:Ex0.
                assert (Hxl : (x0 < length ii)%nat) by (rewrite Ex0; clear - Hj E4 E5 Hlen HAI; lia).
                rewrite WE. unfold Bl.
                destruct (Nat.lt_ge_cases x0 (Z.to_nat (gz_avail_in g))) as [X1|X1].
                * rewrite (APP1 _ (firstn (Z.to_nat (gz_avail_in g)) D0)) by (rewrite LF0; exact X1).
                  rewrite (APP1 _ (firstn (Z.to_nat (gz_avail_in g)) ii1)) by (rewrite LF1; exact X1).
                  rewrite <- FN. unfold zbytes. apply nth_error_map.
                * rewrite (APP2 _ (firstn (Z.to_nat (gz_avail_in g)) D0)) by (rewrite LF0; exact X1).
                  rewrite (APP2 _ (firstn (Z.to_nat (gz_avail_in g)) ii1)) by (rewrite LF1; exact X1).
                  rewrite LF0, LF1.
                  destruct (Nat.lt_ge_cases x0 (Z.to_nat (gz_avail_in g) + length bytes)) as [X2|X2].
                  -- rewrite (APP1 _ (zbytes bytes)) by (rewrite LZB; clear - X1 X2; lia).
                     rewrite (APP1 _ bytes) by (clear - X1 X2; lia).
                     unfold zbytes. apply nth_error_map.
                  -- rewrite (APP2 _ (zbytes bytes)) by (rewrite LZB; clear - X1 X2; lia).
                     rewrite (APP2 _ bytes) by (clear - X1 X2; lia).
                     rewrite LZB, !SK.
                     replace (Z.to_nat (gz_avail_in g + Z.of_nat (length bytes))
                              + (x0 - Z.to_nat (gz_avail_in g) - length bytes))%nat with x0
                       by (clear - X1 X2 HAI; lia).
                     replace (Z.to_nat (gz_avail_in g) + length bytes
                              + (x0 - Z.to_nat (gz_avail_in g) - length bytes))%nat with x0
                       by (clear - X1 X2; lia).
                     rewrite (II1 x0 X1 Hxl).
                     pose proof (HN1 (Z.of_nat x0) ltac:(clear - X1 HAI; lia)) as H1. rewrite Nat2Z.id in H1.
                     rewrite H1.
                     pose proof (HNTH (Z.of_nat j) ltac:(clear - Hj HAI; lia)) as H2.
                     replace (Z.to_nat (q + Z.of_nat j)) with x0 in H2 by (rewrite Ex0; clear - E4; lia).
                     rewrite Nat2Z.id in H2. rewrite H2.
                     unfold Sl. rewrite E2, E3. unfold zbytes, gz_slice. rewrite nth_error_map.
                     rewrite NF by (clear - Hj; lia). rewrite SK. rewrite Ex0. reflexivity. }
          exists (firstn (Z.to_nat lo') Bl), (skipn (Z.to_nat hi') Bl).
          apply (pf_rw_cells_rebytes psegsS m2 ia _ _ J123).
          - cbn [cells_wf cell_wf]. unfold zbytes at 1, gz_slice.
            rewrite !length_map, !length_firstn, !length_skipn, LBl, LI2.
            clear - Hlh Hh. repeat split; lia.
          - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
            rewrite <- SLW.
            replace (Z.to_nat hi') with (Z.to_nat lo' + Z.to_nat (hi' - lo'))%nat by (clear - Hlh; lia).
            rewrite BS. reflexivity. }
        exact (pf_rep_refill m m2 L p g gE' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1' zr2' bi ii W
                 Hself HL1 HL2 L12 L76 (conj Hpb (conj Hpc (conj Hmsg (conj Hbuf Hstrm)))) Hbf Hmd Hap Hin
                 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 RG2
                 (Frame.wmono_trans psegsS m m1 m2 (Frame.wmono_trans psegsS m m0 m1 WM0 WM1) WM2) AGR2 CF2 BUF2). }
      pose proof ROC as (RA0 & RAE & RBY & RBR & RLEN & RRO & slack & RSL & RSLB).
      assert (UM : bv_unsigned (wz M) = M) by (unfold M; rewrite Z_to_bv_bv_unsigned; reflexivity).
      eapply (GZE_D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 st d1 LB LBL p gE'
                ZIface.Z_ERRNO msg lo B).
      + exact Ha0.
      + vm_compute. reflexivity.
      + unfold gz_s32, ZIface.Z_ERRNO. clear. lia.
      + unfold msg. rewrite UM.
        eapply GzMsgRoKitP.gz_msg_some_ok;
          [ exact RA0 | exact RAE | exact RBY | exact RBR | exact RLEN | exact RRO | exact RSL | exact RSLB | exact I | ].
        eapply GzMsgRoKitP.gz_error_x_not_ro; [exact RNR | exact MI2 | exact REP2 | exact HIN2 | exact HR2].
      + unfold gE', gE, gin. destruct (e1 =? SysState.EAGAIN); exact HPATH.
      + exact REP2.
      + exact HIN2.
      + exact CPRE_E.
    -  
      intros aX3 gX3 RUNE d0 s12 ms1 HPD.
      rewrite GS1, RE' in RUNE. injection RUNE as <- <-.
      set (gF := gz_set_in (Some (bi, W)) g2) in *.
      unfold GzOpenS.gz_error_postD, GzOpenS.gz_error_postC, GzOpenS.gz_error_post in HPD.
      cbv beta iota in HPD.
      destruct HPD as (F' & fc' & HF' & ((t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e
                       & t5e & t6e & mE & LBLE & EMS & CPE & BKE & LKE & REPE & HEAPE) & LKP)).
      subst ms1.
      assert (RPG : ret_pc (wz GzAvailSegGP.PC_GAV_GZERR_RET) = wz GzAvailSegGP.PC_GAV_GZERR_RET)
        by (apply bv_eq; vm_compute; reflexivity).
      rewrite RPG.
      pose proof CPE as CPE0. unfold GzOpenS.cpost, GzCallP.gz_call_post, GzCallP.gz_dpost in CPE0.
      destruct CPE0 as ((MIE & STKE & AUXE & RHE & LRE & RPEE & SCE & ECE & SCHE & BLE) & XPE & NDE & IDSE).
      assert (SPC : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
        by (apply wa_unsigned; clear - HSPR L96 HATOP HAR; lia).
      rewrite SPC in STKE.
       
      assert (MSGB : forall bm, gz_msg_freed gE' = Some bm -> In bm (gz_owned g) /\ exists s0, gz_msg g = GzMsg bm s0).
      { intros bm HBm. unfold gz_msg_freed in HBm. rewrite Q7 in HBm.
        destruct (gz_msg g) as [|bm0 sm0] eqn:EMg; cbv iota in HBm; [discriminate HBm|].
        match type of HBm with context [if ?c then _ else _] => destruct c end; cbv iota in HBm; [discriminate HBm|].
        injection HBm as EB. subst bm0. split; [exact (in_owned_msg g bm sm0 EMg) | exists sm0; reflexivity]. }
       
      assert (NDL : List.NoDup (gz_blks g)).
      { pose proof HNDb as N0. clear - N0. induction N0 as [|x l HX HN IH]; constructor; [| exact IH].
        intros HI. apply HX.
        first [ exact HI
              | clear - HI; induction l as [|y l IHl]; [destruct HI|];
                destruct HI as [HI|HI]; [subst y; constructor | constructor 2; exact (IHl HI)] ]. }
       
      assert (XEF : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p gE' a -> GzStateP.gzfp L p g a).
      { intros a GX. destruct GX as [GX | [GX | (bm & HBm & bq & kq & Hbq & Hkq & Haq)]].
        - left. clear - GX; lia.
        - left. clear - GX; lia.
        - destruct Hbq as [Ebq | []]. subst bq.
          destruct (MSGB bm HBm) as (HOm & _).
          right. exists bm, kq. split; [change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HOm|].
          split; [| split; [exact Hkq | exact Haq]].
          intros Es. pose proof NDL as N0. change (gz_blks g) with (gz_self g :: gz_owned g) in N0.
          apply NoDup_cons_iff in N0. apply (proj1 N0). rewrite <- Es. exact HOm. }
       
      assert (ABV : forall a, lo <= a ->
                ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p gE' a
                /\ ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a).
      { intros a Ha. split.
        - intros GX. destruct (XSUB a (XEF a GX)) as (k4 & K4IN & Ha4).
          pose proof (GZ_RHEAP_BELOW _ _ _ k4 HR K4IN) as (_ & _ & K42). clear - Ha Ha4 K42 HATOP; lia.
        - intros GXS. unfold GzCallP.gz_xsys in GXS. destruct GXS as [G1 | [G1 | G1]].
          + assert (AT : a < ATOP) by (apply GZ_TSYS_BELOW; left; exact G1). clear - Ha AT HATOP; lia.
          + assert (AT : a < ATOP) by (apply GZ_TSYS_BELOW; right; exact G1). clear - Ha AT HATOP; lia.
          + pose proof (GZ_SCHED_BELOW _ G1) as AT. clear - Ha AT HATOP; lia. }
       
      assert (RBK : forall Pq : Z -> Prop,
                (forall a, Pq a -> rclientS (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) a
                   /\ ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p gE' a
                   /\ ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a) ->
                DrvAgree.magree psegsS Pq m2 mE).
      { intros Pq HPq a Ha Hpa. destruct (HPq a Hpa) as (CL & NX & NS).
        apply (GZ_RPRES_CLIENT (LB ++ LBL) _ _ m2 mE a RPEE Ha CL). intros [Hx | Hx]; [exact (NX Hx) | exact (NS Hx)]. }
      assert (KEEPB : forall a, GzCallP.gz_in_blks (LB ++ LBL) a ->
                        ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p gE' a -> mE (wa a) = m2 (wa a)).
      { intros a HIB NX.
        assert (A64 : 0 <= a < 2 ^ 64).
        { destruct HIB as (k & Hk & Ha). pose proof (GZ_RHEAP_BELOW _ _ _ k HR Hk) as (K0 & _ & K2).
          clear - Ha K0 K2 HAR; lia. }
        apply (proj1 (GZ_RPRES_CLIENT (LB ++ LBL) _ _ m2 mE a RPEE A64 (GZ_RCLIENT_BLK _ _ _ HIB)
                        ltac:(intros [Hx | Hx]; [exact (NX Hx) | exact (GZ_HEAP_APART_XSYS _ _ _ a HR HIB Hx)]))). }
       
      assert (MF : DrvAgree.magree psegsS (fun a => bv_unsigned sp + -48 <= a < bv_unsigned sp) m2 mE).
      { apply RBK. intros a Ha. cbv beta in Ha. rewrite SPC. split; [apply GZ_RCLIENT_ABOVE; clear - Ha; lia|].
        apply ABV. clear - Ha L96; lia. }
      assert (FRE : rw_cells psegsS mE (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (DrvAgree.rw_cells_magree psegsS _ m2 mE _ _ MF FR2). cbn [cells_size csize Nat.add].
        intros a Ha. cbv beta. clear - Ha; lia. }
      eapply evt_mono.
      { eapply GzAvailSegGP.gavg_err_ret; first [exact FRE | exact STKE | exact L64 | exact S63 | exact MIE | exact ALO]. }
      intros ms' (w0 & w1 & w2 & e2' & e3' & e4' & e5' & e6' & e7' & e8' & w3 & w4 & w5 & w6 & Ems' & STKF).
      subst ms'. subst QP. cbv beta iota.
      exists w0, w1, w2, e2', e3', e4', e5', e6', e7', e8', w3, w4, w5, w6, F', fc', mE, LBLE.
      split; [reflexivity|].
       
      split.
      { pose proof CP1 as CP1'. unfold GzCallP.gz_call_post, GzCallP.gz_dpost in CP1'.
        destruct CP1' as ((_ & _ & _ & _ & _ & RP1 & _) & _).
        unfold GzCallP.gz_call_post, GzCallP.gz_dpost.
        split; [| exact (conj XPE (conj NDE IDSE))].
        split; [exact MIE|]. split; [exact STKF|]. split; [exact AUXE|]. split; [exact RHE|]. split; [exact LRE|].
        split.
        { apply (GZ_RPRES_TRANS (LB ++ LBL) (bv_unsigned sp) _ m m2 mE).
          - apply (GZ_RPRES_WEAKEN _ _ _ _ _ _ m m2 RP1); [apply Z.le_refl | intros b0 H0; exact H0 |].
            intros a [GX | GS]; [left; left; exact GX | right; exact GS].
          - apply (GZ_RPRES_WEAKEN (LB ++ LBL) (LB ++ LBL) _ (bv_unsigned sp) _ _ m2 mE RPEE);
              [rewrite SPC; clear; lia | intros b0 H0; exact H0 |].
            intros a [GX | GS]; [left; left; exact (XEF a GX) | right; exact GS]. }
        split; [exact SCE|]. split; [exact ECE|]. split; [exact SCHE|].
        intros k0 K0IN. destruct (BLE k0 K0IN) as [I2 | AX]; [left; exact I2|].
        right. intros a Ha. left. exact (XEF a (AX a Ha)). }
      split; [exact LKE|].
      split.
      { pose proof HEAPE as (H1 & H2 & H3). split; [exact H1|]. split; [| exact H3].
        intros b0 Hb0. destruct (H2 b0 Hb0) as (k0 & Hk0 & Ik0).
        exists k0. split; [exact Hk0 | apply in_or_app; right; exact Ik0]. }
      split; [exact I|].
       
      destruct (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ RE) as [alloc EG2].
      assert (FQ : gz_self gF = gz_self g /\ gz_path_blk gF = gz_path_blk g /\ gz_in gF = Some (bi, W)
                   /\ gz_out gF = gz_out g /\ gz_strm gF = gz_strm g /\ gz_how gF = gz_how g).
      { unfold gF. rewrite EG2. unfold gz_error_m, gz_set_errmsg, msg, gE, gin.
        destruct alloc; destruct (e1 =? SysState.EAGAIN); repeat split; reflexivity. }
      destruct FQ as (FQ1 & FQ2 & FQ3 & FQ4 & FQ5 & FQ6).
      split.
      { unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbn [snd].
        split; [split|].
        - exact REPE.
        - exact (proj2 (GzReadFacts.gz_avail_m_rhinv StrError.strerror_m ZHooksD.G0 g (ZHooksS.gs0 d) (-1) gF gh2 Hrh Hsz
                          RUNA)).
        - unfold GzReadRun.gz_wq, GzReadRun.gz_ui in *. rewrite FQ5.
          split; [exact Hwq|]. split; [exact Hui|]. intros Hc. exfalso. apply Hnc. rewrite <- FQ6. exact Hc. }
      split.
      {  
        intros b0 Hb0g Hb0F. cbn [snd] in Hb0F.
        pose proof Hheap as (HNa & HNb & HNc).
        destruct (HNb b0 Hb0g) as (k0 & Hk0 & Ik0).
        pose proof (GZ_BMAP_LOOKUP _ _ _ _ HL Hk0) as ELd.
        assert (NMF : gz_msg_freed gE' <> Some b0).
        { intros EFR. destruct (MSGB b0 EFR) as (HOm & sm0 & EMg).
           
          assert (LKIN : forall (bl : list (N * (bptr * Z))) x e, ZHooksD.blk_lookup x bl = Some e -> In (x, e) bl).
          { clear. intros bl x e. induction bl as [|[y ey] bl IH]; cbn; [discriminate|].
            destruct (N.eqb_spec y x) as [Exy|Nxy];
              [intros H; injection H as <-; left; rewrite Exy; reflexivity | intros H; right; exact (IH H)]. }
          pose proof HIDS as (HIDS1 & _).
          pose proof (proj1 (Forall_forall _ _) HIDS1 _ (LKIN _ _ _ ELd)) as FRS. cbn [fst] in FRS.
           
          assert (TA : forall req garb gh0 r gh0', ZHooksS.tramp_alloc req garb gh0 = Prog.MRet (Some r, gh0') ->
                         fst r = Z.to_N (ZHooksS.gs_tick gh0)).
          { clear. intros req garb gh0 r gh0'. unfold ZHooksS.tramp_alloc. cbv zeta.
            match goal with |- context [if ?c then _ else _] => destruct c end;
              intros H; [discriminate H | injection H; intros; subst; reflexivity]. }
           
          assert (MSG2 : gz_msg g2 = GzNoMsg \/ exists s', gz_msg g2 = GzMsg (Z.to_N (ZHooksS.gs_tick gh1)) s').
          {  
            assert (MSGG : forall (gg : gzst) (s : list Z) (gh0 : ZHooksS.zgS) (g' : gzst) (gh' : ZHooksS.zgS),
                      GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) gg ZIface.Z_ERRNO (Some s) gh0
                      = Prog.MRet (g', gh') ->
                      gz_msg g' = GzNoMsg \/ exists s', gz_msg g' = GzMsg (Z.to_N (ZHooksS.gs_tick gh0)) s').
            { clear - TA. intros gg s gh0 g' gh'. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h.
              destruct (gz_msg_freed gg) as [bf|]; unfold ZIface.sbind, ZIface.sret;
                cbn -[gz_error_m gz_msg_size ZHooksS.tramp_alloc].
              all: match goal with |- context [ZHooksS.tramp_alloc ?a ?b ?c] =>
                     destruct (ZHooksS.tramp_alloc a b c) as [[r gs']|bs k|c0|k] eqn:TAE end;
                   intros H; cbn [Prog.mbind] in H; try discriminate H.
              all: injection H as E1 E2; subst g'.
              all: destruct r as [[bn bz]|]; cbn [option_map fst].
              all: first [ left; reflexivity
                         | right; pose proof (TA _ _ _ _ _ TAE) as TB; cbn [fst ZHooksS.gs_tick ZHooksS.gs_with] in TB;
                           subst bn; eexists; reflexivity ]. }
            exact (MSGG gE _ gh1 g2 gh2 RE). }
          assert (EBG : gz_blks g = ([gz_self g; gz_path_blk g] ++ [bi]
                                     ++ match gz_out g with Some (b, _) => [b] | None => [] end)
                                    ++ b0 :: gz_strm_blks (gz_strm g)).
          { unfold gz_blks. rewrite Hin, EMg. rewrite <- !app_assoc. reflexivity. }
          assert (EBF : gz_blks gF = ([gz_self g; gz_path_blk g] ++ [bi]
                                      ++ match gz_out g with Some (b, _) => [b] | None => [] end)
                                     ++ (match gz_msg g2 with GzMsg b _ => [b] | GzNoMsg => [] end)
                                     ++ gz_strm_blks (gz_strm g)).
          { unfold gz_blks. rewrite FQ1, FQ2, FQ3, FQ4, FQ5. rewrite <- !app_assoc. reflexivity. }
          rewrite EBF in Hb0F. pose proof NDL as N0. rewrite EBG in N0.
          apply NoDup_remove_2 in N0.
          apply in_app_or in Hb0F. destruct Hb0F as [Hb0F | Hb0F].
          { apply N0. apply in_or_app. left. exact Hb0F. }
          apply in_app_or in Hb0F. destruct Hb0F as [Hb0F | Hb0F].
          2: { apply N0. apply in_or_app. right. exact Hb0F. }
          destruct MSG2 as [M0 | (s' & M1)]; [rewrite M0 in Hb0F; destruct Hb0F|].
          rewrite M1 in Hb0F. destruct Hb0F as [Eb | []].
          rewrite <- Eb in FRS. change (ZHooksS.gs_tick gh1) with (DState.d_alloc_n d) in FRS.
          destruct (Z_lt_le_dec (DState.d_alloc_n d) 0) as [Hn0|Hn0].
          - pose proof (N2Z.is_nonneg (Z.to_N (DState.d_alloc_n d))) as NN0. clear - FRS Hn0 NN0. lia.
          - rewrite Z2N.id in FRS by exact Hn0. clear - FRS. lia. }
        pose proof (LKP b0 _ ELd NMF) as ELd0. cbn [snd] in ELd0.
        pose proof (LKE b0 _ k0 ELd ELd0 Hk0) as K2IN.
        pose proof (GZ_RHEAP_NODUP _ _ _ RHE) as ND2. rewrite map_app in ND2. apply NoDup_app_remove_l in ND2.
        transitivity (Some k0); [| symmetry; exact Hk0].
        exact (GZ_BMAP_KEEP (DState.d_blocks d) LBL (DState.d_blocks d0) LBLE b0 k0 HL LRE ND2 Hk0
                 (eq_trans ELd0 (eq_sym ELd)) K2IN). }
      split.
      *  
        intros a Ha.
        assert (HIB : GzCallP.gz_in_blks (LB ++ LBL) a) by (exists kp; split; [exact HinP | clear - Ha HAp Hnp; lia]).
        assert (NXE : ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p gE' a).
        { intros GX. destruct GX as [GX | [GX | (bm & HBm & bq & kq & Hbq & Hkq & Haq)]];
            [clear - GX Ha; lia | clear - GX Ha; lia |].
          destruct Hbq as [Ebq | []]. subst bq.
          destruct (MSGB bm HBm) as (HOm & _).
          change (L bm = Some kq) in Hkq.
          pose proof (Hap bm kq HOm Hkq) as AKm. clear - AKm Haq Ha; lia. }
        rewrite (KEEPB a HIB NXE).
        assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - Ha ALO2 L96 S63 KP0 HAp; lia).
        rewrite (MU2 (wa a)) by (rewrite Hwa; clear - Ha; repeat split; lia).
        rewrite (MU1 (wa a)) by (rewrite Hwa; unfold pf_W; clear - Ha L96 ALO2 PSY PER HIAf HAI;
                                   repeat split; lia).
        apply MU0. rewrite Hwa. clear - Ha L96 ALO2 HIAf PER. repeat split; lia.
      *  
        intros bo8 oo8 k8 Ho8 Hk8 a Ha.
        pose proof (pf_out_owned g bo8 oo8 Ho8) as HOo.
        pose proof (Hap bo8 k8 HOo Hk8) as AKo.
        assert (HbB8 : In bo8 (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HOo).
        destruct (HIN bo8 HbB8) as (k8' & Hk8' & IN8). rewrite Hk8 in Hk8'. injection Hk8' as <-.
        assert (HIB : GzCallP.gz_in_blks (LB ++ LBL) a) by (exists k8; split; [exact IN8 | exact Ha]).
        assert (NXE : ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p gE' a).
        { intros GX. destruct GX as [GX | [GX | (bm & HBm & bq & kq & Hbq & Hkq & Haq)]];
            [clear - GX Ha AKo; lia | clear - GX Ha AKo; lia |].
          destruct Hbq as [Ebq | []]. subst bq.
          destruct (MSGB bm HBm) as (HOm & sm0 & EMg).
          assert (Nbo : bm <> bo8).
          { intros Eb. subst bm. pose proof NDL as N0. unfold gz_blks in N0. rewrite Hin, Ho8, EMg in N0.
            cbn [app] in N0.
            apply NoDup_cons_iff in N0 as [_ N0]. apply NoDup_cons_iff in N0 as [_ N0].
            apply NoDup_cons_iff in N0 as [_ N0]. apply NoDup_cons_iff in N0 as [N1 _].
            apply N1. left. reflexivity. }
          assert (HbBm : In bm (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HOm).
          destruct (HIN bm HbBm) as (km & Hkm & INm).
          change (L bm = Some kq) in Hkq. rewrite Hkm in Hkq. injection Hkq as <-.
          destruct (GZ_RHEAP_DISJ _ _ _ km k8 HR INm IN8 (fun Eid => Nbo (HIDu bm bo8 km k8 HbBm HbB8 Hkm Hk8 Eid)))
            as [Dq|Dq]; clear - Dq Ha Haq; lia. }
        rewrite (KEEPB a HIB NXE).
        apply AGR2.
        + right. exists bo8, k8. split; [exact (pf_out_owned (gz_set_in None g) bo8 oo8 Ho8)|].
          split; [exact Hk8 | exact Ha].
        + unfold gz_state_w. clear - AKo Ha. lia.
  Qed.


  Theorem gz_avail_walkP :
    @GzReadPW2C.gz_avail_stmtPW2 rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_avail GZAVAIL_D.
  Proof.
    intros p g a1 a2.
    unfold GzReadPW2.rdo_contractBKDH.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B (Ha0 & Ha1 & Ha2) Hpre Hrep Hheap (Hrh & Hsz & Hwq & Hui & Hnc) _ _ HW1 HW2.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (HMODE & HHOW & HSZC & HHV & HHN & HAI & HNI & HSK & HAG & HEOF & HPAST & HGZ & HSI & HWANT & HSZM &
                      HS0 & HCAR & HERR & HPATH).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & HC & HL1 & HL2 & HL3 & HL4 & HRG & Hrest & Hbf & Hmd & Hap).
    assert (HPB : p + 248 <= ATOP).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (_ & _ & HBk). clear - Ha Hsz' HBk. lia. }
    assert (HP0 : 0 <= p).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (HA0 & _ & _). clear - Ha HA0. lia. }
    pose proof (@ATOP_range rc) as HAR. unfold ATOP_MIN, ATOP_MAX in HAR.
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    assert (EA0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    assert (E32 : - 2 ^ 31 <= gz_err g < 2 ^ 31).
    { cbn [In] in HERR.
      unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR,
             ZIface.Z_MEM_ERROR in HERR.
      clear - HERR. lia. }
    assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite HMODE; apply Z.eqb_refl).
     
    assert (ALO : p + RehostTac.GZ_STATE_SIZE <= lo) by (unfold RehostTac.GZ_STATE_SIZE; clear - HPB HATOP; lia).
    assert (L64 : lo <= bv_unsigned sp - 64) by (clear - HLOD HD64; lia).
    assert (S63 : bv_unsigned sp < 2 ^ 63) by (clear - HSPB HB47; lia).
    assert (EF32 : - 2 ^ 31 <= gz_eof g < 2 ^ 31) by (clear - HEOF; lia).
    pose proof (pf_head_of_cells psegsS m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HL1 HL2 HC)
      as HH.
    rewrite RD in HH. cbn [pick negb] in HH.
    match goal with |- implM _ _ _ ?Q _ => set (QP := Q) end.
     
    assert (SHORT : forall (hd : list cell) (rv : Z) (ms' : machine_state),
      GzAvailSegP.gav_ret p lo hd rv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m ms' ->
      QP ((rv, g), d) st ms').
    { intros hd rv ms' (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' & Ems & MU & WM
                        & MI' & ST' & _).
      subst ms'. subst QP. cbv beta iota.
      exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', F, fc, m', LBL.
      split; [reflexivity|].
      split.
      { exact (@GzDpostSeqP.gz_call_post_frame rc psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                 rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                 GZ_SCHED_BELOW GZAVAIL_D GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra sp tp fc lo B
                 (bv_unsigned sp - 48) m' _ Hpre ltac:(clear - HD64; lia) MU WM MI' ST'). }
      split; [intros x e k _ _ Hk; exact (BMAP_IN _ _ _ _ Hk)|].
      split; [exact Hheap|].
      split; [exact I|].
      split; [| split; [intros b0 _ _; reflexivity|]].
      2: {  
        split.
        - intros a Ha.
          apply (pf_keep_below m m' (bv_unsigned sp - 48) (bv_unsigned sp) a);
            [clear - HATOP L64; lia | clear - HSPR; lia | exact MU | clear - Ha HPB HP0; lia].
        - intros bo oo k Ho Hk a Ha.
          pose proof Hheap as (_ & HIN2 & _).
          assert (HbB2 : In bo (gz_blks g))
            by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (pf_out_owned g bo oo Ho)).
          destruct (HIN2 bo HbB2) as (k2 & Hk2 & Hin2). rewrite Hk in Hk2. injection Hk2 as <-.
          pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin2) as (HKo0 & _ & HKo2).
          apply (pf_keep_below m m' (bv_unsigned sp - 48) (bv_unsigned sp) a);
            [clear - HATOP L64; lia | clear - HSPR; lia | exact MU | clear - Ha HKo0 HKo2; lia]. }
      unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbn [snd].
      split; [split; [| exact Hrh] |].
      - exact (pf_rep_munch m m' L p g st (LB ++ LBL) (bv_unsigned sp - 48) (bv_unsigned sp)
                 ltac:(clear - HATOP L64; lia) ltac:(clear - HSPR; lia) HR
                 Hheap Hrep MU WM).
      - split; [exact Hwq|]. split; [exact Hui|]. intros E; exfalso; exact (Hnc E). }
    assert (EKD : (gz_err g = 0 \/ gz_err g = -5) \/ (gz_err g <> 0 /\ gz_err g <> -5)) by (clear; lia).
    destruct EKD as [EOK | (EK0 & EK5)].
    2: {  
      apply (pf_implM_ret _ _ ((-1), g) d st QP _
               (GzReadFacts.gz_avail_m_err StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g
                  (ZHooksS.gs0 d) EK0 EK5)).
      eapply evt_mono.
      { eapply (GzAvailSegP.gav_fatal p lo);
          [ exact ALO | exact HSTK | exact L64 | exact S63 | exact HH | exact EK0 | exact EK5 | exact E32
          | exact HMI ]. }
      intros ms' HQ. exact (SHORT _ (-1) ms' HQ). }
    destruct (Z.eq_dec (gz_eof g) 0) as [EF0|EF0].
    2: {  
      apply (pf_implM_ret _ _ (0, g) d st QP _
               (GzReadFacts.gz_avail_m_eof StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g
                  (ZHooksS.gs0 d) EOK EF0)).
      eapply evt_mono.
      { eapply (GzAvailSegP.gav_eof p lo);
          [ exact ALO | exact HSTK | exact L64 | exact S63 | exact HH | exact EOK | exact EF0 | exact EF32
          | exact HMI ]. }
      intros ms' HQ. exact (SHORT _ 0 ms' HQ). }
     
    destruct HSZC as [(HS00 & _ & _) | (_ & bi & ii & bo & oo & Hin & Hlen & Hout & Hlo)]; [clear - HS00 Hsz; lia|].
    destruct (GzReadFacts.gz_avail_m_load StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g bi ii
                (ZHooksS.gs0 d) EOK EF0 Hin) as (kk & EM & EK).
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hstrm).
    assert (BU : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; clear - Hsz; lia).
    destruct (Hbuf BU) as [Hi Ho].
    pose proof Hi as Hi0. unfold buf_ok in Hi0. rewrite Hin in Hi0.
    destruct Hi0 as ((kin & Hkin & HA & Hn) & Hlh & Hh & j1 & j2 & Ci).
    pose proof (in_owned_in g bi ii Hin) as HOwn.
    assert (HBi : In bi (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HOwn).
    pose proof Hheap as Hheap0. destruct Hheap0 as (HNDb & HIN & HIDu).
    destruct (HIN bi HBi) as (kin' & Hkin' & HinL). rewrite Hkin in Hkin'. injection Hkin' as <-.
    pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m kin HR HinL) as (HK0 & HK1 & HK2).
    pose proof (GZ_RHEAP_POS st (LB ++ LBL) m kin HR HinL) as HKP.
    pose proof (Hap bi kin HOwn Hkin) as APk.
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (kp & Hkp & HinP).
    pose proof Hself as Hself0. destruct Hself0 as (kp' & Hkp' & HAp & Hnp). rewrite Hkp in Hkp'. injection Hkp' as <-.
    subst tp.
    destruct HERRP as (HERE & HEAP1 & HEAP2).
     
    assert (SZP : 0 < blk_size kp) by (clear - Hnp; lia).
    assert (SZI : 0 < blk_size kin) by (clear - Hn Hlen Hsz; lia).
    assert (PTSE : TrampSysStmt.PLAN_TAB AddrPS.d_fabsent < TrampSysStmt.SYS_END AddrPS.d_fabsent)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; clear; lia).
    assert (EA4 : errno_addr (Z_to_bv 64 RATPS) < errno_addr (Z_to_bv 64 RATPS) + 4) by (clear; lia).
    assert (PSY : p + 248 <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent \/ TrampSysStmt.SYS_END AddrPS.d_fabsent <= p).
    { destruct (pf_blk_apart_xsys st (LB ++ LBL) m kp (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent)
                  (TrampSysStmt.SYS_END AddrPS.d_fabsent) HR HinP SZP PTSE (fun a Ha => or_introl Ha)) as [H|H];
        clear - H HAp Hnp; lia. }
    assert (ISY : ia + gz_size g <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent
                  \/ TrampSysStmt.SYS_END AddrPS.d_fabsent <= ia).
    { destruct (pf_blk_apart_xsys st (LB ++ LBL) m kin (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent)
                  (TrampSysStmt.SYS_END AddrPS.d_fabsent) HR HinL SZI PTSE (fun a Ha => or_introl Ha)) as [H|H];
        clear - H HA Hn Hlen; lia. }
    assert (PER : p + 248 <= errno_addr (Z_to_bv 64 RATPS) \/ errno_addr (Z_to_bv 64 RATPS) + 4 <= p).
    { destruct (pf_blk_apart_xsys st (LB ++ LBL) m kp (errno_addr (Z_to_bv 64 RATPS)) (errno_addr (Z_to_bv 64 RATPS) + 4)
                  HR HinP SZP EA4 (fun a Ha => or_intror (or_introl Ha))) as [H|H]; clear - H HAp Hnp; lia. }
    assert (IER : ia + gz_size g <= errno_addr (Z_to_bv 64 RATPS) \/ errno_addr (Z_to_bv 64 RATPS) + 4 <= ia).
    { destruct (pf_blk_apart_xsys st (LB ++ LBL) m kin (errno_addr (Z_to_bv 64 RATPS))
                  (errno_addr (Z_to_bv 64 RATPS) + 4) HR HinL SZI EA4
                  (fun a Ha => or_intror (or_introl Ha))) as [H|H]; clear - H HA Hn Hlen; lia. }
    assert (TLS : bv_unsigned (Z_to_bv 64 RATPS) + -160 <= lo)
      by (unfold GzCallP.GZ_TLS_BELOW in GZ_TLS_BELOW; clear - GZ_TLS_BELOW HATOP; lia).
    assert (L96 : lo <= bv_unsigned sp - 96) by (clear - HLOD HD64; lia).
    assert (HFD32 : - 2 ^ 31 <= gz_fd g < 2 ^ 31) by (destruct HRG as (_ & _ & _ & H4 & _); unfold gz_s32 in H4; exact H4).
    assert (HSZ30 : 0 < gz_size g < 2 ^ 30) by (clear - Hsz HSZM; lia).
     
    destruct (pf_rw_cells_firstn psegsS m p _ 26 HC) as [_ HT0].
    unfold gz_cells in HT0. cbn [firstn skipn] in HT0.
    change (p + Z.of_nat (cells_size _)) with (p + 136) in HT0.
    assert (L1z : length (firstn 4 zr1) = 4%nat) by (rewrite length_firstn; clear - HL3; lia).
    assert (L2z : length (skipn 4 zr1) = 8%nat) by (rewrite length_skipn; clear - HL3; lia).
    assert (L3z : length (firstn 4 zr2) = 4%nat) by (rewrite length_firstn; clear - HL4; lia).
    assert (L4z : length (firstn 8 (skipn 4 zr2)) = 8%nat) by (rewrite length_firstn, length_skipn; clear - HL4; lia).
    assert (L5z : length (skipn 12 zr2) = 64%nat) by (rewrite length_skipn; clear - HL4; lia).
    rewrite <- (firstn_skipn 4 zr1) in HT0. rewrite (pf_split3 zr2) in HT0.
    destruct (pf_zs_of_cells psegsS m (p + 136) _ _ _ _ _ _ _ _ _ L1z L2z L3z L4z L5z HT0) as [ZSm R64].
    rewrite EF0 in HH.
     
    set (lo' := fst (gz_in_live g)) in *. set (hi' := snd (gz_in_live g)) in *.
    pose proof Ci as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as (CW1 & CW2 & CW3 & _).
    set (Sl := zbytes (gz_slice ii lo' hi')) in *.
    assert (CIN : rw_cells psegsS m ia [CB (length ii) (j1 ++ Sl ++ j2)]).
    { apply (pf_rw_cells_rebytes psegsS m ia _ _ Ci).
      - cbn [cells_wf cell_wf]. rewrite !length_app. split; [clear - CW1 CW2 CW3 Hlh Hh; lia | exact I].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity. }
    pose proof (u8arr_of_rw_cells psegsS m ia _ _ CIN) as U8.
    set (q := match gz_next_in g with GpBuf q0 => q0 | GpAt _ => 0 end).
    assert (LV : 0 < gz_avail_in g -> gz_next_in g = GpBuf q /\ lo' = q /\ hi' = q + gz_avail_in g /\ 0 <= q
                                      /\ q + gz_avail_in g <= gz_size g).
    { intros Hp. destruct (HNI Hp) as (q0 & E1 & E2 & E3). unfold q, lo', hi', gz_in_live. rewrite E1.
      replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hp; lia). cbv beta iota.
      repeat split; first [reflexivity | clear - E2 E3; lia]. }
    assert (HOFF : 0 < gz_avail_in g ->
                   (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) = ia + q /\ 0 <= q
                   /\ q + gz_avail_in g <= gz_size g).
    { intros Hp. destruct (LV Hp) as (E1 & _ & _ & E4 & E5).
      replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hp; lia). rewrite E1.
      cbn [gz_ptr_val]. repeat split; first [reflexivity | clear - E4 E5; lia]. }
    assert (HNTH : forall j, 0 <= j < gz_avail_in g ->
                   nth_error (j1 ++ Sl ++ j2) (Z.to_nat (q + j)) = nth_error Sl (Z.to_nat j)).
    { intros j Hj. destruct (LV ltac:(clear - Hj; lia)) as (_ & E2 & E3 & E4 & E5).
      rewrite nth_error_app2 by (clear - CW1 E2 E4 Hj; lia).
      replace (Z.to_nat (q + j) - length j1)%nat with (Z.to_nat j) by (clear - CW1 E2 E4 Hj; lia).
      apply nth_error_app1. clear - CW2 E2 E3 E4 Hj. lia. }
     
    destruct (GzLoadKitP.load_run (Datatypes.S (Z.to_nat (gz_size g - gz_avail_in g))) (gz_fd g)
                (gz_size g - gz_avail_in g) [] (DslZlibS.zt_sys (DState.d_t d)) 0) as [[[r bytes] sy1] e1] eqn:ELR.
     
    assert (ALO2 : p + 248 <= lo) by (clear - HPB HATOP; lia).
    assert (HLDD : Z.of_nat (length (j1 ++ Sl ++ j2)) = gz_size g)
      by (rewrite !length_app; clear - CW1 CW2 CW3 Hlh Hh Hlen; lia).
    assert (HINPf : 0 < ia /\ ia + gz_size g <= lo) by (clear - HKP HA HK2 Hn Hlen HATOP; lia).
    assert (HIAf : ia + gz_size g <= p \/ p + 248 <= ia) by (clear - APk HA Hn Hlen; lia).
    assert (HTPf : 164 <= bv_unsigned (Z_to_bv 64 RATPS) /\ errno_addr (Z_to_bv 64 RATPS) + 4 <= lo)
      by (clear - HTP TLS; lia).
    assert (HEAf : errno_addr (Z_to_bv 64 RATPS) + 4 <= p \/ p + 248 <= errno_addr (Z_to_bv 64 RATPS))
      by (clear - PER; lia).
    assert (HEIf : errno_addr (Z_to_bv 64 RATPS) + 4 <= ia \/ ia + gz_size g <= errno_addr (Z_to_bv 64 RATPS))
      by (clear - IER; lia).
    assert (HSYFf : TrampSysStmt.SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 96
                    \/ bv_unsigned sp <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) by (clear - HSAP HD64; lia).
    pose proof (pf_prefix TSR p lo
                    
                   _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _  _ _  _ _ _ _ _  _ _  _ _
                   (j1 ++ Sl ++ j2) Sl _ ra sp gp (Z_to_bv 64 RATPS) t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4
                   s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (DslZlibS.zt_sys (DState.d_t d))
                   ALO2 HSTK L96 S63 HH ZSm EOK HSZ30 HAI HOFF U8 HLDD HNTH HINPf HIAf HERE HTPf HEAf HEIf HMI HSYS HFD32
                   HSYFf HEAP2 ISY PSY) as PRE.
    rewrite ELR in PRE.
     
    set (ii1 := GzReadFacts.gz_avail_ii g ii) in *.
    set (gin := gz_set_in (Some (bi, ii1)) g) in *.
    set (gh1 := ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 []).
    assert (RET0D : {r < 0 /\ (e1 <> SysState.EAGAIN \/ bytes = [])}
                    + {0 <= r \/ (r < 0 /\ e1 = SysState.EAGAIN /\ bytes <> [])}).
    { destruct (Z_lt_le_dec r 0) as [R|R]; [| right; left; exact R].
      destruct (Z.eq_dec e1 SysState.EAGAIN) as [E|E]; [| left; split; [exact R | left; exact E]].
      destruct bytes as [|b0 bt]; [left; split; [exact R | right; reflexivity]|].
      right; right; split; [exact R|]; split; [exact E | discriminate]. }
    destruct RET0D as [ERRC|RET0].
    2: {  
      set (g1 := if r <? 0 then gz_set_again 1 (gz_set_again 0 gin)
                 else if r =? 0 then gz_set_eof 1 (gz_set_again 0 gin) else gz_set_again 0 gin).
      assert (ELM : GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) gin
                      (gz_size g - gz_avail_in g) (ZHooksS.gs0 d) = Prog.MRet ((0, bytes, g1), gh1)).
      { unfold ZHooksS.gs0, gh1, g1. destruct (Z_lt_le_dec r 0) as [RN|RN].
        - rewrite (proj2 (Z.ltb_lt r 0) RN). destruct RET0 as [R|(_ & EA & BN)]; [clear - R RN; lia|].
          exact (GzLoadKitP.gz_load_m_run_again StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 gin _ _ _ _ _ _ _
                   r bytes sy1 e1 ELR RN EA BN).
        - rewrite (proj2 (Z.ltb_ge r 0) RN). destruct (Z.eq_dec r 0) as [R0|R0].
          + rewrite (proj2 (Z.eqb_eq r 0) R0).
            exact (GzLoadKitP.gz_load_m_run_eof StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 gin _ _ _ _ _ _ _
                     r bytes sy1 e1 ELR R0).
          + rewrite (proj2 (Z.eqb_neq r 0) R0).
            exact (GzLoadKitP.gz_load_m_run_ok StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 gin _ _ _ _ _ _ _
                     r bytes sy1 e1 ELR ltac:(clear - RN R0; lia)). }
      assert (EAV : GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g
                      (ZHooksS.gs0 d) = Prog.MRet (GzReadFacts.gz_avail_tail g bi ii1 (0, bytes, g1), gh1)).
      { rewrite EM, ELM. cbn [Prog.mbind]. apply EK. }
      set (gF := gz_set_next_in (GpBuf 0) (gz_set_avail_in (gz_avail_in g + Z.of_nat (length bytes))
                   (gz_set_in (Some (bi, GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes)) g1))).
      change (GzReadFacts.gz_avail_tail g bi ii1 (0, bytes, g1)) with (0, gF) in EAV.
      apply (pf_implM_run _ _ _ d gh1 st QP _ EAV eq_refl).
       
      eapply evt_cut; [exact PRE|]. clear PRE.
      intros ms1 (m0 & D0 & MU0 & WM0 & FR0 & HD0 & ZS0 & U80 & HLD0 & HN0 & HN1 & HE1).
      cbv beta iota in HE1.
      destruct HE1 as (u0 & u1 & u2 & c1 & c2 & c3 & c4' & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m1 & g0 & Ems1 & HG1 & HG2
                       & HG3 & MU1 & WM1 & MI1 & STK1 & SC1 & ER1 & ACC1 & FREE1 & HNEG1 & HNN1 & HLE1 & HBY1).
      subst ms1.
      assert (FR1 : rw_cells psegsS m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_transport psegsS _ m0 m1 _ _ FR0 MU1 WM1). unfold pf_W. cbn [cells_size csize Nat.add].
        clear - L96 HINPf HTPf HSYFf. repeat split; lia. }
      assert (HD1 : rw_cells psegsS m1 p (RehostTac.gz_head (gz_have g)
                      (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g)
                      (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) 0 (gz_past g) (gz_level g)
                      (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
                      (RehostTac.pad0_ag 0 (pad1 ++ le4 (wz (gz_junk g)) ++ le4 (wz (gz_again g)) ++ pad2))
                      (le4 (wz fn)))).
      { apply (rw_cells_transport psegsS _ m0 m1 _ _ HD0 MU1 WM1). unfold pf_W, RehostTac.gz_head.
        cbn [cells_size csize Nat.add]. clear - L96 HINPf HTPf HSYFf PSY PER HIAf ALO2 HAI. repeat split; lia. }
      pose proof (rw_cells_transport psegsS _ m0 m1 _ _ ZS0 MU1 WM1
                    ltac:(unfold pf_W, RehostTac.zs_head; cbn [cells_size csize Nat.add];
                          clear - L96 HINPf HTPf HSYFf PSY PER HIAf ALO2 HAI; repeat split; lia)) as ZS1.
      assert (NL31 : gz_avail_in g + (gz_size g - gz_avail_in g) < 2 ^ 31) by (clear - HSZ30; lia).
      assert (IN63 : 0 <= ia < 2 ^ 63) by (clear - HINPf L96 S63 HSZ30; lia).
      set (av := if r <? 0 then 1 else 0).
      set (ev := if r <? 0 then 0 else if r =? 0 then 1 else 0).
       
      eapply (evt_cut psegsS (fun ms' => exists (w0 w1 w2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 : word) (mF : mem),
          ms' = MS (mkR ra sp gp (Z_to_bv 64 RATPS) w0 w1 w2 s0 s1 (wz 0) d1 d2 d3 d4 d5 d6 d7 s2 s3 s4 s5 s6 s7 s8 s9
                        s10 s11 w3 w4 w5 w6) F (ret_pc ra) fc None mF (seg_rom psegsS)
          /\ Frame.munch [(p + 76, p + 92); (p + 136, p + 148)] m1 mF /\ Frame.wmono psegsS m1 mF /\ mem_inv psegsS mF
          /\ stk psegsS mF lo (bv_unsigned sp)
          /\ rw_cells psegsS mF p (RehostTac.gz_head (gz_have g)
                      (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g)
                      (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) ev (gz_past g) (gz_level g)
                      (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
                      (RehostTac.pad0_ag av (pad1 ++ le4 (wz (gz_junk g)) ++ le4 (wz (gz_again g)) ++ pad2))
                      (le4 (wz fn)))
          /\ rw_cells psegsS mF (p + 136) (RehostTac.zs_head ia (gz_avail_in g + Z.of_nat (length bytes))
                      (bytes_le_to_Z (skipn 4 zr1)) (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no)
                      (pick (gz_has_def g) (gz_avail_out g) ao) (bytes_le_to_Z (firstn 8 (skipn 4 zr2)))
                      (firstn 4 zr1) (firstn 4 zr2)))).
      { destruct (Z_lt_le_dec r 0) as [RN|RN].
        -  
          destruct RET0 as [R|(_ & EA & BN)]; [clear - R RN; lia|].
          destruct (HNEG1 RN) as (Rm1 & _). subst r.
          assert (G0E : g0 = Z.of_nat (length bytes)) by exact (HG1 ltac:(clear; lia)).
          assert (G0P : 0 < g0).
          { rewrite G0E. clear - BN. destruct bytes as [|b0 bt]; [contradiction | cbn [length]; lia]. }
          rewrite EA in ER1.
          eapply evt_mono.
          { eapply (GzAvailSegGP.gavg_err_again_ret p lo);
              [exact ALO | exact FR1 | exact STK1 | exact L64 | exact S63 | exact HD1 | exact ZS1
              | rewrite !length_app, HL1, HL2, !RehostTac.le4_length14; clear; lia | exact ER1
              | clear - TLS; lia | unfold RehostTac.GZ_STATE_SIZE; clear - PER; lia | exact G0P
              | rewrite G0E; clear - HLE1; lia | exact (proj1 HAI) | exact NL31 | exact IN63 | exact MI1]. }
          intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & mF & Ems & MU' & WM' & MI'
                      & ST' & HD' & ZS').
          exists w0, w1, w2, d1, d2, d3, d4, d5, d6, d7, w3, w4, w5, w6, mF.
          split; [exact Ems|].
          split; [eapply Frame.munch_weaken; [| exact MU']; intros x (H1 & H2 & _); clear - H1 H2; repeat split; lia|].
          split; [exact WM'|]. split; [exact MI'|]. split; [exact ST'|].
          split; [exact HD'|]. rewrite <- G0E. exact ZS'.
        -  
          assert (D1 : 0 <= g0 /\ 0 <= r /\ g0 + r <= gz_size g - gz_avail_in g
                       /\ (r = 0 \/ gz_size g - gz_avail_in g <= g0 + r)
                       /\ Z.of_nat (length bytes) = g0 + r).
          { clear - HG1 HG2 HG3 HLE1 RN. destruct (Z.eq_dec r 0) as [R0|R0].
            - specialize (HG1 ltac:(lia)). lia.
            - specialize (HG2 ltac:(lia)). lia. }
          destruct D1 as (D10 & D11 & D12 & D13 & D14).
          eapply evt_mono.
          { eapply (GzAvailSegGP.gavg_done p lo);
              [exact ALO | exact FR1 | exact STK1 | exact L64 | exact S63 | exact HD1 | exact ZS1 | exact D10
              | exact D11 | exact D12 | exact D13 | exact (proj1 HAI) | exact NL31 | exact IN63 | exact MI1]. }
          intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & mF & Ems & MU' & WM' & MI'
                      & ST' & HD' & ZS').
          exists w0, w1, w2, d1, d2, d3, d4, d5, d6, d7, w3, w4, w5, w6, mF.
          split; [exact Ems|].
          split; [eapply Frame.munch_weaken; [| exact MU']; intros x (H1 & H2 & _); clear - H1 H2; repeat split; lia|].
          split; [exact WM'|]. split; [exact MI'|]. split; [exact ST'|].
          unfold ev, av. rewrite (proj2 (Z.ltb_ge r 0) RN).
          split; [exact HD'|]. rewrite D14, Z.add_assoc. exact ZS'. }
      intros ms2 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & mF & Ems2 & MUF & WMF & MIF
                  & STKF & HDF & ZSF).
      subst ms2. apply evt_done. subst QP. cbv beta iota.
      destruct (ZliftSKitP.zexit_fields gh1 d) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
      exists w0, w1, w2, d1, d2, d3, d4, d5, d6, d7, w3, w4, w5, w6, F, fc, mF, LBL.
      split; [reflexivity|].
      split.
      {  
        apply (pf_post GZAVAIL_D GzReadP.GZAVAIL_TICKS_S m mF st d LB LBL ra sp fc lo B gh1 _
                 ltac:(clear - HD64; lia) Hpre).
        - intros a [Ha|Ha]; [| destruct Ha].
          destruct Ha as [Ha | (b & k0 & Hb & Hbs & Hk & Ha)].
          + exists kp. split; [exact HinP| clear - Ha HAp Hnp; lia].
          + destruct (HIN b Hb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
            exists k0. split; [exact Hin' | exact Ha].
        - intros x H1 H2 H3.
          assert (Hp : ~ (p <= bv_unsigned x < p + 248)) by (intros Hc; apply H2; left; left; exact Hc).
          assert (Hbs : bi <> gz_self g).
          { intros E. rewrite E, Hkp in Hkin. injection Hkin as Ek. subst kin. clear - APk HAp Hnp. lia. }
          assert (Hix : ~ (ia <= bv_unsigned x < ia + gz_size g)).
          { intros Hc. apply H2. left. right. exists bi, kin. split; [exact HBi|]. split; [exact Hbs|].
            split; [exact Hkin| clear - Hc HA Hn Hlen; lia]. }
          assert (Ht1 : ~ (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= bv_unsigned x
                           < TrampSysStmt.SYS_END AddrPS.d_fabsent)) by (intros Hc; apply H3; left; exact Hc).
          assert (Ht2 : ~ (errno_addr (Z_to_bv 64 RATPS) <= bv_unsigned x < errno_addr (Z_to_bv 64 RATPS) + 4))
            by (intros Hc; apply H3; right; exact Hc).
          rewrite (MUF x) by (clear - Hp; repeat split; lia).
          rewrite (MU1 x) by (unfold pf_W; clear - H1 Ht1 Ht2 Hix L96 HAI; repeat split; lia).
          apply MU0. clear - H1 Hp Hix Ht2 L96. repeat split; lia.
        - exact (Frame.wmono_trans psegsS m m1 mF (Frame.wmono_trans psegsS m m0 m1 WM0 WM1) WMF).
        - exact MIF.
        - exact STKF.
        - apply (SysCellsP.sys_cells_magree psegsS _ _ m1 mF sy1 (DrvAgree.magree_of_munch psegsS _ m1 mF MUF WMF));
            [| exact SC1].
          intros a Ha. clear - Ha PSY. repeat split; lia.
        - apply (rw_cells_transport psegsS _ m1 mF _ _ ER1 MUF WMF). cbn [cells_size csize Nat.add].
          clear - PER. repeat split; lia.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      split; [intros x e k _ _ Hk; exact (BMAP_IN _ _ _ _ Hk)|].
      assert (EB : gz_blks gF = gz_blks g).
      { unfold gF, g1, gin. destruct (r <? 0); destruct (r =? 0); unfold gz_blks;
          cbn [gz_self gz_path_blk gz_in gz_out gz_msg gz_strm gz_set_next_in gz_set_avail_in gz_set_in gz_set_eof
               gz_set_again]; rewrite Hin; reflexivity. }
      rewrite F4.
      split; [unfold gz_in_heap; rewrite EB; exact Hheap|].
      split; [exact I|].
       
      assert (NDI : forall b, In b (gz_owned (gz_set_in None g)) -> b <> bi).
      { intros b Hb E. subst b. pose proof HNDb as N0. unfold gz_blks in N0. rewrite Hin in N0. cbn [app] in N0.
        unfold gz_owned, gz_blks in Hb. cbn [tl app gz_set_in gz_in gz_out gz_msg gz_strm gz_path_blk] in Hb.
        inversion N0 as [|x0 l0 H1 H2]; subst. inversion H2 as [|x1 l1 H3 H4]; subst.
        inversion H4 as [|x2 l2 H5 H6]; subst.
        destruct Hb as [E|Hb].
        - apply H3. rewrite E. first [apply elem_of_list_In; left; reflexivity | left; reflexivity | constructor].
        - apply H5. clear - Hb.
          match type of Hb with In _ ?l => revert Hb; generalize l end.
          intros l Hb. induction l as [|y l IH]; [destruct Hb|].
          destruct Hb as [Hb|Hb]; [subst y; constructor | constructor 2; exact (IH Hb)]. }
      pose proof (GZ_RHEAP_BELOW _ _ _ kp HR HinP) as (KP0 & _ & _).
      assert (AGR : forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned (gz_set_in None g)) a) ->
                     ~ gz_state_w p a -> mF (wa a) = m (wa a)).
      { intros a [Ha|(b & k & Hb & Hk & Hr)] Hw.
        - unfold gz_state_w in Hw.
          assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - Ha ALO2 L96 S63 KP0 HAp; lia).
          rewrite (MUF (wa a)) by (rewrite Hwa; clear - Ha Hw; repeat split; lia).
          rewrite (MU1 (wa a)) by (rewrite Hwa; unfold pf_W; clear - Ha Hw L96 ALO2 PSY PER HIAf HAI;
                                     repeat split; lia).
          apply MU0. rewrite Hwa. clear - Ha Hw L96 ALO2 HIAf PER. repeat split; lia.
        - assert (Hbi : b <> bi) by exact (NDI b Hb).
          assert (HbO : In b (gz_owned g)).
          { unfold gz_owned, gz_blks in Hb |- *.
            cbn [tl app gz_set_in gz_in gz_out gz_msg gz_strm gz_path_blk] in Hb |- *. rewrite Hin.
            destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply in_or_app; right; exact Hb]. }
          assert (HbB : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HbO).
          destruct (HIN b HbB) as (k' & Hk' & HinK). rewrite Hk in Hk'. injection Hk' as <-.
          pose proof (GZ_RHEAP_BELOW _ _ _ k HR HinK) as (K0 & K1 & K2).
          pose proof (Hap b k HbO Hk) as AK.
          assert (DK : blk_addr k + blk_size k <= blk_addr kin \/ blk_addr kin + blk_size kin <= blk_addr k).
          { apply (GZ_RHEAP_DISJ _ _ _ k kin HR HinK HinL). intros Eid. apply Hbi.
            exact (HIDu b bi k kin HbB HBi Hk Hkin Eid). }
          assert (NX : ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a)
            by (apply (GZ_HEAP_APART_XSYS _ _ _ a HR); exists k; split; [exact HinK | exact Hr]).
          unfold GzCallP.gz_xsys in NX.
          assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - Hr K0 K2 HAR; lia).
          rewrite (MUF (wa a)) by (rewrite Hwa; clear - Hr AK; repeat split; lia).
          rewrite (MU1 (wa a)) by (rewrite Hwa; unfold pf_W; clear - Hr K2 HATOP L96 NX DK HA Hn Hlen HAI;
                                     repeat split; lia).
          apply MU0. rewrite Hwa. clear - Hr K2 HATOP L96 NX DK HA Hn Hlen AK. repeat split; lia. }
      split; [| split; [intros b0 _ _; reflexivity|]].
      2: {  
        split.
        - intros a Ha.
          assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - Ha ALO2 L96 S63 KP0 HAp; lia).
          rewrite (MUF (wa a)) by (rewrite Hwa; clear - Ha; repeat split; lia).
          rewrite (MU1 (wa a)) by (rewrite Hwa; unfold pf_W; clear - Ha L96 ALO2 PSY PER HIAf HAI;
                                     repeat split; lia).
          apply MU0. rewrite Hwa. clear - Ha L96 ALO2 HIAf PER. repeat split; lia.
        - intros bo8 oo8 k8 Ho8 Hk8 a Ha.
          pose proof (Hap bo8 k8 (pf_out_owned g bo8 oo8 Ho8) Hk8) as AKo.
          apply AGR.
          + right. exists bo8, k8. split; [exact (pf_out_owned (gz_set_in None g) bo8 oo8 Ho8)|].
            split; [exact Hk8 | exact Ha].
          + unfold gz_state_w. clear - AKo Ha. lia. }
      unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbn [snd].
      assert (ES : gz_strm gF = gz_strm g) by (unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity).
      assert (EHW : gz_how gF = gz_how g) by (unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity).
      split; [split|].
      -  
        rewrite (pf_pad0_ag4 av pad1 _ _ pad2 HL1 (RehostTac.le4_length14 _) (RehostTac.le4_length14 _)) in HDF.
        set (zr1' := firstn 4 zr1 ++ skipn 4 zr1).
        set (zr2' := firstn 4 zr2 ++ firstn 8 (skipn 4 zr2) ++ skipn 12 zr2).
        assert (L12 : length zr1' = 12%nat) by (unfold zr1'; rewrite length_app; clear - L1z L2z; lia).
        assert (L76 : length zr2' = 76%nat) by (unfold zr2'; rewrite !length_app; clear - L3z L4z L5z; lia).
        assert (C26 : rw_cells psegsS mF p
                        (firstn 26 (gz_cells gF pa ma ia oa nx st0 jk hw ef rs fn ia no ao pad1 pad2 zr1' zr2'))).
        { refine (pf_head_back psegsS mF p gF pa ma ia oa nx st0 jk hw ef rs fn ia no ao pad1 pad2 zr1' zr2'
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL1 HL2
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDF).
           
          1-7: unfold gF, g1, gin, av, ev; destruct (r <? 0); destruct (r =? 0); unfold pick, gz_rd;
            cbn [gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_how gz_start gz_eof gz_past gz_level
                 gz_strategy gz_reset gz_skip gz_err gz_junk gz_again gz_finish gz_set_next_in gz_set_avail_in gz_set_in
                 gz_set_eof gz_set_again];
            rewrite ?HMODE, ?EF0; reflexivity.
          1-7: unfold gF, g1, gin, av, ev; destruct (r <? 0); destruct (r =? 0); unfold pick, gz_rd;
            cbn [gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_how gz_start gz_eof gz_past gz_level
                 gz_strategy gz_reset gz_skip gz_err gz_junk gz_again gz_finish gz_set_next_in gz_set_avail_in gz_set_in
                 gz_set_eof gz_set_again];
            rewrite ?HMODE, ?EF0; reflexivity.
          all: unfold gF, g1, gin, av, ev; destruct (r <? 0); destruct (r =? 0); unfold pick, gz_rd;
            cbn [gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_how gz_start gz_eof gz_past gz_level
                 gz_strategy gz_reset gz_skip gz_err gz_junk gz_again gz_finish gz_set_next_in gz_set_avail_in gz_set_in
                 gz_set_eof gz_set_again];
            rewrite ?HMODE, ?EF0; reflexivity. }
         
        assert (R64F : rw_cells psegsS mF (p + 136 + 48) [CB 64 (skipn 12 zr2)]).
        { pose proof (rw_cells_transport psegsS _ m m0 _ _ R64 MU0 WM0
                        ltac:(cbn [cells_size csize Nat.add]; clear - L96 HINPf HTPf HIAf ALO2 PER; repeat split; lia))
            as Q0.
          pose proof (rw_cells_transport psegsS _ m0 m1 _ _ Q0 MU1 WM1
                        ltac:(unfold pf_W; cbn [cells_size csize Nat.add];
                              clear - L96 HINPf HTPf HSYFf PSY PER HIAf ALO2 HAI; repeat split; lia)) as Q1.
          exact (rw_cells_transport psegsS _ m1 mF _ _ Q1 MUF WMF
                   ltac:(cbn [cells_size csize Nat.add]; clear; repeat split; lia)). }
        pose proof (pf_cells_of_zs psegsS mF (p + 136) _ _ _ _ _ _ _ _ _ L1z L2z L3z L4z L5z ZSF R64F) as SIX.
        assert (C6 : rw_cells psegsS mF (p + Z.of_nat (cells_size (firstn 26 (gz_cells gF pa ma ia oa nx st0 jk hw ef rs
                                                   fn ia no ao pad1 pad2 zr1' zr2'))))
                       (skipn 26 (gz_cells gF pa ma ia oa nx st0 jk hw ef rs fn ia no ao pad1 pad2 zr1' zr2'))).
        { apply (pf_rw_cells_eq psegsS mF _ _ _ _ SIX); [reflexivity|].
          unfold gz_cells, gF, g1, gin. destruct (r <? 0); destruct (r =? 0);
            cbn [skipn gz_avail_in gz_next_in gz_set_next_in gz_set_avail_in gz_set_in gz_set_eof gz_set_again
                 gz_ptr_val];
            destruct (gz_avail_in g + Z.of_nat (length bytes) =? 0); rewrite ?Z.add_0_r; reflexivity. }
        pose proof (pf_rw_cells_join2 psegsS mF p _ _ C26 C6) as CF. rewrite firstn_skipn in CF.
         
        assert (RG : gz_ranges gF).
        { pose proof HRG as R0. unfold gz_ranges, gz_bytes_ok in R0 |- *. rewrite Hin in R0.
          destruct R0 as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17
                          & R18 & R19 & R20 & R21 & (B1 & B2 & B3 & B4) & R23).
          assert (BW : Forall (fun c => 0 <= c < 256) (GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes))
            by (apply pf_write_at_bytes; [unfold ii1; apply pf_ii_bytes; exact B3 | exact HBY1]).
          assert (AV2 : gz_u32 (gz_avail_in g + Z.of_nat (length bytes)))
            by (unfold gz_u32; clear - HLE1 HAI HSZ30; lia).
          unfold gF, g1, gin. destruct (r <? 0); destruct (r =? 0);
            cbn [gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start
                 gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out
                 gz_path gz_msg gz_in gz_out gz_set_next_in gz_set_avail_in gz_set_in gz_set_eof gz_set_again];
            repeat match goal with |- _ /\ _ => split end;
            first [assumption | (unfold gz_s32; clear; lia)]. }
         
        assert (BUF : buf_ok psegsS mF L (gz_in gF) ia (fst (gz_in_live gF)) (snd (gz_in_live gF))).
        { assert (LIVE2 : fst (gz_in_live gF) = 0 /\ snd (gz_in_live gF) = gz_avail_in g + Z.of_nat (length bytes)).
          { unfold gz_in_live, gF, g1, gin. destruct (r <? 0); destruct (r =? 0);
              cbn [gz_next_in gz_avail_in gz_set_next_in gz_set_avail_in gz_set_in gz_set_eof gz_set_again];
              destruct (Z.eqb_spec (gz_avail_in g + Z.of_nat (length bytes)) 0) as [Z0|Z0]; cbn [fst snd];
              clear - Z0; lia. }
          destruct LIVE2 as [LF0 LF1]. rewrite LF0, LF1.
          change (gz_in gF) with (Some (bi, GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes)).
          cbn [buf_ok].
          assert (LI2 : length (GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes) = length ii)
            by (rewrite GzReadFacts.write_at_length; unfold ii1; apply GzReadFacts.gz_avail_ii_length).
          rewrite LI2.
          split; [exists kin; split; [exact Hkin|]; split; [exact HA| exact Hn]|].
          split; [clear - HAI; lia|]. split; [clear - HLE1 HAI Hlen; lia|].
           
          assert (FN : zbytes (firstn (Z.to_nat (gz_avail_in g)) ii1)
                       = firstn (Z.to_nat (gz_avail_in g)) D0).
          { destruct (Z.eq_dec (gz_avail_in g) 0) as [N0|N0].
            - rewrite N0. reflexivity.
            - destruct (LV ltac:(clear - HAI N0; lia)) as (E1 & E2 & E3 & E4 & E5).
              assert (FS : firstn (Z.to_nat (gz_avail_in g)) ii1 = gz_slice ii lo' hi').
              { unfold ii1, GzReadFacts.gz_avail_ii. rewrite E1.
                replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
                unfold gz_slice. rewrite E2, E3. replace (q + gz_avail_in g - q) with (gz_avail_in g) by (clear; lia).
                destruct (Z.eqb_spec q 0) as [Q0|Q0].
                - rewrite Q0. reflexivity.
                - apply GzReadFacts.fwd_copy_firstn0. clear - E4 E5 Hlen HAI. lia. }
              rewrite FS. fold Sl. symmetry.
              apply pf_firstn_nth_error.
              + rewrite CW2, E2, E3. clear - E4. f_equal. lia.
              + rewrite HLD0. clear - HAI HLDD. lia.
              + intros j Hj. pose proof (HN0 (Z.of_nat j) ltac:(clear - Hj; lia)) as H0.
                rewrite Nat2Z.id in H0. exact H0. }
           
          pose proof (pf_cb_take psegsS m0 ia (length D0) (Z.to_nat (gz_avail_in g)) D0
                        ltac:(rewrite HLD0; clear - HLDD HAI; lia) (rw_cells_of_u8arr psegsS m0 ia D0 U80)) as P0.
          pose proof (rw_cells_transport psegsS _ m0 m1 _ _ P0 MU1 WM1
                        ltac:(unfold pf_W; cbn [cells_size csize Nat.add];
                              clear - L96 HINPf HTPf HSYFf ISY IER HAI HLD0 HLDD; repeat split; lia)) as P1a.
          pose proof (rw_cells_transport psegsS _ m1 mF _ _ P1a MUF WMF
                        ltac:(cbn [cells_size csize Nat.add];
                              clear - HIAf HAI HLD0 HLDD; repeat split; lia)) as P1.
          pose proof (rw_cells_transport psegsS _ m1 mF _ _ ACC1 MUF WMF
                        ltac:(cbn [cells_size csize Nat.add]; clear - HIAf HAI HLE1; repeat split; lia)) as P2.
          pose proof (rw_cells_transport psegsS _ m1 mF _ _ FREE1 MUF WMF
                        ltac:(cbn [cells_size csize Nat.add]; clear - HIAf HAI HLE1; repeat split; lia)) as P3.
          assert (J12 : rw_cells psegsS mF ia ([CB (Z.to_nat (gz_avail_in g)) (firstn (Z.to_nat (gz_avail_in g)) D0)]
                                              ++ [CB (length bytes) (zbytes bytes)])).
          { apply pf_rw_cells_join2; [exact P1|]. cbn [cells_size csize]. rewrite Nat.add_0_r.
            rewrite Z2Nat.id by (clear - HAI; lia). exact P2. }
          assert (J123 : rw_cells psegsS mF ia (([CB (Z.to_nat (gz_avail_in g)) (firstn (Z.to_nat (gz_avail_in g)) D0)]
                                              ++ [CB (length bytes) (zbytes bytes)])
                          ++ [CB (Z.to_nat (gz_size g - gz_avail_in g - Z.of_nat (length bytes)))
                                 (skipn (Z.to_nat (gz_avail_in g + Z.of_nat (length bytes))) D0)])).
          { apply pf_rw_cells_join2; [exact J12|]. cbn [app cells_size csize]. rewrite Nat.add_0_r.
            replace (ia + Z.of_nat (Z.to_nat (gz_avail_in g) + length bytes))
              with (ia + gz_avail_in g + Z.of_nat (length bytes)) by (clear - HAI; lia).
            exact P3. }
          exists [], (skipn (Z.to_nat (gz_avail_in g + Z.of_nat (length bytes))) D0).
          apply (pf_rw_cells_rebytes psegsS mF ia _ _ J123).
          - cbn [cells_wf cell_wf]. unfold zbytes, gz_slice.
            rewrite !length_map, !length_firstn, !length_skipn, LI2, HLD0.
            clear - HLE1 HAI Hlen HLDD. repeat split; lia.
          - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
            replace (gz_avail_in g + Z.of_nat (length bytes))
              with (Z.of_nat (Z.to_nat (gz_avail_in g) + length bytes)) at 1 by (clear - HAI; lia).
            rewrite GzReadFacts.write_at_slice0
              by (unfold ii1; rewrite GzReadFacts.gz_avail_ii_length; clear - HLE1 HAI Hlen; lia).
            assert (ZA : zbytes (firstn (Z.to_nat (gz_avail_in g)) ii1 ++ bytes)
                         = zbytes (firstn (Z.to_nat (gz_avail_in g)) ii1) ++ zbytes bytes)
              by (unfold zbytes; apply map_app).
            rewrite ZA, FN, <- app_assoc. reflexivity. }
        exact (pf_rep_refill m mF L p g gF pa ma ia oa nx st0 jk hw ef rs fn ia no ao pad1 pad2 zr1' zr2' bi ii
                 (GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes) Hself HL1 HL2 L12 L76
                 (conj Hpb (conj Hpc (conj Hmsg (conj Hbuf Hstrm)))) Hbf Hmd Hap Hin
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 ltac:(unfold gF, g1, gin; destruct (r <? 0); destruct (r =? 0); reflexivity)
                 RG (Frame.wmono_trans psegsS m m1 mF (Frame.wmono_trans psegsS m m0 m1 WM0 WM1) WMF) AGR CF BUF).
      - exact (proj2 (GzReadFacts.gz_avail_m_rhinv StrError.strerror_m ZHooksD.G0 g (ZHooksS.gs0 d) 0 gF gh1 Hrh Hsz
                        EAV)).
      - unfold GzReadRun.gz_wq, GzReadRun.gz_ui in *. rewrite ES.
        split; [exact Hwq|]. split; [exact Hui|]. intros Hc. exfalso. apply Hnc. rewrite <- EHW. exact Hc. }
     
    assert (DP : (gz_err g = 0 \/ gz_err g = -5) /\ gz_eof g = 0
             /\ let '(r, bytes, sy1, e1) := GzLoadKitP.load_run (Datatypes.S (Z.to_nat (gz_size g - gz_avail_in g))) (gz_fd g)
                                         (gz_size g - gz_avail_in g) [] (DslZlibS.zt_sys (DState.d_t d)) 0 in
                r < 0 /\ (e1 <> SysState.EAGAIN \/ bytes = []))
      by (split; [exact EOK|]; split; [exact EF0|]; rewrite ELR; exact ERRC).
    exact (gz_avail_walkP_errc p g a1 a2 d st LB LBL m ra sp gp (Z_to_bv 64 RATPS) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1'
             a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B (conj Ha0 (conj Ha1 Ha2)) Hpre Hrep
             Hheap (conj Hrh (conj Hsz (conj Hwq (conj Hui Hnc)))) DP I HW1 HW2).
  Qed.

End GzAvailPfP.
