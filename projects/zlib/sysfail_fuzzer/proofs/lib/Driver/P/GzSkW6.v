(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzSkW4.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.

Lemma gz_bufs_set_skip : forall v g, gz_bufs (gz_set_skip v g) = gz_bufs g.
Proof. intros v g. destruct g; reflexivity. Qed.

 
Lemma sub_mod_r : forall a b, (a - b) mod 2^64 = (a + - (b mod 18446744073709551616)) mod 2^64.
Proof.
  intros a b. change 18446744073709551616 with (2^64). rewrite Z.add_opp_r.
  rewrite (Zminus_mod a b), (Zminus_mod a (b mod 2^64)), Z.mod_mod by lia. reflexivity.
Qed.

 
Lemma seek_tail_write_eq : forall g pos, gz_mode g = GZ_WRITE ->
  GzSeekM.gz_seek_tail g pos = (pos, gz_set_skip (SysState.s64 (pos - gz_pos g)) g).
Proof.
  intros g pos Hm. unfold GzSeekM.gz_seek_tail. rewrite Hm. cbv zeta. cbn [Z.eqb GZ_READ GZ_WRITE].
  unfold GzSeekM.gz_seek_skip. f_equal; try (destruct g; reflexivity).
Qed.

Lemma seek_write_machine : forall (ra gp tp t0 t1 t2 s0 a1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (pos lo : Z) (spe : word) (j : list byte) (s1o s0o rao : word)
    (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_mode g = GZ_WRITE -> -2^63 <= pos <= GzSeekM.GZ_OFF_MAX -> -2^63 <= gz_pos g < 2^63 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 32 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  p + 248 <= bv_unsigned spe + -32 \/ bv_unsigned spe <= p -> mem_inv psegsS m ->
  (forall (r : Z) (g' : gzst) (m' : mem) (a1' a2' a4' a5' a6' : word),
     ((pos <? gz_pos g) = true /\ r = -1 /\ g' = g /\ m' = m
      \/ (pos <? gz_pos g) = false /\ (r, g') = GzSeekM.gz_seek_tail g pos /\ munch [(p + 112, p + 120)] m m') ->
     wmono psegsS m m' -> mem_inv psegsS m' ->
     stk psegsS m' lo (bv_unsigned spe) ->
     rw_cells psegsS m' p (gz_cells g' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 r) a1' a2' (Z_to_bv 64 r) a4' a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc rao) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 s0 (Z_to_bv 64 pos) (Z_to_bv 64 p) a1
                        (Z_to_bv 64 (gz_pos g)) (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzseek64 + 172)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hm Hpos Hxp Hc L1 L2 L3 L4 FR ST LO0 LOSP SPHI PSP MI HP.
  pose proof (munch_refl [(p + 112, p + 120)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8 in Hc.
  rewrite Hm. unfold GZ_WRITE.
   
  zstep. zstep. zstep. brc.
   
  zstep. rewrite GzSkW4.bv_lts_s64, (GzSeekM.s64_id pos), (GzSeekM.s64_id (gz_pos g))
    by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
  destruct (pos <? gz_pos g) eqn:K.
  -  
    zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned spe). zstep. zstep.
    apply evt_done. eapply HP; [left; split; [reflexivity| split; [reflexivity| split; reflexivity]]
                               | exact WM | exact MI | exact ST | exact Hc].
  -  
    zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned spe). zstep. zstep.
    apply evt_done. eapply HP; [right; split; [reflexivity| split; [rewrite seek_tail_write_eq by exact Hm; reflexivity
                                                                  | exact MU]]
                                | exact WM | exact MI | exact ST |].
    clear HP.
    unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def in *.
    cbn [gz_set_skip gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start
         gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_next_in
         gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk gz_bufs].
    rewrite gz_bufs_set_skip.
    rewrite (GzSkW4.Z_to_bv_cong (SysState.s64 (pos - gz_pos g)) (pos + - (gz_pos g mod 18446744073709551616)))
      by (rewrite GzSkW4.s64_mod64; apply sub_mod_r).
    exact Hc.
Qed.
