(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
 
Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia | clear K ]
  end.

 
Lemma flush_ltuU : forall fl, -2^31 <= fl < 2^31 ->
  bv_ltu (Z_to_bv 64 4) (Z_to_bv 64 fl) = (fl <? 0) || (4 <? fl).
Proof.
  intros fl H. unfold bv_ltu. rewrite !unsigned_lit_wrap.
  change (4 mod 2 ^ 64) with 4.
  destruct (Z.ltb_spec fl 0) as [H0|H0].
  - replace (fl mod 2^64) with (fl + 2^64) by (apply (Z.mod_unique fl (2^64) (-1)); lia).
    cbn [orb]. apply Z.ltb_lt. lia.
  - rewrite Z.mod_small by lia. cbn [orb]. reflexivity.
Qed.

 
Lemma flush_bad_flagU : forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p fl lo : Z) (spe : word) (j : list byte) (s1o s0o rao : word)
    (P : machine_state -> Prop),
  -2^31 <= fl < 2^31 -> fl < 0 \/ 4 < fl ->
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsUS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 32 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  (stk psegsUS m lo (bv_unsigned spe) ->
     P (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 (-2)) a1 (Z_to_bv 64 4) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc rao) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 fl)
                        a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzflush + 92)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hfl Hbad FR ST LO0 LOSP SPHI HP.
  zstep. zstep. zstep.
  rewrite (flush_ltuU fl Hfl).
  replace ((fl <? 0) || (4 <? fl)) with true
    by (destruct Hbad as [B|B]; [rewrite (proj2 (Z.ltb_lt _ _) B)| rewrite (proj2 (Z.ltb_lt 4 fl) B), orb_true_r];
        reflexivity).
  cbv iota.
  zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned spe). zstep.
  apply evt_done. apply HP. exact ST.
Qed.

 
Lemma flush_to_zeroU : forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p fl : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 <= fl <= 4 -> gz_skip g <> 0 -> -2^63 <= gz_skip g < 2^63 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzflush + 124)) (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
             (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 4) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrUS.f_gz_zero) fc None m (seg_rom psegsUS)) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 fl)
                        a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzflush + 92)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH Hfl Hsk Hskr Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc.
  zstep. zstep. zstep.
  rewrite (flush_ltuU fl ltac:(lia)).
  replace ((fl <? 0) || (4 <? fl)) with false
    by (rewrite (proj2 (Z.ltb_ge fl 0) ltac:(lia)), (proj2 (Z.ltb_ge 4 fl) ltac:(lia)); reflexivity).
  cbv iota.
  zstep. zstep. zstep. br_eq_f B1. zstep. zstep.
  apply evt_done. exact HP.
Qed.

 
Lemma flush_to_compU : forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p fl : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 <= fl <= 4 -> gz_skip g = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzflush + 148)) (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
             (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 4) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 fl)
                        a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzflush + 92)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH Hfl Hsk Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc. rewrite Hsk in Hc.
  zstep. zstep. zstep.
  rewrite (flush_ltuU fl ltac:(lia)).
  replace ((fl <? 0) || (4 <? fl)) with false
    by (rewrite (proj2 (Z.ltb_ge fl 0) ltac:(lia)), (proj2 (Z.ltb_ge 4 fl) ltac:(lia)); reflexivity).
  cbv iota.
  zstep. zstep. zstep. brc. zstep. zstep.
  apply evt_done. exact HP.
Qed.

 
Lemma flush_zero_failU : forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p fl lo : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (j : list byte) (s1o s0o rao : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> -2^31 <= gz_err g < 2^31 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsUS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 32 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  (stk psegsUS m lo (bv_unsigned spe) ->
     P (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 (gz_err g)) (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 (-1))
                a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc rao) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 fl)
                        (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzflush + 124)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH HEr Hc L1 L2 L3 L4 FR ST LO0 LOSP SPHI HP.
  unfold gz_cells, c4, c8 in Hc.
  zstep. zstep. zstep. zstep. brc.
  zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia).
  zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned spe). zstep.
  apply evt_done. apply HP. exact ST.
Qed.

 
Lemma flush_zero_ok_to_compU : forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p fl r : Z) (spe : word) (P : machine_state -> Prop),
  -2^63 <= r < 2^63 -> r <> -1 ->
  P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzflush + 148)) (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
             (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 (-1)) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 fl)
                        (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzflush + 124)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hr Hr1 HP.
  zstep. zstep. zstep. zstep. br_eq_f B1. zstep. zstep.
  apply evt_done. exact HP.
Qed.

 
Lemma flush_after_compU : forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p fl lo : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (j : list byte) (s1o s0o rao : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> -2^31 <= gz_err g < 2^31 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsUS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 32 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  (stk psegsUS m lo (bv_unsigned spe) ->
     P (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 (gz_err g)) a1 (Z_to_bv 64 p) a3
                a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc rao) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 fl)
                        a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzflush + 148)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH HEr Hc L1 L2 L3 L4 FR ST LO0 LOSP SPHI HP.
  unfold gz_cells, c4, c8 in Hc.
  zstep. zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia).
  zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned spe). zstep.
  apply evt_done. apply HP. exact ST.
Qed.
