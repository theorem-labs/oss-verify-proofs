(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzDcW to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CkA/FuzzAGlue.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
 
Local Ltac unwrap_mod K :=
  rewrite ?Zmod_0_l in K; repeat (rewrite Z.mod_small in K by lia).
 
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
 
Local Ltac br_ne_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; unwrap_mod K;
        apply Z.eqb_eq in K; lia ]
  end.
 
Local Ltac br_eq_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; unwrap_mod K; apply Z.eqb_neq in K; lia ]
  end.
 
Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; unwrap_mod K; apply Z.eqb_eq in K; lia
      | clear K ]
  end.
 
Local Ltac br_ne_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; apply negb_true_iff in K; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; unwrap_mod K;
        apply Z.eqb_neq in K; lia
      | clear K ]
  end.



Lemma decomp_entry : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 96 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 96 \/ bv_unsigned sp <= p -> mem_inv psegsS m ->
  (forall (m' : mem) (j : list byte),
     rw_cells psegsS m' (bv_unsigned sp + -96) [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     stk psegsS m' lo (bv_unsigned sp + -96) ->
     munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 p)
                a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 136)) (sx32 (Z_to_bv 64 (pick (gz_has_def g) (gz_avail_out g) ao)))
                (Z_to_bv 64 (-1)) (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2))
                s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_decomp + 88)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gz_decomp) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI HP.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8 in Hc.
  zstep. carve_frame 96%nat ST.
  do 7 zstep.
  do 7 zstep.
  do 7 zstep.
  apply evt_done. eapply HP; [exact FR | exact ST | exact MU | exact WM | exact MI |].
  unfold gz_cells, c4, c8. exact Hc.
Qed.

 
Lemma decomp_head_inflate : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 < gz_avail_in g < 2^31 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_decomp + 128)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 (p + 136))
             (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 136)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_inflate) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 136)) s3 s4 s5 s6 s7 s8
                        s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 88)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hav Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc.
  zstep. rewrite (sx32_small (gz_avail_in g)) by (clear - Hav; lia). zstep. br_ne_t K.
  zstep. zstep. zstep.
  apply evt_done. exact HP.
Qed.

 
Lemma decomp_head_avail : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_avail_in g = 0 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_decomp + 104)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 p)
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_gz_avail) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                        s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 88)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hav Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc. rewrite Hav in Hc.
  zstep. zstep. br_ne_f K.
  zstep. zstep.
  apply evt_done. exact HP.
Qed.

 
Lemma decomp_avail_fail : forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (sx32 (Z_to_bv 64 (gz_err g))) (Z_to_bv 64 (-1))
             a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gz_decomp + 312)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (-1))
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 104)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc.
  zstep. brc. zstep. zstep.
  apply evt_done. exact HP.
Qed.



Lemma decomp_avail_inflate : forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 < gz_avail_in g < 2^31 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_decomp + 128)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 (p + 136))
             (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 136)) s3 (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_inflate) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 136)) s3
                        (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 104)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hav Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc.
  zstep. brc. zstep. rewrite (sx32_small (gz_avail_in g)) by (clear - Hav; lia). zstep. br_eq_f K.
  zstep. zstep. zstep.
  apply evt_done. exact HP.
Qed.

 
Lemma decomp_avail_empty : forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_avail_in g = 0 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (sx32 (Z_to_bv 64 0)) a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (-1))
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gz_decomp + 284)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3
                        (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 104)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hav Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc. rewrite Hav in Hc.
  zstep. brc. zstep. zstep. brc.
  apply evt_done. exact HP.
Qed.

 
Lemma decomp_eof_again : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 < gz_again g < 2^31 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 (gz_again g)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gz_decomp + 312)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 284)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hag Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc.
  zstep. rewrite (sx32_small (gz_again g)) by (clear - Hag; lia). zstep. br_ne_t K.
  apply evt_done. exact HP.
Qed.

 
Lemma decomp_eof_error : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_again g = 0 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_decomp + 312)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 p)
             (Z_to_bv 64 (-5)) (Z_to_bv 64 AddrPS.a_gz_decomp_4) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 284)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hag Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc. rewrite Hag in Hc.
  zstep. zstep. brc.
  zstep. zstep. zstep. zstep. zstep.
  apply evt_done. exact HP.
Qed.

Lemma ltu_lit : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 -> bv_ltu (Z_to_bv 64 x) (Z_to_bv 64 y) = (x <? y).
Proof. intros x y Hx Hy. unfold bv_ltu. rewrite !unsigned_lit_wrap. rewrite !Z.mod_small by lia. reflexivity. Qed.

Local Ltac dcells Hc :=
  unfold gz_cells, c4, c8, pick in *;
  cbn [gz_set_junk gz_set_how gz_set_eof gz_set_avail_in gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
       gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
       gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk] in *;
  exact Hc.



Lemma decomp_after_inflate_out : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (hd : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_has_def g = false -> gz_rd g = true -> 0 <= ao < 2^31 -> 0 <= hd < 2^31 -> ao < hd ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  mem_inv psegsS m ->
  (forall (m' : mem),
     munch [(p + 68, p + 72)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_junk 0 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) a0 a0 (Z_to_bv 64 ao) a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 hd) s4
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_decomp + 144)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (sx32 (Z_to_bv 64 hd)) s4
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 128)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hhd Hrd Hao Hhd2 Hlt Hc L1 L2 L3 L4 MI HP.
  pose proof (munch_refl [(p + 68, p + 72)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hhd, Hrd in Hc. cbv iota in Hc.
  rewrite (sx32_small hd) by (clear - Hhd2; lia).
  zstep. rewrite (sx32_small ao) by (clear - Hao; lia). zstep. zstep.
  rewrite (ltu_lit ao hd) by lia. rewrite (proj2 (Z.ltb_lt ao hd) Hlt). cbn [negb].
  zstep.
  apply evt_done. eapply HP; [exact MU | exact WM | exact MI |].
  unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def in *.
  cbn [gz_set_junk gz_set_how gz_set_eof gz_set_avail_in gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct
       gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in
       gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk gz_ptr_val] in *.
  unfold gz_rd, gz_has_def in Hrd, Hhd. rewrite ?Hrd, ?Hhd in *. cbv iota in *.
  exact Hc.
Qed.

 
Lemma decomp_after_inflate_none : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (hd : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_has_def g = false -> 0 <= ao < 2^31 -> 0 <= hd < 2^31 -> hd <= ao ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) a0 a0 (Z_to_bv 64 ao) a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 hd) s4
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gz_decomp + 144)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (sx32 (Z_to_bv 64 hd)) s4
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 128)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hhd Hao Hhd2 Hle Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hhd in Hc. cbv iota in Hc.
  rewrite (sx32_small hd) by (clear - Hhd2; lia).
  zstep. rewrite (sx32_small ao) by (clear - Hao; lia). zstep. zstep.
  rewrite (ltu_lit ao hd) by lia. rewrite (proj2 (Z.ltb_ge ao hd) Hle). cbn [negb].
  apply evt_done. exact HP.
Qed.

 

 
Lemma decomp_disp_corrupt : forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p r : Z) (P : machine_state -> Prop),
  r = 2 \/ r = -2 ->
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_decomp + 312)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 r) (Z_to_bv 64 p)
             (Z_to_bv 64 (-2)) (Z_to_bv 64 AddrPS.a_gz_decomp_1) a3 a4 a5 a6 a7 s2 s3 s4
             (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2)) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 r) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                        (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2))
                        s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 144)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hr HP.
  destruct Hr as [-> | ->].
  - zstep. brc. zstep. brc. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. exact HP.
  - zstep. brc. zstep. brc. zstep. brc. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. exact HP.
Qed.

 
Lemma decomp_disp_oom : forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (P : machine_state -> Prop),
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_decomp + 312)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-4)) (Z_to_bv 64 p)
             (Z_to_bv 64 (-4)) (Z_to_bv 64 AddrPS.a_gz_decomp_2) a3 a4 a5 a6 a7 s2 s3 s4
             (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2)) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-4)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                        (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2))
                        s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 144)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros HP.
  zstep. brc. zstep. brc. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. exact HP.
Qed.



Lemma decomp_disp_exit : forall (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p r ao : Z) (P : machine_state -> Prop),
  (r = 0 \/ r = 1 \/ r = -1 \/ r = -5 \/ r = -6) -> 0 <= ao < 2^31 -> (ao = 0 \/ r = 1) ->
  P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 r) a0 (Z_to_bv 64 ao) a2 a3 a4 a5 a6 a7 s2 s3 s4
             (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2)) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gz_decomp + 312)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 r) a0 (Z_to_bv 64 ao) a2 a3 a4 a5 a6 a7 s2 s3 s4
                        (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2))
                        s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 144)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hr Hao Hx HP.
  destruct (Z.eq_dec ao 0) as [Ha0 | Ha0].
  - subst ao.
    destruct Hr as [-> | [-> | [-> | [-> | ->]]]].
    + zstep. brc. zstep. brc. zstep. brc. zstep. brc. apply evt_done. exact HP.
    + zstep. brc. zstep. brc. zstep. brc. zstep. brc. apply evt_done. exact HP.
    + zstep. brc. zstep. brc. zstep. brc. zstep. brc. apply evt_done. exact HP.
    + zstep. brc. zstep. brc. zstep. brc. zstep. brc. apply evt_done. exact HP.
    + zstep. brc. zstep. brc. zstep. brc. zstep. brc. apply evt_done. exact HP.
  - destruct Hx as [Hx | ->]; [contradiction|].
    zstep. brc. zstep. brc. zstep. brc. zstep. br_eq_f K. zstep. brc. zstep.
    apply evt_done. exact HP.
Qed.

 
Lemma decomp_disp_loop : forall (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p r ao : Z) (P : machine_state -> Prop),
  (r = 0 \/ r = -1 \/ r = -5 \/ r = -6) -> 0 < ao < 2^31 ->
  P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 r) a0 (Z_to_bv 64 ao) a2 a3 a4 a5 a6 a7 s2 s3 s4
             (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2)) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gz_decomp + 88)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 r) a0 (Z_to_bv 64 ao) a2 a3 a4 a5 a6 a7 s2 s3 s4
                        (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2))
                        s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 144)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hr Hao HP.
  destruct Hr as [-> | [-> | [-> | ->]]].
  - zstep. brc. zstep. brc. zstep. brc. zstep. br_eq_f K. zstep. brc. apply evt_done. exact HP.
  - zstep. brc. zstep. brc. zstep. brc. zstep. br_eq_f K. zstep. brc. apply evt_done. exact HP.
  - zstep. brc. zstep. brc. zstep. brc. zstep. br_eq_f K. zstep. brc. apply evt_done. exact HP.
  - zstep. brc. zstep. brc. zstep. brc. zstep. br_eq_f K. zstep. brc. apply evt_done. exact HP.
Qed.



Lemma decomp_disp_junk : forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_has_def g = false -> gz_rd g = true -> gz_junk g = 1 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  mem_inv psegsS m ->
  (forall (m' : mem),
     munch [(p + 72, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) pa ma ia oa nx st0 jk hw ef rs fn
                             (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 1) a2 a3 a4 a5 a6 a7 s2 s3 s4
                (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2)) s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_decomp + 312)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-3)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                        (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2))
                        s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 144)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hhd Hrd Hjk Hc L1 L2 L3 L4 MI HP.
  pose proof (munch_refl [(p + 72, p + 148)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hhd, Hrd, Hjk in Hc. cbv iota in Hc.
  zstep. brc. zstep. brc. zstep. brc. zstep.
  zstep. zstep. zstep. brc.
  zstep. zstep. zstep. zstep. zstep.
  apply evt_done. eapply HP; [exact MU | exact WM | exact MI |].
  unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def in *.
  cbn [gz_set_junk gz_set_how gz_set_eof gz_set_avail_in gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct
       gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in
       gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk gz_ptr_val] in *.
  unfold gz_rd, gz_has_def in Hrd, Hhd. rewrite ?Hrd, ?Hhd in *. cbv iota in *. unfold LOOK. cbn [negb] in *.
  rewrite ?Hjk. exact Hc.
Qed.

Lemma swrap32_small : forall x, 0 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  rewrite Z.mod_small by (cbn; lia). lia.
Qed.

Lemma zext32_small : forall x, 0 <= x < 2^32 -> Z.shiftr ((Z.shiftl (x mod 2^64) 32) mod 2^64) 32 = x.
Proof.
  intros x Hx. rewrite (Z.mod_small x) by lia. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.mod_small by (split; [lia|]; replace (2^64) with (2^32 * 2^32) by reflexivity; nia).
  rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by (cbn; lia). reflexivity.
Qed.

Lemma eqb0_lit : forall r, -2^63 <= r < 2^63 -> bv_eqb (Z_to_bv 64 r) (Z_to_bv 64 0) = (r =? 0).
Proof.
  intros r Hr. unfold bv_eqb. rewrite !unsigned_lit_wrap. rewrite Zmod_0_l.
  destruct (Z.eq_dec r 0) as [-> | H0]; [reflexivity|].
  rewrite (proj2 (Z.eqb_neq r 0) H0).
  destruct (Z_lt_le_dec r 0) as [Hn | Hp].
  - assert (E : r mod 2^64 = r + 2^64) by (symmetry; apply (Z.mod_unique r (2^64) (-1)); lia).
    rewrite E. apply Z.eqb_neq. lia.
  - rewrite Z.mod_small by lia. apply Z.eqb_neq. lia.
Qed.

Lemma seqz_m1 : forall r, -2^63 <= r < 2^63 -> Z.b2z (r mod 2^64 <? 1) + -1 = (if r =? 0 then 0 else -1).
Proof.
  intros r Hr. destruct (Z.eq_dec r 0) as [-> | H0]; [reflexivity|].
  rewrite (proj2 (Z.eqb_neq r 0) H0).
  destruct (Z_lt_le_dec r 0) as [Hn | Hp].
  - assert (E : r mod 2^64 = r + 2^64) by (symmetry; apply (Z.mod_unique r (2^64) (-1)); lia).
    rewrite E. rewrite (proj2 (Z.ltb_ge (r + 2^64) 1)) by lia. reflexivity.
  - rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_ge r 1)) by lia. reflexivity.
Qed.



Lemma decomp_exit_other : forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o : word) (spe : word) (j : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (r hd : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_has_def g = false -> 0 <= ao <= hd -> hd < 2^31 -> r <> 1 -> -2^31 <= r < 2^31 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsS m (bv_unsigned spe) [CB 8 j; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  p + 248 <= bv_unsigned spe \/ bv_unsigned spe + 96 <= p -> mem_inv psegsS m ->
  (forall (m' : mem) (a1' a2' : word),
     munch [(p, p + 16)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (C4 (Z_to_bv 64 (hd - ao)) :: CB 4 pad1 :: C8 (Z_to_bv 64 (no - (hd - ao)))
                           :: skipn 3 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) ->
     rw_cells psegsS m' (bv_unsigned spe) [CB 8 j; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
     P (MS (mkR rao (Z_to_bv 64 (bv_unsigned spe + 96)) gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 (if r =? 0 then 0 else -1))
                a1' a2' a3 a4 a5 a6 a7 s2o s3o s4o s5o s6o s7o s8o s9o s10 s11 t3 t4 t5 t6)
           F (ret_pc rao) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra spe gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 r) a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 hd) s4
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 312)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hhd Hao Hhd2 Hr1 Hr Hc L1 L2 L3 L4 FR PSP MI HP.
  pose proof (munch_refl [(p, p + 16)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hhd in Hc. cbv iota in Hc.
  zstep. rewrite (sx32_small ao) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. br_ne_t K.
  zstep. zstep. rewrite (seqz_m1 r) by lia.
  do 13 zstep.
  rewrite (swrap32_small (hd - ao)) in * by lia. rewrite (zext32_small (hd - ao)) in * by lia.
  apply evt_done. eapply HP; [exact MU | exact WM | exact MI | | exact FR].
  unfold gz_cells, c4, c8, pick. rewrite Hhd. cbv iota. cbn [skipn].
  replace (no + - (hd - ao)) with (no - (hd - ao)) in Hc by lia. exact Hc.
Qed.



Lemma decomp_exit_end : forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o : word) (spe : word) (j : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (hd : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_has_def g = false -> gz_rd g = true -> 0 <= ao <= hd -> hd < 2^31 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsS m (bv_unsigned spe) [CB 8 j; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  p + 248 <= bv_unsigned spe \/ bv_unsigned spe + 96 <= p -> mem_inv psegsS m ->
  (forall (m' : mem) (a1' a2' : word),
     munch [(p, p + 76)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (C4 (Z_to_bv 64 (hd - ao)) :: CB 4 pad1 :: C8 (Z_to_bv 64 (no - (hd - ao)))
                           :: skipn 3 (gz_cells (gz_set_how LOOK (gz_set_junk 0 g)) pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                                         pad1 pad2 zr1 zr2)) ->
     rw_cells psegsS m' (bv_unsigned spe) [CB 8 j; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
     P (MS (mkR rao (Z_to_bv 64 (bv_unsigned spe + 96)) gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 0)
                a1' a2' a3 a4 a5 a6 a7 s2o s3o s4o s5o s6o s7o s8o s9o s10 s11 t3 t4 t5 t6)
           F (ret_pc rao) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra spe gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 1) a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 hd) s4
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 312)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hhd Hrd Hao Hhd2 Hc L1 L2 L3 L4 FR PSP MI HP.
  pose proof (munch_refl [(p, p + 76)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hhd, Hrd in Hc. cbv iota in Hc.
  zstep. rewrite (sx32_small ao) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. brc.
  zstep. zstep. zstep. zstep.
  do 13 zstep.
  rewrite (swrap32_small (hd - ao)) in * by lia. rewrite (zext32_small (hd - ao)) in * by lia.
  apply evt_done. eapply HP; [exact MU | exact WM | exact MI | | exact FR].
  unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def in *.
  cbn [gz_set_junk gz_set_how gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again
       gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_next_in
       gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk gz_ptr_val skipn] in *.
  unfold gz_rd, gz_has_def in Hrd, Hhd. rewrite ?Hrd, ?Hhd in *. cbv iota in *. unfold LOOK. cbn [negb] in *.
  replace (no + - (hd - ao)) with (no - (hd - ao)) in Hc by lia. exact Hc.
Qed.

 
Lemma eqb_lit_ss : forall r c, -2^63 <= r < 2^63 -> -2^63 <= c < 2^63 ->
  bv_eqb (Z_to_bv 64 r) (Z_to_bv 64 c) = (r =? c).
Proof.
  intros r c Hr Hc. unfold bv_eqb. rewrite !unsigned_lit_wrap. apply Bool.eq_iff_eq_true. rewrite !Z.eqb_eq.
  split; [| intros ->; reflexivity]. intros H. Z.div_mod_to_equations. lia.
Qed.

 
Lemma decomp_disp_data : forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_rd g = true -> -2^31 <= gz_junk g < 2^31 -> gz_junk g <> 1 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-3)) (Z_to_bv 64 1) (Z_to_bv 64 (gz_junk g)) a2 a3 a4 a5 a6 a7
             s2 s3 s4 (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2)) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gz_decomp + 248)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-3)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                        (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4)) (Z_to_bv 64 1) (Z_to_bv 64 2) (Z_to_bv 64 (-2))
                        s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 144)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hrd Hjr Hj1 Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hrd in Hc. cbv iota in Hc.
  zstep. brc. zstep. brc. zstep. brc. zstep.
  zstep. rewrite (sx32_small (gz_junk g)) by lia. zstep. zstep.
  match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K end;
    [clear K | exfalso; apply negb_false_iff in K; rewrite eqb_lit_ss in K by lia; apply Z.eqb_eq in K; lia].
  apply evt_done. exact HP.
Qed.



Lemma decomp_data_msg : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p mw : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 <= mw < 2^64 ->
  rw_cells psegsS m (p + 184) [C8 (Z_to_bv 64 mw)] ->
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_decomp + 312)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-3)) (Z_to_bv 64 p)
             (Z_to_bv 64 (-3)) (Z_to_bv 64 (if mw =? 0 then AddrPS.a_gz_decomp_3 else mw)) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_decomp + 248)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hmw Hm HP.
  zstep.
  destruct (Z.eq_dec mw 0) as [-> | H0].
  - zstep. brc. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. exact HP.
  - zstep. br_ne_t K. zstep. zstep. zstep. zstep. zstep.
    rewrite (proj2 (Z.eqb_neq mw 0) H0) in HP.
    apply evt_done. exact HP.
Qed.
