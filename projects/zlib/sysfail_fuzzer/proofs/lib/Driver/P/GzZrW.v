(* SPDX-License-Identifier: MIT *)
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
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia ]
  end.
 
Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia | clear K ]
  end.

 
Lemma zero_to_init : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_size g = 0 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p -> mem_inv psegsS m ->
  (forall (m' : mem) (j : list byte),
     rw_cells psegsS m' (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     stk psegsS m' lo (bv_unsigned sp + -48) ->
     munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_zero + 44)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1
                (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gz_init) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gz_zero) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hsz Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI HP.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8 in Hc. rewrite Hsz in Hc.
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. brc. zstep. zstep.
  apply evt_done. eapply HP; [exact FR | exact ST | exact MU | exact WM | exact MI |].
  unfold gz_cells, c4, c8. rewrite Hsz. exact Hc.
Qed.

 
Lemma zero_entry_sized : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 < gz_size g < 2^31 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p -> mem_inv psegsS m ->
  (forall (m' : mem) (j : list byte) (a0' : word),
     rw_cells psegsS m' (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     stk psegsS m' lo (bv_unsigned sp + -48) ->
     munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1
                a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_zero + 52)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gz_zero) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hsz Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI HP.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8 in Hc.
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. rewrite (sx32_small (gz_size g)) by (clear - Hsz; lia). zstep. br_ne_t K.
  apply evt_done. eapply HP; [exact FR | exact ST | exact MU | exact WM | exact MI |].
  unfold gz_cells, c4, c8. exact Hc.
Qed.
