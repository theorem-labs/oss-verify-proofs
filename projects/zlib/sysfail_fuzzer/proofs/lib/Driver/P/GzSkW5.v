(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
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
Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia | clear K ]
  end.

Lemma seek_frame : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (offset whence lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> whence = 0 \/ whence = 1 -> -2^31 <= gz_past g < 2^31 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p ->
  mem_inv psegsS m ->
  (forall (X : Z) (a2' a5' : word) (m' : mem) (j : list byte),
     SysState.s64 X = (if whence =? SysState.SEEK_SET then 0
                       else SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0))) ->
     rw_cells psegsS m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
     stk psegsS m' lo (bv_unsigned sp + -32) ->
     munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 (Z_to_bv 64 X) (Z_to_bv 64 p)
                (Z_to_bv 64 offset) a2' a3 a4 a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzseek64 + 116)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 offset) (Z_to_bv 64 whence) a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzseek64 + 52)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH HW HPa Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI HP.
  unfold gz_cells, c4, c8 in Hc.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  destruct HW as [-> | ->].
  -  
    zstep. zstep. brc.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. brc.
    zstep. zstep.
    apply evt_done. eapply HP; [reflexivity | exact FR | exact ST | exact MU | exact WM | exact MI | exact Hc].
  -  
    zstep. zstep. brc.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. brc.
    zstep. zstep. rewrite (sx32_small (gz_past g)) by (clear - HPa; lia). zstep.
    destruct (Z.eq_dec (gz_past g) 0) as [Ep|Ep].
    +  
      rewrite Ep. brc. zstep. zstep.
      apply evt_done. eapply HP; [| exact FR | exact ST | exact MU | exact WM | exact MI | exact Hc].
      rewrite Ep. unfold SysState.SEEK_SET. cbn [Z.eqb]. f_equal. lia.
    +  
      br_eq_f K. zstep. zstep. zstep.
      apply evt_done. eapply HP; [| exact FR | exact ST | exact MU | exact WM | exact MI | exact Hc].
      rewrite (proj2 (Z.eqb_neq _ _) Ep). unfold SysState.SEEK_SET. cbn [Z.eqb]. f_equal. lia.
Qed.
