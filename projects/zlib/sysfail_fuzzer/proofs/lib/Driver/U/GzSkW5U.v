(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzSkW4U.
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
 
Local Ltac br_by b tac :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let CF := fresh "CF" in assert (CF : c = b) by tac; rewrite CF; cbv iota; clear CF
  end.

 
Lemma add_chk_ok : forall x n, -2^63 <= x < 2^63 -> 0 <= n < 2^63 -> x + n < 2^63 ->
  (Z.lxor ((x + n) mod 18446744073709551616) 9223372036854775808
     <? Z.lxor (x mod 18446744073709551616) 9223372036854775808) = false
  /\ (Z.lxor n 9223372036854775808 <? 9223372036854775808) = false.
Proof.
  intros x n Hx Hn Hs. split.
  - rewrite GzSkW4U.slt_mod. rewrite (GzSeekM.s64_id x), (GzSeekM.s64_id (x + n)) by lia. apply Z.ltb_ge. lia.
  - rewrite <- (Z.mod_small n 18446744073709551616) by lia. rewrite GzSkW4U.slt0r_mod.
    rewrite (GzSeekM.s64_id n) by lia. apply Z.ltb_ge. lia.
Qed.

 
Lemma seek_frame : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (offset whence : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> whence = 0 \/ whence = 1 -> -2^31 <= gz_past g < 2^31 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (whence = SysState.SEEK_SET -> forall (a5' : word),
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 offset) (Z_to_bv 64 0) a3 a4 a5' a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzseek64 + 184)) fc None m
           (seg_rom psegsUS))) ->
  (whence = SysState.SEEK_CUR -> forall (X : Z) (a3' a5' : word),
     SysState.s64 X = SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)) ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 offset) (Z_to_bv 64 X) a3' a4 a5' a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzseek64 + 140)) fc None m
           (seg_rom psegsUS))) ->
   
  -2^63 <= gz_pos g < 2^63 -> 0 <= gz_skip g < 2^63 -> gz_pos g + gz_skip g < 2^63 ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 offset) (Z_to_bv 64 whence) a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzseek64 + 76)) fc None m
                  (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH HW HPa Hc L1 L2 L3 L4 HS HC Hxp Hsk Hsum.
  unfold gz_cells, c4, c8 in Hc.
  destruct HW as [-> | ->].
  -  
    zstep. zstep. brc. zstep. brc.
    apply evt_done. apply HS. reflexivity.
  -  
    zstep. zstep. brc. zstep. brc.
    zstep. rewrite (sx32_small (gz_past g)) by (clear - HPa; lia). zstep. zstep.
    destruct (Z.eq_dec (gz_past g) 0) as [Ep|Ep].
    +  
      rewrite Ep. brc. zstep. zstep. zstep. zstep. zstep.
      destruct (add_chk_ok (gz_pos g) (gz_skip g) Hxp Hsk Hsum) as [A1 A2].
      br_by false ltac:(rewrite A1, A2; vm_compute; reflexivity).
      apply evt_done. eapply HC; [reflexivity |].
      rewrite Ep. cbn [Z.eqb]. reflexivity.
    +  
      br_eq_f K. zstep. zstep. zstep. zstep.
      destruct (add_chk_ok (gz_pos g) 0 Hxp ltac:(lia) ltac:(lia)) as [A1 A2].
      rewrite ?Z.add_0_r in A1.
      br_by true ltac:(rewrite ?Z.add_0_r, A1; vm_compute; reflexivity).
      apply evt_done. eapply HC; [reflexivity |].
      rewrite (proj2 (Z.eqb_neq _ _) Ep). rewrite Z.add_0_r. reflexivity.
Qed.
