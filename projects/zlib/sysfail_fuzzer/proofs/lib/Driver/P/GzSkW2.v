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
Local Ltac bf K := first [br_f K; try clear K | idtac].

 
Lemma seek_checks_ok : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 ->
  (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> (gz_err g = 0 \/ gz_err g = -5) ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall (a3' a5' a6' : word), a3' = Z_to_bv 64 (-1) ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3' (Z_to_bv 64 (gz_mode g)) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzseek64 + 52)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hm He Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc.
  destruct Hm as [Hm|Hm]; destruct He as [He|He]; rewrite Hm in HP; rewrite Hm, He in Hc;
    unfold GZ_READ, GZ_WRITE in *.
  -  
    zstep. zstep. bf B0. zstep. zstep. zstep. zstep. brc. zstep. zstep. zstep. brc.
    zstep. zstep. brc. apply evt_done. apply HP. reflexivity.
  -  
    zstep. zstep. bf B0. zstep. zstep. zstep. zstep. brc. zstep. zstep. zstep. brc.
    zstep. zstep. brc. zstep. zstep. brc. apply evt_done. apply HP. reflexivity.
  -  
    zstep. zstep. bf B0. zstep. zstep. zstep. zstep. brc.
    zstep. zstep. brc. apply evt_done. apply HP. reflexivity.
  -  
    zstep. zstep. bf B0. zstep. zstep. zstep. zstep. brc.
    zstep. zstep. brc. zstep. zstep. brc. apply evt_done. apply HP. reflexivity.
Qed.

 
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

 
Lemma seek_checks_refuse : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> -2^31 <= gz_mode g < 2^31 -> -2^31 <= gz_err g < 2^31 ->
  ~ ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5)) ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall (a1' a2' a3' a4' a5' a6' : word),
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH HMr HEr Hbad Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc. unfold GZ_READ, GZ_WRITE in Hbad.
  zstep. zstep. bf B0. zstep. rewrite (sx32_small (gz_mode g)) by (clear - HMr; lia). zstep. zstep. zstep.
  destruct (Z.eq_dec (gz_mode g) 31153) as [MW|MW].
  -  
    rewrite MW. brc.
    zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia). zstep. br_eq_f B1. zstep. zstep. br_ne_t B2.
    zstep. zstep. apply evt_done. apply HP.
  - br_eq_f B1. zstep. zstep. zstep.
    destruct (Z.eq_dec (gz_mode g) 7247) as [MR|MR].
    +  
      rewrite MR. brc.
      zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia). zstep. br_eq_f B2. zstep. zstep. br_ne_t B3.
      zstep. zstep. apply evt_done. apply HP.
    +  
      br_ne_t B2. zstep. zstep. apply evt_done. apply HP.
Qed.

 
Lemma seek_whence_refuse : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (whence : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 ->
  (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> (gz_err g = 0 \/ gz_err g = -5) ->
  -2^31 <= whence < 2^31 -> whence <> 0 -> whence <> 1 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall (a1' a2' a3' a4' a5' a6' : word),
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 (Z_to_bv 64 whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                        s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hm He HWr HW0 HW1 Hc L1 L2 L3 L4 HP.
  eapply evt_cut; [apply (seek_checks_ok ra sp gp tp t0 t1 t2 s0 s1 a1 (Z_to_bv 64 whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                            s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                            (evt psegsS P) Hp HPH Hm He Hc L1 L2 L3 L4)| intros ms' H'; exact H'].
  intros a3' a5' a6' E3. subst a3'.
  zstep. zstep.
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; unfold bv_ltu in K; rewrite ?unsigned_lit_wrap in K; apply Z.ltb_ge in K; clear - K HWr HW0 HW1; lia ]
  end.
  zstep. zstep. apply evt_done. apply HP.
Qed.
