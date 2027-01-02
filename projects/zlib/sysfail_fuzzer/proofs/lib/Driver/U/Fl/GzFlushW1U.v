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
Local Ltac bf K := first [br_f K; try clear K | idtac].
 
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

 
Lemma land7_alignedU : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof.
  intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8.
Qed.



Lemma flush_refuseU : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> p mod 8 = 0 ->
  -2^31 <= gz_mode g < 2^31 -> -2^31 <= gz_err g < 2^31 -> -2^31 <= gz_again g < 2^31 ->
  gz_mode g <> GZ_WRITE \/ (gz_err g <> 0 /\ gz_again g = 0) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p ->
  mem_inv psegsUS m ->
  (forall (a2' a3' a4' : word) (m' : mem),
     stk psegsUS m' lo (bv_unsigned sp) ->
     munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) a1 a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzflush) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH P8 HMr HEr HAr Hbad Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI HP.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold gz_cells, c4, c8 in Hc. unfold GZ_WRITE in Hbad.
   
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep.
   
  zstep. zstep. zstep. bf B0.
   
  zstep. rewrite (land7_alignedU p ltac:(lia) P8).
  zstep. first [br_f G; try clear G | if_false | brc].
   
  zstep. rewrite (sx32_small (gz_mode g)) by (clear - HMr; lia). zstep. zstep. zstep.
  destruct (Z.eq_dec (gz_mode g) 31153) as [MW|MW].
  - rewrite MW. brc. destruct Hbad as [Hbad|(HE & HA)]; [exfalso; exact (Hbad MW)|].
     
    zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia). zstep. br_eq_f B1.
    zstep. rewrite (sx32_small (gz_again g)) by (clear - HAr; lia). rewrite HA. zstep. brc.
     
    zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
    apply evt_done. eapply HP; [exact ST | exact MU | exact WM | exact MI |].
    unfold gz_cells, c4, c8. exact Hc.
  - br_ne_t B1.
     
    zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
    apply evt_done. eapply HP; [exact ST | exact MU | exact WM | exact MI |].
    unfold gz_cells, c4, c8. exact Hc.
Qed.

 
Lemma flush_to_errorU : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> p mod 8 = 0 ->
  -2^31 <= gz_mode g < 2^31 -> -2^31 <= gz_err g < 2^31 -> -2^31 <= gz_again g < 2^31 ->
  gz_mode g = GZ_WRITE -> (gz_err g = 0 \/ gz_again g <> 0) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p ->
  mem_inv psegsUS m ->
  (forall (a3' a4' : word) (m' : mem) (j : list byte),
     rw_cells psegsUS m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
     stk psegsUS m' lo (bv_unsigned sp + -32) ->
     munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzflush + 92)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) a1
                (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_error) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzflush) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH P8 HMr HEr HAr HM HOK Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI HP.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold gz_cells, c4, c8 in Hc. rewrite HM in Hc. unfold GZ_WRITE in *.
   
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep.
   
  zstep. zstep. zstep. bf B0.
   
  zstep. rewrite (land7_alignedU p ltac:(lia) P8).
  zstep. first [br_f G; try clear G | if_false | brc].
   
  zstep. zstep. zstep. zstep. brc.
   
  zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia). zstep.
  destruct (Z.eq_dec (gz_err g) 0) as [E0|E0].
  - rewrite E0. brc.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP; [exact FR | exact ST | exact MU | exact WM | exact MI |].
    unfold gz_cells, c4, c8. rewrite HM. unfold GZ_WRITE. exact Hc.
  - destruct HOK as [HOK|HOK]; [contradiction|].
     
    br_eq_f B1. zstep. rewrite (sx32_small (gz_again g)) by (clear - HAr; lia). zstep. br_eq_f B2.
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP; [exact FR | exact ST | exact MU | exact WM | exact MI |].
    unfold gz_cells, c4, c8. rewrite HM. unfold GZ_WRITE. exact Hc.
Qed.
