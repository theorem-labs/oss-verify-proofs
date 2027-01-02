(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Abbreviation mem := (word -> option byte).

 
Local Ltac beq_dec :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = false)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_neq; lia)
            | assert (K : bv_eqb x y = true)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_eq; lia) ];
      rewrite K; cbv iota; clear K
  | |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = false)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_neq; lia)
            | assert (K : bv_eqb x y = true)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_eq; lia) ];
      rewrite K; cbv iota; cbn [negb]; clear K
  end.

 
Lemma gzvu_land7_aligned : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof.
  intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8.
Qed.



Lemma gzv_refuse_machineU : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> 0 < p -> p mod 8 = 0 -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_mode g) -> gz_s32 (gz_err g) -> gz_s32 (gz_again g) ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p ->
  mem_inv psegsUS m ->
  (gz_mode g <> GZ_WRITE \/ (gz_err g <> 0 /\ gz_again g = 0)) ->
  (forall (a3' a4' : word) (m' : mem), munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) a1 a2 a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzvprintf) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 Hp P8 Hp2 Hc L1 L2 L3 L4 RM RE RA ST LO0 LOSP SPHI SP16 PSP MI Hcond HP.
  unfold gz_s32 in RM, RE, RA.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. carve_frame 48%nat ST.
  zstep. zstep. zstep. zstep. zstep.
  zstep.
  zstep. beq_dec.
   
  zstep.
  zstep. rewrite (gzvu_land7_aligned (bv_unsigned a0) ltac:(lia) P8).
  zstep. beq_dec.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [EM | NM]; unfold GZ_WRITE in *.
  -  
    destruct Hcond as [Hc0 | [HE HA]]; [exfalso; exact (Hc0 EM) |].
    beq_dec.
    zstep. zstep. beq_dec.
    zstep. zstep. beq_dec.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp).
    zstep. apply evt_done.
    replace (Z_to_bv 64 (bv_unsigned sp - 48 + 48)) with sp
      by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
          unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
    eapply HP; [exact MU | exact WM | exact MI | exact ST].
  -  
    beq_dec.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp).
    zstep. apply evt_done.
    replace (Z_to_bv 64 (bv_unsigned sp - 48 + 48)) with sp
      by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
          unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
    eapply HP; [exact MU | exact WM | exact MI | exact ST].
Qed.
