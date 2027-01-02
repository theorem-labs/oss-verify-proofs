(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac kfix_t K E :=
  replace (if _ =? _ then SAU_X else SAU_REPEAT_HEAD) with SAU_X in K by (rewrite (proj2 (Z.eqb_eq _ _) E); reflexivity).
Local Ltac kfix_f K N :=
  replace (if _ =? _ then SAU_X else SAU_REPEAT_HEAD) with SAU_REPEAT_HEAD in K
    by (rewrite (proj2 (Z.eqb_neq _ _) N); reflexivity).
Local Ltac swrap_fix :=
  try (match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia end).

Section TrRE.
Context {rc : runConstT}.

Lemma SAU_tr_RE : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE V FB af rl rep : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= V -> V + VSIZE <= SP -> VAT psegsAUS m V v -> vmc_wf v -> ExecF.rng RNG V VSIZE ->
  mem_inv psegsAUS m ->
  0 <= SP -> SP + 272 <= 2^64 -> ExecF.rng RNG SP 272 ->
  rw_cells psegsAUS m (SP + 72) [C8 (Z_to_bv 64 af)] ->
  rw_cells psegsAUS m (SP + 168) [C8 (Z_to_bv 64 rl)] -> rw_cells psegsAUS m (SP + 264) [C8 (Z_to_bv 64 rep)] ->
  0 <= af < 2^64 -> 0 <= rl < 2^64 -> 0 <= rep < 2^30 ->
  (forall (m' : word -> option byte),
     VAT psegsAUS m' V v ->
     rw_cells psegsAUS m' (SP + 72) [C8 (Z_to_bv 64 (if mv_failed v =? 0 then af else 1))] ->
     munch [(SP + 72, SP + 80)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 (rep + 1)) (Z_to_bv 64 rl) (Z_to_bv 64 rep)
                      x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
           F (Z_to_bv 64 (if rep =? rl then SAU_X else SAU_REPEAT_HEAD)) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_RE) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 S1B RS SLF SLL SLR AFB RLB RPB K. unfold lregs0SAU in *.
  unfold VSIZE in *.
  pose proof (munch_refl [(SP + 72, SP + 80)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (wf_failed v WF) as R1. unfold zi31 in R1.
  unfold SAU_RE. vat_open V0.
   
  zstep. rewrite (sx32_small (mv_failed v)) by lia. zstep.
  destruct (Z.eq_dec (mv_failed v) 0) as [F0|F1].
  - brF_t Br. clear Br.
     
    zstep. zstep. zstep. zstep. swrap_fix.
    destruct (Z.eq_dec rep rl) as [E|N].
    + brF_f Br. clear Br. kfix_t K E. unfold SAU_X in K.
      eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite F0. cbn [Z.eqb]. exact SLF.
    + brF_t Br. clear Br. kfix_f K N. unfold SAU_REPEAT_HEAD in K.
      eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite F0. cbn [Z.eqb]. exact SLF.
  - brF_f Br. clear Br.
     
    zstep. zstep.
    zstep. zstep. zstep. zstep. swrap_fix.
    destruct (Z.eq_dec rep rl) as [E|N].
    + brF_f Br. clear Br. kfix_t K E. unfold SAU_X in K.
      eapply K; [vat_close; exact V0| | eassumption| eassumption| eassumption].
      rewrite (proj2 (Z.eqb_neq _ _) F1). eassumption.
    + brF_t Br. clear Br. kfix_f K N. unfold SAU_REPEAT_HEAD in K.
      eapply K; [vat_close; exact V0| | eassumption| eassumption| eassumption].
      rewrite (proj2 (Z.eqb_neq _ _) F1). eassumption.
Qed.
End TrRE.
