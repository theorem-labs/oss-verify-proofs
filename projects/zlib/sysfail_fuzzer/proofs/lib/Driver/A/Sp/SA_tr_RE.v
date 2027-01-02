(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Ltac kfix_tS K E :=
  replace (if _ =? _ then SA_X else SA_REPEAT_HEAD) with SA_X in K by (rewrite (proj2 (Z.eqb_eq _ _) E); reflexivity).
#[local] Ltac kfix_fS K N :=
  replace (if _ =? _ then SA_X else SA_REPEAT_HEAD) with SA_REPEAT_HEAD in K by (rewrite (proj2 (Z.eqb_neq _ _) N); reflexivity).
#[local] Ltac swrap_fixS :=
  try (match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia end).

Section TrRE.
Context {rc : runConstT}.



Lemma SA_tr_RE : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB af rl rep : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= V -> V + VSIZE <= S1 -> VAT psegsAS m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegsAS m ->
  0 <= S1 -> S1 + 512 <= 2^64 -> rng RNG S1 480 ->
  rw_cells psegsAS m (S1 + 112) [C8 (Z_to_bv 64 af)] ->
  rw_cells psegsAS m (S1 + 232) [C8 (Z_to_bv 64 rl)] -> rw_cells psegsAS m (S1 + 320) [C8 (Z_to_bv 64 rep)] ->
  0 <= af < 2^64 -> 0 <= rl < 2^64 -> 0 <= rep < 2^30 ->
  (forall (m' : word -> option byte),
     VAT psegsAS m' V v ->
     rw_cells psegsAS m' (S1 + 112) [C8 (Z_to_bv 64 (if mv_failed v =? 0 then af else 1))] ->
     munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (rep + 1)) (Z_to_bv 64 rl) (Z_to_bv 64 rep)
                    x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
           F (Z_to_bv 64 (if rep =? rl then SA_X else SA_REPEAT_HEAD)) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_RE) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros VI VS1 V0 WF RV MI S10 S1B RS SLF SLL SLR AFB RLB RPB K. unfold lregs0S in *. unfold VSIZE in *.
  pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  pose proof (wf_failed v WF) as R1. unfold zi31 in R1.
  unfold SA_RE. vat_open V0.
   
  zstep. rewrite (sx32_small (mv_failed v)) by lia. zstep.
  destruct (Z.eq_dec (mv_failed v) 0) as [F0|F1].
  - brF_t Br. clear Br.
     
    zstep. zstep. zstep. zstep. swrap_fixS.
    destruct (Z.eq_dec rep rl) as [E|N].
    + brF_t Br. clear Br. kfix_tS K E. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite F0. cbn [Z.eqb]. exact SLF.
    + brF_f Br. clear Br. zstep. kfix_fS K N. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite F0. cbn [Z.eqb]. exact SLF.
  - brF_f Br. clear Br.
     
    zstep. zstep.
    zstep. zstep. zstep. zstep. swrap_fixS.
    destruct (Z.eq_dec rep rl) as [E|N].
    + brF_t Br. clear Br. kfix_tS K E. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite (proj2 (Z.eqb_neq _ _) F1). eassumption.
    + brF_f Br. clear Br. zstep. kfix_fS K N. eapply K; [vat_close; exact V0| | exact MU| exact WM| exact MI].
      rewrite (proj2 (Z.eqb_neq _ _) F1). eassumption.
Qed.
End TrRE.
