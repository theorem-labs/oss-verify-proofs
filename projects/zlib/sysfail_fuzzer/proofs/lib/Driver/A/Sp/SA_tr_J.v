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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Definition lregs0S (GP SPE S1 V FB : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
      (Z_to_bv 64 SHB) x19 x20 x21 (Z_to_bv 64 SA_FNV_BASIS) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V)
      (Z_to_bv 64 (V + 192)) (Z_to_bv 64 1) x28 x29 x30 x31.
 
Definition lregs0Sj (GP SPE S1 V FB : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
      (Z_to_bv 64 SHB) x19 x20 x21 (Z_to_bv 64 SA_FNV_BASIS) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V)
      (Z_to_bv 64 (V + 192)) x27 x28 x29 x30 x31.

 
Lemma slregsSA_lregs0S : forall GP SPE S1 FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31,
  slregsSA S1 SPE SHB (shadow_of FB) FB x1 (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
           x19 x20 x21 x28 x29 x30 x31
  = lregs0S GP SPE S1 (FB + SA_V_OFF) FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31.
Proof.
  intros. unfold slregsSA, lregs0S, SA_VH_END, SA_VH_OFF, SA_V_OFF.
  replace (FB + 608) with (FB + 32 + 576) by lia. replace (FB + 224) with (FB + 32 + 192) by lia. reflexivity.
Qed.

Section TrJ.
Context {rc : runConstT}.

Lemma SA_tr_J : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x27 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= V -> V + VSIZE <= 2^64 ->
  VAT psegsAS m V v -> vmc_wf v -> mem_inv psegsAS m -> rng RNG V VSIZE ->
   
  (forall (m' : word -> option byte), mv_frame_end v < mv_prog_len v ->
     VAT psegsAS m' V (set_pc v (mv_frame_end v)) -> munch [(V + 16, V + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_prog_len v)) (Z_to_bv 64 (mv_frame_end v))
                                   x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_LOOP_HEAD) fc None m' (seg_rom psegsAS))) ->
   
  (forall (m' : word -> option byte), mv_prog_len v <= mv_frame_end v ->
     VAT psegsAS m' V (set_pc v (mv_frame_end v)) -> munch [(V + 16, V + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_prog_len v)) (Z_to_bv 64 (mv_frame_end v))
                                   x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_TD_HEAD) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0Sj GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x27 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_JOIN) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros VI VB V0 WF MI RV K1 K2. unfold lregs0S, lregs0Sj in *. unfold VSIZE in *.
  assert (IH0 : 0 <= AddrAS.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
  pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  pose proof (wf_prog_len v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  unfold SA_JOIN. vat_open V0.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v) (mv_prog_len v)) as [LT|GE].
  - brF_t K. clear K.
    eapply K1; [exact LT| vat_close; eassumption| eassumption| eassumption| eassumption].
  - brF_f K. clear K. zstep.
    eapply K2; [exact GE| vat_close; eassumption| eassumption| eassumption| eassumption].
Qed.

 
Lemma SA_tr_L0x : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegsAS m V v -> vmc_wf v -> rng RNG V VSIZE ->
  mv_step_max v <= mv_budget v ->
  Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v))
                x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_UNREACHED) fc None m (seg_rom psegsAS)) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_LOOP_HEAD) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros VI VB V0 WF RV LE KQ. unfold lregs0S in *. unfold VSIZE in *.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. unfold zu64 in R1, R2.
  unfold SA_LOOP_HEAD, SA_UNREACHED in *. vat_open V0.
   
  zstep. zstep. zstep.
  brF_t K. clear K. apply ExecF.evtF_done. exact KQ.
Qed.
End TrJ.
