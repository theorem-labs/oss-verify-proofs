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

 
Definition SAU_HCLEAR : Z := (addr! (AddrAUS.f_dsl_hclear + 0)).

Section TrTDB.
Context {rc : runConstT}.

 
Lemma SAU_tr_TD2_call : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE V FB i : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 : word),
  ExecF.evtF psegsAUS RNG Q
    (MS (lregs0SAU SP GP SPE V FB (Z_to_bv 64 SAU_TD2_TAIL) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 i) x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 i) x22 x24 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_HCLEAR) fc None m (seg_rom psegsAUS)) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i) x22 x24 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_TD2_STEP) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros K. unfold lregs0SAU, SAU_TD2_STEP, SAU_TD2_TAIL, SAU_HCLEAR in *.
  zstep. zstep. zstep.
  eapply K.
Qed.



Lemma SAU_tr_TD1_call : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE V FB k i : Z) (v : vmc)
    (kd p n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= V -> V + VSIZE <= SP -> VAT psegsAUS m V v -> vmc_wf v -> ExecF.rng RNG V VSIZE ->
  mem_inv psegsAUS m ->
  0 <= i < 16 -> nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> 1 <= k <= 64 ->
  (kd <> k -> forall y10 : word,
     ExecF.evtF psegsAUS RNG Q
       (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 (V + 192 + 24 * i)) x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_TD_ITAIL) fc None m (seg_rom psegsAUS))) ->
  (kd = k ->
     ExecF.evtF psegsAUS RNG Q
       (MS (lregs0SAU SP GP SPE V FB (Z_to_bv 64 SAU_TD_ITAIL) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 i) x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 (V + 192 + 24 * i)) x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_HCLEAR) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 (V + 192 + 24 * i)) x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_TD_ISTEP) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI IR NTH KR KA KB.
  unfold lregs0SAU in *. unfold SAU_TD_ISTEP, SAU_TD_ITAIL, SAU_HCLEAR in *.
  unfold VSIZE in VB, RV.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof V0 as V1.
  apply (proj1 (VAT_hsplit psegsAUS m V v HL)) in V1. destruct V1 as (VLO1 & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsAUS m (V + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  remember (V + 192 + 24 * i) as hA eqn:EhA.
   
  zstep. rewrite (sx32_small kd) by lia. zstep.
  destruct (Z.eq_dec kd k) as [EK|NK].
  2:{ brF_t Br. clear Br. apply (KA NK). }
  brF_f Br. clear Br. subst kd.
   
  zstep. zstep. zstep.
  apply (KB eq_refl).
Qed.
End TrTDB.
