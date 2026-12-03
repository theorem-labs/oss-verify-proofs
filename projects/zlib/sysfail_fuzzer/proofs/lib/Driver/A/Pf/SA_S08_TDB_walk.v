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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TrTDB.
Context {rc : runConstT}.

 
Lemma SA_tr_TD2_call : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB i : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x28 x29 x30 x31 : word),
  ExecF.evtF psegsAS RNG Q
    (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TD2_TAIL) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 i) x12 x13 x14 x15 x16 x17
                 x19 (Z_to_bv 64 i) x21 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_DSL_HCLEAR) fc None m (seg_rom psegsAS)) ->
  ExecF.evtF psegsAS RNG Q
    (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 (Z_to_bv 64 i) x21 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_TD2_STEP) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros K.
  unfold lregs0S, SA_TD2_STEP, SA_TD2_TAIL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_DSL_HCLEAR in *.
  zstep. zstep. zstep.
  eapply K.
Qed.



Lemma SA_tr_TD1_call : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB k i : Z) (v : vmc)
    (kd p n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= V -> V + VSIZE <= S1 -> VAT psegsAS m V v -> vmc_wf v -> ExecF.rng RNG V VSIZE ->
  mem_inv psegsAS m ->
  0 <= i < 16 -> nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> 1 <= k <= 64 ->
  (kd <> k -> forall y10 : word,
     ExecF.evtF psegsAS RNG Q
       (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 k) (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x28 x29 x30 x31)
           F (Z_to_bv 64 SA_TD_ITAIL) fc None m (seg_rom psegsAS))) ->
  (kd = k ->
     ExecF.evtF psegsAS RNG Q
       (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TD_ITAIL) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 i) x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 k) (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x28 x29 x30 x31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_DSL_HCLEAR) fc None m (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 k) (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x28 x29 x30 x31)
        F (Z_to_bv 64 SA_TD_ISTEP) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI IR NTH KR KA KB.
  unfold lregs0S in *. unfold SA_TD_ISTEP, SA_TD_ITAIL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_DSL_HCLEAR in *.
  unfold VSIZE in VB, RV.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof V0 as V1.
  apply (proj1 (VAT_hsplit psegsAS m V v HL)) in V1. destruct V1 as (VLO1 & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsAS m (V + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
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
