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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition SA_V_SNAP0 : Z := (addr! (AddrAS.f_target_run + 0x7dc)).
Definition SA_V_ALLOCS0 : Z := (addr! (AddrAS.f_target_run + 0x918)).
Definition SA_V_CHK0 : Z := (addr! (AddrAS.f_target_run + 0x934)).



Definition fregsS (GP SPE S1 V FB : Z) (v : vmc) (b : Z)
    (x1 x5 x6 x7 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) : bvmap 5 word :=
  lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 8) (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 b) (Z_to_bv 64 (mv_frame_end v))
          (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v + 1)) x16 x17 x19 x20 x21 x28 x29 x30 x31.

Section TrVF.
Context {rc : runConstT}.



Lemma SA_tr_VF : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v : vmc)
    (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= V -> V + VSIZE <= 2^64 ->
  VAT psegsAS m V v -> vmc_wf v -> mem_inv psegsAS m -> rng RNG V VSIZE ->
  u8ro psegsAS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v ->
  mv_pc v < mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  shz0 psegsAS m (mv_prog v) (mv_prog_len v) -> amem_rng (mv_prog v) (mv_prog_len v) ->
  rng RNG (mv_prog v) (mv_prog_len v) ->
  rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
  (mv_prog v + mv_prog_len v <= V \/ V + VSIZE <= mv_prog v) ->
  (shadow_of (mv_prog v) + Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) <= V \/ V + VSIZE <= shadow_of (mv_prog v)) ->
   
  (forall (m' : word -> option byte), zbyte_at payload (mv_pc v) = 8 ->
     VAT psegsAS m' V (set_pc v (mv_pc v + 1)) -> munch [(V + 16, V + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q (MS (fregsS GP SPE S1 V FB v 8 x1 x5 x6 x7 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                               F (Z_to_bv 64 SA_V_ALLOCS0) fc None m' (seg_rom psegsAS))) ->
   
  (forall (m' : word -> option byte), zbyte_at payload (mv_pc v) = 0 ->
     VAT psegsAS m' V (set_pc v (mv_pc v + 1)) -> munch [(V + 16, V + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q (MS (fregsS GP SPE S1 V FB v 0 x1 x5 x6 x7 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                               F (Z_to_bv 64 SA_V_SNAP0) fc None m' (seg_rom psegsAS))) ->
   
  (forall (m' : word -> option byte), zbyte_at payload (mv_pc v) <> 8 -> zbyte_at payload (mv_pc v) <> 0 ->
     VAT psegsAS m' V (set_pc v (mv_pc v + 1)) -> munch [(V + 16, V + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q (MS (fregsS GP SPE S1 V FB v (zbyte_at payload (mv_pc v)) x1 x5 x6 x7 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                               F (Z_to_bv 64 SA_V_CHK0) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            F (Z_to_bv 64 SA_VOP_HEAD) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros VI VB V0 WF MI RV PB PL PCL FEL SZP RP FP FPS SEPP SEPS K1 K2 K3.
  unfold fregsS, lregs0S in *. unfold VSIZE in *.
  assert (IH0 : 0 <= AddrAS.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
  pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
  assert (PPB : mv_prog v + mv_prog_len v <= 2^47) by (unfold amem_rng, HIGHMEM_LO, SHB in RP; lia).
  assert (DJ : forall A k, (A + k <= V + 16 \/ V + 24 <= A) -> disjoint_from [(V + 16, V + 24)] A k)
    by (intros A k H; cbn; split; [lia| exact I]).
  unfold SA_VOP_HEAD. vat_open V0.
   
  zstep. zstep. zstep.
  brF_t KB. clear KB.
  zstep.
  brF_f KB. clear KB.
   
  zstep. zstep. zstep.
   
  set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
  assert (NPB : Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP).
  { unfold NP, nshz. rewrite Z2Nat.id; [lia|].
    pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
  pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M1.
  pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2.
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
    assert (PB1 : u8ro psegsAS mk (mv_prog v) payload)
      by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
    assert (SZ1 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
      by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]])
  end.
  unfold shadow_of, SHB in SZ1. pose proof FPS as FPSr. unfold shadow_of, SHB in FPSr.
   
  zstep. zstep. zstep.
  unfold SHB.
  A_u16.shz_rd SZ1 (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
  zstep. zstep. if_false.
   
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB1 NB ltac:(lia) eq_refl) as RB.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR.
  zstep. zstep. zstep. rewrite <- ZB.
  destruct (Z.eqb_spec (zbyte_at payload (mv_pc v)) 8) as [B8|NB8].
  - brF_t KB. clear KB. rewrite B8.
    eapply K1; [exact B8| vat_close; eassumption| eassumption| eassumption| eassumption].
  - brF_f KB. clear KB.
     
    zstep.
    destruct (Z.eqb_spec (zbyte_at payload (mv_pc v)) 0) as [B0|NB0].
    + brF_f KB. clear KB. rewrite B0.
      eapply K2; [exact B0| vat_close; eassumption| eassumption| eassumption| eassumption].
    + brF_t KB. clear KB.
      eapply K3; [exact NB8| exact NB0| vat_close; eassumption| eassumption| eassumption| eassumption].
Qed.
End TrVF.
