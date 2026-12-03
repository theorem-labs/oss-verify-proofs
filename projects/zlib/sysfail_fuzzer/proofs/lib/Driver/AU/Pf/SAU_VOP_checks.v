(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition vop_chkSAU (v : vmc) : vmc :=          
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v + 1) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition vop_failSAU (v : vmc) : vmc :=         
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v + 1)
      1 (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).


Local Definition chk_entrySAU (sub : Z) : Z := if sub =? 1 then (addr! (AddrAUS.f_target_run + 0x6f0)) else if sub =? 2 then (addr! (AddrAUS.f_target_run + 0x770)) else if sub =? 3 then (addr! (AddrAUS.f_target_run + 0x72c)) else if sub =? 4 then (addr! (AddrAUS.f_target_run + 0x744)) else if sub =? 5 then (addr! (AddrAUS.f_target_run + 0x710)) else if sub =? 6 then (addr! (AddrAUS.f_target_run + 0x790)) else (addr! (AddrAUS.f_target_run + 0x7b0)).
Section Walks.
  Context {rc : runConstT}.
  Definition VOP_subreturn_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (wz b) (wz 8) (wz b) x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) F (wz (if b =? 8 then (addr! (AddrAUS.f_target_run + 0x6a0)) else if b =? 0 then (addr! (AddrAUS.f_target_run + 0x574)) else (addr! (AddrAUS.f_target_run + 0x6bc)))) fc None m (seg_rom psegsAUS)) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (wz b) x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) F (wz (addr! (AddrAUS.f_target_run + 0x560))) fc None m (seg_rom psegsAUS)).

  Definition VOP_dispatch_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB sub : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x11 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> 0 < sub < 256 -> mv_n_chk v + 1 < 2^64 ->
    VAT psegsAUS m V v -> vmc_wf v -> mem_inv psegsAUS m -> rng RNG V VSIZE ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall m', 8 <= sub -> VAT psegsAUS m' V (vop_chkSAU v) -> munch [(V + 120,V + 128)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (wz (sub - 1)) (wz 6) (wz sub) x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) F (wz (addr! (AddrAUS.f_target_run + 0x760))) fc None m' (seg_rom psegsAUS))) ->
    (forall m', 1 <= sub <= 7 -> VAT psegsAUS m' V (vop_chkSAU v) -> munch [(V + 120,V + 128)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (wz (chk_entrySAU sub)) (wz SAU_VOP_TABLE) (wz sub) x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) F (wz (chk_entrySAU sub)) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (wz sub) x11 (wz sub) x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) F (wz (addr! (AddrAUS.f_target_run + 0x6bc))) fc None m (seg_rom psegsAUS)).

  Definition VOP_unknown_note_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB (wz SAU_FAIL_TAIL) x5 x6 x7 (wz V) (wz (addr! (AddrAUS.p_target_run__760 - 1188))) x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) F (wz AddrAUS.f_dsl_vnote) fc None m (seg_rom psegsAUS)) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) F (wz (addr! (AddrAUS.f_target_run + 0x760))) fc None m (seg_rom psegsAUS)).

  Definition VOP_failed_join_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> mv_n_fail v + 1 < 2^64 ->
    VAT psegsAUS m V v -> vmc_wf v -> mem_inv psegsAUS m -> rng RNG V VSIZE ->
    (forall m' y10, VAT psegsAUS m' V (vop_failSAU v) -> munch [(V + 128, V + 140)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) F (wz SAU_JOIN) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) F (wz SAU_FAIL_TAIL) fc None m (seg_rom psegsAUS)).
  Lemma VOP_subreturnSAU : VOP_subreturn_stmtSAU.
  Proof.
    unfold VOP_subreturn_stmtSAU. intros until x31. intros BR K. unfold lregs0SAU in *.
    assert (MASK : Z.land b 255 = b).
    { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
    zstep. zstep. zstep. zstep. try rewrite MASK.
    destruct (Z.eqb_spec b 8) as [E8|N8].
    - brF_t Br. exact K.
    - brF_f Br. clear Br. zstep. destruct (Z.eqb_spec b 0) as [E0|N0].
      + brF_f Br. exact K.
      + brF_t Br. exact K.
  Qed.
  Lemma VOP_dispatchSAU : VOP_dispatch_stmtSAU.
  Proof.
    unfold VOP_dispatch_stmtSAU. intros until x31. intros VI VB SB B1 V0 WF MI RV RI KU KA.
    unfold lregs0SAU in *. unfold VSIZE in *. pose proof (wf_n_chk v WF) as R3. unfold zu64 in R3.
    pose proof (munch_refl [(V + 120,V + 128)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    vat_open V0. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V1 : VAT psegsAUS mx V (vop_chkSAU v)) by (unfold vop_chkSAU; vat_close; eassumption) end.
    destruct (Z.le_gt_cases sub 7) as [LE|GT].
    - brF_f Br. clear Br.
      assert (C : sub = 1 \/ sub = 2 \/ sub = 3 \/ sub = 4 \/ sub = 5 \/ sub = 6 \/ sub = 7) by lia.
      destruct C as [-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]].
      + zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
      + zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KA; [lia| exact V1| eassumption| eassumption| eassumption].
    - brF_t Br. clear Br. eapply KU; [lia| exact V1| eassumption| eassumption| eassumption].
  Qed.
  Lemma VOP_unknown_noteSAU : VOP_unknown_note_stmtSAU.
  Proof.
    unfold VOP_unknown_note_stmtSAU. intros until x31. intros K. unfold lregs0SAU in *.
    zstep. zstep. zstep. zstep. zstep. unfold SAU_FAIL_TAIL in K. exact K.
  Qed.
  Lemma VOP_failed_joinSAU : VOP_failed_join_stmtSAU.
  Proof.
    unfold VOP_failed_join_stmtSAU. intros until x31. intros VI VB B2 V0 WF MI RV K.
    unfold lregs0SAU in *. unfold VSIZE in *.
    pose proof (wf_n_fail v WF) as R. unfold zu64 in R.
    pose proof (munch_refl [(V + 128,V + 140)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold SAU_FAIL_TAIL. vat_open V0. zstep. zstep. zstep. zstep. zstep.
    unfold SAU_JOIN in K. eapply K; [unfold vop_failSAU; vat_close; eassumption| eassumption| eassumption| eassumption].
  Qed.
End Walks.
