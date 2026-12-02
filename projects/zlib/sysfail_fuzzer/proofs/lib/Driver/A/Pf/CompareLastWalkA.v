(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Last.
  Context {rc : runConstT}.

  Lemma walk : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x12 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    vop_ctxSA F RNG v payload m ->
    let want := zbyte_at payload (mv_pc v) in
    let got := mv_last_rc v in
    let post mn := VAT psegsAS mn (V_A F) (set_pc v (mv_pc v + 1)) /\
      munch [(V_A F + 16, V_A F + 24)] m mn /\ wmono psegsAS m mn /\ mem_inv psegsAS mn in
    (forall y10, mv_frame_end v = mv_pc v ->
      ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz AddrAS.d_dsl____str__12) x12 (wz (mv_frame_end v))
        (wz (mv_pc v - 1)) (wz (mv_pc v)) x16 x17 x19 x20 (wz 1) x28 x29 x30 x31)
        FR (wz SA_K_NOTE_FAIL) fc None m (seg_rom psegsAS))) ->
    (forall y14 mn, mv_pc v < mv_frame_end v -> 4 <= want -> post mn ->
      ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 (wz (V_A F)) (wz AddrAS.d_dsl____str__13) (wz want)
        (wz (mv_frame_end v)) y14 (wz (mv_pc v)) x16 x17 x19 (wz want) (wz 1) x28 x29 x30 x31)
        FR (wz SA_K_NOTE_CALL2) fc None mn (seg_rom psegsAS))) ->
    (forall y10 mn, mv_pc v < mv_frame_end v -> want < 4 -> post mn ->
      ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz AddrAS.d_dsl____str__14) x12 (wz (mv_frame_end v))
        (wz (if want =? got then AddrAS.d_dsl____str__7 else AddrAS.d_dsl____str__8)) (wz (mv_pc v))
        x16 x17 (wz got) (wz want) (wz 1) x28 x29 x30 x31)
        FR (wz SA_K_LINE) fc None mn (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 (wz (mv_prog v)) x12 (wz (mv_frame_end v))
        (wz (mv_pc v - 1)) (wz (mv_pc v)) x16 x17 x19 x20 x21 x28 x29 x30 x31)
        FR (wz SA_V_stmts.SA_V_LAST) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros (VI & VB & V8 & V0 & WF & MI & RV & PB & PL & PCFE & FEL & SZP & AMP & RP & FPS & SEPP & SEPS & _).
    cbv zeta. intros short unknown line.
    unfold lregsSA in *. unfold VSIZE in *.
    pose proof (munch_refl [(V_A F + 16, V_A F + 24)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2.
    pose proof (wf_prog v WF) as R3. pose proof (wf_prog_len v WF) as R4.
    pose proof (wf_last_rc v WF) as RG. unfold zu64, zi31 in *.
    unfold SA_V_stmts.SA_V_LAST. zstep.
    destruct (Z.eq_dec (mv_frame_end v) (mv_pc v)) as [same|remaining].
    { brF_f Br. clear Br. zstep. zstep. zstep. zstep. apply short. exact same. }
    brF_t Br. clear Br.
    assert (IH0 : 0 <= AddrAS.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
    assert (PPB : mv_prog v + mv_prog_len v <= 2^47) by (unfold amem_rng, HIGHMEM_LO, SHB in AMP; lia).
    assert (DJ : forall A k, (A + k <= V_A F + 16 \/ V_A F + 24 <= A) -> disjoint_from [(V_A F + 16, V_A F + 24)] A k)
      by (intros A k H; cbn; split; [lia| exact I]).
    set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
    assert (NPB : Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP).
    { unfold NP, nshz. rewrite Z2Nat.id; [lia|].
      pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
    pose proof FPS as FPSr. unfold shadow_of, SHB in FPSr.
    vat_open V0.
    zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep.
    replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in V0 |- * by lia.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (PB1 : u8ro psegsAS mk (mv_prog v) payload)
        by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
      assert (SZ1 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
        by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]])
    end.
    unfold shadow_of, SHB in SZ1.
    pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M1a.
    pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2a.
    zstep. zstep. unfold SHB.
    A_u16.shz_rd SZ1 (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bs & NBs & ZBs).
    pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v) bs (wa (mv_prog v + mv_pc v)) PB1 NBs ltac:(lia) eq_refl) as RDs.
    pose proof (zbyte_at_range payload (mv_pc v)) as BRs.
    zstep. cbn beta. rewrite <- ZBs.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mn _) =>
      assert (V1 : VAT psegsAS mn (V_A F) (set_pc v (mv_pc v + 1)))
        by (unfold set_pc; vat_close; exact V0)
    end.
    zstep. zstep. destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 4) as [known|bad].
    2: { brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep.
         eapply unknown; [lia|lia|]. split; [exact V1|]. split; [exact MU|]. split; [exact WM|assumption]. }
    brF_t Br. clear Br. zstep. zstep. rewrite (sx32_small (mv_last_rc v)) by lia. zstep.
    destruct (Z.eqb_spec (zbyte_at payload (mv_pc v)) (mv_last_rc v)) as [pass|fail].
    - brF_t Br. clear Br. zstep. zstep. zstep. zstep.
      eapply line; [lia|lia|]. split; [exact V1|]. split; [exact MU|]. split; [exact WM|assumption].
    - brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep.
      eapply line; [lia|lia|]. split; [exact V1|]. split; [exact MU|]. split; [exact WM|assumption].
  Qed.
End Last.
