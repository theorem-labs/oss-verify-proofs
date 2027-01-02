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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CompareLiveLoopA.
Section Live.
  Context {rc : runConstT}.
  Lemma walk : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x12 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    vop_ctxSA F RNG v payload m ->
    let kind := zbyte_at payload (mv_pc v) in let want := zbyte_at payload (mv_pc v + 1) in
    (forall y10 : word, mv_frame_end v - mv_pc v < 2 ->
       ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz AddrAS.d_dsl____str__15) x12 (wz (mv_frame_end v))
                                       (wz (mv_pc v - 1)) (wz (mv_pc v)) x16 x17 x19 x20 (wz 1) x28 x29 x30 x31)
                           FR (wz SA_K_NOTE_FAIL) fc None m (seg_rom psegsAS))) ->
    (forall (y10 y13 y14 : word) (m' : word -> option byte), 2 <= mv_frame_end v - mv_pc v -> 64 < kind ->
       VAT psegsAS m' (V_A F) (set_pc v (mv_pc v + 2)) -> munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz AddrAS.d_dsl____str__16) (wz kind) y13 y14 (wz (mv_pc v))
                                       x16 x17 (wz want) x20 (wz 1) x28 x29 x30 x31)
                           FR (wz SA_K_NOTE_FAIL2) fc None m' (seg_rom psegsAS))) ->
    (forall (y10 y13 y14 : word) (m' : word -> option byte), 2 <= mv_frame_end v - mv_pc v -> kind <= 64 ->
       VAT psegsAS m' (V_A F) (set_pc v (mv_pc v + 2)) -> munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       let got := CompareLiveLoopA.count kind (mv_h v) in
       ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz AddrAS.d_dsl____str__17) (wz kind) y13 y14
            (wz (if want =? got then AddrAS.d_dsl____str__7 else AddrAS.d_dsl____str__8)) x16 x17
            (wz want) (wz got) (wz 1) x28 x29 x30 x31)
            FR (wz SA_K_LINE2) fc None m' (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 (wz (mv_prog v)) x12 (wz (mv_frame_end v))
                                    (wz (mv_pc v - 1)) (wz (mv_pc v)) x16 x17 x19 x20 x21 x28 x29 x30 x31)
                        FR (wz SA_V_stmts.SA_V_LIVE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros (VI & VB & V8 & V0 & WF & MI & RV & PB & PL & PCFE & FEL & SZP & AMP & RP & FPS & SEPP & SEPS & SZV & FVS & SVD & _).
    cbv zeta. intros K1 K2 K3.
    unfold lregsSA in *. unfold VSIZE in *.
    pose proof (munch_refl [(V_A F + 16, V_A F + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    unfold zu64 in R1, R2, R3, R4. unfold NHANDLES in HL.
    unfold SA_V_stmts.SA_V_LIVE.
    zstep. zstep.
    destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 2) as [LT|GE].
    { brF_f Br. clear Br. zstep. zstep. zstep. zstep. apply (K1 _ LT). }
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
    zstep. brF_f Br. clear Br. zstep. zstep. zstep.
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
    zstep. cbn beta. rewrite <- ZBs. zstep.
    zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
    replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in V0 |- * by lia.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (PB2 : u8ro psegsAS mk (mv_prog v) payload)
        by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
      assert (SZ2 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
        by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]]);
      assert (V2 : VAT psegsAS mk (V_A F) (set_pc v (mv_pc v + 2))) by (unfold set_pc; vat_close; exact V0)
    end.
    unfold shadow_of, SHB in SZ2.
    pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 1)) ltac:(lia) ltac:(lia)) as M1b.
    pose proof (shr3_mono (mv_prog v + (mv_pc v + 1)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2b.
    zstep. zstep. unfold SHB.
    A_u16.shz_rd SZ2 (Z.shiftr (mv_prog v + (mv_pc v + 1)) 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
    pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB2 NB1 ltac:(lia) eq_refl) as RB1.
    pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
    zstep. zstep. cbn beta. rewrite <- ZB1. zstep.
    zstep. zstep.
    destruct (Z_le_gt_dec (zbyte_at payload (mv_pc v)) 64) as [valid|invalid].
    2: { brF_f Br. clear Br. zstep. zstep. zstep.
         eapply K2; [lia|lia|exact V2|exact MU|exact WM|eassumption]. }
    brF_t Br. clear Br. zstep. zstep.
    pose proof V2 as rows.
    apply (proj1 (VAT_hsplit psegsAS _ (V_A F) (set_pc v (mv_pc v+2)) HL)) in rows as (_ & rows & _).
    cbn [mv_h set_pc] in rows.
    eapply (CompareLiveLoopA.run F SPE RNG _ _ FR fc _ _ _ _ _ _ _ _ _ _ _ _ _
      (zbyte_at payload (mv_pc v)) (mv_h v)); [lia|exact VI|exact VB|exact RV|eassumption
        |rewrite HL; unfold NHANDLES; cbn; lia|lia|rewrite HL; unfold NHANDLES; cbn; lia|exact HWF
        |rewrite HL; unfold NHANDLES; cbn; lia|exact rows|].
    intros y10 y11 y13 y14. rewrite Z.add_0_l. unfold lregsSA.
    assert (got_range : 0 <= CompareLiveLoopA.count (zbyte_at payload (mv_pc v)) (mv_h v) <= 16).
    { pose proof (CompareLiveLoopA.count_range (zbyte_at payload (mv_pc v)) (mv_h v)) as bounded.
      rewrite HL in bounded. exact bounded. }
    zstep. destruct (Z.eqb_spec (zbyte_at payload (mv_pc v+1))
                (CompareLiveLoopA.count (zbyte_at payload (mv_pc v)) (mv_h v))) as [pass|fail].
    - brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. eapply K3; [lia|lia|exact V2|exact MU|exact WM|eassumption].
    - brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. eapply K3; [lia|lia|exact V2|exact MU|exact WM|eassumption].
  Qed.
End Live.
