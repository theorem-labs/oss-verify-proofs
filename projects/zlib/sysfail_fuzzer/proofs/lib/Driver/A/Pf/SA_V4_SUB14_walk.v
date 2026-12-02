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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition SA_W_COUNT : Z := (addr! (AddrAS.f_target_run + 0x9d4)).
Definition SA_FMT_COUNT_SHORT : Z := AddrAS.d_dsl____str__9.
Definition SA_FMT_COUNT_UNKNOWN : Z := AddrAS.d_dsl____str__10.
Definition SA_FMT_COUNT : Z := AddrAS.d_dsl____str__11.
 

Lemma land_ones64SA : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma lor_shl8A : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 -> Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite land_ones64SA, Z.shiftl_mul_pow2 by lia. change (2^8) with 256. rewrite Z.mod_small by lia.
  replace (hi * 256) with (hi * 2^8) by reflexivity. rewrite (lor_pow2 8 lo hi) by (cbn; lia). cbn. lia.
Qed.
Lemma lor_shl16A : forall lo hi, 0 <= lo < 65536 -> 0 <= hi < 65536 -> Z.lor lo (Z.land (Z.shiftl hi 16) 18446744073709551615) = lo + 65536 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite land_ones64SA, Z.shiftl_mul_pow2 by lia. change (2^16) with 65536. rewrite Z.mod_small by lia.
  rewrite Z.lor_comm. replace (hi * 65536) with (hi * 2^16) by reflexivity. rewrite (lor_pow2 16 lo hi) by (cbn; lia). cbn. lia.
Qed.
Definition u32_atA (payload : list byte) (pc : Z) : Z :=
  zbyte_at payload pc + 256 * zbyte_at payload (pc + 1) + 65536 * (zbyte_at payload (pc + 2) + 256 * zbyte_at payload (pc + 3)).
Lemma u32_atA_range : forall payload pc, 0 <= u32_atA payload pc < 2^32.
Proof.
  intros payload pc. unfold u32_atA.
  pose proof (zbyte_at_range payload pc). pose proof (zbyte_at_range payload (pc + 1)).
  pose proof (zbyte_at_range payload (pc + 2)). pose proof (zbyte_at_range payload (pc + 3)). lia.
Qed.
Lemma u32_atA_succ : forall payload pc,
  zbyte_at payload (pc + 1) + 256 * zbyte_at payload (pc + 2) + 65536 * (zbyte_at payload (pc + 3) + 256 * zbyte_at payload (pc + 4))
  = u32_atA payload (pc + 1).
Proof.
  intros payload pc. unfold u32_atA.
  replace (pc + 1 + 1) with (pc + 2) by lia. replace (pc + 1 + 2) with (pc + 3) by lia. replace (pc + 1 + 3) with (pc + 4) by lia.
  reflexivity.
Qed.
Definition count_gotSA (v : vmc) (sel : Z) : Z :=
  if sel =? 0 then mv_steps v else if sel =? 1 then mv_n_ok v else if sel =? 2 then mv_n_liberr v else mv_n_skip v.

Section W2c.
  Context {rc : runConstT}.

  Lemma trSA_V2c : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x12 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    AddrAS.img_hi <= V_A F -> V_A F + VSIZE <= 2^64 -> V_A F mod 8 = 0 ->
    VAT psegsAS m (V_A F) v -> vmc_wf v -> mem_inv psegsAS m -> rng RNG (V_A F) VSIZE ->
    u8ro psegsAS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v ->
    mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
    shz0 psegsAS m (mv_prog v) (mv_prog_len v) -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (mv_prog v + mv_prog_len v <= V_A F \/ V_A F + VSIZE <= mv_prog v) ->
    (shadow_of (mv_prog v) + Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) <= V_A F \/ V_A F + VSIZE <= shadow_of (mv_prog v)) ->
     
    rw_cells psegsAS m (ac_sp F + 40) [C8 (wz (V_A F + 96)); C8 (wz (V_A F + 80))] ->
    rw_cells psegsAS m (ac_sp F + 240) [C8 (wz (V_A F + 104)); C8 (wz (V_A F + 88))] ->
    rng RNG (ac_sp F + 40) 16 -> rng RNG (ac_sp F + 240) 16 ->
    (ac_sp F + 256 <= V_A F + 16 \/ V_A F + 24 <= ac_sp F + 40) ->
    shz0 psegsAS m (V_A F) VSIZE -> rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE)) ->
    (shadow_of (V_A F) + Z.of_nat (nshz (V_A F) VSIZE) <= V_A F + 16 \/ V_A F + 24 <= shadow_of (V_A F)) ->
    let sel := zbyte_at payload (mv_pc v) in let want := u32_atA payload (mv_pc v + 1) in let got := count_gotSA v sel in
     
    (forall y10 : word, mv_frame_end v - mv_pc v < 5 ->
       ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz SA_FMT_COUNT_SHORT) (wz 4) (wz (mv_frame_end v))
                                       (wz (mv_pc v - 1)) (wz (mv_pc v)) x16 x17 x19 x20 (wz 1) x28 x29 x30 x31)
                           FR (wz SA_K_NOTE_FAIL) fc None m (seg_rom psegsAS))) ->
     
    (forall (y10 y13 y14 y15 y16 : word) (m' : word -> option byte), 5 <= mv_frame_end v - mv_pc v -> 4 <= sel ->
       VAT psegsAS m' (V_A F) (set_pc v (mv_pc v + 5)) -> munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz SA_FMT_COUNT_UNKNOWN) (wz sel) y13 y14 y15 y16 x17
                                       x19 x20 (wz 1) x28 x29 x30 x31)
                           FR (wz SA_K_NOTE_FAIL2) fc None m' (seg_rom psegsAS))) ->
     
    (forall (y10 y13 y14 y16 : word) (m' : word -> option byte), 5 <= mv_frame_end v - mv_pc v -> sel <= 3 ->
       VAT psegsAS m' (V_A F) (set_pc v (mv_pc v + 5)) -> munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz SA_FMT_COUNT) (wz sel) y13 y14
                                       (wz (if want =? got then AddrAS.d_dsl____str__7 else AddrAS.d_dsl____str__8)) y16 x17 (wz want) (wz got) (wz 1) x28 x29 x30 x31)
                           FR (wz SA_K_LINE2) fc None m' (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 (wz (mv_prog v)) x12 (wz (mv_frame_end v))
                                    (wz (mv_pc v - 1)) (wz (mv_pc v)) x16 x17 x19 x20 x21 x28 x29 x30 x31)
                        FR (wz SA_W_COUNT) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros VI VB V8 V0 WF MI RV PB PL PCFE FEL SZP RP FP FPS SEPP SEPS SL1 SL2 RS1 RS2 SLD SZV FVS SVD.
    cbv zeta. intros K1 K2 K3.
    unfold lregsSA in *. unfold VSIZE in *.
    pose proof (munch_refl [(V_A F + 16, V_A F + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4.
    pose proof (wf_steps v WF) as C0. pose proof (wf_n_ok v WF) as C1. pose proof (wf_n_liberr v WF) as C2.
    pose proof (wf_n_skip v WF) as C3. unfold zu64 in R1, R2, R3, R4, C0, C1, C2, C3.
    unfold SA_W_COUNT.
     
    zstep. zstep. zstep.
    destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 5) as [LT|GE].
    { brF_f Br. clear Br. zstep. zstep. zstep. zstep. apply (K1 _ LT). }
    brF_t Br. clear Br.
    assert (IH0 : 0 <= AddrAS.img_hi) by (intro HX; vm_compute in HX; discriminate HX).
    assert (PPB : mv_prog v + mv_prog_len v <= 2^47) by (unfold amem_rng, HIGHMEM_LO, SHB in RP; lia).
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
    zstep. cbn beta. rewrite <- ZBs.
     
    zstep. brF_f Br. clear Br. zstep. zstep. zstep.
    replace (mv_pc v - 1 + 3) with (mv_pc v + 2) in V0 |- * by lia.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (PB2 : u8ro psegsAS mk (mv_prog v) payload)
        by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
      assert (SZ2 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
        by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]])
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
    zstep. cbn beta. rewrite <- ZB1. zstep.
     
    zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
    replace (mv_pc v + 2 + 1) with (mv_pc v + 3) in V0 |- * by lia.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (PB3 : u8ro psegsAS mk (mv_prog v) payload)
        by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
      assert (SZ3 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
        by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]])
    end.
    unfold shadow_of, SHB in SZ3.
    pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 2)) ltac:(lia) ltac:(lia)) as M1c.
    pose proof (shr3_mono (mv_prog v + (mv_pc v + 2)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2c.
    zstep. zstep. unfold SHB.
    A_u16.shz_rd SZ3 (Z.shiftr (mv_prog v + (mv_pc v + 2)) 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
    pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB3 NB2 ltac:(lia) eq_refl) as RB2.
    pose proof (zbyte_at_range payload (mv_pc v + 2)) as BR2.
    zstep. cbn beta. rewrite <- ZB2. zstep. zstep.
     
    zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
    replace (mv_pc v + 3 + 1) with (mv_pc v + 4) in V0 |- * by lia.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (PB4 : u8ro psegsAS mk (mv_prog v) payload)
        by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
      assert (SZ4 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
        by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]])
    end.
    unfold shadow_of, SHB in SZ4.
    pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 3)) ltac:(lia) ltac:(lia)) as M1d.
    pose proof (shr3_mono (mv_prog v + (mv_pc v + 3)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2d.
    zstep. zstep. unfold SHB.
    A_u16.shz_rd SZ4 (Z.shiftr (mv_prog v + (mv_pc v + 3)) 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
    pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v + 3) b3 (wa (mv_prog v + (mv_pc v + 3))) PB4 NB3 ltac:(lia) eq_refl) as RB3.
    pose proof (zbyte_at_range payload (mv_pc v + 3)) as BR3.
    zstep. cbn beta. rewrite <- ZB3. zstep.
    

    zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
    replace (mv_pc v + 4 + 1) with (mv_pc v + 5) in V0 |- * by lia.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (PB5 : u8ro psegsAS mk (mv_prog v) payload)
        by (first [exact PB | eapply u8ro_transport; [exact PB| exact MU| apply DJ; lia]]);
      assert (SZ5 : u8ro psegsAS mk (shadow_of (mv_prog v)) (repeat (Z_to_bv 8 0) NP))
        by (first [exact SZP | eapply u8ro_transport; [exact SZP| exact MU| apply DJ; rewrite repeat_length; lia]]);
      assert (V2 : VAT psegsAS mk (V_A F) (set_pc v (mv_pc v + 5))) by (unfold set_pc; vat_close; exact V0)
    end.
    unfold shadow_of, SHB in SZ5.
    pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 4)) ltac:(lia) ltac:(lia)) as M1e.
    pose proof (shr3_mono (mv_prog v + (mv_pc v + 4)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2e.
    zstep. zstep. unfold SHB.
    A_u16.shz_rd SZ5 (Z.shiftr (mv_prog v + (mv_pc v + 4)) 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    destruct (nth_error_in payload (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (b4 & NB4 & ZB4).
    pose proof (u8ro_read psegsAS _ (mv_prog v) payload (mv_pc v + 4) b4 (wa (mv_prog v + (mv_pc v + 4))) PB5 NB4 ltac:(lia) eq_refl) as RB4.
    pose proof (zbyte_at_range payload (mv_pc v + 4)) as BR4.
    zstep. zstep. cbn beta. rewrite <- ZB4. zstep. zstep.
     
    zstep. zstep.
    destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 4) as [SL|SG].
    2:{ brF_f Br. clear Br. zstep. zstep. zstep.
        eapply K2; [lia| lia| exact V2| exact MU| exact WM| eassumption]. }
    brF_t Br. clear Br.
     
    zstep. zstep. zstep. zstep.
    rewrite !lor_shl8A by lia. rewrite lor_shl16A by lia. rewrite u32_atA_succ.
    pose proof (u32_atA_range payload (mv_pc v + 1)) as WR.
    assert (N81 : nshz (V_A F) 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((V_A F + 648 - 1) / 8 - V_A F / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (SZVu : u8ro psegsAS mk (shadow_of (V_A F)) (repeat (Z_to_bv 8 0) 81))
        by (pose proof SZV as SZV0; unfold shz0 in SZV0; rewrite N81 in SZV0, SVD;
            eapply u8ro_transport; [exact SZV0| exact MU| apply DJ; rewrite repeat_length; lia])
    end.
    unfold shadow_of, SHB in SZVu.
    pose proof FVS as FVSr. rewrite N81 in FVSr. unfold shadow_of, SHB in FVSr.
    assert (SVI : AddrAS.img_hi <= Z.shiftr (V_A F) 3 + 2147450880)
      by (rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.div_pos (V_A F) (2^3) ltac:(lia) ltac:(lia)); lia).
    assert (SH80 : Z.shiftr (V_A F + 80) 3 = Z.shiftr (V_A F) 3 + 10)
      by (replace (V_A F + 80) with (V_A F + 8 * 10) by lia; apply shr3_add; lia).
    assert (SH88 : Z.shiftr (V_A F + 88) 3 = Z.shiftr (V_A F) 3 + 11)
      by (replace (V_A F + 88) with (V_A F + 8 * 11) by lia; apply shr3_add; lia).
    assert (SH96 : Z.shiftr (V_A F + 96) 3 = Z.shiftr (V_A F) 3 + 12)
      by (replace (V_A F + 96) with (V_A F + 8 * 12) by lia; apply shr3_add; lia).
    assert (SH104 : Z.shiftr (V_A F + 104) 3 = Z.shiftr (V_A F) 3 + 13)
      by (replace (V_A F + 104) with (V_A F + 8 * 13) by lia; apply shr3_add; lia).
     
    Local Ltac ctail SZVu SHk k := zstep; zstep; rewrite SHk; A_u16.shz_rd SZVu k; zstep; zstep; if_false; zstep; zstep; zstep.
     
    Local Ltac cbr K3 w g V2 MU WM :=
      let Br := fresh "Br" in
      destruct (Z.eqb_spec w g) as [EQ|NEQ];
      [ brF_t Br; clear Br; do 4 zstep; try rewrite (proj2 (Z.eqb_eq _ _) EQ) in K3;
        cbv iota in K3;
        eapply K3; [lia| lia| exact V2| exact MU| exact WM| eassumption]
      | brF_f Br; clear Br; do 5 zstep; try rewrite (proj2 (Z.eqb_neq _ _) NEQ) in K3;
        cbv iota in K3;
        eapply K3; [lia| lia| exact V2| exact MU| exact WM| eassumption] ].
     
    zstep.
    destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 0) as [S0|N0].
    { brF_t Br. clear Br. rewrite S0 in K3 |- *. cbn [count_gotSA Z.eqb] in K3.
      zstep. ctail SZVu SH80 10. cbr K3 (u32_atA payload (mv_pc v + 1)) (mv_steps v) V2 MU WM. }
    brF_f Br. clear Br.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 2) as [S2|N2].
    { brF_t Br. clear Br. rewrite S2 in K3 |- *. cbn [count_gotSA Z.eqb Pos.eqb] in K3.
      zstep. zstep. zstep. ctail SZVu SH96 12. cbr K3 (u32_atA payload (mv_pc v + 1)) (mv_n_liberr v) V2 MU WM. }
    brF_f Br. clear Br.
     
    zstep.
    destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 1) as [S1|N1].
    { brF_f Br. clear Br. rewrite S1 in K3 |- *. cbn [count_gotSA Z.eqb Pos.eqb] in K3.
      zstep. zstep. zstep. ctail SZVu SH88 11. cbr K3 (u32_atA payload (mv_pc v + 1)) (mv_n_ok v) V2 MU WM. }
    brF_t Br. clear Br.
    assert (S3 : zbyte_at payload (mv_pc v) = 3) by lia. rewrite S3 in K3 |- *. cbn [count_gotSA Z.eqb Pos.eqb] in K3.
    zstep. zstep. zstep. ctail SZVu SH104 13. cbr K3 (u32_atA payload (mv_pc v + 1)) (mv_n_skip v) V2 MU WM.
  Qed.
End W2c.

Definition SA_W_SLOT : Z := (addr! (AddrAS.f_target_run + 0x980)).
Definition SA_W_SLOT_LINE : Z := (addr! (AddrAS.f_target_run + 0xffc)).    
Definition SA_W_SLOT_R : Z := (addr! (AddrAS.f_target_run + 0x1014)).     
 
Definition SA_FMT_SLOT_SHORT : Z := AddrAS.d_dsl____str__18.
Definition SA_FMT_SLOT_RANGE : Z := AddrAS.d___str__19.
Definition SA_FMT_SLOT : Z := AddrAS.d___str__20.

Section W5s.
  Context {rc : runConstT}.

  Lemma trSA_V5s : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x12 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    AddrAS.img_hi <= V_A F -> V_A F + VSIZE <= 2^64 -> V_A F mod 8 = 0 ->
    VAT psegsAS m (V_A F) v -> vmc_wf v -> mem_inv psegsAS m -> rng RNG (V_A F) VSIZE ->
    u8ro psegsAS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v ->
    mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
    shz0 psegsAS m (mv_prog v) (mv_prog_len v) -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (mv_prog v + mv_prog_len v <= V_A F \/ V_A F + VSIZE <= mv_prog v) ->
    (shadow_of (mv_prog v) + Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) <= V_A F \/ V_A F + VSIZE <= shadow_of (mv_prog v)) ->
    shz0 psegsAS m (V_A F) VSIZE -> rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE)) ->
    (shadow_of (V_A F) + Z.of_nat (nshz (V_A F) VSIZE) <= V_A F \/ V_A F + VSIZE <= shadow_of (V_A F)) ->
    let slot := zbyte_at payload (mv_pc v) in let want := zbyte_at payload (mv_pc v + 1) in
     
    (forall y10 : word, mv_frame_end v - mv_pc v < 2 ->
       ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz SA_FMT_SLOT_SHORT) x12 (wz (mv_frame_end v))
                                       (wz (mv_pc v - 1)) (wz (mv_pc v)) x16 x17 x19 x20 (wz 1) x28 x29 x30 x31)
                           FR (wz SA_K_NOTE_FAIL) fc None m (seg_rom psegsAS))) ->
     
    (forall (y10 y13 y14 : word) (m' : word -> option byte), 2 <= mv_frame_end v - mv_pc v -> 16 <= slot ->
       VAT psegsAS m' (V_A F) (set_pc v (mv_pc v + 2)) -> munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz SA_FMT_SLOT_RANGE) (wz slot) y13 y14 (wz (mv_pc v))
                                       x16 x17 (wz want) x20 (wz 1) x28 x29 x30 x31)
                           FR (wz SA_K_NOTE_FAIL2) fc None m' (seg_rom psegsAS))) ->
     
    (forall (y10 y11 y13 y14 : word) (m' : word -> option byte) (kd p n : Z), 2 <= mv_frame_end v - mv_pc v -> slot < 16 ->
       nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) ->
       VAT psegsAS m' (V_A F) (set_pc v (mv_pc v + 2)) -> munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 y11 (wz slot) y13 y14 (wz (if kd =? want then AddrAS.d_dsl____str__7 else AddrAS.d_dsl____str__8))
                                       x16 x17 (wz want) (wz kd) (wz 1) x28 x29 x30 x31)
                           FR (wz SA_W_SLOT_LINE) fc None m' (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 (wz (mv_prog v)) x12 (wz (mv_frame_end v))
                                    (wz (mv_pc v - 1)) (wz (mv_pc v)) x16 x17 x19 x20 x21 x28 x29 x30 x31)
                        FR (wz SA_W_SLOT) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros VI VB V8 V0 WF MI RV PB PL PCFE FEL SZP AMP RP FPS SEPP SEPS SZV FVS SVD.
    cbv zeta. intros K1 K2 K3.
    unfold lregsSA in *. unfold VSIZE in *.
    pose proof (munch_refl [(V_A F + 16, V_A F + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    unfold zu64 in R1, R2, R3, R4. unfold NHANDLES in HL.
    unfold SA_W_SLOT.
     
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
    destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 16) as [SL|SG].
    2:{ brF_f Br. clear Br. zstep. zstep. zstep.
        eapply K2; [lia| lia| exact V2| exact MU| exact WM| eassumption]. }
    brF_t Br. clear Br.
     
    destruct (nth_error (mv_h v) (Z.to_nat (zbyte_at payload (mv_pc v)))) as [[[kd p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    assert (N81 : nshz (V_A F) 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((V_A F + 648 - 1) / 8 - V_A F / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (SZVu : u8ro psegsAS mk (shadow_of (V_A F)) (repeat (Z_to_bv 8 0) 81))
        by (pose proof SZV as SZV0; unfold shz0 in SZV0; rewrite N81 in SZV0, SVD;
            eapply u8ro_transport; [exact SZV0| exact MU| apply DJ; rewrite repeat_length; lia])
    end.
    unfold shadow_of, SHB in SZVu.
    pose proof FVS as FVSr. rewrite N81 in FVSr. unfold shadow_of, SHB in FVSr.
    assert (SVI : AddrAS.img_hi <= Z.shiftr (V_A F) 3 + 2147450880)
      by (rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.div_pos (V_A F) (2^3) ltac:(lia) ltac:(lia)); lia).
    pose proof V2 as V3.
    apply (proj1 (VAT_hsplit psegsAS _ (V_A F) (set_pc v (mv_pc v + 2)) HL)) in V3. destruct V3 as (VLO & VH & VHI).
    cbn [mv_h set_pc] in VH.
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAS _ (V_A F + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear V0 VLO VH1 VH2 VHI.
    zstep. zstep. zstep. zstep.
    match goal with |- context [Z_to_bv 64 (V_A F + 192 + ?e)] =>
      replace (V_A F + 192 + e) with (V_A F + 192 + 24 * zbyte_at payload (mv_pc v))
        by (rewrite ?land_ones64SA, !Z.shiftl_mul_pow2, ?Z.mod_small by lia; change (2^5) with 32; change (2^3) with 8;
            rewrite ?Z.mod_small by lia; lia) end.
    assert (SHK : Z.shiftr (V_A F + 192 + 24 * zbyte_at payload (mv_pc v)) 3
                  = Z.shiftr (V_A F) 3 + (24 + 3 * zbyte_at payload (mv_pc v)))
      by (replace (V_A F + 192 + 24 * zbyte_at payload (mv_pc v)) with (V_A F + 8 * (24 + 3 * zbyte_at payload (mv_pc v))) by lia;
          apply shr3_add; lia).
    zstep. zstep. rewrite SHK.
    A_u16.shz_rd SZVu (24 + 3 * zbyte_at payload (mv_pc v)).
    zstep. zstep. if_false.
    remember (V_A F + 192 + 24 * zbyte_at payload (mv_pc v)) as hA eqn:EhA.
    zstep. rewrite (sx32_small kd) by lia. subst hA.
     
    zstep.
    pose proof (fun y10 y11 y13 y14 m' => K3 y10 y11 y13 y14 m' kd p n) as K3'. cbv beta in K3'. clear K3.
    destruct (Z.eqb_spec kd (zbyte_at payload (mv_pc v + 1))) as [E|NE].
    - brF_t Br. clear Br. zstep. zstep.
      try rewrite (proj2 (Z.eqb_eq _ _) E) in K3'. cbv iota in K3'.
      eapply K3'; [lia| lia| first [exact NTH| reflexivity]| exact V2| exact MU| exact WM| eassumption].
    - brF_f Br. clear Br. zstep. zstep. zstep.
      try rewrite (proj2 (Z.eqb_neq _ _) NE) in K3'. cbv iota in K3'.
      eapply K3'; [lia| lia| first [exact NTH| reflexivity]| exact V2| exact MU| exact WM| eassumption].
  Qed.

   
  Lemma trSA_Lffc : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE (wz SA_W_SLOT_R) x5 x6 x7 (wz (V_A F)) (wz SA_FMT_SLOT) x12 x19 x20 x15 x16
                                    x17 x19 x20 x21 x28 x29 x30 x31)
                        FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)) ->
    ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                        FR (wz SA_W_SLOT_LINE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold lregsSA in *. unfold SA_W_SLOT_LINE, SA_W_SLOT_R, SA_FMT_SLOT, SA_DSL_VNOTE in *.
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma trSA_R1014 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (F : actxA) (SPE a b : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word),
    0 <= a < 2^64 -> 0 <= b < 2^64 ->
    ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz a) (wz b) x21 x28 x29 x30 x31)
                        FR (wz (if a =? b then SA_JOIN else SA_FAIL_TAIL)) fc None m (seg_rom psegsAS)) ->
    ExecF.evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz a) (wz b) x21 x28 x29 x30 x31)
                        FR (wz SA_W_SLOT_R) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros AR BR K. unfold lregsSA in *. unfold SA_W_SLOT_R, SA_JOIN, SA_FAIL_TAIL in *.
    zstep. destruct (Z.eqb_spec a b) as [E|NE].
    - brF_t Br. clear Br. exact K.
    - brF_f Br. clear Br. zstep. exact K.
  Qed.
End W5s.
