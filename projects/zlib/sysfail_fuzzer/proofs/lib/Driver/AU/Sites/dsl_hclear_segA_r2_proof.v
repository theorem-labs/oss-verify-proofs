(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_hclear_segA_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_hclearA.

Local Ltac notin_fr :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  rewrite ?Z.shiftr_div_pow2 in HH by lia;
  Z.div_mod_to_equations; lia.

Local Ltac out_ws :=
  unfold hclear_ws; cbn [outside]; unfold shadow_of, SHB, nshz;
  rewrite ?Z2Nat.id by (rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; Z.div_mod_to_equations; lia.

#[local] Abbreviation mem := (word -> option byte).

Section HclearA.
  Context {rc : runConstT}.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.asan_memset_run6aF.

  Theorem dsl_hclear_segA_r2_proof : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_hclear_segA_r2.dsl_hclear_segA_r2_stmt.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_hclear_segA_r2.dsl_hclear_segA_r2_stmt.
    intros until x31.
    intros V WF AL VR VIM MI SL NTH RT SZV VHU ST LOA LOS VLO SP16 SP47 SZS FSTK FIMG FV FVS K0 K2 K3 K4 K5.
    unfold VSIZE, VH_OFF in *.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    assert (SPI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi + 4096 <= sp - 4128) by lia.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.

    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV as SZV0.
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    rewrite N81 in FVS. unfold shadow_of in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in VR; lia).
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVS : Z.shiftr vA 3 + SHB + 81 <= lo).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SVV : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    unfold amem_rng, HIGHMEM_LO, SHB in VR.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.

    apply (proj1 (VAT_hsplit psegsAUS m vA v HL)) in V. destruct V as (VLO' & VH & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAUS m (vA + 192) pre (k, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
    remember (vA + 192 + 24 * slot) as hA eqn:EhA.
    assert (HA0 : vA + 192 <= hA /\ hA + 24 <= vA + 576) by lia.
    assert (HL1 : Z.of_nat (cells_size (hcells pre)) = 24 * slot)
      by (rewrite hcells_size, Nat2Z.inj_mul, LPRE, Z2Nat.id by lia; reflexivity).
    assert (HL2 : Z.of_nat (cells_size (hcells post)) = 24 * (15 - slot)).
    { rewrite hcells_size, Nat2Z.inj_mul. change (Z.of_nat 24) with 24. f_equal.
      rewrite EHS, length_app in HL. cbn [length] in HL. unfold NHANDLES in HL. rewrite LPRE in HL. lia. }

    pose proof (conj VLO' (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO' VH1 VH2 VHI.
    pose proof (munch_refl [(hA, hA + 24); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_DSL_HCLEAR.

    zstep. carve_frame 32%nat ST. zstep. zstep. zstep.

    zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land7_mod8 vA) by lia. brF_f K. clear K.

    zstep. zstep. brF_f K. clear K.

    zstep. zstep. zstep. zstep.
    rewrite (shl_mod64_small slot 5), (shl_mod64_small slot 3) by lia.
    replace (slot * 2 ^ 5 - slot * 2 ^ 3) with (24 * slot) by lia.

    zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.lxor_ones64 (vA + 192)) by lia.
    zstep. brF_f K. clear K.

    zstep. zstep. zstep. zstep.
    rewrite <- EhA.
    clear GOT SHV.

    zstep. zstep.
    assert (ESH : Z.shiftr hA 3 + SHB = SV + (24 + 3 * slot)).
    { rewrite EhA. unfold id in ESV. rewrite ESV. replace (vA + 192 + 24 * slot) with (vA + 8 * (24 + 3 * slot)) by lia.
      rewrite shr3_add by lia. ring. }
    rewrite ESH. shz_rd SZV (24 + 3 * slot).
    zstep. zstep. if_false.

    zstep. rewrite (sx32_small k) by lia. zstep.
    destruct (Z.eq_dec k 0) as [Ek|Nk].
    {
      brF_t K. clear K. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      lazymatch goal with M : munch _ m ?mf |- _ =>
        eapply (K0 Ek mf); [| exact M| exact WM| exact MI| exact ST] end.
      destruct KEEP as (VLO' & VH1 & VH2 & VHI).
      apply (proj2 (VAT_hsplit psegsAUS _ vA v HL)). rewrite EHS.
      split; [| split].
      - eapply rw_cells_munch; [exact VLO'| eassumption|]. intros x Hx. rewrite vcells_lo_size in Hx. cbn [outside]. lia.
      - apply (proj2 (hcells_split3 psegsAUS _ (vA + 192) pre (k, p, n) post)). rewrite LPRE, Z2Nat.id by lia. rewrite <- EhA.
        split; [| split].
        + eapply rw_cells_munch; [exact VH1| eassumption|]. intros x Hx. rewrite HL1 in Hx. cbn [outside]. lia.
        + unfold hcell. exact VE.
        + eapply rw_cells_munch; [exact VH2| eassumption|]. intros x Hx. rewrite HL2 in Hx. cbn [outside]. lia.
      - eapply rw_cells_munch; [exact VHI| eassumption|]. intros x Hx. cbn in Hx. cbn [outside]. lia. }
    brF_f K. clear K.

    zstep. zstep. zstep.
    assert (ESH8 : Z.shiftr (hA + 8) 3 + SHB = SV + (25 + 3 * slot)).
    { rewrite EhA. unfold id in ESV. rewrite ESV. replace (vA + 192 + 24 * slot + 8) with (vA + 8 * (25 + 3 * slot)) by lia.
      rewrite shr3_add by lia. ring. }
    rewrite ESH8. shz_rd SZV (25 + 3 * slot).
    zstep. zstep. if_false.

    zstep. zstep. zstep. if_false.

    zstep. zstep. zstep. zstep. zstep.

    destruct VHU as (VHW & VHR).
    unfold vhull_lo, vhull_hi, VSIZE in VHW, VHR.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (SZVk : shz0 psegsAUS mk vA 648)
        by (unfold shz0; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV);
      assert (VHk : shw psegsAUS mk (64 * (vA / 64)) (64 * ((vA + 648 + 63) / 64) - 64 * (vA / 64)))
        by (unfold shw in *; eapply wr_at_transport; [exact VHW| exact WM]);
      assert (RTk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mk)
        by (eapply rt_cellsA_munch; [exact RT| exact MU| exact WM|]; intros x Hx; cbn [outside]; repeat split; try exact I; lia);
      assert (SZSk : shz0 psegsAUS mk (sp + -32 - 4096) 4096)
        by (unfold stk_shz0 in SZS;
            pose proof (shz0_sub psegsAUS m (sp - 4128) 4128 (sp + -32 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS) as W0;
            unfold shz0, u8ro in W0 |- *; eapply bytes_at_munch; [exact W0| exact MU|];
            intros i Hi; rewrite repeat_length in Hi; cbn [outside]; unfold shadow_of, SHB, nshz in *;
            rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
            repeat split; try exact I; Z.div_mod_to_equations; lia);
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped mk lo (sp + -32) (sp + -32 - 4096) 4096 ST
                    ltac:(lia) ltac:(lia) ltac:(lia)) as MAPS;
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.cells_mapped mk hA _ VE ltac:(lia)) as MAPV
    end.
    cbn [cells_size csize Nat.add] in MAPV.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped_sub _ hA _ (hA + 8) 16 MAPV ltac:(lia) ltac:(lia)) as MAPA.
    pose proof (shz0_shz psegsAUS _ (hA + 8) 16 ltac:(lia) ltac:(lia)
                  (shz0_sub psegsAUS _ vA 648 (hA + 8) 16 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZVk)) as SHZA.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (AWIN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mk (hA + 8) 16) end.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO in *; lia|].
      split; [lia|]. exists (64 * (vA / 64)), (64 * ((vA + 648 + 63) / 64)).
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS. exact VHk. }
    assert (WSR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (hA + 8) 16).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng. eapply rng_sub; [exact VHR| |];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RSW : rng RNG (sp + -32 - 4096) 4096) by (eapply rng_sub; [exact FSTK| lia| lia]).
    assert (RVA : rng RNG (hA + 8) 16) by (eapply rng_sub; [exact FV| lia| lia]).
    eapply evtF_cut.
    { eapply (MSETF RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (hA + 8) 0 16);
        rewrite ?unsigned_lit by lia;
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, stk_shz0.
      all: first [ assumption | reflexivity | (f_equal; lia) | (intros _; split; assumption) | (intros _; assumption)
                 | (unfold HIGHMEM_LO; lia) | lia ]. }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FL & AG & SZ3 & GR & MI3).
    subst ms'.
    change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs) with (seg_rom psegsAUS).
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in SZ3, MI3.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite unsigned_lit in AG, SZ3 by lia.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in AG, SZ3.

    assert (VE3 : rw_cells psegsAUS m3 hA (hcell hzero)).
    { unfold hcell, hzero.
      apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS _ hA
                      [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] [C8 (Z_to_bv 64 p); C8 (Z_to_bv 64 n)])) in VE.
      destruct VE as [VEh VEt]. cbn [cells_size csize Nat.add] in VEt. replace (hA + Z.of_nat 8) with (hA + 8) in VEt by lia.
      apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS m3 hA
                      [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])).
      cbn [cells_size csize Nat.add]. replace (hA + Z.of_nat 8) with (hA + 8) by lia.
      split.
      - eapply rw_cells_agree; [exact VEh| exact AG|]. intros x Hx. cbn in Hx. notin_fr.
      - pose proof (proj2 VEt) as WRt. cbn [cells_size csize Nat.add] in WRt.
        eapply rw_cells_recast.
        + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.filled_cells m3 (hA + 8) 16);
            [exact FL| eapply wr_at_transport; [exact WRt| exact (wmono_grow psegsAUS _ _ GR)]| lia| lia| lia].
        + cbn. repeat split; reflexivity.
        + vm_compute. reflexivity.
        + reflexivity. }
    lazymatch type of FR with rw_cells _ _ _ ?cs =>
      assert (FR3 : rw_cells psegsAUS m3 (sp + -32) cs)
        by (eapply rw_cells_agree; [exact FR| exact AG|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx; notin_fr) end.
    assert (ST3 : stk psegsAUS m3 lo (sp + -32)).
    { destruct ST as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      assert (NN : m3 (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (m3 (wa a)) eqn:E; [discriminate| contradiction].
      - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
        destruct (m3 (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }

    assert (MUf : munch (hclear_ws hA sp) m m3).
    { intros x Hx. unfold hclear_ws in Hx. cbn [outside] in Hx.
      rewrite (AG x).
      - apply MU. cbn [outside]. repeat split; try exact I; lia.
      - cbn [stk_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
        replace (sp + -32 - 4096) with (sp - 4128) by lia. intros [HH|[HH|[HH|[]]]]; lia. }
    assert (WMf : wmono psegsAUS m m3) by (intros x Hx; apply (wmono_grow psegsAUS _ _ GR); apply WM; exact Hx).

    assert (HC : hclear_list (mv_h v) (Z.to_nat slot) = pre ++ hzero :: post).
    { unfold hclear_list. rewrite EHS. rewrite firstn_app, LPRE, firstn_all2, Nat.sub_diag by lia. cbn [firstn].
      rewrite app_nil_r. rewrite skipn_app, LPRE. replace (S (Z.to_nat slot) - Z.to_nat slot)%nat with 1%nat by lia.
      rewrite (skipn_all2 pre) by lia. reflexivity. }
    assert (HCL : length (hclear_list (mv_h v) (Z.to_nat slot)) = NHANDLES).
    { rewrite hclear_list_length; [exact HL|]. rewrite HL. unfold NHANDLES. lia. }
    destruct KEEP as (VLO' & VH1 & VH2 & VHI).
    assert (VAT3 : VAT psegsAUS m3 vA (set_h v (hclear_list (mv_h v) (Z.to_nat slot)))).
    { apply (proj2 (VAT_hsplit psegsAUS m3 vA (set_h v (hclear_list (mv_h v) (Z.to_nat slot))) HCL)). cbn [mv_h set_h]. rewrite HC.
      split; [| split].
      - eapply rw_cells_munch; [exact VLO'| exact MUf|]. intros x Hx. rewrite vcells_lo_size in Hx. out_ws.
      - apply (proj2 (hcells_split3 psegsAUS _ (vA + 192) pre hzero post)). rewrite LPRE, Z2Nat.id by lia. rewrite <- EhA.
        split; [| split].
        + eapply rw_cells_munch; [exact VH1| exact MUf|]. intros x Hx. rewrite HL1 in Hx. out_ws.
        + exact VE3.
        + eapply rw_cells_munch; [exact VH2| exact MUf|]. intros x Hx. rewrite HL2 in Hx. out_ws.
      - eapply rw_cells_munch; [exact VHI| exact MUf|]. intros x Hx. cbn in Hx. out_ws. }

    assert (SZf : stk_shz0 psegsAUS m3 sp 4128).
    { unfold stk_shz0 in *.
      assert (TOP : shz0 psegsAUS m3 (sp - 32) 32).
      { pose proof (shz0_sub psegsAUS m (sp - 4128) 4128 (sp - 32) 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS) as W0.
        unfold shz0, u8ro in W0 |- *. eapply bytes_at_munch; [exact W0| exact MUf|].
        intros i Hi. rewrite repeat_length in Hi. unfold nshz in Hi. rewrite !Z.shiftr_div_pow2 in Hi by lia. out_ws. }
      replace 4128 with (4096 + 32) by lia.
      replace (sp - (4096 + 32)) with (sp + -32 - 4096) by lia.
      apply shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact SZ3|].
      replace (sp + -32 - 4096 + 4096) with (sp - 32) by lia. exact TOP. }

    zstep. zstep.
    destruct (Z.eq_dec k 5) as [E5|N5].
    {
      brF_t K. clear K. zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      eapply (K5 E5). unfold hclr_mem, VH_OFF. rewrite <- EhA.
      split; [exact VAT3| split; [exact MUf| split; [exact WMf| split; [exact MI3| split; [exact ST3| exact SZf]]]]]. }
    brF_f K. clear K.

    zstep. zstep.
    destruct (Z.eq_dec k 4) as [E4|N4].
    {
      brF_t K. clear K. zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      eapply (K4 E4). unfold hclr_mem, VH_OFF. rewrite <- EhA.
      split; [exact VAT3| split; [exact MUf| split; [exact WMf| split; [exact MI3| split; [exact ST3| exact SZf]]]]]. }
    brF_f K. clear K.

    zstep. zstep.
    destruct (Z.eq_dec k 3) as [E3|N3].
    {
      brF_f K. clear K. zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      eapply (K3 E3). unfold hclr_mem, VH_OFF. rewrite <- EhA.
      split; [exact VAT3| split; [exact MUf| split; [exact WMf| split; [exact MI3| split; [exact ST3| exact SZf]]]]]. }

    brF_t K. clear K. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
    eapply (K2 Nk N3 N4 N5). unfold hclr_mem, VH_OFF. rewrite <- EhA.
    split; [exact VAT3| split; [exact MUf| split; [exact WMf| split; [exact MI3| split; [exact ST3| exact SZf]]]]].
  Qed.
End HclearA.
