(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hgetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP A_dflagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma flag_vmc_nb0L : forall v P, mv_nbits v = 0 ->
  flag_vmc v P = set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7.
Proof.
  intros v P E. unfold flag_vmc, flag_pc, flag_bits, flag_nbits. rewrite E. cbn [Z.eqb].
  rewrite <- (u8_pc_obyte v P), <- (u8_val_obyte v P). reflexivity.
Qed.
Lemma flag_val_nb0L : forall v P, mv_nbits v = 0 -> flag_val v P = Z.land (u8_val v P) 1.
Proof.
  intros v P E. unfold flag_val, flag_bits. rewrite E. cbn [Z.eqb]. rewrite <- (u8_val_obyte v P). reflexivity.
Qed.

Section DflagProofSA.
  Context {rc : runConstT}.

  Definition flag_caseSA (C : vmc -> Prop) : Prop :=
    forall (RNG : footprint) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    C v ->
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) payload -> mem_inv psegsAS m -> u8_pre vA v payload -> flag_ok v ->
    vmc_wf v -> vA mod 8 = 0 ->
    stk psegsAS m lo sp -> lo + 16 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegsAS m -> shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAS.img_hi <= vA ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegsAS RNG
      (dsl_flag_postSA x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrAS.f_dsl_flag) fc None m (seg_rom psegsAS)).

  Lemma flag_inSA : flag_caseSA (fun v => mv_nbits v = 0 /\ mv_pc v < mv_frame_end v).
  Proof.
    unfold flag_caseSA.
    intros RNG sp vA v P lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 CASE V PB MI PRE FOK WF0 AL0 ST LO LOA SEPV SEPP PLP SHB0 SZV0 SZP0 RV RP VIM FSTK FIMG FV FVS FP FPS.
    destruct CASE as [N0' LT'].
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (HLA : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (A_hgetA.amem_rng_bnd _ _ RP) as [_ PB47].
    pose proof (u8_val_range v P) as BR.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT, SHV.
    pose proof (A_hgetA.nshz_alA vA 81 ltac:(lia) AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (A_hgetA.shadow_topA vA 648 RV ltac:(lia)) as [SV0 SVT].
    pose proof (A_hgetA.shadow_topA (mv_prog v) (mv_prog_len v) RP PLP) as [SP0 SPT].
    rewrite N81 in SVT. change (Z.of_nat 81) with 81 in SVT.
    pose proof SZV0 as SZV. unfold shz0, VSIZE in SZV. rewrite N81 in SZV.
    rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    pose proof SZP0 as (r & LAST & SZU).
    pose proof (A_hgetA.shz_len_divA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) as NBv.
    rewrite (A_hgetA.nshz_lenA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) in SPT, FPS.
    unfold shadow_of in SZV, SZU, FVS, FPS, SV0, SVT, SP0, SPT.
    pose proof (A_hgetA.shadow_side2A vA 648 _ _ _ _ RV SV0 SVT SP0 SPT) as SVR.
    assert (PB0 : id (u8ro psegsAS m (mv_prog v) P)) by exact PB.
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
      clearbody SPB.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 8, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
    zstep. carve_frame 16%nat ST. zstep.
    zstep. zstep. zstep.
    clear GOT SHV.
    zstep. zstep. zstep. zstep. vsh vA 580 SV ESV. shz_rd SZV 72. zstep. zstep. if_false.
    zstep. zstep. zstep.
    assert (BO : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 8, sp)] x)
      by (intros x Hx; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in *; repeat split; try exact I; lia).
    destruct (Z.eqb_spec (mv_nbits v) 0) as [N0|NN]; [|exfalso; lia].
    rewrite N0. if_false.
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV 2. zstep. zstep. if_false.
    zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV 4. zstep. zstep. if_false.
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE]; [|exfalso; lia].
    brF_f K2. clear K2.
    zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
    shz_rd SZV 0. fix0. zstep. zstep. if_false.
    shz_rd SZV 2. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SZPc : shz psegsAS mc (mv_prog v) (mv_prog_len v))
        by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]) end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      destruct (shz_read psegsAS mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                  SZPc ltac:(lia)) as (ks & RDP & AOK) end.
    unfold shadow_of in RDP. clear SZPc.
    set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *.
    lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
      assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
    assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB).
    { unfold QS. unfold id in EPB, NBR. rewrite EPB, NBR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia).
      assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia).
      lia. }
    zstep.
    destruct (Z.eqb_spec ks 0) as [K0|KN].
    * subst ks. zstep. if_false.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      zstep. zstep.
      zstep. zstep. vsh vA 576 SV ESV. shz_rd SZV 72. zstep. zstep. if_false.
      zstep.
      shz_rd SZV 72. zstep. zstep. if_false.
      zstep. zstep.
      shz_rd SZV 72. zstep. zstep. if_false.
      zstep. zstep. zstep.
      zstep. zstep. vsh vA 576 SV ESV. shz_rd SZV 72. zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold dsl_flag_postSA.
      pose proof (bv_unsigned_in_range 8 b) as RBb. unfold bv_modulus in RBb. change (2 ^ Z.of_N 8) with 256 in RBb.
      rewrite (sx32_small (bv_unsigned b)) in * by lia. rewrite (sx32_small 8) in * by lia.
      assert (EU : u8_val v P = bv_unsigned b)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT); exact ZB).
      assert (EPC : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT); reflexivity).
      assert (EB : bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned b)) 1) = Z.shiftr (bv_unsigned b) 1).
      { unfold bv_wrap. change (bv_modulus 32) with (2 ^ 32). rewrite (Z.mod_small (bv_unsigned b)) by lia.
        apply bv_swrap_small. change (bv_half_modulus 32) with (2 ^ 31). rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 1) with 2. Z.div_mod_to_equations. lia. }
      assert (EUB : bv_unsigned (Z_to_bv 64 (bv_unsigned b)) = bv_unsigned b)
        by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
      rewrite EUB in *. rewrite EB in *. change (bv_unsigned (Z_to_bv 64 8) + -1) with 7 in *.
      rewrite (flag_val_nb0L v P N0), EU.
      do 10 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|].
      split.
      { rewrite (flag_vmc_nb0L v P N0), EPC, EU. vat_close. exact V. }
      split; [exact PB|]. split; [assumption|].
      split.
      { unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR.
        pose proof SHB0 as [GOT0 SHV0].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT0, SHV0.
        split.
        - eapply rw_cells_munch; [exact GOT0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
        - eapply rw_cells_munch; [exact SHV0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia. }
      split.
      { pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47]. unfold VSIZE. eapply shz0_munch; [lia| lia| lia| exact BO| exact SZV0| exact MU]. }
      { eapply shz_munch; [lia| lia| lia| exact BO| exact SZP0| exact MU]. }
    * assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
      rewrite (sxb_small ks) by lia.
      zstep. brF_t K3. clear K3.
      zstep. zstep.
      rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      zstep. zstep.
      zstep. zstep. vsh vA 576 SV ESV. shz_rd SZV 72. zstep. zstep. if_false.
      zstep.
      shz_rd SZV 72. zstep. zstep. if_false.
      zstep. zstep.
      shz_rd SZV 72. zstep. zstep. if_false.
      zstep. zstep. zstep.
      zstep. zstep. vsh vA 576 SV ESV. shz_rd SZV 72. zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold dsl_flag_postSA.
      pose proof (bv_unsigned_in_range 8 b) as RBb. unfold bv_modulus in RBb. change (2 ^ Z.of_N 8) with 256 in RBb.
      rewrite (sx32_small (bv_unsigned b)) in * by lia. rewrite (sx32_small 8) in * by lia.
      assert (EU : u8_val v P = bv_unsigned b)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT); exact ZB).
      assert (EPC : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT); reflexivity).
      assert (EB : bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned b)) 1) = Z.shiftr (bv_unsigned b) 1).
      { unfold bv_wrap. change (bv_modulus 32) with (2 ^ 32). rewrite (Z.mod_small (bv_unsigned b)) by lia.
        apply bv_swrap_small. change (bv_half_modulus 32) with (2 ^ 31). rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 1) with 2. Z.div_mod_to_equations. lia. }
      assert (EUB : bv_unsigned (Z_to_bv 64 (bv_unsigned b)) = bv_unsigned b)
        by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
      rewrite EUB in *. rewrite EB in *. change (bv_unsigned (Z_to_bv 64 8) + -1) with 7 in *.
      rewrite (flag_val_nb0L v P N0), EU.
      do 10 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|].
      split.
      { rewrite (flag_vmc_nb0L v P N0), EPC, EU. vat_close. exact V. }
      split; [exact PB|]. split; [assumption|].
      split.
      { unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR.
        pose proof SHB0 as [GOT0 SHV0].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT0, SHV0.
        split.
        - eapply rw_cells_munch; [exact GOT0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
        - eapply rw_cells_munch; [exact SHV0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia. }
      split.
      { pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47]. unfold VSIZE. eapply shz0_munch; [lia| lia| lia| exact BO| exact SZV0| exact MU]. }
      { eapply shz_munch; [lia| lia| lia| exact BO| exact SZP0| exact MU]. }
  Qed.

  Lemma flag_outSA : flag_caseSA (fun v => mv_nbits v = 0 /\ mv_frame_end v <= mv_pc v).
  Proof.
    unfold flag_caseSA.
    intros RNG sp vA v P lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 CASE V PB MI PRE FOK WF0 AL0 ST LO LOA SEPV SEPP PLP SHB0 SZV0 SZP0 RV RP VIM FSTK FIMG FV FVS FP FPS.
    destruct CASE as [N0' GE'].
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (HLA : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (A_hgetA.amem_rng_bnd _ _ RP) as [_ PB47].
    pose proof (u8_val_range v P) as BR.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT, SHV.
    pose proof (A_hgetA.nshz_alA vA 81 ltac:(lia) AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (A_hgetA.shadow_topA vA 648 RV ltac:(lia)) as [SV0 SVT].
    pose proof (A_hgetA.shadow_topA (mv_prog v) (mv_prog_len v) RP PLP) as [SP0 SPT].
    rewrite N81 in SVT. change (Z.of_nat 81) with 81 in SVT.
    pose proof SZV0 as SZV. unfold shz0, VSIZE in SZV. rewrite N81 in SZV.
    rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    pose proof SZP0 as (r & LAST & SZU).
    pose proof (A_hgetA.shz_len_divA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) as NBv.
    rewrite (A_hgetA.nshz_lenA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) in SPT, FPS.
    unfold shadow_of in SZV, SZU, FVS, FPS, SV0, SVT, SP0, SPT.
    pose proof (A_hgetA.shadow_side2A vA 648 _ _ _ _ RV SV0 SVT SP0 SPT) as SVR.
    assert (PB0 : id (u8ro psegsAS m (mv_prog v) P)) by exact PB.
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
      clearbody SPB.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 8, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
    zstep. carve_frame 16%nat ST. zstep.
    zstep. zstep. zstep.
    clear GOT SHV.
    zstep. zstep. zstep. zstep. vsh vA 580 SV ESV. shz_rd SZV 72. zstep. zstep. if_false.
    zstep. zstep. zstep.
    assert (BO : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 8, sp)] x)
      by (intros x Hx; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in *; repeat split; try exact I; lia).
    destruct (Z.eqb_spec (mv_nbits v) 0) as [N0|NN]; [|exfalso; lia].
    rewrite N0. if_false.
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV 2. zstep. zstep. if_false.
    zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV 4. zstep. zstep. if_false.
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE]; [exfalso; lia|].
    brF_t K2. clear K2.
    zstep.
    zstep. zstep. vsh vA 576 SV ESV. shz_rd SZV 72. zstep. zstep. if_false.
    zstep.
    shz_rd SZV 72. zstep. zstep. if_false.
    zstep. zstep.
    shz_rd SZV 72. zstep. zstep. if_false.
    zstep. zstep. zstep.
    zstep. zstep. vsh vA 576 SV ESV. shz_rd SZV 72. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep. zstep.
    apply evtF_done. unfold dsl_flag_postSA.
    rewrite (sx32_small 0) in * by lia. rewrite (sx32_small 8) in * by lia.
    change (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (Z_to_bv 64 0))) 1)) with 0 in *.
    change (Z.land (bv_unsigned (Z_to_bv 64 0)) 1) with 0 in *.
    change (bv_unsigned (Z_to_bv 64 8) + -1) with 7 in *.
    assert (EU : u8_val v P = 0)
      by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
    assert (EPC : set_pc v (u8_pc v) = v)
      by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE);
          destruct v; reflexivity).
    rewrite (flag_val_nb0L v P N0), EU. change (Z.land 0 1) with 0.
    do 10 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split.
    { rewrite (flag_vmc_nb0L v P N0), EPC, EU. change (Z.shiftr 0 1) with 0. vat_close. exact V. }
    split; [exact PB|]. split; [assumption|].
    split.
    { unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR.
      pose proof SHB0 as [GOT0 SHV0].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT0, SHV0.
      split.
      - eapply rw_cells_munch; [exact GOT0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
      - eapply rw_cells_munch; [exact SHV0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia. }
    split.
    { pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47]. unfold VSIZE. eapply shz0_munch; [lia| lia| lia| exact BO| exact SZV0| exact MU]. }
    { eapply shz_munch; [lia| lia| lia| exact BO| exact SZP0| exact MU]. }
  Qed.

  Lemma flag_resSA : flag_caseSA (fun v => mv_nbits v <> 0).
  Proof.
    unfold flag_caseSA.
    intros RNG sp vA v P lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 CASE V PB MI PRE FOK WF0 AL0 ST LO LOA SEPV SEPP PLP SHB0 SZV0 SZP0 RV RP VIM FSTK FIMG FV FVS FP FPS.
    rename CASE into NN'.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (HLA : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (A_hgetA.amem_rng_bnd _ _ RP) as [_ PB47].
    pose proof (u8_val_range v P) as BR.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT, SHV.
    pose proof (A_hgetA.nshz_alA vA 81 ltac:(lia) AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (A_hgetA.shadow_topA vA 648 RV ltac:(lia)) as [SV0 SVT].
    pose proof (A_hgetA.shadow_topA (mv_prog v) (mv_prog_len v) RP PLP) as [SP0 SPT].
    rewrite N81 in SVT. change (Z.of_nat 81) with 81 in SVT.
    pose proof SZV0 as SZV. unfold shz0, VSIZE in SZV. rewrite N81 in SZV.
    rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    pose proof SZP0 as (r & LAST & SZU).
    pose proof (A_hgetA.shz_len_divA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) as NBv.
    rewrite (A_hgetA.nshz_lenA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) in SPT, FPS.
    unfold shadow_of in SZV, SZU, FVS, FPS, SV0, SVT, SP0, SPT.
    pose proof (A_hgetA.shadow_side2A vA 648 _ _ _ _ RV SV0 SVT SP0 SPT) as SVR.
    assert (PB0 : id (u8ro psegsAS m (mv_prog v) P)) by exact PB.
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
      clearbody SPB.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 8, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
    zstep. carve_frame 16%nat ST. zstep.
    zstep. zstep. zstep.
    clear GOT SHV.
    zstep. zstep. zstep. zstep. vsh vA 580 SV ESV. shz_rd SZV 72. zstep. zstep. if_false.
    zstep. zstep. zstep.
    assert (BO : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 8, sp)] x)
      by (intros x Hx; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in *; repeat split; try exact I; lia).
    destruct (Z.eqb_spec (mv_nbits v) 0) as [N0|NN]; [exfalso; lia|].
    destruct FOK as [FB FN]. rewrite (sx32_small (mv_nbits v)) by lia. brF_t B.
    shz_rd SZV 72. zstep. zstep. if_false.
    zstep. zstep. zstep.
    zstep. zstep. vsh vA 576 SV ESV. shz_rd SZV 72. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep. zstep.
    apply evtF_done. unfold dsl_flag_postSA.
    rewrite (sx32_small (mv_bits v)) in * by lia. rewrite (sx32_small (mv_nbits v)) in * by lia.
    assert (EUB : bv_unsigned (Z_to_bv 64 (mv_bits v)) = mv_bits v)
      by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
    assert (EUN : bv_unsigned (Z_to_bv 64 (mv_nbits v)) = mv_nbits v)
      by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
    rewrite EUB, EUN in *.
    assert (EB : bv_swrap 32 (Z.shiftr (bv_wrap 32 (mv_bits v)) 1) = Z.shiftr (mv_bits v) 1).
    { unfold bv_wrap. change (bv_modulus 32) with (2 ^ 32). rewrite (Z.mod_small (mv_bits v)) by lia.
      apply bv_swrap_small. change (bv_half_modulus 32) with (2 ^ 31). rewrite Z.shiftr_div_pow2 by lia.
      change (2 ^ 1) with 2. Z.div_mod_to_equations. lia. }
    rewrite EB in *.
    assert (EFV : flag_val v P = Z.land (mv_bits v) 1)
      by (unfold flag_val, flag_bits; replace (mv_nbits v =? 0) with false by (symmetry; apply Z.eqb_neq; exact NN); reflexivity).
    assert (EFM : flag_vmc v P = set_bits v (Z.shiftr (mv_bits v) 1) (mv_nbits v - 1))
      by (unfold flag_vmc, flag_pc, flag_bits, flag_nbits; replace (mv_nbits v =? 0) with false
            by (symmetry; apply Z.eqb_neq; exact NN); destruct v; reflexivity).
    rewrite EFV.
    do 10 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split.
    { rewrite EFM. vat_close. exact V. }
    split; [exact PB|]. split; [assumption|].
    split.
    { unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR.
      pose proof SHB0 as [GOT0 SHV0].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT0, SHV0.
      split.
      - eapply rw_cells_munch; [exact GOT0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
      - eapply rw_cells_munch; [exact SHV0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia. }
    split.
    { pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47]. unfold VSIZE. eapply shz0_munch; [lia| lia| lia| exact BO| exact SZV0| exact MU]. }
    { eapply shz_munch; [lia| lia| lia| exact BO| exact SZP0| exact MU]. }
  Qed.

  Lemma dsl_flag_specSA : dsl_flag_spec_stmtSA.
  Proof.
    unfold dsl_flag_spec_stmtSA. intros.
    destruct (Z.eqb_spec (mv_nbits v) 0) as [N0|NN].
    - destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
      + eapply flag_inSA; [exact (conj N0 LT) | eassumption ..].
      + eapply flag_outSA; [exact (conj N0 GE) | eassumption ..].
    - eapply flag_resSA; [exact NN | eassumption ..].
  Qed.
End DflagProofSA.
