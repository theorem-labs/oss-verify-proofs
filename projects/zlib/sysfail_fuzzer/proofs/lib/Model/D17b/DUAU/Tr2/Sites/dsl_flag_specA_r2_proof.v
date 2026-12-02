(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2 dsl_flag_specA_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 

 

Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.
Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 

Lemma srliw1_small : forall a, 0 <= a < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 a) 1) = Z.shiftr a 1.
Proof.
  intros a Ha. replace (bv_wrap 32 a) with a.
  2:{ unfold bv_wrap, bv_modulus. rewrite Z.mod_small; [reflexivity| cbn; lia]. }
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.swrap32_id. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  split; [assert (0 <= a / 2) by (apply Z.div_pos; lia); lia| apply Z.div_lt_upper_bound; lia].
Qed.

 

Section BAM.
  Variable segs : list Segment.
Lemma bytes_at_munch : forall W m m' A bs,
  bytes_at segs m A bs -> munch W m m' ->
  (forall i, (i < length bs)%nat -> outside W (A + Z.of_nat i)) ->
  bytes_at segs m' A bs.
Proof.
  intros W m m' A bs (H0 & H1 & H) HM HO. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  assert (E : m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))).
  { apply HM. rewrite wa_unsigned by lia. apply HO. exact Hi. }
  rewrite E. reflexivity.
Qed.
End BAM.

 

Lemma shz0_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 segs m P len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW H MU. unfold shz0, u8ro in *.
  eapply bytes_at_munch; [exact H| exact MU|].
  intros i Hi. rewrite repeat_length in Hi. apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

Lemma shz_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz segs m P len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW (r & LAST & H) MU. exists r. split; [exact LAST|]. unfold u8ro in *.
  eapply bytes_at_munch; [exact H| exact MU|].
  intros i Hi. unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

 

 
Lemma lts_land7 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8)) = x mod 8)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

 
Lemma sxb_small : forall k, 0 <= k < 128 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 -> Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

 
Ltac shr3_lit x c :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity).

 
Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  shr3_lit x c;
  replace (Z.shiftr x 3 + k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB) with (SV + k) by (unfold id in ESV; lia).

 
Ltac shfin GOT SHV N81 SZV ESV r LAST SZU EPB :=
  split; [split; [exact GOT| exact SHV]|];
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE; rewrite N81; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV|];
  exists r; split; [exact LAST| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU].

 
Ltac fix0 := repeat match goal with H : context [?b + 0] |- _ => rewrite Z.add_0_r in H end.

 
Ltac vsh_rd SZV k :=
  lazymatch type of SZV with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (B + k)) SZV
                  (nth_error_repeat (Z_to_bv 8 0) n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 



Ltac vshz_rd SZV0 MU BAND N81 ESV vA k :=
  lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS _ _ _ _ _ ?mx _) =>
    let H := fresh "SZc" in
    assert (H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU]);
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 in H; rewrite N81 in H; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of in H;
    let E := fresh "E" in
    pose proof ESV as E; unfold id in E; rewrite <- E in H; clear E;
    shz_rd H k; clear H
  end.

Section FlagAr2.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
   
  Hypothesis dsl_u8_specA_r2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.

  Theorem dsl_flag_specA_r2_proof : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_specA_r2_stmt.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_specA_r2_stmt.

  intros until x31. intros V PB MI PRE FOK ST LO LOA SEPV SEPP PLP SHB0 SZV0 SZP RV RP VIM FSTK FIMG FV FVS0 FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. destruct FOK as [Rb Rn].
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
     
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
     
    pose proof FVS0 as FVS. rewrite N81 in FVS. unfold shadow_of in FVS. change (Z.of_nat 81) with 81 in FVS.
     
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 64, sp)] m) as MU; pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 64, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
     
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 64).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
     
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    vat_open V.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.A_DSL_FLAG.
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land7_mod8 vA) by lia. brF_f K0. clear K0.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
     
    vsh vA 580 SV ESV. vshz_rd SZV0 MU BAND N81 ESV vA 72.
    zstep. zstep. if_false.
     
    zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.sx32_small (mv_nbits v)) by lia.
    zstep.
    destruct (Z.eqb_spec (mv_nbits v) 0) as [NZ0|NNZ].
    -  
      brF_f K1. clear K1.
       
      zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (SZV1 : shz0 psegs mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU]);
        assert (SZP1 : shz psegs mx (mv_prog v) (mv_prog_len v)) by (eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]) end.
       
      call (dsl_u8_specA_r2 RNG (sp + -48) vA v payload lo);
        [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| split; [exact GOT| exact SHV]
        | exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
      rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
      rename MI0 into MI.
       
      try clear GOT. try clear SHV. destruct SHB2 as [GOT SHV].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
       
      clear V1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn_in V2.
      destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in V2 |- *.
      pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
      vat_open V2.
       
      zstep. zstep. vsh vA 576 SV ESV. vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false.
       
      zstep.
       
      vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false. zstep. zstep.
       
      vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false.
      zstep. try (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.sx32_small by lia). zstep. zstep.
       
      zstep. zstep. vsh vA 576 SV ESV. vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false.
       
      zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.sx32_small a) by lia.
      zstep. rewrite (srliw1_small a) by lia. zstep. zstep.
       
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST2 sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_postA. do 10 eexists.
      split.
      { unfold flag_val, flag_bits. replace (mv_nbits v =? 0) with true by (symmetry; apply Z.eqb_eq; exact NZ0).
        rewrite H1. cbn [fst]. reflexivity. }
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [| split; [exact PB2| split; [exact ST2| split; [split; [exact GOT| exact SHV]| split]]]].
      + unfold flag_vmc, flag_bits, flag_nbits, flag_pc. replace (mv_nbits v =? 0) with true by (symmetry; apply Z.eqb_eq; exact NZ0).
        rewrite H1. cbn [fst snd]. change (8 - 1) with 7. vat_close. exact V2.
      + unfold VSIZE. eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU].
      + eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU].
    -  
      brF_t K1. clear K1.
       
      vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false.
      zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.sx32_small (mv_nbits v)) by lia. zstep. zstep.
       
      zstep. zstep. vsh vA 576 SV ESV. vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false.
       
      zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.sx32_small (mv_bits v)) by lia.
      zstep. rewrite (srliw1_small (mv_bits v)) by lia. zstep. zstep.
       
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_postA. do 10 eexists.
      split. { unfold flag_val, flag_bits. replace (mv_nbits v =? 0) with false by (symmetry; apply Z.eqb_neq; exact NNZ). reflexivity. }
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [| split; [exact PB| split; [exact ST| split; [split; [exact GOT| exact SHV]| split]]]].
      + unfold flag_vmc, flag_bits, flag_nbits, flag_pc. replace (mv_nbits v =? 0) with false by (symmetry; apply Z.eqb_neq; exact NNZ).
        vat_close. replace (mv_nbits v - 1) with (mv_nbits v + -1) by lia. exact V.
      + unfold VSIZE. eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU].
      + eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU].
  Qed.

End FlagAr2.
