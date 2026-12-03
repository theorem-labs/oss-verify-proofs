(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_frame_hdr_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import dsl_fetch_specA_r2.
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
  (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m P len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW H MU. unfold shz0, u8ro in *.
  eapply bytes_at_munch; [exact H| exact MU|].
  intros i Hi. rewrite repeat_length in Hi. apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

Lemma shz_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs m P len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs m' P len.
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
  replace (Z.shiftr x 3 + k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) with (SV + k) by (unfold id in ESV; lia).

Ltac shfin GOT SHV N81 SZV ESV r LAST SZU EPB :=
  split; [split; [exact GOT| exact SHV]|];
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE; rewrite N81; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV|];
  exists r; split; [exact LAST| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU].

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
    assert (H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU]);
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 in H; rewrite N81 in H; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of in H;
    let E := fresh "E" in
    pose proof ESV as E; unfold id in E; rewrite <- E in H; clear E;
    shz_rd H k; clear H
  end.

Ltac pchk8 P len o r LAST SZU EPB SPB NB NBR :=
  lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS _ _ _ _ _ ?mc _) =>
    let SZPc := fresh "SZPc" in
    assert (SZPc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mc P len) by (exists r; split; [exact LAST| unfold id in EPB; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of; rewrite <- EPB; exact SZU]);
    let ks := fresh "ks" in let RDP := fresh "RDP" in let AOK := fresh "AOK" in
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_read OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mc P len (P + o) ltac:(lia) ltac:(lia) ltac:(lia) SZPc ltac:(lia)) as (ks & RDP & AOK);
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of in RDP; clear SZPc;
    let QS := fresh "QS" in set (QS := Z.shiftr (P + o) 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) in *;
    let RDQ := fresh "RDQ" in
    assert (RDQ : ov_read_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.ov_rdn, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.rdn_unfold, RDP; reflexivity);
    let QSI := fresh "QSin" in
    assert (QSI : SPB <= QS /\ QS + 1 <= SPB + NB)
      by (unfold QS; unfold id in EPB, NBR; rewrite EPB, NBR; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          assert (P / 8 <= (P + o) / 8) by (apply Z.div_le_mono; lia);
          assert ((P + o) / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia); lia);
    zstep;
    let K0 := fresh "K0" in let KN := fresh "KN" in
    destruct (Z.eqb_spec ks 0) as [K0|KN];
    [ subst ks; zstep; if_false
    | let KR := fresh "KR" in assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia);
      rewrite (sxb_small ks) by lia; zstep; let K3 := fresh "K3" in brF_t K3; clear K3; zstep; zstep;
      rewrite (lts_land7 (P + o) ks) by (try (destruct AOK as [? | (? & ?)]); lia) ]
  end.

Section FetchAr2.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Theorem dsl_fetch_specA_r2_proof : dsl_fetch_specA_r2_stmt.
  Proof.
    unfold dsl_fetch_specA_r2_stmt.
    intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS.

    pose proof PRE as (WF & AL & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    unfold zu64 in Rpc, Rpl, Rpg.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    rewrite N81 in FVS. unfold shadow_of in FVS, FPS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 16).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    destruct SZP as (r & LAST & SZU). unfold shadow_of in SZU.
    assert (NBv : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))
                  = Z.max 1 ((mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)).
    { unfold shz_bytes, nshz. rewrite length_app, repeat_length. cbn [length].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SP0 : 0 <= Z.shiftr (mv_prog v) 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SP1 : Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= sp - 16).
    { rewrite NBv. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }

    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBM : id (NB = Z.max 1 ((mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1))) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity. clearbody SV.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *. assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity.
    clearbody SPB.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    vat_open V.
    unfold A_DSL_FETCH_r2.

    zstep. carve_frame 16%nat ST. zstep.

    zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land7_mod8 vA) by lia. brF_f K0. clear K0.

    zstep. zstep. zstep. zstep. zstep. zstep.

    vsh vA 16 SV ESV. shz_rd SZV 2. zstep. zstep. if_false.

    zstep. zstep. zstep. vsh vA 8 SV ESV. shz_rd SZV 1. zstep. zstep. if_false.

    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_prog_len v)) as [LT1|GE1].
    -
      brF_f K2. clear K2.

      assert (NBX : NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)
        by (unfold id in NBM; rewrite NBM; Z.div_mod_to_equations; lia).
      assert (HNS : Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) = NB).
      { rewrite NBX. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id; [reflexivity|]. Z.div_mod_to_equations. lia. }
      rewrite HNS in FPS. clear HNS.
      assert (SVR : (SV + 81 <= vA /\ SPB + NB <= vA) \/ (vA + 648 <= SV /\ vA + 648 <= SPB)).
      { unfold id in ESV, EPB. rewrite ESV, EPB, NBX. unfold amem_rng, SHB, HIGHMEM_LO in *.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBX. clear NBX.

      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia). shz_rd SZV 0. fix0. zstep. zstep. if_false.

      shz_rd SZV 2. zstep. zstep. if_false.

      zstep. zstep. zstep. zstep.

      zstep. brF_f K3. clear K3.

      zstep. zstep. zstep. rewrite (ptr_guard_xor (mv_prog v) (mv_prog v + mv_pc v)) by lia.
      zstep. brF_f K4. clear K4.

      zstep. brF_f K5. clear K5.

      zstep. zstep.
      pchk8 (mv_prog v) (mv_prog_len v) (mv_pc v) r LAST SZU EPB SPB NB NBR.

      all: destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      all: pose proof (u8ro_read psegsAUS _ (mv_prog v) payload (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB1.
      all: zstep; zstep.
      all: zstep; release_frame FR ST sp; zstep; zstep.
      all: apply evtF_done; unfold dsl_fetch_postA.
      all: do 7 eexists; split;
             [ unfold fetch_val_r2; replace (mv_pc v <? mv_prog_len v) with true by (symmetry; apply Z.ltb_lt; exact LT1);
               rewrite ZB1; reflexivity |].
      all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [| split; [exact PB| split; [exact ST| shfin GOT SHV N81 SZV ESV r LAST SZU EPB]]].

      all: unfold fetch_pc_r2; vat_close.
      all: replace (mv_pc v <? mv_prog_len v) with true by (symmetry; apply Z.ltb_lt; exact LT1).
      all: exact V.
    -
      brF_t K2. clear K2.
      zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold dsl_fetch_postA.
      assert (E0 : (mv_pc v <? mv_prog_len v) = false) by (apply Z.ltb_ge; lia).
      do 7 eexists. split; [unfold fetch_val_r2; rewrite E0; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| split; [exact ST| shfin GOT SHV N81 SZV ESV r LAST SZU EPB]]].

      unfold fetch_pc_r2. vat_close. rewrite E0. exact V.
  Qed.
End FetchAr2.
