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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import dsl_fetch_specA_r2 A_frame_hdrF_spec_r2.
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

Section RWC.
  Variable segs : list Segment.

Lemma rw_cells_munch : forall W m m' A cs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m A cs -> munch W m m' ->
  (forall x, A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs) -> outside W x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m' A cs.
Proof.
  intros W m m' A cs ((WF & BA) & WR) HM HO. split; [split; [exact WF|]|].
  - eapply bytes_at_munch; [exact BA| exact HM|]. intros i Hi.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length cs WF) in Hi. apply HO.
    pose proof (proj1 (proj2 BA)) as BL.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length cs WF) in BL. lia.
  - destruct WR as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
    intros i Hi. specialize (W2 i Hi). unfold wview in *.
    assert (E : m' (wa (A + i)) = m (wa (A + i))).
    { apply HM. rewrite wa_unsigned by lia. apply HO. lia. }
    rewrite E. exact W2.
Qed.
End RWC.

Lemma hbyte_range : forall pl payload pc, 0 <= pc <= pl ->
  0 <= fst (hbyte_r2 pl payload pc) < 256 /\ pc <= snd (hbyte_r2 pl payload pc) <= pl.
Proof.
  intros pl payload pc H. unfold hbyte_r2. destruct (Z.ltb_spec pc pl); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.
Lemma fetch_val_hbyte : forall v payload, fetch_val_r2 v payload = fst (hbyte_r2 (mv_prog_len v) payload (mv_pc v)).
Proof. intros v payload. unfold fetch_val_r2, hbyte_r2. destruct (mv_pc v <? mv_prog_len v); reflexivity. Qed.
Lemma fetch_pc_hbyte' : forall v payload, fetch_pc_r2 v = snd (hbyte_r2 (mv_prog_len v) payload (mv_pc v)).
Proof. intros v payload. unfold fetch_pc_r2, hbyte_r2. destruct (mv_pc v <? mv_prog_len v); reflexivity. Qed.

Section FHAr2.
  Context {rc : runConstT}.

  Hypothesis dsl_fetch_specA_r2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_fetch_specA_r2.dsl_fetch_specA_r2_stmt.

  Local Ltac fpre PRE :=
    let A1 := fresh "A" in let A2 := fresh "A" in let A3 := fresh "A" in let A4 := fresh "A" in
    let A5 := fresh "A" in let A6 := fresh "A" in let A7 := fresh "A" in let A8 := fresh "A" in
    destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8);
    split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|];
    cbn; unfold VSIZE; repeat split; try assumption; lia.

  Local Ltac ftailB vA v payload SV ESV N81 Vc SZVc PBc STc MIc SHFIN MU WM FR sp FL PF RAWEQ VATEQ :=
    let SZVu := fresh "SZVu" in
    pose proof SZVc as SZVu; unfold shz0, VSIZE in SZVu; rewrite N81 in SZVu; unfold shadow_of in SZVu;
    replace (Z.shiftr vA 3 + SHB) with SV in SZVu by (unfold id in ESV; lia);
    vat_open Vc;

    zstep; zstep; zstep; vsh vA 8 SV ESV; shz_rd SZVu 1; zstep; zstep; if_false;

    shz_rd SZVu 2; zstep; zstep; if_false;

    zstep; zstep; zstep; zstep; zstep;
    let LEf := fresh "LEf" in let Kf := fresh "Kf" in
    destruct (Z.leb_spec FL (mv_prog_len v - PF)) as [LEf|LEf];
    [ first [brF_f Kf; try clear Kf| if_false]; zstep
    | first [brF_t Kf; try clear Kf| if_true] ];

    zstep; zstep; vsh vA 32 SV ESV; shz_rd SZVu 4; zstep; zstep; if_false;

    zstep; zstep;

    zstep; zstep; zstep; zstep; zstep; zstep; zstep; release_frame FR STc sp; zstep; zstep;
    apply evtF_done; unfold A_frame_hdr_postA, VSIZE; do 6 eexists;
    (split; [RAWEQ|]);
    (split; [exact MU|]); (split; [exact WM|]); (split; [exact MIc|]);
    (split; [VATEQ; vat_close; exact Vc|]);
    (split; [exact PBc|]); (split; [exact STc|]);

    exact (SHFIN _ MU).

  Theorem A_frame_hdrF_spec_r2_proof : A_frame_hdrF_spec_r2_stmt.
  Proof.
    unfold A_frame_hdrF_spec_r2_stmt.
    intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV0 SZP0 RV RP VIM FSTK FIMG FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_op_off v WF) as Rof. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rof, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).

    pose proof (munch_refl [(vA + 16, vA + 40); (sp - 80, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 40); (sp - 80, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (IMGW : forall x, AddrAUS.img_lo <= x < AddrAUS.img_hi -> outside [(vA + 16, vA + 40); (sp - 80, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.

    assert (SHFIN : forall mf : word -> option byte, munch [(vA + 16, vA + 40); (sp - 80, sp)] m mf ->
              shbase_ok psegsAUS mf /\ shz0 psegsAUS mf vA 648 /\ shz0 psegsAUS mf (mv_prog v) (mv_prog_len v)).
    { intros mf MUf. split; [split|split].
      - eapply rw_cells_munch; [exact GOT| exact MUf|]. intros x Hx. apply IMGW.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT in Hx. cbn in Hx. lia.
      - eapply rw_cells_munch; [exact SHV| exact MUf|]. intros x Hx. apply IMGW.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in Hx. cbn in Hx. lia.
      - eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MUf].
      - eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZP0| exact MUf]. }

    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV0 as SZV. unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.

    pose proof FVS as FVS0.
    rewrite N81 in FVS. unfold shadow_of in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVV : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr vA 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity. clearbody SV.
    vat_open V.
    unfold A_DSL_FRAME_HDR_r2.

    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep.

    zstep. zstep. zstep. rewrite (land7_mod8 vA) by lia. first [brF_f K0; try clear K0| if_false].

    zstep. zstep. zstep.

    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV 2. zstep. zstep. if_false.

    zstep. zstep. zstep. vsh vA 24 SV ESV. shz_rd SZV 3. zstep. zstep. if_false.

    zstep. zstep.

    zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V1 : VAT psegsAUS mx vA (set_op_off v (mv_pc v))) by (vat_close; exact V) end.
    clear V.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (SZV1 : shz0 psegsAUS mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU]);
      assert (SZP1 : shz psegsAUS mx (mv_prog v) (mv_prog_len v))
        by (eapply shz_munch; [lia| lia| lia| exact BAND| apply (shz0_shz psegsAUS); [lia| lia| exact SZP0]| exact MU]) end.
    call (dsl_fetch_specA_r2 RNG (sp + -64) vA (set_op_off v (mv_pc v)) payload lo);
      [exact V1| exact PB| exact MI| | exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| split; [exact GOT| exact SHV]
      | exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
    { destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). split; [destruct A1; split; cbn; assumption|]. cbn. unfold VSIZE. repeat split; assumption. }
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    rename MI0 into MI.
    clear V1. rewrite fetch_val_hbyte, fetch_pc_hbyte' with (payload := payload) in *. vmcbn. vmcbn_in V2. vmcbn_in PB2.
    destruct (hbyte_r2 (mv_prog_len v) payload (mv_pc v)) as [raw pc1] eqn:H1. cbn [fst snd] in V2 |- *.
    pose proof (hbyte_range (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.

    zstep. zstep. zstep.
    match type of V2 with VAT psegsAUS _ _ ?vv => set (v1 := vv) in V2 end.
    call (dsl_fetch_specA_r2 RNG (sp + -64) vA v1 payload lo);
      [exact V2| exact PB2| exact MI| | exact ST2| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact SHB2
      | exact SZV2| exact SZP2| exact RV| exact RP| exact VIM|].
    { subst v1. fpre PRE. }
    rename PC into V3. rename PC0 into PB3. rename PC1 into ST3. rename PC2 into SHB3. rename PC3 into SZV3. rename POST into SZP3.
    rename MI0 into MI.
    clear V2. subst v1. rewrite fetch_val_hbyte, fetch_pc_hbyte' with (payload := payload) in *. vmcbn. vmcbn_in V3. vmcbn_in PB3.
    destruct (hbyte_r2 (mv_prog_len v) payload pc1) as [lenb pc2] eqn:H2. cbn [fst snd] in V3 |- *.
    pose proof (hbyte_range (mv_prog_len v) payload pc1 ltac:(lia)) as [R2 P2]. rewrite H2 in R2, P2. cbn [fst snd] in R2, P2.

    zstep. zstep.
    destruct (Z.eqb_spec lenb 255) as [E255|N255].
    -
      first [brF_f K; try clear K| if_false].

      zstep. zstep.
      match type of V3 with VAT psegsAUS _ _ ?vv => set (v2 := vv) in V3 end.
      call (dsl_fetch_specA_r2 RNG (sp + -64) vA v2 payload lo);
        [exact V3| exact PB3| exact MI| | exact ST3| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact SHB3
        | exact SZV3| exact SZP3| exact RV| exact RP| exact VIM|].
      { subst v2. fpre PRE. }
      rename PC into V4. rename PC0 into PB4. rename PC1 into ST4. rename PC2 into SHB4. rename PC3 into SZV4. rename POST into SZP4.
      rename MI0 into MI.
      clear V3. subst v2. rewrite fetch_val_hbyte, fetch_pc_hbyte' with (payload := payload) in *. vmcbn. vmcbn_in V4. vmcbn_in PB4.
      destruct (hbyte_r2 (mv_prog_len v) payload pc2) as [lo8 pc3] eqn:H3. cbn [fst snd] in V4 |- *.
      pose proof (hbyte_range (mv_prog_len v) payload pc2 ltac:(lia)) as [R3 P3]. rewrite H3 in R3, P3. cbn [fst snd] in R3, P3.

      zstep. zstep. zstep.
      match type of V4 with VAT psegsAUS _ _ ?vv => set (v3 := vv) in V4 end.
      call (dsl_fetch_specA_r2 RNG (sp + -64) vA v3 payload lo);
        [exact V4| exact PB4| exact MI| | exact ST4| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact SHB4
        | exact SZV4| exact SZP4| exact RV| exact RP| exact VIM|].
      { subst v3. fpre PRE. }
      rename PC into V5. rename PC0 into PB5. rename PC1 into ST5. rename PC2 into SHB5. rename PC3 into SZV5. rename POST into SZP5.
      rename MI0 into MI.
      clear V4. subst v3. rewrite fetch_val_hbyte, fetch_pc_hbyte' with (payload := payload) in *. vmcbn. vmcbn_in V5. vmcbn_in PB5.
      destruct (hbyte_r2 (mv_prog_len v) payload pc3) as [hi8 pc4] eqn:H4. cbn [fst snd] in V5 |- *.
      pose proof (hbyte_range (mv_prog_len v) payload pc3 ltac:(lia)) as [R4 P4]. rewrite H4 in R4, P4. cbn [fst snd] in R4, P4.

      zstep. zstep. rewrite (u16_of_bytes lo8 hi8) by lia. subst lenb.

      try clear PB2. try clear ST2. try clear SHB2. try clear SZV2. try clear SZP2. try clear PB3. try clear ST3. try clear SHB3. try clear SZV3. try clear SZP3. try clear PB4. try clear ST4. try clear SHB4. try clear SZV4. try clear SZP4.
      pose proof SZV5 as SZVu. unfold shz0, VSIZE in SZVu. rewrite N81 in SZVu. unfold shadow_of in SZVu.
      replace (Z.shiftr vA 3 + SHB) with SV in SZVu by (unfold id in ESV; lia).
      vat_open V5.
      zstep. zstep. zstep. vsh vA 8 SV ESV. shz_rd SZVu 1. zstep. zstep. if_false.
      shz_rd SZVu 2. zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.leb_spec (lo8 + 256 * hi8) (mv_prog_len v - pc4)) as [LEf|LEf];
        [ first [brF_f Kf; try clear Kf| if_false]; zstep | first [brF_t Kf; try clear Kf| if_true] ].
      all: zstep. all: zstep. all: vsh vA 32 SV ESV. all: shz_rd SZVu 4. all: zstep. all: zstep. all: if_false.
      1: zstep. 2: zstep. all: zstep.
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: release_frame FR ST5 sp. all: zstep. all: zstep.
      all: apply evtF_done; unfold A_frame_hdr_postA, VSIZE; do 6 eexists.
      all: (split; [unfold hdr_raw_r2, frame_hdr_fun_r2; rewrite H1, H2; replace (255 =? 255) with true by reflexivity; rewrite H3, H4; reflexivity|]).
      all: (split; [exact MU|]); (split; [exact WM|]); (split; [exact MI|]).
      all: (split; [unfold hdr_post_vmc_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2; rewrite H1, H2; replace (255 =? 255) with true by reflexivity; rewrite H3, H4; first [ replace (lo8 + 256 * hi8 <=? mv_prog_len v - pc4) with true by (symmetry; apply Z.leb_le; lia) | replace (lo8 + 256 * hi8 <=? mv_prog_len v - pc4) with false by (symmetry; apply Z.leb_gt; lia) ]; vat_close; exact V5|]).
      all: (split; [exact PB5|]); (split; [exact ST5|]).
      all: exact (SHFIN _ MU).
    -
      first [brF_t K; try clear K| if_true].

      try clear PB2. try clear ST2. try clear SHB2. try clear SZV2. try clear SZP2.
      pose proof SZV3 as SZVu. unfold shz0, VSIZE in SZVu. rewrite N81 in SZVu. unfold shadow_of in SZVu.
      replace (Z.shiftr vA 3 + SHB) with SV in SZVu by (unfold id in ESV; lia).
      vat_open V3.
      zstep. zstep. zstep. vsh vA 8 SV ESV. shz_rd SZVu 1. zstep. zstep. if_false.
      shz_rd SZVu 2. zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.leb_spec lenb (mv_prog_len v - pc2)) as [LEf|LEf];
        [ first [brF_f Kf; try clear Kf| if_false]; zstep | first [brF_t Kf; try clear Kf| if_true] ].
      all: zstep. all: zstep. all: vsh vA 32 SV ESV. all: shz_rd SZVu 4. all: zstep. all: zstep. all: if_false.
      1: zstep. 2: zstep. all: zstep.
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: release_frame FR ST3 sp. all: zstep. all: zstep.
      all: apply evtF_done; unfold A_frame_hdr_postA, VSIZE; do 6 eexists.
      all: (split; [unfold hdr_raw_r2, frame_hdr_fun_r2; rewrite H1, H2; replace (lenb =? 255) with false by (symmetry; apply Z.eqb_neq; exact N255); reflexivity|]).
      all: (split; [exact MU|]); (split; [exact WM|]); (split; [exact MI|]).
      all: (split; [unfold hdr_post_vmc_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2; rewrite H1, H2; replace (lenb =? 255) with false by (symmetry; apply Z.eqb_neq; exact N255); first [ replace (lenb <=? mv_prog_len v - pc2) with true by (symmetry; apply Z.leb_le; lia) | replace (lenb <=? mv_prog_len v - pc2) with false by (symmetry; apply Z.leb_gt; lia) ]; vat_close; exact V3|]).
      all: (split; [exact PB3|]); (split; [exact ST3|]).
      all: exact (SHFIN _ MU).
  Qed.
End FHAr2.
