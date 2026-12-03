(*                      (        R3.4,     ; sites/au/dsl_flag_specA_r2.TAKEN;                     BYTECMP dsl_flag EQUAL to the
   11-15 ASan+UBSan build -> port by relabelling): the PROOF of the AU site                                      (         ,
   4c98e76a). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2_proof. Route: the 11-15       Both
   DUA/Sp/A_flagW.v (Lemma dsl_flag_specA, its proof l.115-231) with its pure helpers (A_flag.v, A_u16.v zeros_nth / shz_rd,
   A_u32.v shz0_munch / shz_munch, ShadowKitA.v bytes_at_munch, H_flag.srliw1_small; RULING    ) copied below by                           with
   renames only: Both.DUA.{AddrA, DAImg, ShadowA, LayoutA} -> DUAU.{AddrAU, DAUImg, Tr2.ShadowA, Tr2.LayoutA}, H_flag's names ->
   sites/du/dsl_flag_spec_r2's, the callee A_u8FW.dsl_u8_specA -> the Section Hypothesis dsl_u8_specA_r2 (sites/au,          ).
   Symbol + offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2 dsl_flag_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint walk kit (re-exports LibA/StepF) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** RULING     local copies (11-15       Both texts, same names; switch to their AU twins when built) *)

(** 11-15 Both DUA/A_u16.v:39-50 zeros_nth, Ltac shz_rd *)

Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.
Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

(** 11-15 pkg D17b/DU/Sp/H_flag.v:52 (statement; proof written here) *)

Lemma srliw1_small : forall a, 0 <= a < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 a) 1) = Z.shiftr a 1.
Proof.
  intros a Ha. replace (bv_wrap 32 a) with a.
  2:{ unfold bv_wrap, bv_modulus. rewrite Z.mod_small; [reflexivity| cbn; lia]. }
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.swrap32_id. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  split; [assert (0 <= a / 2) by (apply Z.div_pos; lia); lia| apply Z.div_lt_upper_bound; lia].
Qed.

(** 11-15 Both DUA/Sp/ShadowKitA.v bytes_at_munch (its Section over segs) *)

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

(** 11-15 Both DUA/Sp/A_u32.v shz0_munch / shz_munch *)

Lemma shz0_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 segs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW H MU. unfold shz0, u8ro in *.
  eapply bytes_at_munch; [exact H| exact MU|].
  intros i Hi. rewrite repeat_length in Hi. apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

Lemma shz_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz segs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW (r & LAST & H) MU. exists r. split; [exact LAST|]. unfold u8ro in *.
  eapply bytes_at_munch; [exact H| exact MU|].
  intros i Hi. unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

(** 11-15 Both DUA/Sp/A_flag.v: the shadow-address helpers *)

(* the partial-granule check (x & 7) < k, as blt sees it, from ShadowA.addr_ok *)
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
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

(* lb of a shadow byte k (0 <= k < 128) leaves k *)
Lemma sxb_small : forall k, 0 <= k < 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 -> Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(* a shadow address [Z.shiftr (x + c) 3] for a literal field offset c, as V's aligned granule base plus c / 8 *)
Ltac shr3_lit x c :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity).

(* the shadow address of V's field at literal offset c, as V's shadow base SV (an atom, ESV : id (SV = ...)) plus c / 8 *)
Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  shr3_lit x c;
  replace (Z.shiftr x 3 + k + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) with (SV + k) by (unfold id in ESV; lia).

(* the shadow facts at the end of a read helper's walk, back in the statement's form (the post's last three conjuncts) *)
Ltac shfin GOT SHV N81 SZV ESV r LAST SZU EPB :=
  split; [split; [exact GOT| exact SHV]|];
  split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE; rewrite N81; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV|];
  exists r; split; [exact LAST| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU].

(* granule offset 0: the read facts' [B + 0] as the load's [B] *)
Ltac fix0 := repeat match goal with H : context [?b + 0] |- _ => rewrite Z.add_0_r in H end.

(* the read fact for V's shadow byte at granule k (V's 81 shadow bytes are zero) *)
Ltac vsh_rd SZV k :=
  lazymatch type of SZV with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (B + k)) SZV
                  (nth_error_repeat (Z_to_bv 8 0) n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

(** 11-15 Both DUA/Sp/A_flagW.v: vshz_rd *)

(* the read fact for V's shadow byte at granule k, at the walk's CURRENT memory: V's 81 shadow bytes are zero there
   because they were at the entry (SZV0, the statement's form) and no write so far touched the shadow band (MU, BAND);
   the base as the atom SV (ESV), the form the walk's loads and V's shadow footprint use *)
Ltac vshz_rd SZV0 MU BAND N81 ESV vA k :=
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mx _) =>
    let H := fresh "SZc" in
    assert (H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU]);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 in H; rewrite N81 in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of in H;
    let E := fresh "E" in
    pose proof ESV as E; unfold id in E; rewrite <- E in H; clear E;
    shz_rd H k; clear H
  end.

Section FlagAr2.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  (** the callee: sites/au/dsl_u8_specA_r2 (11-15 Both DUA/Sp/A_u8FW.dsl_u8_specA) *)
  Hypothesis dsl_u8_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.

  Theorem dsl_flag_specA_r2_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_specA_r2_stmt.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_specA_r2_stmt.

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
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    (* V's 81 shadow bytes, at its aligned base *)
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    (* the footprint of V's shadow with its literal length, beside the statement's form FVS0 (the callee's premise) *)
    pose proof FVS0 as FVS. rewrite N81 in FVS. unfold shadow_of in FVS. change (Z.of_nat 81) with 81 in FVS.
    (* the whole run's writes: V's pc (dsl_u8), V's bits / nbits, the stack below sp (this frame's 48, dsl_u8's 16) *)
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 64, sp)] m) as MU; pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 64, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    (* V's window decides where its shadow bytes lie; the stack is above them *)
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 64).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    (* V's shadow base as an atom (the walk kit's address arithmetic does not see through Z.shiftr); value hidden *)
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    vat_open V.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.A_DSL_FLAG.
    (* +0x00 add sp,-48 ; sd ra ; sd s0 ; sd s1 ; sd s2 ; sd s3 ; sd s4 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    (* +0x1c mv s0,a0 ; and a0,a0,7 ; bnez -> unimp: V is 8-aligned (u8_pre) *)
    zstep. zstep. zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 vA) by lia. brF_f K0. clear K0.
    (* +0x28 auipc ; ld GOT ; ld shadow base ; +0x34 add s2,s0,580 ; srl ; add *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* lb shadow(V+580) ; bnez *)
    vsh vA 580 SV ESV. vshz_rd SZV0 MU BAND N81 ESV vA 72.
    zstep. zstep. if_false.
    (* +0x48 lw nbits ; add s1,s0,576 ; bnez nbits *)
    zstep. zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small (mv_nbits v)) by lia.
    zstep.
    destruct (Z.eqb_spec (mv_nbits v) 0) as [NZ0|NNZ].
    - (* the reservoir is empty: refill from one operand byte, by dsl_u8 *)
      brF_f K1. clear K1.
      (* +0x54 mv a0,s0 ; jal dsl_u8 *)
      zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (SZV1 : shz0 psegs mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU]);
        assert (SZP1 : shz psegs mx (mv_prog v) (mv_prog_len v)) by (eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]) end.
      (* dsl_u8 on this frame's sp (sp - 48); its 16 premises, its six footprint premises by the call *)
      call (dsl_u8_specA_r2 RNG (sp + -48) vA v payload lo);
        [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| split; [exact GOT| exact SHV]
        | exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
      rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
      rename MI0 into MI.
      (* the shadow base cells at the memory dsl_u8 left (the entry's GOT / SHV may or may not have come over the call) *)
      try clear GOT. try clear SHV. destruct SHB2 as [GOT SHV].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
      (* the UBSan twin's reading of the byte: (a, pc1) = obyte fe payload pc *)
      clear V1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn_in V2.
      destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in V2 |- *.
      pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
      vat_open V2.
      (* +0x5c srl ; add ; lb shadow(V+576) ; bnez *)
      zstep. zstep. vsh vA 576 SV ESV. vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false.
      (* +0x6c sw a0,0(s1): bits := the byte *)
      zstep.
      (* +0x70 lb shadow(V+580) ; bnez ; li a0,8 ; sw: nbits := 8 *)
      vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false. zstep. zstep.
      (* +0x80 lb shadow(V+580) ; bnez ; lw nbits ; add -1 ; sw *)
      vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false.
      zstep. try (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small by lia). zstep. zstep.
      (* +0x94 srl ; add ; lb shadow(V+576) ; bnez *)
      zstep. zstep. vsh vA 576 SV ESV. vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false.
      (* +0xa4 lw bits ; srlw ; and ; sw *)
      zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small a) by lia.
      zstep. rewrite (srliw1_small a) by lia. zstep. zstep.
      (* +0xb4 ld ra ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; ld s4 ; add sp,48 ; ret *)
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST2 sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_postA. do 10 eexists.
      split.
      { unfold flag_val, flag_bits. replace (mv_nbits v =? 0) with true by (symmetry; apply Z.eqb_eq; exact NZ0).
        rewrite H1. cbn [fst]. reflexivity. }
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [| split; [exact PB2| split; [exact ST2| split; [split; [exact GOT| exact SHV]| split]]]].
      + unfold flag_vmc, flag_bits, flag_nbits, flag_pc. replace (mv_nbits v =? 0) with true by (symmetry; apply Z.eqb_eq; exact NZ0).
        rewrite H1. cbn [fst snd]. change (8 - 1) with 7. vat_close. exact V2.
      + unfold VSIZE. eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU].
      + eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU].
    - (* bits pending: nbits - 1 *)
      brF_t K1. clear K1.
      (* +0x80 lb shadow(V+580) ; bnez ; lw nbits ; add -1 ; sw *)
      vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false.
      zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small (mv_nbits v)) by lia. zstep. zstep.
      (* +0x94 srl ; add ; lb shadow(V+576) ; bnez *)
      zstep. zstep. vsh vA 576 SV ESV. vshz_rd SZV0 MU BAND N81 ESV vA 72. zstep. zstep. if_false.
      (* +0xa4 lw bits ; srlw ; and ; sw *)
      zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small (mv_bits v)) by lia.
      zstep. rewrite (srliw1_small (mv_bits v)) by lia. zstep. zstep.
      (* +0xb4 ld ra ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; ld s4 ; add sp,48 ; ret *)
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_postA. do 10 eexists.
      split. { unfold flag_val, flag_bits. replace (mv_nbits v =? 0) with false by (symmetry; apply Z.eqb_neq; exact NNZ). reflexivity. }
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [| split; [exact PB| split; [exact ST| split; [split; [exact GOT| exact SHV]| split]]]].
      + unfold flag_vmc, flag_bits, flag_nbits, flag_pc. replace (mv_nbits v =? 0) with false by (symmetry; apply Z.eqb_neq; exact NNZ).
        vat_close. replace (mv_nbits v - 1) with (mv_nbits v + -1) by lia. exact V.
      + unfold VSIZE. eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU].
      + eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU].
  Qed.

End FlagAr2.
