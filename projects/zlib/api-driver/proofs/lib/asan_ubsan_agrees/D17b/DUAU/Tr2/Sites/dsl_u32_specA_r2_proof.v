(*                               (sites/au/dsl_u32_specA_r2.TAKEN,                                      ;            's word
         ; reviewer            ): the PROOF of the AU site                                     (         ,         ), module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2_proof. Port of the 11-15 ASan+UBSan (      Both,
   replay-free) proof DUA/Sp/A_u32W.v dsl_u32_specA by RENAMES only (                          Both.DUA.{AddrA, DAImg} ->
   DUAU.{AddrAU, DAUImg}; Both.DUA.{ShadowA, LayoutA} -> DUAU.Tr2.*; A_u32.{A_DSL_U32, dsl_u32_postA} -> the AU site file's; the
   callee A_u8FW.dsl_u8_specA -> the Section Hypothesis dsl_u8_specA_r2 =                                      , proved by
            ). BYTECMP: r2 AU dsl_u32 = the 11-15 AU one (29/29: frame 32, four dsl_u8 calls, the 32-bit combine). RULING     
   ShadowKitA.bytes_at_munch and A_u32.shz0_munch / shz_munch are copied here under their names (the AU kits,             , are
   not in       yet), as          's dsl_flag proof does. The       DU texts used (U_u8, U_u32, H_u16): image-free value
   functions only (u8_val / u8_pc / u8_pre, u32_val / u32_pc / u32_fun / obyte / obyte_range). Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import dsl_u8_specA_r2 dsl_u32_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(**     copy of 11-15 Both ShadowKitA.v bytes_at_munch (the AU ShadowKitA kit,             , is not in       yet) *)
Section WithSegsK.
Variable segs : list Segment.   (* as ShadowKitA's Section WithSegs *)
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
End WithSegsK.

(**     copies of 11-15 Both A_u32.v shz0_munch / shz_munch (the AU A_u32 kit is not in       yet) *)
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

Section U32A.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  (** the callee: the AU dsl_u8 contract (                                  ; 11-15 Both A_u8FW.dsl_u8_specA) *)
  Hypothesis dsl_u8_specA_r2 : dsl_u8_specA_r2_stmt.

  Lemma dsl_u32_specA_r2_proof : dsl_u32_specA_r2_stmt.
  Proof.
    unfold dsl_u32_specA_r2_stmt.
    intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS.
    (* the preamble is the holder's (the ASan walk), with the UBSan twin's HL and PBB *)
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    (* the whole run's writes: V's pc and the stack below sp (this frame's 32 and dsl_u8's 16) *)
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (sp - 48, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    vat_open V.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2.A_DSL_U32.
    (* +0x00 add sp,-32 ; sd ra ; sd s0 ; sd s1 ; sd s2 ; mv s0,a0 ; jal dsl_u8 *)
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (SZV1 : shz0 psegs mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]);
      assert (SZP1 : shz psegs mx (mv_prog v) (mv_prog_len v)) by (eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]) end.
    (* byte 1: dsl_u8 on this frame's sp (sp - 32); its 16 premises, its six footprint premises by the call *)
    call (dsl_u8_specA_r2 RNG (sp + -32) vA v payload lo);
      [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| split; [exact GOT| exact SHV]
      | exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    rename MI0 into MI.
    clear V1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn_in V2.
    destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in V2 |- *.
    pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
    (* +0x1c mv s1,a0 ; mv a0,s0 ; jal dsl_u8 (byte 2) *)
    zstep. zstep. zstep.
    call (dsl_u8_specA_r2 RNG (sp + -32) vA (set_pc v pc1) payload lo);
      [exact V2| exact PB2| exact MI| | exact ST2| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| exact SHB2
      | exact SZV2| exact SZP2| exact RV| exact RP| exact VIM|].
    { destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
    rename PC into V3. rename PC0 into PB3. rename PC1 into ST3. rename PC2 into SHB3. rename PC3 into SZV3. rename POST into SZP3.
    rename MI0 into MI.
    clear V2. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in V3.
    destruct (obyte (mv_frame_end v) payload pc1) as [b pc2] eqn:H2. cbn [fst snd] in V3 |- *.
    pose proof (obyte_range (mv_frame_end v) payload pc1 ltac:(lia)) as [R2 P2]. rewrite H2 in R2, P2. cbn [fst snd] in R2, P2.
    (* +0x28 sll a0,a0,8 ; or s2,a0,s1 ; mv a0,s0 ; jal dsl_u8 (byte 3) *)
    zstep. zstep. rewrite (shl_mod64_small b 8) by lia. rewrite (lor_pow2 8 a b) by lia.
    zstep. zstep.
    call (dsl_u8_specA_r2 RNG (sp + -32) vA (set_pc v pc2) payload lo);
      [exact V3| exact PB3| exact MI| | exact ST3| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| exact SHB3
      | exact SZV3| exact SZP3| exact RV| exact RP| exact VIM|].
    { destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
    rename PC into V4. rename PC0 into PB4. rename PC1 into ST4. rename PC2 into SHB4. rename PC3 into SZV4. rename POST into SZP4.
    rename MI0 into MI.
    clear V3. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in V4.
    destruct (obyte (mv_frame_end v) payload pc2) as [c pc3] eqn:H3. cbn [fst snd] in V4 |- *.
    pose proof (obyte_range (mv_frame_end v) payload pc2 ltac:(lia)) as [R3 P3]. rewrite H3 in R3, P3. cbn [fst snd] in R3, P3.
    (* +0x38 mv s1,a0 ; mv a0,s0 ; jal dsl_u8 (byte 4) *)
    zstep. zstep. zstep.
    call (dsl_u8_specA_r2 RNG (sp + -32) vA (set_pc v pc3) payload lo);
      [exact V4| exact PB4| exact MI| | exact ST4| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| exact SHB4
      | exact SZV4| exact SZP4| exact RV| exact RP| exact VIM|].
    { destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
    rename PC into V5. rename PC0 into PB5. rename PC1 into ST5. rename PC2 into SHB5. rename PC3 into SZV5. rename POST into SZP5.
    rename MI0 into MI.
    clear V4. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in V5.
    destruct (obyte (mv_frame_end v) payload pc3) as [d pc4] eqn:H4. cbn [fst snd] in V5 |- *.
    pose proof (obyte_range (mv_frame_end v) payload pc3 ltac:(lia)) as [R4 P4]. rewrite H4 in R4, P4. cbn [fst snd] in R4, P4.
    (* +0x44 sll a0,a0,24 ; sll s1,s1,16 ; or a0,a0,s1 ; or a0,a0,s2 ; sll a0,a0,32 ; srl a0,a0,32 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (shl_mod64_small d 24), (shl_mod64_small c 16) by lia.
    rewrite (lor_pow2 24 (c * 2^16) d) by lia.
    replace (c * 2^16 + d * 2^24) with ((c + d * 2^8) * 2^16) by lia.
    rewrite (lor_pow2 16 (a + b * 256) (c + d * 2^8)) by lia.
    rewrite (Z.mod_small (a + b * 256 + (c + d * 2^8) * 2^16) 4294967296) by lia.
    (* +0x5c ld ra ; ld s0 ; ld s1 ; ld s2 ; add sp,32 ; ret *)
    vat_open V5. zstep. zstep. zstep. zstep. release_frame FR ST5 sp. zstep. zstep.
    apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2.dsl_u32_postA. do 9 eexists.
    split. { unfold u32_val, u32_fun. rewrite H1, H2, H3, H4. cbn [fst].
             replace (a + 256 * b + 65536 * c + 16777216 * d) with (a + b * 256 + (c + d * 2^8) * 2^16) by lia. reflexivity. }
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [| split; [exact PB5| split; [exact ST5| split; [exact SHB5| split; [exact SZV5| exact SZP5]]]]].
    unfold u32_pc, u32_fun. rewrite H1, H2, H3, H4. cbn [snd]. vat_close. exact V5.
  Qed.
End U32A.
