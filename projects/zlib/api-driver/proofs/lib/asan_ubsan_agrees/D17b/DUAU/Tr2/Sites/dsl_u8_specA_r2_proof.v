(*                      (        R3.4,     ; sites/au/dsl_u8_specA_r2.TAKEN; the site header's BYTECMP: r2 AU dsl_u8 = the 11-15
   AU one, 57/57 -> port by relabelling): the PROOF of the AU site                                    (         ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof. Route: the 11-15       Both DUA/Sp/A_u8FW.v (Lemma
   dsl_u8_specA and its proof) with its pure helpers (A_u16.v zeros_nth / shz_rd, A_flag.v lts_land7 .. fix0, A_u8FW.v pchk8;
   RULING    ) copied below by                         with renames only: Both.DUA.{AddrA, DAImg, ShadowA, LayoutA} ->
   DUAU.{AddrAU, DAUImg, Tr2.ShadowA, Tr2.LayoutA}, A_u8F.{A_DSL_U8F, dsl_u8_postA} -> the AU site file's. dsl_u8 is a leaf:
   no Section hypothesis. Symbol + offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint walk kit (re-exports LibA/StepF) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** RULING     local copies (11-15       Both texts, same names; pure: no image address) *)

(** 11-15 Both DUA/A_u16.v:39-50 zeros_nth, Ltac shz_rd *)

Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

(* an explicit read fact for the shadow byte at granule offset k of a zero-shadow region H (u8ro base zeros) *)
Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

(** 11-15 Both DUA/Sp/A_flag.v: the shadow-address helpers (lts_land7, sxb_small, shr3_off, shr3_lit, vsh, shfin, fix0) *)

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

(** 11-15 Both DUA/Sp/A_u8FW.v: pchk8 *)

(* the payload byte's shadow check at P + o, ending at the byte's load in both granule cases (two goals): the both
   code's sequence is `lb k ; bnez -> (and a2,a0,7 ; blt a2,k -> back)`, the same compare DUA/Sp/A_u16f.pchk closes *)
Ltac pchk8 P len o r LAST SZU EPB SPB NB NBR :=
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mc _) =>
    let SZPc := fresh "SZPc" in
    assert (SZPc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc P len) by (exists r; split; [exact LAST| unfold id in EPB; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of; rewrite <- EPB; exact SZU]);
    let ks := fresh "ks" in let RDP := fresh "RDP" in let AOK := fresh "AOK" in
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz_read OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc P len (P + o) ltac:(lia) ltac:(lia) ltac:(lia) SZPc ltac:(lia)) as (ks & RDP & AOK);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of in RDP; clear SZPc;
    let QS := fresh "QS" in set (QS := Z.shiftr (P + o) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) in *;
    let RDQ := fresh "RDQ" in
    assert (RDQ : ov_read_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.ov_rdn, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.rdn_unfold, RDP; reflexivity);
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

Section U8Ar2.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  Theorem dsl_u8_specA_r2_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.

  intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS.
    (* the preamble is DUA/Sp/A_u16f.dsl_u16_specA's (the same 22 premises, the same frame 16) *)
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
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
                  = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1).
    { unfold shz_bytes, nshz. rewrite length_app, repeat_length. cbn [length].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (HNS : Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) = Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))).
    { rewrite NBv. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id; [reflexivity|]. Z.div_mod_to_equations. lia. }
    rewrite HNS in FPS. clear HNS.
    assert (SP0 : 0 <= Z.shiftr (mv_prog v) 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SP1 : Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= sp - 16).
    { rewrite NBv. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SVR : (Z.shiftr vA 3 + SHB + 81 <= vA
                   /\ Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= vA)
                  \/ (vA + 648 <= Z.shiftr vA 3 + SHB /\ vA + 648 <= Z.shiftr (mv_prog v) 3 + SHB)).
    { rewrite NBv. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity. clearbody SV.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *. assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity.
    clearbody SPB.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.A_DSL_U8F.
    (* +0x00 add sp,-16 ; +0x04 sd ra,8(sp) *)
    zstep. carve_frame 16%nat ST. zstep.
    (* +0x08 and a1,a0,7 ; +0x0c bnez -> unimp: UBSan check 1, V is 8-aligned (U_u8's closer) *)
    zstep. zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 vA) by lia. brF_f K0. clear K0.
    (* +0x10 auipc ; +0x14 ld the GOT cell ; +0x18 ld the shadow base ; +0x1c add a1,a0,16 ; +0x20 srl ; +0x24 add *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* +0x28 lbu shadow(V+16) ; +0x2c bnez -> report *)
    vsh vA 16 SV ESV. shz_rd SZV 2. zstep. zstep. if_false.
    (* +0x30 add a2,a0,32 ; +0x34 srl ; +0x38 add ; +0x3c lbu shadow(V+32) ; +0x40 bnez -> report *)
    zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV 4. zstep. zstep. if_false.
    (* +0x44 ld frame_end ; +0x48 ld pc ; +0x4c bgeu pc,frame_end *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
    - (* a byte is left in the frame *)
      brF_f K2. clear K2.
      (* +0x50 srl a5,a0,3 ; +0x54 add ; +0x58 lbu shadow(V) ; +0x5c bnez -> report *)
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia). shz_rd SZV 0. fix0. zstep. zstep. if_false.
      (* +0x60 lbu shadow(V+16) again ; +0x64 bnez -> report *)
      shz_rd SZV 2. zstep. zstep. if_false.
      (* +0x68 ld prog ; +0x6c add pc+1 ; +0x70 add prog+pc ; +0x74 sd pc+1 at V+16 *)
      zstep. zstep. zstep. zstep.
      (* +0x78 bltu prog+pc,prog -> unimp: UBSan check 2 *)
      zstep. brF_f K3. clear K3.
      (* +0x7c snez ; +0x80 seqz ; +0x84 xor ; +0x88 beqz -> unimp: UBSan check 3 *)
      zstep. zstep. zstep. rewrite (ptr_guard_xor (mv_prog v) (mv_prog v + mv_pc v)) by lia.
      zstep. brF_f K4. clear K4.
      (* +0x8c beqz prog -> unimp: UBSan check 4 *)
      zstep. brF_f K5. clear K5.
      (* +0x90 srl a1,a0,3 ; +0x94 add a1,a1,a3 ; +0x98 lb the payload byte's shadow ; +0x9c bnez ; (+0xbc and ; +0xc0 blt) *)
      zstep. zstep.
      pchk8 (mv_prog v) (mv_prog_len v) (mv_pc v) r LAST SZU EPB SPB NB NBR.
      (* +0xa0 lbu the byte ; +0xa4 j +0xac ; +0xac ld ra ; +0xb0 add sp,16 ; +0xb4 ret *)
      all: destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      all: pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB1.
      all: zstep; zstep.
      all: zstep; release_frame FR ST sp; zstep; zstep.
      all: apply evtF_done; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_postA.
      all: do 7 eexists; split;
             [ unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT1);
               rewrite ZB1; reflexivity |].
      all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [| split; [exact PB| split; [exact ST| shfin GOT SHV N81 SZV ESV r LAST SZU EPB]]].
      (* the UBSan twin's closing of the VAT conjunct (                      ) *)
      all: unfold u8_pc; vat_close.
      all: replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT1).
      all: exact V.
    - (* the frame is spent: +0xa8 li a0,0 ; +0xac ld ra ; +0xb0 add sp,16 ; +0xb4 ret *)
      brF_t K2. clear K2.
      zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_postA.
      assert (E0 : (mv_pc v <? mv_frame_end v) = false) by (apply Z.ltb_ge; lia).
      do 7 eexists. split; [unfold u8_val; rewrite E0; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| split; [exact ST| shfin GOT SHV N81 SZV ESV r LAST SZU EPB]]].
      (* the UBSan twin's closing of the VAT conjunct (                      ) *)
      unfold u8_pc. vat_close. rewrite E0. exact V.
  Qed.

End U8Ar2.
