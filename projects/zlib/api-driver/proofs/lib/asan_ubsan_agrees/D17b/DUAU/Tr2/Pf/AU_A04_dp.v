(* EDITION 2 (                   ; SUPERSEDES                                 , placed in     ): built over the AU site
   Sites/deflatePending_siteO_r2 STATEMENT EDITION 3 (                  ,            's            option B;          's
   notice       ). Changes, dpend4A only: (1) ONE premise added right after the two shadow-byte premises, the site's new one
   word for word: ShadowWrA.shw psegs m (ac_fr F + A_TR_LOCALS) A_TR_LOCALS_N (the locals band's shadow writable; the top
   closes it by Sp/A_fkbandA.fkband_actxA 0ae87209 at FB = ac_fr F); it is passed to the site; (2) the site's band bounds are
   now ac_fr F + 64 <= pp / pb: 128 and 144 meet them (the same lia); plus the Require of ShadowWrA ASpFrame. dpar4A and
   shz_loc4 byte-identical. *)
(*          (               )            (row AU_A04,                              ; the second piece the row holder            
   handed over       ;                 list       ): D17b/DUAU/Tr2/Pf/AU_A04_dp.v = arm 4's deflateParams and deflatePending calls
   on the r2 ASan+UBSan (AU) image as PREMISE wrappers of the two placed AU sites, at the instance LIBA / HPA:
   - [dpar4A]  Sites.deflateParams_siteO_r2 with (1) its three model-guard premises (d2 / flush-or-deflate_bad / c1 = false)
               replaced by the stream's facts ZdRdiBlkDefU.dsk_blk ds (want_def's block site) and BudKeepC.Pdef (d_t d) z ds
               (the row's MPSd at PSd), and (2) its stack premise over PARAMS_STACK_A replaced by the arm's ARM_STACK_A one;
               the guards by ZdRdiBlkDefU.lf2_d2_false / symlo_c1_false and ZdNoGuardU.rdi_deflate_bad_false (Pdef's dsk_rdi);
   - [dpend4A] Sites.deflatePending_siteO_r2 at the arm's two locals pp = ac_fr F + 128 / pb = ac_fr F + 144 (ASpFrame
               pending.i / bits.i): the band / alignment / apartness premises from ac_fr F mod 32 = 0 (actx_siteA), the two
               shz premises from the shadow bytes 4 the walk writes at shadow_of (ac_fr F) + 16 / + 18, the stack premise over
               ARM_STACK_A. HOW EACH SHADOW BYTE GIVES THE SITE's shz ([shz_loc4]): FB mod 32 = 0 and o in {128, 144},
               so [FB + o, FB + o + 4) lies in ONE granule whose shadow byte is shadow_of FB + o / 8 (= + 16 / + 18);
               that byte is 4, so ShadowA.shz holds with last byte r = 4 (shz_last_ok: 1 <= 4 <= 7 and (FB + o + 3) mod 8
               = 3 < 4; nshz = 1, so shz_bytes = [4]) - a 4-byte local with shadow 04, as deflatePending's 4-byte stores
               check it.
   The guards are PROVED here from placed image-free laws (the 11-15 route): d2 by                                
   (dsk_blk's r_lf2), c1 by ZdRdiBlkDefU.symlo_c1_false (dsk_blk's r_symlo), the flush-or-deflate_bad disjunct by its right
   side, DU/Zd/ZdNoGuardU.rdi_deflate_bad_false (Pdef's second conjunct, ZdRdiDefU.dsk_rdi ds z); the stack rooms by
   Sp/ShadowKitA.shz0_sub (PARAMS_STACK_A / PEND_STACK_A <= ARM_STACK_A).
   Section hypotheses (placed statements): DPAR, DPEND. The posts and the call register files are the sites' own.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader DeflateGz DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdNoGuardU ZdRdiBlkDefU.   (* image-free: dsk_rdi, dsk_blk, the guard laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudKeepC.   (* Pdef *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflateParams_siteO_r2 deflatePending_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
Local Notation wz z := (Z_to_bv 64 z).
Module DP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.
Module DPD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.

(** one 4-byte local of target_run's fake frame FB at FB + o (o mod 8 = 0) with shadow byte 4: addressable for 4 bytes *)
Lemma shz_loc4 : forall (m : mem) FB o, FB mod 32 = 0 -> 0 <= FB -> 0 <= o -> o mod 8 = 0 ->
  rw_cells psegs m (shadow_of FB + o / 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)] ->
  shz psegs m (FB + o) 4.
Proof.
  intros m FB o F32 F0 O0 O8 C.
  assert (SP : shadow_of (FB + o) = shadow_of FB + o / 8).
  { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  assert (NS : nshz (FB + o) 4 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (E : (FB + o + 4 - 1) / 8 = (FB + o) / 8) by (Z.div_mod_to_equations; lia).
    rewrite E. replace ((FB + o) / 8 - (FB + o) / 8 + 1) with 1 by lia. reflexivity. }
  exists 4. split.
  - unfold shz_last_ok. right. split; [lia|]. Z.div_mod_to_equations. lia.
  - unfold shz_bytes. rewrite NS. cbn [Nat.pred repeat app]. rewrite SP.
    destruct C as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
Qed.

Section Dp4AU.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the two placed AU sites *)
  Hypothesis DPAR : DP.deflateParams_siteO_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis DPEND : DPD.deflatePending_siteO_r2_stmt LIBA HPA AI glob_shzA.

  (** [dpar4A]: deflateParams(s, level, strategy) from the arm, the three model guards from the stream's facts *)
  Lemma dpar4A : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (slot : N) (z : zstrm) (ds : deflate_state) (hnv lvl strat oc sout : Z)
      (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAc LIBA HPA AI glob_shzA F RNG d s m c -> dinv d ->
    (slot < 16)%N ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty
      = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_def z ds); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hnv |} ->
    Z.land hnv DEF_USED <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 sout)] ->
    DP.zs_curwA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 oc) ->
    0 <= sout < 2^64 ->
    0 <= oc <= 16384 -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.Pdef (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) z ds ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) ARM_STACK_A ->
    bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
      (DP.dpar_postA_r2 LIBA HPA AI glob_shzA F RNG d s m c slot z ds hnv lvl strat oc sout FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0)) (Z_to_bv 64 lvl) (Z_to_bv 64 strat) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz DP.A_DEFLATEPARAMS_r2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d s m c slot z ds hnv lvl strat oc sout x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
           x26 x27 x28 x29 x30 x31 FR fc AOK FP MC DI SLT NTH USED SO CUR SOR OCR LVR STR BLK PD STK RA FC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    unfold ARM_STACK_A in ALS.
    eapply (DPAR F RNG d s m c slot z ds hnv lvl strat oc sout x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
              x24 x25 x26 x27 x28 x29 x30 x31 FR fc).
    - exact AOK.
    - exact FP.
    - exact MC.
    - exact DI.
    - exact SLT.
    - exact NTH.
    - exact USED.
    - exact SO.
    - exact CUR.
    - exact SOR.
    - exact OCR.
    - exact LVR.
    - exact STR.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.lf2_d2_false ds lvl strat (proj1 BLK)).
    - right. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdNoGuardU.rdi_deflate_bad_false _ ds z 0 oc Z_BLOCK (proj1 (proj2 PD))).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.symlo_c1_false ds lvl strat (proj2 BLK)).
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in STK |- *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [| | | | | exact STK]; unfold DP.PARAMS_STACK_A, ARM_STACK_A; lia.
    - exact RA.
    - exact FC.
  Qed.

  (** [dpend4A]: deflatePending(s, &pend, &bits) from the arm at its two locals FB + 128 / FB + 144 *)
  Lemma dpend4A : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (slot : N) (z : zstrm) (ds : deflate_state) (hnv : Z) (jp jb : word)
      (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAc LIBA HPA AI glob_shzA F RNG d s m c ->
    (slot < 16)%N ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty
      = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_def z ds); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hnv |} ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_fr F + 128) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jp] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_fr F + 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jb] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (shadow_of (ac_fr F) + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (shadow_of (ac_fr F) + 18) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m
      (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) ARM_STACK_A ->
    bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
      (DPD.dpd_postA_r2 LIBA HPA AI glob_shzA F RNG d s m c ds (ac_fr F + 128) (ac_fr F + 144) jp jb FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0)) (wz (ac_fr F + 128)) (wz (ac_fr F + 144)) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz DPD.A_DEFLATEPENDING_r2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d s m c slot z ds hnv jp jb x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK FP MC SLT NTH C128 C144 S16 S18 SHW STK RA FC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & _).
    pose proof (@ATOP_lo rc) as AL.
    assert (FB0 : 0 <= ac_fr F).
    { pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INF & _) & _).
      pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & _).
      pose proof (FKA _ INF) as FKF.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
      let v := eval vm_compute in AddrAU.img_hi in change AddrAU.img_hi with v in FKF.
      lia. }
    eapply (DPEND F RNG d s m c slot z ds hnv (ac_fr F + 128) (ac_fr F + 144) jp jb x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19
              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc).
    - exact AOK.
    - exact FP.
    - exact MC.
    - exact SLT.
    - exact NTH.
    - lia.
    - lia.
    - lia.
    - lia.
    - clear - FR32. Z.div_mod_to_equations. lia.
    - clear - FR32. Z.div_mod_to_equations. lia.
    - left. lia.
    - exact C128.
    - exact C144.
    - exact (shz_loc4 m (ac_fr F) 128 FR32 FB0 ltac:(lia) eq_refl S16).
    - exact (shz_loc4 m (ac_fr F) 144 FR32 FB0 ltac:(lia) eq_refl S18).
    - exact SHW.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in STK |- *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [| | | | | exact STK]; unfold DPD.PEND_STACK_A, ARM_STACK_A in *; lia.
    - exact RA.
    - exact FC.
  Qed.
End Dp4AU.
