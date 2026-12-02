(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* EDITS (         ,                   ,                ): none: the retarget_r5 output unchanged (Both route: port_r4 +            , retarget_r5 +            ). *)
(* EDITS PIN (         ,                 ; the     's        rule): 3 Section lemma(s) pinned with `Proof using` = the exact Section variables their proofs use (Set Suggest Proof Using      , round zcp6ea): wx_frame [none], wx_stz [none], wx_fkf [none]. Closed types unchanged by construction. *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                           (0 patches). A_infwWX's three client-keep lemmas at zlib's own hooks on the both image (wx_frame, wx_stz, wx_fkf): the template's text but for its Requires: the three statements of the laid                      are the same as the ASan ones, token for token. *)
(* g-residue            (zc item 6, piece Z2; DEV): A_infwWX's three lemmas that read the socket's client keep, at
   zlib's own hooks: wx_frame, wx_stz, wx_fkf with ZcHkStmtIA.zcXA (   's tick and errno) in place of
   A_hookStmt.hook_XA (   's tick and fa_n). The proofs are A_infwWX's (        ); the address facts now also unfold
   errno's cell (RERRNO_A, in the image). A_infwWX's other lemmas are hook-agnostic and are used from there.
   Generated from A_infwWX.v by                   (zcw/wx.subs). NEW. *)
(* zlib 1.4 (              ,           ; m50 red l.92): regenerated from the 1.4 A_infwWX (        ), same ranges 73-74,132-304 and same subs (g-residue zcw/wx.subs), by                      state 7176, the socket's hole S + 68 .. S + 96. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwUwc. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwLmA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwWX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_allocinjXF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbPostA.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation EPI F flagp := [(F, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F, 8); (flagp, 1)].
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0)).

Section Wx.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** ** the frame rule *)
Lemma wx_frame : forall (CI : list (Z * Z)) (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (m m' M4 m3 m2 : mem)
    (OX : Z -> Prop) (sp lo F flagp S pv outp ocap put W WN : Z) (WX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges),
  (* to updatewindow's entry: case R's x_frame premises at M' = m2 = M4 *)
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwX1.xbigA L sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp) S pv outp put W WN) m M4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LBk m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, ocap); (W, WN); (F, 64); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F, 8)] LBk m' M4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m M4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp 17152 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M4 sp 17152 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwX1.xlayA L sp F flagp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwX1.fgeoA L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + 17152 <= sp ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk flagp (flagp + 1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwX4.hblA LBk F flagp ->
  (forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> (0 < ocap -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng outp ocap) -> (0 < WN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng W WN) ->
  0 <= put <= ocap ->
  (forall a, (S <= a < S + 7176) \/ (pv <= a < pv + 112) \/ (outp <= a < outp + ocap) \/ (W <= a < W + WN)
             \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.zcXA a -> OX a) ->
  (* the socket *)
  (forall a, 0 <= a < 2 ^ 64 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (FKBo0 F :: LBk) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp) a -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.zcXA a ->
     ~ (S + 68 <= a < S + 96) ->
     ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp)) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwUwc.eqonUA M4 m3 a) ->
  (* the return's stores: WX inside the state, then the epilogue's *)
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (WX ++ EPI F flagp) m3 m2 -> (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges WX a -> S <= a < S + 7176) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 m2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp - 16384) 16384 ->
  forall a, 0 <= a < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LBk sp a -> ~ OX a ->
    m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None).
Proof using.
  intros CI LBk L m m' M4 m3 m2 OX sp lo F flagp S pv outp ocap put W WN WX KA K0 K1 WM Z0 Z4 LY FG ALO HLO LOSP
    BF BL HBL HCI AS AP AO AW PC OBJ FR3 AG2 WXS WM2 ZC a Ha Hcl Hx.
  pose proof LY as (SP16 & SPr & F1 & F2 & F64 & FL & AF0).
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
  unfold InflCtx6a.IA_CSTK in FR3.
  set (FA := InflCtx6a.fa_ofA sp) in *.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  assert (UA : bv_unsigned (wa a) = a) by (apply wa_unsigned; exact Ha).
  destruct (IbPostA.in_dec (shadow_of (FA - 16384)) (shadow_of FA) a) as [IN | OUT].
  - (* the callees' stack shadow: zero at both ends *)
    unfold stk_shz0 in Z0.
    destruct (IbPostA.mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa).
    destruct (IbPostA.mod_ex sp 16 ltac:(lia) SP16) as (qs & Eqs).
    pose proof (IbPostA.sh_rng (FA - 16384)) as RA. pose proof (IbPostA.sh_rng (sp - 17152)) as RP.
    pose proof (IbPostA.sh_rng FA) as RFA. pose proof (IbPostA.sh_rng sp) as RS.
    assert (NP : Z.of_nat (nshz (sp - 17152) 17152) = 2144).
    { replace (sp - 17152) with (8 * (2 * qs - 2144)) by lia. change 17152 with (8 * 2144). apply IbPostA.nshz_al8; lia. }
    assert (E2048 : Z.of_nat (nshz (FA - 16384) 16384) = 2048).
    { replace (FA - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048).
      apply IbPostA.nshz_al8; lia. }
    assert (Y0 : 2147450880 <= a) by lia.
    assert (B2 : m2 (wa a) = Some (Z_to_bv 8 0)) by (unfold wa; exact (IbPostA.shz0_byte m2 _ _ a ZC ltac:(lia) Y0)).
    assert (B0 : m (wa a) = Some (Z_to_bv 8 0)) by (unfold wa; exact (IbPostA.shz0_byte m _ _ a Z0 ltac:(lia) Y0)).
    split; [rewrite B2, B0; reflexivity|]. intros _.
    rewrite ref_wview_overlay by lia. rewrite B2. discriminate.
  - (* case R's frame to M4, the socket, the return's stores *)
    assert (OBJ4 : forall a0, (S <= a0 < S + 7176) \/ (pv <= a0 < pv + 112) \/ (outp <= a0 < outp + ocap)
                              \/ (W <= a0 < W + WN) -> OX a0).
    { intros a0 [H0|[H0|[H0|H0]]]; apply OBJ;
        [left | right; left | right; right; left | right; right; right; left]; exact H0. }
    destruct (A_infwX4.x_frame CI LBk L m m' M4 M4 OX sp lo F flagp S pv outp ocap put W WN KA K0 K1
                (MemRel.agree_out_refl _ M4) WM Z0 Z4 LY FG ALO HLO LOSP BF BL HBL HCI AS AP AO AW PC OBJ4
                a Ha Hcl Hx) as (E1 & W1).
    assert (NH : ~ ZcHkStmtIA.zcXA a) by (intros H; apply Hx, OBJ; right; right; right; right; exact H).
    assert (NS : ~ (S + 68 <= a < S + 96)) by (intros H; apply Hx, OBJ; left; lia).
    destruct (FR3 a Ha (A_infwWX.aclient_weakenW CI LBk (FKBo0 F :: LBk) sp FA a Hcl ltac:(lia) (fun b Hb => or_intror Hb))
                NH NS OUT) as (E2 & W2).
    assert (E3 : m2 (wa a) = m3 (wa a)).
    { apply AG2. rewrite UA. intros D. destruct (A_infwWX.in_franges_appW _ _ _ D) as [D1|D2].
      - apply Hx, OBJ. left. exact (WXS a D1).
      - exact (A_infwWX.client_not_epi CI LBk L sp lo F flagp a Hcl LY FG ALO LOSP BF BL HBL HCI D2). }
    split; [rewrite E3, E2, E1; reflexivity|].
    intros Hw. apply WM2, W2, W1, Hw.
Qed.

(** ** the stack window's shadow at the return *)
Lemma wx_stz : forall (CI : list (Z * Z)) (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (M4 m3 m2 : mem)
    (sp lo F flagp S : Z) (WX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M4 sp 17152 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwX1.xlayA L sp F flagp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwX1.fgeoA L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + 17152 <= sp ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk flagp (flagp + 1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 ->
  (forall a, 0 <= a < 2 ^ 64 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (FKBo0 F :: LBk) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp) a -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.zcXA a ->
     ~ (S + 68 <= a < S + 96) ->
     ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp)) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwUwc.eqonUA M4 m3 a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (WX ++ EPI F flagp) m3 m2 -> (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges WX a -> S <= a < S + 7176) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA sp - 16384) 16384 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 sp 17152.
Proof using.
  intros CI LBk L M4 m3 m2 sp lo F flagp S WX Z4 LY FG ALO HLO LOSP BF BL AS FR3 AG2 WXS ZC.
  pose proof LY as (SP16 & SPr & F1 & F2 & F64 & FL & AF0). destruct FG as (FKB & FKT).
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
  unfold InflCtx6a.IA_CSTK in FR3.
  set (FA := InflCtx6a.fa_ofA sp) in *.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  destruct (IbPostA.mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa).
  destruct (IbPostA.mod_ex sp 16 ltac:(lia) SP16) as (qs & Eqs).
  pose proof (IbPostA.sh_rng (FA - 16384)) as RA. pose proof (IbPostA.sh_rng (sp - 17152)) as RP.
  pose proof (IbPostA.sh_rng FA) as RFA. pose proof (IbPostA.sh_rng sp) as RS. pose proof (IbPostA.sh_rng F) as RF.
  assert (NP : Z.of_nat (nshz (sp - 17152) 17152) = 2144).
  { replace (sp - 17152) with (8 * (2 * qs - 2144)) by lia. change 17152 with (8 * 2144). apply IbPostA.nshz_al8; lia. }
  assert (E2048 : Z.of_nat (nshz (FA - 16384) 16384) = 2048).
  { replace (FA - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048).
    apply IbPostA.nshz_al8; lia. }
  assert (EKS : AFake_iface.FAKESZ = 11571200) by reflexivity.
  unfold stk_shz0 in Z4 |- *.
  apply (A_infwWX.shz0_keep_pt M4 m2 (sp - 17152) 17152 Z4). intros y Hy. rewrite NP in Hy.
  assert (Y0 : 2147450880 <= y) by lia.
  assert (UY : bv_unsigned (wa y) = y) by (apply wa_unsigned; lia).
  destruct (IbPostA.in_dec (shadow_of (FA - 16384)) (shadow_of FA) y) as [IN | OUT].
  - (* the callees' part: zero at both *)
    unfold wa. rewrite (IbPostA.shz0_byte m2 _ _ y ZC ltac:(lia) Y0).
    rewrite (IbPostA.shz0_byte M4 _ _ y Z4 ltac:(lia) Y0). reflexivity.
  - (* the caller's part: the socket keeps the stack's shadow (client), the stores miss it *)
    assert (E3 : m2 (wa y) = m3 (wa y)).
    { apply AG2. rewrite UY. intros D. destruct (A_infwWX.in_franges_appW _ _ _ D) as [D1|D2].
      - pose proof (WXS y D1) as HS. unfold amem_rng, SHB, HIGHMEM_LO in AS. lia.
      - cbn [MemRel.in_franges] in D2. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. lia. }
    rewrite E3.
    assert (CL : AMalloc_iface.aclient_addr CI (FKBo0 F :: LBk) FA y).
    { right; right; right. exists (8 * (y - 2147450880)). split.
      - left. lia.
      - rewrite IbPostA.shad_shadow. pose proof (IbPostA.sh_rng (8 * (y - 2147450880))) as RY. lia. }
    assert (EQ : A_infwUwc.eqonUA M4 m3 y).
    { apply FR3; [lia | exact CL | unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A; lia
                 | unfold amem_rng, SHB, HIGHMEM_LO in AS; lia | exact OUT]. }
    destruct EQ as (E & _). exact E.
Qed.

(** ** the hbuf frame's cells through the socket: its shadow and the slot-flag pointer at NF + 56 are client memory
    (the frame is a block of the socket's list), so the socket keeps them *)
Lemma wx_fkf : forall (CI : list (Z * Z)) (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (M4 m3 : mem) (F flagp S CSP : Z),
  (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F + 8 -> M4 x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M4 (F + 56) 8 flagp ->
  (forall a, 0 <= a < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (FKBo0 F :: LBk) CSP a -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.zcXA a ->
     ~ (S + 68 <= a < S + 96) -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (CSP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of CSP) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwUwc.eqonUA M4 m3 a) ->
  F mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + 64) -> F + 64 + 16384 <= CSP -> CSP <= 2 ^ 47 ->
  (S + 7176 <= F \/ F + 64 <= S) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 ->
  (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F + 8 -> m3 x <> None)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 (F + 56) 8 flagp.
Proof using.
  intros CI LBk M4 m3 F flagp S CSP N4 C4 FR3 F64 BF FC CH SF AS.
  unfold InflCtx6a.IA_CSTK in FR3.
  destruct (IbPostA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
  pose proof (IbPostA.sh_rng F) as RF. pose proof (IbPostA.sh_rng (CSP - 16384)) as RC.
  pose proof (IbPostA.sh_rng CSP) as RC2.
  assert (EKF : AFake_iface.fk_fsize 0 = 64) by reflexivity.
  assert (F0 : 0 <= F) by (unfold ABase.ablk, ABase.AIMG_HI in BF; lia).
  split.
  - intros x Hx.
    pose proof (bv_unsigned_in_range 64 x) as XR. change (bv_modulus 64) with (2 ^ 64) in XR.
    assert (E : A_infwUwc.eqonUA M4 m3 (bv_unsigned x)).
    { apply FR3; [lia | | | | ].
      - right; right; right. exists (8 * (bv_unsigned x - 2147450880)). split.
        + right; right. exists 0, F, (AFake_iface.fk_fsize 0). split; [left; reflexivity|]. rewrite EKF. lia.
        + rewrite IbPostA.shad_shadow. pose proof (IbPostA.sh_rng (8 * (bv_unsigned x - 2147450880))) as RY. lia.
      - unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A. lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in AS. lia.
      - lia. }
    destruct E as (E & _). unfold Mem.wa in E. rewrite Z_to_bv_bv_unsigned in E. rewrite E. exact (N4 x Hx).
  - apply (A_uwLmA.cell_onA M4 m3 (F + 56) 8 (F + 56) 8%nat flagp); [| lia | lia | lia | change (Z.of_nat 8) with 8; lia
                                                                     | exact C4].
    intros x Hx. pose proof (bv_unsigned_in_range 64 x) as XR. change (bv_modulus 64) with (2 ^ 64) in XR.
    assert (E : A_infwUwc.eqonUA M4 m3 (bv_unsigned x)).
    { apply FR3; [lia | | | | ].
      - right; right; left. exists (FKBo0 F). split; [left; reflexivity|]. cbn [ABase.ab_addr ABase.ab_size].
        rewrite EKF. lia.
      - unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A. unfold ABase.ablk, ABase.AIMG_HI in BF. lia.
      - lia.
      - unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO, SHB in *. lia. }
    destruct E as (E & _). unfold Mem.wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E.
Qed.
End Wx.
