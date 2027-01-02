From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require GzHeader Deflate DeflateGz DeflateGzSw4 RefDeflatePost
  DeflInvBk DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.    
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4PreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4RunA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4PostA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4KeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdGzxA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4F6A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4E12A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.    
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflOblA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflSafeDefsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdDfactsWAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdDfactsWGAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflTopWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdNormW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflPostGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD ZtMsgKeepD ZtMsgKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DS6 DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec StoreOk DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation K := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Lemma zrfo_casesG : forall za zf hdr (m : mem) (BL : N -> option ablk3) HA pv z ds S p gh K sp inp outp resv cur ma
    (inb : list Z) out_cap olen a,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m BL HA pv z ds S p gh -> 0 <= hdr -> 0 <= olen <= out_cap ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.ZRFo K S sp p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflW4A.zp_ofB inp outp resv za zf cur ma)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzhead ds gh) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall inb out_cap z))) olen) a ->
  (sp - K <= a < sp - K + K) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) a.
Proof.
  intros za zf hdr m BL HA pv z ds S p gh K sp inp outp resv cur ma inb out_cap olen a SA H0 OL Ha.
  pose proof SA as SA0. destruct SA0 as (_ & PS & _ & _ & _ & _ & _ & _ & _ & _ & DZ & _).
  destruct DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LW & LP & LH & LB & _).
  pose proof (ZdDeflW4PreA.ds_regionsA za zf hdr m BL HA pv z ds S p gh SA H0) as RG.
  assert (IN5 : forall R, In R [(S, ZdRepA.DS_SIZE_A); (DSLayout.p_window p, arr_len (ds_window ds));
                  (DSLayout.p_prev p, 2 * arr_len (ds_prev ds)); (DSLayout.p_head p, 2 * arr_len (ds_head ds));
                  (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds))] ->
                fst R <= a < fst R + snd R ->
                MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) a).
  { intros R HR Hx. destruct (RG R HR) as (b & blk & Hb & Eb & L1 & L2 & _).
    apply ZdDeflW4KeepA.in_franges_app_intro. left.
    apply (ZdDeflW4KitA.in_rngs_blk BL pv ds b blk a Hb Eb). lia. }
  unfold DeflBlkApi6_free.ZRFo, DS6.ds6_SIZE, ZSLayout.zsl_SIZE, ZdDeflW4A.zp_ofB in Ha.
  cbn [MemRel.in_franges ZSLayout.zp_out ds_w_size ds_hash_size ds_lit_bufsize set_strm set_gzhead] in Ha.
  rewrite PS in Ha.
  destruct Ha as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]].
  - left. exact H.
  - right. apply (IN5 (S, ZdRepA.DS_SIZE_A)); [left; reflexivity | cbn [fst snd]; unfold ZdRepA.DS_SIZE_A; exact H].
  - right. apply (IN5 (DSLayout.p_window p, arr_len (ds_window ds))); [right; left; reflexivity | cbn [fst snd]; lia].
  - right. apply (IN5 (DSLayout.p_prev p, 2 * arr_len (ds_prev ds))); [do 2 right; left; reflexivity | cbn [fst snd]; lia].
  - right. apply (IN5 (DSLayout.p_head p, 2 * arr_len (ds_head ds))); [do 3 right; left; reflexivity | cbn [fst snd]; lia].
  - right. apply (IN5 (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds)));
      [do 4 right; left; reflexivity | cbn [fst snd]; lia].
  - right. apply ZdDeflW4KeepA.in_franges_app_intro. left. exact (ZdDeflW4KitA.in_rngs_pv BL pv ds a H).
  - right. apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [MemRel.in_franges]. left. lia.
Qed.

Lemma outside_app_l : forall (A B : list (Z * Z)) x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (A ++ B) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside A x.
Proof.
  induction A as [|[lo hi] A IH]; intros B x H; cbn [app outside] in *; [exact I|].
  destruct H as [H1 H2]. split; [exact H1 | exact (IH B x H2)].
Qed.

Lemma outside_app_r : forall (A B : list (Z * Z)) x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (A ++ B) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside B x.
Proof.
  induction A as [|[lo hi] A IH]; intros B x H; cbn [app outside] in *; [exact H | exact (IH B x (proj2 H))].
Qed.

Lemma blk_rngs_ivls : forall (BL : N -> option ablk3) ds x,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflW4A.blk_rngsA BL ds) x -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA BL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds)) x.
Proof.
  intros BL ds x. unfold ZdDeflW4A.blk_rngsA, ZdDeflRepA.blk_ivlsA. generalize (LibRepA.def_blksA ds) as ids.
  induction ids as [|b ids IH]; cbn [flat_map]; [cbn [MemRel.in_franges]; tauto|].
  destruct (BL b) as [blk|]; cbn [app MemRel.in_franges outside].
  - intros [H|H] [O1 O2]; [apply O1; lia | exact (IH H O2)].
  - exact IH.
Qed.

Lemma strm_rngs_ivls : forall (BL : N -> option ablk3) pv ds (R : list (Z * Z)) x,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.strm_rngsA BL pv ds) x -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.strm_ivlsA BL pv ds ++ R) x.
Proof.
  intros BL pv ds R x H O. apply outside_app_l in O. rewrite ZdDeflW4A.strm_rngsA_blk in H.
  unfold ZdStmtA.strm_ivlsA in O. cbn [MemRel.in_franges outside] in H, O. destruct O as [O1 O2].
  destruct H as [H|H]; [apply O1; lia | exact (blk_rngs_ivls BL ds x H O2)].
Qed.

Section Srep.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Lemma srep_at_runGA : forall za zf hdr (m m' : mem) L HA pv z ds S p gh (inb : list Z) cap flush inp outp resv cur ma
    (gzh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header),
  let X := fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.deflate_core_g gzh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzhead ds gh) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall inb cap z))) flush) in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZR6a m' S p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflW4A.zp_ofB inp outp resv za zf cur ma) X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.lzk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzhead ds gh) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall inb cap z))) X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.zmsg_defA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflW4A.zmsg_mapA cur ma (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X))) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2^64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2^64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2^64 ->
  -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_data_type (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2^31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_rangesA X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.dinv_mA X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_shA m' X S p ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdNormW.normw X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds))
    S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh inb cap flush inp outp resv cur ma gzh X SA WM ZR LZ EMA TIR TOR ADR DTR
         RG IM SH.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _ & _ & _ & _ & _ & _ & _ & _ & IV0 & _).
  destruct ZR as (SC & AR & TL & WA & PA & HDA & PBA & ZL & _ & _). rewrite PS in ZL.
  apply ZdDeflW4A.zsl_scalars_BA in ZL.
  pose proof (DeflInvBk.dkeep_of_bk _ _
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflPostGU.bk_deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z)))
                   flush)) as DK.
  fold X in DK. destruct DK as (ESB & EWB & EPB & EHB & EBB & _).
  cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk set_gzhead set_strm] in ESB, EWB, EPB, EHB, EBB.
  assert (GX : ds_gzhead X = gh).
  { pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)
      as G.
    fold X in G. unfold ZtKeepD.gzk in G. rewrite G. reflexivity. }
  destruct LZ as (LW0 & LH0 & LL0 & LW & LP & LH & LB & _).
  cbn [ds_w_size ds_hash_size ds_lit_bufsize set_strm set_gzhead] in LW0, LH0, LL0, LW, LP, LH, LB.
  pose proof SZ0 as SZ1.
  destruct SZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & AW & AP & AH & AB & _).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflPostGU.szg_deflate_core_g_fields gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z)))
              flush) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  assert (SZ : ZdRepA.dsizesA X)
    by exact (ZdDeflRepA.dsizesA_after ds X SZ1 E1 E2 E3 E4 E5 E6 E7 LW0 LH0 LL0 LW LP LH LB).
  assert (IV : ZdRepA.dsk_invA X S p)
    by (apply (ZdDeflRepA.dsk_invA_after ds X S p IV0 IM); clear - LW LP LH LB AW AP AH AB; lia).
  exact (ZdDeflW4KeepA.srep_defA_at_after_nA za zf hdr m m' L HA pv z ds S p gh _ X SA WM
           (ZdDeflRepA.zsrep_afterA ZdRepA.zmsg_defA za zf m m' pv S z inp outp resv _ (ds_strm X) ZS WM ZL EMA
              TIR TOR ADR DTR) GX
           SC AR TL WA PA HDA PBA ESB EWB EPB EHB EBB
           ltac:(clear - LW AW; lia) ltac:(clear - LP AP; lia) ltac:(clear - LH AH; lia) ltac:(clear - LB AB; lia)
           RG SZ IV SH).
Qed.

End Srep.

Lemma sgzh_normw_sgzh : forall X g h, set_gzhead (ZdNormW.normw (set_gzhead X g)) h = set_gzhead (ZdNormW.normw X) h.
Proof. intros X g h. reflexivity. Qed.

Section TopG.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
Local Notation SAFEG := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflTopWA.SAFEW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA).
Hypothesis DRG : forall fx : OP.FPState, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflApiF6a.deflate_run6agF (fx := fx) AHEAPa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdLiftKit2A.ROMA K SAFEG.
Hypothesis SMALLOC : forall fx : OP.FPState, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtFrameFk6a.stack_malloc_run6aPFk (fx := fx) AHEAPa 1.
Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.

Theorem deflate_hkGA_of : forall hk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hook_kindA,
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za hk < 2^64 -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf hk < 2^64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_hdr hk ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflW4A.deflate_hkGA AI hk.
Proof.
  intros hk ZA ZF H0.
  pose proof (ZdDeflW4F6A.hkGA6_of AI hk ZA ZF H0) as F6.
  unfold ZdDeflW4A.deflate_hkGA.
  intros L RNG st LBk m BL HA t LA gzh FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 t3 t4 t5 t6 lo pv flush inp outp out_cap inb z ds junk
         SR EGZ TR HF HDP HNUL LSL LLB LFK
         LBK PVB HP LBA AFR FAM FA8 MI RTC STK LOA LOK SPT SP16 SSH SSW ETP RA2 FRM TT DC CKT PVI PVL SAP
         CUR BI BYR IL OUT OC I0 O0 OIMG I47 O47 ISP OSP OAP OFK ISL OSL ORW OWS ORG INB PSL OLV FKB FKV RSTK RSSH
         RIMG RIMS FL DB.
  destruct (Z.eq_dec flush Z_TREES) as [E6|E6].
  { exact (F6 L RNG st LBk m BL HA t LA gzh FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6 lo pv flush inp outp out_cap inb z ds junk
              SR EGZ TR HF HDP HNUL LSL LLB LFK
              LBK PVB HP LBA AFR FAM FA8 MI RTC STK LOA LOK SPT SP16 SSH SSW ETP RA2 FRM TT DC CKT PVI PVL SAP
              CUR BI BYR IL OUT OC I0 O0 OIMG I47 O47 ISP OSP OAP OFK ISL OSL ORW OWS ORG INB PSL OLV FKB FKV RSTK RSSH
              RIMG RIMS E6 DB). }
  clear F6.
  assert (FLb : Z_NO_FLUSH <= flush <= Z_BLOCK) by (clear - FL E6; unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in *; lia).
  clear FL E6. rename FLb into FL.
  destruct (Z.eq_dec out_cap 0) as [OZ|OA].
  { exact (ZdDeflW4E12A.hkGA_E12_of AI hk ZA ZF H0 L RNG st LBk m BL HA t LA gzh FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv flush inp outp out_cap inb z ds junk
             SR EGZ TR HF HDP HNUL LSL LLB LFK
             LBK PVB HP LBA AFR FAM FA8 MI RTC STK LOA LOK SPT SP16 SSH SSW ETP RA2 FRM TT DC CKT PVI PVL SAP
             CUR BI BYR IL OUT OC I0 O0 OIMG I47 O47 ISP OSP OAP OFK ISL OSL ORW OWS ORG INB PSL OLV FKB FKV RSTK RSSH
             RIMG RIMS FL (or_intror OZ) DB). }
  set (za := ZRepA.hka_za hk) in *. set (zf := ZRepA.hka_zf hk) in *. set (hdr := ZRepA.hka_hdr hk) in *.
  pose proof SR as SR0. destruct SR0 as (ds0 & DQ0 & (S & p & gh & SA0) & _ & _ & _).
  pose proof SR as (_ & _ & _ & R4ia & R4ib & R4ic & RDin).
  pose proof SA0 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & _) & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiDeflU.rdi_deflate_ok gzh ds z inb out_cap flush (conj R4ia (conj R4ib R4ic)) RDin ZTI ZTO ZDT BYR IL OC
                ltac:(clear - FL; unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in *; lia) DB HDP (fun H => proj2 (HNUL H))
                ltac:(intros _; rewrite EGZ; exact (ZdDeflW4F6A.byx_A m t LA HA (ds_gzhead ds) TR))) as RDI1.
  assert (DFX : exists ds' : deflate_state, ZdDeqU.DEQs ds ds'
            /\ ZdRepA.srep_defA_at_hz za zf hdr m BL HA pv z ds' S p gh
            /\ ZdDeflW4A.dfactsGA SAFEG gzh gh ds ds' (mkZCall inb out_cap z) flush).
  { destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0|G0].
    - exact (ZdDfactsWAU.dfactsGA_W0 za zf hdr m BL HA pv z ds ds0 S p gh gzh inb out_cap flush
               SR DQ0 SA0 HDP G0 BYR IL OC FL OA).
    - exact (ZdDfactsWGAU.dfactsGA_WG za zf hdr m BL HA pv z ds ds0 S p gh gzh inb out_cap flush SR DQ0
               SA0 HDP G0 ltac:(rewrite EGZ; exact (ZdDeflW4F6A.byx_A m t LA HA (ds_gzhead ds) TR)) BYR IL OC FL OA). }
  destruct DFX as (ds' & DQ & SA & DFA).
  destruct DFA as (SG & WF & EQR & EQD & ZP & RG & BW & BP & BS & IV & R4 & LG & SY & HPR).
  assert (EG' : ds_gzhead ds' = ds_gzhead ds) by ZdTwinU.deq_eq DQ.
  pose proof SA as SA1. destruct SA1 as (_ & _ & _ & _ & _ & GZ & _). unfold ZRepA.gzh_addrA in GZ.
  assert (GZ0 : gh = 0 <-> ds_gzhead ds' = 0).
  { revert GZ. destruct (ds_gzhead ds' =? 0) eqn:Z0; intros GZ.
    - apply Z.eqb_eq in Z0. split; intros; [exact Z0| exact GZ].
    - apply Z.eqb_neq in Z0. destruct GZ as (_ & _ & GR). split; intros H; [lia| exfalso; exact (Z0 H)]. }
  pose proof (ZdDeflW4KeepA.def_blksA_deqW ds ds' DQ) as EB.
  assert (ER : ZcDeflStmtA.strm_rngsA BL pv ds' = ZcDeflStmtA.strm_rngsA BL pv ds)
    by (unfold ZcDeflStmtA.strm_rngsA; rewrite EB; reflexivity).
  destruct (ZdDeflRepA.zst_of_srepA za zf hdr m BL HA pv z ds' S p gh inb inp outp out_cap SA CUR BI)
    as (resv & ma & EMA & ZT).
  pose proof SA as SA2. destruct SA2 as (_ & PS & _).
  assert (FL5 : 0 <= flush <= 5) by (clear - FL; unfold Z_NO_FLUSH, Z_BLOCK in FL; lia).
  pose proof INB as INB'. rewrite <- ER in INB'.
  pose proof (ZdDeflW4PreA.w4_pre AI za zf hdr L RNG st LBk m BL HA pv z ds' S p gh inb inp outp out_cap resv ma flush ra
                lo (bv_unsigned sp) junk SA H0 ZA ZF ZT EMA WF
                ltac:(rewrite EB; exact LBK) PVB HP LBA FAM FA8 MI RTC STK
                LOA LOK SPT SP16 SSH RA2 CKT ltac:(rewrite ER; exact SAP) OUT OC I0 O0 OIMG I47 O47 ISP OSP
                ltac:(rewrite ER; exact OAP) OFK ISL OSL ORW OWS ORG INB' PSL
                OLV ltac:(unfold ZdDeflW4A.blk_rngsA; rewrite EB; exact FKB) FKV RSTK RSSH RIMG RIMS FL5) as PRE.
  pose proof PRE as (DK & _).
  pose proof (DeflBlkApi6a.zrh_band _ _ _ _ _ _ _
                (DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ (DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ DK))) as BAND.
  pose proof (ZdDeflW4PreA.pre_layout AI L RNG st LBk m HP) as (FH & FT & _ & _).
  assert (HDRx : exists E N C, gh <> 0 ->
            DeflApiF6a.gzx_cellsA m gh E N C gzh
            /\ DeflApiF6a.gzx_apartA S p (ZdDeflW4A.zp_ofB inp outp resv za zf (zs_msg z) ma)
                 (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) (bv_unsigned sp) K L gh E N C gzh
            /\ DeflPremA.gzx_shA m RNG gh E N C gzh).
  { destruct (Z.eq_dec gh 0) as [G0|G0]; [exists 0, 0, 0; intros H; exfalso; exact (H G0)|].
    assert (Did : ds_gzhead ds' <> 0) by (intros H; apply G0; exact (proj2 GZ0 H)).
    revert GZ. destruct (ds_gzhead ds' =? 0) eqn:Z0; intros GZ; [exfalso; apply Did; apply Z.eqb_eq; exact Z0|].
    destruct GZ as (Pid & HG & _).
    destruct (HNUL ltac:(rewrite <- EG'; exact Did)) as (Hin & NN & NC & XL).
    rewrite <- EG' in EGZ, Hin. subst gzh.
    destruct (ZdGzxA.gzx_cellsA_of_trepA m t LA HA (ds_gzhead ds') gh TR Pid Hin HG NN NC XL)
      as (E & N & C & GC & PE & PN & PC).
    exists E, N, C. intros _. split; [exact GC|]. split.
    - apply (ZdGzxA.gzx_apartA_of RNG m t LA HA (ds_gzhead ds') gh E N C
               (ZdStmtA.strm_ivlsA BL pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)])
               S p _ _ (bv_unsigned sp) K L TR HF Pid Hin HG PE PN PC NN NC XL LSL LFK).
      +  
        apply Forall_forall. intros blk Hb. pose proof (LLB blk Hb) as Hl.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LBk m _ HP Hl)
          as (_ & _ & BB).
        cbn [ArmStmtA.to_ablock ABase.ab_addr ABase.ab_size] in BB.
        clear - BB LOA LOK. unfold ZcDeflStmtA.DEFL_STACK_A in *. lia.
      + exact FH.
      + pose proof (@RunConst.ATOP_range rc) as AR. clear - FT AR.
        unfold AFake_iface.FAKESZ, RunConst.ATOP_MIN, RunConst.ATOP_MAX in *. lia.
      +  
        intros x Hx Hnf. unfold DeflApiF6a.gzx_regionsA in Hx.
        apply ZdDeflW4KeepA.in_franges_app in Hx. destruct Hx as [Hx|Hx]; [| exfalso; exact (Hnf Hx)].
        assert (Hx' : MemRel.in_franges (DeflBlkApi6_free.ZRFo K S (bv_unsigned sp) p
                                           (ZdDeflW4A.zp_ofB inp outp resv za zf (zs_msg z) ma)
                                           (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) out_cap) x)
          by exact Hx.
        destruct (zrfo_casesG za zf hdr m BL HA pv z ds' S p gh K (bv_unsigned sp) inp outp resv (zs_msg z) ma inb
                    out_cap out_cap x SA H0 ltac:(clear - OC; lia) Hx') as [Hs|Hs].
        * intros O. apply outside_app_r in O. cbn [outside] in O. destruct O as (_ & O2 & _). apply O2.
          clear - Hs LOK. unfold ZcDeflStmtA.DEFL_STACK_A in *. lia.
        * rewrite ER in Hs. apply ZdDeflW4KeepA.in_franges_app in Hs. destruct Hs as [Hs|Hs].
          -- exact (strm_rngs_ivls BL pv ds _ x Hs).
          -- intros O. apply outside_app_r in O. cbn [outside] in O. cbn [MemRel.in_franges] in Hs.
             destruct Hs as [Hs|[]]. destruct O as (O1 & _ & _). apply O1. lia.
    - exact (ZdGzxA.gzx_shA_of RNG m t LA HA (ds_gzhead ds') gh E N C TR Hin HG PE PN PC NN NC XL LSL). }
  destruct HDRx as (E & N & C & HDR).
  assert (INZ : 0 < inp \/ zlength inb = 0)
    by (destruct INB as [(_ & L0) | (I0' & _)]; [right; exact L0 | left; exact I0']).
  pose proof (ZdDeflW4RunA.deflate_evtGA AI SAFEG DRG SMALLOC FREL L RNG st LBk m S p
                (ZdDeflW4A.zp_ofB inp outp resv za zf (zs_msg z) ma)
                (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush gzh E N C
                FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                PRE INZ (ZdDeflW4KeepA.zp_ofB_se _ _ _ _ _ _ _) (ZdDeflW4KeepA.zp_ofB_be _ _ _ _ _ _ _)
                TT DC SSW HP AFR ETP ltac:(clear - LOA LOK; lia) SPT HDR SG RA2) as RUN.
  rewrite PS in RUN.
  assert (MG' : DeflateGz.deflate_gm gzh ds' (mkZCall inb out_cap z) flush =
                (fst (DeflateGz.deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush),
                 zret_of_cs (ds_strm (fst (DeflateGz.deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z)))
                                             flush)))
                            (snd (DeflateGz.deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)))).
  { unfold DeflateGz.deflate_gm. cbv zeta.
    destruct (DeflateGz.deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush). reflexivity. }
  rewrite MG' in EQR, EQD. cbn [fst snd] in EQR, EQD.
  set (Xt := fst (DeflateGz.deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)) in *.
  set (rcv := snd (DeflateGz.deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)) in *.
  assert (SW : DeflateGz.deflate_core_g gzh (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush
               = (set_gzhead Xt gh, rcv)).
  { change (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))
      with (set_gzhead (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) gh).
    rewrite (DeflateGzSw4.gzh_blind_core gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush gh GZ0).
    reflexivity. }
  assert (GD : ds_gzhead (fst (DeflateGz.deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = ds_gzhead ds).
  { unfold DeflateGz.deflate_gm. cbv zeta.
    pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush) as GK.
    unfold ZtKeepD.gzk in GK.
    destruct (DeflateGz.deflate_core_g gzh (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush) as [d r].
    cbn [fst] in GK |- *. exact GK. }
  assert (GX : ds_gzhead Xt = ds_gzhead ds').
  { pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush) as GK.
    unfold ZtKeepD.gzk in GK. fold Xt in GK. rewrite GK. reflexivity. }
  eapply evtF_mono; [exact RUN|].
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
              & EMS & ZR' & AF' & AG & ROD & ROM' & GR & LZK & HP' & FKK).
  rewrite SW in EMS, ZR', AG, LZK, FKK. cbn [fst snd] in EMS, ZR', AG, LZK, FKK.
  assert (WM : wmono psegs m m') by exact (BK.mem_grows_wmono psegs m m' GR).
  assert (OLB : 0 <= Z.of_nat (length (cs_out_rev (ds_strm Xt))) <= out_cap).
  { pose proof LZK as LZ0. destruct LZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & K1 & K2 & _).
    cbn [ds_strm set_strm set_gzhead cstrm_of_call cs_out_rev cs_avail_out zc_avail_out length Z.of_nat] in K1, K2.
    clear - K1 K2. lia. }
  pose proof (ZdDeflW4KeepA.img_sh_out_run K S (bv_unsigned sp) p (ZdDeflW4A.zp_ofB inp outp resv za zf (zs_msg z) ma)
                (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))
                (Z.of_nat (length (cs_out_rev (ds_strm Xt)))) L BAND OLB FH FAM) as IO.
  pose proof ZR' as ZR0. destruct ZR0 as (_ & _ & _ & _ & _ & _ & _ & ZL' & _ & OA'). rewrite PS in ZL'.
  destruct (ZdDeflW4PostA.post_ioA m m' pv inp inb outp out_cap junk S resv za zf (zs_msg z) ma z (ds_strm Xt) rcv
              CUR WM OUT ltac:(clear - OC; lia) ltac:(right; clear - OIMG; lia) ZL' OA' ZP)
    as (CUR' & (junk' & OUT') & CONS & NOUT & BYT & RCR).
  pose proof ZP as ZP0. destruct ZP0 as (_ & _ & _ & (TIR & TOR & ADR & DTR) & _ & _).
  assert (EMAX : ZdRepA.zmsg_defA (cs_msg (ds_strm Xt)) (ZdDeflW4A.zmsg_mapA (zs_msg z) ma (cs_msg (ds_strm Xt)))).
  { apply ZdDeflW4A.zmsg_map_def; [exact EMA|].
    destruct (ZtMsgKeepG.msk_deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)
      as [E'|[E'|E']];
      unfold ZtMsgKeepD.msk in E'; fold Xt in E'; rewrite E';
      [left; reflexivity | right; left; reflexivity | right; right; reflexivity]. }
  pose proof (ZdDeflW4KeepA.dsk_shA_after m' S p _ _ (set_gzhead Xt gh) _ _ AF' LZK) as SHX.
  pose proof (srep_at_runGA za zf hdr m m' BL HA pv z ds' S p gh inb out_cap flush inp outp resv (zs_msg z) ma gzh
                SA WM) as SRX.
  cbv zeta in SRX. rewrite SW in SRX. cbn [fst] in SRX.
  specialize (SRX ZR' LZK EMAX TIR TOR ADR DTR RG IV SHX).
  assert (EX : set_gzhead (ZdNormW.normw (set_gzhead Xt gh)) (ds_gzhead ds') = ZdNormW.normw Xt).
  { rewrite sgzh_normw_sgzh.
    rewrite <- GX. exact (DeflateGzSw4.gzsw_gz_same (ZdNormW.normw Xt)). }
  rewrite EX in SRX.
  pose proof AF' as AF0. destruct AF0 as (RT' & _ & _ & _ & _ & _ & _ & _ & SSK' & CK' & _).
  rewrite !Z.sub_0_r in SSK'.
  revert EQR EQD R4 LG SY BW BP BS GD HPR RDI1.
  destruct (DeflateGz.deflate_gm gzh ds (mkZCall inb out_cap z) flush) as [ds1 zr].
  cbn [fst snd]. intros EQR EQD R4 LG SY BW BP BS GD HPR RDI1. subst zr.
  pose proof (ZdNormW.DEQs_normw ds1 Xt EQD BW BP BS) as DQN.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m', junk'.
  split; [exact EMS|].
  split; [exact FRM|].
  split; [exact RCR|].
  split.
  {  
    apply (MemRel.agree_out_weaken _ _ m m' AG). intros x Hx.
    apply ZdDeflW4KeepA.in_franges_app in Hx. destruct Hx as [Hx|Hx].
    - destruct (zrfo_casesG za zf hdr m BL HA pv z ds' S p gh K (bv_unsigned sp) inp outp resv (zs_msg z) ma
                  inb out_cap _ x SA H0 OLB Hx) as [Hs|Hs].
      + apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [app MemRel.in_franges]. right. left. exact Hs.
      + rewrite ER in Hs. apply ZdDeflW4KeepA.in_franges_app in Hs. destruct Hs as [Hs|Hs].
        * apply ZdDeflW4KeepA.in_franges_app_intro. left. exact Hs.
        * apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [MemRel.in_franges] in Hs |- *.
          destruct Hs as [Hs|[]]. left. exact Hs.
    - apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [app MemRel.in_franges]. right. right. exact Hx. }
  split.
  {  
    apply (ZdDeflW4KeepA.fk_keep_shrink _ _ LBk m m' FKK). intros a Ha HW HN.
    destruct (zrfo_casesG za zf hdr m BL HA pv z ds' S p gh K (bv_unsigned sp) inp outp resv (zs_msg z) ma
                inb out_cap _ a SA H0 OLB HW) as [Hs|Hs].
    - exact (ZdDeflW4KeepA.stack_not_kept AI L RNG st LBk m lo (bv_unsigned sp) K a HP LOA ltac:(clear - LOK; lia) Hs).
    - exfalso. apply HN. rewrite <- ER. exact Hs. }
  split; [exact GR|].
  split; [exact ROM'|].
  split; [exact RT'|].
  split; [exact (ZdDeflW4KeepA.stk_growsW m m' lo (bv_unsigned sp) STK GR WM)|].
  split; [exact SSK'|].
  split; [exact HP'|].
  split; [exact (ZdDeflW4KeepA.trees_tab_agreeW _ m m' AG IO TT)|].
  split; [exact (ZdDeflW4KeepA.dcfg_agreeW _ m m' AG IO
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI L RNG st LBk m' HP') DC)|].
  split; [exact CK'|].
  split.
  { exists (ZdNormW.normw Xt). split; [exact DQN|].
    split; [exists S, p, gh; exact SRX|]. split; [exact R4|]. split; [exact LG|]. split; [exact SY | exact RDI1]. }
  split; [exact GD|].
  split; [exact HPR|].
  split; [exact CUR'|]. split; [exact OUT'|]. split; [exact CONS|]. split; [exact NOUT| exact BYT].
Qed.

End TopG.
