(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzHandleSAU GzLeafStateAU GzLeafRebuildAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Section GzLoadWalkKitAU.
  Context {rc : runConstT}.
   
  Variable RESV : list (Z * Z).

  

  Lemma pf_implM_runAU : forall (RNG : footprint) (A : Type) (model : GH -> SMG A) (r : A) (d : DSA)
      (gs : ZHooksS.zgS) (st : PStateA) (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (ms : machine_state),
    model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, gs) -> ZHooksS.gs_log gs = [] ->
    ExecF.evtF psegsAUS RNG (Q (r, ZliftSKitP.zexit gs d) st RNG) ms ->
    ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 model d) st Q ms.
  Proof.
    intros RNG A model r d gs st Q ms E LG HE.
    apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD RESV) ModelA.afreeD RNG A ZHooksD.G0 model d r gs st Q
                    ms E)).
    rewrite LG. cbn [rev ZHooksD.replayD].
    apply ZliftSKitF.implMF_modify_l. exact HE.
  Qed.

  

  Lemma pf_implM_retAU : forall (RNG : footprint) (A : Type) (model : GH -> SMG A) (r : A) (d : DSA) (st : PStateA)
      (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
    ExecF.evtF psegsAUS RNG (Q (r, d) st RNG) ms ->
    ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 model d) st Q ms.
  Proof.
    intros RNG A model r d st Q ms E HE.
    apply (pf_implM_runAU RNG A model r d (ZHooksS.gs0 d) st Q ms E); [reflexivity|].
    rewrite (ZliftSKitP.zexit_gs0 d). exact HE.
  Qed.

   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.

  

  Lemma pf_rep_refillAU : forall (m mF : mem) (L : N -> option ablk3) (p : Z) (g gF : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (bi : N) (ii ii2 : list Z),
    GzStateBlkA.blk_isA L (gz_self g) p 248 ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma ia oa ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
    GzStateBlkA.gz_apartA L g p ->
    gz_in g = Some (bi, ii) ->
    gz_self gF = gz_self g -> gz_path_blk gF = gz_path_blk g -> gz_path gF = gz_path g -> gz_in gF = Some (bi, ii2) ->
    gz_out gF = gz_out g -> gz_strm gF = gz_strm g -> gz_msg gF = gz_msg g -> gz_mode gF = gz_mode g ->
    gz_size gF = gz_size g -> gz_out_live gF = gz_out_live g -> gz_err gF = gz_err g ->
    gz_ranges gF ->
    Frame.wmono psegsAUS m mF ->
    GzLeafRebuildAU.gz_stw_keepA L p (gz_set_in None g) m mF ->
    rw_cells psegsAUS mF p (GzStateP.gz_cells gF pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzLeafStateAU.buf_okA mF L (gz_in gF) ia (fst (gz_in_live gF)) (snd (gz_in_live gF)) ->
    GzHandleSAU.gz_blkA mF p ->
    GzLeafStateAU.gzrepA gz_defrep gz_infrep mF L p gF.
  Proof using gz_defrep gz_infrep FDH FIH.
    intros m mF L p g gF pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 bi ii ii2 Hself L1 L2 L3 L4
      Hrest Hbf Hmd Hap Hin E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 Hrg WM KP HC HB BLK.
    set (g0 := gz_set_in None g).
    assert (R0 : GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g0 pa ma ia oa).
    { destruct Hrest as (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hst). split; [exact Hpb|]. split; [exact Hpc|].
      split; [exact Hpsh|]. split; [exact Hmsg|]. split; [| exact Hst].
      intros Hb. destruct (Hbuf Hb) as [_ Ho]. split; [exact I | exact Ho]. }
    assert (OW0 : forall b, In b (GzStateBlkA.gz_ownedA g0) -> In b (GzStateBlkA.gz_ownedA g)).
    { intros b Hb. unfold g0, GzStateBlkA.gz_ownedA, gz_blks in *.
      cbn [tl app gz_set_in gz_in gz_out gz_msg gz_strm gz_path_blk] in Hb |- *.
      rewrite Hin. destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply in_or_app; right; exact Hb]. }
    assert (AP0 : GzStateBlkA.gz_apartA L g0 p) by (intros b k Hb Hk; exact (Hap b k (OW0 b Hb) Hk)).
    pose proof (GzLeafRebuildAU.gzrestA_munch_fp gz_defrep gz_infrep m mF L p g0 pa ma ia oa FDH FIH R0 AP0 WM KP)
      as RF.
    destruct RF as (Fpb & Fpc & Fpsh & Fmsg & Fbuf & Fst).
    assert (OWF : forall b, In b (GzStateBlkA.gz_ownedA gF) -> In b (GzStateBlkA.gz_ownedA g)).
    { intros b Hb. unfold GzStateBlkA.gz_ownedA, gz_blks in *. rewrite E2, E4, E5, E6, E7 in Hb. rewrite Hin.
      exact Hb. }
    assert (BF : GzStateP.gz_bufs gF = GzStateP.gz_bufs g) by (unfold GzStateP.gz_bufs; rewrite E9; reflexivity).
    exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [rewrite E1; exact Hself|]. split; [exact HC|].
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
    split; [exact Hrg|].
    split.
    { split; [rewrite E2, E3; exact Fpb|]. split; [rewrite E3; exact Fpc|]. split; [rewrite E3; exact Fpsh|].
      split; [unfold GzLeafStateAU.msg_okA in *; rewrite E7, E11; exact Fmsg|].
      split; [| unfold GzLeafStateAU.gz_strm_okA in *; rewrite E6; exact Fst].
      intros Hb. rewrite BF in Hb. destruct (Fbuf Hb) as [_ Fo]. split; [exact HB|]. rewrite E5, E10. exact Fo. }
    split; [intros Hb; rewrite BF in Hb; destruct (Hbf Hb) as [Hn _]; rewrite Hin in Hn; discriminate|].
    split; [rewrite E8; exact Hmd|].
    split; [intros b k Hb Hk; exact (Hap b k (OWF b Hb) Hk) | exact BLK].
  Qed.
End GzLoadWalkKitAU.
