(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackReturnAU DriverAstrSerializationFrameAU GlobalShadowAU InflateBackWindowLibraryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Cells Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA LibRepInstA ZtRepA ZtRepLawsA GzRepsCAU GzRepsCFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA ZiRepA ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateBackWindowStateA DriverAstrInflateBackReturnAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_hsiteS A_hinsPfA ArmKeepKitSAU AcquireCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.

Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate aptr zt zobj).
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module D := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.
Module P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module Ret := DriverAstrInflateBackReturnAU.
Module Dsite := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.
Module Target := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation WIN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.WIN_A.
Section Update.
Context {rc:runConstT}.
Lemma region sd si gd gi gr m bl lbl ha la pv e a :
 L.slot_repA sd si gd gi gr m (L.bmapA bl lbl) ha la pv e -> L.slot_fpA (L.bmapA bl lbl) pv e a ->
 exists b x,(In b (Dsite.pay_arenaA la) \/ In b lbl) /\ ab3_addr b<=x<ab3_addr b+ab3_size b /\
  (a=x \/ a=shadow_of x).
Proof. intros (K & HP & R) Hs. unfold L.slot_fpA in Hs.
    destruct (DslState.h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try contradiction.
    - destruct R as (_ & _ & (blk & Hb & E & Rn)). exists blk, a. split; [left; exact Hb|]. split; [| left; reflexivity].
      lia.
    - destruct R as (_ & _ & (blk & Hb & E & Rn)). exists blk, a. split; [left; exact Hb|]. split; [| left; reflexivity].
      lia.
    - destruct R as [(blk & Hb & E & Rn) _].
      destruct Hs as [[Hx|(b & k & Hb' & Ek & Rk)]|(a' & [Hx|(b & k & Hb' & Ek & Rk)] & ->)].
      + exists blk, a. split; [left; exact Hb|]. unfold L.fp_strmA in Hx. split; [lia| left; reflexivity].
      + exists k, a. split; [right; eapply P.bmapA_In; exact Ek| split; [exact Rk| left; reflexivity]].
      + exists blk, a'. split; [left; exact Hb|]. unfold L.fp_strmA in Hx. split; [lia| right; reflexivity].
      + exists k, a'. split; [right; eapply P.bmapA_In; exact Ek| split; [exact Rk| right; reflexivity]].
    - destruct R as [(blk & Hb & E & Rn) _].
      destruct Hs as [[Hx|(b & k & Hb' & Ek & Rk)]|(a' & [Hx|(b & k & Hb' & Ek & Rk)] & ->)].
      + exists blk, a. split; [left; exact Hb|]. unfold L.fp_strmA in Hx. split; [lia| left; reflexivity].
      + exists k, a. split; [right; eapply P.bmapA_In; exact Ek| split; [exact Rk| left; reflexivity]].
      + exists blk, a'. split; [left; exact Hb|]. unfold L.fp_strmA in Hx. split; [lia| right; reflexivity].
      + exists k, a'. split; [right; eapply P.bmapA_In; exact Ek| split; [exact Rk| right; reflexivity]].
    - destruct Hs as [(b & k & Hb' & Ek & Rk)|(a' & (b & k & Hb' & Ek & Rk) & ->)].
      + exists k, a. split; [right; eapply P.bmapA_In; exact Ek| split; [exact Rk| left; reflexivity]].
      + exists k, a'. split; [right; eapply P.bmapA_In; exact Ek| split; [exact Rk| right; reflexivity]].
Qed.

Variables (F:actxA) (fb:Z).
Local Abbreviation G := (arm_ctxA F fb).
Lemma library R R' s s' d m mx c la lbl er la0 p a4 b3 b2 b1 w :
 B.ablk fb (fb+1024) -> la=la0++[(p,a4,32784);b3;b2;b1] ->
 Ret.client F fb R d s m c la lbl er (fun a=>a4+16<=a<a4+16+WIN) mx ->
 H.AHEAP AI (ac_L F) R' (psa_m s') (M.LBa G la lbl) mx ->
 rw_cells psegsAUS mx (a4+16) [CB (Z.to_nat WIN) (to_bytes (arr_slice w 0 WIN))] ->
 arr_len w=WIN -> (forall j,0<=arr_get w j<256) ->
 LR mx (sd_t d (zt_set_win (d_t d) w)) (pws c) la lbl.
Proof.
 intros fake layout [inv keep] heap' bytes size vals.
 apply DriverAstrSerializationFrameAU.opened in inv as [old buffer]. split.
 - eapply (InflateBackWindowLibraryA.library F fb R R' s s' d m mx c la lbl er la0 p a4 b3 b2 b1 w);
      first [exact fake|exact layout|exact (conj old keep)|exact heap'|exact bytes|exact size|exact vals].
 - eapply SAU_fr_RK.astr_ok_keepSAU;[|exact buffer]. intros a inside.
   change (AddrAUS.d_sc_astr<=a<AddrAUS.d_sc_astr+40001) in inside.
   pose proof old as (_ & _ & _ & _ & _ & heap & _).
   assert (member:In (p,a4,32784) la) by (rewrite layout;apply in_or_app;right;left;reflexivity).
   pose proof (M.In_LBa_l G la lbl _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl member))))) as here.
   pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap here) as (wlo & _).
   change (B.AIMG_HI<=a4) in wlo. pose proof (B.ablk_lin _ _ fake) as (flo & _). unfold B.AIMG_HI in wlo,flo.
   assert (image:exists iv,In iv (H.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv).
   { rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity. }
   destruct image as (iv & inc & lo & hi).
   eapply keep;[lia|right;left;exists iv;split;[exact inc|unfold A_DSLC_LO,A_DSLC_HI in *;lia]|lia| |lia].
   change (~(PAEF_BLOCK+8<=a<PAEF_BLOCK+12 \/ D.d_fa_n<=a<D.d_fa_n+4));unfold PAEF_BLOCK;lia.
Qed.
End Update.
