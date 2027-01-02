(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateBackWindowStateA InflateBackReturnA CoreCallsAU.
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
Module Ret := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackReturnA.
Module Dsite := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.
Module Target := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation WIN := InflateBackStmtA.WIN_A.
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
 destruct inv as (_ & _ & _ & _ & _ & heap & (ha & full) & _).
 pose proof full as ((stat & ready) & (trep & slots) & _).
 assert (present:forall b,In b (la++lbl) -> In (to_ablock b) (M.LBa G la lbl)).
 { intros b inb;apply M.In_LBa_l;apply in_or_app;right;exact inb. }
 assert (win_in:In (p,a4,32784) la) by (rewrite layout;apply in_or_app;right;left;reflexivity).
 pose proof (present _ (in_or_app _ _ _ (or_introl win_in))) as win_live.
 pose proof (B.ablk_lin _ _ fake) as (flo & _).
 pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap win_live) as (wlo & _).
 change (B.AIMG_HI<=a4) in wlo. unfold B.AIMG_HI in flo,wlo.
 assert (fk:In (ds_fkblkA fb) (M.LBa G la lbl)) by (apply M.In_LBa_fk;left;reflexivity).
 assert (data:forall b a,In b (la++lbl) -> ab3_addr b<=a<ab3_addr b+ab3_size b -> 0<=a<2^64 ->
    ~(a4+16<=a<a4+16+WIN) -> mx (wa a)=m (wa a) /\ (wview psegsAUS m (wa a)<>None -> wview psegsAUS mx (wa a)<>None)).
 { intros [[pb base] n] a member loc valid away;change (base<=a<base+n) in loc.
   pose proof (present _ member) as here. pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap here) as (low & _).
   change (B.AIMG_HI<=base) in low. pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap here fk ltac:(discriminate)) as apart.
   change (base+n<=fb \/ fb+1024<=base) in apart.
   apply keep;[exact valid|right;right;left;exists (to_ablock (pb,base,n));split;[exact here|exact loc]|exact away| |lia].
   change (~(PAEF_BLOCK+8<=a<PAEF_BLOCK+12 \/ D.d_fa_n<=a<D.d_fa_n+4)).
   unfold PAEF_BLOCK,B.AIMG_HI in *;lia. }
 assert (image:exists iv,In iv (H.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv).
 { rewrite AInstanceFSAU.AI_SA_aci;apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.covb_ok;vm_compute;reflexivity. }
 assert (globals:forall a,L.statics_rngA a \/ L.ihdr_rangeA a ->
  mx (wa a)=m (wa a) /\ (wview psegsAUS m (wa a)<>None -> wview psegsAUS mx (wa a)<>None)).
 { intros a r. destruct image as (iv & inc & il & ih).
   assert (bounds:A_DSLC_LO<=a<A_DSLC_HI) by (unfold L.statics_rngA,L.ihdr_rangeA,A_DSLC_LO,A_DSLC_HI in *;lia).
   apply keep;[unfold A_DSLC_LO,A_DSLC_HI in *;lia|right;left;exists iv;split;[exact inc|lia]| | | ].
   - unfold L.statics_rngA,L.ihdr_rangeA,WIN in *;lia.
   - change (~(PAEF_BLOCK+8<=a<PAEF_BLOCK+12 \/ D.d_fa_n<=a<D.d_fa_n+4));unfold L.statics_rngA,L.ihdr_rangeA,PAEF_BLOCK in *;lia.
   - unfold L.statics_rngA,L.ihdr_rangeA in *;lia. }
 assert (static_cells:forall addr cs,rw_cells psegsAUS m addr cs ->
   (forall a,addr<=a<addr+Z.of_nat (cells_size cs) -> L.statics_rngA a) -> rw_cells psegsAUS mx addr cs).
 { intros addr cs rw covered. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact rw|].
   intros a hit;exact (proj1 (globals a (or_introl (covered _ hit)))). }
 assert (mapped:List.NoDup (map to_ablock (la++lbl))).
 { pose proof (H.AI_blocks_nodup AI _ _ _ _ _ heap) as nd. unfold M.LBa in nd. apply NoDup_app_remove_r in nd.
   rewrite map_app in nd;exact (NoDup_app_remove_l _ _ nd). }
 assert (split_pay:Dsite.pay_arenaA la=la0).
 { rewrite layout;unfold Dsite.pay_arenaA;rewrite length_app;cbn [length];replace (length la0+4-4)%nat with (length la0) by lia.
   rewrite firstn_app,firstn_all,Nat.sub_diag;cbn;apply app_nil_r. }
 assert (sep:forall b,In b (Dsite.pay_arenaA la) \/ In b lbl -> In b (la++lbl) /\ to_ablock b<>to_ablock (p,a4,32784)).
 { intros b [inb|inb];rewrite ?split_pay in inb;split.
   - rewrite layout;apply in_or_app;left;apply in_or_app;left;exact inb.
   - rewrite layout,<-app_assoc,map_app in mapped. eapply M.nodup_app_neq;[exact mapped|apply in_map;exact inb|left;reflexivity].
   - apply in_or_app;right;exact inb.
   - rewrite map_app in mapped;intro neq. eapply M.nodup_app_neq;[exact mapped|apply in_map;exact win_in|apply in_map;exact inb|symmetry;exact neq]. }
 exists ha;eapply (InflateBackWindowStateA.replace_window m mx d (pws c) la lbl ha la0 p a4 b3 b2 b1 w);[exact full|exact layout|exact wlo|exact size|exact vals|exact bytes| | | |].
 - destruct stat as ((armed & range & h0) & (v1 & h1) & (v2 & h2) & (v3 & h3) & (v4 & h4)).
   split;[exists armed;split;[exact range|]|split;[exists v1|split;[exists v2|split;[exists v3|exists v4]]]];
   (apply static_cells;[assumption|]);intros a hit;cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in hit;unfold L.statics_rngA;lia.
 - unfold L.fa_ready1A in *. apply static_cells;[exact ready|];intros a hit;cbn in hit;unfold L.statics_rngA;lia.
 - intros a valid [hit away]. destruct (Target.trepA_fp _ _ _ _ _ trep hit) as [g|(b & inc & range)].
   + exact (globals _ (or_intror g)).
   + exact (data b a (in_or_app _ _ _ (or_introl (M.In_lib_arenaA _ _ inc))) range valid away).
 - intros i lim a valid hit.
   destruct (region _ _ _ _ _ _ _ _ _ _ _ _ _ (slots _ lim) hit) as (b & x & which & range & [-> | ->]).
   + destruct (sep b which) as [member neq]. apply (data b x member range valid).
     pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap (present b member) win_live neq) as apart.
     destruct b as [[bp ba] bn];change (ba<=x<ba+bn) in range;change (ba+bn<=a4 \/ a4+32784<=ba) in apart;unfold WIN;lia.
   + destruct (sep b which) as [member _]. destruct b as [[bp ba] bn].
     destruct (K.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ bp ba bn x heap (present _ member) heap' (present _ member) range) as [same view].
     split;[exact same|intros _;exact view].
Qed.
End Update.
