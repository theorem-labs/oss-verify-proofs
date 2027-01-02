(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Cells Frame RunConst Walk Tac ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzAheapFakeApartInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require BlkFactsKA GlobShzTopSAU KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState ZIface.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateBackAccessA InflateBackWindowA DriverAstrInflateBackPendingAU UncompressBuffersA.
Import ListNotations.
Local Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module FK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module A := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.
Module Facts := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.
Module G := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GlobShzTopSAU.
Module D := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module X := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackAccessA.
Module P := DriverAstrInflateBackPendingAU.
Module Buffer := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressBuffersA.
#[local] Abbreviation HP := L.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Buffers.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation pv := (fb+544).
Local Abbreviation cp := (fb+688).
Lemma geometry R d s m c la lbl er base count input win S ist :
 M.MemInvAo (P.rep base count) HP AI G R d s m c la lbl er ->
 0<input<2^64 -> 0<win<2^64 ->
 rw_cells psegsAUS m D.d_sc_in [C8 (wz input)] -> rw_cells psegsAUS m D.d_sc_win [C8 (wz win)] ->
 let bm:=L.bmapA (d_blocks d) lbl in let blocks:=M.LBa G la lbl in
 I.brep_infA m bm S win ist ->
 (forall n,0<n<=8192 -> X.slice R m (ac_L F) blocks input n) /\ amem_rng input 8192 /\ input+8192<=ATOP /\
 X.slice R m (ac_L F) blocks win I.WIN_A /\ win mod 8=0 /\
 (exists b, In b (ac_lb G++la++lbl) /\ ab3_addr b<=win /\ win+I.WIN_A<=ab3_addr b+ab3_size b) /\
 rw_cells psegsAUS m win [CB (Z.to_nat I.WIN_A) (to_bytes (arr_slice (DslZlibS.zt_win (d_t d)) 0 I.WIN_A))] /\
 arr_len (DslZlibS.zt_win (d_t d))=I.WIN_A /\ (forall j,0<=arr_get (DslZlibS.zt_win (d_t d)) j<256) /\
 X.slice R m (ac_L F) blocks S I.ISTATE_SIZE_A /\
 (win+I.WIN_A<=fb \/ fb+1024<=win) /\
 (forall a,L.fp_blksA bm (L.inf_blksA ist) a -> ~(fb<=a<fb+1024) /\ ~(win<=a<win+I.WIN_A)) /\
 (forall a,input<=a<input+8192 -> ~I.zbXA bm pv cp win ist a).
Proof.
 intros inv ip wp ci cw bm blocks brep.
 pose proof inv as (_ & _ & _ & _ & scratch & heap & lib & _).
 destruct scratch as (_ & _ & _ & _ & la0 & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 & j1 & j2 & j3 & layout & cin & _ & _ & cwin & _).
 assert (ii:In (p1,a1,8208) la) by (rewrite layout;apply in_or_app;right;cbn;tauto).
 assert (ww:In (p4,a4,32784) la) by (rewrite layout;apply in_or_app;right;cbn;tauto).
 assert (imem:forall b,In b la -> In (to_ablock b) blocks)
   by (intros b hd;apply M.In_LBa_l;apply in_or_app;right;apply in_or_app;left;exact hd).
 assert (lmem:forall b,In b lbl -> In (to_ablock b) blocks)
   by (intros b hd;apply M.In_LBa_l;apply in_or_app;right;apply in_or_app;right;exact hd).
 pose proof (imem _ ii) as input_live. pose proof (imem _ ww) as win_live.
 assert (input_slice:forall n,0<n<=8192 -> X.slice R m (ac_L F) blocks (a1+16) n /\ a1 mod 16=0 /\ a1+8208<=ATOP)
   by (intros n cap;eapply X.access;[exact heap|exact input_live|lia|lia|lia]).
 destruct (input_slice 8192 ltac:(lia)) as (islice & ialign & itop).
 destruct (X.access (ac_L F) R (psa_m s) blocks m p4 a4 32784 (a4+16) I.WIN_A heap win_live ltac:(lia) ltac:(unfold I.WIN_A;lia) ltac:(unfold I.WIN_A;lia)) as (ws & walign & wtop).
 pose proof islice as (_ & _ & am & ilow & _). pose proof ws as (_ & _ & _ & wlow & _).
 pose proof (@ATOP_hi rc) as high.
 pose proof (f_equal bv_unsigned (Buffer.pointer_agrees _ _ _ _ ci cin)) as eqi.
 pose proof (f_equal bv_unsigned (Buffer.pointer_agrees _ _ _ _ cw cwin)) as eqw.
 rewrite !unsigned_lit in eqi,eqw by lia. subst input win.
 destruct lib as [lib _]. destruct lib as (ha & _ & (target & _) & _ & _ & _ & _ & _ & _ & _ & zinv & _).
 destruct zinv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (wlen & wbytes) & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackWindowA.trepA_win_get_ok m (d_t d) la ha la0 p4 a4 _ _ _ target layout) as window.
 pose proof brep as (([[pb ab] kb] & mapped & pa & bound) & _).
 pose proof (Law.bmapA_In _ _ _ _ mapped) as member. cbn in pa,bound.
 change (S=ab+32) in pa. change (S+I.ISTATE_SIZE_A<=ab+kb) in bound.
 destruct (X.access (ac_L F) R (psa_m s) blocks m pb ab kb S I.ISTATE_SIZE_A heap (lmem _ member) ltac:(lia) bound ltac:(change (0<7176);lia)) as (ss & _).
 assert (fkin:In (ds_fkblkA fb) blocks) by (apply M.In_LBa_fk;left;reflexivity).
 pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap win_live fkin ltac:(discriminate)) as wf.
 pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap input_live fkin ltac:(discriminate)) as ifb.
 pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap input_live win_live ltac:(intros eq;injection eq;lia)) as iw.
 change (a4+32784<=fb \/ fb+1024<=a4) in wf. change (a1+8208<=fb \/ fb+1024<=a1) in ifb.
 change (a1+8208<=a4 \/ a4+32784<=a1) in iw.
 assert (neq:forall x y, In x la -> In y lbl -> to_ablock x<>to_ablock y).
 { intros x y xin yin. pose proof (H.AI_blocks_nodup AI _ _ _ _ _ heap) as nd.
   unfold M.LBa in nd. apply NoDup_app_remove_r in nd;rewrite map_app in nd;apply NoDup_app_remove_l in nd;rewrite map_app in nd.
   apply (M.nodup_app_neq (map to_ablock la) (map to_ablock lbl));[exact nd|apply in_map;exact xin|apply in_map;exact yin]. }
 assert (state_apart:forall a,L.fp_blksA bm (L.inf_blksA ist) a -> ~(fb<=a<fb+1024) /\ ~(a4+16<=a<a4+16+I.WIN_A) /\ ~(a1<=a<a1+8208)).
 { intros x (id & blk & used & where_ & hit).
   pose proof (Law.bmapA_In _ _ _ _ where_) as bl.
   pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap (lmem _ bl) fkin ltac:(destruct blk as [[??]?];discriminate)) as sf.
   pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap win_live (lmem _ bl) (neq _ _ ww bl)) as sw.
   pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap input_live (lmem _ bl) (neq _ _ ii bl)) as si.
   destruct blk as [[v ba] len]. cbn [to_ablock ab3_addr ab3_size fst snd B.ab_addr B.ab_size ds_fkblkA] in hit,sf,sw,si.
   unfold I.WIN_A. change (ba<=x<ba+len) in hit. change (ba+len<=fb \/ fb+1024<=ba) in sf. intuition lia. }
 split;[intros n cap;exact (proj1 (input_slice n cap))|]. split;[exact am|]. split;[lia|]. split;[exact ws|].
 split;[Z.div_mod_to_equations;lia|]. split.
 - exists (p4,a4,32784);split;[apply in_or_app;right;apply in_or_app;left;exact ww|];cbn;unfold I.WIN_A;lia.
 - split;[exact window|]. split;[exact wlen|]. split;[exact wbytes|]. split;[exact ss|].
   split;[unfold I.WIN_A;intuition lia|]. split;[intros a hit;destruct (state_apart a hit) as (first & second & _);exact (conj first second)|].
   intros a bounds [hs|[hc|[hw|hb]]];unfold L.fp_strmA,I.IBC_SIZE_A,I.WIN_A in *;try lia.
   exact (proj2 (proj2 (state_apart a hb)) ltac:(lia)).
Qed.
End Buffers.
