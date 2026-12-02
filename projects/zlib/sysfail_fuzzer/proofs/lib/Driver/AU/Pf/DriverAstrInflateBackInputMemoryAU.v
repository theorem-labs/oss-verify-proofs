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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA A_ibiwStmt A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState ZIface.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP AcquireCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateBackAccessA InflateBackWindowA DriverAstrInflateBackPendingAU UncompressBuffersA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU.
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
Module Init := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ibiwStmt.
Module Hook := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.
Section Input.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation st := (fb+544).
Definition bindings m input win bytes :=
 rw_cells psegsAUS m D.d_sc_in [C8 (wz input)] /\ rw_cells psegsAUS m D.d_sc_win [C8 (wz win)] /\
 bytes_at psegsAUS m input (to_bytes bytes).
Lemma input_block rep R d s m c la lbl er input :
 M.MemInvAo rep HP AI G R d s m c la lbl er -> 0<input<2^64 -> rw_cells psegsAUS m D.d_sc_in [C8 (wz input)] ->
 exists p, In (p,input-16,8208) la /\ D.img_hi<=input /\ input+8192<=ATOP /\ (input+8192<=fb \/ fb+1024<=input).
Proof.
 intros inv bounds ci. pose proof inv as (_ & _ & _ & _ & scratch & heap & _).
 destruct scratch as (_ & _ & _ & _ & la0 & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 & j1 & j2 & j3 & layout & cin & _).
 assert (mem:In (p1,a1,8208) la) by (rewrite layout;apply in_or_app;right;cbn;tauto).
 assert (whole:In (p1,a1,8208) (ac_lb G++la++lbl)) by (apply in_or_app;right;apply in_or_app;left;exact mem).
 pose proof (M.blkA_range AI _ _ _ G la lbl m _ heap whole) as (space & _ & top).
 change (B.ablk a1 (a1+8208)) in space. change (a1+8208<=ATOP) in top.
 pose proof (B.ablk_lin _ _ space) as (lo & pos & _ & high).
 pose proof (f_equal bv_unsigned (Buffer.pointer_agrees _ _ _ _ ci cin)) as eq;rewrite !unsigned_lit in eq by lia.
 pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap (M.In_LBa_l G la lbl _ whole)
    (M.In_LBa_fk G la lbl _ (or_introl eq_refl)) ltac:(discriminate)) as apart.
 change (a1+8208<=fb \/ fb+1024<=a1) in apart. rewrite eq. replace (a1+16-16) with a1 by lia.
 exists p1. split;[exact mem|]. unfold B.AIMG_HI in lo. intuition lia.
Qed.
Lemma stores rep R d s m c la lbl er mx input win bytes :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> B.ablk fb (fb+1024) ->
 M.MemInvAo rep HP AI G R d s m c la lbl er -> 0<input<2^64 -> zlength bytes<=8192 ->
 bindings m input win bytes -> munch [(sp-2224,sp);(st,fb+736)] m mx -> wmono psegsAUS m mx ->
 bindings mx input win bytes.
Proof.
 intros ctx top fake inv ip n (ci & cw & bs) writes mono.
 destruct (input_block rep R d s m c la lbl er input inv ip ci) as (p & member & ilow & itop & apart).
 pose proof (B.ablk_lin _ _ fake) as (flo & _ & _ & _). unfold B.AIMG_HI in flo.
 pose proof ctx as (_ & low & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. pose proof (@ATOP_lo rc) as atlow. unfold ATOP_MIN in atlow.
 split;[eapply rw_cells_transport;[exact ci|exact writes|exact mono|cbn [disjoint_from cells_size csize];intuition lia]|].
 split;[eapply rw_cells_transport;[exact cw|exact writes|exact mono|cbn [disjoint_from cells_size csize];intuition lia]|].
 eapply bytes_at_transport;[exact bs|exact writes|]. unfold to_bytes;rewrite length_map.
 cbn [disjoint_from]. unfold zlength in n;intuition lia.
Qed.

Lemma init rep R d s m c la lbl er mx input win bytes :
 B.ablk fb (fb+1024) -> M.MemInvAo rep HP AI G R d s m c la lbl er -> 0<input<2^64 -> zlength bytes<=8192 ->
 bindings m input win bytes ->
 (forall a,0<=a<2^64 -> H.aclient_addr (H.aci AI) (M.LBa G la lbl) sp a -> ~Init.ibiwX st a ->
   mx (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS mx (Mem.wa a)<>None)) ->
 bindings mx input win bytes.
Proof.
 intros fake inv ip n (ci & cw & bytes0) kept.
 destruct (input_block rep R d s m c la lbl er input inv ip ci) as (p & member & ilow & itop & apart).
 pose proof (B.ablk_lin _ _ fake) as (flo & _ & _ & _). unfold B.AIMG_HI in flo.
 assert (image:exists iv,In iv (H.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv).
 { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_aci.
   apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.covb_ok;vm_compute;reflexivity. }
 destruct image as (iv & inc & lbound & ubound).
 assert (static:forall a, D.d_sc_in<=a<D.d_sc_win+8 -> mx (Mem.wa a)=m (Mem.wa a)).
 { intros a range_. refine (proj1 (kept a ltac:(lia) _ _)).
   - right;left;exists iv;split;[exact inc|]. unfold A_DSLC_LO,A_DSLC_HI in *;lia.
   - intros [src|hooks];[unfold L.fp_strmA in src;lia|change (PAEF_BLOCK+8<=a<PAEF_BLOCK+12 \/ D.d_fa_n<=a<D.d_fa_n+4) in hooks;unfold PAEF_BLOCK in hooks;lia]. }
 split;[eapply Law.rw_cells_agreeL;[exact ci|intros a loc;apply static;cbn [cells_size csize] in loc;lia]|].
 split;[eapply Law.rw_cells_agreeL;[exact cw|intros a loc;apply static;cbn [cells_size csize] in loc;lia]|].
 eapply Law.bytes_at_agreeL;[exact bytes0|]. intros a bounds;unfold to_bytes in bounds;rewrite length_map in bounds;unfold zlength in n.
 refine (proj1 (kept a ltac:(pose proof (@ATOP_hi rc);lia) _ _)).
 - right;right;left;exists (to_ablock (p,input-16,8208));split;
   [apply M.In_LBa_l;apply in_or_app;right;apply in_or_app;left;exact member|cbn;lia].
 - intros [src|hooks];[unfold L.fp_strmA in src;lia|change (PAEF_BLOCK+8<=a<PAEF_BLOCK+12 \/ D.d_fa_n<=a<D.d_fa_n+4) in hooks;unfold PAEF_BLOCK in hooks;lia].
Qed.
Lemma state_after rep R d s m c la lbl er mx ptr win ist :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> B.ablk fb (fb+1024) ->
 M.MemInvAo rep HP AI G R d s m c la lbl er ->
 let bm:=L.bmapA (d_blocks d) lbl in
 I.brep_infA m bm ptr win ist ->
 munch [(sp-2224,sp);(st,fb+736)] m mx -> wmono psegsAUS m mx ->
 I.brep_infA mx bm ptr win ist.
Proof.
 intros ctx top fake inv bm (grant & wb & (v0 & v1 & vp & v3 & v3' & v4 & body) & lenses & work & codes & shadow & area & img & aligns) writes wm.
 pose proof inv as (_ & _ & _ & _ & _ & heap & _).
 pose proof grant as ([[p a] k] & map & pa & fit).
 pose proof (Law.bmapA_In _ _ _ _ map) as listed.
 assert (member:In (p,a,k) (ac_lb G++la++lbl)) by (apply in_or_app;right;apply in_or_app;right;exact listed).
 pose proof (M.In_LBa_l G la lbl _ member) as inheap.
 pose proof (M.blkA_range AI _ _ _ G la lbl m _ heap member) as (space & _ & htop).
 pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap inheap
    (M.In_LBa_fk G la lbl _ (or_introl eq_refl)) ltac:(discriminate)) as apart.
 change (B.ablk a (a+k)) in space. change (a+k<=ATOP) in htop. change (a+k<=fb \/ fb+1024<=a) in apart.
 change (ptr=a+32) in pa. change (ptr+7176<=a+k) in fit.
 pose proof ctx as (_ & floor & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
 pose proof (@ATOP_range rc) as (al & ah). unfold ATOP_MIN,ATOP_MAX in al,ah.
 split;[exact grant|]. split;[exact wb|]. split.
 - exists v0,v1,vp,v3,v3',v4. eapply rw_cells_transport;[exact body|exact writes|exact wm|].
   change (disjoint_from [(sp-2224,sp);(st,fb+736)] ptr 7176). cbn [disjoint_from];intuition lia.
 - split;[exact lenses|]. split;[exact work|]. split;[exact codes|]. split;[|exact (conj area (conj img aligns))].
   unfold shz0,u8ro in *. eapply bytes_at_transport;[exact shadow|exact writes|]. rewrite repeat_length,nshz_val by (unfold I.ISTATE_SIZE_A;lia).
   cbn [disjoint_from]. rewrite !shadow_of_div. unfold I.ISTATE_SIZE_A,SHB,HIGHMEM_LO,B.ablk,B.KLS,B.AIMG_HI in *.
   intuition (Z.div_mod_to_equations;lia).
Qed.
End Input.
