(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Image Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InitBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA AcquireMemoryA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AFpZone ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_ibiwStmt A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateBackFrameA InflateBackSetupA InflateBackLocalStateA
 InflateBackNativeFrameA InflateBackStoreA InflateBackReturnA InflateBackLibraryA.
Import ListNotations.
Local Open Scope Z_scope.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.

Section InitFrame.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SA_DS_FRAME) (block:Blocks.ablk fb (fb+1024)) (len:length sv=13%nat).
#[local] Abbreviation G := (arm_ctxA F fb).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation pv := (fb+544).
Definition cells stream g b := stream++[CB 32 g;CB 48 b].
Lemma cells_size_back stream g b : cells_size stream=112%nat -> cells_size (cells stream g b)=192%nat.
Proof. intro size. unfold cells. rewrite cells_size_app,size;reflexivity. Qed.

Lemma local_cells R d s m c g b la lbl mx stream :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateBackFrameA.frame F fb R d s m c sv (InflateBackSetupA.prepared g b) 0 ->
 (forall a,0<=a<2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.LBa G la lbl) sp a ->
    ~A_ibiwStmt.ibiwX pv a -> mx (wa a)=m (wa a)) ->
 cells_size stream=112%nat -> rw_cells psegsAS mx pv stream -> rw_cells psegsAS mx pv (cells stream g b).
Proof.
 intros (_ & _ & _ & _ & pre & _) keep size post.
 apply (proj1 (ABytes.rw_cells_app _ _ _ _ _)) in pre as [_ tail].
 change (rw_cells psegsAS m (pv+Z.of_nat 112) [CB 32 g;CB 48 b]) in tail.
 apply (proj2 (ABytes.rw_cells_app _ _ _ _ _));split;[exact post|].
 rewrite size. eapply A_hinsPfA.rw_cells_agreeA;[exact tail|].
 intros a bounds. change (pv+112<=a<pv+112+80) in bounds.
 pose proof (Blocks.ablk_lin _ _ block) as (bl & pos & lim & high). pose proof (@ATOP_hi rc) as ceiling.
 refine (keep a ltac:(lia) _ _).
 - right;right;left;exists (ds_fkblkA fb);split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_LBa_fk;left;reflexivity|change (fb<=a<fb+1024);lia].
 - intros [body|[ef|ctr]].
   + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.fp_strmA in body;lia.
   + assert (PAEF_BLOCK+12<=Blocks.AIMG_HI) by (vm_compute;discriminate);lia.
   + assert (AddrAS.d_fa_n+4<=Blocks.AIMG_HI) by (vm_compute;discriminate);lia.
Qed.

Lemma finish rep R R' d d' s s' m mx c g b la lbl er nb nl stream :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateBackFrameA.frame F fb R d s m c sv (InflateBackSetupA.prepared g b) 0 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo LR HP AI G R d s m c la lbl er -> dinv d -> d_alloc_n d+1<2^31 ->
 cells_size stream=112%nat -> rw_cells psegsAS mx pv stream -> fp_le R R' ->
 d'=sd_alloc_n (sd_blocks d (nb++d_blocks d)) (d_alloc_n d') ->
 d_alloc_n d<=d_alloc_n d'<=d_alloc_n d+1 ->
 (forall b,In b (map fst nb)->d_alloc_n d<=Z.of_N b<d_alloc_n d') -> List.NoDup (map fst nb) ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.LBa G la (nl++lbl)) mx -> psa_so s'=psa_so s ->
 aef_cells psegsAS PAEF_BLOCK PAEF_EXT mx d' -> mem_inv psegsAS mx -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mx ->
 stk psegsAS mx (ac_lo F) sp ->
 (forall a,0<=a<2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.LBa G la lbl) sp a -> ~A_ibiwStmt.ibiwX pv a ->
   mx (wa a)=m (wa a) /\ (wview psegsAS m (wa a)<>None -> wview psegsAS mx (wa a)<>None)) ->
 (LR mx d (pws c) la lbl -> rep mx d' (pws c) la (nl++lbl)) ->
 dinv d' /\ mfSA 1 d d' /\ presFA AI G (winArmSA F fb) m mx /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo rep HP AI G R' d' s' mx c la (nl++lbl) er /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateBackNativeFrameA.frame F fb sv rep R' d' s' mx c (cells stream g b) 0.
Proof.
 intros slot inv di room size raw le form ticks ids fresh heap io ef mi rt stack call build.
 pose proof inv as (_ & rel & _). pose proof (InitBlocks.valid d d' nb 1 di room form ticks ids fresh) as di'.
 pose proof (InitBlocks.relation d d' nb form HP (ac_pay F) (ac_cfg F) c rel) as rel'.
 assert (all:rw_cells psegsAS mx pv (cells stream g b)).
 { eapply (local_cells R d s m c g b la lbl mx stream slot);[intros a v ad ex;exact (proj1 (call a v ad ex))|exact size|exact raw]. }
 pose proof (cells_size_back stream g b size) as total.
 assert (client:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateBackReturnA.client F fb R d s m c la lbl er (fun _=>False) mx).
 { split;[exact inv|]. intros a valid addr _ hook away. apply call;[exact valid|exact addr|].
   intros [local|h];[apply away;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.fp_strmA in local;lia|contradiction]. }
 set (mm:=InflateBackStoreA.local_memory fb m mx).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateBackReturnA.redirect F fb sv ctx block len R d s m c la lbl er (fun _=>False) mx _ client total all mi)
       as (old & _ & _ & _ & _ & kept).
 change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo LR HP AI G R d s mm c la lbl er) in old.
 pose proof old as (_ & _ & _ & chain & _ & heap0 & lib0 & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateBackLibraryA.stable LibRepFullA.lib_lawsA_full G R R' d (pws c) la lbl [] nl (psa_m s) (psa_m s') mm mx sp lib0
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_chain_blocks_ofA mm (mv_arena c) d la chain) heap0 heap kept) as lib'.
 assert (same:d_arena d'=d_arena d /\ d_t d'=d_t d /\ d_prog d'=d_prog d /\ d_cfg d'=d_cfg d /\ d_h d'=d_h d /\ d_steps d'=d_steps d)
    by (rewrite form;repeat split;reflexivity).
 destruct same as (ar & tab & prog & cfg & hand & steps).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateBackReturnA.close F fb sv ctx top block len rep R R' d d' s s' m mx c la lbl nl er (fun _=>False)
     (InflateBackSetupA.prepared g b) (cells stream g b) 0 slot eq_refl total all client ltac:(intros a [])
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le (ac_L F) R R' le) heap io ef mi rt stack rel' (di_wf _ di') ar tab prog cfg hand steps (build lib')) as (inv' & pres & slot0 & tight).
 split;[exact di'|]. split;[exact (InitBlocks.frame d d' nb 1 di form ticks)|]. split;[exact pres|]. split;[exact inv'|].
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateBackNativeFrameA.after F fb sv ctx top block len LR rep R R' d d' s s' mm mx c la lbl (cells stream g b) 0);
   [exact total|exact slot0|exact le|now exists la,(nl++lbl),er|exact all|exact kept|exact tight].
Qed.
End InitFrame.
