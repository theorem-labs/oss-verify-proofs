(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackBuffersAU DriverAstrInflateBackFillAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackPendingAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA StackA ShadowWrA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackDecoderA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmFrameKitSA ArmFrameEntSA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackFillAU DriverAstrInflateBackBuffersAU InflateBackCallbackCellsA.
Import ListNotations.
Local Open Scope Z_scope.
Module Model := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.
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
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallbackCellsA.
Module N := DriverAstrInflateBackNativeFrameAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module SK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackDecoderA.
Section Call.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word) (base:list (N*(AsanCtrl.aptr*Z))) (count:nat).
Variables (ra t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
          (FR:bvmap 5 word) (fc:bv 32).
Variables (pre:bool) (bytes:list Z) (input win ptr:Z) (j1 j2 gap:list byte).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation st := (fb+544).
Local Abbreviation cb := (fb+688).
Local Abbreviation nin := (if pre then input else 0).
Local Abbreviation bs := (if pre then bytes else []).
Local Abbreviation ic := (pre,bytes).
Local Abbreviation ctxcells := (I.ibctx_cellsA input ic C.out0 (wz 0)).
Local Abbreviation full := (I.zstrm_back_in_cellsA nin (zlength bs) j1 ptr j2 ++ [CB 32 gap] ++ ctxcells).
Local Abbreviation regs := (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz st) (wz D.f_ib_in) (wz cb)
 (wz D.f_ib_out) (wz cb) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
Lemma run R d s m c la lbl er ist :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> B.ablk fb (fb+1024) ->
 N.frame F fb sv (P.rep base count) R d s m c full 0 ->
 M.MemInvAo (P.rep base count) HP AI G R d s m c la lbl er ->
 0<input<2^64 -> 0<win<2^64 ->
 rw_cells psegsAUS m D.d_sc_in [C8 (wz input)] -> rw_cells psegsAUS m D.d_sc_win [C8 (wz win)] ->
 bytes_at psegsAUS m input (to_bytes bytes) -> zlength bytes<=8192 -> Forall (fun b=>0<=b<256) bytes ->
 bv_unsigned ra mod 2=0 -> frm0 fc ->
 0<InflateState.is_wsize ist<=I.WIN_A -> InflateState.is_wnext ist=0 -> InflateState.is_sane ist=1 ->
 let bm:=L.bmapA (d_blocks d) lbl in
 I.brep_infA m bm ptr win ist ->
 evtF psegsAUS R
 (I.ib_postA AI ra (wz sp) (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  (ac_L F) R (psa_m s) (ac_lb G++la++lbl) (ac_fk G) bm (ac_lo F) st ptr win cb input (wz 0) ist m
  (InfBack.inflateBack_m Model.ib_in Model.ib_out ist (DslZlibS.zt_win (d_t d)) (negb pre) bs ic C.out0 (I.ib_in_nA bs ic)))
 (MS regs FR (wz D.f_inflateBack) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake slot inv ip wp ci cw held cap bounds ra_ok frm wsize wnext sane bm state.
 pose proof slot as (fp & closed & _ & _ & cells & tags).
 pose proof inv as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _ & rt & s0z & s0w & _ & glob & _).
 pose proof fp as (stkr & stks & img & imgs & fkr & _).
 pose proof (actx_okA_site F ctx) as (align & lo & depth & height & high & _ & _ & run_top & fake_zone & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F fb ctx fake) as (_ & free & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.sm_free_LBa G la lbl 0 free) as sm.
 pose proof (FrameAlignment.AU.arm_frame_aligned (P.rep base count) HP F fb R d s m c closed) as aligned.
 pose proof (B.ablk_lin _ _ fake) as (start & nonneg & ftop & flimit). unfold B.AIMG_HI in start.
 pose proof (@ATOP_range rc) as (al & ah). unfold ATOP_MIN,ATOP_MAX in al,ah.
 unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
 assert (spval:bv_unsigned (wz sp)=sp) by (apply unsigned_lit;lia).
 destruct (DriverAstrInflateBackBuffersAU.geometry F fb R d s m c la lbl er base count input win ptr ist inv ip wp ci cw state)
    as (input_slice & input_area & input_top & window_slice & win8 & inwin & winbytes & winlen & winrange & state_slice & apart & sa & ia).
 destruct window_slice as (wsh & waw & wam & wlow & wmem & wr & wsr & wround & wf).
 destruct state_slice as (_ & _ & _ & _ & _ & sr & ssr & _ & sf).
 pose proof rt as (shbase & uar & _).
 destruct (X.image m glob) as (fixl & fixd & order & lbase & lext & dbase & dext).
 apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _ _ _)) in cells as (stream & rest).
 change (rw_cells psegsAUS m (st+112) ([CB 32 gap]++ctxcells)) in rest.
 apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _ _ _)) in rest as (_ & callback).
 change (rw_cells psegsAUS m (st+112+32) ctxcells) in callback. replace (st+112+32) with cb in callback by lia.
 pose proof (proj1 (DriverAstrInflateBackFillAU.shadows F fb R d s m c sv full true slot)) as stz.
 assert (cbz:shz0 psegsAUS m cb I.IBC_SIZE_A).
 { pose proof tags as [[_ tbytes] _]. unfold shz0,u8ro.
   replace (shadow_of cb) with (shadow_of fb+68+Z.of_nat 18) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
   replace (nshz cb I.IBC_SIZE_A) with 6%nat by (apply Nat2Z.inj;rewrite nshz_val by (unfold I.IBC_SIZE_A;lia);unfold I.IBC_SIZE_A;Z.div_mod_to_equations;lia).
   exact (DriverAstrInflateBackFillAU.byte_slice _ _ _ _ 18 6 tbytes ltac:(vm_compute;lia)). }
 assert (local_rng:forall off n sh k,LK.slot_okA off n sh k -> off=8*sh -> n=8*k -> 0<n ->
   rng R (fb+off) n /\ rng R (shadow_of (fb+off)) (Z.of_nat (nshz (fb+off) n))).
 { intros off n sh k shape off_eq n_eq npos.
   destruct (LK.arm_slot_rngA (P.rep base count) HP AI F fb R d s m c off n sh k shape fp closed) as (body & shade).
   split;[exact body|]. replace (shadow_of (fb+off)) with (shadow_of fb+sh) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
   rewrite nshz_val by (unfold LK.slot_okA in shape;unfold SAU_DS_LOC in *;intuition lia);replace ((fb+off+n-1)/8-(fb+off)/8+1) with k by (Z.div_mod_to_equations;lia);exact shade. }
 destruct (local_rng 544 112 68 14 ltac:(vm_compute;intuition congruence) eq_refl eq_refl ltac:(lia)) as (strng & stsr).
 destruct (local_rng 688 48 86 6 ltac:(vm_compute;intuition congruence) eq_refl eq_refl ltac:(lia)) as (cpr & cpsr).
 assert (in_local:forall p n,fb<=p -> p+n<=fb+1024 ->
   I.in_heap_listA (M.LBa G la lbl) p n /\ I.in_fake_listA (ac_fk G) p n).
 { intros p n lower upper;split.
   - exists (ds_fkblkA fb);split;[apply M.In_LBa_fk;left;reflexivity|change (fb<=p /\ p+n<=fb+1024);lia].
   - exists SAU_DS_FKC,fb,1024;split;[left;reflexivity|lia]. }
 destruct (in_local st I.ZSTRM_SIZE_BA ltac:(lia) ltac:(unfold I.ZSTRM_SIZE_BA;lia)) as (sth & stf).
 destruct (in_local cb I.IBC_SIZE_A ltac:(lia) ltac:(unfold I.IBC_SIZE_A;lia)) as (cbh & cbf).
 assert (stack':stk psegsAUS m (ac_lo F) sp) by (apply (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stack ltac:(lia)))).
 assert (sz:stk_shz0 psegsAUS m sp I.IB_STACK_A).
 { unfold stk_shz0 in *. eapply (SK.shz0_sub _ m (ac_sp F-ARM_STACK_A) ARM_STACK_A);[| | | | |exact s0z];unfold ARM_STACK_A,I.IB_STACK_A;lia. }
 assert (sw:stk_shw psegsAUS m sp I.IB_STACK_A).
 { unfold stk_shw in *. eapply (SK.shw_sub _ m (ac_sp F-ARM_STACK_A) ARM_STACK_A);[| | | | |exact s0w];unfold ARM_STACK_A,I.IB_STACK_A;lia. }
 assert (rom:forall x,D.seg0_lo<=bv_unsigned x<D.seg1_hi -> m x=None).
 { intros x addr. destruct (m x) as [b|] eqn:e;[|reflexivity]. pose proof (mi _ _ e) as ro. rewrite p_ro_addr in ro.
   destruct (Z.leb_spec0 D.img_lo (bv_unsigned x));destruct (Z.ltb_spec0 (bv_unsigned x) D.seg2_lo);cbn in ro;try discriminate;lia. }
 assert (ctx_ok:I.ibctx_okA ic C.out0).
 { unfold I.ibctx_okA,C.out0;cbn [fst snd Model.ibo_total Model.ibo_calls Model.ibo_stopped Model.ibo_h].
   split;[lia|]. split;[exact bounds|]. vm_compute;intuition congruence. }
 assert (lbound:0<=zlength bytes) by (unfold zlength;lia).
 assert (memrange:amem_rng input (zlength bytes)) by (clear - input_area cap;unfold amem_rng in *;lia).
 assert (state_ext:forall a,L.fp_blksA bm (L.inf_blksA ist) a -> ~L.fp_strmA st a /\ ~(cb<=a<cb+I.IBC_SIZE_A) /\ ~(win<=a<win+I.WIN_A)).
 { intros a hit;destruct (sa a hit) as [loc w];unfold L.fp_strmA,I.IBC_SIZE_A;intuition lia. }
 assert (listed:forall b blk,In b (L.inf_blksA ist) -> bm b=Some blk -> In blk (ac_lb G++la++lbl)).
 { intros b blk _ map. apply in_or_app;right;apply in_or_app;right;exact (Law.bmapA_In _ _ _ _ map). }
 assert (input_ok:0<zlength bytes ->
   shz psegsAUS m input (zlength bytes) /\ A.asan_win m input (zlength bytes) /\ amem_rng input (zlength bytes) /\
   D.img_hi<=input /\ I.in_heap_listA (M.LBa G la lbl) input (zlength bytes)).
 { intros pos;destruct (input_slice _ (conj pos cap)) as (h & a & r & l & b & _);exact (conj h (conj a (conj r (conj l b)))). }
 assert (input_rng:0<zlength bytes -> rng R input (zlength bytes) /\ rng R (shadow_of input) (Z.of_nat (nshz input (zlength bytes))) /\ I.win_shA R input (zlength bytes)).
 { intros pos;destruct (input_slice _ (conj pos cap)) as (_ & _ & _ & _ & _ & h & s' & r & _);exact (conj h (conj s' r)). }
 assert (input_fake:0<zlength bytes -> input+zlength bytes<=B.al_fake (ac_L F) \/ B.al_fake (ac_L F)+FK.FAKESZ<=input).
 { intros pos;destruct (input_slice _ (conj pos cap)) as (_ & _ & _ & _ & _ & _ & _ & _ & f);exact f. }
 assert (in_top:input+zlength bytes<=ac_lo F /\ input+zlength bytes<2^47) by (clear - lo input_top cap ah;lia).
 assert (nx:forall x,input<=x<input+zlength bytes -> ~I.zbXA bm st cb win ist x) by (intros x hit;apply ia;lia).
 assert (nz:~I.zbXA bm st cb win ist input) by (apply ia;lia).
 eapply (Lib.inflateBack (ac_L F) R (psa_m s) (ac_lb G++la++lbl) (ac_fk G) bm m FR fc)
    with (j1:=j1) (j2:=j2) (lo:=ac_lo F); rewrite ?spval.
 - exact state.
 - exact listed.
 - exact heap.
 - exact uar.
 - exact shbase.
 - exact sm.
 - exact mi.
 - exact rt.
 - exact rom.
 - exact stack'.
 - exact lo.
 - clear - lo al;unfold HIGHMEM_LO;lia.
 - clear - depth top;unfold I.IB_STACK_A;lia.
 - clear - run_top top;lia.
 - clear - align top;Z.div_mod_to_equations;lia.
 - exact sz.
 - exact sw.
 - reflexivity.
 - exact ra_ok.
 - exact frm.
 - exact stream.
 - clear - nonneg;lia.
 - clear - aligned;Z.div_mod_to_equations;lia.
 - exact stz.
 - clear - fake;unfold amem_rng,HIGHMEM_LO,SHB,B.ablk,B.AIMG_HI,B.KLS,I.ZSTRM_SIZE_BA in *;lia.
 - clear - start;lia.
 - left;clear - lo ftop;unfold I.ZSTRM_SIZE_BA;lia.
 - exact sth.
 - destruct pre;cbn [negb];intuition congruence || lia.
 - destruct pre;cbn [negb];congruence.
 - destruct pre;cbn [negb fst];congruence.
 - destruct pre;cbn [negb];[intros _;exact (conj held (proj1 ip))|discriminate].
 - destruct pre;cbn [negb];[intros _;exact input_ok|discriminate].
 - clear - cap;destruct pre;[lia|change (0<2^31);lia].
 - destruct pre;[exact bounds|constructor].
 - clear - cap;destruct pre;[change (zlength bytes+0<2^31)|change (0+zlength bytes<2^31)];lia.
 - change (zlength bytes<2^31);lia.
 - exact winbytes.
 - exact (proj1 wp).
 - exact win8.
 - exact inwin.
 - exact wsh.
 - exact waw.
 - exact wam.
 - exact wlow.
 - exact wsize.
 - exact winlen.
 - exact winrange.
 - exact wnext.
 - exact sane.
 - exact callback.
 - clear - nonneg;lia.
 - clear - aligned;Z.div_mod_to_equations;lia.
 - exact cbz.
 - clear - fake;unfold amem_rng,HIGHMEM_LO,SHB,B.ablk,B.AIMG_HI,B.KLS,I.IBC_SIZE_A in *;lia.
 - clear - start;lia.
 - left;clear - lo ftop;unfold I.IBC_SIZE_A;lia.
 - exact cbh.
 - exact ctx_ok.
 - exact held.
 - exact (proj1 ip).
 - exact input_ok.
 - right;exact (proj1 in_top).
 - exact (proj2 in_top).
 - exact memrange.
 - destruct pre;[exact memrange|left;change (0<=0 /\ 0+0<=SHB);unfold SHB;lia].
 - destruct pre;cbn [negb];[intros _;split;[right;exact (proj1 in_top)|exact (proj2 in_top)]|discriminate].
 - change (0<=0);lia.
 - left;unfold I.ZSTRM_SIZE_BA;lia.
 - clear - apart;unfold I.WIN_A,I.ZSTRM_SIZE_BA in *;lia.
 - clear - apart;unfold I.WIN_A,I.IBC_SIZE_A in *;lia.
 - exact state_ext.
 - exact nx.
 - destruct pre;cbn [negb];[intros _;exact nx|discriminate].
 - intros _;exact nz.
 - destruct pre;cbn [negb];[intros _ _;exact nz|discriminate].
 - exact fixl.
 - exact fixd.
 - exact order.
 - exact lbase.
 - exact lext.
 - exact dbase.
 - exact dext.
 - exact stkr.
 - exact stks.
 - exact img.
 - exact imgs.
 - exact fkr.
 - exact fake_zone.
 - exact sf.
 - exact strng.
 - exact stsr.
 - exact cpr.
 - exact cpsr.
 - exact sr.
 - exact ssr.
 - exact wr.
 - exact wsr.
 - exact wround.
 - exact input_rng.
 - destruct pre;cbn [negb];[intros _;exact input_rng|discriminate].
 - exact stf.
 - exact cbf.
 - exact wf.
 - exact input_fake.
 - destruct pre;cbn [negb];[intros _;exact input_fake|discriminate].
Qed.
End Call.
