(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackCallerStoreAU DriverAstrInflateBackFillAU DriverAstrInflateBackInitFrameAU DriverAstrInflateBackLocalStateAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Frame Tac RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackInitFrameAU
 DriverAstrInflateBackLocalStateAU DriverAstrInflateBackCallerStoreAU DriverAstrInflateBackPendingAU InflateBackCallbackCellsA DriverAstrInflateBackFillAU InflateBackCallsA.
Import ListNotations.
Local Open Scope Z_scope.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module N := DriverAstrInflateBackNativeFrameAU.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallbackCellsA.
Module Calls := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallsA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
Module P := DriverAstrInflateBackPendingAU.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Callbacks.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME) (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (len:length sv=13%nat).
Variables (base:list (N*(AsanCtrl.aptr*Z))) (count:nat) (pre:bool) (bytes:list Z) (input ptr:Z) (j1 j2 g b:list BvBase.byte).
Variables (ra x3 x4 t0 t1 t2 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x27 t3 t4 t5 t6 bits ctx0:word)
   (fr:bvmap 5 word) (fc:bv 32).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation st := (fb+544).
Local Abbreviation cb := (fb+688).
Local Abbreviation flag := (wz (Z.b2z pre)).
Local Abbreviation staged := (wz (zlength bytes)).
Local Abbreviation addr off := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)).
Local Abbreviation global := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in-1964)).
Local Abbreviation rep := (P.rep base count).
Local Abbreviation before := (DriverAstrInflateBackInitFrameAU.cells (I.zstrm_back_cellsA j1 ptr j2) g b).
Local Abbreviation zs := (I.zstrm_back_in_cellsA (if pre then input else 0) (zlength (if pre then bytes else [])) (C.middle j1) ptr j2).
Local Abbreviation cc := (I.ibctx_cellsA input (pre,bytes) C.out0 (wz 0)).
Local Abbreviation after := (zs++[CB 32 g]++cc).
Local Abbreviation regs ret u v k a0 a1 a2 a3 a4 a5 a6 a7 ctxreg h i j l :=
 (mkR ret (wz sp) x3 x4 u v k x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 (wz fb) x19 x20 bits flag (wz st) staged ctxreg global x27 h i j l).
Theorem setup R d s m c la lbl er :
 N.frame F fb sv rep R d s m c before 0 -> M.MemInvAo rep HP AI G R d s m c la lbl er ->
 0<input<2^64 -> rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz input)] ->
 evtF psegsAUS R (fun ms=>exists u v k a5 a6 a7 h i j l mx,
   ms=MS (regs (addr 0x3dcc) u v k (wz st) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_in) (wz cb) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_out) (wz cb) a5 a6 a7 (wz cb) h i j l)
     fr (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack) fc None mx (seg_rom psegsAUS) /\
   N.frame F fb sv rep R d s mx c after 0 /\ M.MemInvAo rep HP AI G R d s mx c la lbl er /\
   presFA AI G (winArmSAU F fb) m mx /\ munch [(sp-2224,sp);(st,fb+736)] m mx /\ wmono psegsAUS m mx)
 (MS (regs ra t0 t1 t2 (wz 0) x11 x12 x13 x14 x15 x16 x17 ctx0 t3 t4 t5 t6) fr (addr 0x1450) fc None m (seg_rom psegsAUS)).
Proof.
 intros slot inv ip input_cell. pose proof slot as (fp & state & _ & _ & body & _).
 pose proof fp as (_ & _ & image & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block) as (low & flo & fhi & limit).
 pose proof ctx as (_ & floor & depth & height & high & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
 pose proof (L.arm_slot_numA fb block) as (fbimg & _).
 apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _ _ _)) in body as [stream tail].
 change (rw_cells psegsAUS m (st+112) [CB 32 g;CB 48 b]) in tail.
 apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _ [CB 32 g] [CB 48 b])) in tail as [gap initial].
 replace (st+112+Z.of_nat (cells_size [CB 32 g])) with cb in initial by (cbn;lia).
 destruct (L.rw_cells_CB_split3LK m cb 48 8 32 b ltac:(lia) initial) as (left & center & right).
 replace (cb+Z.of_nat 8) with (fb+696) in center by lia.
 pose proof (proj1 (proj1 stream)) as (jlen & _ & _ & _ & _ & jend & _).
 eapply Calls.init_succeeded. eapply evtF_cut.
 { eapply (DriverAstrInflateBackFillAU.clear F fb ctx top block) with (stream:=false) (d:=d) (s:=s) (c:=c) (sv:=sv) (cl:=before);
    [exact slot|exact center]. }
 intros ms (u & v & k & a1 & a2 & a3 & a4 & a5 & a6 & a7 & h & i & j & l & m1 & -> & first & mono1 & mi & zero).
 rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 change (munch [(sp-2224,sp);(fb+696,fb+696+32)] m m1) in first.
 replace (fb+696+32) with (fb+728) in first by lia.
 assert (stream1:rw_cells psegsAUS m1 st (I.zstrm_back_cellsA j1 ptr j2)).
 { eapply rw_cells_transport;[exact stream|exact first|exact mono1|change (disjoint_from [(sp-2224,sp);(fb+696,fb+728)] st 112);cbn [disjoint_from];intuition lia]. }
 assert (gap1:rw_cells psegsAUS m1 (st+112) [CB 32 g]).
 { eapply rw_cells_transport;[exact gap|exact first|exact mono1|cbn [disjoint_from cells_size csize];intuition lia]. }
 assert (callback1:rw_cells psegsAUS m1 cb [CB 8 (firstn 8 b);CB 32 (repeat (Z_to_bv 8 0) 32);CB 8 (skipn 40 b)]).
 { apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _ [_] _));split.
   - eapply rw_cells_transport;[exact left|exact first|exact mono1|cbn [disjoint_from cells_size csize];intuition lia].
   - apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _ [_] _));split;[replace (cb+Z.of_nat (cells_size [CB 8 (firstn 8 b)])) with (fb+696) by (cbn;lia);exact zero|].
     eapply rw_cells_transport;[exact right|exact first|exact mono1|cbn [disjoint_from cells_size csize];intuition lia]. }
 assert (input1:rw_cells psegsAUS m1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz input)]).
 { eapply rw_cells_transport;[exact input_cell|exact first|exact mono1|cbn [disjoint_from cells_size csize];intuition lia]. }
 pose proof (C.callback_before m1 cb _ _ callback1) as cf. pose proof (C.stream_before m1 st j1 ptr j2 stream1) as sf.
 destruct (L.arm_slot_rngA rep HP AI F fb R d s m c 544 112 68 14 ltac:(vm_compute;intuition congruence) fp state) as [sroom _].
 destruct (L.arm_slot_rngA rep HP AI F fb R d s m c 688 48 86 6 ltac:(vm_compute;intuition congruence) fp state) as [croom _].
 eapply Calls.prepare_callbacks with (fl:=Z.b2z pre);[exact image|exact ip|destruct pre;cbn;lia|lia|lia|lia|exact mi|exact input1|exact cf|exact sf|exact croom|exact sroom|].
 intros mx second mono2 mi' cb2 st2.
 pose proof (C.stream_after mx st input pre bytes j1 ptr j2 jlen jend st2) as str.
 pose proof (C.callback_after mx cb input pre bytes cb2) as context.
 assert (gap2:rw_cells psegsAUS mx (fb+656) [CB 32 g]).
 { replace (fb+656) with (st+112) by lia.
   eapply rw_cells_transport;[exact gap1|exact second|exact mono2|cbn [disjoint_from cells_size csize];intuition lia]. }
 pose proof (DriverAstrInflateBackLocalStateAU.join fb mx zs g cc eq_refl str gap2 context) as full.
 assert (mu:munch [(sp-2224,sp);(st,fb+736)] m mx).
 { eapply munch_trans;[eapply munch_weaken;[|exact first]|eapply munch_weaken;[|exact second]];intros a outside_;cbn [outside] in *;intuition lia. }
 pose proof (wmono_trans psegsAUS _ _ _ mono1 mono2) as mono.
 destruct (DriverAstrInflateBackCallerStoreAU.mutate F fb sv ctx top block len rep (P.frame base count) (P.vm base count)
   R d s m mx c la lbl er before after 0 eq_refl eq_refl slot inv mu mono mi' full) as (slot' & opened & pres).
 apply evtF_done. exists u,v,k,a5,a6,a7,h,i,j,l,mx. split;[reflexivity|]. exact (conj slot' (conj opened (conj pres (conj mu mono)))).
Qed.
End Callbacks.
