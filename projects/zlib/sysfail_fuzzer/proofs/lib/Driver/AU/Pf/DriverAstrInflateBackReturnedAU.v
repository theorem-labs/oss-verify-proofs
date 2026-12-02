(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackAfterMemoryAU DriverAstrInflateBackCloseAU DriverAstrInflateBackEndAU DriverAstrInflateBackFillAU DriverAstrInflateBackFrameAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackPendingAU DriverAstrInflateBackReleaseAU DriverAstrInflateBackReturnCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Tac Cells Frame ZBridge RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA ShadowA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA LibRepA StreamInitStaticA ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibewA A_ibewStmt A_hookStmt InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackFillAU InflateBackCallsA.
Import ListNotations.
Local Open Scope Z_scope.
Module Back := DriverAstrInflateBackNativeFrameAU.
Module Bk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
Module EA_minvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module ELibRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module EZRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.
Module EA_hookStmt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.
Module EImplA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackReleaseAU DriverAstrInflateBackAfterMemoryAU DriverAstrInflateBackReturnCellsAU DriverAstrInflateBackCloseAU DriverAstrInflateBackEndAU DriverAstrInflateBackFrameAU DriverAstrInflateBackPendingAU InflateBackCallbackCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
Module Rel := DriverAstrInflateBackReleaseAU.
Module Keep := DriverAstrInflateBackAfterMemoryAU.
Module RC := DriverAstrInflateBackReturnCellsAU.
Module Close := DriverAstrInflateBackCloseAU.
Module E := DriverAstrInflateBackEndAU.
Module B := DriverAstrInflateBackFrameAU.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallbackCellsA.
Module P := DriverAstrInflateBackPendingAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Section Returned.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Variables (x8 x9 x19 x20 :word) (wb:Z) (pre:bool) (bytes:list Z) (input:Z) (gap:list byte).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation st := (fb+544).
Local Abbreviation cb := (fb+688).
Local Abbreviation bits := (wz wb).
Local Abbreviation flag := (wz (Z.b2z pre)).
Local Abbreviation staged := (wz (zlength bytes)).
Local Abbreviation pc off := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)).
Local Abbreviation global := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in-1964)).
Local Abbreviation final res j1 j2 := (Bk.zstrm_back_cellsA j1 0 j2 ++ [CB 32 gap] ++ Bk.ibctx_cellsA input (InfBack.ibr_ins res) (InfBack.ibr_outs res) (wz 0)).
Definition post R d m c res (r:(zstrm*Z)*DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) sx Rx ms :=
 let '((_,rce),dx):=r in
 Zone.fpk (ac_L F) R Rx /\ dinv dx /\ mfSA 1 d dx /\ -2^31<=InfBack.ibr_rc res<2^31 /\ Bk.ibout_rngA (InfBack.ibr_outs res) /\ rce=Z_OK /\
 exists u v k a1 a2 a3 a4 a5 a6 a7 h i j l fr fc mx j1 j2,
 ms=MS (mkR (pc 0x3dd8) (wz sp) (wz (ac_gp F)) (wz RATP_A) u v k x8 x9 (wz rce) a1 a2 a3 a4 a5 a6 a7 (wz fb) x19 x20 bits flag (wz st) staged (wz cb) (wz (InfBack.ibr_rc res)) (wz (V_A F)) h i j l)
   fr (pc 0x3dd8) fc None mx (seg_rom psegsAUS) /\ frm0 fc /\
 B.frame F fb Rx dx sx mx c sv (final res j1 j2) 0 /\ presFA AI G (winArmSAU F fb) m mx.
Lemma run resv R Ri d di s si m mi md c la lbl er old nb nl ptr ba p la0 b3 b2 b1 ist z1 j1 j2 res ms :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> Block.ablk fb (fb+1024) -> length sv=13%nat -> H.aresv_ok (ac_L F) resv ->
 B.frame F fb R d s m c sv old 0 -> cells_size old=192%nat -> EA_minvA.MemInvAo LR HP AI G R d s m c la lbl er ->
 dinv d -> d_alloc_n d+1<2^31 -> fp_le R Ri -> di=sd_alloc_n (sd_blocks d (nb++d_blocks d)) (d_alloc_n di) ->
 d_alloc_n d<=d_alloc_n di<=d_alloc_n d+1 -> psa_so si=psa_so s ->
 (forall a,0<=a<2^64 -> H.aclient_addr (H.aci AI) (EA_minvA.LBa G la lbl) sp a ->
   ~(ELibRepA.fp_strmA st a \/ EA_hookStmt.hook_XA a) -> Keep.agrees m mi a) ->
 la=la0++[(p,ba,32784);b3;b2;b1] -> ELibRepA.lbl_relA nb nl -> Permutation (map fst nb) (ELibRepA.inf_blksA ist) ->
 let rep:=P.rep (d_blocks d) (length nl) in
 let bs:=if pre then bytes else [] in
 let full:=Bk.zstrm_back_in_cellsA (if pre then input else 0) (zlength bs) j1 ptr j2 ++ [CB 32 gap] ++ Bk.ibctx_cellsA input (pre,bytes) C.out0 (wz 0) in
 Back.frame F fb sv rep Ri di si md c full 0 -> EA_minvA.MemInvAo rep HP AI G Ri di si md c la (nl++lbl) er ->
 munch [(sp-2224,sp);(st,fb+736)] mi md -> wmono psegsAUS mi md ->
 let bm:=ELibRepA.bmapA (d_blocks di) (nl++lbl) in
 Bk.brep_infA md bm ptr (ba+16) ist -> is_self_blk (InfBack.ibr_s res)=is_self_blk ist ->
 Bk.ib_postA AI (pc 0x3dcc) (wz sp) (wz (ac_gp F)) (wz RATP_A) x8 x9 (wz fb) x19 x20 bits flag (wz st) staged (wz cb) global (wz (V_A F))
   (ac_L F) Ri (psa_m si) (ac_lb G++la++(nl++lbl)) (ac_fk G) bm (ac_lo F) st ptr (ba+16) cb input (wz 0) ist md res ms ->
 EImplA.implMDA Ri (zliftD (amallocD resv) afreeD req_fa G0 (fun hk=>InfBack.inflateBackEnd_m hk (InfBack.ibr_s res) z1)
    (sd_t di (DslZlibS.zt_set_win (d_t di) (InfBack.ibr_win res)))) si (post R d m c res) ms.
Proof.
 intros ctx top fake len reserve before old_size open0 valid room le form ticks io init layout labels perm rep bs full slot opened stores mono bm brep self decoded.
 assert (bl:d_blocks di=nb++d_blocks d) by (rewrite form;reflexivity).
 destruct (Rel.singleton di (d_blocks d) lbl nb nl ist ptr (ba+16) md bl labels perm brep) as (xy & blk & blocks & more & mapped & removed & freed).
 subst nb nl.
 assert (all_labels:ELibRepA.lbl_relA (d_blocks di) (blk::lbl)).
 { pose proof open0 as (_ & _ & _ & _ & _ & _ & [(ha & _ & _ & old_labels & _) _] & _).
   rewrite bl;destruct xy as [ap size];destruct blk as [[bp addr] n];cbn in labels |- *;tauto. }
 pose proof brep as (grant & no_win & _).
 pose proof opened as (_ & _ & _ & _ & _ & heap & _ & effects & _).
 pose proof slot as (_ & inv & _ & _ & cells & _).
 pose proof (FrameAlignment.AU.arm_frame_aligned rep HP F fb Ri di si md c inv) as aligned.
 pose proof (proj1 (DriverAstrInflateBackFillAU.shadows F fb Ri di si md c sv full true slot)) as sh.
 apply (proj1 (AB.rw_cells_app _ _ _ _ _)) in cells as [_ tail].
 change (rw_cells psegsAUS md (st+112) ([CB 32 gap]++Bk.ibctx_cellsA input (pre,bytes) C.out0 (wz 0))) in tail.
 apply (proj1 (AB.rw_cells_app _ _ _ _ _)) in tail as [gap_cells _].
 replace (st+112) with (fb+656) in gap_cells by lia.
 assert (window:In (p,ba,32784) la) by (rewrite layout;apply in_or_app;right;left;reflexivity).
 pose proof ctx as (_ & low & depth & ceiling & high & _). pose proof (@ATOP_lo rc) as atop_lo.
 assert (spval:bv_unsigned (wz sp)=sp) by (apply unsigned_lit;unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
 destruct decoded as (u & v & k & a1 & a2 & a3 & a4 & a5 & a6 & a7 & h & i & j & l & fr & fc & me & hj & tj & -> & frm & rc_range & heap_e & mi_e & rt_e & stack_e & shadow_e & keeps & zcells & wc & counters & out_range & wlen & wbytes).
 rewrite spval in stack_e,shadow_e,keeps.
 assert (shadow_z:shz0 psegsAUS me st Bk.ZSTRM_SIZE_BA).
 { apply (RC.shadow F fb la lbl blk bm ist (ba+16) Ri si md me ctx top fake heap no_win mapped
         (ex_intro _ p (ex_intro _ ba (conj window eq_refl))) keeps ltac:(Z.div_mod_to_equations;lia) sh). }
 rewrite ret_pc_even by (vm_compute;intuition congruence). apply Walk.implMDA_prefix. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallsA.end_call;apply evtF_done.
 eapply Laws.implMDA_mono.
 - eapply E.run with (S:=ptr) (j1:=hj) (j2:=tj);first [exact ctx|exact top|exact fake|exact reserve|exact slot|
      exact heap_e|exact all_labels|exact mi_e|exact rt_e|exact stack_e|exact shadow_e|exact frm|exact zcells|exact shadow_z|
      solve [change (bv_unsigned (pc 0x3dd8) mod 2=0);reflexivity]|idtac].
   change (EZRepA.grant_atA EA_hookStmt.HOOK_HDR_A bm (is_self_blk (InfBack.ibr_s res)) ptr Bk.ISTATE_SIZE_A);rewrite self;exact grant.
 - intros [[z rce] dx] sx Rx state (base_fp & u' & v' & k' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & h' & i' & j' & l' & fr' & fc' & mx & -> & frm' & result & shape & heap_x & io_x & mi_x & rt_x & stack_x & _ & keeps_x & zero & _).
   cbn [d_blocks sd_t] in shape,heap_x,keeps_x. rewrite self,removed,<-app_assoc in heap_x,keeps_x. rewrite self,freed in shape. rewrite spval in keeps_x,stack_x.
   assert (fp:Zone.fpk (ac_L F) R Rx) by (eapply Zone.fpk_le_l;eassumption).
   assert (final_d:dx=sd_t (sd_alloc_n d (d_alloc_n di)) (DslZlibS.zt_set_win (d_t d) (InfBack.ibr_win res))).
   { assert (tab:d_t di=d_t d) by (rewrite form;reflexivity).
     rewrite shape,tab. rewrite form at 1. destruct d;reflexivity. }
   pose proof (RC.finish F fb la lbl blk bm ist (ba+16) Ri si md me mx ctx top fake heap no_win mapped
     (ex_intro _ p (ex_intro _ ba (conj window eq_refl))) keeps keeps_x input (InfBack.ibr_ins res) (InfBack.ibr_outs res) (wz 0) ptr hj tj gap (InfBack.ibr_win res)
     gap_cells zcells counters wc zero) as [final_cells final_win].
   pose proof (Keep.clients F fb la lbl blk bm ist (ba+16) Ri si m mi md me mx ctx top heap no_win mapped keeps keeps_x R d s c er open0 init stores mono) as kept.
   pose proof (Keep.image_cells F fb la lbl blk bm ist (ba+16) Ri si md me mx ctx top fake heap no_win mapped
      (ex_intro _ (p,ba,32784) (conj window (conj eq_refl eq_refl))) keeps keeps_x di effects) as ef.
   assert (ef':aef_cells psegsAUS PAEF_BLOCK PAEF_EXT mx (sd_alloc_n d (d_alloc_n di))) by (rewrite form in ef;exact ef).
   destruct (Close.close F fb sv ctx top fake len R Rx d s sx m mx c la lbl er old (final res hj tj) la0 p ba b3 b2 b1 (InfBack.ibr_win res) (d_alloc_n di)
      before old_size eq_refl final_cells valid ticks room layout kept fp heap_x (eq_trans io_x io)
      mi_x rt_x stack_x ef' final_win wlen wbytes) as (di_x & bounded & restored & preserved).
   rewrite final_d;unfold post;rewrite ret_pc_even by (vm_compute;intuition congruence). split;[exact fp|]. split;[exact di_x|]. split;[exact bounded|]. split;[exact rc_range|]. split;[exact out_range|]. split;[exact result|].
   exists u',v',k',a1',a2',a3',a4',a5',a6',a7',h',i',j',l',fr',fc',mx,hj,tj. exact (conj eq_refl (conj frm' (conj restored preserved))).
Qed.
End Returned.
