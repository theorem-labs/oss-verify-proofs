(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackCallbacksAU DriverAstrInflateBackDecodeCallAU DriverAstrInflateBackInitFrameAU DriverAstrInflateBackInputMemoryAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Frame Tac RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibiwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InfBack InflateState ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackCallbacksAU DriverAstrInflateBackDecodeCallAU DriverAstrInflateBackInputMemoryAU DriverAstrInflateBackPendingAU
 DriverAstrInflateBackNativeFrameAU InflateBackCallbackCellsA DriverAstrInflateBackInitFrameAU InflateBackModelA.
Import ListNotations.
Local Open Scope Z_scope.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Module Pending := DriverAstrInflateBackPendingAU.
Module N := DriverAstrInflateBackNativeFrameAU.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallbackCellsA.
Module MemIn := DriverAstrInflateBackInputMemoryAU.
Module Actual := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.
Module Hook := DriverAstrInflateBackCallbacksAU.
Module Decode := DriverAstrInflateBackDecodeCallAU.
Module LRList := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Section Call.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (len:length sv=13%nat).
Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Variables (wb:Z) (pre:bool) (bytes:list Z) (input win ptr:Z) (g cb0 j1 j2:list byte).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation st := (fb+544).
Local Abbreviation cb := (fb+688).
Local Abbreviation bits := (wz wb).
Local Abbreviation flag := (wz (Z.b2z pre)).
Local Abbreviation staged := (wz (zlength bytes)).
Local Abbreviation pc off := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)).
Local Abbreviation global := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in-1964)).
Local Abbreviation reg0 := (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz sp)
 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz fb) (wz (shadow_of fb)) (wz fb) bits flag (wz st) staged (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win-2036)) global (wz (V_A F)) t3 t4 t5 t6).
Variables (base:list (N*(AsanCtrl.aptr*Z))) (nl lbl la:list (AsanCtrl.aptr*Z*Z)) (er:word).
Local Abbreviation rep := (Pending.rep base (length nl)).
Local Abbreviation before := (DriverAstrInflateBackInitFrameAU.cells (I.zstrm_back_cellsA j1 ptr j2) g cb0).
Local Abbreviation bs := (if pre then bytes else []).
Local Abbreviation ic := (pre,bytes).
Local Abbreviation full := (I.zstrm_back_in_cellsA (if pre then input else 0) (zlength bs) (C.middle j1) ptr j2++[CB 32 g]++I.ibctx_cellsA input ic C.out0 (wz 0)).
Lemma run R di si mi c ist :
 N.frame F fb sv rep R di si mi c before 0 -> M.MemInvAo rep HP AI G R di si mi c la (nl++lbl) er ->
 MemIn.bindings mi input win bytes -> 0<input<2^64 -> 0<win<2^64 -> frm0 fc ->
 zlength bytes<=8192 -> Forall (fun b=>0<=b<256) bytes ->
 0<is_wsize ist<=I.WIN_A -> is_wnext ist=0 -> is_sane ist=1 ->
 let bm:=LRList.bmapA (d_blocks di) (nl++lbl) in
 I.brep_infA mi bm ptr win ist ->
 evtF psegsAUS R (fun ms=>exists md,N.frame F fb sv rep R di si md c full 0 /\
  M.MemInvAo rep HP AI G R di si md c la (nl++lbl) er /\
  munch [(sp-2224,sp);(st,fb+736)] mi md /\ wmono psegsAUS mi md /\ I.brep_infA md bm ptr win ist /\
  I.ib_postA AI (pc 0x3dcc) (wz sp) (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz sp) (wz fb) (wz (shadow_of fb))
    (wz fb) bits flag (wz st) staged (wz cb) global (wz (V_A F)) (ac_L F) R (psa_m si) (ac_lb G++la++(nl++lbl)) (ac_fk G) bm (ac_lo F)
    st ptr win cb input (wz 0) ist md (Actual.decoded pre bytes ist (d_t di)) ms)
  (MS reg0 fr (pc 0x1450) fc None mi (seg_rom psegsAUS)).
Proof.
 intros slot inv bindings ip wp frm cap data wsize next sane bm state.
 eapply evtF_cut.
 { eapply Hook.setup with (sv:=sv) (c:=c) (d:=di) (s:=si) (base:=base) (count:=length nl)
    (la:=la) (lbl:=nl++lbl) (er:=er) (input:=input) (ptr:=ptr) (g:=g) (b:=cb0) (j1:=j1) (j2:=j2) (pre:=pre) (bytes:=bytes);
   first [exact ctx|exact top|exact block|exact len|exact slot|exact inv|exact ip|exact (proj1 bindings)]. }
 intros ms (u & v & k & a5' & a6' & a7' & h & i & j & l & md & -> & slotd & invd & pm & writes & mono).
 destruct (MemIn.stores F fb rep R di si mi c la (nl++lbl) er md input win bytes ctx top block inv ip cap bindings writes mono) as (cin & cwin & held).
 pose proof (MemIn.state_after F fb rep R di si mi c la (nl++lbl) er md ptr win ist ctx top block inv state writes mono) as repd.
 eapply evtF_cut.
 { eapply Decode.run with (sv:=sv) (base:=base) (count:=length nl) (d:=di) (s:=si) (c:=c) (la:=la) (lbl:=nl++lbl)
    (er:=er) (pre:=pre) (bytes:=bytes) (input:=input) (win:=win) (ptr:=ptr) (j1:=C.middle j1) (j2:=j2) (gap:=g) (ist:=ist);
   first [exact ctx|exact top|exact block|exact slotd|exact invd|exact ip|exact wp|exact cin|exact cwin|exact held|
     exact cap|exact data|exact frm|exact wsize|exact next|exact sane|exact repd|vm_compute;intuition congruence]. }
 intros ms post;apply evtF_done;exists md;split;[exact slotd|]. split;[exact invd|]. split;[exact writes|]. split;[exact mono|]. split;[exact repd|].
 assert (consumed:I.ib_in_nA bs ic=zlength bytes) by
   (destruct pre;[change (zlength bytes+0=zlength bytes)|change (0+zlength bytes=zlength bytes)];lia).
 rewrite consumed in post.
 exact post.
Qed.
End Call.
