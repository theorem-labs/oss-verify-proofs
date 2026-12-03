(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackLocalStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Bytes MState Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmFrameEntSA A_zallocA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU InflateBackCallsA DriverAstrInflateBackLocalStateAU StageCallAU SAU_A16_sites.
Import ListNotations.
Local Open Scope Z_scope.
Module Back := DriverAstrInflateBackFrameAU.
Module LocalState := DriverAstrInflateBackLocalStateAU.
Module Site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Stage.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word) (cl:list cell).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024))
 (len:length sv=13%nat) (size:cells_size cl=192%nat).
Variables (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) (FR:bvmap 5 word) (fc:bv 32) (raw:Z).
Local Abbreviation at_step off := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)).
Local Abbreviation bits := (wz (Z.land raw 7+8)).
Local Abbreviation stage_context := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win-2036)).
Local Abbreviation stage_input := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in-1964)).
Local Abbreviation caller := (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
      (wz fb) x19 x20 x21 x22 x23 (wz raw) x25 x26 (wz (V_A F)) x28 x29 x30 x31).
Local Abbreviation returned a b c n aa ab ac ad ae af ag h i j k := (mkR (at_step 0x13f4) (wz (ac_s1 F)) x3 x4 a b c x8 x9 (wz n)
 aa ab ac ad ae af ag (wz fb) x19 x20 bits x10 (wz (fb+544)) (wz raw) stage_context stage_input (wz (V_A F)) h i j k).

Lemma run R d s m c :
 Back.frame F fb R d s m c sv cl 0 -> dinv d -> 0<zlength (d_prog d) -> 0<=raw<256 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
   (ZArmsD.stageD (St:=PStateA) (ptr:=AsanCtrl.aptr) DslZlib.SC_IN DslZlib.K_ZBUF d) s
   (fun result s' R' ms' => let '(bs,d'):=result in
     exists a b v aa ab ac ad ae af ag h i j k mx c' input window,
      ms'=MS (returned a b v (zlength bs) aa ab ac ad ae af ag h i j k) FR (at_step 0x13f4) fc None mx (seg_rom psegsAUS) /\
      s'=s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le R R' /\
      Back.frame F fb R' d' s' mx c' sv cl 0 /\
      d'=sd_rng (sd_pc d (d_pc d')) (d_rng d') /\ d_pc d<=d_pc d'<=d_fe d /\ dinv d' /\
      zlength bs<=8192 /\ Forall (fun b=>0<=b<256) bs /\ bytes_at psegsAUS mx input (to_bytes bs) /\
      0<input<2^64 /\ 0<window<2^64 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=input /\ input+8192<=ac_lo F /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=window /\ window+32768<=ac_lo F /\
      rw_cells psegsAUS mx OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz input)] /\ rw_cells psegsAUS mx OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [C8 (wz window)] /\
      presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m mx)
   (MS caller FR (at_step 0x13b0) fc None m (seg_rom psegsAUS)).
Proof.
 intros slot valid live raw_bound. pose proof slot as (fp & inv & (lo & mid & frame) & _).
 destruct (LocalState.scratch F fb ctx R d s m c inv) as (input & window & ip & wp & ilo & ihi & wlo & whi & cin & cwin).
 pose proof inv as (la & lbl & err & opened). pose proof fp as (_ & _ & image & _).
 assert (mi : mem_inv psegsAUS m).
 { clear -opened. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in *. repeat match type of opened with _ /\ _ => destruct opened as [? opened] end;assumption. }
 pose proof ctx as (sp32 & floor & depth & ceiling & high & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vimg & _).
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallsA.stage_call with (input:=input) (window:=window);first [exact image|exact raw_bound|exact ip|exact wp|exact mi|exact cin|exact cwin|idtac].
 apply evtF_done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - change (V_A F) with (V_A (arm_ctxA F fb)).
   eapply (DriverAstrCallsAU.stage (arm_ctxA F fb) R d s m c la lbl err (ac_s1 F) input 0%nat DslZlib.K_ZBUF);
     first [apply actx_site_pushA;assumption|exact fp|exact opened|exact valid|exact live|exact cin|right;reflexivity|lia|
       unfold ARM_STACK_A,Site.STAGE_DEPTH_A,SAU_DS_FRAME in *;cbn [arm_ctxA push_fkA ac_sp];lia|
       unfold SAU_DS_FRAME in top;clear -sp32 top;Z.div_mod_to_equations;lia].
 - intros [bs d'] s' R' ms' (a & b & v & aa & ab & ac & ad & ae & af & ag & h & i & j & k & mx & c' & machine & state & le & opened' &
     handles & arena & cursor & pc & valid' & cap & bounded & staged & writes & mono & preserved).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.fpA_mono F R R' le fp) as fp'.
   assert (inv':MemInvAc LR HP AI (arm_ctxA F fb) R' d' s' mx c') by (exists la,lbl,err;exact opened').
   unfold Site.stageWA,Site.STAGE_DEPTH_A in writes. change (V_A (arm_ctxA F fb)) with (V_A F) in writes.
   change (Z.of_N (Site.scr_capA 0)) with 8192 in writes,cap.
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A16_sites.v_below16 F (actx_okA_site F ctx)) as vm_top.
   unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. unfold SAU_V_SIZE in vm_top.
   pose proof (@ATOP_lo rc) as atop. unfold ATOP_MIN in atop.
   assert (df:dframeA F fb lo mid sv mx).
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;[exact len|exact frame|exact writes|exact mono|].
     cbn [disjoint_from]. repeat split;first [exact I|left;lia|right;lia]. }
   pose proof (LocalState.vm_frame F fb ctx block R R' d d' s s' m mx c c' sv cl 0 size slot fp' inv' (ex_intro _ lo (ex_intro _ mid df)) preserved) as slot'.
   assert (stat:forall addr p, addr=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in \/ addr=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win ->
      rw_cells psegsAUS m addr [C8 p] -> rw_cells psegsAUS mx addr [C8 p]).
   { intros addr p [di|dw] old;subst addr; eapply rw_cells_transport;[exact old|exact writes|exact mono| |exact old|exact writes|exact mono|];
     cbn [disjoint_from cells_size csize];repeat split;first [exact I|left;lia|right;lia]. }
   exists a,b,v,aa,ab,ac,ad,ae,af,ag,h,i,j,k,mx,c',input,window.
   split;[rewrite MState.ret_pc_even in machine by (vm_compute;intuition congruence);exact machine|].
   exact (conj state (conj le (conj slot' (conj cursor (conj pc (conj valid' (conj cap (conj bounded (conj staged
     (conj ip (conj wp (conj ilo (conj ihi (conj wlo (conj whi (conj (stat _ _ (or_introl eq_refl) cin)
       (conj (stat _ _ (or_intror eq_refl) cwin) preserved))))))))))))))))).
Qed.
End Stage.
