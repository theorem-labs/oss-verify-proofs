(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackInitFrameAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackPendingAU DriverAstrInflateBackSetupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Image Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibiwStmt A_i2wStmt InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackSetupAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackInitFrameAU DriverAstrInflateBackPendingAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module B := DriverAstrInflateBackFrameAU.
Module N := DriverAstrInflateBackNativeFrameAU.
Module K := DriverAstrInflateBackInitFrameAU.
Module Init := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ibiwStmt.
Module Stream := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Outcome.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Variables (g b:list byte) (w:Z) (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME) (block:K.Blocks.ablk fb (fb+1024)) (len:length sv=13%nat).
#[local] Abbreviation G := (arm_ctxA F fb).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation pv := (fb+544).
Definition outcome R d (s:PStateA) m c la lbl er os rcv d' s' R' ms' :=
 fp_le R R' /\ dinv d' /\ mfSA 1 d d' /\ -2^31<=rcv<2^31 /\
 exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx,
  ms'=MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (ret_pc ra) fc None mx (seg_rom psegsAUS) /\ frm0 fc /\ presFA AI G (winArmSAU F fb) m mx /\
 match os with
 | None => rcv<>Z_OK /\ d_blocks d'=d_blocks d /\ M.MemInvAo LR HP AI G R' d' s' mx c la lbl er /\
            B.frame F fb R' d' s' mx c sv (DriverAstrInflateBackSetupAU.prepared g b) 0
 | Some ist => rcv=Z_OK /\ exists nb nl S j1 j2,
   L.lbl_relA nb nl /\ d_blocks d'=nb++d_blocks d /\
   Permutation (map fst nb) (L.inf_blksA ist) /\ 0<is_wsize ist<=Stream.WIN_A /\ is_wnext ist=0 /\ is_sane ist=1 /\
   Stream.brep_infA mx (L.bmapA (d_blocks d') (nl++lbl)) S w ist /\
   (S+Stream.ISTATE_SIZE_A<=pv \/ pv+Stream.ZSTRM_SIZE_BA<=S) /\
   M.MemInvAo (DriverAstrInflateBackPendingAU.rep (d_blocks d) (length nl)) HP AI G R' d' s' mx c la (nl++lbl) er /\
   N.frame F fb sv (DriverAstrInflateBackPendingAU.rep (d_blocks d) (length nl)) R' d' s' mx c (K.cells (Stream.zstrm_back_cellsA j1 S j2) g b) 0 /\
   d'=sd_alloc_n (sd_blocks d (nb++d_blocks d)) (d_alloc_n d') /\ d_alloc_n d<=d_alloc_n d'<=d_alloc_n d+1 /\ psa_so s'=psa_so s /\
   (forall a,0<=a<2^64 -> Alloc.aclient_addr (Alloc.aci AI) (M.LBa G la lbl) sp a -> ~Init.ibiwX pv a ->
    mx (wa a)=m (wa a) /\ (wview psegsAUS m (wa a)<>None -> wview psegsAUS mx (wa a)<>None))
 end.

Theorem analyze R d s m c la lbl er os z1 rcv d' s' R' ms' :
 B.frame F fb R d s m c sv (DriverAstrInflateBackSetupAU.prepared g b) 0 -> M.MemInvAo LR HP AI G R d s m c la lbl er ->
 dinv d -> d_alloc_n d+1<2^31 ->
 Init.ibiw_postA AI ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  (ac_L F) R d s (ac_lb G++la) lbl (ac_fk G) (ac_lo F) pv w m ((os,z1,rcv),d') s' R' ms' ->
 outcome R d s m c la lbl er os rcv d' s' R' ms'.
Proof.
 intros slot inv di room post. cbn [Init.ibiw_postA] in post.
 destruct post as (le & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & mx & nb & nl & -> & frm & form & ticks & ids & nd & labels & heap & io & ef & mi & rt & stack & sh & keep & zsh & rc_range & branch).
 pose proof ctx as (_ & floor & depth & high & ceiling & _). pose proof (@ATOP_lo rc) as atop.
 unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
 assert (spval:bv_unsigned (wz sp)=sp) by (change (sp mod (2^64)=sp);apply Z.mod_small;lia).
 rewrite spval in stack,keep. rewrite <-app_assoc in heap,keep.
 assert (bl:d_blocks d'=nb++d_blocks d) by (rewrite form;reflexivity).
 unfold outcome. split;[exact le|].
 destruct os as [ist|].
 - destruct branch as (ok & perm & win & next & sane & S & j1 & j2 & brep & cells & apart).
   pose proof (K.finish F fb sv ctx top block len (DriverAstrInflateBackPendingAU.rep (d_blocks d) (length nl)) R R' d d' s s' m mx c g b la lbl er nb nl (Stream.zstrm_back_cellsA j1 S j2)
       slot inv di room eq_refl cells le form ticks ids nd heap io ef mi rt stack keep) as done.
   specialize (done ltac:(intro old;unfold DriverAstrInflateBackPendingAU.rep;rewrite DriverAstrInflateBackPendingAU.suffix;
      eapply (DriverAstrRepAU.vm mx d (sd_blocks d' (d_blocks d)) (pws c) la lbl);
      [exact old|rewrite form;reflexivity ..])).
   destruct done as (di' & mf & pres & opened & after).
   split;[exact di'|]. split;[exact mf|]. split;[exact rc_range|].
   exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc,mx.
   split;[reflexivity|]. split;[exact frm|]. split;[exact pres|]. split;[exact ok|].
   exists nb,nl,S,j1,j2. split;[exact labels|]. split;[exact bl|]. split;[exact perm|].
   split;[exact win|]. split;[exact next|]. split;[exact sane|]. split;[rewrite bl;exact brep|].
   exact (conj apart (conj opened (conj after (conj form (conj ticks (conj io keep)))))).
 - destruct branch as (bad & -> & -> & cells).
   pose proof (K.finish F fb sv ctx top block len LR R R' d d' s s' m mx c g b la lbl er [] [] OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.fresh_zstreamA
       slot inv di room eq_refl cells le form ticks ids nd heap io ef mi rt stack keep) as done.
   specialize (done ltac:(intro old;eapply (DriverAstrRepAU.vm mx d d' (pws c) la lbl);
      [exact old|rewrite form;reflexivity ..])).
   destruct done as (di' & mf & pres & opened & after).
   split;[exact di'|]. split;[exact mf|]. split;[exact rc_range|].
   exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc,mx.
   split;[reflexivity|]. split;[exact frm|]. split;[exact pres|].
   exact (conj bad (conj bl (conj opened after))).
Qed.
End Outcome.
