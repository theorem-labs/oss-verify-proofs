(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackExitAU DriverAstrInflateBackFrameAU DriverAstrInflateBackReportsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU InflateBackCallsA InflateBackFormatsA DriverAstrInflateBackReportsAU DriverAstrInflateBackExitAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Model := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.
Module Calls := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallsA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
Module B := DriverAstrInflateBackFrameAU.
Module Format := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackFormatsA.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.
Module Impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Pres := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Report := DriverAstrInflateBackReportsAU.
Module Exit := DriverAstrInflateBackExitAU.
Section Finish.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word) (cl:list cell).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (len:length sv=13%nat) (size:cells_size cl=192%nat).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Variables (wb n fl decode endrc:Z) (ctxreg global:word).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation st := (fb+544).
Local Abbreviation cb := (fb+688).
Local Abbreviation bits := (wz wb).
Local Abbreviation flag := (wz fl).
Local Abbreviation ret off := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)).
Local Abbreviation regs x10 x25 x26 :=
 (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz sp) x10 a1 a2 a3 a4 a5 a6 a7
  (wz fb) (wz (shadow_of fb)) (wz fb) bits flag (wz st) (wz n) x25 x26 (wz (V_A F)) t3 t4 t5 t6).
Variables (R0 R:footprint) (d0 d:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (s:PStateA) (m0 m:mem) (c:vmc).
Hypotheses (slot:B.frame F fb R d s m c sv cl 0) (valid:dinv d) (room:d_out_bytes d+478<2^63) (frm:frm0 fc)
 (footprint:Zone.fpk (ac_L F) R0 R) (preserved:presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m) (budget:mfSA 1 d0 d).
Local Abbreviation result := (Exit.result F fb sv R0 d0 m0).
Local Abbreviation note := (DslZlibDS.znote psa_so set_so_psa).
Lemma failed : -2^31<=wb<2^31 -> -2^31<=endrc<2^31 -> endrc<>0 ->
 Impl.implMDA R (bindD (note (Format.Lines.ib_init_line wb endrc)) (fun _=>retD 1) d) s result
 (MS (regs (wz endrc) ctxreg global) fr (ret 0x1450) fc None m (seg_rom psegsAUS)).
Proof.
 intros wb_rng err bad;unfold bindD at 1;eapply Laws.implMDA_bind.
 { eapply Report.failed with (sv:=sv) (cl:=cl) (c:=c);
   first [exact ctx|exact top|exact block|exact size|exact slot|exact valid|exact frm|exact wb_rng|exact err|exact bad|lia]. }
 intros [[] dx] sx Rx ms (zone & same & di & mf & u & v & k & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & h & i & j & l & frx & fcx & mx & -> & fx & slotx & pr).
 cbn [snd] in same;subst dx. rewrite ret_pc_even by (vm_compute;intuition congruence).
 apply Laws.implMDA_ret. eapply Calls.failure_exit. eapply Exit.exit with (cl:=cl) (ticks:=2);
 first [exact ctx|exact top|exact block|exact len|exact size|exact slotx|exact fx|lia|solve [eapply Zone.fpk_trans;eassumption]|
   solve [eapply Pres.presFA_trans;[exact preserved|eapply Exit.widen;exact pr]]|
   exact (mf_transA 1 1 _ _ _ budget mf ltac:(lia) ltac:(lia))].
Qed.
Lemma success input ic out prefix :
 cl=prefix++I.ibctx_cellsA input ic out (wz 0) -> cells_size prefix=144%nat -> I.ibout_rngA out ->
 -2^31<=wb<2^31 -> 0<=n<2^64 -> -2^31<=fl<2^31 -> -2^31<=decode<2^31 -> -2^31<=endrc<2^31 ->
 let l1:=Format.Lines.ib_wb_line wb n fl decode endrc in
 let l2:=Format.Lines.ib_outn_line (Model.ibo_total out) (Model.ibo_calls out) (Model.ibo_stopped out) (Model.ibo_h out) in
 Impl.implMDA R (bindD (note l1) (fun _=>bindD (note l2) (fun _=>retD (if decode=?1 then 0 else 1))) d) s result
 (MS (regs (wz endrc) (wz cb) (wz decode)) fr (ret 0x3dd8) fc None m (seg_rom psegsAUS)).
Proof.
 intros shape pref outputs wr cap bit dr er;cbv zeta;unfold bindD at 1;eapply Laws.implMDA_bind.
 { eapply Report.result with (sv:=sv) (cl:=cl) (c:=c);first [exact ctx|exact top|exact block|exact size|exact slot|exact valid|exact frm|exact wr|exact cap|exact bit|exact dr|exact er|lia]. }
 intros [[] dx] sx Rx ms (zone & same & di & mf & u & v & k & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & h & i & j & l & frx & fcx & mx & -> & fx & slotx & pr).
 cbn [snd] in same;subst dx. rewrite ret_pc_even by (vm_compute;intuition congruence).
 pose proof slotx as (_ & _ & _ & _ & fields & _). rewrite shape in fields.
 apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _ _ _)) in fields as [_ cbdata]. rewrite pref in cbdata.
 replace (st+Z.of_nat 144) with cb in cbdata by lia.
 unfold bindD at 1;eapply Laws.implMDA_bind.
 { eapply Report.counts with (sv:=sv) (cl:=cl) (c:=_) (input:=input) (ic:=ic);
   first [exact ctx|exact top|exact block|exact size|exact slotx|exact di|exact fx|exact outputs|exact cbdata|
     solve [cbn [snd];pose proof (mf_out_bytesA _ _ _ mf);lia]]. }
 intros [[] dy] sy Ry ms (zone' & eqn & di' & mf' & u' & v' & k' & b0' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & h' & i' & j' & l' & fry & fcy & my & -> & fy & sloty & pry).
 cbn [snd] in eqn;subst dy. rewrite ret_pc_even by (vm_compute;intuition congruence).
 apply Laws.implMDA_ret. eapply Calls.finish;[exact dr|].
 eapply Exit.exit with (cl:=cl) (ticks:=3);first [exact ctx|exact top|exact block|exact len|exact size|exact sloty|exact fy|lia|idtac].
 - eapply Zone.fpk_trans;[exact footprint|eapply Zone.fpk_trans;eassumption].
 - eapply Pres.presFA_trans;[exact preserved|]. eapply Pres.presFA_trans;[eapply Exit.widen;exact pr|eapply Exit.widen;exact pry].
 - exact (mf_transA 2 1 _ _ _ (mf_transA 1 1 _ _ _ budget mf ltac:(lia) ltac:(lia)) mf' ltac:(lia) ltac:(lia)).
 - destruct (decode=?1);lia.
Qed.
End Finish.
