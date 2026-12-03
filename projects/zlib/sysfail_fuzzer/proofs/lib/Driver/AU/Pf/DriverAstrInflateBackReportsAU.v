(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackNoteAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU InflateBackCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackNoteAU InflateBackFormatsA.
Import ListNotations.
Local Open Scope Z_scope.
Module Model := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Calls := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallsA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
Module B := DriverAstrInflateBackFrameAU.
Module Note := DriverAstrInflateBackNoteAU.
Module Format := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackFormatsA.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.
Module Impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Section Reports.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word) (cl:list cell).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (size:cells_size cl=192%nat).
Variables (ra t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Variables (wb n fl decode endrc:Z) (ctxreg global:word).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation st := (fb+544).
Local Abbreviation cb := (fb+688).
Local Abbreviation bits := (wz wb).
Local Abbreviation flag := (wz fl).
Local Abbreviation ret off := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)).
Local Abbreviation regs ret0 r10 r25 r26 :=
  (mkR ret0 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 r10 a1 a2 a3 a4 a5 a6 a7 (wz fb) x19 x20
   bits flag (wz st) (wz n) r25 r26 (wz (V_A F)) t3 t4 t5 t6).
Local Abbreviation post off r25 r26 :=
  (Note.post F fb sv cl 0 (ret off) x8 x9 (wz fb) x19 x20 bits flag (wz st) (wz n) r25 r26 (wz (V_A F))).
Variables (R:footprint) (d:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (s:PStateA) (m:mem) (c:vmc).
Hypotheses (slot:B.frame F fb R d s m c sv cl 0) (valid:dinv d) (room:d_out_bytes d+239<2^63) (frm:frm0 fc).
Local Abbreviation emits line off r25 r26 :=
 (Impl.implMDA R (DslZlibDS.znote psa_so set_so_psa line d) s (post off r25 r26 R d m c line)).
Lemma failed : -2^31<=wb<2^31 -> -2^31<=endrc<2^31 -> endrc<>0 ->
 emits (Format.Lines.ib_init_line wb endrc) 0x1470 ctxreg global
    (MS (regs ra (wz endrc) ctxreg global) fr (ret 0x1450) fc None m (seg_rom psegsAUS)).
Proof.
 intros wb_range err nz. pose proof slot as (( _ & _ & image & _) & _).
 destruct (Format.init wb endrc a4 a5 a6 a7 wb_range err) as (format & args & render & fp_calls & length & bytes).
 apply Walk.implMDA_prefix. eapply Calls.init_failed;first [exact image|exact err|exact nz|idtac]. apply evtF_done.
 eapply Note.call;first [exact ctx|exact top|exact block|exact slot|exact size|exact valid|exact format|exact args|exact render|
   exact fp_calls|exact length|exact bytes|exact room|exact frm].
Qed.
Lemma result : -2^31<=wb<2^31 -> 0<=n<2^64 -> -2^31<=fl<2^31 -> -2^31<=decode<2^31 -> -2^31<=endrc<2^31 ->
 emits (Format.Lines.ib_wb_line wb n fl decode endrc) 0x3dfc (wz cb) (wz decode)
    (MS (regs ra (wz endrc) (wz cb) (wz decode)) fr (ret 0x3dd8) fc None m (seg_rom psegsAUS)).
Proof.
 intros wr cap bit dr er. pose proof slot as (( _ & _ & image & _) & _).
 destruct (Format.result wb n fl decode endrc a7 wr cap bit dr er) as (format & args & render & fp_calls & length & bytes).
 apply Walk.implMDA_prefix. eapply Calls.result_note;first [exact image|idtac]. apply evtF_done.
 eapply Note.call;first [exact ctx|exact top|exact block|exact slot|exact size|exact valid|exact format|exact args|exact render|
   exact fp_calls|exact length|exact bytes|exact room|exact frm].
Qed.
Lemma counts input ic out :
 I.ibout_rngA out -> rw_cells psegsAUS m cb (I.ibctx_cellsA input ic out (wz 0)) ->
 let total:=Model.ibo_total out in let num:=Model.ibo_calls out in let stop:=Model.ibo_stopped out in let hash:=Model.ibo_h out in
 emits (Format.Lines.ib_outn_line total num stop hash) 0x3e1c (wz cb) (wz decode)
    (MS (regs ra a0 (wz cb) (wz decode)) fr (ret 0x3dfc) fc None m (seg_rom psegsAUS)).
Proof.
 intros (total & calls & stop & hash) cbdata. cbv zeta.
 pose proof slot as (fp & inv & _). pose proof fp as (_ & _ & image & _).
 assert (mi:mem_inv psegsAUS m).
 { destruct inv as (la & lbl & er & inv). unfold M.MemInvAo in inv. repeat match type of inv with _ /\ _ => destruct inv as [? inv] end;assumption. }
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block) as (_ & low & _ & high).
 destruct (L.arm_slot_rngA LR HP AI F fb R d s m c 688 48 86 6 ltac:(vm_compute;intuition congruence) fp inv) as (rngctx & _).
 unfold I.ibctx_cellsA in cbdata. apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _
    [C8 (wz input);C4 (wz (zlength (snd ic)));C4 (wz (if fst ic then 1 else 0))] _)) in cbdata as [_ fields].
 assert (read:rw_cells psegsAUS m (cb+16)
   [C8 (wz (Model.ibo_total out));C8 (wz (Model.ibo_calls out));C4 (wz (Model.ibo_stopped out));
    CB 4 (repeat (Z_to_bv 8 0) 4);C8 (wz (Model.ibo_h out))]).
 { eapply Stdio_pure.rw_cells_recast;[exact fields|repeat split;reflexivity|reflexivity|reflexivity]. }
 destruct (Format.counts (Model.ibo_total out) (Model.ibo_calls out) (Model.ibo_stopped out) (Model.ibo_h out) a6 a7 ltac:(change (0<=Model.ibo_total out<=294912) in total;lia) ltac:(lia) ltac:(lia) hash)
     as (format & args & render & fp_calls & length & bytes).
 apply Walk.implMDA_prefix. eapply Calls.count_note with (stopped:=Model.ibo_stopped out) (padding:=repeat (Z_to_bv 8 0) 4);first [exact image|exact mi|exact read|exact rngctx|lia|idtac]. apply evtF_done.
 eapply Note.call;first [exact ctx|exact top|exact block|exact slot|exact size|exact valid|exact format|exact args|exact render|
   exact fp_calls|exact length|exact bytes|exact room|exact frm].
Qed.
End Reports.
