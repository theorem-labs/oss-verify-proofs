(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzReadFuel GzErrorS StrError ZHooksS GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA ArmStmtSA SASpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsOneCallA GzipGetsOneFrameA.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAS.d_sc_io.
#[local] Abbreviation lr := LibRepFullA.librepFullA.
#[local] Abbreviation hp := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
Section Site.
Context {rc:runConstT} (resv:list (Z*Z)).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsOneValueA.
Lemma model g d s : GzipGetsOneCallA.accepted g -> SA_A43_proof.mGG43 resv 1 g d s=retD (Some [0],g) d s.
Proof. apply GzipGetsOneValueA.model. Qed.

Definition present F FB R d s m sv idx n g p := exists c,
  SA_A43_proof.st43c lr hp AI F FB R d s m c sv /\ SA_A43_proof.gzslot43 d c idx g p /\ DslState.h_n (DslBytes.nthN idx (d_h d) DslState.h_empty)=n.
Definition line m (out:option (list Z)) := out=Some [0] /\ rw_cells psegsAS m io [C1 (Z_to_bv 8 0)].

 
Theorem service F FB R d0 d s m c sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 fr fc :
  SA_A43_proof.ctx43 resv F FB sv -> SA_A43_proof.st43c lr hp AI F FB R d s m c sv -> SA_A43_proof.room43 d0 0 d -> frm0 fc ->
  SA_A43_proof.hslot43 d c idx e p -> DslState.h_p e=Some (ZO_gz g) -> GzipGetsOneCallA.accepted g ->
  implMDA R (SA_A43_proof.mGG43 resv 1 g d) s
    (fun r sx Rx ms=>SA_A43_proof.gg_post43 AI present line F FB R d0 m sv idx (DslState.h_n e) p 1 s9 s10 s11 (fst r) (snd r) sx Rx ms)
    (MS (arm_regsSA F FB (wz 2) (wz SA_A43_walk.SA43_RET_GETS) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) (wz io) (wz 1)
      a3 a4 a5 a6 a7 (wz p) (wz (FB+208)) (wz 1) s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f_gzgets) fc None m (seg_rom psegsAS)).
Proof.
  intros (ok & top & fb & len & _) (fp & mc & (lo & mid & frame) & fake) room frm slot payload accepted.
  unfold implMDA. rewrite (model g d s accepted). cbn [retD mret]. apply ITreeAU2.implF_ret_ok.
  unfold arm_regsSA. eapply evtF_mono.
  - eapply GzipGetsOneCallA.native with (idx:=idx)(e:=e)(g:=g)(c:=c)(d:=d)(s:=s)(sv:=sv);first [assumption|now exists lo,mid|exact (proj2 (proj2 (proj2 room)))].
  - intros ms (mx & -> & zero & writes & valid & stack & wm).
    destruct (GzipGetsOneFrameA.keep F FB R d s m mx c lo mid sv ok top fb len fp mc frame fake zero writes wm valid stack)
      as (mc' & frame' & fake' & pres).
    unfold SA_A43_proof.gg_post43. split;[apply AFpZone.fpk_refl|]. exists io,0,fc,mx. split.
    + unfold SA_A43_proof.ret43,arm_regsSA. repeat eexists.
    + split;[exact frm|]. split;[exact pres|]. split;[lia|]. split;[exact room|]. split.
      * pose proof slot as (positive & index & selected & _ & pointer).
        exists c. split;[exact (conj fp (conj mc' (conj (ex_intro _ lo (ex_intro _ mid frame')) fake')))|].
        split.
        -- split;[exact positive|]. split;[exact index|]. split;[now rewrite selected|exact pointer].
        -- now rewrite selected.
      * split;[exact (conj eq_refl zero)|reflexivity].
Qed.
End Site.
