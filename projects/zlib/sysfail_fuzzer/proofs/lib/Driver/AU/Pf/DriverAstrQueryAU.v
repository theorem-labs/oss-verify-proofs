(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU ZtRepA LibRepFullA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP GzRhinvCAU QueryStackAU ArmGzLeafRetSA ArmGzLeafRetStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPreservationAU DriverAstrCallsAU DriverAstrRepAU DriverAstrOperationsAU
  CoreCallsAU GzReadOperationsAU HgetCallAU TellBodyAU EofBodyAU SAU_A52_cl SAU_A52_cl2 SAU_A54_cl SAU_A54_cl2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Open Scope Z_scope.
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Section Driver.
Context {rc:runConstT}.
Lemma handle : hget0_siteSAU.hget0_siteSAU_stmt LR HP AI.
Proof.
  intros F R d s m c kind sp x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
    site fp state prog choices stack top.
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) state) as [old buffer].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - apply (HgetCallAU.hget0_call F R d s m c kind sp x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc);assumption.
  - intros r sx Rx ms [ext post]. split; [exact ext|]. unfold hget0_siteSAU.hget0_postSAU in *.
    repeat lazymatch type of post with ex _ => let a:=fresh in destruct post as [a post];exists a end.
    destruct post as (eq & ps & ds & mem & range & obj & writes & mono & keep).
    split; [exact eq|]. split; [exact ps|]. split; [exact ds|]. split; [|exact (conj range (conj obj (conj writes (conj mono keep))))].
    apply DriverAstrRepAU.cells. split; [exact mem|].
    eapply GzipPrintfPreservationAU.outside_writes; [exact writes|exact mono| |exact buffer].
    assert (vm:AddrAUS.img_hi<=V_A F) by (unfold actx_siteA in site;tauto).
    pose proof site as (_ & lo & space & _). pose proof (@ATOP_lo rc) as atop.
    assert (end_img:AddrAUS.d_sc_astr+40001<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
    assert (end_low:AddrAUS.d_sc_astr+40001<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
    cbn [disjoint_from fst snd]. repeat split;try exact I;left;lia.
Qed.

Lemma query : ArmGzLeafRetStmtSA.arm_gz_leaf_ret_stmtSA LR HP AI.
Proof.
  eapply ArmGzLeafRetSA.arm_gz_leaf_retSA with (gz_defrep:=GzRepsCAU.gz_defrepCA)
    (gz_infrep:=GzRepsCAU.gz_infrepCA) (gz_rhinv:=GzRhinvCAU.gz_rhinvCA).
  - intros m d ps LA LBL i g [obj _]. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.LR_GZ_REP_LAW_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA
      ZtRepA.tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA m d ps LA LBL i g obj).
  - apply QueryStackAU.arm_minv_stackSA; first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell].
Qed.

Lemma tell resv : DriverAstrOperationsAU.operation resv 52%N.
Proof.
  apply TellBodyAU.TellBodyAUx; [reflexivity|apply SAU_A52_cl.GQ52_closeSA;first [exact DriverAstrRepAU.kinds|exact handle]
    |apply SAU_A52_cl2.TELL52_closeSA; exact query|apply SAU_A52_cl.NT52_closeSA;exact DriverAstrCallsAU.literal].
Qed.
Lemma eof resv : DriverAstrOperationsAU.operation resv 54%N.
Proof.
  apply EofBodyAU.EofBodyAUx; [reflexivity|apply SAU_A54_cl.GQ54_closeSA;first [exact DriverAstrRepAU.kinds|exact handle]
    |apply SAU_A54_cl2.EOF54_closeSA;exact query|apply SAU_A54_cl.NT54_closeSA;exact DriverAstrCallsAU.literal].
Qed.
End Driver.
