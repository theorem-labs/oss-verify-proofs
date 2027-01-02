(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriteOperationA DriverAstrSerializationFrameAU GzipPrintfPreservationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt stage_siteSA_io_proof GzRepsCAU LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU HgetCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteCallAU PublicWriteBindingAU GzipErrorResultAU SAU_A44_proof SAU_A44_write_defs SAU_A44_write_pre SAU_A53_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA GzRhinvCAU LibRepA LibLawsStateA LibRepAP PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section Operation.
  Context {rc : runConstT}.
  Local Notation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
  Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  Local Notation gd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA.
  Local Notation gi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA.
  Local Notation gr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA.
  Local Ltac dsl := rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_aci;apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.covb_ok;vm_compute;reflexivity.
  Lemma stage : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.stage_siteSA_io_stmt LR hp AI.
  Proof.
    intros F R d s m c LA LBL er sp junk FR fc x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      site fp inv di prog io low high align.
    apply DriverAstrSerializationFrameAU.opened in inv as [old buffer].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - exact (WriteOperationA.stage F R d s m c LA LBL er sp junk FR fc x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
             site fp old di prog io low high align).
    - intros [bs dx] sx Rx ms post. unfold stage_siteSA_stmt.stageA_post in *. cbv beta iota zeta in post |- *.
      repeat lazymatch type of post with ex _ => let w:=fresh in destruct post as [w post];exists w end.
      destruct post as (regs & same & grow & opened & tail).
      pose proof tail as (_ & _ & _ & _ & _ & _ & _ & _ & writes & mono & _).
      split;[exact regs|]. split;[exact same|]. split;[exact grow|]. split;[|exact tail].
      apply DriverAstrSerializationFrameAU.opened. split;[exact opened|].
      eapply GzipPrintfPreservationAU.outside_writes;[exact writes|exact mono| |exact buffer].
      assert (vm: AddrAUS.img_hi<=V_A F) by (unfold actx_siteA in site;tauto).
      pose proof site as (_ & floor & depth & _). pose proof (@ATOP_lo rc) as atop.
      assert (image:GzipPrintfPreservationAU.end_address<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
      assert (floor_bound:GzipPrintfPreservationAU.end_address<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
      cbn [stage_siteSA_stmt.stageWA disjoint_from fst snd]. fold GzipPrintfPreservationAU.end_address.
      repeat split;first [exact I|left;lia|right;lia|left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity].
  Qed.
  Lemma blocks : SAU_A44_write_defs.write_blocks44 LR.
  Proof. intros m d ps LA LBL [rep _]. exact (WriteOperationA.blocks m d ps LA LBL rep). Qed.
  Lemma slot : SAU_A53_slot.slot_rep53_law LR gr gd gi.
  Proof. intros m d ps LA LBL idx g [rep _]. exact (WriteOperationA.slot m d ps LA LBL idx g rep). Qed.
End Operation.
