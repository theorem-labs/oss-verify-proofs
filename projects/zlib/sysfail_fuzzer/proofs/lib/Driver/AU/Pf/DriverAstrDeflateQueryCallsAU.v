(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflatePending_siteOSAU deflatePending_siteOSAU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateQueryCallsAU DriverAstrRepAU GzipPrintfPreservationAU.
Import ListNotations.
Local Open Scope Z_scope.

Theorem pending {rc:runConstT} :
  deflatePending_siteOSAU.deflatePending_siteOSAU_stmt DriverAstrRepAU.rep LibRepA.hpA AInstanceFSAU.AI_SA.
Proof.
  intros F FB R d s m c frame slot z ds n pp pb jp jb
    x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 fr fc
    site top fp strong member aligned apart caller size small held p_lo p_hi b_lo b_hi
    p_mod b_mod separate pending_cell bits_cell shadow_p shadow_b shadow_frame even round.
  apply DriverAstrRepAU.cells in strong. destruct strong as [ordinary string].
  assert (disjoint : disjoint_from [(pp,pp+4);(pb,pb+4);(ac_lo F,ac_s1 F)] AddrAUS.d_sc_astr 40001).
  { destruct ordinary as (arena & lib & err & vm & rel & wf & chain & scratch & heap & _).
    destruct (deflatePending_siteOSAU_proof.fb_factsSAU AInstanceFSAU.AI_SA F R _ arena lib m FB
      heap site member apart) as (above_fake & _ & above_image & _).
    pose proof site as (_ & floor & _). pose proof (@ATOP_lo rc).
    assert (GzipPrintfPreservationAU.end_address <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (GzipPrintfPreservationAU.end_address <= ATOP_MIN) by (apply Z.leb_le; vm_compute; reflexivity).
    cbn [disjoint_from fst snd]. fold GzipPrintfPreservationAU.end_address.
    unfold SAU_DS_LOC, ATOP_MIN in *. repeat split; try exact I; left; lia. }
  eapply ExecF.evtF_mono.
  { eapply (DeflateQueryCallsAU.pending F FB R d s m c frame slot z ds n pp pb jp jb); eassumption. }
  intros ms post. unfold deflatePending_siteOSAU.dpd_postSAU in *.
  destruct (DeflateApi2.deflatePending14_m ds) as [[status count] bits].
  destruct post as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' &
    returned & round' & status_range & count_range & bits_range & inv & pending' & bits' & kept & writes & mono & caller').
  exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fc',m'.
  assert (strong' : MemInvAc DriverAstrRepAU.rep LibRepA.hpA AInstanceFSAU.AI_SA F R d s m' c).
  { apply DriverAstrRepAU.cells. split; [exact inv|].
    eapply GzipPrintfPreservationAU.outside_writes; eassumption. }
  repeat first [assumption | split].
Qed.
