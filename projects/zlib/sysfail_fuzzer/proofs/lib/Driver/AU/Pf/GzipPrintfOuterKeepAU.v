(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfFootprintAU GzipPrintfNestedAU.
Import ListNotations. Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Fk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module C := GzCallInstSAU.
Local Notation image := psegsAUS.
Local Notation map d lib := (bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (gzfpA (map d lib) p g).
Local Notation fake fb := (B.mkABlock (B.ABFake 0) fb 64).
Local Notation block k := (GzCallAU.to_ablockS k).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation hand := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation wz := (Z_to_bv 64).
Local Notation sh := shadow_of.
Section Keep.
Context {rc:runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (H.AHEAP AI).

Lemma footprint L R st d lb lib fk m p g a :
  hand m d lib p g -> heap L R st (blocks lb lib fk) m -> fp d lib p g a ->
  0<=a<ATOP /\ ~(B.al_fake L<=a<B.al_fake L+Fk.FAKESZ) /\ (forall y,0<=y<2^47 -> a<>sh y).
Proof.
  intros [[rep _] owns] allocated inside. destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
  destruct (GzipPrintfFootprintAU.gzv_md_fpblkA d lb lib fk p g a self owns inside) as (k & member & range).
  destruct k as [[id base] n]. change (In (B.mkABlock (B.ABHeap id) base n) (blocks lb lib fk)) in member.
  change (base<=a<base+n) in range.
  pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ allocated member) as bounds.
  change (0<=base /\ 0<=n /\ base+n<=ATOP) in bounds.
  pose proof (AInstanceFSAU.AHI_hb_fake _ _ _ _ _ _ _ _ allocated member) as apart.
  split;[lia|]. split;[unfold Fk.FAKESZ in *;lia|]. intros y hy eq.
  assert (X:=C.gzc_aheap_off_shadowA AI _ _ _ _ _ (id,base,n) y allocated member hy).
  change (~(base<=sh y<base+n)) in X;lia.
Qed.

Lemma listed lb lib fk fb : In (fake fb) (blocks lb lib (fk++[fake fb])).
Proof. unfold blocks;apply in_or_app;right;apply in_or_app;right;left;reflexivity. Qed.

Lemma transfer L lb lib fk fb q top tp X mm m3 :
  tp=wz C.gzc_RATPA -> 0<fb -> fb mod 8=0 -> B.ablk fb (fb+64) -> 0<=q<=top -> top<=2^47 -> ATOP<=q ->
  B.al_fake L<=fb -> fb+64<=B.al_fake L+Fk.FAKESZ ->
  (forall a,X a -> 0<=a<ATOP /\ ~(B.al_fake L<=a<B.al_fake L+Fk.FAKESZ) /\ forall y,0<=y<2^47 -> a<>sh y) ->
  C.gzc_apresA AI (blocks lb lib (fk++[fake fb])) q (fun a=>X a \/ GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA tp a) mm m3 ->
  forall a cs, rw_cells image mm a cs ->
    ((q<=a /\ a+Z.of_nat(cells_size cs)<=top) \/
     (fb<=a /\ a+Z.of_nat(cells_size cs)<=fb+64) \/
     (sh fb<=a /\ a+Z.of_nat(cells_size cs)<=sh fb+8)) ->
    rw_cells image m3 a cs.
Proof.
  intros thread fb0 align geo qbound top_hi stack arena_lo arena_hi safe kept a cs old somewhere.
  pose proof (B.ablk_lin _ _ geo) as (img & _ & _ & fb_hi).
  assert (fake_in:=listed lb lib fk fb).
  apply (DrvAgree.rw_cells_magree image (fun x=>a<=x<a+Z.of_nat(cells_size cs)) mm m3 a cs);[|exact old|intros;assumption].
  intros x xrange xcell. eapply kept;[exact xrange| |].
  - destruct somewhere as [[s1 s2]|[[f1 f2]|[h1 h2]]].
    + left;lia.
    + right;right;left;exists (fake fb);split;[exact fake_in|change (fb<=x<fb+64);lia].
    + right;right;right. exists (fb+8*(x-sh fb)). split.
      * right;right. exists 0,fb,64;split;[exact fake_in|lia].
      * rewrite GzipPrintfNestedAU.shadow_base. unfold sh;rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations;lia.
  - intros [touch|sys].
    + destruct (safe x touch) as [before [apart shadow]]. destruct somewhere as [[s1 s2]|[[f1 f2]|[h1 h2]]];try lia.
      apply (shadow (fb+8*(x-sh fb)) ltac:(lia)). unfold sh;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
    + rewrite thread in sys. pose proof (C.gzc_xsys_imgA x sys) as bounds. destruct somewhere as [[s1 s2]|[[f1 f2]|[h1 h2]]].
      * pose proof C.gzc_img_below;lia.
      * lia.
      * unfold sh,SHB in h1. rewrite Z.shiftr_div_pow2 in h1 by lia;unfold B.AIMG_HI in bounds;Z.div_mod_to_equations;lia.
Qed.
End Keep.
