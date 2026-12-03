(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzOpenSAU GzCallInstSAU GzCallInstFkSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeStartAU CharCalleePreAU.
Import ListNotations.
Open Scope Z_scope.
Section Caller.
Context {rc:runConstT}.
Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation post:=(@GzOpenSAU.cpostA rc heap (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA
   GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA
   GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
Definition private_address FK q a := q<=a<2^47 \/ ABase.in_fake FK a.
Definition protected FK q a := private_address FK q a \/ exists x,private_address FK q x /\ a=shadow_of x.
Lemma preserved resv D T inner L R R' m st d LB bs FK ra sp tp fc lo B X st' d' m' bs' fc' :
  write_prekit44 AI resv D T L R m st d LB bs FK ra sp tp fc lo B ->
  post inner sp tp L R LB bs FK X lo m st' d' m' bs' fc' B R' ->
  (forall a, X a -> exists k,In k (LB++bs) /\ ab3_addr k<=a<ab3_addr k+ab3_size k) ->
  0<D -> DrvAgree.magree psegsAUS (protected FK (bv_unsigned sp)) m m'.
Proof.
  intros [(HE & _ & _ & _ & _ & SYS & _ & _ & LOW & _)
          (TP & _)] [(_ & _ & _ & _ & _ & _ & AP & _) _] OWN DEP. subst tp.
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ SYS) as (_ & _ & FLOOR).
  change (ATOP+4096<=lo) in LOW. change (lo<=bv_unsigned sp-D) in FLOOR. pose proof (@RunDraw.atop_range rc) as ATR.
  set (bs0:=GzCallAU.gz_blocksA LB bs FK) in *.
  assert (HEAP_IN:forall k,In k (LB++bs) -> In (GzCallAU.to_ablockS k) bs0).
  { intros k I. unfold bs0,GzCallAU.gz_blocksA. apply in_or_app;left;now apply in_map. }
  assert (FK_IN:forall b,In b FK -> In b bs0).
  { intros b I. unfold bs0,GzCallAU.gz_blocksA. apply in_or_app;right;exact I. }
  assert (BOUND:forall a, private_address FK (bv_unsigned sp) a -> 0<=a<2^47).
  { intros a [AB|(c & b & n & I & H)];[lia|].
    destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HE (FK_IN _ I)) as (LB0 & _ & HI).
    change (ABase.AIMG_HI<=b) in LB0. change (b+n<=ATOP) in HI. unfold ABase.AIMG_HI in LB0;lia. }
  intros a RANGE [LOCAL|(x & AT & ->)].
  - apply (AP a RANGE).
    + destruct LOCAL as [S|(c & b & n & I & IN)].
      * left;exact S.
      * right;right;left. exists (ABase.mkABlock (ABase.ABFake c) b n);split;[now apply FK_IN|exact IN].
    + intros [TOUCH|SYS'].
      * destruct (OWN _ TOUCH) as (k & I & K). destruct LOCAL as [S|(c & b & n & IF & INS)].
        -- destruct (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ _ HE (HEAP_IN _ I)) as (_ & _ & TOP).
           change (ab3_addr k+ab3_size k<=ATOP) in TOP;lia.
        -- eapply (GzCallInstFkSAU.gzc_aheap_fk_apartA AI L R _ LB bs FK m k a HE I K).
           exists (ABase.mkABlock (ABase.ABFake c) b n);auto.
      * destruct LOCAL as [S|(c & b & n & I & INS)].
        -- pose proof (GzCallInstSAU.gzc_xsys_belowA a SYS');lia.
        -- exact (GzCallInstSAU.gzc_aheap_off_xsysA AI _ _ _ _ _ _ a HE (FK_IN _ I) INS SYS').
  - pose proof (BOUND _ AT) as BX. apply (AP (shadow_of x) RANGE).
    + right;right;right;exists x. split;[|unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB;lia].
      destruct AT as [S|(c & b & n & I & H)].
      * left;lia.
      * right;right. exists c,b,n;split;[now apply FK_IN|exact H].
    + intros [TOUCH|SYS'].
      * destruct (OWN _ TOUCH) as (k & I & K). exact (GzCallInstSAU.gzc_aheap_off_shadowA AI L R _ bs0 m k x HE (HEAP_IN _ I) BX K).
      * pose proof (GzCallInstSAU.gzc_xsys_imgA _ SYS') as (XS & XE).
        unfold shadow_of,SHB,ABase.AIMG_HI in XE. rewrite Z.shiftr_div_pow2 in XE by lia. Z.div_mod_to_equations;lia.
Qed.

Lemma local_bytes top fake FK a :
  let q:=CharNativeStartAU.local_sp top fake in let base:=CharNativeStartAU.local_base top fake in
  base<=a<base+64 -> a<2^47 -> private_address (CharCalleePreAU.nested_fake fake FK) q a.
Proof.
  unfold CharNativeStartAU.local_sp,CharNativeStartAU.local_base,CharCalleePreAU.nested_fake,private_address.
  destruct (fake=?0);intros IN U;[left;lia|right;exists 0,fake,64;split;[left;reflexivity|exact IN]].
Qed.
Lemma shadow_bytes top fake FK a :
  let q:=CharNativeStartAU.local_sp top fake in let base:=CharNativeStartAU.local_base top fake in
  base mod 8=0 -> base+64<=2^47 -> shadow_of base<=a<shadow_of base+8 ->
  protected (CharCalleePreAU.nested_fake fake FK) q a.
Proof.
  intros q base AL HI IN. right;exists (8*(a-SHB)).
  unfold shadow_of in IN. rewrite Z.shiftr_div_pow2 in IN by lia. split.
  - apply local_bytes;fold base; Z.div_mod_to_equations;lia.
  - unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia.
Qed.
End Caller.
