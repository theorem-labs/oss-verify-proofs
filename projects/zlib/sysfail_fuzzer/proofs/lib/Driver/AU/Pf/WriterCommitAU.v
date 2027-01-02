(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzDpostSeqAU GzLeafStateAU GzWriteSAU GzLeafKeepAU GzRepsCAU GzRepsCKeepAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AInstLawsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import WriterBufferModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterBufferInputAU WriterAppendHandleAU WriterDirectAU.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Local Notation ablk3 := (AsanCtrl.aptr*Z*Z)%type.
Local Notation mem := (word -> option byte).

Lemma stack_up m m' lo hi :
  stk psegsAUS m lo hi -> wmono psegsAUS m m' -> AddrAUS.img_hi <= lo -> stk psegsAUS m' lo hi.
Proof.
  intros (L & H & S) WM IL. split;[exact L|]. split;[exact H|]. intros x XI.
  destruct (S x XI) as (W & _). specialize (WM _ W). split;[exact WM|].
  rewrite DAUSImg.ref_wview_overlay in WM by (unfold wa; rewrite unsigned_lit by lia;lia).
  unfold mrd. destruct (m' (wa x)); [eauto|contradiction].
Qed.

Definition windows p a h k lo hi : list (Z*Z) :=
  [(p+136,p+144); (a+h,a+h+k); (lo,hi); (p+144,p+148); (p+16,p+24)].

Lemma shadow_unchanged (m m':mem) p a h k len lo hi top :
  0<=h -> h+k<=len -> amem_rng a len -> amem_rng p 248 ->
  HIGHMEM_LO <= lo -> top < 2^47 -> munch (windows p a h k lo hi) m m' ->
  forall x, 0<=x<=top -> m' (wa (shadow_of x)) = m (wa (shadow_of x)).
Proof.
  intros HH HK A P HLO HT MU x X. apply MU.
  
  assert (XR:0<=x<2^47) by lia.
  pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 x XR) as R.
  assert (0<=SHB /\ HIGHMEM_LO <= 2^64) by (vm_compute;intuition discriminate).
  unfold wa;rewrite unsigned_lit by lia. cbn [outside windows]. unfold amem_rng in *;intuition lia.
Qed.

Lemma unchanged (m m':mem) p a h k lo hi top :
  top<=lo -> top<=2^64 -> munch (windows p a h k lo hi) m m' ->
  forall x, 0<=x<top -> ~ (p+16<=x<p+24) -> ~ (p+136<=x<p+148) ->
    ~ (a+h<=x<a+h+k) -> m' (wa x)=m (wa x).
Proof.
  intros H H0 MU x X A B C. apply MU. unfold wa;rewrite unsigned_lit by lia.
  cbn [outside windows]. intuition lia.
Qed.

Lemma listed (LB LBL:list ablk3) FK obj : In obj LBL ->
  In (GzCallAU.to_ablockS obj) (GzCallAU.gz_blocksA LB LBL FK).
Proof. intros H. apply in_or_app;left. apply in_map. apply in_or_app;right;assumption. Qed.

Section Commit.
  Context {rc:runConstT}.
  Local Notation handle := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  Local Notation mapof d bs := (bmapA (DState.d_blocks d) bs).
  Local Notation AI := (@AInstanceFSAU.AI_SA rc).
  Lemma effects m d LB LBL FK p g n b s obj a h k lo hi sp :
    handle m d LBL p g -> WriterBufferInputAU.input_cells m (mapof d LBL) p g n b s obj ->
    a=ab3_addr obj -> h=gzw_haveA g -> k=gzw_copyA g n -> hi<=sp ->
    GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) lo sp
      (gzfpA (mapof d LBL) p g) (windows p a h k lo hi).
  Proof.
    intros HD (INP & M & NE & S & SEP & H & FIT & _) -> -> -> SP.
    destruct (WriterDirectAU.gwdA_self_blk GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA 0 0 0 0 0 0 0 0 ltac:(vm_compute;reflexivity) m d LB LBL FK p g
              (WriterDirectAU.gwdA_wc _ _ m d LBL p g HD)) as (self & LS & P & PS).
    pose proof HD as (_ & _ & _ & _ & (_ & MAP & _)).
    assert (IB:In b (gz_blks g)).
    { unfold gz_blks; rewrite INP. cbn. auto. }
    destruct (MAP b IB) as (oo & E & IN). rewrite M in E;injection E as <-.
    assert (FX:forall i j, p<=i -> j<=p+248 ->
      ((exists k:ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK) /\ ab3_addr k<=i /\ j<=ab3_addr k+ab3_size k) /\
        (forall x,i<=x<j -> gzfpA (mapof d LBL) p g x))).
    { intros i j I J;split;[exists self;auto with zarith|intros x X;left;lia]. }
    unfold GzDpostSeqAU.gz_wfx_okA,windows. repeat apply Forall_cons; try apply Forall_nil;cbn [fst snd].
    - right;apply FX;lia.
    - right;split.
      + exists obj; split;[now apply listed|lia].
      + intros x XX;right;exists b,obj; intuition lia.
    - left;lia.
    - right;apply FX;lia.
    - right;apply FX;lia.
  Qed.

  Lemma commit (m m':mem) L R heap LB blocks FK d p g src n b s obj floor sc :
    let a:=ab3_addr obj in let k:=gzw_copyA g n in let h:=gzw_haveA g in
    handle m d blocks p g -> WriterBufferInputAU.input_cells m (mapof d blocks) p g n b s obj ->
    gz_size g<>0 -> 0<n -> n<=zlen src -> byte_list src -> gz_pos g+gz_skip g+gz_have g+n<=GZ_OFF_MAX ->
    AMalloc_iface.AHEAP AI L R heap (GzCallAU.gz_blocksA LB blocks FK) m ->
    (forall obj, In obj blocks -> 0<=ab3_addr obj /\ 0<=ab3_size obj /\ ab3_addr obj+ab3_size obj<=ATOP) ->
    0<=p -> p+248<=ATOP -> amem_rng p 248 -> ATOP <= floor -> HIGHMEM_LO <= floor ->
    munch (windows p a h k floor sc) m m' -> wmono psegsAUS m m' ->
    rw_cells psegsAUS m' (p+16) [c8 (gz_pos g+k)] ->
    rw_cells psegsAUS m' (p+136) [c8 (gz_ptr_val a (WriterAppendHandleAU.next g))] ->
    rw_cells psegsAUS m' (p+144) [c4 (gz_avail_in g+k)] ->
    rw_cells psegsAUS m' (a+h) [CB (Z.to_nat k) (zbytes (zfirst k src))] ->
    handle m' d blocks p (gzw_bstepA g src n).
  Proof.
    cbv zeta. intros HD CEL NZ N NS BY POS AH BOUND PLO PHI PM FL HFL MU WM P16 P136 P144 DST.
    pose proof CEL as (IG & M & NE & SIZE & AP & HH & FIT & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & AM)).
    pose proof HD as (_ & _ & _ & _ & (ND & MAP & INJ)).
    assert (IB: In b (gz_blks g)) by (unfold gz_blks;rewrite IG;cbn;auto).
    assert (IN:forall id ob, In id (gz_blks g) -> mapof d blocks id=Some ob -> In ob blocks).
    { intros id ob IID M0. destruct (MAP id IID) as (ob' & M' & I). congruence. }
    eapply (WriterAppendHandleAU.after_copy GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
      (GzLeafKeepAU.gz_defrep_frame_of_keepA _ GzRepsCKeepAU.gz_defrepCA_keepA)
      (GzLeafKeepAU.gz_infrep_frame_of_keepA _ GzRepsCKeepAU.gz_infrepCA_keepA) m m' d blocks p g ATOP b s obj src n);
      try solve [assumption|pose proof ATOP_hi;lia].
    - intros id ob O DI M0. assert (IID: In id (gz_blks g)) by (right;exact O).
      assert (DIFF:GzCallAU.to_ablockS ob <> GzCallAU.to_ablockS obj).
      { intros EQ. apply DI. eapply (INJ id b ob obj IID IB M0 M).
        unfold GzCallAU.to_ablockS in EQ. congruence. }
      pose proof (AInstLawsSAU.gap_at_AI_SA L R heap _ m obj (GzCallAU.to_ablockS ob) AH
        (listed LB blocks FK obj (IN b obj IB M)) (listed LB blocks FK ob (IN id ob IID M0)) DIFF) as GAP.
      change (ab3_addr obj+ab3_size obj < ab3_addr ob \/ ab3_addr ob+ab3_size ob<ab3_addr obj) in GAP. lia.
    - intros id ob IID M0. specialize (BOUND ob (IN id ob IID M0));lia.
    - eapply shadow_unchanged;try eassumption;pose proof ATOP_hi;lia.
    - eapply unchanged;try eassumption;pose proof ATOP_hi;lia.
  Qed.
End Commit.
