(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PendingPrefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA PendingFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingVictimA PendingStateA PendingModelA PendingLawsA PendingKillA ArmKeepKitSAU KillKitSA
    A_hinsPfA RuntimeInsertionA DriverGzipSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenInsertAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU ArmStmtSAUx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.
Local Open Scope Z_scope.

Section Pending.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  Variable kit : mem -> Prop.
  Variable close_depth : Z.
  Variable resv : list (Z*Z).
  #[local] Abbreviation HR := LibRepFullA.librepFullAH.
  #[local] Abbreviation site := (RuntimeInsertionA.kill_at kit (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv)
                 (ZArmsModelSA.ZKGA resv) hpA AI close_depth resv).

  Variable fixed : forall HA F d i victim, site (HR HA) victim F i d.

  Lemma preserve hp F RNG RNG' s sx m mx c i victim d dx LA LBL HA opened p n nb NL :
    MemInvKcA (LibRepFullA.librepFullAH HA) hp AI (pushlbA F NL) RNG i victim d s m c LA LBL ->
    MemInvAc (LibRepFullA.librepFullAH HA) hp AI (pushlbA F NL) RNG' dx sx mx c ->
    kill_frame_gz (hclr i d) dx -> presFA AI (pushlbA F NL) (fun _=>False) m mx ->
    lbl_relA nb NL -> Permutation.Permutation (map fst nb) (GzStateS.gz_blks opened) ->
    (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x<>b) ->
    GzipOpenInsertAU.slot opened n p m (bmapA nb NL) HA LA ->
    GzipOpenInsertAU.words d (set_nthN i (pws c) victim) p ->
    ZtInvGzU.gz_mode_n opened n ->
    MemInvAc (GzipOpenInsertAU.view opened n p nb) hp AI F RNG' (PendingPrefix.addnb nb dx) sx mx c.
  Proof.
    intros (_ & _ & _ & _ & _ & _ & heap & _ & _) (la & lbl & er & V & rel & wf & chain & scratch & heap' & lib & rest)
      frame keep relation perm fresh rep distinct mode.
    assert (data : GzipOpenInsertAU.slot opened n p mx (bmapA nb NL) HA la).
    { eapply GzipOpenInsertAU.keep;[exact rep|].
      intros a range loc;destruct loc as [used|(x & used & ->)];apply LibRepAP.fp_blksA_in in used;destruct used as (k & member & cell).
      - apply keep;[exact range|]. right;left;exists k;split;[apply in_or_app;now right|exact cell].
      - assert (present : In k (ac_lb (pushlbA F NL))) by (apply in_or_app;now right).
        destruct k as [[id addr] size]. change (addr<=x<addr+size) in cell.
        destruct (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ id addr size x heap
          (A_minvA.In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_introl present))) heap'
          (A_minvA.In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_introl present))) cell) as [eq writable].
        split;[exact eq|intros;exact writable]. }
    assert (P : GzipOpenInsertAU.view opened n p nb mx (PendingPrefix.addnb nb dx) (pws c) la (NL++lbl)).
    { exists NL,lbl,(d_blocks dx),HA. split;[reflexivity|]. split;[exact relation|]. split;[reflexivity|]. split.
      { replace (sd_blocks (PendingPrefix.addnb nb dx) (d_blocks dx)) with dx by (destruct dx;reflexivity). exact lib. }
      split;[exact perm|]. split;[intros b x Hb Hx;exact (fresh b x Hb (kg_sub _ _ frame x Hx))|].
      split;[exact data|]. split;[|exact mode]. pose proof (f_equal d_h (kg_eq _ _ frame)) as h.
      change (d_h dx=set_nthN i (d_h d) h_empty) in h.
      intros j small live. change (h_p (nth j (d_h dx) h_empty)<>None) in live. rewrite h,set_nthN_set_nth in live.
      destruct (Nat.eq_dec j (N.to_nat i)) as [->|ne];[exfalso;apply live,PendingLawsA.cleared_slot|].
      rewrite nth_set_nth_other in live by exact ne. specialize (distinct _ small live). rewrite set_nthN_set_nth,nth_set_nth_other in distinct by exact ne;exact distinct. }
    exists la,(NL++lbl),er. split;[exact V|]. split;[now apply KillKitSA.vm_rel_sd_blocksA|]. split;[now apply KillKitSA.vm_wf_sd_blocksA|].
    split;[exact chain|]. split;[exact scratch|]. split;[eapply (AMalloc_iface.AI_perm AI);[apply Permutation.Permutation_sym,lba_pushlb_permA|exact heap']|].
    split;[exact P|exact rest].
  Qed.

  Lemma kill opened pv n nb F d i victim : site (GzipOpenInsertAU.view opened n pv nb) victim F i d.
  Proof.
    unfold RuntimeInsertionA.kill_at.
    destruct (h_p (nthN i (d_h d) h_empty)) as [[bs|bs|z ds|z iz|g|f]|] eqn:E; try exact I.
    3: intro reserved; unfold DriverGzipSiteA.kill.
    all: try unfold kill_stmtSAU.kill_stmtPSAU; intros until LBL; intros CTX FP MK INV; intros.
    all: pose proof MK as (_ & _ & _ & _ & _ & _ & _ & (NL & L0 & bl & HA & -> & G & B & lr & pm & fresh & rep & words & zok) & _).
    all: set (dc := sd_blocks d bl) in *.
    all: pose proof (minvKc_pushA hpA AI _ (HR HA) F RNG i victim d bl s m c LA NL L0 MK lr) as entry.
    all: fold dc in entry.
    all: pose proof (fixed HA (pushlbA F NL) dc i victim) as run.
    all: unfold RuntimeInsertionA.kill_at in run; change (d_h dc) with (d_h d) in run; rewrite E in run.
    all: pose proof (actx_site_pushlbA F NL CTX) as cctx; pose proof (fpA_pushlbA F NL RNG FP) as ffp.
    all: pose proof (PendingStateA.remove nb d bl B INV) as inv0; fold dc in inv0.
    all: pose proof (PendingVictimA.slot_fresh m dc _ LA L0 HA i _ nb lr E fresh) as disjoint.
    all: assert (lift : PendingPrefix.addnb nb (hclr i dc) = hclr i d) by
       (rewrite <- PendingPrefix.hclr_addnb; unfold dc; now rewrite (PendingStateA.restore nb d bl B)).
    all: rewrite <- lift at 1.
    all: first [apply (PendingModelA.deflate resv nb _ _ _ _ _ _ _ disjoint)
               |apply (PendingModelA.inflate resv nb _ _ _ _ _ _ _ disjoint)
               |apply (PendingModelA.gzip resv nb _ _ _ _ _ _ (proj2 (PendingVictimA.slot_gzip m dc _ LA L0 HA i _ lr inv0 E))
                                disjoint (PendingStateA.bounds nb d bl i B INV))].
    all: eapply ImplAKit.implMDA_mono.
    all: try solve [first [eapply run|eapply (run reserved)]; eassumption].
    all: cbv beta; intros [[] dk] s' rng' ms' [fpk ret]; split; [exact fpk|].
    all: unfold kill_stmtSAU.kill_postPSAU in ret |- *; repeat lazymatch type of ret with ex _ => let w := fresh in destruct ret as [w ret]; exists w end.
    all: destruct ret as (pc & fc' & minv & pres & ar & stk & inv' & frame & writable); split; [exact pc|]; split; [exact fc'|].
    all: assert (gzframe : kill_frame_gz (hclr i dc) dk) by first [exact frame|now apply A_hinsPfA.kill_frame_gz_ofA].
    all: split; [eapply (preserve hpA F RNG rng' s s' m _ c i victim dc dk LA L0 HA opened pv n nb NL);
                 first [exact entry|exact minv|exact gzframe|exact pres|exact G|exact pm|exact fresh|exact rep|exact words|exact zok]|].
    all: split; [intros a Ha HC; apply pres; [exact Ha|exact (aclient_pushlbA AI F NL _ a HC)]|].
    all: split; [exact ar|]; split; [exact stk|]; split; [exact (PendingStateA.reattach nb d dk bl i B INV inv' gzframe fresh)|].
    all: split; [rewrite <- lift; first [now apply PendingPrefix.kill_frame_addnb|now apply PendingPrefix.kill_frame_gz_addnb]|].
    all: intros a Ha (b & Hb & cell); apply writable; [exact Ha|]; exists b; split; [|exact cell].
    all: apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; now left|now right].
  Qed.
End Pending.
