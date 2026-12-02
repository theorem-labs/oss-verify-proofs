(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem RunConst Cells Step MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU
    GzDpostSeqAU GzEntryKitAU GzLeafStateAU GzLeafKeepAU GzRepsCAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzAvailIdlePfAU GzDecompWalkPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwhookA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module W := GzDecompWalkPfAU.
Module H := AMalloc_iface.
Local Notation image := psegsAUS.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation rep := (GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Definition width : Z := 160.

Section Entry.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi
   (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA
   C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun L=>H.aresv_ok L resv)).
Theorem enter D T L R m st d lb lib fk ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B p g dst had :
  width<D -> bv_unsigned a0=p -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  rep m (bmapA (DState.d_blocks d) lib) p g -> GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) lib) g (lb++lib) ->
  0<=had<2^31 -> rw_cells image m (p+160) [C8 (wz dst)] -> rw_cells image m (p+168) [C4 (wz had)] ->
  let top:=bv_unsigned sp in let q:=top + -width in
  evtF image R (fun ms=>exists x y z junk m',
    ms=W.gdc_at_msAU (AddrAUS.f_gz_decomp+192) p had s3 (wz 0) ra gp tp t0 t1 t2 x y z a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m' top /\
    rw_cells image m' q (W.gdc_spillAU junk p ++ W.gdc_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
    rep m' (bmapA (DState.d_blocks d) lib) p g /\ rw_cells image m' (p+160) [C8 (wz dst)] /\
    rw_cells image m' (p+168) [C4 (wz had)] /\
    GzRdOpsNrLeafPfAU.nrl_geoA width top lo /\ GzRdOpsNrLeafPfAU.nrl_fpA R width top /\
    munch [(top-width,top)] m m' /\ wmono image m m' /\
    LazyCallRegion.agrees image (fun a=>0<=a<2^64 /\ (a<q \/ top<=a)) m m' /\
    (forall link steps, bv_unsigned link mod 2=0 -> steps<=T -> pre (D-width) steps L R m' st d lb lib fk link (wz q) tp fc lo B))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz AddrAUS.f_gz_decomp) fc None m (seg_rom image)).
Proof.
  intros depth addr call physical owned had_fit dest count. cbv zeta.
  assert (positive:0<width) by (unfold width;lia).
  destruct (GzAvailIdlePfAU.fr_entryA _ _ _ _ _ _ _ _ _ _ _ _ _ _ C.gzc_sys_pre_lawA
    (C.gzc_aheap_below_lawA AI) (C.gzc_aheap_fp_lawA AI) C.gzc_rt_shbase_lawA D T width L R m st d lb lib fk
    ra sp tp fc lo B p g ltac:(unfold width in *;lia) call physical owned)
    as (inv & stack & geo & frame & apart & shadow & cover & [p_low p_high] & floor & room & bounds).
  assert (block:GzHandleSAU.gz_blkA m p).
  { destruct physical as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
        _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & yes). exact yes. }
  eapply evtF_mono.
  - eapply W.gz_decomp_entry_walkAU.
    exact (conj addr (conj had_fit (conj count (conj block (conj inv (conj stack
      (conj geo (conj frame (conj apart (conj shadow cover)))))))))).
  - intros ms (x & y & z & junk & m' & -> & saved & writes & valid & stack' & mono).
    pose proof (GzEntryKitAU.gz_chg_of_munchA m m' lo (bv_unsigned sp) width
       ltac:(lia) ltac:(unfold width;lia) writes mono) as change.
    assert (preserved:LazyCallRegion.agrees image (fun a=>0<=a<2^64 /\ (a<bv_unsigned sp + -width \/ bv_unsigned sp<=a)) m m').
    { eapply LazyCallRegion.munch_agrees;[|exact writes|exact mono].
      intros a [range away]. split;[exact range|]. cbn [outside]. unfold width in *;intuition lia. }
    exists x,y,z,junk,m'. split;[reflexivity|]. split;[exact saved|]. split.
    + eapply GzLeafStateAU.gzrepA_stk_chg with (lo:=lo)(sp:=bv_unsigned sp).
      * apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA.
      * apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA.
      * exact physical.
      * exact owned.
      * exact bounds.
      * exact floor.
      * exact mono.
      * exact (proj2 change).
    + assert (ap:forall a,p+160<=a<p+172 -> 0<=a<2^64 /\ (a<bv_unsigned sp + -width \/ bv_unsigned sp<=a)).
      { pose proof (@ATOP_hi rc). intros;lia. }
      split;[eapply A_uwhookA.rw_cells_eqonU;[exact dest|intros a ha;apply preserved,ap;change (p+160<=a<p+160+8) in ha;lia]|].
      split;[eapply A_uwhookA.rw_cells_eqonU;[exact count|intros a ha;apply preserved,ap;change (p+168<=a<p+168+4) in ha;lia]|].
      split;[exact geo|]. split;[exact frame|]. split;[exact writes|]. split;[exact mono|]. split;[exact preserved|]. intros link steps even ticks.
      eapply (GzDpostSeqAU.gz_call_pre_pushA image AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI)
        C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
        C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun L=>H.aresv_ok L resv)
        (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
        D T (D-width) steps L R m m' st d lb lib fk ra link sp tp fc (bv_unsigned sp + -width) lo B call);
        try first [assumption|lia|replace (bv_unsigned sp-(bv_unsigned sp + -width)) with width by ring;reflexivity].
      eapply (GzEntryKitAU.gz_chg_of_munchA m m' _ (bv_unsigned sp) width);
        first [exact writes|exact mono|unfold width;lia].
Qed.
End Entry.
