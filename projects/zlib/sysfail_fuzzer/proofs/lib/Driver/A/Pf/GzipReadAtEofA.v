(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA AddrAS GzReadSA GzReadSAW2 GzRepsCA
  GzCallA GzCallInstSA GzStateA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtEofModel GzipReadAtEofSkipWalkA GzipReadAtEofHandleA
  GzipReadStaticCallA GzipReadZeroContractA GzipReadModeA GzRdOpsNrPfA GzipReadFrameA GzipUngetcCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module S := GzReadSAW2.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAS.d_sc_io.

Lemma skip_fuel_positive g : (0<GzRdSFuel.GZ_RD_SFUEL g)%nat.
Proof.
  assert (0<Z.of_nat GzReadM.GZ_RD_FUEL) by (rewrite GzReadFuelSPf.GZ_RD_FUEL_Z;lia).
  unfold GzRdSFuel.GZ_RD_SFUEL;lia.
Qed.

 
Definition for_handle {rc:runConstT} (resv:list (Z*Z)) (loc depth:Z) (g:gzst) (n:Z) : Prop.
Proof.
  let full:=eval hnf in (GzipReadZeroContractA.at_length resv loc depth n) in
  lazymatch full with
  | forall p h a1 a2 b, @?body p h a1 a2 b => exact (forall p a1 a2 b, body p g a1 a2 b)
  end.
Defined.

Theorem at_ordinary_eof {rc:runConstT} resv loc D g n :
  272<=D -> 0<n<=32768 -> GzipReadAtEofModel.ordinary_eof g -> for_handle resv loc D g n.
Proof.
  intros depth width terminal p dest lenw b address size extent f sf fuel skip_fuel L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2
    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B (file & -> & ->)
    pre rep owned (rh & wq & ui & _ & wb & copy & _) _ (([junk dst] & _ & separate) & _) away_stack _.
  assert (len_eq:lenw=wz n) by (rewrite <-size; symmetry;apply Z_to_bv_bv_unsigned).
  subst lenw. pose proof (bv_unsigned_in_range _ dest) as b_range. rewrite address in b_range. change (0<=b<2^64) in b_range.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (([]:list Z),GzipReadAtEofModel.after_skip g) d st).
  { cbn [fst snd]. apply GzipReadAtEofModel.read_at_ordinary_eof;[lia|pose proof (skip_fuel_positive g);lia|exact terminal]. }
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  pose proof terminal as (empty & eof & ain & plain).
  pose proof rep as (pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    self & cells & _ & _ & _ & _ & ranges & _ & _ & _ & _ & block).
  pose proof (proj1 rh) as mode.
  assert (read:GzStateP.gz_rd g=true) by (unfold GzStateP.gz_rd;rewrite mode,Z.eqb_refl;reflexivity).
  assert (past:rw_cells psegsAS m (p+92) [C4 (wz (gz_past g))]) by exact (GzipUngetcCallA.field m p _ 92%nat _ cells eq_refl).
  assert (how:rw_cells psegsAS m (p+72) [C4 (wz (gz_how g))]).
  { pose proof (GzipUngetcCallA.field m p _ 72%nat _ cells eq_refl) as h.
    change (rw_cells psegsAS m (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]) in h;now rewrite read in h. }
  assert (atend:rw_cells psegsAS m (p+88) [C4 (wz (gz_eof g))]).
  { pose proof (GzipUngetcCallA.field m p _ 88%nat _ cells eq_refl) as h.
    change (rw_cells psegsAS m (p+88) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef))]) in h;now rewrite read in h. }
  assert (have:rw_cells psegsAS m p [C4 (wz 0)]).
  { replace p with (p+Z.of_nat 0) at 1 by lia. rewrite <-empty. exact (GzipUngetcCallA.field m p _ 0%nat _ cells eq_refl). }
  assert (available:rw_cells psegsAS m (p+144) [C4 (wz 0)]) by (rewrite <-ain;exact (GzipUngetcCallA.field m p _ 144%nat _ cells eq_refl)).
  assert (skip:rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))]) by exact (GzipUngetcCallA.field m p _ 112%nat _ cells eq_refl).
  assert (error:rw_cells psegsAS m (p+120) [C4 (wz (gz_err g))]) by exact (GzipUngetcCallA.field m p _ 120%nat _ cells eq_refl).
  pose proof (GzUngetcRepP.ranges_facts g ranges) as (_ & _ & skip_range & skip_min & _).
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & how_range & _ & _ & eof_range & _ & _ & _ & _ & _ & _ & err_range & _).
  destruct (GzRdOpsNrPfA.nr_entryA (C.gzc_AHEAPA AInstanceFSA.AI_SA) C.gzc_sched_repA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
      ArmStmtSA.atraces_okA (fun layout=>H.aresv_ok layout resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
      ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA) ltac:(apply C.gzc_aheap_fp_lawA)
      ltac:(apply C.gzc_rt_shbase_lawA) D GzReadPW2.GZREAD_TICKS_W 272 L R m st d lb lib fk ra sp tp fc lo B p g
      ltac:(lia) pre rep owned) as (inv & stack & geo & footprint & apart & shadow & (p0 & upper) & floor & room & bounds).
  pose proof self as (object & mapped & location & object_size).
  pose proof (GzStateA.gz_in_heapA_blk lm g (lb++lib) (gz_self g) object owned (or_introl eq_refl) mapped) as listed.
  assert (member:In (GzCallA.to_ablockS object) (GzCallA.gz_blocksA lb lib fk))
    by (unfold GzCallA.gz_blocksA;apply in_or_app;left;now apply in_map).
  pose proof (H.AI_block_bounds AInstanceFSA.AI_SA _ _ _ _ _ _ (proj1 (proj1 pre)) member) as (above & _).
  change (ABase.AIMG_HI<=ab3_addr object) in above. assert (positive:0<p) by (unfold ABase.AIMG_HI in above;lia).
  destruct shadow as [zero|(base & handle_fp)];[lia|].
  assert (entered:GzipReadFrameA.grd_entry_preA a0 sp p (gz_skip g) m R lo).
  { unfold GzipReadFrameA.grd_entry_preA.
    split;[exact file|]. split;[lia|]. repeat first [assumption|split]. }
  eapply evtF_mono.
  { eapply GzipReadAtEofSkipWalkA.any_skip with (sk:=gz_skip g) (hw:=gz_how g)(ef:=gz_eof g)(pa:=gz_past g)(er:=gz_err g)(lo:=lo);
      first [exact entered|exact have|exact atend|exact available|exact past|exact how|exact error|exact how_range|exact eof_range|exact err_range|exact eof|exact plain|lia]. }
  intros ms (y2 & y3 & y4 & y5 & mf & -> & new_past & new_skip & changes & writable & valid & restored).
  exists t0,t1,t2,(wz 1),y2,y3,y4,y5,a6,a7,t3,t4,t5,t6,fr,fc,mf,lib. split;[reflexivity|].
  split.
  - eapply (GzipUngetcCallA.call_post resv D L R m mf st d lb lib fk ra sp tp fc lo B GzReadPW2.GZREAD_TICKS_W)
      with (W:=[(bv_unsigned sp-272,bv_unsigned sp);(p+92,p+96);(p+112,p+120)]);try eassumption.
    + constructor;[left;cbn;lia|]. repeat apply Forall_cons;try apply Forall_nil; (right;exists object;split;[exact member|cbn;lia]).
    + constructor;[left;cbn;lia|]. repeat apply Forall_cons;try apply Forall_nil;right;cbn;intros a inside;left;left;lia.
  - split;[intros id e k _ _ hit;eapply bmapA_In;exact hit|]. split.
    { destruct owned as (nodup & located & ids). split;[exact nodup|]. split;[|exact ids].
      intros id live. destruct (located id live) as (k & found & _);exists k;split;[exact found|eapply bmapA_In;exact found]. }
    split;[intros id e lookup;left;exact lookup|].
    assert (represented:GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA mf lm p (GzipReadAtEofModel.after_skip g)).
    { eapply GzipReadAtEofHandleA.represented_after_skip with (m:=m)(sp:=bv_unsigned sp)(lo:=lo);
        try solve [eassumption|lia|pose proof geo as (deep & _);lia].
      intros id k live hit. apply bounds. eapply GzStateA.gz_in_heapA_blk;[exact owned|right;exact live|exact hit]. }
    pose proof (GzipReadAtEofModel.after_skip_rhinv g rh) as read_after.
    split;[exact (conj (conj represented read_after) (conj wq (conj ui copy)))|].
    split.
    + split;[split;[cbn;tauto|apply bytes_at_nil;lia]|]. unfold wr_at;split;[lia|]. split;[cbn;lia|intros j within;cbn in within;lia].
    + split;[unfold S.blk_mkeepA;intros;reflexivity|]. split;[|cbn;lia].
      exists junk. eapply GzStateP.rw_cells_agree;[exact dst|exact writable|].
      intros a inside. pose proof (rw_cells_bound psegsAS _ _ _ dst) as dest_bounds.
      change (b<=a<b+Z.of_nat ((Z.to_nat n)+0)%nat) in inside. rewrite Nat.add_0_r,Z2Nat.id in inside by lia.
      destruct (away_stack a inside) as (disjoint & _).
      pose proof (proj1 (separate a inside)) as outside_handle.
      assert (handle_gap:p+248<=a \/ a<p) by (unfold gzfpA in outside_handle;intuition lia).
      apply changes. rewrite wa_unsigned by (cbn [cells_size csize] in dest_bounds;rewrite Nat.add_0_r,Z2Nat.id in dest_bounds by lia;lia).
      cbn [outside fst snd];intuition lia.
Qed.

Theorem at_destination {rc:runConstT} resv loc D g n :
  272<=D -> 0<n<=32768 -> GzipReadAtEofModel.at_end g -> for_handle resv loc D g n.
Proof. intros depth width [_ ended]. now apply at_ordinary_eof. Qed.

Theorem at_handle_at_end {rc:runConstT} resv D g n :
  272<=D -> 0<n<=32768 -> GzipReadAtEofModel.at_end g -> GzipReadStaticCallA.at_handle resv D g n.
Proof.
  intros depth width ended p. exact (at_destination resv AciLocaleSA.LOCP_SA D g n depth width ended p (wz io) (wz n) io).
Qed.

Theorem at_handle {rc:runConstT} resv D g n :
  272<=D -> 0<n<=32768 -> GzipReadAtEofModel.terminal g -> GzipReadStaticCallA.at_handle resv D g n.
Proof. intros depth width terminal;apply at_handle_at_end;[exact depth|exact width|now apply GzipReadAtEofModel.terminal_end]. Qed.
