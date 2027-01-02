(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval MState Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA GzOpenSAU GzCallInstSAU GzCallAU SchedRepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallSAU GzArmCallFsAU GzHeapCloseAU GzRefileMachSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP ArmKeepKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
Import ListNotations.
Local Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module C := GzCallInstSAU.
Module M := GzArmCallFsAU.
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Section Caller.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
 C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Lemma frame L R Rx D sp lb LA lbl labels fk lo B m mx s sx (d dx:DS) ps HA fc :
  H.AHEAP AI L R (psa_m s) (GzCallAU.gz_blocksA (lb++LA) lbl fk) m ->
  post D sp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) L R (lb++LA) lbl fk (fun _=>False) lo m sx dx mx labels fc B Rx ->
  (forall k, In k lbl -> In k labels) ->
  Full.librepFullAH HA m d ps LA lbl -> GzArmCallSAU.zlift_exitA d dx -> ZtInvU.ztinv dx ->
  Full.librepFullAH HA mx (DState.sd_blocks dx (DState.d_blocks d)) ps LA lbl.
Proof.
  intros heap [(_ & _ & _ & _ & heap' & _ & preserve & _) _] kept lib model zt.
  pose proof Full.rep_lawsA_full as (df & inf & dm & im & tf & tfp & _ & _ & _ & tt & gf & gif & rf & gm & gim & rm & tmap).
  assert (cover : exists iv, In iv (H.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv)
    by (apply GzHeapCloseAU.covered;rewrite AInstanceFSAU.AI_SA_aci;vm_compute;reflexivity).
  pose proof (@GzArmCallSAU.sys_below_atopA rc) as (_ & _ & ptr & errno).
  assert (save : forall a, 0<=a<2^64 -> H.aclient_addr (H.aci AI) (GzCallAU.gz_blocksA (lb++LA) lbl fk) (bv_unsigned sp) a ->
      ~M.xsA a -> mx (wa a)=m (wa a) /\ (wview psegsAUS m (wa a)<>None -> wview psegsAUS mx (wa a)<>None)).
  { intros a bound owned off. apply preserve;[exact bound|exact owned|]. intros [bad|sys];[exact bad|apply off].
    unfold GzCallAU.gz_xsysA in sys. cbv beta in sys. rewrite unsigned_lit in sys by lia. rewrite errno in sys. exact sys. }
  assert (listed : forall k, In k lbl \/ In k (Inv.lib_arenaA LA) ->
    In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA (lb++LA) lbl fk) /\ In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA (lb++LA) labels fk)).
  { intros k [old|arena].
    - split;apply in_or_app;left;apply in_map;apply in_or_app;right;auto.
    - apply Inv.In_lib_arenaA in arena. split;apply in_or_app;left;apply in_map;apply in_or_app;left;apply in_or_app;now right. }
  assert (outside : forall a, M.xsA a -> a<AddrAUS.img_hi).
  { pose proof M.img_layout_fA as (_ & sy & _). pose proof M.statics_layout_fA as (s1 & s2 & _).
    intros a [sys|[err|sched]];[lia|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A in err;lia|unfold SchedRepSAU.sched_fpSAU in sched;lia]. }
  assert (same : Full.librepFullAH HA mx d ps LA lbl).
  { eapply Laws.lrx_frame_genA with (Sx:=fun a=>LR.statics_rngA a \/ LR.ihdr_rangeA a);try eassumption.
    - intros a stat;now left.
    - intros a ih;now right.
    - intros a range region. destruct region as [data|[arena|[stat|(x & [data|arena] & ->)]]].
      1,2: first [destruct data as (k & member & loc);pose proof (listed k (or_introl member)) as [hk _]|
                  destruct arena as (k & member & loc);pose proof (listed k (or_intror member)) as [hk _]].
      1,2: apply save;[exact range|right;right;left;exists (GzCallAU.to_ablockS k);split;[exact hk|exact loc]|
        intros claim;apply outside in claim;pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap hk) as (min & _);
        change (AddrAUS.img_hi<=ab3_addr k) in min;lia].
      + destruct (GzRefileMachSAU.statics_offA a stat) as (area & _ & _ & no). apply save;[exact range| |exact no].
        right;left;destruct cover as (iv & member & low & high);exists iv;split;[exact member|lia].
      + destruct data as ([[id addr] size] & member & loc). destruct (listed _ (or_introl member)) as [hk hk'].
        destruct (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ id addr size x heap hk heap' hk' loc) as [eq writable];split;[exact eq|intros;exact writable].
      + destruct arena as ([[id addr] size] & member & loc). destruct (listed _ (or_intror member)) as [hk hk'].
        destruct (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ id addr size x heap hk heap' hk' loc) as [eq writable];split;[exact eq|intros;exact writable]. }
  eapply Laws.lrx_tA;try eassumption;first [reflexivity|rewrite model;reflexivity|exact zt].
Qed.
End Caller.
