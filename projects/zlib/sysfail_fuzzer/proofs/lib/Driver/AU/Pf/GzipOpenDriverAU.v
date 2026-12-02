(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells FP Arr Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzStateBlkA LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallAU GzStateAU GzCallInstSAU GzRepsCAU LibRepFullA LocPin0SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapCloseAU GzipRestoreAU GzipOpenEffectsAU GzipOpenResultAU GzipOpenInsertAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibLawsStateA DriverRuntimeKitA SAU_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.
Module C := GzCallInstSAU.
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation empty := (fun (_:mem) (_:DS) (_:list Z) (_ _:list (AsanCtrl.aptr*Z*Z))=>True).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
  C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
  C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
#[local] Abbreviation errno d := (wz (DslZlibS.zt_errno (DState.d_t d))).
#[local] Abbreviation minv rep := (Inv.MemInvAo rep LR.hpA AI).
Lemma entry F FB R d s m c LA lbl err D ticks ra fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> fpA F R ->
  minv Full.librepFullA (arm_ctxA F FB) R d s m c LA lbl err -> dinv d ->
  DState.d_alloc_n d+ticks<2^31 -> H.aresv_ok (ac_L F) resv -> 0<D -> D<=ARM_STACK_A-SAU_DS_FRAME ->
  bv_unsigned ra mod 2=0 -> frm0 fc -> Kit.kit m ->
  pre D ticks (ac_L F) R m s d (ac_lb F++LA) lbl (ac_fk (arm_ctxA F FB)) ra (wz (ac_s1 F)) (wz B.ATP) fc (ac_lo F) (ac_ab F) /\
  GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU m (wz B.ATP) /\ GzipPrintShadowAU.prefix_clean m /\ ZtInvU.ZT_ERRNO_RANGE d.
Proof.
  intros ok stack fp inv di cap reserved depth room align frm [[exit pin0] ptr].
  pose proof (LocPin0SAU.gz_locale_pin0A_pin _ _ _ _ pin0) as pin.
  assert (sa:ac_s1 F mod 16=0) by (pose proof (proj1 ok);unfold SAU_DS_FRAME in stack;Z.div_mod_to_equations;lia).
  assert (pr:=GzipRestoreAU.entry resv F FB R d s m c LA lbl err (ac_s1 F) D ticks ra fc ok stack fp inv
    (fun m d ps la labels lib=>proj2 (Laws.LR_BLKS_lawA_ok _ _ _ _ _ _ _ _ _ _ _ _ lib)) di cap reserved depth ltac:(lia) (Z.le_refl _)
    sa align frm (GzCallAU.gz_locale_pin_okA _ _ _ _ pin)).
  destruct pr as [(heap & blocks & nd & aux & ab & sys & er & sc & lo & mi & rt & g & sz & sw & f0 & eaddr) xp].
  pose proof rt as runtime.
  split.
  - split;[|exact xp]. repeat first [assumption|split].
  - split;[exact pin|]. pose proof inv as (_ & _ & _ & _ & _ & _ & lib & _).
    pose proof (Laws.LR_ZTINV_lawA_ok _ _ _ _ _ _ _ _ _ _ _ _ lib) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & erange).
    do 25 (destruct inv as [_ inv]);destruct inv as [env _]. split;[exact (proj1 (SAU_s0kit.pfx_of_penv R m (proj1 env) (proj2 env)))|exact erange].
Qed.
Definition returned r F R (d:DS) s m c LA lbl p n := match r with
  | None => p=0 /\ minv Full.librepFullA F R d s m c LA lbl (errno d)
  | Some g => 0<p<2^64 /\ exists nb,minv (GzipOpenInsertAU.view g n p nb) F R d s m c LA lbl (errno d)
  end.
Lemma resume F FB R Rx D ticks (d dx:DS) s sx m mx c LA lbl lblx err fc r p n :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> fpA F R -> 0<D -> D<=ARM_STACK_A-SAU_DS_FRAME ->
  minv Full.librepFullA (arm_ctxA F FB) R d s m c LA lbl err -> dinv d -> 0<=DState.d_alloc_n d -> DState.d_alloc_n d+ticks<2^31 ->
  post D (wz (ac_s1 F)) (wz B.ATP) (ac_L F) R (ac_lb F++LA) lbl (ac_fk (arm_ctxA F FB)) (fun _=>False) (ac_lo F) m sx dx mx lblx fc (ac_ab F) Rx ->
  GzCallAU.gz_lkeepA d dx lbl lblx -> GzipOpenEffectsAU.result d dx r ticks n s sx ->
  (match r with None=>p=0|Some g=>GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA mx (LibBlkMapA.bmapA (DState.d_blocks dx) lblx) p g /\
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks dx) lblx) g lblx end) ->
  returned r (arm_ctxA F FB) Rx dx sx mx c LA lblx p n /\ fpA F Rx /\ presFA AI (arm_ctxA F FB) (fun _=>False) m mx /\
  (forall a,ac_s1 F<=a<2^47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m mx a) /\ frm0 fc /\ dinv dx.
Proof.
  intros ok stack fake fp depth room inv di floor cap after keep effects object.
  pose proof inv as (_ & _ & _ & _ & _ & heap & lib & _).
  pose proof inv as er. do 26 (destruct er as [_ er]);destruct er as [-> _].
  change (H.AHEAP AI (ac_L F) R (psa_m s) (map GzCallAU.to_ablockS (ac_lb F++LA++lbl)++ac_fk (arm_ctxA F FB)) m) in heap.
  rewrite app_assoc in heap. destruct (di_ids _ di) as [ids nd].
  pose proof (GzipOpenResultAU.transfer (ac_L F) R Rx D (wz (ac_s1 F)) (ac_lb F) LA lbl lblx (ac_fk (arm_ctxA F FB)) (ac_lo F) (ac_ab F) m mx s sx (pws c) fc n p d dx r ticks heap lib nd ids after keep effects object) as physical.
  pose proof effects as (_ & model & out & clock & _).
  pose proof (GzHeapCloseAU.change_rep Full.librepFullA empty _ _ _ _ _ _ _ _ _ inv I) as base.
  pose proof (GzipRestoreAU.strong_post F FB R Rx d dx s sx m mx c LA lbl lblx (fun _=>False) (ac_s1 F) D fc 0 ok stack fake fp depth ltac:(lia) (Z.le_refl _) base) as restore.
  assert (blank:exists junk,rw_cells psegsAUS mx AddrAUS.d_sc_io [CB 0 junk]).
  { exists []. assert (range:0<=AddrAUS.d_sc_io<=2^64) by (split;apply Z.leb_le;vm_compute;reflexivity).
    split;[split;[repeat split|apply Mem.bytes_at_nil;exact range]|].
    change (Mem.wr_at psegsAUS mx AddrAUS.d_sc_io 0);unfold Mem.wr_at;split;[lia|];split;[lia|intros;lia]. }
  destruct after as [(fpk & mi & stk & aux & hh & rel & save & sys & er & sc & kel & rt & gs & zs & ws) xp].
  destruct restore as (base' & fp' & pres & stack' & frm & nd' & ids').
  - split;[|exact xp]. repeat first [assumption|split].
  - intros a [].
  - lia.
  - exact blank.
  - exact model.
  - lia.
  - exact out.
  - exact I.
  - pose proof base' as (_ & _ & wf & _). split;[|exact (conj fp' (conj pres (conj stack' (conj frm (GzipRestoreAU.model_exit _ _ model wf ids' di))))) ].
    destruct r as [g|];destruct physical as [bound grant];split;[exact bound| |exact bound|].
    + destruct grant as [nb slot];exists nb. eapply GzHeapCloseAU.change_rep;[exact base'|exact slot].
    + eapply GzHeapCloseAU.change_rep;[exact base'|exact grant].
Qed.
End Driver.
