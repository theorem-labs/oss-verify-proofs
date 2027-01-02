(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem RunConst ZBridge Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef InflateCarReq InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU GzLeafStateAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamAccessAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Theorem hook {rc:runConstT} resv D T L R m st d lb lib fk ra sp tp fc lo B depth :
  0<depth<=D -> 1<=T ->
  GzCallAU.gz_call_preA image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun L=>AMalloc_iface.aresv_ok L resv) D T L R m st d lb lib fk ra sp tp fc lo B ->
  A_irwStmt.zi_hook_preA AI resv L R d st lb lib fk m ra sp tp fc lo depth.
Proof.
  intros width ticks [(hp & related & unique & _ & upper & sys & _ & cells & page & mi & runtime & _ & sh0 & shw & areas & _)
    (thread & align & even & fmt & bound & _ & schedule & tick & room & cfg & ids & ceiling & _ & reserved)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & floor).
  change (ATOP+4096<=lo) in page. pose proof (@ATOP_lo rc).
  pose proof (proj1 (GzDpostSeqAU.shok_sub image m (bv_unsigned sp-D) D (bv_unsigned sp-depth) depth
    (conj sh0 shw) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))) as shadow.
  destruct areas as (stackfp & shstackfp & imagefp & shimagefp).
  unfold A_irwStmt.zi_hook_preA.
  split;[exact hp|]. split;[exact reserved|]. split;[exact StreamInitStaticA.hook_clients|].
  split;[exact related|]. split;[exact cells|]. split;[exact schedule|]. split;[exact tick|]. split;[lia|].
  split;[exact cfg|]. split;[exact ids|]. split;[exact mi|]. split;[first [exact runtime|exact (proj1 runtime)]|]. split;[exact stack|].
  split;[exact page|]. split;[unfold HIGHMEM_LO;lia|]. split;[lia|]. split;[lia|]. split;[exact align|].
  split;[exact shadow|]. split;[exact thread|]. split;[exact even|]. split;[exact fmt|].
  exact (conj stackfp (conj shstackfp (conj imagefp shimagefp))).
Qed.

Theorem stream {rc:runConstT} L R m st bl lb lib fk lo sp p g :
  ATOP<=lo -> 0<gz_size g -> GzReadM.gz_rhinv g -> GzReadRun.gz_wq g ->
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> rep m (bmapA bl lib) p g ->
  exists z ist, gz_strm g=GzInf z ist /\ GzRepsCAU.gz_infrepCA m (bmapA bl lib) (p+136) z ist /\
    InflateState.is_wbits ist=InflateState.is_reqbits ist /\ InflateCarDef.CAR ist /\ InflateCarReq.CARq ist /\ InflateCarReq.CARw ist /\
    (exists obj,In obj (lb++lib) /\ LibBlkMapA.ab3_addr obj<=p+136 /\ p+136+112<=LibBlkMapA.ab3_addr obj+LibBlkMapA.ab3_size obj) /\
    A_irwStmt.zi_apartA (bmapA bl lib) (p+136) ist lo sp /\ A_irwStmt.zi_strm_fpA R m (bmapA bl lib) (p+136) ist.
Proof.
  intros floor size rh wq hp
    (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
      (self & found & address & extent) & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & physical) & _).
  destruct (GzReadM.gz_rhinv_bufs g rh ltac:(lia)) as [_ [_ (z & ist & state)]].
  pose proof rh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & cars & _).
  destruct (cars z ist state) as (car & carq & carw & _).
  unfold GzLeafStateAU.gz_strm_okA in physical;rewrite state in physical.
  assert (listed:forall id obj,bmapA bl lib id=Some obj -> In (GzCallAU.to_ablockS obj) (GzCallAU.gz_blocksA lb lib fk)).
  { intros id obj hit;apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  assert (ends:forall id obj,bmapA bl lib id=Some obj -> LibBlkMapA.ab3_addr obj+LibBlkMapA.ab3_size obj<=ATOP).
  { intros id obj hit;exact (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp (listed id obj hit)))). }
  assert (sized:forall id obj,bmapA bl lib id=Some obj -> A_irwStmt.slice_okIA R m (LibBlkMapA.ab3_addr obj) (LibBlkMapA.ab3_size obj)).
  { intros id [[handle base] n] hit a k left right length.
    first [exact (StreamAccessAU.slice _ _ _ _ _ handle base n a k hp (listed _ _ hit) left right length)|
           exact (StreamAccessAU.slice AI _ _ _ _ _ handle base n a k hp (listed _ _ hit) left right length)]. }
  exists z,ist;split;[exact state|]. split;[exact physical|]. split;[exact (proj1 (wq z ist state))|].
  split;[exact car|]. split;[exact carq|]. split;[exact carw|].
  split;[exists self;split;[apply in_or_app;right;eapply bmapA_In;exact found|rewrite address;split;lia]|].
  split.
  - constructor;[right;cbn;pose proof (ends _ _ found);lia|].
    apply StreamAccessAU.block_ranges;intros id obj _ hit;right;change (LibBlkMapA.ab3_addr obj+LibBlkMapA.ab3_size obj<=lo);pose proof (ends _ _ hit);lia.
  - split;[intros a n left right length;apply (sized _ _ found);lia|].
    intros id obj _ hit;exact (sized _ _ hit).
Qed.
