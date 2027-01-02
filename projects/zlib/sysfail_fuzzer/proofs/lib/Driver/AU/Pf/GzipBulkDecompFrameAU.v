(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Frame Cells Tac Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU GzDpostMonoAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFetchCallAU GzipBulkDecompStoresAU GzipReadFrameAU
  GzipOpenReturnAU GzipUserPinnedBudgetAU GzipDecompStaticOutputAU WriterHandleAU GzRdOpsNrPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module Body:=GzipReadFrameAU.
Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation heap:=(H.AHEAP AI).
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation io:=AddrAUS.d_sc_io.
Local Notation frame:=GzipBulkFetchCallAU.frame_size. Local Notation fp d lib p g:=(gzfpA (bmapA (d_blocks d) lib) p g).
Local Notation window d lib p g dst n:=(fun a=>fp d lib p g a \/ GzReadP.in_buf dst n a).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem enter D T child L R m st d lb lib fk ra link sp tp fc lo B saved :
  let top:=bv_unsigned sp in let q:=top-frame in
  0<child<=D-frame -> bv_unsigned link mod 2=0 -> GzReadPW2.GZDECOMP_TICKS_W<=T ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> Body.grd_midA m R top lo saved ->
  F.pre resv child GzReadPW2.GZDECOMP_TICKS_W L R m st d lb lib fk link (wz q) tp fc lo B.
Proof.
  intros top q fits even enough parent (_ & stack & valid & _).
  pose proof (proj1 parent) as (_ & _ & _ & _ & cap & sys & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor).
  eapply (GzDpostSeqAU.gz_call_pre_pushA img AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l=>H.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
    D T child GzReadPW2.GZDECOMP_TICKS_W L R m m st d lb lib fk ra link sp tp fc q lo B);
    first [assumption|unfold q,top,frame in *;lia|replace (bv_unsigned sp-q) with frame by (unfold q,top;ring);reflexivity|
      split;[apply wmono_refl|reflexivity]].
Qed.

Theorem restore D T child L R Rx m mf mx st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g dst n saved :
  let top:=bv_unsigned sp in let q:=top-frame in let child_sp:=wz q in let X:=window d lib p g dst n in
  0<child<=D-frame -> child mod 8=0 -> Z.of_nat (cells_size saved)=frame -> GzipDecompStaticOutputAU.inside dst n ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  Body.grd_midA m R top lo saved ->
  F.post child child_sp tp L R lb lib fk (fun a=>p+160<=a<p+172) lo m st d mf lib fc B R ->
  F.post child child_sp tp L R lb lib fk X lo mf sx dx mx libx fcx B Rx ->
  d_sched32 dx=d_sched32 d -> d_cfg dx=d_cfg d -> d_alloc_n d<=d_alloc_n dx ->
  Body.grd_midA mx Rx top lo saved /\ F.post D sp tp L R lb lib fk X lo m sx dx mx libx fcx B Rx /\
  (forall t, d_alloc_n dx+t<2^31 -> F.pre resv D t L Rx mx sx dx lb libx fk ra sp tp fcx lo B /\ pin mx tp).
Proof.
  intros top q child_sp X fits align span fixed parent pinned held (slots & _ & _ & geom & _)
    stores output schedule config tick.
  assert (inner:F.post child child_sp tp L R lb lib fk X lo m sx dx mx libx fcx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    - eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact stores|exact output].
    - intros a [fields|x];[left;left;lia|exact x]. }
  pose proof parent as [(hp & _ & _ & _ & cap & sys & _ & _ & floor & _) (thread & _ & even & _ & top_limit & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & depth). change (ATOP+4096<=lo) in floor.
  pose proof GzRdOpsNrPfAU.atop_geoA as (above & _). fold top in depth,cap.
  pose proof fixed as [low high]. assert (image_end:io+32769<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  assert (small:io+32769<SHB) by (apply Z.ltb_lt;reflexivity).
  assert (img_lo:AddrAUS.img_hi<=lo) by (destruct geom as (_ & _ & _ & _ & image);unfold frame in *;lia).
  assert (occupied:forall x,fp d lib p g x -> exists k, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk) /\ ab3_addr k<=x<ab3_addr k+ab3_size k).
  { intros x hit. destruct (WriterHandleAU.hnd_fp_blkA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA _ p g lib m x (proj1 (proj1 held)) (proj2 held) hit)
      as (k & listed & range). exists k;split;[apply in_or_app;left;apply in_map,in_or_app;now right|exact range]. }
  destruct (GzipOpenReturnAU.caller_with_effect resv child X frame D T L R Rx m m mx st sx d dx lb lib libx fk ra sp tp fc fcx lo B saved
    ltac:(unfold frame;lia) eq_refl (proj1 fits) align ltac:(lia) span parent (munch_refl _ _) (wmono_refl _ _) slots) as (kept & outer).
  { intros x band [hit|buf].
    - destruct (occupied _ hit) as (k & mapped & used).
      destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp mapped) as (_ & _ & roof).
      change (ab3_addr k+ab3_size k<=ATOP) in roof;unfold q,top,frame in *;lia.
    - unfold GzReadP.in_buf in buf;unfold q,top,frame in *;lia. }
  { intros x band [hit|buf].
    - destruct (occupied _ hit) as (k & mapped & used).
      eapply (C.gzc_aheap_off_shadowA AI _ _ _ _ _ k x hp mapped);[unfold top in *;unfold LayoutA.HIGHMEM_LO in above;lia|exact used].
    - unfold GzReadP.in_buf,shadow_of in buf;rewrite Z.shiftr_div_pow2 in buf by lia.
      assert (0<=x) by (unfold top in *;unfold LayoutA.HIGHMEM_LO in above;lia).
      pose proof (Z.div_pos x 8 ltac:(lia) ltac:(lia));lia. }
  { exact inner. }
  pose proof outer as [(growth & valid & whole & _) _].
  destruct (GzipOpenReturnAU.ranges resv frame D T L R Rx m st d lb lib fk ra sp tp fc lo B ltac:(unfold frame in *;lia) parent growth)
    as (floor1 & _ & _ & ic & sc).
  fold top in whole,floor1,ic,sc.
  pose proof (proj1 (stk_split img mx lo q top whole ltac:(unfold q,frame in *;lia))) as free.
  split;[exact (conj kept (conj free (conj valid (conj geom (conj ic sc)))))|].
  split;[exact outer|]. intros t budget. subst tp.
  eapply (GzipUserPinnedBudgetAU.next_budget resv D T t L R Rx m mx st sx d dx lb lib libx fk ra sp fc fcx lo B p g dst n ra);
    first [eassumption|unfold frame in fits;lia].
Qed.
End Frame.
