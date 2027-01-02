(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS GzBoundS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzReadSAUW2 GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcNestedAU GzipGetcScratchAU GzipGetcHeadAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Contracts := GzReadSAUW2.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Notation thread := (wz C.gzc_RATPA).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation blocks := GzCallAU.gz_blocksA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcBytesP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzRunS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadRunW2PfS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
Local Notation read_one := GzipGetcInvokeAU.read_one.
Local Open Scope Z_scope.
Definition read_n n g fuel skip_fuel := fun hk:ZHooksS.gzhooks ZHooksS.zgS=>
  GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel skip_fuel fuel n g.
Lemma read_facts_at n m d lib p g fuel skip_fuel :
  0<=n<2^64 -> handle m d lib p g -> gz_mode g=GZ_READ ->
  GzRunFacts.gz_runL 8 8 ZHooksD.G0 (read_n n g fuel skip_fuel) (gz_blks g)
    (fun a kept=>GzReadRun.rrelW g a kept /\ Forall (fun b=>0<=b<256) (fst a)).
Proof.
  intros extent hand mode. destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & _).
  pose proof (proj1 (proj1 hand)) as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao &
    pad1 & pad2 & zr1 & zr2 & _ & _ & _ & _ & _ & _ & ranges & _).
  assert (bytes:gz_bytes_ok g) by (unfold gz_ranges in ranges;tauto).
  eapply GzGetcBytesP.gz_read_runL_bytes;[exact (GzGetcBytesP.rd_rbc_of g bytes wb rh)|].
  apply GzReadRunW2PfS.gz_read_runW2C;[exact extent|exact (conj rh (GzipGetcInvokeAU.msgok m d lib p g hand))|exact (conj wb (conj wq ui))].
Qed.
Lemma read_facts m d lib p g fuel skip_fuel :
  handle m d lib p g -> gz_mode g=GZ_READ ->
  GzRunFacts.gz_runL 8 8 ZHooksD.G0 (read_one g fuel skip_fuel) (gz_blks g)
    (fun a kept=>GzReadRun.rrelW g a kept /\ Forall (fun b=>0<=b<256) (fst a)).
Proof. apply read_facts_at;lia. Qed.
Lemma returned_handle d' lib' mf p (bytes:list Z) g' :
  Contracts.rd_hpostW2A gd gi snd p (bytes,g') mf (table d' lib') ->
  GzStateBlkA.gz_in_heapA (table d' lib') g' lib' -> GzReadRun.gz_rdWB g' ->
  handle mf d' lib' p g'.
Proof.
  intros [[rep rh] [wq [ui copy]]] owned wb. split;[|exact owned]. split;[exact rep|]. split.
  - intros _;repeat first [assumption|split].
  - intros wr. pose proof (proj1 rh) as md. change (gz_mode g'=GZ_READ) in md. unfold GZ_READ,GZ_WRITE in *;lia.
Qed.
Section Trace.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma observe {A:Type} R (c:DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj A) d s ms Q P :
  ZcLift.mleaves P c d -> impl R (c d) s Q ms ->
  impl R (c d) s (fun r s' R' ms'=>Q r s' R' ms' /\ P (fst r) (snd r)) ms.
Proof.
  intros leaves called. eapply (ArmBudLemSAU.implMDA_tall_and R _ s Q (fun z=>P (fst (fst z)) (snd (fst z))) ms called).
  specialize (leaves s). revert leaves;generalize (c d s). intros t.
  induction t as [[|r]|n k IH];cbn;auto.
Qed.
Lemma fresh_at n R m d lib p g fuel skip_fuel s ms Q :
  0<=n<2^64 -> handle m d lib p g -> gz_mode g=GZ_READ -> Contracts.rd_f2sA g d ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+8<2^31 -> List.NoDup (map fst (DState.d_blocks d)) ->
  impl R (lift (read_n n g fuel skip_fuel) d) s Q ms ->
  impl R (lift (read_n n g fuel skip_fuel) d) s (fun r sx Rx mx=>Q r sx Rx mx /\
    forall x e, ZHooksD.blk_lookup x (DState.d_blocks (snd r))=Some e ->
      ZHooksD.blk_lookup x (DState.d_blocks d)=Some e \/ DState.d_alloc_n d<=Z.of_N x) ms.
Proof.
  intros extent hand mode (_ & wf & _) low room unique native.
  destruct (read_facts_at n m d lib p g fuel skip_fuel extent hand mode (ZHooksS.gs0 d) wf)
    as (val & gh & es & run & log & sched & cfg & ev & ticks & cost & _).
  rewrite app_nil_r in log. apply (observe R (lift (read_n n g fuel skip_fuel)) d s ms Q (fun _ dx=>forall x e,
    ZHooksD.blk_lookup x (DState.d_blocks dx)=Some e -> ZHooksD.blk_lookup x (DState.d_blocks d)=Some e \/ DState.d_alloc_n d<=Z.of_N x));[|exact native].
  eapply (GzLiftSeqP.gzl_fresh (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 _ d val gh (gz_blks g));try assumption;
    rewrite log,rev_involutive;first [exact ev|lia].
Qed.
Lemma fresh R m d lib p g fuel skip_fuel s ms Q :
  handle m d lib p g -> gz_mode g=GZ_READ -> Contracts.rd_f2sA g d ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+8<2^31 -> List.NoDup (map fst (DState.d_blocks d)) ->
  impl R (lift (read_one g fuel skip_fuel) d) s Q ms ->
  impl R (lift (read_one g fuel skip_fuel) d) s (fun r sx Rx mx=>Q r sx Rx mx /\
    forall x e, ZHooksD.blk_lookup x (DState.d_blocks (snd r))=Some e ->
      ZHooksD.blk_lookup x (DState.d_blocks d)=Some e \/ DState.d_alloc_n d<=Z.of_N x) ms.
Proof. apply (fresh_at 1);lia. Qed.
Lemma trace R m d lib p g fuel skip_fuel s ms (Q E: _ -> _ -> _ -> _ -> Prop) :
  handle m d lib p g -> gz_mode g=GZ_READ -> Contracts.rd_f2sA g d ->
  impl R (lift (read_one g fuel skip_fuel) d) s E ms ->
  (forall bytes g' gh es d' st' R' ms',
    read_one g fuel skip_fuel (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((bytes,g'),gh) ->
    GzReadRun.rrelW g (bytes,g') (GzRunS.gz_kept (gz_blks g) es) -> Forall (fun b=>0<=b<256) bytes ->
    ZHooksS.gs_log gh=rev es -> Z.of_nat (GzRunS.gz_ntick es)<=8 ->
    DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d ->
    DState.d_alloc_n d'=ZHooksS.gs_tick gh ->
    E ((bytes,g'),d') st' R' ms' -> Q ((bytes,g'),d') st' R' ms') ->
  impl R (lift (read_one g fuel skip_fuel) d) s Q ms.
Proof.
  intros hand mode (_ & wf & _) native next.
  destruct (read_facts m d lib p g fuel skip_fuel hand mode (ZHooksS.gs0 d) wf)
    as ([bytes g'] & gh & es & run & log & sched & cfg & ev & ticks & cost & req & peak & wf' & relation & values).
  rewrite app_nil_r in log. eapply IK.implMDA_mono.
  - eapply (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
       (read_one g fuel skip_fuel) d _ gh s _ _ run);exact native.
  - intros [a d'] st' R' ms' (done & result & schedule & config & tick).
    cbn [fst snd] in result,schedule,config,tick. subst a. eapply next;eassumption.
Qed.
End Trace.
