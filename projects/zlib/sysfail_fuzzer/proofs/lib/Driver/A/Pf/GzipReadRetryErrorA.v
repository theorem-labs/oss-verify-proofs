(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS StrError GzReadM GzPathS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzDpostSeqA GzDpostMonoA GzCallA GzCallInstSA
  GzWriteSA GzRepsCA GzStackDepthsSA GzOpenSA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA GzRhinvCA GzipWriteCallsA GzipStrerrorCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipReadCallFrameA GzipReadRetryWalkA
  CharNativeRepresentationA PublicWriteFrameA GzipReadStrerrorFrameA ErrorStringCallA GzipErrorResultA GzRdOpsNrPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module H := AMalloc_iface.
Module C := GzCallInstSA.
Module W := GzipReadRetryWalkA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAS.f_gzread+off)).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation thread := (wz C.gzc_RATPA).
Local Notation ea := (C.gzc_errno_addrA thread).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation ticks := GzOpenS.GZERROR_TICKS.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Section Error.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv)).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Theorem report L R m st d lb lib fk sp gp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B p g :
  let e:=DslZlibS.zt_errno (DState.d_t d) in let text:=StrError.strerror_m e in
  pre depth ticks L R m st d lb lib fk (pc 364) sp thread fc lo B -> pin m thread -> handle m d lib p g ->
  0<p<2^64 -> gz_mode g=GZ_READ -> -2^31<=e<2^31 -> (gz_err g=0 \/ gz_err g=(-5)) -> gz_again g<>0 ->
  impl R (GzOpenSA.gz_error_zA resv g (-1) (Some text) d) st
    (GzipErrorResultA.result (pc 364) sp gp thread (wz (-1)) (wz (p+120)) (wz (p+76)) (wz p) (wz SHB)
       (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 fr fc L R m d lb lib fk p g (-1) text lo B)
    (MS (mkR (pc 260) sp gp thread t0 t1 t2 s0 (wz (p+120)) (wz 0) a1 a2 a3 a4 a5 a6 a7
       (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (pc 260) fc None m (seg_rom psegsAS)).
Proof.
  intros e text before pinned hand pos mode erange regular pending.
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) mode)) as rh.
  assert (path:GzPathS.gz_path_ok g) by (exact (GzReadM.gz_rhinv_path g rh)).
  assert (again_bound:-2^31<=gz_again g<2^31) by (destruct rh as (_ & _ & _ & _ & _ & _ & _ & _ & [->| ->] & _);lia).
  destruct (GzipReadCallFrameA.status_fields m _ p g (proj1 (proj1 hand))) as (_ & block & _ & er & ag & _).
  pose proof before as [(heap & _ & _ & _ & ceiling & sys & errno & _ & above & inv & rt & glob & _ & _ &
                        (frameR & _ & img & imgsh) & ea_rng) (_ & _ & _ & _ & limit & _ & _ & _ & _ & _ & _ & cap & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & floor).
  pose proof GzRdOpsNrPfA.atop_geoA as (highmem & _). unfold GzCallA.GZA_PAGE in above.
  pose proof (CharNativeRepresentationA.footprint L R _ m d lb lib fk p g hand heap) as hfp.
  assert (sh_fp:rng R (shadow_of ea) 1).
  { eapply rng_sub;[exact imgsh|num|num]. }
  apply A_zallocA.implMDA_prefix. eapply evtF_cut.
  { eapply W.errno; eassumption. }
  intros ms (b0 & b1 & ->). eapply evtF_cut.
  { eapply W.string with (e:=e);first [exact img|exact ea_rng|exact sh_fp|num|
      exact (C.gzc_errno_shzA m glob)|exact (C.gzc_errno_cell_lawA _ _ _ _ _ errno)|exact erange]. }
  intros ms (v1 & v2 & ->).
  destruct (GzipWriteCallsA.error_cells L R _ _ m heap rt) as (errno_cells & inited).
  destruct pinned as [[tp_low [loc_range [loccell locale]]] [locale0 prefix]].
  eapply evtF_cut.
  { eapply ErrorStringCallA.call_native with (lo:=lo);
      try first [exact erange|exact loccell|exact locale0|exact inv|exact stack|exact inited|exact errno_cells|
        exact img|solve [eapply rng_sub;[exact img|num|num]]|solve [eapply rng_sub;[exact frameR|lia|lia]]|change (HIGHMEM_LO<=lo);lia|unfold depth in *;lia]. }
  intros ms (u0 & u1 & u2 & ptr & v1' & v2' & v3' & v4' & v5' & v6' & v7' & u3 & u4 & u5 & u6 & now &
    -> & low & hi & bytes & changes & writable & intact & stack' & _ & cnt).
  replace (ret_pc (pc 344)) with (pc 344) by (apply bv_eq;vm_compute;reflexivity).
  eapply evtF_cut;[apply W.diagnostic;exact img|]. intros ms ->. apply evtF_done.
  assert (pinned:pin m thread) by (exact (conj (conj tp_low (conj loc_range (conj loccell locale))) (conj locale0 prefix))).
  destruct (GzipReadStrerrorFrameA.restore resv depth ticks L R m now st d lb lib fk (pc 364) sp fc lo B p g StrErrorStmtSA.STRERROR_DEPTH_A
    ltac:(num) ltac:(num) before pinned hand changes writable intact stack' cnt) as (next & pin' & installed & earlier).
  pose proof next as [(newheap & _) _].
  eapply ImplAKit.implMDA_mono.
  { eapply GzipStrerrorCallA.diagnose with (e:=e);
      first [exact next|exact pin'|exact (proj1 (proj1 installed))|exact (proj2 installed)|exact path|exact low|
             exact hi|exact bytes|apply wa_unsigned;lia|lia|reflexivity|idtac].
    intros a hit. destruct (PublicWriteFrameA.w0_errx_blkA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA _ p g lib now a
       (proj1 (proj1 installed)) (proj2 installed) hit) as (k & member & range).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ (GzCallA.to_ablockS k) newheap) as above_heap.
    assert (listed:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;right;exact member).
    specialize (above_heap listed). change (AddrAS.img_hi<=LibBlkMapA.ab3_addr k) in above_heap;lia. }
  intros [h dx] sx Rx ms (fr' & fc' & floats & u0' & u1' & u2' & v0 & v1'' & v2'' & v3'' & v4'' & v5'' & v6'' & v7'' &
    u3' & u4' & u5' & u6' & final & lib' & same & last & stable).
  exists fr',fc'. split;[exact floats|].
  exists u0',u1',u2',v0,v1'',v2'',v3'',v4'',v5'',v6'',v7'',u3',u4',u5',u6',final,lib'.
  split;[exact same|]. split;[|exact stable].
  eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
  - eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact earlier|exact last].
  - intros a [impossible|hit];tauto.
Qed.
End Error.
