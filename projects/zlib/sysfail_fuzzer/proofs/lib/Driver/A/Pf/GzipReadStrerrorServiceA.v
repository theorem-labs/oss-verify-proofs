(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS StrError GzPathS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzDpostSeqA GzDpostMonoA GzCallA GzCallInstSA
  GzRepsCA GzStackDepthsSA GzOpenSA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA GzipWriteCallsA GzipStrerrorCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipAvailErrorKeepA PublicWriteFrameA GzipReadStrerrorEffectsA
  ErrorStringCallA GzipErrorResultA GzRdOpsNrPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module H := AMalloc_iface.
Module C := GzCallInstSA.
Local Notation wz := (Z_to_bv 64).
Local Notation rep := (GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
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

Theorem diagnose L R m st d lb lib fk entry back sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 error_s8
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc lo B p g :
  let e:=DslZlibS.zt_errno (DState.d_t d) in
  bv_unsigned sp<=ABase.al_top L -> pre depth ticks L R m st d lb lib fk back sp thread fc lo B -> pin m thread ->
  rep m (LibBlkMapA.bmapA (DState.d_blocks d) lib) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) lib) g lib ->
  0<p<2^64 -> GzPathS.gz_path_ok g -> -2^31<=e<2^31 ->
  (forall now u0 u1 u2 ptr b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6,
     evtF psegsAS R (fun mx=>mx=MS (mkR back sp gp thread u0 u1 u2 s0 s1 (wz p) (wz (-1)) ptr b3 b4 b5 b6 b7
       s2 s3 s4 s5 s6 s7 error_s8 s9 s10 s11 u3 u4 u5 u6) fr (wz AddrAS.f_gz_error) fc None now (seg_rom psegsAS))
     (MS (mkR entry sp gp thread u0 u1 u2 s0 s1 ptr b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
       fr (ret_pc entry) fc None now (seg_rom psegsAS))) ->
  impl R (GzOpenSA.gz_error_zA resv g (-1) (Some (StrError.strerror_m e)) d) st
    (GzipErrorResultA.result back sp gp thread s0 s1 s2 s3 s4 s5 s6 s7 error_s8 s9 s10 s11 fr fc L R m d lb lib fk p g (-1) (StrError.strerror_m e) lo B)
    (MS (mkR entry sp gp thread t0 t1 t2 s0 s1 (wz e) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f___interceptor_trampoline_strerror) fc None m (seg_rom psegsAS)).
Proof.
  intros e stack_limit before pinned original owned pos path erange setup.
  pose proof before as [(heap & _ & _ & _ & ceiling & sys & errno & _ & above & inv & rt & glob & _ & _ &
                        (frameR & _ & img & imgsh) & ea_rng) (_ & _ & _ & _ & limit & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & floor).
  pose proof GzRdOpsNrPfA.atop_geoA as (highmem & _). unfold GzCallA.GZA_PAGE in above.
  apply A_zallocA.implMDA_prefix.
  destruct (GzipWriteCallsA.error_cells L R _ _ m heap rt) as (errno_cells & inited).
  destruct pinned as [[tp_low [loc_range [loccell locale]]] [locale0 prefix]].
  eapply evtF_cut.
  { eapply ErrorStringCallA.call_native with (lo:=lo);
      try first [exact erange|exact loccell|exact locale0|exact inv|exact stack|exact inited|exact errno_cells|
        exact img|solve [eapply rng_sub;[exact img|num|num]]|solve [eapply rng_sub;[exact frameR|lia|lia]]|change (HIGHMEM_LO<=lo);lia|unfold depth in *;lia]. }
  intros ms (u0 & u1 & u2 & ptr & v1' & v2' & v3' & v4' & v5' & v6' & v7' & u3 & u4 & u5 & u6 & now &
    -> & low & hi & bytes & changes & writable & intact & stack' & _ & cnt).
  eapply evtF_cut;[apply setup|]. intros ms ->. apply evtF_done.
  assert (pinned:pin m thread) by (exact (conj (conj tp_low (conj loc_range (conj loccell locale))) (conj locale0 prefix))).
  destruct (GzipReadStrerrorEffectsA.restore resv depth ticks L R m now st d lb lib fk back sp fc lo B StrErrorStmtSA.STRERROR_DEPTH_A
    ltac:(num) ltac:(num) before pinned changes writable intact stack' cnt) as (next & pin' & earlier & kept).
  pose proof (GzipAvailErrorKeepA.represented _ lb lib fk p g m now original owned writable kept) as installed.
  pose proof next as [(newheap & _) _].
  eapply ImplAKit.implMDA_mono.
  { eapply GzipStrerrorCallA.diagnose with (e:=e);
      first [exact next|exact pin'|exact installed|exact owned|exact path|exact low|
             exact hi|exact bytes|apply wa_unsigned;lia|lia|reflexivity|idtac].
    intros a hit. destruct (PublicWriteFrameA.w0_errx_blkA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA _ p g lib now a
       installed owned hit) as (k & member & in_range).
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
