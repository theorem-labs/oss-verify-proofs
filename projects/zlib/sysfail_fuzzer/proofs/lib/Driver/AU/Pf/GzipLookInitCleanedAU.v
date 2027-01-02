(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Walk MState Cells ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzPathS SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzCallAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailErrorFrameAU GzipAvailRestoredAU
  GzLookWalkPfAU GzipErrorResultAU LookMemoryErrorAU LookCleanupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzDpostSeqAU GzCallInstSAU GzReadSAUW2 GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitErrorModelAU GzipLookInitErrorReturnAU GzipLookAvailReturnAU
  GzipGetsNativeFetchAU GzipReadRetryFactsAU GzipReadRetryInputAU PublicWriteFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzLookWalkPfAU.
Module F:=GzipAvailFrameAU.
Module Y:=GzipAvailRestoredAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation frame:=112. Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation site:=(wz (AddrAUS.f_gz_look+676+100)).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pin:=(GzCallAU.gz_locale_pinA img AciLocaleSAU.LOCP_SAU).
Local Notation label d lib:=(bmapA (DState.d_blocks d) lib).
Module C:=GzCallInstSAU. Module S:=GzReadSAUW2. Module K:=GzipReadRetryFactsAU.
Local Notation window d lib p g:=(fun a=>gzfpA (label d lib) p g a \/ GzReadP.no_buf a).
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitFailedHandleAU GzipLookInitCellsAU GzipLookInitErrorPostAU.
Section Exit.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre:=(F.pre resv).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Theorem run {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D T L R0 R m0 m st0 st d0 d lb lib fk caller ra sp gp tp fr fc0 fc lo B p g chosen raw_next i o (pad:list byte)
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v2 v3 v4 v5 v7 v8 v9 v10 v11 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  let top:=bv_unsigned sp in let saved:=W.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let clean:=gz_set_next_in chosen g in
  LazyCallRegion.local_to img GzipGetsNativeFetchAU.destination resource ->
  frame+depth<=D -> Z.of_nat (cells_size saved)=frame -> (frame=96 -> v11=s11) -> GzOpenS.GZERROR_TICKS<=T ->
  pre D GzReadP.GZLOOK_TICKS_S L R0 m0 st0 d0 lb lib fk ra sp tp fc0 lo B -> hand m0 d0 lib p g -> resource m0 ghost ->
  F.post D sp tp L R0 lb lib fk (window d0 lib p g) lo m0 st d m lib fc B R ->
  DState.d_blocks d=DState.d_blocks d0 ->
  pre D T L R m st d lb lib fk caller sp tp fc lo B -> pin m tp -> W.glk_st_preAU p m R top lo saved ->
  DrvAgree.magree img (GzipLookInitCellsAU.kept p) m0 m ->
  (forall id k,In id (gz_ownedA g) -> label d0 lib id=Some k ->
       DrvAgree.magree img (fun a=>ab3_addr k<=a<ab3_addr k+ab3_size k) m0 m) ->
  rw_cells img m (p+40) [C4 (wz 0)] -> rw_cells img m (p+48) [C8 (wz i)] -> rw_cells img m (p+56) [C8 (wz o)] ->
  rw_cells img m (p+136) [C8 (wz raw_next)] -> rw_cells img m (p+144) [C4 (wz 0)] -> wr_at img m (p+136) 112 ->
  gz_size g=0 -> GzReadM.gz_rinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g<>COPY -> S.rd_f2sA g d ->
  impl R (lift (LookCleanupAU.report clean) d) st
    (fun r sx Rx last=>let '(ok,h):=fst r in let dx:=snd r in ok=false /\
      GzipLookAvailReturnAU.returned resource ghost D L R0 m0 d0 lb lib fk ra sp gp tp lo B p g
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (-1) h dx sx Rx last /\ S.rd_f2sA h dx /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h)
    (W.glk_msAU AddrAUS.f_gz_error p v2 v3 v4 v5 v7 v8 v9 v10 v11 site gp tp t0 t1 t2
       (wz p) (wz (-4)) (wz AddrAUS.d_gzread____str__5) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top saved clean local deep width kept11 ticks initial original held parent blocks entry locale raw header objects cs ci co cn ca wr
       zero [rh have] msg rd nc file.
  pose proof rh as (mode & _ & [[_ [ei eo]]|[pos _]] & _ & _ & available & _);[|lia].
  assert (avail:gz_avail_in g=0) by lia.
  assert (same:forall id k,label d0 lib id=Some k -> label d lib id=Some k) by (intros;now rewrite blocks).
  pose proof (GzipLookInitFailedHandleAU.rebuild L R (ModelA.psa_m st) m0 m (label d0 lib) lib (DState.d_blocks d) lb lib fk p g chosen raw_next i o
      (proj1 (proj1 entry)) (proj1 (proj1 original)) (proj2 original) zero (GzReadM.gz_rhinv_nostrm g rh zero) mode have avail
      same header objects cs ci co cn ca wr) as repr.
  assert (own:gz_in_heapA (label d lib) clean lib).
  { unfold gz_in_heapA;change (gz_blks clean) with (gz_blks g);rewrite blocks;exact (proj2 original). }
  assert (read:GzReadM.gz_rhinv clean).
  { apply (GzReadRunPf.rhinv_empty3 g clean rh zero);first [reflexivity|exact zero|exact ei|exact eo|exact avail]. }
  exact (GzipLookInitErrorPostAU.run resv resource ghost D T L R0 R m0 m st0 st d0 d lb lib fk caller ra sp gp tp fr fc0 fc lo B p g clean pad
     s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v2 v3 v4 v5 v7 v8 v9 v10 v11 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     local deep width kept11 ticks initial original held parent blocks eq_refl eq_refl entry locale raw repr own read msg rd nc file).
Qed.
End Exit.
