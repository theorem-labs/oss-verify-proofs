(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA GzipFetchLayoutA GzipGetsLayoutNativeFetchA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Cells Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunL GzBoundS GzRunS ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_model gzgets_siteP_loop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzCallA GzReadSAW2 GzWriteSA GzRepsCA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsNativeFetchA GzipGetsFileStepA GzipGetsRefillWalkA
  GzipReadCallFrameA GzipReadFileStartFrameA GzipGetsBufferedEntryA GzipGetcIdleA GzipOpenReturnA
  GzipRuntimePinA GzipReadFrameA GzipFetchCallerFrameA CharNativeRepresentationA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipGetsNativeFetchA.
Module FC := GzipFetchCallerFrameA.
Module S := GzipGetsFileStepA.
Module L := gzgets_siteP_loop.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := GzipGetcIdleA.native_post.
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) lib) p g).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation entry p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  (GzipGetsBufferedEntryA.slots junk p n 3++GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Section Round.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem run D T child AL R m st d lb lib fk ra sp gp tp fc lo B p g n prior old junk fuel passes
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr Q :
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in
  let cells:=entry p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 in
  GzipFetchIndexedA.specification resv child -> GzipFetchLayoutA.required AL fk -> 0<child<=D-176 -> child mod 8=0 -> 4528<=D -> GzReadPW2.GZFETCH_TICKS_W<=T ->
  off+1<n<=32768 -> pre resv D T AL R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  handle m d lib p g -> FC.saved FC.gzgets p m R top lo cells ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m io [CB 32769 old] ->
  0<p<2^64 -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_skip g=0 ->
  (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) -> GzBoundS.gz_lowU g ->
  GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> GzReadSAW2.rd_f2sA g d -> (GzReadM.GZ_RD_FUEL<=fuel)%nat ->
  (forall (failed:bool) h es dx sx Rx mx libx frx fcx next,
    let code:=if failed then -1 else 0 in let tx:=T-Z.of_nat (GzRunS.gz_ntick es) in
    gzgets_siteP_model.gm_PDR g (code,h) (GzRunS.gz_kept (gz_blks g) es) -> gz_skip h=0 -> gz_pos h=gz_pos g ->
    GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es -> Z.of_nat (GzRunS.gz_ntick es)<=GzReadRunL.gz_fetch_nL g (code,h) ->
    F.fresh_blocks d dx -> F.kept_blocks d dx g ->
    DState.d_alloc_n dx=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) -> DState.d_cfg dx=DState.d_cfg d ->
    GzCallA.gz_lkeepA d dx lib libx -> GzReadSAW2.rd_f2sA h dx ->
    post D sp tp AL R lb lib fk (fp d lib p g) lo m sx dx mx libx fcx B Rx ->
    pre resv D tx AL Rx mx sx dx lb libx fk ra sp tp fcx lo B -> handle mx dx libx p h ->
    S.after_refill failed resv D tx AL Rx mx sx dx lb libx fk lo B p h n prior old junk ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 frx fcx next ->
    impl Rx (lift (gzgets_siteP_model.gm_kround fuel n passes left prior g (code,h)) dx) sx Q next) ->
  impl R (lift (L.LM fuel n (S passes) left prior g) d) st Q
    (MS (GzipGetsRefillWalkA.loop_regs p top F.resume gp tp t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
      (wz (io+off)) r6 r7 r8 (wz 0) left t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof.
  intros top off left cells native layout fits aligned depth ticks width parent pinned hand saved prefix array
    pointer mode empty skip fresh low space state fuel_ok next.
  lazymatch goal with |- ?relation _ _ _ _ ?ms => pose (entry_ms:=ms) end.
  destruct saved as (block & (frame & stack & valid & geo & rng) & apart & range).
  eapply (F.round resv R m d lib p g fuel n passes left prior st);try eassumption.
  eapply (GzipGetsLayoutNativeFetchA.call resv D T child AL R m st d lb lib fk ra sp gp tp fc lo B p g fuel);try solve [eassumption|exact (proj1 pinned)].
  intros code h gh es dx sx Rx u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 frx fcx mx libx
    run log relation events cost tick new old_ids code_ok fields pos linear schedule config alloc subcall listed mapped state' hand'.
  set (tx:=T-Z.of_nat (GzRunS.gz_ntick es)).
  destruct (F.frame resv D T child AL R Rx m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fcx n cells
    fits aligned eq_refl ltac:(unfold off in width;lia) parent pinned frame hand subcall schedule config ltac:(lia)) as (saved_cells & post' & io_kept & reenter).
  pose proof parent as [_ (_ & _ & _ & _ & _ & _ & _ & _ & budget & _)].
  destruct (reenter tx ltac:(unfold tx;lia)) as (parent' & pinned').
  pose proof (proj1 subcall) as (growth & valid' & stack' & _ & heap' & _).
  destruct (GzipOpenReturnA.ranges resv 176 D T AL R Rx m st d lb lib fk ra sp tp fc lo B ltac:(lia) parent growth)
    as (_ & _ & _ & image & stack_range).
  assert (wordq:bv_unsigned (wz (top-176))=top-176).
  { apply wa_unsigned. destruct geo as (_ & _ & bound & floor & _).
    change (LayoutA.HIGHMEM_LO<=top-176) in floor.
    assert (0<=LayoutA.HIGHMEM_LO) by (apply Z.leb_le;reflexivity). lia. }
  change (stk psegsAS mx lo (bv_unsigned (wz (top-176)))) in stack'. rewrite wordq in stack'.
  pose proof (GzipReadCallFrameA.status_fields mx _ p h (proj1 (proj1 hand'))) as (_ & block' & _).
  assert (saved':FC.saved FC.gzgets p mx Rx top lo cells).
  { split;[exact block'|]. split;[exact (conj saved_cells (conj stack' (conj valid' (conj geo (conj image stack_range)))))|].
    split;[exact apart|eapply CharNativeRepresentationA.footprint;eassumption]. }
  lazymatch goal with |- ?relation _ _ _ _ ?ms => pose (return_ms:=ms) end.
  assert (owned:F.read_buffer (ms_mem entry_ms) (prior,old)).
  { split;[change (count prior<=32768);unfold off in width;lia|exact (conj prefix array)]. }
  destruct (F.preserve_buffer entry_ms prior old _ io_kept owned return_ms post') as (_ & prefix' & array').
  pose proof (proj1 (proj1 (proj1 (proj1 relation)))) as rh.
  change (GzReadM.gz_rhinv h) in rh. pose proof (proj1 rh) as read. pose proof (GzipReadCallFrameA.have_range h rh) as have.
  rewrite skip in fields.
  assert (which:exists failed:bool, code=if failed then -1 else 0).
  { destruct code_ok as [->| ->];[exists false|exists true];reflexivity. }
  destruct which as [failed ->].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix. eapply evtF_cut.
  - exact (S.after_result failed resv D tx AL Rx mx sx dx lb libx fk lo B p h n prior old junk ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 frx fcx
      depth width read fields (proj1 have) parent' pinned' hand' saved' prefix' array').
  - intros stopped actual. apply evtF_done. eapply (next failed h es dx sx Rx mx libx frx fcx stopped);eassumption.
Qed.
End Round.
