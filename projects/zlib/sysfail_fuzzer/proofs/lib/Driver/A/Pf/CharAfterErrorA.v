(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzOpenSA GzCallInstSA GzCallA GzWriteSA GzRepsCA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharErrorStateA GzipRuntimePinA WriterDirectA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation pc ofs:=(wz (addr! (AddrAS.f_gzputc+ofs))).
Local Notation gd:=GzRepsCA.gz_defrepCA.
Local Notation gi:=GzRepsCA.gz_infrepCA.
Local Notation handle:=(GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation whandle:=(GzWriteSA.gz_whandleA gd gi).
Local Notation clear g:=(gz_error_m g 0 None None).
Local Notation loc:=AciLocaleSA.LOCP_SA.
Local Notation mapping d bs:=(bmapA (DState.d_blocks d) bs).
Section Return.
  Context {rc:runConstT}.
  Local Notation AI:=(@AInstanceFSA.AI_SA rc).
  Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
  Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
  Local Notation cpost:=(@GzOpenSA.cpostA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  Local Notation errorpost:=(@GzOpenSA.gz_error_postDA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA gd gi depth).
  Variables resv:list (Z*Z).
  Variables D T lo B p ab c : Z.
  Variables sp gp tp s0 s1 s2 s3 s5 s6 s8 s9 s10 s11:word.
  Variables g:gzst.
  Local Notation term d:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (G_putc_model.putc_cont ab c (clear g)) d).
  Lemma route L R R' m st d LB bs FK fc F d' st' ms' Q :
    0<depth<=D -> (bv_unsigned sp-depth) mod 8=0 -> 0<p -> gz_mode g=GZ_WRITE -> handle m d bs p g ->
    write_prekit44 AI resv D T L R m st d LB bs FK (pc 0x16c) sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS loc m tp ->
    errorpost (pc 0x16c) sp gp tp s0 s1 s2 s3 (wz p) s5 s6 (wz SHB) s8 s9 s10 s11 F fc L R LB bs FK lo B p g (mapping d bs) m d
      (clear g,d') st' R' ms' ->
    DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d -> DState.d_alloc_n d'=DState.d_alloc_n d ->
    (forall F' fc' m' bs' t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
      write_prekit44 AI resv D T L R' m' st' d' LB bs' FK (pc 0x16c) sp tp fc' lo B ->
      GzipRuntimePinA.pin psegsAS loc m' tp -> whandle m' d' bs' p (clear g) ->
      cpost D sp tp L R LB bs FK (GzOpenSA.gz_error_xA (mapping d bs) p g) lo m st' d' m' bs' fc' B R' ->
      GzCallA.gz_bkeepA d d' bs (GzOpenSA.gz_error_xA (mapping d bs) p g) -> GzCallA.gz_lkeepA d d' bs bs' ->
      GzOpenSA.gz_error_lookup_keepA g d d' ->
      (gz_skip (clear g)=0 -> impl R' (term d') st' Q
        (MS (mkR (pc 0x16c) sp gp tp t0 t1 t2 s0 s1 (wz (gz_skip (clear g))) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 (wz p) s5 s6 (wz SHB)
          s8 s9 s10 s11 t3 t4 t5 t6) F' (pc 0x19c) fc' None m' (seg_rom psegsAS))) /\
      (gz_skip (clear g)<>0 -> impl R' (term d') st' Q
        (MS (mkR (pc 0x190) sp gp tp t0 t1 t2 s0 s1 (wz p) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 (wz p) s5 s6 (wz SHB)
          s8 s9 s10 s11 t3 t4 t5 t6) F' (wz AddrAS.f_gz_zero) fc' None m' (seg_rom psegsAS)))) ->
    impl R' (term d') st' Q ms'.
  Proof.
    intros ROOM ALIGN POS MODE H PRE PIN POST S C TICK K.
    destruct POST as (F' & fc' & FG & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
      m' & bs' & -> & CP & BK & LK & REP & IH & LOOK).
    destruct (CharErrorStateA.reenter resv D T depth L R R' m st d LB bs FK (pc 0x16c) sp tp fc lo B p g st' d' m' bs' fc'
      ROOM ALIGN PRE PIN MODE H S C TICK CP LK REP IH LOOK) as (PRE' & PIN' & H' & FULL).
    destruct (K F' fc' m' bs' t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PRE' PIN' H' FULL BK LK LOOK) as (IDLE & SEEK).
    rewrite (ret_pc_even (addr! (AddrAS.f_gzputc+0x16c))) by (vm_compute;repeat split;congruence).
    apply (WriterDirectA.gwdA_impl_evt _ R' (term d') st' Q (impl R' (term d') st' Q));[|intros ms E;exact E].
    eapply CharErrorStateA.seek;[exact POS|exact H'|exact PRE'|intro E;apply evtF_done;exact (IDLE E)|intro E;apply evtF_done;exact (SEEK E)].
  Qed.
End Return.
