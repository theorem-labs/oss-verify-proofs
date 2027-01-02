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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzOpenSAU GzCallInstSAU GzCallAU GzWriteSAU GzRepsCAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharErrorStateAU GzipRuntimePinAU WriterDirectAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation pc ofs:=(wz (addr! (AddrAUS.f_gzputc+ofs))).
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation whandle:=(GzWriteSAU.gz_whandleAU gd gi).
Local Notation clear g:=(gz_error_m g 0 None None).
Local Notation loc:=AciLocaleSAU.LOCP_SAU.
Local Notation mapping d bs:=(bmapA (DState.d_blocks d) bs).
Section Return.
  Context {rc:runConstT}.
  Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
  Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
  Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
  Local Notation cpost:=(@GzOpenSAU.cpostA rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  Local Notation errorpost:=(@GzOpenSAU.gz_error_postDA rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA gd gi depth).
  Variables resv:list (Z*Z).
  Variables D T lo B p ab c : Z.
  Variables sp gp tp s0 s1 s2 s3 s5 s6 s8 s9 s10 s11:word.
  Variables g:gzst.
  Local Notation term d:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (G_putc_model.putc_cont ab c (clear g)) d).
  Lemma route L R R' m st d LB bs FK fc F d' st' ms' Q :
    0<depth<=D -> (bv_unsigned sp-depth) mod 8=0 -> 0<p -> gz_mode g=GZ_WRITE -> handle m d bs p g ->
    write_prekit44 AI resv D T L R m st d LB bs FK (pc 0x174) sp tp fc lo B ->
    GzipRuntimePinAU.pin psegsAUS loc m tp ->
    errorpost (pc 0x174) sp gp tp s0 s1 s2 s3 (wz p) s5 s6 (wz SHB) s8 s9 s10 s11 F fc L R LB bs FK lo B p g (mapping d bs) m d
      (clear g,d') st' R' ms' ->
    DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d -> DState.d_alloc_n d'=DState.d_alloc_n d ->
    (forall F' fc' m' bs' t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
      write_prekit44 AI resv D T L R' m' st' d' LB bs' FK (pc 0x174) sp tp fc' lo B ->
      GzipRuntimePinAU.pin psegsAUS loc m' tp -> whandle m' d' bs' p (clear g) ->
      cpost D sp tp L R LB bs FK (GzOpenSAU.gz_error_xA (mapping d bs) p g) lo m st' d' m' bs' fc' B R' ->
      GzCallAU.gz_bkeepA d d' bs (GzOpenSAU.gz_error_xA (mapping d bs) p g) -> GzCallAU.gz_lkeepA d d' bs bs' ->
      GzOpenSAU.gz_error_lookup_keepA g d d' ->
      (gz_skip (clear g)=0 -> impl R' (term d') st' Q
        (MS (mkR (pc 0x174) sp gp tp t0 t1 t2 s0 s1 (wz (gz_skip (clear g))) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 (wz p) s5 s6 (wz SHB)
          s8 s9 s10 s11 t3 t4 t5 t6) F' (pc 0x1a4) fc' None m' (seg_rom psegsAUS))) /\
      (gz_skip (clear g)<>0 -> impl R' (term d') st' Q
        (MS (mkR (pc 0x198) sp gp tp t0 t1 t2 s0 s1 (wz p) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 (wz p) s5 s6 (wz SHB)
          s8 s9 s10 s11 t3 t4 t5 t6) F' (wz AddrAUS.f_gz_zero) fc' None m' (seg_rom psegsAUS)))) ->
    impl R' (term d') st' Q ms'.
  Proof.
    intros ROOM ALIGN POS MODE H PRE PIN POST S C TICK K.
    destruct POST as (F' & fc' & FG & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
      m' & bs' & -> & CP & BK & LK & REP & IH & LOOK).
    destruct (CharErrorStateAU.reenter resv D T depth L R R' m st d LB bs FK (pc 0x174) sp tp fc lo B p g st' d' m' bs' fc'
      ROOM ALIGN PRE PIN MODE H S C TICK CP LK REP IH LOOK) as (PRE' & PIN' & H' & FULL).
    destruct (K F' fc' m' bs' t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PRE' PIN' H' FULL BK LK LOOK) as (IDLE & SEEK).
    rewrite (ret_pc_even (addr! (AddrAUS.f_gzputc+0x174))) by (vm_compute;repeat split;congruence).
    apply (WriterDirectAU.gwdA_impl_evt _ R' (term d') st' Q (impl R' (term d') st' Q));[|intros ms E;exact E].
    eapply CharErrorStateAU.seek;[exact POS|exact H'|exact PRE'|intro E;apply evtF_done;exact (IDLE E)|intro E;apply evtF_done;exact (SEEK E)].
  Qed.
End Return.
