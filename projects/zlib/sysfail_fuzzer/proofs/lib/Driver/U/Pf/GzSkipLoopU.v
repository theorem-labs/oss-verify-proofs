(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Exec Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzRunFacts GzRunS GzReadRunPd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipWalkU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
Local Notation wz := (Z_to_bv 64).

 
Definition skf_m (f : nat) (g : gzst) : GH -> SMG (Z * gzst) :=
  fun hk => GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
              (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f g.

Section SkipFetch.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZFETCH_DEPTH_SU : Z.
   
  Hypothesis FETCH : @GzReadSUW.gz_fetch_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       rclientS bmapS gz_defrep gz_infrep GZFETCH_DEPTH_SU.

  #[local] Notation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                               prelro0S).
  #[local] Notation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS).
  #[local] Notation repU := (GzReadP.rep psegsUS gz_defrep gz_infrep).
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

   
  Definition skf_post (d : DS) (m : mem) (LB LBL : list block) (spk tp : word) (lo B p : Z) (g : gzst) (f : nat)
      (rcv : Z) (g' : gzst) (d' : DS) (st' : PState) (m' : mem) (LBL' : list block) (fc' : bv 32) : Prop :=
    cpost spk tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B
    /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
    /\ gz_in_heap (Lof d' LBL') g' (LB ++ LBL')
    /\ GzReadPW2.rd_f2s g' d'
    /\ repU m' (Lof d' LBL') p g' /\ GzReadM.gz_rhinv g' /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
    /\ (gz_how g' = COPY -> gz_avail_in g' = 0)
    /\ GzReadPW2.blk_mkeep g g' (Lof d LBL) (Lof d' LBL')
    /\ GzReadRun.gz_msgok g' /\ GzReadRun.gz_rdWB g'
    /\ ZliftSExitP.zexit_shape d d'
    /\ DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + 5
    /\ (exists gh', skf_m f g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((rcv, g'), gh')
                    /\ DState.d_alloc_n d' = ZHooksS.gs_tick gh')
    /\ (exists kept, GzReadRun.rrelW g (rcv, g') kept).

   
  Lemma skl_fetch_call : forall {Bt : Type} (d : DS) (st : PState) (LB LBL : list block) (m : mem) (p : Z) (g : gzst)
      (f : nat) (k : Z * gzst -> GH -> SMG Bt) (n2 j2 : Z) (own2 : Z * gzst -> list N)
      (R2 : Z * gzst -> Bt -> list N -> Prop) (Q : Bt * DS -> PState -> machine_state -> Prop)
      (spk gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
    (GzReadM.GZ_RD_FUEL <= f)%nat ->
    cpre GZFETCH_DEPTH_SU GzReadPW2.GZFETCH_TICKS_W m st d LB LBL (wz GzSkipWalkU.PC_GSK_FRET) spk tp fc lo B ->
    repU m (Lof d LBL) p g -> gz_in_heap (Lof d LBL) g (LB ++ LBL) ->
    GzHandleSU.gz_ptrU p -> GzReadM.gz_rinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g ->
    GzReadRun.gz_msgok g -> GzReadRun.gz_rdWB g -> (gz_how g = COPY -> gz_avail_in g = 0) ->
    GzBoundS.gz_lowU g -> GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
    GzReadPW2.rd_f2s g d -> (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0) ->
    errno_addr tp mod 4 = 0 -> p < 2 ^ 64 ->
    (forall a kept, GzReadRun.rrelW g a kept -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
    (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (k a)) ->
    (forall rcv g' d' st' m' LBL' fc' (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
       skf_post d m LB LBL spk tp lo B p g f rcv g' d' st' m' LBL' fc' ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (rcv, g')) d') st' Q
         (MS (mkR (wz GzSkipWalkU.PC_GSK_FRET) spk gp tp t0' t1' t2' (wz p) (wz (-1)) (wz rcv) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (ret_pc (wz GzSkipWalkU.PC_GSK_FRET)) fc' None m' (seg_rom psegsUS))) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (skf_m f g hk) (fun a => k a hk)) d) st Q
      (MS (mkR (wz GzSkipWalkU.PC_GSK_FRET) spk gp tp t0 t1 t2 (wz p) (wz (-1)) (wz p) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrUS.f_gz_fetch) fc None m (seg_rom psegsUS)).
  Proof using FETCH.
    intros Bt d st LB LBL m p g f k n2 j2 own2 R2 Q spk gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 F fc lo B FU PRE REP INH PTR RI WQ UI MO WB CP LOW SUM F2S SZ0 EA P64 RUN2 LF2 K.
    pose proof (GzReadRunPd.gz_fetch_runW g f (conj RI MO) (conj WB (conj WQ UI))) as RUN1.
    pose proof F2S as (_ & SW & _).
    destruct (RUN1 (ZHooksS.gs0 d) SW) as (a & gh' & es & E & _ & _ & _ & _ & TK & NTK & _ & _ & _ & HR1).
    destruct a as [rcv g'].
    pose proof PRE as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & ANT & _)).
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (skf_m f g) k d 5 5 n2 j2 (gz_blks g)
              (GzReadRun.rrelW g) own2 R2 st _ Q _ SW RUN1 RUN2 LF2).
    - refine (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 _ d (rcv, g') gh' st _ _ E _).
      refine (FETCH p g a1 a2 f FU d st LB LBL m (wz GzSkipWalkU.PC_GSK_FRET) spk gp tp
                t0 t1 t2 (wz p) (wz (-1)) (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc lo B _ PRE REP INH _ F2S EA _ _).
      + split; [| split; reflexivity]. destruct PTR as (HP0 & _). apply unsigned_lit.
        unfold GzHandleSU.gz_ptrU in *. lia.
      + exact (conj PTR (conj RI (conj WQ (conj UI (conj MO (conj WB (conj CP (conj LOW (conj SUM SZ0))))))))).
      + intros a0 [].
      + intros a0 [].
    - intros [rcv0 g0] d1 s1' ms1 (POST & FA & ZX & TKD & SO').
      cbn [fst snd] in FA. injection FA as -> ->.
      cbv beta iota in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m'
                        & LBL' & -> & GPOST & LK & INH' & F2S' & HQ).
      unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost in HQ.
      destruct HQ as (((REP' & RH') & WQ' & UI' & CP0') & MK & MSG' & WB').
      cbn [fst snd] in *.
      apply (K rcv g' d1 s1' m' LBL' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F').
      assert (ALB : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 5).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        clear - AN0 ANT NTK. unfold GzReadPW2.GZFETCH_TICKS_W in ANT.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      refine (conj GPOST (conj LK (conj INH' (conj F2S' (conj REP' (conj RH' (conj WQ' (conj UI' (conj CP0' (conj MK
               (conj MSG' (conj WB' (conj ZX (conj ALB (conj _ _))))))))))))))).
      + exists gh'. split; [exact E| exact TKD].
      + exists (GzRunS.gz_kept (gz_blks g) es). exact HR1.
  Qed.
End SkipFetch.
