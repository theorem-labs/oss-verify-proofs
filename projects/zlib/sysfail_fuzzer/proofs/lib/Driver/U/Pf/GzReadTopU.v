(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzBoundS GzRunS GzRunFacts GzRdSFuel GzReadFuelSPf GzReadDecompB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzRocDSU GzHandleSU GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadWalkU GzReadLoopInvU GzReadModelFactsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation defrepU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation infrepU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation LOOPM f fuel lenl acc g :=
  (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
               fuel f lenl acc g).
#[local] Abbreviation TURN := GzReadLoopInvU.TURN_stmt.



Lemma rt_cells_nth : forall (segs : list Segment) (m : mem) A (cs : list cell) (k : nat) (c : cell),
  nth_error cs k = Some c -> rw_cells segs m A cs -> rw_cells segs m (A + Z.of_nat (cells_size (firstn k cs))) [c].
Proof.
  intros segs m A cs k c E [[Hwf Hb] Hw].
  destruct (nth_error_split cs k c E) as (l1 & l2 & Ecs & Hl1). subst cs.
  rewrite <- Hl1, firstn_app_exact.
  apply cells_wf_app in Hwf. destruct Hwf as [W1 [Wc W2]].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes] in Hb.
  apply bytes_at_app in Hb. destruct Hb as [_ Hb]. apply bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite cells_bytes_length in Hb by exact W1.
  split; [split; [cbn [cells_wf]; split; [exact Wc| exact I]|]|].
  - cbn [cells_bytes]. rewrite app_nil_r. exact Hb.
  - rewrite cells_size_app in Hw. cbn [cells_size] in Hw |- *.
    apply (InitMem.wr_at_sub segs m A _ _ _ Hw); lia.
Qed.

Lemma rt_skip_cell : forall (m : mem) (L : N -> option block) (p : Z) (g : gzst),
  GzReadP.rep PS defrepU infrepU m L p g -> rw_cells PS m (p + 112) [C8 (Z_to_bv 64 (gz_skip g))].
Proof.
  intros m L p g HREP. unfold GzReadP.rep, GzStateP.gzrep in HREP.
  destruct HREP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & _ & Hc & _).
  assert (E : nth_error (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 22
              = Some (C8 (Z_to_bv 64 (gz_skip g)))) by reflexivity.
  pose proof (rt_cells_nth PS m p _ 22 _ E Hc) as R.
  match type of R with rw_cells _ _ ?A _ => replace A with (p + 112) in R by (cbn; lia) end.
  exact R.
Qed.

Section ReadTopU.
  Context {rc : runConstT}.

  

  Definition RDPOST (m0 : mem) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
      (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (r : (list Z * gzst) * DS) (st' : PState) (ms' : machine_state) : Prop :=
    let '(res, d') := r in
    exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
           (m' : mem) (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (Z.of_nat (length (fst res)))) a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F' (ret_pc ra) fc' None m' (seg_rom PS)
      /\ GzReadLoopInvU.ZCPOSTCU (rc:=rc) sp tp LB LBL0
           (fun a => gzfp (Lof d0 LBL0) p g0 a \/ GzReadP.in_buf b len a) lo m0 st' d' m' LBL' fc' B
      /\ GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d0 d' LBL0 LBL'
      /\ GzStateP.gz_in_heap (Lof d' LBL') (snd res) LBL'
      /\ GzCallP.gz_bkeep d0 d' LBL0 (fun a => gzfp (Lof d0 LBL0) p g0 a)
      /\ (GzReadPW2.rd_hpostW2 PS defrepU infrepU snd p res m' (Lof d' LBL')
          /\ GzReadP.buf_bytes PS b (fst res) m' /\ GzReadPW2.blk_mkeep g0 (snd res) (Lof d0 LBL0) (Lof d' LBL')
          /\ (exists junk, rw_cells PS m' b [CB (Z.to_nat len) junk]) /\ Z.of_nat (length (fst res)) <= len).

   
  Definition ENTRY_AT (m0 m1 : mem) (d0 : DS) (LB LBL0 : list block) (ra sp : word) (lo p : Z) (g0 : gzst) (b len : Z)
      (s0 s1 s2 s3 s4 s5 s6 : word) : Prop :=
    mem_inv PS m1 /\ stk PS m1 lo (bv_unsigned sp + -80)
    /\ GzReadLoopInvU.grd_frameU ra sp s0 s1 s2 s3 s4 s5 s6 m1
    /\ GzReadP.rep PS defrepU infrepU m0 (Lof d0 LBL0) p g0
    /\ GzStateP.gz_in_heap (Lof d0 LBL0) g0 (LB ++ LBL0)
    /\ GzReadM.gz_rhinv g0 /\ GzReadRun.gz_wq g0 /\ GzReadRun.gz_ui g0 /\ GzReadRun.gz_msgok g0 /\ GzReadRun.gz_rdWB g0
    /\ (gz_how g0 = COPY -> gz_avail_in g0 = 0)
    /\ (gz_how g0 <> COPY -> gz_eof g0 <> 0 -> gz_again g0 = 0 \/ gz_avail_in g0 = 0)
    /\ GzBoundS.gz_bndU g0 /\ (gz_size g0 = 0 -> gz_how g0 = LOOK /\ gz_again g0 = 0)
    /\ GzReadPW2.rd_f2s g0 d0
    /\ (exists junk, rw_cells PS m0 b [CB (Z.to_nat len) junk]).

  

  Definition RC_AFTER_MAIN_U : Prop :=
    forall (Dr Tr : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
           (lo B p : Z) (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat),
      GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_HAVE ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_EOF ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_FETCH ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_COPYD ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_GZIPD ->
      GzReadLoopInvU.ZCPREU (rc:=rc) Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 80 <= Dr ->
      Frame.munch [(bv_unsigned sp - 80, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
      (forall (m : mem) (acc : list Z),
         GzReadLoopInvU.BUFR b len m acc -> exists junk, rw_cells PS m b [CB (Z.to_nat len) junk]) ->
      GzReadLoopInvU.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 ->
      (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
         GzRunFacts.gz_runL 7 7 ZHooksD.G0 (LOOPM f f len [] g) (gz_blks g) (fun _ _ => True)) ->
      (forall (m : mem) (d : DS) (LBL : list block) (g : gzst),
         GzReadLoopInvU.RHND LB p m d LBL g -> GzReadLoopInvU.FUELR f len g d) ->
      GzReadLoopInvU.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 ->
      forall ms : machine_state,
        ENTRY_AT m0 m1 d0 LB LBL0 ra sp lo p g0 b len s0 s1 s2 s3 s4 s5 s6 -> 0 < len ->
        GzReadLoopInvU.TICKB d0 (fun hk => ZIface.sbind (LOOPM f f len [] g0 hk) (fun r => GzReadModelFactsU.TAIL len r hk)) d0 ->
        GzReadLoopInvU.MAINMS sp gp tp p s7 s8 s9 s10 s11 ms len b 0 m1 fc0 ->
        implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (LOOPM f f len [] g0 hk) (fun r => GzReadModelFactsU.TAIL len r hk)) d0) st0
          (RDPOST m0 d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.

  Definition RC_AFTER_SKIP_U : Prop :=
    forall (Dr Tr : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
           (lo B p : Z) (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat),
      GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_HAVE ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_EOF ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_FETCH ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_COPYD ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_GZIPD ->
      GzReadLoopInvU.ZCPREU (rc:=rc) Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 80 <= Dr ->
      Frame.munch [(bv_unsigned sp - 80, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
      (forall (m : mem) (acc : list Z),
         GzReadLoopInvU.BUFR b len m acc -> exists junk, rw_cells PS m b [CB (Z.to_nat len) junk]) ->
      GzReadLoopInvU.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 ->
      GzReadLoopInvU.SKIP_OK_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f ->
      (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
         GzRunFacts.gz_runL 7 7 ZHooksD.G0 (LOOPM f f len [] g) (gz_blks g) (fun _ _ => True)) ->
      (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
         GzRunFacts.gz_runL 7 7 ZHooksD.G0 (fun hk => ZIface.sbind (LOOPM f f len [] g hk) (fun r => GzReadModelFactsU.TAIL len r hk))
           (gz_blks g) (fun _ _ => True)) ->
      (forall g : gzst,
         GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => ZIface.sbind (LOOPM f f len [] g hk) (fun r => GzReadModelFactsU.TAIL len r hk))) ->
      (forall (m : mem) (d : DS) (LBL : list block) (g : gzst),
         GzReadLoopInvU.RHND LB p m d LBL g -> GzReadLoopInvU.FUELR f len g d) ->
      GzReadLoopInvU.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 ->
      forall (sf : nat) (ms : machine_state),
        ENTRY_AT m0 m1 d0 LB LBL0 ra sp lo p g0 b len s0 s1 s2 s3 s4 s5 s6 -> 0 < len -> 0 < gz_skip g0 ->
        (GzRdSFuel.GZ_RD_SFUEL g0 <= sf)%nat ->
        GzReadLoopInvU.SKIPMS sp gp tp p b len s7 s8 s9 s10 s11 ms (gz_skip g0) m1 fc0 ->
        GzReadLoopInvU.TICKB d0 (fun hk => ZIface.sbind (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                                         (@GzReadFuel.rd_decomp strerr f) hk sf f g0)
                                          (fun r => GzReadModelFactsU.KSK f len r hk)) d0 ->
        implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                               (@GzReadFuel.rd_decomp strerr f) hk sf f g0)
                                 (fun r => GzReadModelFactsU.KSK f len r hk)) d0) st0
          (RDPOST m0 d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.

  

  Definition RD_PIECES_U : Prop :=
    forall (Dr Tr : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
           (lo B p : Z) (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat),
      GzReadLoopInvU.ZCPREU (rc:=rc) Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 80 <= Dr ->
      Frame.munch [(bv_unsigned sp - 80, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
      GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f ->
      0 <= Tr -> mem_inv PS m1 -> stk PS m1 lo (bv_unsigned sp + -80) ->
      GzStateP.gz_in_heap (Lof d0 LBL0) g0 (LB ++ LBL0) ->
      (forall ma mb : mem, GzCallConcU.gzc_prelro0U ma ->
         (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcU.gzc_prelro0U mb) ->
      TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_HAVE
      /\ TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_EOF
      /\ TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_FETCH
      /\ TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_COPYD
      /\ TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_GZIPD
      /\ GzReadLoopInvU.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
           s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1
      /\ GzReadLoopInvU.SKIP_OK_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
           s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
      /\ GzReadLoopInvU.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
      /\ (forall (m : mem) (acc : list Z),
            GzReadLoopInvU.BUFR b len m acc -> exists junk, rw_cells PS m b [CB (Z.to_nat len) junk])
      /\ (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
            GzRunFacts.gz_runL 7 7 ZHooksD.G0 (LOOPM f f len [] g) (gz_blks g) (fun _ _ => True))
      /\ (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
            GzRunFacts.gz_runL 7 7 ZHooksD.G0
              (fun hk => ZIface.sbind (LOOPM f f len [] g hk) (fun r => GzReadModelFactsU.TAIL len r hk)) (gz_blks g) (fun _ _ => True))
      /\ (forall g : gzst,
            GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => ZIface.sbind (LOOPM f f len [] g hk) (fun r => GzReadModelFactsU.TAIL len r hk)))
      /\ (forall (m : mem) (d : DS) (LBL : list block) (g : gzst),
            GzReadLoopInvU.RHND LB p m d LBL g -> GzReadLoopInvU.FUELR f len g d).

   
  Definition GZ_READ_U : Prop :=
    @GzReadSUW.gz_read_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU defrepU infrepU GzRocDSU.GZREAD_DEPTH_U.

   
  Definition RD_LEN0_U : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 = len -> 0 <= len <= GzReadM.GZ_RD_LEN_MAX -> len = 0 ->
      forall f sf : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      @GzReadPW2.rd_contractBKDB rc DUSImg.psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
        GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
        GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU defrepU infrepU _
        GzRocDSU.GZREAD_DEPTH_U GzReadPW2.GZREAD_TICKS_W AddrUS.f_gz_read
        (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f sf f len g)
        (fun r => Z.of_nat (length (fst r))) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ GzBoundS.gz_bndU g
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (GzReadPW2.rd_f2s g)
        (fun m L tp => errno_addr tp mod 4 = 0 /\ GzReadP.buf_pre DUSImg.psegsUS AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU p g b len m L tp
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) /\ 0 < b
           /\ (forall m1 m2 : mem, GzCallConcU.gzc_prelro0U m1 ->
                 (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m2 x = m1 x) -> GzCallConcU.gzc_prelro0U m2))
        (GzReadP.in_buf b len) (fun r => snd r)
        (fun r L m' L' => @GzReadPW2.rd_hpostW2 DUSImg.psegsUS defrepU infrepU _ snd p r m' L'
           /\ GzReadP.buf_bytes DUSImg.psegsUS b (fst r) m' /\ GzReadPW2.blk_mkeep g (snd r) L L'
           /\ (exists junk, rw_cells DUSImg.psegsUS m' b [CB (Z.to_nat len) junk]) /\ Z.of_nat (length (fst r)) <= len).

   
  Lemma rt_entryf : forall (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word) (fc : bv 32)
      (lo B p : Z) (g : gzst) (b len : Z) (f : nat),
    GzReadLoopInvU.ZCPREU (rc:=rc) GzRocDSU.GZREAD_DEPTH_U GzReadPW2.GZREAD_TICKS_W m st d LB LBL ra sp tp fc lo B ->
    GzReadP.rep PS defrepU infrepU m (Lof d LBL) p g ->
    GzStateP.gz_in_heap (Lof d LBL) g (LB ++ LBL) -> GzHandleSU.gz_ptrU p ->
    0 <= len <= GzReadM.GZ_RD_LEN_MAX -> 0 < len -> (GzReadM.GZ_RD_FUEL <= f)%nat -> 0 < b ->
    GzReadP.buf_pre DUSImg.psegsUS AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU p g b len m (Lof d LBL) tp ->
    (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) ->
    (forall a, GzReadP.in_buf b len a ->
       (a < bv_unsigned sp - GzRocDSU.GZREAD_DEPTH_U \/ bv_unsigned sp <= a) /\ a < B) ->
    (forall a, GzReadP.in_buf b len a -> GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned sp) a) ->
    GzReadLoopInvU.ENTRYF GzRocDSU.GZREAD_DEPTH_U d LB LBL sp tp lo B p g b len f.
  Proof using Type.
    intros m st d LB LBL ra sp tp fc lo B p g b len f PRE HREP HIH HPT HLEN HLP HF Hb0 HBP HTLS HW HRC.
    pose proof PRE as (DP & XP).
    destruct DP as (RH & _ & _ & _ & HSPB & SYSP & _ & _ & HAT & _).
    destruct SYSP as (_ & STK & HLOD & MI & _ & _).
    destruct XP as (_ & _ & _ & _ & HB47 & _ & _ & _ & _ & HT31 & _).
    destruct HBP as (_ & HAP).
    destruct HPT as (HP0 & HP8).
    pose proof (@ATOP_lo rc) as AL.
    assert (HIMG : AddrUS.img_hi <= ATOP).
    { eapply Z.le_trans; [|exact AL]. apply Z.leb_le. vm_compute. reflexivity. }
    assert (HD80 : 80 <= GzRocDSU.GZREAD_DEPTH_U) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (HSB : p + 248 <= ATOP).
    { pose proof HREP as HREP0. unfold GzReadP.rep, GzStateP.gzrep in HREP0.
      destruct HREP0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & Hself & _).
      destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k0 RH Hin) as (_ & _ & HBk). lia. }
    split; [exact HP0|]. split; [exact HP8|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [exact HLEN|]. split; [exact Hb0|].
    split.
    { assert (HL : GzReadP.in_buf b len (b + len - 1)) by (unfold GzReadP.in_buf; lia).
      pose proof (proj2 (HW _ HL)). lia. }
    split; [intros a Ha Hp; exact (proj1 (HAP a Ha) (or_introl Hp))|].
    split; [intros a Ha; exact (proj2 (HAP a Ha))|].
    split; [exact HTLS|]. split; [exact HRC|].
    split; [intros a Ha; exact (proj1 (HAP a Ha))|].
    split; [exact HF|].
    split; [apply Z.leb_le; vm_compute; reflexivity|].
    split; [apply Z.leb_le; vm_compute; reflexivity|].
    split; [apply Z.leb_le; vm_compute; reflexivity|].
    split; [apply Z.leb_le; vm_compute; reflexivity|].
    split; [apply Z.leb_le; vm_compute; reflexivity|].
    split.
    { intros a Ha (H1 & H2).
      destruct (HRC a Ha) as [H|[[Hs _]|(k & Hk & Hr)]].
      - lia.
      - lia.
      - pose proof (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k RH Hk) as (_ & _ & HBk). lia. }
    split; [exact HT31|].
    intros a Ha. exact (proj2 (HW a Ha)).
  Qed.

   
  Lemma rt_tickb : forall (A : Type) (mr : GH -> SMG A) (d : DS) (own : list N) (R : A -> list N -> Prop),
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 mr own R ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> 0 <= DState.d_alloc_n d ->
    DState.d_alloc_n d + GzReadPW2.GZREAD_TICKS_W < 2^31 ->
    GzReadLoopInvU.TICKB d mr d.
  Proof using Type.
    intros A mr d own R H SW HA0 HT.
    destruct (H (ZHooksS.gs0 d) SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & R0).
    cbn [ZHooksS.gs0 ZHooksS.gs_tick] in T.
    exists a, gh'. split; [exact E|].
    unfold GzReadPW2.GZREAD_TICKS_W in HT.
    assert (ET : ZHooksS.gs_tick gh' = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite T. unfold GzRunFacts.gz_tick_end.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; lia. }
    rewrite ET. unfold GzReadP.GZREAD_TICKS_S. lia.
  Qed.

   
  Theorem gz_read_topU : RD_PIECES_U -> RC_AFTER_MAIN_U -> RC_AFTER_SKIP_U -> RD_LEN0_U ->
    GzReadDecompB.gz_decomp_user_runPdL_stmtB -> GzReadDecompB.gz_decomp_user_runPdS_stmtB ->
    GZ_READ_U.
  Proof.
    intros HPC HAM HAS HL0 HDUL HDUS. unfold GZ_READ_U, GzReadSUW.gz_read_stmtSUW2.
    intros p g a1 a2 b len Ha1 Ha2 HLEN f sf HF HSF.
    destruct (Z.eq_dec len 0) as [EL0|NL0].
    - exact (HL0 p g a1 a2 b len Ha1 Ha2 HLEN EL0 f sf HF HSF).
    - assert (HLP : 0 < len) by lia.
      unfold GzReadPW2.rd_contractBKDB, GzReadPW2.rdo_contractBKDB.
      intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1x a2x a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep HIH Hh Hd Hx HW HC.
      destruct Hargs as (Ha0 & -> & ->).
      destruct Hh as (HPT & HRI & HWQ & HUI & HMO & HWB & HCP & HEA & HBND & HSZ).
      destruct Hx as (HE4 & HBP & HTLS & Hb0 & HPRL).
      assert (HD80 : 80 <= GzRocDSU.GZREAD_DEPTH_U) by (apply Z.leb_le; vm_compute; reflexivity).
      assert (HTr0 : 0 <= GzReadPW2.GZREAD_TICKS_W) by (unfold GzReadPW2.GZREAD_TICKS_W; lia).
      pose proof (rt_entryf m st d LB LBL ra sp tp fc lo B p g b len f Hpre Hrep HIH HPT HLEN HLP HF Hb0 HBP HTLS HW HC)
        as HEN.
      assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
      assert (Ea1 : a1 = Z_to_bv 64 b) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned).
      assert (Ea2 : a2 = Z_to_bv 64 len) by (rewrite <- Ha2; symmetry; apply Z_to_bv_bv_unsigned).
      rewrite Ea0, Ea1, Ea2. clear Ea0 Ea1 Ea2.
       
      pose proof (rt_skip_cell m (Lof d LBL) p g Hrep) as HSKC.
      pose proof Hpre as (DP & XP).
      destruct DP as (_ & _ & _ & _ & HSPB & SYSP & _).
      destruct SYSP as (_ & STK & HLOD & MI & _).
      destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & HAL0 & HT31 & _).
      pose proof HEN as HEN0. destruct HEN0 as (_ & _ & E3 & _ & E5 & E6 & _ & _ & E9 & _).
      pose proof HPT as (HP0' & HP8').
      assert (HL64 : 0 < len < 2^64) by (unfold GzReadM.GZ_RD_LEN_MAX in HLEN; lia).
      pose proof Hd as (_ & SW & _).
       
      assert (RUN : GzRunFacts.gz_runL 8 8 ZHooksD.G0
                      (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                   (@GzReadFuel.rd_decomp strerr f) hk f sf f len g)
                      (gz_blks g) (GzReadRun.rrelW g)).
      { apply (GzReadRunW2Pf.gz_read_runW2 HDUL HDUS g f sf len);
          [unfold GzReadM.GZ_RD_LEN_MAX in HLEN; lia | exact (conj HRI HMO) | exact (conj HWB (conj HWQ HUI))]. }
      pose proof (rt_tickb _ _ d _ _ RUN SW HAL0 HT31) as TB.
      assert (EL : (len =? 0) = false) by (apply Z.eqb_neq; exact NL0).
      unfold GzReadM.gz_read_m in TB |- *. rewrite EL in TB |- *.
       
      match goal with
      | |- implM ?ps ?M ?st0 ?Q (MS (mkR ?x1 ?x2 ?x3 ?x4 ?x5 ?x6 ?x7 ?x8 ?x9 ?x10 ?x11 ?x12 ?x13 ?x14 ?x15 ?x16 ?x17 ?x18
                                          ?x19 ?x20 ?x21 ?x22 ?x23 ?x24 ?x25 ?x26 ?x27 ?x28 ?x29 ?x30 ?x31)
                                     ?F0 ?pc ?fc0 ?o ?mm ?rom) =>
          replace (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                           x27 x28 x29 x30 x31) F0 pc fc0 o mm rom)
            with (MS (mkR x1 (Z_to_bv 64 (bv_unsigned x2)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F0 pc fc0 o mm rom)
            by (rewrite Z_to_bv_bv_unsigned; reflexivity)
      end.
      destruct (Z.eq_dec (gz_skip g) 0) as [ES|NS].
      +  
        assert (EK : (gz_skip g =? 0) = true) by (apply Z.eqb_eq; exact ES).
        rewrite EK in TB |- *. rewrite ES in HSKC.
        assert (EV : evt PS
          (fun ms' => exists (m1 : mem) (j : list byte),
             Frame.munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 /\ Frame.wmono PS m m1 /\ mem_inv PS m1
             /\ stk PS m1 lo (bv_unsigned sp + -80)
             /\ rw_cells PS m1 (bv_unsigned sp + -80) [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
             /\ GzReadLoopInvU.MAINMS sp gp tp p s7 s8 s9 s10 s11 ms' len b 0 m1 fc)
          (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 b) (Z_to_bv 64 len)
                   a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 AddrUS.f_gz_read) fc None m (seg_rom PS))).
        { eapply (GzReadWalkU.gr_pro _ (bv_unsigned sp) lo p len b 0 m F fc ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 MI STK ltac:(lia) HP0' ltac:(lia) HP8' HL64 ltac:(lia)
                    ltac:(lia) ltac:(lia) HSKC).
          intros m1 j MU WM MI1 ST1 FR1.
          apply GzReadWalkU.gr_40z. apply GzReadWalkU.gr_54. apply evt_done.
          exists m1, j. split; [exact MU|]. split; [exact WM|]. split; [exact MI1|]. split; [exact ST1|].
          split; [exact FR1|].
          exists F, ra, t0, t1, t2, (Z_to_bv 64 0), (Z_to_bv 64 b), (Z_to_bv 64 len), a3, a4, a5, a6, a7, t3, t4, t5, t6.
          reflexivity. }
        eapply implM_evt; [exact EV|].
        intros ms' (m1 & j & MU & WM & MI1 & ST1 & FR1 & HMS).
        destruct (HPC GzRocDSU.GZREAD_DEPTH_U GzReadPW2.GZREAD_TICKS_W m st d LB LBL ra sp gp tp fc lo B p g b len
                    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f Hpre HD80 MU WM HEN HTr0 MI1 ST1 HIH HPRL)
          as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13).
        apply (HAM GzRocDSU.GZREAD_DEPTH_U GzReadPW2.GZREAD_TICKS_W m st d LB LBL ra sp gp tp fc lo B p g b len
                 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f HEN P1 P2 P3 P4 P5 Hpre HD80 MU WM P9 P6 P10 P13 P8 ms').
        * exact (conj MI1 (conj ST1 (conj (ex_intro _ j FR1) (conj Hrep (conj HIH (conj HRI (conj HWQ (conj HUI
                   (conj HMO (conj HWB (conj HCP (conj HEA (conj HBND (conj HSZ (conj Hd (proj1 HBP)))))))))))))))).
        * exact HLP.
        * exact TB.
        * exact HMS.
      +  
        assert (EK : (gz_skip g =? 0) = false) by (apply Z.eqb_neq; exact NS).
        rewrite EK in TB |- *.
        assert (HSK : 0 < gz_skip g < 2^63).
        { destruct HRI as (_ & _ & _ & HHV & _ & _ & _ & HS0 & _).
          destruct HBND as ((_ & HL2) & HSUM). unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in HSUM. lia. }
        assert (EV : evt PS
          (fun ms' => exists (m1 : mem) (j : list byte),
             Frame.munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 /\ Frame.wmono PS m m1 /\ mem_inv PS m1
             /\ stk PS m1 lo (bv_unsigned sp + -80)
             /\ rw_cells PS m1 (bv_unsigned sp + -80) [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
             /\ GzReadLoopInvU.SKIPMS sp gp tp p b len s7 s8 s9 s10 s11 ms' (gz_skip g) m1 fc)
          (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 b) (Z_to_bv 64 len)
                   a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 AddrUS.f_gz_read) fc None m (seg_rom PS))).
        { eapply (GzReadWalkU.gr_pro _ (bv_unsigned sp) lo p len b (gz_skip g) m F fc ra gp tp t0 t1 t2 s0 s1 a3 a4 a5
                    a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 MI STK ltac:(lia) HP0' ltac:(lia) HP8' HL64
                    ltac:(lia) ltac:(lia) ltac:(lia) HSKC).
          intros m1 j MU WM MI1 ST1 FR1.
          apply evt_done.
          exists m1, j. split; [exact MU|]. split; [exact WM|]. split; [exact MI1|]. split; [exact ST1|].
          split; [exact FR1|].
          exists F, ra, t0, t1, t2, s1, a3, a4, a5, a6, a7, s4, s5, s6, t3, t4, t5, t6.
          reflexivity. }
        eapply implM_evt; [exact EV|].
        intros ms' (m1 & j & MU & WM & MI1 & ST1 & FR1 & HMS).
        destruct (HPC GzRocDSU.GZREAD_DEPTH_U GzReadPW2.GZREAD_TICKS_W m st d LB LBL ra sp gp tp fc lo B p g b len
                    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f Hpre HD80 MU WM HEN HTr0 MI1 ST1 HIH HPRL)
          as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13).
        apply (HAS GzRocDSU.GZREAD_DEPTH_U GzReadPW2.GZREAD_TICKS_W m st d LB LBL ra sp gp tp fc lo B p g b len
                 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f HEN P1 P2 P3 P4 P5 Hpre HD80 MU WM P9 P6 P7 P10 P11 P12 P13 P8
                 sf ms').
        * exact (conj MI1 (conj ST1 (conj (ex_intro _ j FR1) (conj Hrep (conj HIH (conj HRI (conj HWQ (conj HUI
                   (conj HMO (conj HWB (conj HCP (conj HEA (conj HBND (conj HSZ (conj Hd (proj1 HBP)))))))))))))))).
        * exact HLP.
        * lia.
        * exact HSF.
        * exact HMS.
        * exact TB.
  Qed.
End ReadTopU.
