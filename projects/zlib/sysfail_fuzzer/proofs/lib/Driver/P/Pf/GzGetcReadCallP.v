(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzRunFacts GzReadM GzReadRun GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzRdSFuel SysState GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzErrNullP GzReadP TrampSysStmt ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem Cells.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation PS := DPSImg.psegsS.
#[local] Abbreviation SB := AddrPS.d_fabsent.

Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
Local Ltac peel_conj H :=
  lazymatch type of H with
  | ?A /\ ?B => split; [first [exact (proj1 H) | cbn; left; reflexivity]
                       | let H2 := fresh "H" in pose proof (proj2 H) as H2; peel_conj H2]
  | _ => first [exact H | cbn; left; reflexivity]
  end.

                                                                                                                            
                      
Lemma gzgetc_glue_hpre : forall g,
  GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
  /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
  /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
  /\ GzBoundS.gz_bndU g
  /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0) ->
  let g1 := gz_set_errmsg Z_OK GzNoMsg g in
  GzReadM.gz_rhinv g1 /\ GzReadRun.gz_wq g1 /\ GzReadRun.gz_ui g1 /\ GzReadRun.gz_msgok g1 /\ GzReadRun.gz_rdWB g1
  /\ (GzStateS.gz_how g1 = GzStateS.COPY -> GzStateS.gz_avail_in g1 = 0)
  /\ (GzStateS.gz_how g1 <> GzStateS.COPY -> GzStateS.gz_eof g1 <> 0 -> GzStateS.gz_again g1 = 0 \/ GzStateS.gz_avail_in g1 = 0)
  /\ GzBoundS.gz_bndU g1
  /\ (GzStateS.gz_size g1 = 0 -> GzStateS.gz_how g1 = GzStateS.LOOK /\ GzStateS.gz_again g1 = 0).
Proof.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) g1.
  split; [unfold GzReadM.gz_rhinv in H1 |- *; peel_conj H1|].
  split; [exact H2|]. split; [exact H3|]. split; [intros _; reflexivity|].
  split; [exact H5|]. split; [exact H6|]. split; [exact H7|]. split; [exact H8| exact H9].
Qed.

Lemma gzgetc_glue_f2s : forall g d d1, GzReadPW2.rd_f2s g d ->
  DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
  DslZlibS.zt_errno (DState.d_t d1) = DslZlibS.zt_errno (DState.d_t d) ->
  GzReadPW2.rd_f2s (gz_set_errmsg Z_OK GzNoMsg g) d1.
Proof.
  intros g d d1 (F2 & SW & ER) E EE. unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2 in *. rewrite E, EE.
  split; [exact F2|]. split; [exact SW| exact ER].
Qed.

Section GzGetcReadCall.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZREAD_DEPTH_S : Z.

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation strerr := StrError.strerror_m.

  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT PS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis BMAPIN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_ABOVE : forall m1 m2 : mem, prelro0S m1 -> (forall x : word, bv_unsigned x < ATOP -> m2 x = m1 x) ->
    prelro0S m2.
                                              
  Hypothesis HGREAD : @GzReadPW2.gz_read_stmtPW2 rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_read GZREAD_DEPTH_S.

  Lemma bmap_belowR : forall st LB LBL m bl b k, RHEAP st (LB ++ LBL) m -> bmapS bl LBL b = Some k ->
    0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP.
  Proof using BMAPIN GZ_RHEAP_BELOW.
    intros st LB LBL m bl b k H Hk.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k H (in_or_app _ _ _ (or_intror (BMAPIN _ _ _ _ Hk)))) as (A0 & S0 & A1).
    lia.
  Qed.

                                               
  Lemma gzfp_below : forall st LB LBL m bl p g a, RHEAP st (LB ++ LBL) m ->
    blk_is (bmapS bl LBL) (gz_self g) p 248 -> GzStateP.gzfp (bmapS bl LBL) p g a -> a < ATOP.
  Proof using BMAPIN GZ_RHEAP_BELOW.
    intros st LB LBL m bl p g a H (kS & LkS & AkS & SkS) [Ha|(b & k & _ & _ & Lk & Hk)].
    - destruct (bmap_belowR st LB LBL m bl _ _ H LkS) as (K0 & K1). lia.
    - destruct (bmap_belowR st LB LBL m bl _ _ H Lk) as (K0 & K1). lia.
  Qed.

                                                   
  Lemma not_xsys_above : forall tp a, tp = Z_to_bv 64 RATPS -> ATOP <= a -> ~ GzCallP.gz_xsys SB sched_fp tp a.
  Proof using GZ_SCHED_BELOW TLSB0.
    intros tp a -> Ha. pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.GZ_TLS_BELOW in TLSB0.
    unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
    intros [H|[H|H]]; [lia| lia|]. pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.

                                                                                            
  Lemma keep_above : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> bv_unsigned sp' <= S ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GzCallP.gz_xsys SB sched_fp tp a) ->
    rw_cells PS m1 S cs -> rw_cells PS m2 S cs.
  Proof using GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs ((_ & _ & _ & _ & _ & RP & _) & _) HS HX C.
    apply (DrvAgree.rw_cells_magree PS (fun a => rclientS (LB ++ LBL) (bv_unsigned sp') a
             /\ ~ (X a \/ GzCallP.gz_xsys SB sched_fp tp a)) m1 m2 S cs); [| exact C|].
    - intros a Ha [Hc Hx]. exact (GZ_RPRES_CLIENT _ _ _ m1 m2 a RP Ha Hc Hx).
    - intros a Ha. split; [apply GZ_RCLIENT_ABOVE; lia|].
      intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.

  Lemma cb1_one : forall (m : mem) A js, rw_cells PS m A [CB 1 js] -> exists j, js = [j].
  Proof using.
    intros m A js ((W & _) & _). cbn in W. destruct W as (W & _).
    destruct js as [|j [|j' js]]; cbn in W; try discriminate. exists j. reflexivity.
  Qed.

  Lemma cb1_c1 : forall (m : mem) A j, rw_cells PS m A [CB 1 [j]] -> rw_cells PS m A [C1 j].
  Proof using.
    intros m A j ((W & B) & WR). split; [split; [cbn; auto| exact B]| exact WR].
  Qed.

                                                                                         
  Theorem gzgetc_read_callP : forall (f sf : nat) (nr jr : Z) (ownr : list N) (Rr : list Z * gzst -> list N -> Prop)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo Bt q p : Z) (g : gzst) (j0 : list byte) (j1 : byte) (s0c rac : word)
      (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop),
    0 <= GZREAD_DEPTH_S ->
                                                                    
    cpre GZREAD_DEPTH_S GzReadPW2.GZREAD_TICKS_W m st d LB LBL (Z_to_bv 64 (AddrPS.f_gzgetc + 156)) (Z_to_bv 64 (q - 32))
      tp fc lo Bt ->
    0 <= q < 2^64 -> q <= Bt -> bv_unsigned sp = q - 32 ->
                                                                             
    rw_cells PS m (q - 32) [CB 15 j0] -> rw_cells PS m (q - 17) [CB 1 [j1]] -> rw_cells PS m (q - 16) [C8 s0c; C8 rac] ->
                                                                          
    bv_unsigned a0 = p ->
    GzReadP.rep PS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    gz_have g = 0 ->
    GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
    /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
    /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
    /\ GzBoundS.gz_bndU g
    /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0) ->
    GzReadPW2.rd_f2s g d ->
    (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
                                               
    GzRunFacts.gz_runL nr jr ZHooksD.G0
      (fun hk => GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                   hk f sf f 1 g) ownr Rr ->
    (forall a kept, Rr a kept -> Forall (fun b => 0 <= b < 256) (fst a)) ->
                                       
    (forall (res : list Z * gzst) (d2 : DS) (st2 : PState) (m2 : mem) (LBL2 : list block) (F2 : bvmap 5 word) (fc2 : bv 32)
            (t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (j1' : byte),
       cpost (Z_to_bv 64 (q - 32)) tp LB LBL
         (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.in_buf (q - 17) 1 a) lo m st2 d2 m2 LBL2 fc2 Bt ->
       GzCallP.gz_lkeep bmapS d d2 LBL LBL2 ->
       GzReadPW2.rd_hpostW2 PS gz_defrep gz_infrep snd p res m2 (bmapS (DState.d_blocks d2) LBL2) ->
       GzReadP.buf_bytes PS (q - 17) (fst res) m2 ->
       GzReadPW2.blk_mkeep g (snd res) (bmapS (DState.d_blocks d) LBL) (bmapS (DState.d_blocks d2) LBL2) ->
       rw_cells PS m2 (q - 32) [CB 15 j0] -> rw_cells PS m2 (q - 17) [CB 1 [j1']] -> rw_cells PS m2 (q - 16) [C8 s0c; C8 rac] ->
       (exists kept, Rr res kept) ->
       DState.d_sched32 d2 = DState.d_sched32 d -> DState.d_cfg d2 = DState.d_cfg d ->
       Q ((match fst res with b :: _ => b | [] => -1 end, snd res), d2) st2
         (MS (mkR rac (Z_to_bv 64 q) gp tp t0' t1' t2' s0c s1 (Z_to_bv 64 (match fst res with b :: _ => b | [] => -1 end))
                  (Z_to_bv 64 (match fst res with b :: _ => b | [] => -1 end)) a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3' t4' t5' t6')
             F2 (ret_pc rac) fc2 None m2 (seg_rom PS))) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind
                   (GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                      hk f sf f 1 g)
                   (fun r => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gzgetc + 96)) fc None m (seg_rom PS)).
  Proof using BMAPIN GZ_PRELRO_ABOVE GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW GZ_RPRES_CLIENT GZ_SCHED_BELOW HGREAD TLSB0.
    intros f sf nr jr ownr Rr m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo Bt q p g j0 j1 s0c rac Q
           D0 CPR Q64 QB HSP FR0 FRB FRS Ha0 REP IH HV0 HPRE F2S HF HSF RLr RB CONT.
                     
    pose proof (GzErrNullP.word_range a0 p Ha0) as PR. pose proof (GzErrNullP.word_of_unsigned a0 p Ha0) as A0. subst a0.
    pose proof (GzErrNullP.word_of_unsigned sp (q - 32) HSP) as SP0. subst sp.
    pose proof CPR as CPR'.
    destruct CPR' as ((HRH & _ & _ & _ & _ & (_ & _ & LOD & _ & _ & _) & _ & _ & HATOP & _) & (HTP & _)).
    rewrite HSP in LOD.
    pose proof REP as REP'. unfold GzReadP.rep, gzrep in REP'.
    destruct REP' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & BIS & Hc & L1 & L2 & L3 & L4 & _).
    assert (FATOP : ATOP <= q - 32) by lia.
    pose proof (@ATOP_lo rc) as HAL.
                            
    destruct F2S as (F2 & SW & ER).
    pose (m1 := fun hk : GH => GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                 (@GzReadFuel.rd_decomp strerr f) hk f sf f 1 g).
    pose proof (RLr (ZHooksS.gs0 d) SW) as (ar & gr & esr & E1 & _ & S1 & C1 & _ & _ & _ & _ & _ & _ & HRr).
    change (m1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (ar, gr)) in E1.
    pose proof (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 m1 d ar gr E1) as LV.
    destruct gr as [t1r sc1 cf1 sy1 er1 lg1].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs0] in S1, C1. subst sc1 cf1.
    apply (GzErrNullP.zseq_cps m1
             (fun r hk => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end)
             d ar t1r sy1 er1 lg1
             (match fst ar with b :: _ => b | [] => -1 end, snd ar) t1r sy1 er1 [] st Q _ E1).
    { intros l. destruct (fst ar); reflexivity. }
    eapply implM_mono.
    { eapply GzLiftSeqP.gzl_implM_leaves; [| exact LV].
                                                                                                              
      unfold gz_cells, c4, c8 in Hc. rewrite HV0 in Hc.
      to_evtP.
      zstep. zstep. brc. zstep. zstep. zstep.
      apply evt_done.
      assert (HA1 : bv_unsigned (Z_to_bv 64 (q - 32 + 15)) = q - 17) by (rewrite unsigned_lit by lia; lia).
      assert (HA2 : bv_unsigned (Z_to_bv 64 1) = 1) by reflexivity.
      pose proof (HGREAD p g (Z_to_bv 64 (q - 32 + 15)) (Z_to_bv 64 1) (q - 17) 1 HA1 HA2
                    ltac:(unfold GzReadM.GZ_RD_LEN_MAX; lia) f sf HF HSF) as HR.
      unfold GzReadPW2.rd_contractBKDB in HR. apply GzReadPW2.rdo_contractBKDB_BKD in HR.
      unfold GzReadPW2.rdo_contractBKD in HR.
      eapply HR with (d := d) (st := st) (LB := LB) (LBL := LBL) (lo := lo) (B := Bt).
      - split; [rewrite unsigned_lit by lia; reflexivity| split; reflexivity].
      - exact CPR.
      - exact REP.
      - exact IH.
      - exact HPRE.
      - exact (conj F2 (conj SW ER)).
      - pose proof (@ATOP_lo rc) as HA0.
        split; [split; [exists [j1]; exact FRB|]|].
        { intros a Ha. unfold GzReadP.in_buf in Ha. split.
          - intros Hf. pose proof (gzfp_below st LB LBL m _ p g a HRH BIS Hf). lia.
          - apply not_xsys_above; [exact HTP| lia]. }
        split; [intros a Ha [Hl Hh]; rewrite HTP in Hh; unfold GzCallP.GZ_TLS_BELOW in TLSB0; lia|].
        split; [lia|].
        intros m1' m2' P1 Hag. apply (GZ_PRELRO_ABOVE m1' m2' P1). intros x Hx. apply Hag. unfold GzReadP.in_buf. lia.
      - intros a Ha. unfold GzReadP.in_buf in Ha. rewrite HSP. split; [right; lia| lia].
      - intros a Ha. unfold GzReadP.in_buf in Ha. apply GZ_RCLIENT_ABOVE. rewrite HSP. lia. }
                                    
    intros [res d2] st2 ms2 [HPOST LVr].
    destruct HPOST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F2' & fc2 & m2
                       & LBL2 & EMS & CP & LK & HQ).
    cbn [fst snd] in LVr. destruct LVr as (Ear & Esch & Ecfg & _). subst res.
    destruct HQ as (HPW & HBB & HMK & (js & HJ) & _).
    destruct (cb1_one m2 _ js HJ) as (j1' & ->).
    subst ms2.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
                                     
    assert (XF : forall a, ATOP <= a -> ~ GzReadP.in_buf (q - 17) 1 a ->
                   ~ (GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.in_buf (q - 17) 1 a)
                   /\ ~ GzCallP.gz_xsys SB sched_fp tp a).
    { intros a Ha Hb. split; [intros [Hf|Hf]; [pose proof (gzfp_below st LB LBL m _ p g a HRH BIS Hf); lia| exact (Hb Hf)]|].
      apply not_xsys_above; [exact HTP| exact Ha]. }
    assert (FR0' : rw_cells PS m2 (q - 32) [CB 15 j0]).
    { apply (keep_above LB LBL (Z_to_bv 64 (q - 32)) tp _ lo m st2 d2 m2 LBL2 fc2 Bt (q - 32) _ CP ltac:(lia)); [| exact FR0].
      intros a Ha. cbn [cells_size csize] in Ha. apply XF; [lia| unfold GzReadP.in_buf; lia]. }
    assert (FRS' : rw_cells PS m2 (q - 16) [C8 s0c; C8 rac]).
    { apply (keep_above LB LBL (Z_to_bv 64 (q - 32)) tp _ lo m st2 d2 m2 LBL2 fc2 Bt (q - 16) _ CP ltac:(lia)); [| exact FRS].
      intros a Ha. cbn [cells_size csize] in Ha. apply XF; [lia| unfold GzReadP.in_buf; lia]. }
    pose proof HJ as HJ0. pose proof FRS' as FRS0. pose proof HBB as HBB0.
    pose proof (RB _ _ HRr) as RBr.
    destruct ar as [bytes g2]. cbn [fst snd] in *.
    destruct bytes as [|b0 rest].
    -                       
      to_evtP.
      remember (q - 32) as sb eqn:Esb.
      replace (q - 17) with (sb + 15) in HJ by lia. replace (q - 16) with (sb + 16) in FRS' by lia.
      change (Z.to_nat 1) with 1%nat in HJ. apply cb1_c1 in HJ.
                                                                                        
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      apply evt_done.
      pose proof (bv_unsigned_in_range _ j1') as JR. unfold bv_modulus in JR. change (2 ^ Z.of_N 8) with 256 in JR.
      match goal with |- context [Z_to_bv 64 (Z.lor ?X ?Y)] =>
        replace (Z_to_bv 64 (Z.lor X Y)) with (Z_to_bv 64 (-1));
        [| apply bv_eq; rewrite !Z_to_bv_unsigned;
           replace X with (Z.ones 64) by (vm_compute; reflexivity);
           rewrite Z.lor_comm, Z.lor_ones_low;
           [vm_compute; reflexivity| lia|
            assert (LG : Z.log2 Y <= Z.log2 255) by (apply Z.log2_le_mono; lia);
            change (Z.log2 255) with 7 in LG; lia]]
      end.
      replace (sb + 32) with q by lia.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (-1, g2) d2 st2 Q _)).
      apply evt_done.
      exact (CONT ([], g2) d2 st2 m2 LBL2 F2' fc2 t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' j1'
               CP LK HPW HBB0 HMK FR0' HJ0 FRS0 (ex_intro _ _ HRr) Esch Ecfg).
    -                                       
      inversion RBr as [|b0' rest' B0R RR]; subst b0' rest'.
      unfold GzReadP.buf_bytes in HBB. cbn [length map] in HBB.
      pose proof (rw_cells_bound _ _ _ _ HBB) as BB. cbn [cells_size csize] in BB.
      pose proof (rw_cells_split_CB PS m2 (q - 17) [] (S (length rest)) (Z_to_bv 8 b0 :: map (Z_to_bv 8) rest) []
                    [1%nat; length rest] HBB ltac:(cbn; lia)) as HS.
      cbn [app mk_CB_cells firstn skipn] in HS.
      destruct (proj1 (Startup_kit.rw_cells_app PS m2 (q - 17) [CB 1 (Z_to_bv 8 b0 :: firstn 0 (map (Z_to_bv 8) rest))]
                         [CB (length rest) (firstn (length rest) (skipn 0 (map (Z_to_bv 8) rest)))]) HS) as (HB1 & _).
      cbn [firstn] in HB1. apply cb1_c1 in HB1.
      to_evtP.
      remember (q - 32) as sb eqn:Esb.
      replace (q - 17) with (sb + 15) in HB1 by lia. replace (q - 16) with (sb + 16) in FRS' by lia.
      clear HJ HS HBB.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      apply evt_done.
      match goal with |- context [Z_to_bv 64 (Z.lor ?X ?Y)] =>
        replace (Z.lor X Y) with b0;
        [| unfold GzReadP.wz;
           rewrite (unsigned_lit (Z.of_nat (length (b0 :: rest)))) by (cbn [length]; lia);
           replace (0 <? Z.of_nat (length (b0 :: rest))) with true by (symmetry; apply Z.ltb_lt; cbn [length]; lia);
           change (Z.b2z true + -1) with 0;
           replace (bv_swrap 32 0) with 0 by (vm_compute; reflexivity);
           rewrite Z.land_0_l, Z.lor_0_l, Z_to_bv_unsigned, bv_wrap_small; [reflexivity|];
           unfold bv_modulus; change (2 ^ Z.of_N 8) with 256; lia]
      end.
      replace (sb + 32) with q by lia.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (b0, g2) d2 st2 Q _)).
      apply evt_done.
      exact (CONT (b0 :: rest, g2) d2 st2 m2 LBL2 F2' fc2 t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' j1'
               CP LK HPW HBB0 HMK FR0' HJ0 FRS0 (ex_intro _ _ HRr) Esch Ecfg).
  Qed.
End GzGetcReadCall.
