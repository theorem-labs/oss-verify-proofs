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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzErrorRun GzRunFacts GzRdOpsM GzReadM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzErrNullP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation PS := DPSImg.psegsS.
#[local] Abbreviation SB := AddrPS.d_fabsent.

Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

Lemma gz_error_none_sys : forall garb g err gh a gh',
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err None gh = Prog.MRet (a, gh') ->
  ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
Proof.
  intros garb g err gh a gh' E. unfold GzErrorS.gz_error_h, ZIface.sbind in E.
  assert (FR : forall s, exists s1, GzErrorS.gz_msg_free_h (ZHooksS.hooksS garb) g s = Prog.MRet (tt, s1)
                                   /\ ZHooksS.gs_sys s1 = ZHooksS.gs_sys s).
  { intros s. unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g).
    - simpl. unfold ZHooksS.tramp_free. eexists. split; [reflexivity | reflexivity].
    - unfold ZIface.sret. eexists. split; [reflexivity | reflexivity]. }
  destruct (FR gh) as (gh1 & F1 & S1). rewrite F1 in E. cbn [Prog.mbind fst snd] in E.
  unfold ZIface.sret in E. injection E as _ <-. exact S1.
Qed.

Lemma gz_error_none_errno : forall garb g err gh a gh',
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err None gh = Prog.MRet (a, gh') ->
  ZHooksS.gs_errno gh' = ZHooksS.gs_errno gh.
Proof.
  intros garb g err gh a gh' E. unfold GzErrorS.gz_error_h, ZIface.sbind in E.
  assert (FR : forall s, exists s1, GzErrorS.gz_msg_free_h (ZHooksS.hooksS garb) g s = Prog.MRet (tt, s1)
                                   /\ ZHooksS.gs_errno s1 = ZHooksS.gs_errno s).
  { intros s. unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g).
    - simpl. unfold ZHooksS.tramp_free. eexists. split; [reflexivity | reflexivity].
    - unfold ZIface.sret. eexists. split; [reflexivity | reflexivity]. }
  destruct (FR gh) as (gh1 & F1 & S1). rewrite F1 in E. cbn [Prog.mbind fst snd] in E.
  unfold ZIface.sret in E. injection E as _ <-. exact S1.
Qed.

Lemma gz_error_none_tick : forall garb g err gh a gh',
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err None gh = Prog.MRet (a, gh') ->
  ZHooksS.gs_tick gh' = ZHooksS.gs_tick gh.
Proof.
  intros garb g err gh a gh' E. unfold GzErrorS.gz_error_h, ZIface.sbind in E.
  assert (FR : forall s, exists s1, GzErrorS.gz_msg_free_h (ZHooksS.hooksS garb) g s = Prog.MRet (tt, s1)
                                   /\ ZHooksS.gs_tick s1 = ZHooksS.gs_tick s).
  { intros s. unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g).
    - simpl. unfold ZHooksS.tramp_free. eexists. split; [reflexivity | reflexivity].
    - unfold ZIface.sret. eexists. split; [reflexivity | reflexivity]. }
  destruct (FR gh) as (gh1 & F1 & S1). rewrite F1 in E. cbn [Prog.mbind fst snd] in E.
  unfold ZIface.sret in E. injection E as _ <-. exact S1.
Qed.

Section GzGetcErrCall.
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
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_STACK_S : Z.

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

                                                                
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc PS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc PS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME PS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc PS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT PS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis BMAPIN : GzCallP.BMAP_IN bmapS.
                                               
  Hypothesis HGERR : @GzOpenS.gz_error_spec_s_stmtD rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.

                                                        
  Lemma frame_not_xsys32 : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z), 32 <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys SB sched_fp tp a.
  Proof using GZ_SCHED_BELOW.
    intros D TICKS m st d LB LBL ra sp tp fc lo B HD ((_ & _ & _ & _ & _ & (_ & ST & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
    intros [H|[H|H]]; [lia| lia|]. pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.

                                                         
  Lemma bmap_below : forall st LB LBL m bl b k, RHEAP st (LB ++ LBL) m -> bmapS bl LBL b = Some k ->
    0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP.
  Proof using BMAPIN GZ_RHEAP_BELOW.
    intros st LB LBL m bl b k H Hk.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k H (in_or_app _ _ _ (or_intror (BMAPIN _ _ _ _ Hk)))) as (A0 & S0 & A1).
    lia.
  Qed.

                                                                        
  Lemma in_heap_lbl : forall bl LB LBL g,
    GzStateP.gz_in_heap (bmapS bl LBL) g (LB ++ LBL) -> GzStateP.gz_in_heap (bmapS bl LBL) g LBL.
  Proof using BMAPIN.
    intros bl LB LBL g (ND & IN & ID). split; [exact ND|]. split; [| exact ID].
    intros b Hb. destruct (IN b Hb) as (k & Lk & _). exists k. split; [exact Lk| exact (BMAPIN bl LBL b k Lk)].
  Qed.

                                                                             
  Theorem gzgetc_again_callP : forall {B : Type} (k : gzst -> GH -> ZIface.SM ZHooksS.zgS B)
      (n2 j2 : Z) (own2 : gzst -> list N) (R2 : gzst -> B -> list N -> Prop)
      (D TICKS : Z) (m0 m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo Bt q p : Z) (g : gzst) (cs : list cell)
      (Q : B * DS -> PState -> machine_state -> Prop),
                                                                                                 
    cpre D TICKS m0 st d LB LBL ra (Z_to_bv 64 q) tp fc lo Bt -> 0 <= q < 2^64 ->
    0 <= GZERROR_STACK_S -> GZERROR_STACK_S + 32 <= D -> GzOpenS.GZERROR_TICKS <= TICKS ->
                                                           
    bv_unsigned sp = q - 32 ->
    Frame.munch [(q - 32, q)] m0 m -> Frame.wmono PS m0 m -> mem_inv PS m -> stk PS m lo (q - 32) ->
    rw_cells PS m (q - 32) cs -> Z.of_nat (cells_size cs) = 32 ->
                                     
    bv_unsigned a0 = p ->
    GzStateP.gzrep PS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> gz_again g <> 0 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
                                                               
    (forall g1 kept, (Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g Z_OK None alloc) ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k g1) (own2 g1) (R2 g1)) ->
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k g1)) ->
                                                                                 
    (forall (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (F1 : bvmap 5 word) (fc1 : bv 32)
            (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       (forall r, bv_unsigned r <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get F1 r = LinuxProcessSemantics.Riscv.Sem.reg_get F r) ->
       cpost (Z_to_bv 64 (q - 32)) tp LB LBL (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) lo m st1 d1
         m1 LBL1 fc1 Bt ->
       GzCallP.gz_bkeep d d1 LBL (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) ->
       GzCallP.gz_lkeep bmapS d d1 LBL LBL1 ->
       GzOpenS.gz_error_lookup_keep g d d1 ->
       GzStateP.gzrep PS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p (gz_set_errmsg Z_OK GzNoMsg g) ->
       GzStateP.gz_in_heap (bmapS (DState.d_blocks d1) LBL1) (gz_set_errmsg Z_OK GzNoMsg g) LBL1 ->
       rw_cells PS m1 (q - 32) cs ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
       DState.d_alloc_n d1 = DState.d_alloc_n d ->
       DslZlibS.zt_errno (DState.d_t d1) = DslZlibS.zt_errno (DState.d_t d) ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (gz_set_errmsg Z_OK GzNoMsg g)) d1) st1 Q
         (MS (mkR (Z_to_bv 64 (AddrPS.f_gzgetc + 92)) sp gp tp t0' t1' t2' (Z_to_bv 64 p) s1 (Z_to_bv 64 p)
                  a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F1 (Z_to_bv 64 (AddrPS.f_gzgetc + 96)) fc1 None m1 (seg_rom PS))) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzRdOpsM.gz_again_clear (@GzErrorS.gz_error_h) hk g) (fun g1 => k g1 hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gzgetc + 76)) fc None m (seg_rom PS)).
  Proof using BMAPIN GZ_PRELRO_FRAME GZ_RAUXV_FRAME GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_CLIENT
    GZ_SCHED_BELOW GZ_SCHED_FRAME HGERR TLSB0.
    intros B k n2 j2 own2 R2 D TICKS m0 m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo Bt q p g cs Q
           PRE Q64 GS0 GSD GTK HSP MU WM MI ST FR FRS Ha0 REP IH RHV MOK AG SW RL2 LF2 CONT.
                                                                             
    apply (GzErrNullP.zliftS_run_eq _ (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun g1 => k g1 hk))).
    { unfold GzRdOpsM.gz_again_clear. replace (negb (gz_again g =? 0)) with true; [reflexivity|].
      symmetry. apply negb_true_iff. apply Z.eqb_neq. exact AG. }
                                
    pose proof (GzErrNullP.word_range a0 p Ha0) as PR. pose proof (GzErrNullP.word_of_unsigned a0 p Ha0) as A0. subst a0.
    pose proof (GzErrNullP.word_of_unsigned sp (q - 32) HSP) as SP0. subst sp.
    assert (USQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (USP : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by exact HSP.
    pose proof PRE as PRE'.
    destruct PRE' as ((HRH & _ & _ & _ & _ & (_ & _ & LOD & _ & _ & _) & _ & _ & HATOP & _) & (_ & SP16 & _)).
    rewrite USQ in LOD, SP16.
                                                                                  
    pose proof REP as REP'. destruct REP' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2
                                              & zr1 & zr2 & (kS & LkS & AkS & SkS) & _).
    destruct (bmap_below st LB LBL m0 _ _ _ HRH LkS) as (KS0 & KS1).
                                     
    assert (CPK : cpre GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL (Z_to_bv 64 (AddrPS.f_gzgetc + 92))
                    (Z_to_bv 64 (q - 32)) tp fc lo Bt).
    { pose proof (@GzErrNullP.cpre_lower rc RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
                    D TICKS 32 GZERROR_STACK_S GzOpenS.GZERROR_TICKS m0 m st d LB LBL ra
                    (Z_to_bv 64 (AddrPS.f_gzgetc + 92)) (Z_to_bv 64 q) tp fc lo Bt
                    ltac:(lia) GS0 ltac:(lia) GTK PRE) as C.
      rewrite USQ in C. apply C.
      - intros x Hx. exact (GzErrNullP.munch1w m0 m (q - 32) q x MU Hx).
      - exact (GzErrNullP.magree1 m0 m (q - 32) q MU WM).
      - exact WM.
      - exact MI.
      - exact ST.
      - rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact SP16.
      - rewrite unsigned_lit by lia. reflexivity. }
                                                   
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g Z_OK None (gz_blks g) MOK (Permutation_refl _)
                  ltac:(intros s E; discriminate E)) as RL1.
    destruct (RL1 (ZHooksS.gs0 d) SW) as (ar & gr & esr & E1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & alloc & Ear)).
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free PS gzst B ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g Z_OK None) k d 1 1 n2 j2 (gz_blks g) _ own2 R2 st _ Q _ SW RL1 RL2 LF2).
    -                                  
      eapply GzLiftSeqP.gzl_implM_leaves; [| exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0 _ d ar gr E1)].
      to_evtP.
      zstep. zstep. zstep. zstep.
      apply evt_done.
      eapply HGERR with (LB := LB) (LBL := LBL) (lo := lo) (B := Bt) (p := p) (g := g) (err := Z_OK) (msg := None).
      + rewrite unsigned_lit by lia. reflexivity.
      + first [reflexivity | vm_compute; reflexivity].
      + unfold gz_s32, Z_OK. lia.
      + cbn. first [reflexivity | vm_compute; reflexivity].
      + exact (GzReadM.gz_rhinv_path g RHV).
      + exact REP.
      + exact (in_heap_lbl _ _ _ _ IH).
      + exact CPK.
    -                                         
      intros a1r d1 st1 ms1 [HPD (Ea & Esch & Ecfg & Eal & Esys & Eer)].
      cbn [fst snd] in Ea, Esch, Ecfg, Eal, Esys, Eer.
      assert (EER : DslZlibS.zt_errno (DState.d_t d1) = DslZlibS.zt_errno (DState.d_t d)).
      { rewrite Eer. exact (gz_error_none_errno ZHooksD.G0 g Z_OK (ZHooksS.gs0 d) ar gr E1). }
      assert (EAL : DState.d_alloc_n d1 = DState.d_alloc_n d).
      { rewrite Eal. exact (gz_error_none_tick ZHooksD.G0 g Z_OK (ZHooksS.gs0 d) ar gr E1). }
      assert (ESY : DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d)).
      { rewrite Esys. exact (gz_error_none_sys ZHooksD.G0 g Z_OK (ZHooksS.gs0 d) ar gr E1). } subst a1r. rewrite Ear in *. cbn [gz_error_m] in *.
      unfold GzOpenS.gz_error_postD, GzOpenS.gz_error_postC, GzOpenS.gz_error_post in HPD.
      destruct HPD as (F1 & fc1 & FRG & HPOST & HLK).
      destruct HPOST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & LBL1
                         & EMS & CP & BK & LK & REP1 & IH1).
      subst ms1. cbn [snd] in HLK.
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
                                       
      assert (FR1 : rw_cells PS m1 (q - 32) cs).
      { apply (GzErrNullP.keep_frame RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS GZ_RPRES_CLIENT
                 GZ_RCLIENT_ABOVE LB LBL (Z_to_bv 64 (q - 32)) tp _ lo m st1 d1 m1 LBL1 fc1 Bt (q - 32) cs CP USP); [| exact FR].
        intros a Ha. rewrite FRS in Ha. split.
        - unfold GzOpenS.gz_error_x. intros [H|[H|(b & _ & (b' & k' & _ & Lk' & Hk'))]]; [lia| lia|].
          destruct (bmap_below st LB LBL m0 _ _ _ HRH Lk') as (K0 & K1). lia.
        - exact (frame_not_xsys32 D TICKS m0 st d LB LBL ra (Z_to_bv 64 q) tp fc lo Bt ltac:(lia) PRE a ltac:(rewrite USQ; lia)). }
      to_evtP. zstep. apply evt_done.
      exact (CONT d1 st1 m1 LBL1 F1 fc1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FRG CP BK LK HLK REP1 IH1 FR1 Esch Ecfg ESY EAL EER).
  Qed.
End GzGetcErrCall.
