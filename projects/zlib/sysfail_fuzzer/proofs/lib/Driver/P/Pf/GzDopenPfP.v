(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzDopenM GzCalleeFS GzDopenRunS GzBmapHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS GzOpenSB GzDopenS GzDpostSeqP ZliftSKitP ZliftSeqCRP
  ZliftThenP GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapSsp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzDopenWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzMallocCalleeS GzDopenFmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_snprintf F_snprintf3L Pf_iface ArgsOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapApart GzBmapLawsP GzGrantLaws GzCstoreP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDopenKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseCalleeS LibBlkMapKeep GzRunS GzRunFacts GzOpenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import ListNotations.
Open Scope Z_scope.

 
Local Ltac lia0 :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with
             | Prop =>
                 lazymatch T with
                 | context [Z.le _ _] => fail
                 | context [Z.lt _ _] => fail
                 | context [@eq Z _ _] => fail
                 | context [Z.ge _ _] => fail
                 | context [Z.gt _ _] => fail
                 | context [@eq nat _ _] => fail
                 | context [le _ _] => fail
                 | _ => clear H
                 end
             end
         end;
  lia.

 
Lemma ivl_apart : forall x l1 n1 l2 n2 : Z,
  l1 + n1 <= l2 \/ l2 + n2 <= l1 -> l1 <= x < l1 + n1 -> l2 <= x < l2 + n2 -> False.
Proof using. intros x l1 n1 l2 n2 H H1 H2. lia. Qed.

Section GzDopenPf.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (GZOPEN_STACK_S GZERROR_STACK_S GZDOPEN_STACK_S : Z).

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc DPSImg.psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc DPSImg.psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME DPSImg.psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc DPSImg.psegsS rpresS.
  Hypothesis BMAP_IN0 : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc DPSImg.psegsS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis HD32 : 32 <= GZDOPEN_STACK_S.
  Variable TMALLOC_STACK_S : Z.
  Hypothesis HDM : 0 <= TMALLOC_STACK_S /\ TMALLOC_STACK_S + 32 <= GZDOPEN_STACK_S.
  Hypothesis HMALLOC : @GzCalleeFS.malloc_spec_zS_stmtF rc DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S AddrPS.f_tramp_malloc TMALLOC_STACK_S.

  #[local] Abbreviation cpost := (GzCallP.gz_call_post DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT DPSImg.psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.

   
  Lemma magree_of_rpres : forall LB sp X m m', rpresS LB sp X m m' ->
    DrvAgree.magree DPSImg.psegsS (fun a => rclientS LB sp a /\ ~ X a) m m'.
  Proof using GZ_RPRES_CLIENT. intros LB sp X m m' RP a Ha [Hc Hx]. exact (GZ_RPRES_CLIENT LB sp X m m' a RP Ha Hc Hx). Qed.

   
  Lemma keep_frame : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> bv_unsigned sp' = S ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a) ->
    rw_cells DPSImg.psegsS m1 S cs -> rw_cells DPSImg.psegsS m2 S cs.
  Proof using GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs ((_ & _ & _ & _ & _ & RP & _) & _) HS HX C.
    apply (DrvAgree.rw_cells_magree DPSImg.psegsS _ m1 m2 S cs (magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. rewrite HS. split; [apply GZ_RCLIENT_ABOVE; lia|].
    intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.

   
  Lemma frame_not_xsys : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z), 32 <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a.
  Proof using GZ_SCHED_BELOW.
    intros D TICKS m st d LB LBL ra sp tp fc lo B HD ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
    intros [H|[H|H]]; [lia| lia|]. pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.

   
  Lemma gzd_frame_keep : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL LBLc : list block)
      (ra' sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop) (m1 : mem) (st2 : PState) (d2 : DS) (m2 : mem)
      (LBL2 : list block) (fc2 : bv 32) (ra s0 s1 s2 : word),
    32 <= D -> cpre D TICKS m st d LB LBL ra' sp tp fc lo B ->
    cpost (Z_to_bv 64 (bv_unsigned sp + -32)) tp LB LBLc X lo m1 st2 d2 m2 LBL2 fc2 B ->
    (forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ X a) ->
    GzDopenWalkP.gzd_frame m1 sp ra s0 s1 s2 -> GzDopenWalkP.gzd_frame m2 sp ra s0 s1 s2.
  Proof using GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT GZ_SCHED_BELOW.
    intros D TICKS m st d LB LBL LBLc ra' sp tp fc lo B X m1 st2 d2 m2 LBL2 fc2 ra s0 s1 s2 HD PRE CPk HX FR.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof PRE as PRE'. destruct PRE' as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) & _).
    pose proof (@ATOP_lo rc) as HA0.
    unfold GzDopenWalkP.gzd_frame in *.
    apply (keep_frame LB LBLc (Z_to_bv 64 (bv_unsigned sp + -32)) tp X lo m1 st2 d2 m2 LBL2 fc2 B (bv_unsigned sp - 32) _ CPk);
      [rewrite unsigned_lit; lia| | exact FR].
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 32) with 32 in Ha.
    split; [apply HX; lia| apply (frame_not_xsys D TICKS m st d LB LBL ra' sp tp fc lo B HD PRE); lia].
  Qed.

  

  Definition gzd_mq (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mp fdw : word) (F : bvmap 5 word)
      (m : mem) (d : DS) (LB LBL : list block) (lo B : Z)
      : option (Prog.blk * (Z -> Z)) * DS -> PState -> machine_state -> Prop :=
    fun res st' ms' => exists m1 : mem,
      GzDopenWalkP.gzd_frame m1 sp ra s0 s1 s2 /\ Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1
      /\ Frame.wmono DPSImg.psegsS m m1 /\ mem_inv DPSImg.psegsS m1 /\ stk DPSImg.psegsS m1 lo (bv_unsigned sp + -32)
      /\ ((let '(r, d') := res in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list block) (a : Z),
             ms' = MS (mkR (Z_to_bv 64 GzDopenWalkP.PC_GZD_MRET) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' mp fdw
                         (Z_to_bv 64 a) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc (Z_to_bv 64 GzDopenWalkP.PC_GZD_MRET)) fc' None m' (seg_rom DPSImg.psegsS)
             /\ cpost (Z_to_bv 64 (bv_unsigned sp + -32)) tp LB LBL (fun _ => False) lo m1 st' d' m' LBL' fc' B
             /\ GzMallocCalleeS.malloc_res DPSImg.psegsS 19 d LBL r a d' LBL' m')
          /\ ms_fregs ms' = F).

  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE DPSImg.psegsS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE DPSImg.psegsS RHEAP rauxv_okS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc DPSImg.psegsS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrPS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc AddrPS.d_fabsent RATPS.

  

  Lemma snp_cpost : forall (D TICKS : Z) (m2 : mem) (st1 : PState) (d1 : DS) (LB LBL1 : list block) (ra sp' tp : word)
      (fc2 : bv 32) (lo B : Z) (m3 : mem) (fc3 : bv 32) (pa n : Z),
    0 <= D -> cpre D TICKS m2 st1 d1 LB LBL1 ra sp' tp fc2 lo B ->
    (forall a, pa <= a < pa + n -> GzCallP.gz_in_blks (LB ++ LBL1) a) ->
    Frame.munch [(lo, bv_unsigned sp'); (pa, pa + n)] m2 m3 -> Frame.wmono DPSImg.psegsS m2 m3 -> mem_inv DPSImg.psegsS m3 ->
    stk DPSImg.psegsS m3 lo (bv_unsigned sp') -> frm0 fc3 ->
    cpost sp' tp LB LBL1 (fun a => pa <= a < pa + n) lo m2 st1 d1 m3 LBL1 fc3 B.
  Proof using GZ_HEAP_APART_XSYS GZ_RAUXV_HSTORE GZ_RHEAP_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_SCHED_BELOW GZ_SCHED_FRAME
    GZ_TSYS_BELOW.
    intros D TICKS m2 st1 d1 LB LBL1 ra sp' tp fc2 lo B m3 fc3 pa n HD0 PRE INB MU WM MI3 ST3 FRM3.
    destruct PRE as ((HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK) &
                     (HTP & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS)).
    destruct HSYSP as (HSYS & _ & LOD & _ & SAP & _). destruct HERRP as (HERR & EAP & EAP2).
    pose proof (@ATOP_lo rc) as HA0.
    assert (BLW : forall k, In k (LB ++ LBL1) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HR Hk)))).
    assert (INBA : forall a, pa <= a < pa + n -> a < ATOP).
    { intros a Ha. destruct (INB a Ha) as (k & Hk & Hka). pose proof (BLW k Hk). lia. }
    assert (OUT : forall x : word, ~ (lo <= bv_unsigned x < bv_unsigned sp') -> ~ (pa <= bv_unsigned x < pa + n) -> m3 x = m2 x).
    { intros x H1 H2. apply MU. cbn [Frame.outside]. repeat split; try lia; try exact I. }
    pose proof (DrvAgree.magree_of_munch DPSImg.psegsS _ m2 m3 MU WM) as MA.
    assert (XS : forall a, pa <= a < pa + n -> ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a).
    { intros a Ha. subst tp. exact (GZ_HEAP_APART_XSYS st1 _ m2 a HR (INB a Ha)). }
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    split; [split|].
    - exact MI3.
    - split; [exact ST3|].
      split.
      { apply (GZ_RAUXV_HSTORE st1 (LB ++ LBL1) m2 m3 B HAUX HR WM).
        intros x [[Hx Hn]|Hx]; apply OUT.
        - lia.
        - intros Hp. apply Hn. apply INB. exact Hp.
        - lia.
        - intros Hp. pose proof (INBA _ Hp). lia. }
      split.
      { apply (GZ_RHEAP_HSTORE st1 (LB ++ LBL1) m2 m3 HR WM). intros x Hx Hn. apply OUT; [lia|].
        intros Hp. apply Hn. apply INB. exact Hp. }
      split; [exact HL|].
      split.
      { apply (GZ_RPRES_X (LB ++ LBL1) lo (bv_unsigned sp') _ m2 m3 HATOP BLW WM). intros x Hx HX. apply OUT; [exact Hx|].
        intros Hp. apply HX. left. exact Hp. }
      split.
      { apply (SysCellsP.sys_cells_magree DPSImg.psegsS AddrPS.d_fabsent _ m2 m3 _ MA); [| exact HSYS].
        intros a Ha. cbn [Frame.outside]. split; [| split; [| exact I]].
        - assert (Ht : GzCallP.gz_tsys AddrPS.d_fabsent (Z_to_bv 64 RATPS) a) by (unfold GzCallP.gz_tsys; left; exact Ha).
          pose proof (GZ_TSYS_BELOW _ Ht). lia.
        - intros Hp. apply (XS a Hp). unfold GzCallP.gz_xsys. left. exact Ha. }
      split.
      { apply (DrvAgree.rw_cells_magree DPSImg.psegsS _ m2 m3 _ _ MA HERR). cbn [cells_size csize]. intros a Ha.
        cbn [Frame.outside]. split; [| split; [| exact I]].
        - assert (Ht : GzCallP.gz_tsys AddrPS.d_fabsent (Z_to_bv 64 RATPS) a)
            by (unfold GzCallP.gz_tsys; right; subst tp; unfold TrampSysStmt.errno_ivl; cbn [fst snd]; lia).
          pose proof (GZ_TSYS_BELOW _ Ht). lia.
        - intros Hp. apply (XS a Hp). unfold GzCallP.gz_xsys. right; left. lia. }
      split.
      { apply (GZ_SCHED_FRAME m2 m3 d1 HSCH WM). intros x Hx. apply OUT.
        - pose proof (GZ_SCHED_BELOW _ Hx). lia.
        - intros Hp. apply (XS _ Hp). unfold GzCallP.gz_xsys. right; right. exact Hx. }
      intros k Hk. left. exact Hk.
    - split; [exact (conj FRM3 HBRK)|]. split; [exact HND| exact HIDS].
  Qed.

  

  Lemma gzd_snp_step : forall (sp gp tp t0 t1 t2 mp fdw a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (pa lo fd : Z) (junk : list byte) (canary : word),
    bv_signed fdw = fd -> gz_s32 fd ->
    rw_cells DPSImg.psegsS m pa [CB 19 junk] ->
    stk DPSImg.psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp + -32 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_snprintf.SNP_DEPTH ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StdioFiles.GLOBALS_TOP <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StdioFiles.ssp_cells m canary -> mem_inv DPSImg.psegsS m -> frm0 fc ->
    0 < pa -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StdioFiles.GLOBALS_TOP <= pa \/ pa + 19 <= AddrPS.img_lo) -> pa + 19 <= lo ->
    0 <= bv_unsigned sp + -32 -> bv_unsigned sp + -32 <= 2^47 ->
    evt DPSImg.psegsS (fun ms' => exists (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (Ft : bvmap 5 word) (fc' : bv 32)
                   (junk' : list byte) (m' : mem),
        ms' = MS (mkR (Z_to_bv 64 GzDopenWalkP.PC_GZD_ORET) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' mp fdw
                    (Z_to_bv 64 pa) fdw mp a3' a4' a5' a6' a7' (Z_to_bv 64 pa) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                 Ft (Z_to_bv 64 GzDopenWalkP.GZD_GZOPEN) fc' None m' (seg_rom DPSImg.psegsS)
        /\ Frame.munch [(lo, bv_unsigned sp + -32); (pa, pa + 19)] m m' /\ Frame.wmono DPSImg.psegsS m m' /\ mem_inv DPSImg.psegsS m'
        /\ frm0 fc' /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
        /\ stk DPSImg.psegsS m' lo (bv_unsigned sp + -32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StdioFiles.ssp_cells m' canary
        /\ rw_cells DPSImg.psegsS m' pa [CB (length (GzDopenM.gzdopen_path fd)) (F_fmt_fp_lib.zb (GzDopenM.gzdopen_path fd)); CB 1 [Z_to_bv 8 0];
                                   CB (18 - length (GzDopenM.gzdopen_path fd)) junk'])
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 mp fdw (Z_to_bv 64 pa) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 GzDopenWalkP.PC_GZD_MRET) fc None m (seg_rom DPSImg.psegsS)).
  Proof using.
    intros until canary. intros HFD HS32 DST STK LOS GLO SSP MI FRM PA0 PAI PALO SP0 SP47.
    unfold gz_s32 in HS32. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_snprintf.SNP_DEPTH in LOS.
    pose proof (Printf_lines.renders_elim _ _ _ (GzDopenFmtS.gzd_renders fd HS32)) as (ps & r & PP & CPS & ER).
    assert (FS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.Pf_iface.fmt_static AddrPS.a_gzdopen_1 GzDopenFmtS.GZD_FMTL = true) by (vm_compute; reflexivity).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.Pf_iface.fmt_static_facts m _ _ FS MI) as (BY & HF & P1 & HA0 & HA).
    eapply evt_cut.
    { apply GzDopenWalkP.gzd_mret_ok. rewrite unsigned_lit; lia. }
    intros ms1 (t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & EMS1). subst ms1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_snprintf3L.snprintf3L_proof (Z_to_bv 64 GzDopenWalkP.PC_GZD_SRET) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp
                  t0' t1' t2' mp fdw (Z_to_bv 64 pa) (Z_to_bv 64 19) (Z_to_bv 64 GzDopenWalkP.GZD_FMT) fdw a4' a5' a6' a7'
                  (Z_to_bv 64 pa) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m pa 19 AddrPS.a_gzdopen_1 junk
                  GzDopenFmtS.GZD_FMTL [] [Printf_model.PA_i fd] ps r lo canary) as SNP.
    cbv zeta in SNP.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (rewrite unsigned_lit; lia).
    eapply evt_cut.
    { apply SNP; clear SNP; rewrite ?USP.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact DST.
      - exact BY.
      - exact HF.
      - exact P1.
      - cbn [u64s]. apply bytes_at_nil. lia.
      - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.ArgsOkD.args_okd app]. split; [| exact I]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.ArgsOkD.arg_okd. split; [lia|].
        rewrite <- HFD, zb_signed. pose proof (bv_unsigned_in_range _ fdw) as AR. unfold bv_modulus in AR.
        change (2 ^ Z.of_N 64) with (2^64) in AR.
        destruct (Z.ltb_spec0 (bv_unsigned fdw) (2^63)); [reflexivity|].
        replace (bv_unsigned fdw - 2^64) with (bv_unsigned fdw + (- 2^32) * 2^32) by lia.
        rewrite Z.mod_add by lia. reflexivity.
      - exact PP.
      - vm_compute. reflexivity.
      - exact STK.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_snprintf.SNP_DEPTH. lia.
      - exact GLO.
      - exact SSP.
      - exact MI.
      - exact FRM.
      - exact HA0.
      - exact HA.
      - lia.
      - destruct PAI as [PAI|PAI]; [left; exact PAI| right; split; [exact PA0| exact PAI]].
      - exact PALO.
      - lia. }
    intros ms2 SP2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_snprintf.snprintf_post in SP2. cbv zeta in SP2.
    destruct SP2 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & Ft & fc' & junk' & m' &
                     EMS2 & MU2 & WM2 & MI2 & FRM2 & FREG2 & ST2 & SSP2 & CELLS2).
    subst ms2. rewrite USP in MU2, ST2.
    replace (ret_pc (Z_to_bv 64 GzDopenWalkP.PC_GZD_SRET)) with (Z_to_bv 64 GzDopenWalkP.PC_GZD_SRET)
      by (symmetry; apply ret_pc_even; unfold GzDopenWalkP.PC_GZD_SRET; [lia| reflexivity]).
    eapply evt_mono; [apply GzDopenWalkP.gzd_sret|].
    intros ms3 (v0 & v1 & v2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5 & v6 & EMS3).
    pose proof (GzDopenRunS.gzdopen_path_len32 fd HS32) as PL.
    set (L := length (GzDopenM.gzdopen_path fd)) in *.
    rewrite CPS in CELLS2.
    assert (EK : Z.min (Prelim.zlength (GzDopenM.gzdopen_path fd)) (19 - 1) = Z.of_nat L)
      by (unfold Prelim.zlength; fold L; lia).
    rewrite EK, Nat2Z.id, firstn_all in CELLS2. fold L in CELLS2.
    replace (Z.to_nat (19 - 1 - Z.of_nat L)) with (18 - L)%nat in CELLS2 by lia.
    exists v0, v1, v2, va3, va4, va5, va6, va7, v3, v4, v5, v6, Ft, fc', junk', m'.
    split; [exact EMS3|]. split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2|]. split; [exact FRM2|].
    split; [exact FREG2|]. split; [exact ST2|]. split; [exact SSP2| exact CELLS2].
  Qed.

   
  Variable FREE_STACK_S : Z.
  Hypothesis HDF : 0 <= FREE_STACK_S /\ FREE_STACK_S + 32 <= GZDOPEN_STACK_S.
  Hypothesis HDO : 0 <= GZOPEN_STACK_S /\ GZOPEN_STACK_S + 32 <= GZDOPEN_STACK_S.
  Hypothesis HDSNP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_snprintf.SNP_DEPTH + 32 <= GZDOPEN_STACK_S.
  Hypothesis HFREE : @GzCalleeFS.free_spec_zS_stmtF rc DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS AddrPS.f_free FREE_STACK_S.
  Hypothesis HOPEN : forall str_out' : Z -> Z -> Prop,
    @GzOpenSB.gz_open_spec_s_stmtB rc DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out'
      RATPS prelro0S rclientS AddrPS.f_gz_open bmapS gz_defrep gz_infrep GZOPEN_STACK_S.
   
  Hypothesis GZ_RHEAP_SSP0 : GzRheapSsp.GZ_RHEAP_SSP RHEAP.
  Hypothesis GZ_RHEAP_IMG0 : GzRheapApart.GZ_RHEAP_IMG AddrPS.img_lo AddrPS.img_hi RHEAP.
  Hypothesis GZ_RHEAP_POS0 : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_RHEAP_DISJ0 : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RHEAP_TLS0 : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RHEAP_NODUP0 : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_PRELRO_RPRES0 : GzCallP.GZ_PRELRO_RPRES AddrPS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT0 : GzCallP.GZ_TLS_CLIENT AddrPS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RCLIENT_MONO0 : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis GZ_RCLIENT_SPLIT0 : @GzCallP.GZ_RCLIENT_SPLIT rc rclientS.
  Hypothesis GZ_RCLIENT_BLK0 : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis GZ_RPRES_LIST0 : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_RESTRICT0 : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis GZ_RCLIENT_FRESH0 : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
   
  Hypothesis GZ_BMAP_KEEP0 : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_HEAD0 : GzBmapHead.GZ_BMAP_HEAD bmapS.
  Hypothesis GZ_GRANT_UNKEPT0 : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.

  Theorem gzdopen_walkP :
    @GzDopenS.gzdopen_spec_s_stmt rc DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out
      RATPS prelro0S rclientS bmapS gz_defrep gz_infrep AddrPS.f_gzdopen GZDOPEN_STACK_S.
  Proof.
    unfold GzDopenS.gzdopen_spec_s_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL mode fd lo B HFD HS32 CSTR HA1 KEPT PRE.
    pose proof PRE as PRE'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre in PRE'.
    destruct PRE' as ((HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK) & HX).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HX as (HTPe & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32d & HAN & HAT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (Hlo : AddrPS.img_hi <= lo) by lia.
    assert (LO32 : lo <= bv_unsigned sp - 32) by lia.
    assert (SP63 : bv_unsigned sp < 2^63) by lia.
    unfold GzDopenS.gzdopen_z, GzDopenM.gzdopen_m.
    destruct (Z.ltb_spec fd 0) as [FN|FP].
    -  
      refine (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free DPSImg.psegsS _ ZHooksD.G0 None d st _ _) _).
      apply implM_ret.
      assert (A0N : 2^63 <= bv_unsigned a0).
      { rewrite <- HFD, zb_signed in FN. pose proof (bv_unsigned_in_range _ a0) as AR. unfold bv_modulus in AR.
        change (2 ^ Z.of_N 64) with (2^64) in AR.
        destruct (Z.ltb_spec0 (bv_unsigned a0) (2^63)); lia. }
      eapply evt_mono.
      { apply (GzDopenWalkP.gzd_entry_neg lo Hlo); [exact HSTK| lia| lia| exact HMI| exact A0N]. }
      intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & EMS & MU & WM & MI' & ST').
      unfold GzOpenS.gz_open_post.
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m', LBL, 0, F, fc.
      split; [exact EMS|].
      split.
      { exact (GzDpostSeqP.gz_call_post_frame DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                 RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                 GZDOPEN_STACK_S GzDopenS.GZDOPEN_TICKS m st d LB LBL ra sp tp fc lo B (bv_unsigned sp - 32) m'
                 (fun _ => False) PRE ltac:(lia) MU WM MI' ST'). }
      split; [intros x e H; left; exact H|].
      split; [intros x e k _ _ Hk; exact (BMAP_IN0 _ _ _ _ Hk)|].
      split; [reflexivity|].
      intros k _. reflexivity.
    -  
      assert (A0P : bv_unsigned a0 < 2^63).
      { rewrite <- HFD, zb_signed in FP. pose proof (bv_unsigned_in_range _ a0) as AR. unfold bv_modulus in AR.
        change (2 ^ Z.of_N 64) with (2^64) in AR.
        destruct (Z.ltb_spec0 (bv_unsigned a0) (2^63)); lia. }
      eapply (ZliftSeqCRP.zliftS_seq_cR raw_malloc raw_free DPSImg.psegsS _ _ ZHooksD.G0
                (fun hk => ZHooksS.gh_malloc hk GzDopenM.GZDOPEN_PATH_SIZE) (fun r => GzDopenRunS.gzd_k fd mode r) d st
                (gzd_mq ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 a0 F m d LB LBL lo B)).
      + exact (GzDopenRunS.gz_sck_malloc ZHooksD.G0 GzDopenM.GZDOPEN_PATH_SIZE).
      + intros r. exact (GzDopenRunS.gzd_k_lfr ZHooksD.G0 fd mode r).
      + intros r gh' _. exact (GzDopenRunS.gzd_k_tot ZHooksD.G0 fd mode r).
      + intros r. exact (GzDopenRunS.gzd_k_sck ZHooksD.G0 fd mode r).
      +  
        refine (implM_evt DPSImg.psegsS _ st _ (fun ms => implM DPSImg.psegsS _ st _ ms) _ _ (fun ms' H => H)).
        eapply evt_mono.
        { apply (GzDopenWalkP.gzd_entry_pos lo Hlo); [exact HSTK| lia| lia| exact HMI| exact A0P]. }
        intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    EMS & FR1 & ST1 & MU1 & WM1 & MI1).
        subst ms1.
        assert (CP1 : GzCallP.gz_call_pre DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                        TMALLOC_STACK_S 1 m1 st d LB LBL (Z_to_bv 64 GzDopenWalkP.PC_GZD_MRET)
                        (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo B).
        { eapply GzDpostSeqP.gz_call_pre_push; try eassumption.
          all: first [ lia
                     | unfold GzDopenS.GZDOPEN_TICKS, GzOpenS.GZOPEN_TICKS; lia
                     | unfold GzDopenWalkP.PC_GZD_MRET; vm_compute; reflexivity
                     | replace (bv_unsigned sp - (bv_unsigned sp + -32)) with 32 by lia; reflexivity ]. }
        eapply implM_mono.
        { eapply HMALLOC with (F := F) (fc := fc) (m := m1) (st := st) (d := d) (LB := LB) (LBL := LBL) (n := 19)
            (lo := lo) (B := B); [vm_compute; reflexivity| lia| exact CP1]. }
        intros res st' ms' HQ. exists m1.
        split; [exact FR1|]. split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1| exact HQ].
      +  
        intros r1 d1 st1 ms1 Q1.
        destruct Q1 as (m1 & FR1 & MU1 & WM1 & MI1 & ST1 & HM & FREG).
        assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32)
          by (rewrite unsigned_lit; lia).
        destruct r1 as [[pb pf]|].
        *  
          cbv beta iota in HM.
          destruct HM as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                          LBL1 & pa & EMS2 & CP2 & MR2).
          cbn [GzMallocCalleeS.malloc_res] in MR2.
          destruct MR2 as (EPB & kp & junk & ELBL1 & KA & KS & ED1 & CELLS).
          subst ms1 LBL1. unfold MS in FREG. cbn [ms_fregs] in FREG. subst F2.
          replace (ret_pc (Z_to_bv 64 GzDopenWalkP.PC_GZD_MRET)) with (Z_to_bv 64 GzDopenWalkP.PC_GZD_MRET)
            by (symmetry; apply ret_pc_even; unfold GzDopenWalkP.PC_GZD_MRET; [lia| reflexivity]).
          pose proof HDSNP as HDS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_snprintf.SNP_DEPTH in HDS.
          pose proof HAT as HAT3. unfold GzDopenS.GZDOPEN_TICKS, GzOpenS.GZOPEN_TICKS in HAT3.
          destruct (GzDopenRunS.gzd_ticks_fresh (DState.d_alloc_n d) HAN ltac:(lia)) as (TF1 & TF2 & TM1 & TM2).
          pose proof TM2 as TM2'. rewrite TM1 in TM2'.
           
          assert (FA : forall (D : DS) t bl n,
                    DState.d_alloc_n (DState.sd_alloc_n (DState.sd_t (DState.sd_blocks D bl) t) n) = n)
            by (intros [] t bl n; reflexivity).
          assert (FB : forall (D : DS) t bl n,
                    DState.d_blocks (DState.sd_alloc_n (DState.sd_t (DState.sd_blocks D bl) t) n) = bl)
            by (intros [] t bl n; reflexivity).
          assert (FS : forall (D : DS) t bl n,
                    DState.d_sched32 (DState.sd_alloc_n (DState.sd_t (DState.sd_blocks D bl) t) n) = DState.d_sched32 D)
            by (intros [] t bl n; reflexivity).
          assert (FC : forall (D : DS) t bl n,
                    DState.d_cfg (DState.sd_alloc_n (DState.sd_t (DState.sd_blocks D bl) t) n) = DState.d_cfg D)
            by (intros [] t bl n; reflexivity).
          assert (A1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1) by (rewrite ED1, FA; exact TM1).
          assert (B1 : DState.d_blocks d1 = (pb, (blk_id kp, 19)) :: DState.d_blocks d) by (rewrite ED1, FB; reflexivity).
          assert (S1 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite ED1, FS; reflexivity).
          assert (C1 : DState.d_cfg d1 = DState.d_cfg d) by (rewrite ED1, FC; reflexivity).
           
          assert (INKP : In kp (LB ++ kp :: LBL)) by (apply in_or_app; right; left; reflexivity).
          pose proof CP2 as CP2'.
          destruct CP2' as ((MI2 & ST2 & AUX2 & RH2 & LR2 & RP2 & SYS2 & ERR2 & SCH2 & KEEP2) & (FRM2 & BRK2) & ND2 & IDS2).
          rewrite USK in ST2, RP2.
          destruct (GZ_RHEAP_BELOW _ _ _ _ RH2 INKP) as (KP0 & KP1 & KP2). rewrite KA in KP0, KP2. rewrite KS in KP1, KP2.
          pose proof (GZ_RHEAP_POS0 _ _ _ _ RH2 INKP) as KPP. rewrite KA in KPP.
          pose proof (GZ_RHEAP_IMG0 _ _ _ _ RH2 INKP) as KPI. rewrite KA, KS in KPI.
          destruct (GZ_RHEAP_SSP0 _ _ _ RH2) as [canary SSP2].
          pose proof (GZ_RHEAP_NODUP0 _ _ _ RH2) as NDI.
          assert (UPA : bv_unsigned (Z_to_bv 64 pa) = pa) by (rewrite unsigned_lit; lia).
          assert (KPNL : ~ In kp LBL).
          { intros Hk. pose proof NDI as N0. rewrite map_app in N0. cbn [map] in N0. apply NoDup_remove_2 in N0.
            apply N0. apply in_or_app. right. apply in_map. exact Hk. }
          assert (KPN : forall a, pa <= a < pa + 19 -> ~ GzCallP.gz_in_blks (LB ++ LBL) a).
          { intros a Ha (k & Hk & Hka).
            assert (Hk' : In k (LB ++ kp :: LBL))
              by (apply in_app_or in Hk; apply in_or_app; destruct Hk as [Hk|Hk]; [left; exact Hk| right; right; exact Hk]).
            assert (NE : blk_id k <> blk_id kp).
            { intros E. pose proof NDI as N0. rewrite map_app in N0. cbn [map] in N0. apply NoDup_remove_2 in N0.
              apply N0. rewrite <- E. apply in_or_app. apply in_app_or in Hk.
              destruct Hk as [Hk|Hk]; [left| right]; apply in_map; exact Hk. }
            apply (ivl_apart a _ _ _ _ (GZ_RHEAP_DISJ0 _ _ _ _ _ RH2 Hk' INKP NE) Hka). rewrite KA, KS. exact Ha. }
          assert (KPB : forall a, pa <= a < pa + 19 -> GzCallP.gz_in_blks (LB ++ kp :: LBL) a)
            by (intros a Ha; exists kp; split; [exact INKP| rewrite KA, KS; exact Ha]).
           
          assert (CPq : cpre (GZDOPEN_STACK_S - 32) GzDopenS.GZDOPEN_TICKS m1 st d LB LBL
                          (Z_to_bv 64 GzDopenWalkP.PC_GZD_MRET) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo B).
          { eapply GzDpostSeqP.gz_call_pre_push; try eassumption.
            all: lazymatch goal with
                 | |- context [GzDopenWalkP.PC_GZD_MRET] => unfold GzDopenWalkP.PC_GZD_MRET; vm_compute; reflexivity
                 | |- (_ mod 16 = 0) =>
                     replace (bv_unsigned sp - (bv_unsigned sp + -32)) with 32 by (clear - HLOD; lia); reflexivity
                 | |- _ => clear - HLOD HD32 HDS; lia
                 end. }
          assert (CP2n : cpre (GZDOPEN_STACK_S - 32) GzOpenS.GZOPEN_TICKS m2 st1 d1 LB (kp :: LBL)
                           (Z_to_bv 64 GzDopenWalkP.PC_GZD_ORET) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc2 lo B).
          { eapply GzDpostSeqP.gz_call_pre_next;
              [exact GZ_PRELRO_RPRES0| exact GZ_RPRES_CLIENT| exact GZ_TLS_CLIENT0| exact CPq| exact CP2| | | | | | | | ].
            - intros a [].
            - intros i _ [].
            - lia.
            - unfold GzDopenWalkP.PC_GZD_ORET; vm_compute; reflexivity.
            - exact S1.
            - exact C1.
            - lia.
            - unfold GzOpenS.GZOPEN_TICKS; lia. }
           
          cbv beta. rewrite (GzDopenRunS.gzd_k_some fd mode pb pf).
          refine (implM_evt DPSImg.psegsS _ st1 _ (fun ms => implM DPSImg.psegsS _ st1 _ ms) _ _ (fun ms' H => H)).
          eapply evt_mono.
          { apply (gzd_snp_step sp gp tp u0 u1 u2 a1 a0 ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                     (Z_to_bv 64 GzDopenWalkP.PC_GZD_MRET) F fc2 m2 pa lo fd junk canary).
            - exact HFD.
            - exact HS32.
            - exact CELLS.
            - exact ST2.
            - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_snprintf.SNP_DEPTH. lia.
            - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StdioFiles.GLOBALS_TOP. lia.
            - exact SSP2.
            - exact MI2.
            - exact FRM2.
            - exact KPP.
            - destruct KPI as [KPI|KPI]; [right; exact KPI| left; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StdioFiles.GLOBALS_TOP; lia].
            - lia.
            - lia.
            - lia. }
          intros ms2 (v0 & v1 & v2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5 & v6 & Ft & fc3 & junk' & m3 &
                      EMS3 & MU3 & WM3 & MI3 & FRM3 & FREG3 & ST3 & SSP3 & CELLS3).
          subst ms2.
           
          assert (SNPC : cpost (Z_to_bv 64 (bv_unsigned sp + -32)) tp LB (kp :: LBL) (fun a => pa <= a < pa + 19) lo m2 st1
                           d1 m3 (kp :: LBL) fc3 B).
          { apply (snp_cpost (GZDOPEN_STACK_S - 32) GzOpenS.GZOPEN_TICKS m2 st1 d1 LB (kp :: LBL)
                     (Z_to_bv 64 GzDopenWalkP.PC_GZD_ORET) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc2 lo B m3 fc3 pa 19);
              [lia| exact CP2n| exact KPB| rewrite USK; exact MU3| exact WM3| exact MI3| rewrite USK; exact ST3| exact FRM3]. }
          assert (CP3 : cpre (GZDOPEN_STACK_S - 32) GzOpenS.GZOPEN_TICKS m3 st1 d1 LB (kp :: LBL)
                          (Z_to_bv 64 GzDopenWalkP.PC_GZD_ORET) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc3 lo B).
          { eapply GzDpostSeqP.gz_call_pre_next;
              [exact GZ_PRELRO_RPRES0| exact GZ_RPRES_CLIENT| exact GZ_TLS_CLIENT0| exact CP2n| exact SNPC| | | | | | | | ].
            - exact KPB.
            - intros i Hi Hp.
              refine (GZ_RHEAP_TLS0 st1 (LB ++ kp :: LBL) m2 (bv_unsigned tp - 48 + i) RH2 (KPB _ Hp) _).
              rewrite HTPe. lia.
            - lia.
            - unfold GzDopenWalkP.PC_GZD_ORET; vm_compute; reflexivity.
            - reflexivity.
            - reflexivity.
            - lia.
            - unfold GzOpenS.GZOPEN_TICKS; lia. }
           
          pose proof (GzDopenRunS.gzdopen_path_len32 fd HS32) as PL.
          assert (BYP : bytes_at DPSImg.psegsS m3 pa (GzStateP.zbytes (GzDopenM.gzdopen_path fd ++ [0]))).
          { pose proof (rw_cells_bytes_at DPSImg.psegsS m3 pa _ CELLS3) as BY. cbn [cells_bytes cbytes] in BY.
            rewrite app_nil_r, app_assoc in BY. apply (proj1 (Mem.bytes_at_app DPSImg.psegsS m3 pa _ _)) in BY.
            destruct BY as [BY _]. unfold GzStateP.zbytes. rewrite map_app. exact BY. }
          assert (KEPTP : forall x, pa <= x < pa + 19 ->
                    rclientS (LB ++ kp :: LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) x
                    /\ ~ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp x).
          { intros x Hx. split; [apply GZ_RCLIENT_BLK0; exact (KPB x Hx)|].
            rewrite HTPe. exact (GZ_HEAP_APART_XSYS st1 _ m2 x RH2 (KPB x Hx)). }
           
          assert (MODEA : DrvAgree.magree DPSImg.psegsS
                            (fun x => bv_unsigned a1 <= x < bv_unsigned a1 + (Z.of_nat (length mode) + 1)) m m3).
          { intros x Hx64 Hx. destruct (KEPT x Hx) as [KC KX].
            assert (NS : x < lo \/ bv_unsigned sp <= x).
            { destruct (GZ_RCLIENT_SPLIT0 _ _ _ KC) as [XS|[XA|(k & Hk & Hka)]]; [right; exact XS| left; lia|].
              left. destruct (GZ_RHEAP_BELOW _ _ _ _ HR Hk) as (_ & _ & BK). lia. }
            assert (NP : ~ (pa <= x < pa + 19)).
            { intros Hp. apply (GZ_RCLIENT_FRESH0 st1 (LB ++ LBL) (LB ++ kp :: LBL) m2 (bv_unsigned sp) x RH2
                                  (KPB x Hp) (KPN x Hp)); [lia0| exact KC]. }
            destruct (DrvAgree.magree_of_munch DPSImg.psegsS _ m m1 MU1 WM1 x Hx64) as [E1 W1].
            { cbn [Frame.outside]. split; [lia0| exact I]. }
            destruct (magree_of_rpres _ _ _ m1 m2 RP2 x Hx64) as [E2 W2].
            { split; [apply (GZ_RCLIENT_MONO0 _ _ _ _ _ KC); [lia| intros H; exact H]|].
              intros [[]|Hxs]. exact (KX Hxs). }
            destruct (DrvAgree.magree_of_munch DPSImg.psegsS _ m2 m3 MU3 WM3 x Hx64) as [E3 W3].
            { cbn [Frame.outside]. split; [lia0| split; [exact NP| exact I]]. }
            split; [congruence| auto]. }
           
          apply (GzDopenKitP.zliftS_seq_cRT raw_malloc raw_free DPSImg.psegsS _ _ ZHooksD.G0
                   (fun hk => GzOpenM.gz_open_m hk (GzDopenM.gzdopen_path fd) fd mode) (fun g => GzDopenRunS.gzd_t pb g) d1 st1
                   (GzOpenS.gz_open_post DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                      gz_defrep gz_infrep (Z_to_bv 64 GzDopenWalkP.PC_GZD_ORET) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp a1
                      a0 (Z_to_bv 64 pa) s3 s4 s5 s6 s7 s8 s9 s10 s11 Ft fc3 LB (kp :: LBL) lo B m3 d1)).
          -- intros gh0 r gh' E. exact (GzDopenRunS.gz_open_m_sck ZHooksD.G0 _ fd mode gh0 r gh' E).
          -- intros g. exact (GzDopenRunS.gzd_t_lfr ZHooksD.G0 pb g).
          -- intros g gh' _. exact (GzDopenRunS.gzd_t_tot ZHooksD.G0 pb g).
          -- intros g gh0 r gh' E. exact (GzDopenRunS.gzd_t_sck ZHooksD.G0 pb g gh0 r gh' E).
          --  
             pose proof (HOPEN (fun a n => str_out a n \/ (pa <= a /\ a + n <= pa + 19))) as HO.
             unfold GzOpenSB.gz_open_spec_s_stmtB in HO.
             refine (HO (Z_to_bv 64 GzDopenWalkP.PC_GZD_ORET) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp v0 v1 v2 a1 a0
                       (Z_to_bv 64 pa) a0 a1 va3 va4 va5 va6 va7 (Z_to_bv 64 pa) s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6
                       Ft fc3 m3 st1 d1 LB (kp :: LBL) (GzDopenM.gzdopen_path fd) mode fd lo B _ _ _ _ _ _ _ _ _ _ _).
             ++ unfold GzOpenS.cstr, GzCallP.cstr_at. rewrite UPA.
                split; [exact BYP|]. split; [exact (GzDopenRunS.gzdopen_path_bytes fd)|]. right. lia.
             ++ rewrite UPA. exact KPP.
             ++ unfold GzOpenS.kept, GzCallP.gz_str_kept. rewrite UPA. intros x Hx. apply KEPTP. lia.
             ++ unfold GzOpenSB.path_slackB. rewrite UPA. exists kp. split; [exact INKP|].
                split; [rewrite KA; lia|]. split; [rewrite KA, KS; lia|].
                unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. left. apply KEPTP. lia.
             ++ exact (GzDopenRunS.gzdopen_path_max fd).
             ++ exact HFD.
             ++ exact HS32.
             ++ unfold GzOpenS.cstr, GzCallP.cstr_at in CSTR |- *. destruct CSTR as (CB0 & CF & CS).
                split; [| split; [exact CF| left; exact CS]].
                apply (DrvAgree.bytes_at_magree DPSImg.psegsS _ m m3 _ _ MODEA CB0).
                intros x Hx. unfold GzStateP.zbytes in Hx. rewrite length_map, length_app in Hx. cbn [length] in Hx. lia.
             ++ exact HA1.
             ++ unfold GzOpenS.kept, GzCallP.gz_str_kept in KEPT |- *. intros x Hx. destruct (KEPT x Hx) as [KC KX].
                split; [| exact KX]. rewrite USK.
                apply (GZ_RCLIENT_MONO0 _ _ _ _ _ KC); [lia|]. intros (k & Hk & Hka). exists k. split; [| exact Hka].
                apply in_app_or in Hk. apply in_or_app. destruct Hk as [Hk|Hk]; [left; exact Hk| right; right; exact Hk].
             ++ exact (GzDopenKitP.cpre_depth DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                         (GZDOPEN_STACK_S - 32) GzOpenS.GZOPEN_TICKS GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS _ _ _ _ _ _ _
                         _ _ _ _ ltac:(lia) ltac:(lia) CP3).
          --  
             intros r gh1 EOPEN d2 st2 ms3 EAN2 ES2 EC2 Q2.
             cbv beta iota in Q2.
             destruct Q2 as (w0 & w1 & w2 & wa1 & wa2 & wa3 & wa4 & wa5 & wa6 & wa7 & w3 & w4 & w5 & w6 & m4 & LBL2 & p' &
                             F4 & fc4 & EMS4 & CP4 & BK4 & LK4 & HR4 & FREG4).
             subst ms3.
             replace (ret_pc (Z_to_bv 64 GzDopenWalkP.PC_GZD_ORET)) with (Z_to_bv 64 GzDopenWalkP.PC_GZD_ORET)
               by (symmetry; apply ret_pc_even; unfold GzDopenWalkP.PC_GZD_ORET; [lia| reflexivity]).
              
             pose proof (GzDopenRunS.gz_open_m_tick ZHooksD.G0 _ fd mode _ r gh1 EOPEN) as TK.
             cbn [ZHooksS.gs_tick ZHooksS.gs0] in TK. rewrite A1 in TK. rewrite <- EAN2 in TK.
             pose proof (GzDopenRunS.gzd_ticks_after (DState.d_alloc_n d) (DState.d_alloc_n d2) HAN ltac:(lia) TK) as TK2.
             pose proof CP4 as CP4'.
             destruct CP4' as ((MI4 & ST4 & AUX4 & RH4 & LR4 & RP4 & SYS4 & ERR4 & SCH4 & KEEP4) & (FRM4 & BRK4) & ND4 & IDS4).
             rewrite USK in ST4, RP4.
              
             assert (LKP1 : ZHooksD.blk_lookup pb (DState.d_blocks d1) = Some (blk_id kp, 19))
               by (rewrite B1; cbn; rewrite N.eqb_refl; reflexivity).
             assert (BMP1 : bmapS (DState.d_blocks d1) (kp :: LBL) pb = Some kp) by (rewrite B1; apply GZ_BMAP_HEAD0).
             assert (LKP2 : ZHooksD.blk_lookup pb (DState.d_blocks d2) = Some (blk_id kp, 19)).
             { destruct (BK4 pb _ LKP1) as [E|E]; [exact E|]. exfalso.
               apply (E kp (or_introl eq_refl) eq_refl pa). rewrite KA, KS. lia. }
             assert (INKP2 : In kp LBL2) by exact (LK4 pb _ kp LKP1 LKP2 BMP1).
             pose proof (GZ_RHEAP_NODUP0 _ _ _ RH4) as ND4i.
             assert (NDL2 : List.NoDup (map blk_id LBL2)) by (rewrite map_app in ND4i; exact (NoDup_app_remove_l _ _ ND4i)).
             assert (BMP2 : bmapS (DState.d_blocks d2) LBL2 pb = Some kp)
               by exact (GZ_BMAP_KEEP0 _ _ _ _ pb kp LR2 LR4 NDL2 BMP1 (eq_trans LKP2 (eq_sym LKP1)) INKP2).
              
             assert (CPF : cpre FREE_STACK_S 0 m4 st2 d2 LB LBL2 (Z_to_bv 64 GzDopenWalkP.PC_GZD_FRET)
                             (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc4 lo B).
             { eapply GzDpostSeqP.gz_call_pre_next;
                 [exact GZ_PRELRO_RPRES0| exact GZ_RPRES_CLIENT| exact GZ_TLS_CLIENT0| exact CP3| exact CP4| | | | | | | | ].
               - intros a [].
               - intros i _ [].
               - lia.
               - unfold GzDopenWalkP.PC_GZD_FRET; vm_compute; reflexivity.
               - exact ES2.
               - exact EC2.
               - lia0.
               - lia0. }
              
             refine (implM_evt DPSImg.psegsS _ st2 _ (fun ms => implM DPSImg.psegsS _ st2 _ ms) _ _ (fun ms' H => H)).
             eapply evt_mono; [apply GzDopenWalkP.gzd_oret|].
             intros ms5 (x0 & x1 & x2 & xa1 & xa2 & xa3 & xa4 & xa5 & xa6 & xa7 & x3 & x4 & x5 & x6 & EMS5). subst ms5.
             eapply (ZliftThenP.zliftS_then raw_malloc raw_free DPSImg.psegsS _ _ ZHooksD.G0 (GzDopenRunS.gzd_t pb r)
                       (fun hk => ZHooksS.gh_free hk pb) _ (fun _ => r)).
             ++ reflexivity.
             ++ intros u g. reflexivity.
             ++ apply (HFREE (Z_to_bv 64 GzDopenWalkP.PC_GZD_FRET) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp x0 x1 x2
                         (Z_to_bv 64 p') a0 (Z_to_bv 64 pa) xa1 xa2 xa3 xa4 xa5 xa6 xa7 (Z_to_bv 64 pa) s3 s4 s5 s6 s7 s8 s9 s10
                         s11 x3 x4 x5 x6 F4 fc4 m4 st2 d2 LB LBL2 pb kp lo B).
                ** unfold GzCloseCalleeS.ids_listed. split.
                   --- apply NoDup_ListNoDup. constructor; [intros []| constructor].
                   --- intros b Hb. destruct Hb as [Hb|[]]. subst b.
                       split; [rewrite LKP2; discriminate| exists kp; split; [exact BMP2| exact INKP2]].
                ** exact BMP2.
                ** rewrite UPA, KA. reflexivity.
                ** exact CPF.
             ++  
                intros u g1 _ d3 st3 ms6 (Q3 & FREG6).
                unfold GzCloseCalleeS.callee_post in Q3.
                destruct Q3 as (y0 & y1 & y2 & ya0 & ya1 & ya2 & ya3 & ya4 & ya5 & ya6 & ya7 & y3 & y4 & y5 & y6 & F6 & fc6 &
                                m5 & LBL3 & EMS6 & CP6 & FP6 & _).
                subst ms6. unfold MS in FREG6. cbn [ms_fregs] in FREG6. subst F6.
                replace (ret_pc (Z_to_bv 64 GzDopenWalkP.PC_GZD_FRET)) with (Z_to_bv 64 GzDopenWalkP.PC_GZD_FRET)
                  by (symmetry; apply ret_pc_even; unfold GzDopenWalkP.PC_GZD_FRET; [lia| reflexivity]).
                pose proof CP6 as CP6'.
                destruct CP6' as ((MI6 & ST6 & AUX6 & RH6 & LR6 & RP6 & SYS6 & ERR6 & SCH6 & KEEP6) & (FRM6 & BRK6) & ND6 & IDS6).
                rewrite USK in ST6, RP6.
                 
                assert (FPK : forall a, GzStateP.gz_blks_fp (bmapS (DState.d_blocks d2) LBL2) [pb] a -> pa <= a < pa + 19).
                { intros a (b & k & Hb & Hk & Hka). destruct Hb as [Hb|[]]. subst b. rewrite BMP2 in Hk.
                  injection Hk as Hk. subst k. rewrite KA, KS in Hka. exact Hka. }
                 
                assert (FR5 : GzDopenWalkP.gzd_frame m5 sp ra s0 s1 s2).
                { eapply gzd_frame_keep; [exact HD32| exact PRE| exact CP6| intros a Ha Hx; pose proof (FPK a Hx); lia0|].
                  eapply gzd_frame_keep; [exact HD32| exact PRE| exact CP4| intros a _ []|].
                  eapply gzd_frame_keep; [exact HD32| exact PRE| exact SNPC| intros a Ha Hx; cbv beta in Hx; lia0|].
                  eapply gzd_frame_keep; [exact HD32| exact PRE| exact CP2| intros a _ []| exact FR1]. }
                 
                eapply evt_mono.
                { apply (GzDopenWalkP.gzd_fret lo Hlo (Z_to_bv 64 GzDopenWalkP.PC_GZD_FRET) ra sp gp tp y0 y1 y2 s0 s1
                           (Z_to_bv 64 p') a0 ya0 ya1 ya2 ya3 ya4 ya5 ya6 ya7 s2 (Z_to_bv 64 pa) s3 s4 s5 s6 s7 s8 s9 s10 s11
                           y3 y4 y5 y6 F4 fc6 m5); [exact FR5| exact ST6| exact LO32| exact SP63| exact MI6]. }
                intros ms7 (z0 & z1 & z2 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z3 & z4 & z5 & z6 & m6 &
                            EMS7 & MU7 & WM7 & MI7 & ST7).
                 
                assert (NPB : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> x <> pb).
                { intros x e Lx Ex. subst x. destruct HIDS as [FAx _]. rewrite Forall_forall in FAx.
                  pose proof (FAx _ (GzGrantLaws.grant_lookup_in _ _ _ Lx)) as LT. cbn [fst] in LT.
                  rewrite EPB, Z2N.id in LT by lia. lia. }
                assert (LK1 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                                ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e).
                { intros x e Lx. rewrite B1. cbn.
                  destruct (pb =? x)%N eqn:Ex; [apply N.eqb_eq in Ex; exfalso; exact (NPB x e Lx (eq_sym Ex))| exact Lx]. }
                 
                assert (D12 : GzCallP.gz_dpost DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                (Z_to_bv 64 (bv_unsigned sp + -32)) tp LB LBL
                                (fun a => (fun _ : Z => False) a \/ (fun a => pa <= a < pa + 19) a) lo m1 st1 d1 m3 (kp :: LBL) B).
                { eapply GzDpostSeqP.gz_dpost_trans;
                    [exact GZ_RPRES_TRANS| exact GZ_RPRES_WEAKEN| exact GZ_RPRES_LIST0| exact (proj1 CP2)| exact (proj1 SNPC)|].
                  intros b Hb. left. right. exact Hb. }
                assert (D123 : GzCallP.gz_dpost DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                 (Z_to_bv 64 (bv_unsigned sp + -32)) tp LB LBL
                                 (fun a => (fun a => (fun _ : Z => False) a \/ (fun a => pa <= a < pa + 19) a) a
                                           \/ (fun _ : Z => False) a) lo m1 st2 d2 m4 LBL2 B).
                { eapply GzDpostSeqP.gz_dpost_trans;
                    [exact GZ_RPRES_TRANS| exact GZ_RPRES_WEAKEN| exact GZ_RPRES_LIST0| exact D12| exact (proj1 CP4)|].
                  intros b Hb. left. right. exact Hb. }
                assert (D1234 : GzCallP.gz_dpost DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                  (Z_to_bv 64 (bv_unsigned sp + -32)) tp LB LBL
                                  (fun a => (fun a => (fun a => (fun _ : Z => False) a \/ (fun a => pa <= a < pa + 19) a) a
                                                      \/ (fun _ : Z => False) a) a
                                            \/ GzStateP.gz_blks_fp (bmapS (DState.d_blocks d2) LBL2) [pb] a)
                                  lo m1 st3 d3 m5 LBL3 B).
                { eapply GzDpostSeqP.gz_dpost_trans;
                    [exact GZ_RPRES_TRANS| exact GZ_RPRES_WEAKEN| exact GZ_RPRES_LIST0| exact D123| exact (proj1 CP6)|].
                  destruct D123 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & K123). exact K123. }
                assert (CS : cpost sp tp LB LBL (fun a => pa <= a < pa + 19) lo m st3 d3 m6 LBL3 fc6 B).
                { eapply (GzDpostSeqP.gz_call_post_seq DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                           GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS
                           GZ_RPRES_WEAKEN GZDOPEN_STACK_S m st d LB LBL sp (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo B m1 m5 m6
                           _ (fun a => pa <= a < pa + 19) st3 d3 LBL3 fc6 (proj1 PRE)); rewrite ?USK.
                  - lia.
                  - exact MU1.
                  - exact WM1.
                  - exact (conj D1234 (proj2 CP6)).
                  - intros x _. apply MU7. exact I.
                  - exact WM7.
                  - exact MI7.
                  - exact (proj2 (Frame.stk_split DPSImg.psegsS m6 lo (bv_unsigned sp + -32) (bv_unsigned sp) ST7 ltac:(lia0))).
                  - intros a' [[[[]|H]|[]]|H]; [exact H| exact (FPK a' H)]. }
                unfold GzOpenS.gz_open_post.
                exists z0, z1, z2, za1, za2, za3, za4, za5, za6, za7, z3, z4, z5, z6, m6, LBL3, p', F4, fc6.
                split; [exact EMS7|].
                split.
                {  
                  destruct CS as ((CMI & CST & CAUX & CRH & CLR & CRP & CSYS & CERR & CSCH & CKEEP) & CX).
                  split; [| exact CX].
                  refine (conj CMI (conj CST (conj CAUX (conj CRH (conj CLR (conj _ (conj CSYS (conj CERR (conj CSCH _))))))))).
                  - apply (GZ_RPRES_RESTRICT0 _ _ _ _ _ _ CRP). intros a [Ha|Ha] Hc; [exfalso| right; exact Ha].
                    apply (GZ_RCLIENT_FRESH0 st1 (LB ++ LBL) (LB ++ kp :: LBL) m2 (bv_unsigned sp) a RH2 (KPB a Ha) (KPN a Ha));
                      [lia0| exact Hc].
                  - intros k Hk. destruct (CKEEP k Hk) as [Hk3|Hk3]; [left; exact Hk3| right].
                    intros a Ha. apply (KPN a (Hk3 a Ha)). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. }
                split.
                {  
                  intros x e Lx. pose proof (LK1 x e Lx) as Lx1.
                  destruct (BK4 x e Lx1) as [Lx2|Hn]; [left| right].
                  - destruct FP6 as (_ & FL & _ & _). rewrite FL. cbn [existsb].
                    destruct (N.eqb x pb) eqn:Ex; cbn [orb];
                      [apply N.eqb_eq in Ex; exfalso; exact (NPB x e Lx Ex)| exact Lx2].
                  - intros k Hk. apply Hn. right. exact Hk. }
                split.
                {  
                  intros x e k Lx L3x Bx. pose proof (LK1 x e Lx) as Lx1.
                  assert (Lx2 : ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e).
                  { destruct FP6 as (_ & FL & _ & _). rewrite FL in L3x. cbn [existsb] in L3x.
                    destruct (N.eqb x pb) eqn:Ex; cbn [orb] in L3x; [discriminate| exact L3x]. }
                  assert (Ik : In k LBL) by exact (BMAP_IN0 _ _ _ _ Bx).
                  assert (B1x : bmapS (DState.d_blocks d1) (kp :: LBL) x = Some k).
                  { apply (GZ_BMAP_KEEP0 (DState.d_blocks d) LBL (DState.d_blocks d1) (kp :: LBL) x k HL LR2);
                      [| exact Bx| exact (eq_trans Lx1 (eq_sym Lx))| right; exact Ik].
                    pose proof NDI as N0. rewrite map_app in N0. exact (NoDup_app_remove_l _ _ N0). }
                  assert (Ik2 : In k LBL2) by exact (LK4 x e k Lx1 Lx2 B1x).
                  destruct FP6 as (_ & _ & FK & _). apply FK; [exact Ik2|].
                  intros b Hb E. destruct Hb as [Hb|[]]. subst b. rewrite BMP2 in E. injection E as E. subst k.
                  exact (KPNL Ik). }
                split.
                {  
                  destruct r as [g|]; [| exact HR4].
                  destruct HR4 as (REP4 & IH4 & PO4).
                  destruct (GzDopenRunS.gz_open_m_opened ZHooksD.G0 _ fd mode _ g gh1 EOPEN) as (gm & fd' & st0 & EG).
                  cbn [ZHooksS.gs_tick ZHooksS.gs0] in EG. rewrite A1 in EG.
                  assert (GBL : gz_blks g = [Z.to_N (DState.d_alloc_n d + 1); Z.to_N (DslBytes.m32 (DState.d_alloc_n d + 1 + 1))])
                    by (rewrite EG; reflexivity).
                  assert (GNP : forall b, In b (gz_blks g) -> b <> pb).
                  { rewrite GBL. intros b [Hb|[Hb|[]]]; subst b; rewrite EPB; rewrite <- TM1; [exact TF1| exact TF2]. }
                  assert (GRA : forall b, In b (gz_blks g) -> DState.d_alloc_n d1 <= Z.of_N b).
                  { rewrite GBL, A1. intros b [Hb|[Hb|[]]]; subst b;
                      [rewrite Z2N.id by lia; lia| rewrite TM2', Z2N.id by lia; lia]. }
                  assert (KNE : forall b k, In b (gz_blks g) -> bmapS (DState.d_blocks d2) LBL2 b = Some k -> k <> kp).
                  { intros b k Hb Lk Ek. subst k.
                    destruct (GZ_GRANT_UNKEPT0 st2 LB (kp :: LBL) LBL2 m4 d1 d2 b kp RH4 LR2 LR4 ND4 IDS2 (GRA b Hb) Lk)
                      as [_ UK].
                    exact (UK pb _ LKP1 LKP2 BMP1). }
                  assert (L32 : forall b, In b (gz_blks g) ->
                                  bmapS (DState.d_blocks d3) LBL3 b = bmapS (DState.d_blocks d2) LBL2 b).
                  { intros b Hb. destruct IH4 as (_ & IN4 & _). destruct (IN4 b Hb) as (k & Lk & Ik).
                    destruct FP6 as (_ & _ & _ & FBK). rewrite Lk. apply FBK; [| exact Lk].
                    intros [Hb'|[]]. exact (GNP b Hb (eq_sym Hb')). }
                  assert (IH6 : GzStateP.gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g LBL3).
                  { destruct IH4 as (NDg & INg & INJg). split; [exact NDg|]. split.
                    - intros b Hb. destruct (INg b Hb) as (k & Lk & Ik). exists k. split; [rewrite (L32 b Hb); exact Lk|].
                      destruct FP6 as (_ & _ & FK & _). apply FK; [exact Ik|].
                      intros b' Hb' E. destruct Hb' as [Hb'|[]]. subst b'.
                      rewrite BMP2 in E. injection E as E. exact (KNE b k Hb Lk (eq_sym E)).
                    - intros b1 b2 k1 k2 H1 H2 E1 E2. rewrite (L32 b1 H1) in E1. rewrite (L32 b2 H2) in E2.
                      exact (INJg b1 b2 k1 k2 H1 H2 E1 E2). }
                  assert (MAG : DrvAgree.magree DPSImg.psegsS (GzStateP.gzfp (bmapS (DState.d_blocks d2) LBL2) p' g) m4 m6).
                  { intros a Ha64 Hfp.
                    assert (AIN : exists k, In k LBL2 /\ k <> kp /\ blk_addr k <= a < blk_addr k + blk_size k).
                    { destruct IH4 as (_ & INg & _). destruct Hfp as [Hs|(b & k & Hb & _ & Lk & Hka)].
                      - destruct REP4 as (pa0 & ma0 & ia0 & oa0 & nx0 & stz & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                                          pd1 & pd2 & zz1 & zz2 & (k & Lk & KA' & KS') & _).
                        assert (Hself : In (gz_self g) (gz_blks g)) by (left; reflexivity).
                        destruct (INg _ Hself) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as Lk'. subst k'.
                        exists k. split; [exact Ik'|]. split; [exact (KNE _ k Hself Lk)| clear - Hs KA' KS'; lia].
                      - destruct (INg b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as Lk'. subst k'.
                        exists k. split; [exact Ik'|]. split; [exact (KNE b k Hb Lk)| exact Hka]. }
                    destruct AIN as (k & Ik & Nk & Hka).
                    assert (Ikl : In k (LB ++ LBL2)) by (apply in_or_app; right; exact Ik).
                    assert (INB : GzCallP.gz_in_blks (LB ++ LBL2) a) by (exists k; split; [exact Ikl| exact Hka]).
                    assert (INKPl : In kp (LB ++ LBL2)) by (apply in_or_app; right; exact INKP2).
                    assert (NKP : ~ (pa <= a < pa + 19)).
                    { intros Hp. assert (NE : blk_id k <> blk_id kp).
                      { intros E. apply Nk. exact (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL2 k kp NDL2 Ik INKP2 E). }
                      apply (ivl_apart a _ _ _ _ (GZ_RHEAP_DISJ0 _ _ _ _ _ RH4 Ikl INKPl NE) Hka). rewrite KA, KS. exact Hp. }
                    destruct (magree_of_rpres _ _ _ m4 m5 RP6 a Ha64) as [E5 W5].
                    { split; [apply GZ_RCLIENT_BLK0; exact INB|]. intros [Hx|Hx].
                      - exact (NKP (FPK a Hx)).
                      - rewrite HTPe in Hx. exact (GZ_HEAP_APART_XSYS _ _ _ _ RH4 INB Hx). }
                    destruct (DrvAgree.magree_of_munch DPSImg.psegsS [] m5 m6 MU7 WM7 a Ha64 I) as [E6 W6].
                    split; [congruence| auto]. }
                  split.
                  { exact (GzDopenKitP.gzrep_agree_open DPSImg.psegsS gz_defrep gz_infrep m4 m6 _ _ p' g ltac:(rewrite EG; reflexivity) ltac:(rewrite EG; reflexivity)
                             ltac:(rewrite EG; reflexivity) ltac:(rewrite EG; reflexivity) REP4 L32 MAG). }
                  split; [exact IH6| exact PO4]. }
                 
                intros kk Hk. rewrite (FREG4 kk Hk). exact (FREG3 kk Hk).
        *  
          cbv beta iota in HM.
          destruct HM as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F2 & fc2 & m2 &
                          LBL2 & a & EMS2 & CP2 & MR2).
          cbn [GzMallocCalleeS.malloc_res] in MR2. destruct MR2 as (A0 & ELBL & ED1). subst a LBL2 ms1.
          unfold MS in FREG. cbn [ms_fregs] in FREG. subst F2.
          unfold GzDopenRunS.gzd_k.
          refine (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free DPSImg.psegsS _ ZHooksD.G0 None d1 st1 _ _) _).
          apply implM_ret.
          replace (ret_pc (Z_to_bv 64 GzDopenWalkP.PC_GZD_MRET)) with (Z_to_bv 64 GzDopenWalkP.PC_GZD_MRET)
            by (symmetry; apply ret_pc_even; unfold GzDopenWalkP.PC_GZD_MRET; [lia| reflexivity]).
          pose proof CP2 as CP2'. destruct CP2' as ((MI2 & ST2 & _) & _). rewrite USK in ST2.
          eapply evt_mono.
          { apply (GzDopenWalkP.gzd_mret_null lo Hlo);
              [eapply gzd_frame_keep; [exact HD32| exact PRE| exact CP2| intros a' _ Hf; exact Hf| exact FR1]
              | exact ST2| lia| lia| exact MI2]. }
          intros ms' (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & EMS & MU3 & WM3 & MI3 & ST3).
          unfold GzOpenS.gz_open_post.
          exists u0, u1, u2, ua1, ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, m3, LBL, 0, F, fc2.
          split; [exact EMS|].
          split.
          { apply (GzDpostSeqP.gz_call_post_seq DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                     GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS
                     GZ_RPRES_WEAKEN GZDOPEN_STACK_S m st d LB LBL sp (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo B m1 m2 m3
                     (fun _ => False) (fun _ => False) st1 d1 LBL fc2 (proj1 PRE)); rewrite ?USK.
            - lia.
            - exact MU1.
            - exact WM1.
            - exact CP2.
            - intros x _. apply MU3. exact I.
            - exact WM3.
            - exact MI3.
            - exact (proj2 (Frame.stk_split DPSImg.psegsS m3 lo (bv_unsigned sp + -32) (bv_unsigned sp) ST3 ltac:(lia))).
            - intros a' H. exact H. }
          split; [subst d1; intros x e H; left; exact H|].
          split; [intros x e k _ _ Hk; exact (BMAP_IN0 _ _ _ _ Hk)|].
          split; [reflexivity|].
          intros k _. reflexivity.
  Qed.
End GzDopenPf.
