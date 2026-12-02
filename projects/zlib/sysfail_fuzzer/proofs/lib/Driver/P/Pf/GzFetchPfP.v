(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP TrampSysStmt SysCellsP GzDpostSeqP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzReadPW2C GzErrNullP GzRclientLaws.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostNarrowP GzLoopAccP GzLoopNewP GzBmapLawsP GzGrantLaws.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzReadRunPd GzRunFacts GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzFetchTurnP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPf GzReadUiPf GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Nodes Decode FP InitMem Frame CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadTurnKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzFetchWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzLoadWalkKitP GzFetchCopyLoopP GzFetchCopyModelP GzFetchCopyRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStrErrCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzErrCallSegP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS SysStateBody GzReadFacts.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation PS := DPSImg.psegsS.
#[local] Abbreviation SB := AddrPS.d_fabsent.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

 
Definition GF_GROUPS : list nat :=
  [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1]%nat.
Local Ltac split_groups H ns0 :=
  let ns := eval cbv delta [GF_GROUPS] in ns0 in
  lazymatch ns with
  | (?n :: ?r)%list =>
      lazymatch r with
      | nil => idtac
      | _ =>
          lazymatch type of H with
          | rw_cells ?segs ?m ?A ?cs =>
              let K := fresh "K" in let R := fresh "R" in
              change cs with (firstn n cs ++ skipn n cs) in H;
              destruct (proj1 (rw_cells_app segs m A (firstn n cs) (skipn n cs)) H) as [K R]; clear H;
              cbn [firstn skipn] in K, R;
              cbn [cells_size csize Nat.add] in R;
              repeat match type of R with context [Z.of_nat ?k] =>
                let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v in R end;
              repeat match type of R with context [Z.add (Z.add ?B ?x) ?y] =>
                is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y)%Z in
                replace (Z.add (Z.add B x) y) with (Z.add B v) in R by ring end;
              split_groups R r
          end
      end
  end.

Local Ltac gf_zsz :=
  repeat match goal with |- context [Z.of_nat ?k] =>
    let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end.



Lemma gf_cells_upd2 : forall (m m' : mem) (A : Z) (pre : list cell) (c1 c2 d1 d2 : cell) (post : list cell) (l h : Z),
  rw_cells PS m A (pre ++ c1 :: c2 :: post) -> Frame.wmono PS m m' -> Frame.munch [(l, h)] m m' ->
  0 <= A ->
  A + Z.of_nat (cells_size pre) + Z.of_nat (cells_size [c1; c2]) + Z.of_nat (cells_size post) <= 2^64 ->
  l = A + Z.of_nat (cells_size pre) -> h = l + Z.of_nat (csize c1) + Z.of_nat (csize c2) ->
  csize d1 = csize c1 -> csize d2 = csize c2 ->
  rw_cells PS m' l [d1] -> rw_cells PS m' (l + Z.of_nat (csize c1)) [d2] ->
  rw_cells PS m' A (pre ++ d1 :: d2 :: post).
Proof.
  intros m m' A pre c1 c2 d1 d2 post l h H WM MUN A0 A64 El Eh S1 S2 H1 H2.
  assert (AG : forall a, 0 <= a < 2^64 -> a < l \/ h <= a -> m' (Mem.wa a) = m (Mem.wa a)).
  { intros a Ra Ha. apply (GzErrNullP.munch1w m m' l h (Mem.wa a) MUN). rewrite Mem.wa_unsigned by exact Ra. exact Ha. }
  apply (proj1 (rw_cells_app PS m A pre (c1 :: c2 :: post))) in H. destruct H as [K R].
  change (c1 :: c2 :: post) with ([c1; c2] ++ post) in R.
  apply (proj1 (rw_cells_app PS m _ [c1; c2] post)) in R. destruct R as [_ R2].
  cbn [cells_size] in A64, R2.
  apply (proj2 (rw_cells_app PS m' A pre (d1 :: d2 :: post))). split.
  - apply (GzStateP.rw_cells_agree PS m m' A pre K WM). intros a Ha. apply AG; [clear - Ha A0 A64; lia| left; clear - Ha El; lia].
  - change (d1 :: d2 :: post) with ([d1; d2] ++ post).
    apply (proj2 (rw_cells_app PS m' _ [d1; d2] post)). split.
    + change [d1; d2] with ([d1] ++ [d2]). apply (proj2 (rw_cells_app PS m' _ [d1] [d2])). split.
      * rewrite <- El. exact H1.
      * cbn [cells_size].
        match goal with |- rw_cells _ _ ?X _ => replace X with (l + Z.of_nat (csize c1)) by (clear - El S1; lia) end.
        exact H2.
    + cbn [cells_size].
      match type of R2 with rw_cells _ _ ?Y _ =>
        match goal with |- rw_cells _ _ ?X _ => replace X with Y by (clear - S1 S2; lia) end end.
      apply (GzStateP.rw_cells_agree PS m m' _ post R2 WM). intros a Ha.
      apply AG; [clear - Ha A0 A64; lia| right; clear - Ha El Eh; lia].
Qed.



Definition fetch_turn_keep_stmt : Prop :=
  (forall (g : gzst) (gh : ZHooksS.zgS) (r : Z) (g1 : gzst) (gh1 : ZHooksS.zgS), GzReadM.gz_rinv g ->
     GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet ((r, g1), gh1) ->
     (r = 0 \/ r = -1)
     /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ (r <> -1 -> gz_how g1 <> LOOK -> 0 < gz_size g1))
  /\ (forall (c : nat) (g : gzst) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g1 : gzst) (gh1 : ZHooksS.zgS),
        GzReadM.gz_rinv g -> gz_how g = GZIP ->
        GzReadFuel.rd_decomp StrError.strerror_m c (ZHooksS.hooksS ZHooksD.G0) g GzReadM.GzToOut (2 * gz_size g) gh
          = Prog.MRet ((r, bytes, g1), gh1) ->
        (r = 0 \/ r = -1) /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_size g1 = gz_size g).

 
Lemma fetch_turn_keep : fetch_turn_keep_stmt.
Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadTurnKeep.turn_keep. Qed.



Definition frest_copy (bo : N) (oo : list Z) (r : Z * list Z * gzst)
    : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (Z * gzst) :=
  fun _ => let '(rc, bytes, g1) := r in
           let g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1) in
           if rc =? -1 then ZIface.sret (-1, g2) else ZIface.sret (0, g2).
Lemma floop_copy : forall (f n : nat) (g : gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS) (bo : N) (oo : list Z),
  (gz_how g =? LOOK) = false -> (gz_how g =? COPY) = true -> gz_out g = Some (bo, oo) ->
  GzFetchModelP.floop f (S n) g hk
  = ZIface.sbind (GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk
                    (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) (2 * gz_size g))
      (fun r => frest_copy bo oo r hk).
Proof.
  intros f n g hk bo oo H1 H2 H3. unfold GzFetchModelP.floop. cbn [GzReadM.gz_fetch_loop]. rewrite H1, H2, H3.
  reflexivity.
Qed.

Section GzFetchPfP.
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

  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc PS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc PS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME PS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc PS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc PS rpresS.
  Hypothesis GZ_RHEAP_HSTORE : @GzCallP.GZ_RHEAP_HSTORE rc PS RHEAP.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc PS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : @GzCallP.GZ_RAUXV_HSTORE rc PS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SB RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME PS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME PS gz_infrep.

  

  Variable TF : Z.
  Hypothesis TF8 : 8 <= TF.

   
  Definition gf_hpre (g : gzst) : Prop :=
    GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
    /\ (gz_how g = COPY -> gz_avail_in g = 0)
    /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
    /\ (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0).
  Definition gf_q (p : Z) (g : gzst) (r : Z * gzst) (L : N -> option block) (m' : mem) (L' : N -> option block) : Prop :=
    GzReadPW2.rd_hpostW2 PS gz_defrep gz_infrep snd p r m' L' /\ GzReadPW2.blk_mkeep g (snd r) L L'
    /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r).
  Definition gf_contract (DF : Z) (p : Z) (g : gzst) (a1 a2 : word) (f : nat) : Prop :=
    @GzReadPW2.rd_contractBKDH rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep (Z * gzst) DF TF AddrPS.f_gz_fetch
      (fun hk => GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                   (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f g)
      fst p g a1 a2 gf_hpre (GzReadPW2.rd_f2s g) (fun _ _ _ => True) GzReadP.no_buf
      snd (fun r d' => GzReadPW2.rd_f2s (snd r) d') (gf_q p g).

   
  Lemma gf_contract_stmt : forall DF : Z, TF = GzReadPW2.GZFETCH_TICKS_W ->
    (forall p g a1 a2 (f : nat), (GzReadM.GZ_RD_FUEL <= f)%nat -> gf_contract DF p g a1 a2 f) ->
    @GzReadPW2C.gz_fetch_stmtPW2 rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep AddrPS.f_gz_fetch DF.
  Proof using Type. intros DF E H. unfold gf_contract in H. rewrite E in H. exact H. Qed.

  

  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
   
  Variables DL DD : Z.
  Hypothesis HLOOK : @GzReadPW2C.gz_look_stmtPW2 rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_look DL.
  Hypothesis HDECOMP : @GzReadPW2C.gz_decomp_out_stmtPW2 rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
    prelro0S rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_decomp DD.

   
  Lemma gz_fetch_ser : forall (p : Z) (g : gzst) (a1 a2 : word) (f : nat) (DF : Z), 48 <= DF ->
    GzReadM.gz_serious g && (gz_again g =? 0) = true ->
    gf_contract DF p g a1 a2 f.
  Proof using BMAP_IN FDH FIH GZ_HEAP_APART_XSYS GZ_PRELRO_FRAME GZ_RAUXV_FRAME GZ_RAUXV_HSTORE GZ_RHEAP_BELOW
              GZ_RHEAP_FRAME GZ_RHEAP_HSTORE GZ_RHEAP_POS GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_X
              GZ_SCHED_BELOW GZ_SCHED_FRAME TLSB0 TF8.
    intros p g a1 a2 f DF HDF HSER.
    unfold gf_contract, GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B (Ha0 & _ & _) PRE REP HEAP HPRE DPRE _ _ _.
    pose proof HPRE as HPRE0. destruct HPRE as ((RH & HV0) & WQ & UI & MOK & RDWB & CP0 & LOWU & SUMB & SZ0).
    pose proof RH as RH0.
    destruct RH as (RMODE & RHOW & RBUF & RHV & RNX & RAI & RAIQ & RSK & RAG & REOF & RPAST & RGZ & RSZ & RWANT & RSIZE
                    & RNOS & RCAR & RERR & RPATH).
    pose proof (GzErrNullP.word_range a0 p Ha0) as PR. pose proof (GzErrNullP.word_of_unsigned a0 p Ha0) as A0. subst a0.
    pose proof PRE as PRE'.
    destruct PRE' as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & ST & HLOD & MI & HSAP & HTPS) & HERRP & HSCH & HATOP & HBRK)
                      & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof REP as REP0. unfold GzReadP.rep in REP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & SELF & CELLS & LP1 & LP2 & LZ1 & LZ2 & RNG & REST & NOB & MODE & APART).
    destruct SELF as (kS & LkS & AkS & SkS).
    assert (ISELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
    destruct (proj1 (proj2 HEAP) (gz_self g) ISELF) as (kS' & LkS' & IkS). rewrite LkS in LkS'. injection LkS' as <-.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kS HRH IkS) as (BS0 & BS1 & BS2).
    pose proof (GZ_RHEAP_POS st (LB ++ LBL) m kS HRH IkS) as POS.
    assert (ERNG : -2^31 <= gz_err g < 2^31).
    { cbn [In] in RERR.
      cbv delta [ZIface.Z_OK ZIface.Z_BUF_ERROR ZIface.Z_ERRNO ZIface.Z_STREAM_ERROR ZIface.Z_DATA_ERROR
                 ZIface.Z_MEM_ERROR] in RERR. clear - RERR. lia. }
    assert (AGR : -2^31 <= gz_again g < 2^31) by (clear - RAG; lia).
    assert (F_P0 : 0 < p) by (clear - POS AkS; lia).
    assert (F_P1 : p + 248 <= bv_unsigned sp - 48) by (clear - BS2 AkS SkS HATOP HLOD HDF; lia).
    assert (F_SP : 48 <= bv_unsigned sp /\ bv_unsigned sp <= 2^47) by (clear - HSPB HB47 HLOD HATOP HA0 HDF; lia).
    assert (F_LO : 0 <= lo /\ lo + 48 <= bv_unsigned sp) by (clear - HATOP HA0 HLOD HDF; lia).
    assert (F_P64 : p + 248 <= 2^64) by (clear - F_P1 F_SP; lia).
    apply andb_true_iff in HSER. destruct HSER as [HS1 HS2]. unfold GzReadM.gz_serious in HS1.
    apply negb_true_iff in HS1. apply orb_false_iff in HS1. destruct HS1 as [HS1a HS1b].
    apply Z.eqb_neq in HS1a. apply Z.eqb_neq in HS1b. apply Z.eqb_eq in HS2.
    cbv delta [ZIface.Z_OK ZIface.Z_BUF_ERROR] in HS1a, HS1b.
    assert (SPM : bv_unsigned sp + -48 = bv_unsigned sp - 48) by (clear; lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (clear - F_SP; rewrite unsigned_lit by lia; reflexivity).
    unfold gz_cells, c4, c8 in CELLS.
    split_groups CELLS GF_GROUPS.
    unfold GzReadP.wz.
    to_evtP.
    eapply gf_entry_ser with (p := p) (err := gz_err g) (again := gz_again g) (lo := lo);
      [reflexivity| exact F_P0| exact F_P64| exact ERNG| exact AGR| exact HS1a| exact HS1b| exact HS2| eassumption|
       eassumption| exact MI| exact ST| exact (proj1 F_LO)| exact (proj2 F_LO)| exact (proj2 F_SP)| exact SP16|
       exact F_P1| ].
    intros a0' a1'' m2 fr0 FR0 MUN WM MI2 ST2 FR. cbv beta.
    rewrite SPM in FR. rewrite SPM.
    pose proof FR as FRW.
    change [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] with ([fr0] ++ [C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) in FR.
    destruct (proj1 (rw_cells_app PS m2 _ [fr0] [C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) FR) as [FRa FRb].
    cbn [cells_size] in FRb. rewrite FR0 in FRb. change (Z.of_nat (8 + 0)) with 8 in FRb.
    to_evtP.
    eapply gf_exit; [rewrite USP; clear - F_SP; lia| rewrite USP; exact FRb| ].
    cbv beta. rewrite USP. replace (bv_unsigned sp - 48 + 48) with (bv_unsigned sp) by (clear; lia).
    rewrite Z_to_bv_bv_unsigned.
    apply (GzErrNullP.zliftS_run_eq _ (fun _ => ZIface.sret (-1, g))).
    { unfold GzReadM.gz_fetch_m, GzReadM.gz_serious.
      replace (gz_err g =? ZIface.Z_OK) with false by (symmetry; apply Z.eqb_neq; exact HS1a).
      replace (gz_err g =? ZIface.Z_BUF_ERROR) with false by (symmetry; apply Z.eqb_neq; exact HS1b).
      rewrite HS2. reflexivity. }
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (-1, g) d st _ _)).
    apply evt_done. cbv beta iota.
    do 17 eexists. exists LBL. split; [reflexivity|].
     
    assert (CPK : cpre 0 0 m2 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B).
    { eapply (@GzErrNullP.cpre_lower rc RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
                DF TF 48 0 0 m m2);
        [clear; lia| clear; lia| clear - HDF; lia| clear - TF8; lia| exact PRE|
         exact (fun x H => GzErrNullP.munch1w m m2 _ _ x MUN H)|
         exact (GzErrNullP.magree1 _ _ _ _ MUN WM)| exact WM| exact MI2| exact ST2| | exact HRA].
      rewrite <- (Z.mod_add (bv_unsigned sp - 48) 3 16) by (clear; lia).
      replace (bv_unsigned sp - 48 + 3 * 16) with (bv_unsigned sp) by (clear; lia). exact SP16. }
    pose proof (GzDpostSeqP.gz_call_post_frame PS SB RHEAP rpresS lbl_relS sched_rep sched_fp
                  rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                  GZ_SCHED_BELOW 0 0 m2 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B
                  (bv_unsigned sp - 48) m2 (fun _ => False) CPK
                  ltac:(rewrite USP; clear; lia) (munch_refl _ _) (wmono_refl _ _) MI2 ltac:(rewrite USP; exact ST2)) as CPF.
    assert (MU1 : forall x : word, ~ (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) <= bv_unsigned x < bv_unsigned sp) ->
                  ~ (GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned x) \/ GzReadP.no_buf (bv_unsigned x)) ->
                  m2 x = m x).
    { intros x H1 _. apply (GzErrNullP.munch1w m m2 (bv_unsigned sp - 48) (bv_unsigned sp) x MUN). rewrite USP in H1.
      clear - H1. lia. }
    split.
    { refine (GzDpostSeqP.gz_call_post_seq_w PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN DF TF m st d LB LBL
                ra sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc fc lo B m2 m2 m2 (fun _ => False) _ st d LBL
                PRE ltac:(rewrite USP; clear - HDF; lia) MU1 WM CPF _ (wmono_refl _ _) MI2 _ (fun a H => False_ind _ H)).
      - intros x _ _. reflexivity.
      - rewrite USP. pose proof (Frame.stk_of_rw_cells PS _ _ _ FRW) as SK. cbn [cells_size csize] in SK.
        rewrite FR0 in SK.
        replace (bv_unsigned sp - 48 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) with (bv_unsigned sp) in SK
          by (clear; lia).
        exact SK. }
    split.
    { intros x e k _ _ HK. exact (BMAP_IN _ _ _ _ HK). }
    split; [exact HEAP|]. split; [exact DPRE|].
    unfold gf_q, GzReadPW2.rd_hpostW2, GzReadP.rd_hpost, GzReadP.rep. cbn [snd].
    split; [| split; [intros b _ _; reflexivity| exact (conj MOK RDWB)]].
    split; [| exact (conj WQ (conj UI CP0))].
    split; [| exact RH0].
    apply (GzStateP.gzrep_agree PS gz_defrep gz_infrep m m2 _ _ p g FDH FIH REP0 WM (fun b _ => eq_refl)).
    intros a Ha.
    assert (AB : 0 <= a /\ a < bv_unsigned sp - 48).
    { destruct Ha as [Ha|(b & k & Ib & _ & Lb & Hk)]; [clear - Ha F_P0 F_P1; lia|].
      destruct (proj1 (proj2 HEAP) b Ib) as (k' & Lk' & Ik'). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH Ik') as (B0 & B1 & B2).
      clear - B0 B1 B2 Hk HATOP HLOD HDF. lia. }
    apply (GzErrNullP.munch1w m m2 (bv_unsigned sp - 48) (bv_unsigned sp) (Mem.wa a) MUN).
    rewrite Mem.wa_unsigned by (clear - AB F_SP; lia). clear - AB. lia.
  Qed.

   
  #[local] Abbreviation accP :=
    (GzLoopAccP.acc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS).

   
  Lemma gf_acc0 : forall (m0 : mem) (st : PState) (d : DS) (LB LBL : list block) (ra spk tp : word) (fc : bv 32)
      (lo B p : Z) (g : gzst),
    cpre 0 0 m0 st d LB LBL ra spk tp fc lo B -> mem_inv PS m0 -> stk PS m0 lo (bv_unsigned spk) ->
    accP spk tp LB LBL lo B p GzReadP.no_buf m0 d g st d m0 LBL fc g.
  Proof using BMAP_IN GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_STK GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros m0 st d LB LBL ra spk tp fc lo B p g CPK MI ST.
    apply (GzLoopAccP.acc_init PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS BMAP_IN).
    - exact (GzDpostSeqP.gz_call_post_frame PS SB RHEAP rpresS lbl_relS sched_rep sched_fp
               rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
               GZ_SCHED_BELOW 0 0 m0 st d LB LBL ra spk tp fc lo B (bv_unsigned spk) m0 _ CPK
               ltac:(clear; lia) (munch_refl _ _) (wmono_refl _ _) MI ST).
    - exact (proj1 (proj2 (proj1 CPK))).
  Qed.

   
  Lemma gf_fold : forall (DF : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word) (fc : bv 32)
      (lo B p : Z) (g : gzst) (m0 : mem) (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32)
      (g' : gzst),
    cpre DF TF m st d LB LBL ra sp tp fc lo B -> 48 <= DF -> 48 <= bv_unsigned sp <= 2^47 ->
    Frame.munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m0 -> Frame.wmono PS m m0 ->
    accP (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL lo B p GzReadP.no_buf m0 d g st' d' m' LBL' fc' g' ->
    mem_inv PS m' -> stk PS m' (bv_unsigned sp - 48) (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m st' d'
      m' LBL' fc' B
    /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
    /\ GzReadPW2.blk_mkeep g g' (bmapS (DState.d_blocks d) LBL) (bmapS (DState.d_blocks d') LBL').
  Proof using GZ_HEAP_APART_XSYS GZ_RAUXV_HSTORE GZ_RHEAP_BELOW GZ_RHEAP_HSTORE GZ_RPRES_TRANS GZ_RPRES_WEAKEN
              GZ_RPRES_X GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros DF m st d LB LBL ra sp tp fc lo B p g m0 st' d' m' LBL' fc' g' PRE HDF F_SP MUN WM
      (CP & LK & MK & _) MI' ST'.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (clear - F_SP; rewrite unsigned_lit by lia; reflexivity).
    split; [| exact (conj LK MK)].
    refine (GzDpostSeqP.gz_call_post_seq_w PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
              RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
              GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN DF TF m st d LB LBL
              ra sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc fc' lo B m0 m' m' _ _ st' d' LBL'
              PRE ltac:(rewrite USP; clear - HDF; lia) _ WM CP _ (wmono_refl _ _) MI' _ (fun a H => H)).
    - intros x H1 _. apply (GzErrNullP.munch1w m m0 (bv_unsigned sp - 48) (bv_unsigned sp) x MUN). rewrite USP in H1.
      clear - H1. lia.
    - intros x _ _. reflexivity.
    - rewrite USP. exact ST'.
  Qed.

   
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SB RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT PS rpresS rclientS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SB sched_fp RATPS rclientS.

  

  Lemma gf_cpre_next : forall (D T D2 T2 : Z) (m0 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 spk tp : word) (fc : bv 32) (lo B p : Z) (g : gzst) (st1 : PState) (d1 : DS) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32) (g1 : gzst),
    cpre D T m0 st d LB LBL ra spk tp fc lo B ->
    accP spk tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m1 LBL1 fc1 g1 ->
    (forall a, GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall i, 0 <= i < 8 -> ~ GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned tp - 48 + i)) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d1 + T2 < 2^31 ->
    cpre D2 T2 m1 st1 d1 LB LBL1 ra2 spk tp fc1 lo B.
  Proof using GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT.
    intros D T D2 T2 m0 st d LB LBL ra ra2 spk tp fc lo B p g st1 d1 m1 LBL1 fc1 g1 CPK
      (CP & _ & _ & _ & _ & S1 & C1 & A1) HX HXT HD2 Hra2 HT.
    refine (GzDpostSeqP.gz_call_pre_next PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
              rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT D T D2 T2 m0 st d LB LBL ra ra2 spk tp fc lo B _
              st1 d1 m1 LBL1 fc1 CPK CP _ _ HD2 Hra2 S1 C1 A1 HT).
    - intros a [Ha|[]]. exact (HX a Ha).
    - intros i Hi [Ha|[]]. exact (HXT i Hi Ha).
  Qed.

   
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.

  

  Lemma gf_step : forall (spk tp : word) (LB LBL : list block) (lo B p : Z) (m0 : mem) (d : DS) (g : gzst)
      (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (g2 : gzst) (kept : list N),
    accP spk tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m1 LBL1 fc1 g1 ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
    cpost spk tp LB LBL1 (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a) lo m1
      st2 d2 m2 LBL2 fc2 B ->
    GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL2 ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d2) LBL2) g2 (LB ++ LBL2) ->
    GzReadPW2.blk_mkeep g1 g2 (bmapS (DState.d_blocks d1) LBL1) (bmapS (DState.d_blocks d2) LBL2) ->
    (forall a, GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a ->
               GzCallP.gz_in_blks (LB ++ LBL1) a /\ a < bv_unsigned spk) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e \/ DState.d_alloc_n d1 <= Z.of_N x) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e \/ In x (gz_blks g1)) ->
    Permutation (gz_blks g2) kept ->
    (forall b, In b kept -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
    gz_self g2 = gz_self g1 ->
    DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
    DState.d_alloc_n d1 <= DState.d_alloc_n d2 ->
    accP spk tp LB LBL lo B p GzReadP.no_buf m0 d g st2 d2 m2 LBL2 fc2 g2.
  Proof using BKEEP GZ_RCLIENT_HEAP GZ_RHEAP_DISJ GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RPRES_TRANS GZ_RPRES_WEAKEN LOOKUP
              NAMED NODUP UNKEPT.
    intros spk tp LB LBL lo B p m0 d g st1 d1 m1 LBL1 fc1 g1 st2 d2 m2 LBL2 fc2 g2 kept
      ACC HEAP0 IDS0 CP2 LK2 HEAP2 MK2 FPB FR DR PK GR SELF S2 C2 A2.
    pose proof ACC as (CP1 & LK1 & MK1 & FP1 & R0 & S1 & C1 & A1).
    destruct CP1 as (DP1 & XP1 & ND1 & IDS1).
    destruct DP1 as (_ & _ & _ & RH1 & R1 & _).
    pose proof CP2 as (DP2 & XP2 & ND2 & IDS2).
    destruct DP2 as (_ & _ & _ & RH2 & R2 & _ & _ & _ & _ & DROP2).
     
    assert (OLD0 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> Z.of_N x < DState.d_alloc_n d1).
    { intros x e Lx. pose proof (GzLiftSeqP.gzl_lookup_in x _ e Lx) as Ix.
      pose proof (proj1 (Forall_forall _ _) (proj1 IDS0) (x, e) Ix) as Hx. cbn [fst] in Hx. clear - Hx A1. lia. }
    assert (OLD1 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e -> Z.of_N x < DState.d_alloc_n d1).
    { intros x e Lx. pose proof (GzLiftSeqP.gzl_lookup_in x _ e Lx) as Ix.
      pose proof (proj1 (Forall_forall _ _) (proj1 IDS1) (x, e) Ix) as Hx. cbn [fst] in Hx. exact Hx. }
     
    assert (FRESH : forall b, In b (gz_blks g2) -> ~ In b (gz_blks g1) -> DState.d_alloc_n d1 <= Z.of_N b).
    { intros b Ib Nb. destruct (GR b (Permutation_in b PK Ib)) as [I1|GE]; [exact (False_ind _ (Nb I1))| exact GE]. }
     
    assert (ISELF2 : In (gz_self g2) (gz_blks g2)) by (unfold gz_blks; left; reflexivity).
    assert (DROPPED : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
              ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e \/ (In x (gz_blks g1) /\ x <> gz_self g1)).
    { intros x e Lx. destruct (DR x e Lx) as [KP|Ix]; [left; exact KP|].
      destruct (N.eq_dec x (gz_self g1)) as [EX|NX]; [| right; exact (conj Ix NX)].
      left. subst x. rewrite <- SELF in Lx |- *.
      destruct (proj1 (proj2 HEAP2) _ ISELF2) as (k2 & Lk2 & _).
      pose proof (LOOKUP _ _ _ _ R2 Lk2) as E2.
      destruct (FR _ _ E2) as [E1|GE].
      - rewrite Lx in E1. rewrite E1. exact E2.
      - exfalso. pose proof (OLD1 _ _ Lx) as LT. clear - GE LT. lia. }
    apply (GzLoopAccP.acc_step PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP
             spk tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m1 LBL1 fc1 g1
             (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a)
             st2 d2 m2 LBL2 fc2 g2 ACC CP2 (fun a H => H) LK2).
    - intros x e L0x L2x. destruct (FR x e L2x) as [L1x|GE]; [exact L1x|].
      exfalso. pose proof (OLD0 x e L0x) as LT. clear - GE LT. lia.
    - exact MK2.
    - intros b0 I0 I2. destruct (GR b0 (Permutation_in b0 PK I2)) as [I1|GE]; [exact I1|].
      exfalso. destruct (proj1 (proj2 HEAP0) b0 I0) as (k0 & Lk0 & _).
      pose proof (OLD0 _ _ (LOOKUP _ _ _ _ R0 Lk0)) as LT. clear - GE LT. lia.
    - apply (GzLoopAccP.acc_fpm RHEAP bmapS NODUP GZ_RHEAP_DISJ LB LBL1 LBL2 p GzReadP.no_buf
               (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a)
               d1 d2 g1 g2 st2 m2 RH2 SELF MK2 (proj1 (proj2 HEAP2)) DROP2 (fun a H => H) (fun a H _ => H)).
      exact (GzLoopNewP.acc_new RHEAP lbl_relS bmapS UNKEPT NAMED LOOKUP st2 LB LBL1 LBL2 m2 d1 d2 g1 g2 RH2 R1 R2
               ND1 ND2 IDS1 FRESH DROPPED).
    - exact FPB.
    - intros a H _. exact H.
    - exact S2.
    - exact C2.
    - exact A2.
  Qed.

   
  Definition gf_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (d : DS) (LB LBL : list block)
      (m : mem) (lo B p : Z) (g : gzst) : (Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
             (m' : mem) (LBL' : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (GzReadP.wz (fst res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                      s8 s9 s10 s11 t3' t4' t5' t6')
                 F' (ret_pc ra) fc' None m' (seg_rom PS)
        /\ cpost sp tp LB LBL (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m
             st' d' m' LBL' fc' B
        /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
        /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks d') LBL') (snd res) (LB ++ LBL')
        /\ GzReadPW2.rd_f2s (snd res) d'
        /\ gf_q p g res (bmapS (DState.d_blocks d) LBL) m' (bmapS (DState.d_blocks d') LBL').

  

  Lemma gf_exit_ret : forall (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B p : Z) (g : gzst)
      (m0 : mem) (rc : Z) (g' : gzst) (d' : DS) (st' : PState) (m' : mem) (LBL' : list block) (fc' : bv 32)
      (xra t0 t1 t2 xs0 a0 a1 a2 a3 a4 a5 a6 a7 xs2 xs3 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fr0 : cell),
    cpre DF TF m st d LB LBL ra sp tp fc lo B -> 48 <= DF -> 48 <= bv_unsigned sp <= 2^47 ->
    Frame.munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m0 -> Frame.wmono PS m m0 ->
    accP (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL lo B p GzReadP.no_buf m0 d g st' d' m' LBL' fc' g' ->
    mem_inv PS m' -> csize fr0 = 8%nat ->
    rw_cells PS m' (bv_unsigned sp - 48) [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d') LBL') g' (LB ++ LBL') ->
    GzReadPW2.rd_f2s g' d' ->
    GzReadPW2.rd_hpostW2 PS gz_defrep gz_infrep snd p (rc, g') m' (bmapS (DState.d_blocks d') LBL') ->
    GzReadRun.gz_msgok g' -> GzReadRun.gz_rdWB g' ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun _ => ZIface.sret (rc, g')) d') st'
      (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g)
      (MS (mkR xra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 xs0 (Z_to_bv 64 rc) a0 a1 a2 a3 a4 a5 a6 a7 xs2 xs3
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) fc' None m' (seg_rom PS)).
  Proof using GZ_HEAP_APART_XSYS GZ_RAUXV_HSTORE GZ_RHEAP_BELOW GZ_RHEAP_HSTORE GZ_RPRES_TRANS GZ_RPRES_WEAKEN
              GZ_RPRES_X GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 rv g' d' st' m' LBL' fc'
      xra t0 t1 t2 xs0 a0 a1 a2 a3 a4 a5 a6 a7 xs2 xs3 t3 t4 t5 t6 F fr0
      PRE HDF F_SP MUN WM ACC MI' FR0 FRW HEAP' DPOST HPOST MOK RDWB.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (clear - F_SP; rewrite unsigned_lit by lia; reflexivity).
    pose proof FRW as FR.
    change [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] with ([fr0] ++ [C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) in FR.
    destruct (proj1 (rw_cells_app PS m' _ [fr0] [C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) FR) as [FRa FRb].
    cbn [cells_size] in FRb. rewrite FR0 in FRb. change (Z.of_nat (8 + 0)) with 8 in FRb.
    assert (STK : stk PS m' (bv_unsigned sp - 48) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells PS _ _ _ FRW) as SK. cbn [cells_size csize] in SK. rewrite FR0 in SK.
      replace (bv_unsigned sp - 48 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) with (bv_unsigned sp) in SK
        by (clear; lia).
      exact SK. }
    to_evtP.
    eapply gf_exit; [rewrite USP; clear - F_SP; lia| rewrite USP; exact FRb| ].
    cbv beta. rewrite USP. replace (bv_unsigned sp - 48 + 48) with (bv_unsigned sp) by (clear; lia).
    rewrite Z_to_bv_bv_unsigned.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (rv, g') d' st' _ _)).
    apply evt_done. unfold gf_post. cbv beta iota.
    do 17 eexists. exists LBL'. split; [reflexivity|].
    destruct (gf_fold DF m st d LB LBL ra sp tp fc lo B p g m0 st' d' m' LBL' fc' g' PRE HDF F_SP MUN WM ACC MI' STK)
      as (CP & LK & MK).
    split; [exact CP|]. split; [exact LK|]. split; [exact HEAP'|]. split; [exact DPOST|].
    unfold gf_q. cbn [snd]. exact (conj HPOST (conj MK (conj MOK RDWB))).
  Qed.

   
  Lemma gf_hpre_next_look : forall (g : gzst) (gh : ZHooksS.zgS) (r : Z) (g1 : gzst) (gh1 : ZHooksS.zgS),
    fetch_turn_keep_stmt -> gf_hpre g ->
    GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet ((r, g1), gh1) ->
    r <> -1 -> gz_how g1 <> LOOK -> gz_have g1 = 0 ->
    GzReadM.gz_rhinv g1 -> GzReadRun.gz_wq g1 -> GzReadRun.gz_ui g1 -> GzReadRun.gz_msgok g1 -> GzReadRun.gz_rdWB g1 ->
    (gz_how g1 = COPY -> gz_avail_in g1 = 0) ->
    gf_hpre g1.
  Proof using Type.
    intros g gh r g1 gh1 KEEP ((RH & HV0) & _ & _ & _ & _ & _ & LOWU & SUMB & _) E RC HL1 HV1 RH1 WQ1 UI1 MOK1 RDWB1 CP1.
    destruct (proj1 KEEP g gh r g1 gh1 (conj RH HV0) E) as (_ & KP & KS & KZ).
    unfold gf_hpre. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *.
    split; [exact (conj RH1 HV1)|]. split; [exact WQ1|]. split; [exact UI1|]. split; [exact MOK1|].
    split; [exact RDWB1|]. split; [exact CP1|].
    split; [rewrite KP, KS, HV1; clear - LOWU HV0; lia|].
    split; [rewrite KP, KS, HV1; clear - SUMB HV0; lia|].
    intros Z0. exfalso. pose proof (KZ RC HL1) as SZ. clear - SZ Z0. lia.
  Qed.

  Lemma gf_hpre_next_decomp : forall (c : nat) (g : gzst) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g1 : gzst)
      (gh1 : ZHooksS.zgS),
    fetch_turn_keep_stmt -> gf_hpre g -> gz_how g = GZIP ->
    GzReadFuel.rd_decomp StrError.strerror_m c (ZHooksS.hooksS ZHooksD.G0) g GzReadM.GzToOut (2 * gz_size g) gh
      = Prog.MRet ((r, bytes, g1), gh1) ->
    gz_have g1 = 0 ->
    GzReadM.gz_rhinv g1 -> GzReadRun.gz_wq g1 -> GzReadRun.gz_ui g1 -> GzReadRun.gz_msgok g1 -> GzReadRun.gz_rdWB g1 ->
    (gz_how g1 = COPY -> gz_avail_in g1 = 0) ->
    gf_hpre g1.
  Proof using Type.
    intros c g gh r bytes g1 gh1 KEEP ((RH & HV0) & _ & _ & _ & _ & _ & LOWU & SUMB & SZ0) HG E HV1 RH1 WQ1 UI1 MOK1
      RDWB1 CP1.
    destruct (proj2 KEEP c g gh r bytes g1 gh1 (conj RH HV0) HG E) as (_ & KP & KS & KZ).
    unfold gf_hpre. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *.
    split; [exact (conj RH1 HV1)|]. split; [exact WQ1|]. split; [exact UI1|]. split; [exact MOK1|].
    split; [exact RDWB1|]. split; [exact CP1|].
    split; [rewrite KP, KS, HV1; clear - LOWU HV0; lia|].
    split; [rewrite KP, KS, HV1; clear - SUMB HV0; lia|].
    intros Z0. exfalso. rewrite KZ in Z0. destruct (SZ0 Z0) as [HL _]. rewrite HG in HL. discriminate HL.
  Qed.

   
  Lemma gf_fpb : forall (st1 : PState) (LB LBL1 : list block) (m1 : mem) (d1 : DS) (p : Z) (g1 : gzst) (spk lo : Z),
    RHEAP st1 (LB ++ LBL1) m1 -> GzReadP.rep PS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    ATOP <= lo -> lo <= spk ->
    forall a, GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a -> GzCallP.gz_in_blks (LB ++ LBL1) a /\ a < spk.
  Proof using GZ_RHEAP_BELOW.
    intros st1 LB LBL1 m1 d1 p g1 spk lo HRH REP HEAP HATOP HLO a Ha.
    unfold GzReadP.rep in REP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & SELF & _).
    destruct SELF as (kS & LkS & AkS & SkS).
    assert (ISELF : In (gz_self g1) (gz_blks g1)) by (unfold gz_blks; left; reflexivity).
    destruct (proj1 (proj2 HEAP) (gz_self g1) ISELF) as (kS' & LkS' & IkS). rewrite LkS in LkS'. injection LkS' as <-.
    destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kS HRH IkS) as (BS0 & BS1 & BS2).
    destruct Ha as [Ha|(b & k & Ib & _ & Lb & Hk)].
    - split; [exists kS; split; [exact IkS| clear - Ha AkS SkS; lia]| clear - Ha AkS SkS BS2 HATOP HLO; lia].
    - destruct (proj1 (proj2 HEAP) b Ib) as (k' & Lk' & Ik'). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k HRH Ik') as (B0 & B1 & B2).
      split; [exists k; split; [exact Ik'| exact Hk]| clear - Hk B2 HATOP HLO; lia].
  Qed.

   
  Lemma gf_blk_apart : forall (st1 : PState) (LB1 : list block) (m1 : mem) (k : block),
    RHEAP st1 LB1 m1 -> In k LB1 -> 0 < blk_size k ->
    (blk_addr k + blk_size k <= TrampSysStmt.PLAN_TAB SB \/ TrampSysStmt.SYS_END SB <= blk_addr k)
    /\ (blk_addr k + blk_size k <= errno_addr (Z_to_bv 64 RATPS) \/ errno_addr (Z_to_bv 64 RATPS) + 4 <= blk_addr k).
  Proof using GZ_HEAP_APART_XSYS.
    intros st1 LB1 m1 k RH Ik SZP.
    assert (NX : forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                   ~ GzCallP.gz_xsys SB sched_fp (Z_to_bv 64 RATPS) a).
    { intros a Ha. exact (GZ_HEAP_APART_XSYS st1 LB1 m1 a RH (ex_intro _ k (conj Ik Ha))). }
    split.
    - destruct (Z_le_dec (blk_addr k + blk_size k) (TrampSysStmt.PLAN_TAB SB)) as [L1|N1]; [left; exact L1|].
      destruct (Z_le_dec (TrampSysStmt.SYS_END SB) (blk_addr k)) as [L2|N2]; [right; exact L2|].
      exfalso. apply (NX (Z.max (blk_addr k) (TrampSysStmt.PLAN_TAB SB))).
      + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. clear - N1 N2 SZP. lia.
      + left. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. clear - N1 N2 SZP. lia.
    - destruct (Z_le_dec (blk_addr k + blk_size k) (errno_addr (Z_to_bv 64 RATPS))) as [L1|N1]; [left; exact L1|].
      destruct (Z_le_dec (errno_addr (Z_to_bv 64 RATPS) + 4) (blk_addr k)) as [L2|N2]; [right; exact L2|].
      exfalso. apply (NX (Z.max (blk_addr k) (errno_addr (Z_to_bv 64 RATPS)))).
      + clear - N1 N2 SZP. lia.
      + right. left. clear - N1 N2 SZP. lia.
  Qed.

   
  Lemma gf_store_cpost : forall (spk tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st1 : PState)
      (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32) (B : Z) (m2 : mem) (l h : Z),
    cpost spk tp LB LBL X lo m st1 d1 m1 LBL1 fc1 B ->
    tp = Z_to_bv 64 RATPS -> ATOP <= lo -> ATOP <= B ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    Frame.munch [(l, h)] m1 m2 -> Frame.wmono PS m1 m2 -> mem_inv PS m2 ->
    (forall a, l <= a < h -> X a /\ GzCallP.gz_in_blks (LB ++ LBL1) a) ->
    cpost spk tp LB LBL X lo m st1 d1 m2 LBL1 fc1 B.
  Proof using GZ_HEAP_APART_XSYS GZ_RAUXV_HSTORE GZ_RHEAP_BELOW GZ_RHEAP_HSTORE GZ_RPRES_TRANS GZ_RPRES_X GZ_SCHED_FRAME.
    intros spk tp LB LBL X lo m st1 d1 m1 LBL1 fc1 B m2 l h
      ((MI & ST & RA & RH & LR & RP & SC & EC & SR & LS) & XP & ND & IDS) HTP HAL HAB BLW MUN WM MI2 HIN.
    assert (OUT : forall x : word, ~ (l <= bv_unsigned x < h) -> m2 x = m1 x).
    { intros x Hx. apply (GzErrNullP.munch1w m1 m2 l h x MUN). clear - Hx. lia. }
    assert (NB : forall x : word, ~ GzCallP.gz_in_blks (LB ++ LBL1) (bv_unsigned x) -> m2 x = m1 x).
    { intros x Hx. apply OUT. intros Hr. exact (Hx (proj2 (HIN _ Hr))). }
    pose proof (GzErrNullP.magree1 m1 m2 l h MUN WM) as AG.
    assert (NXS : forall a, l <= a < h -> ~ GzCallP.gz_xsys SB sched_fp tp a).
    { intros a Ha. subst tp. exact (GZ_HEAP_APART_XSYS st1 (LB ++ LBL1) m1 a RH (proj2 (HIN a Ha))). }
    assert (BLK : forall a, GzCallP.gz_in_blks (LB ++ LBL1) a -> a < ATOP).
    { intros a (k & Ik & Hk). pose proof (proj2 (proj2 (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH Ik))) as KB.
      clear - Hk KB. lia. }
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost.
    split; [| exact (conj XP (conj ND IDS))].
    split; [exact MI2|].
    split.
    { apply (Frame.stk_transport PS [(l, h)] m1 m2 lo (bv_unsigned spk) ST MUN WM). intros x Hx. left.
      cbn [Frame.outside]. split; [| exact I].
      assert (NR : ~ (l <= x < h)).
      { intros Hr. pose proof (BLK x (proj2 (HIN x Hr))) as LT. clear - LT Hx HAL. lia. }
      clear - NR. lia. }
    split.
    { apply (GZ_RAUXV_HSTORE st1 (LB ++ LBL1) m1 m2 B RA RH WM). intros x [[_ Hn]|Hb]; [exact (NB x Hn)|].
      apply NB. intros Hi. pose proof (BLK _ Hi) as LT. clear - LT Hb HAB. lia. }
    split.
    { apply (GZ_RHEAP_HSTORE st1 (LB ++ LBL1) m1 m2 RH WM). intros x _ Hn. exact (NB x Hn). }
    split; [exact LR|].
    split.
    { apply (GZ_RPRES_TRANS (LB ++ LBL) (bv_unsigned spk) _ m m1 m2 RP).
      apply (GZ_RPRES_X (LB ++ LBL) lo (bv_unsigned spk) _ m1 m2 HAL BLW WM).
      intros x _ HX. apply OUT. intros Hr. apply HX. left. exact (proj1 (HIN _ Hr)). }
    split.
    { apply (SysCellsP.sys_cells_magree PS SB _ m1 m2 _ AG); [| exact SC]. intros a Ha. cbv beta.
      destruct (Z_lt_dec a l) as [L1|N1]; [left; exact L1|]. destruct (Z_le_dec h a) as [L2|N2]; [right; exact L2|].
      exfalso. apply (NXS a ltac:(clear - N1 N2; lia)). left. exact Ha. }
    split.
    { apply (DrvAgree.rw_cells_magree PS _ m1 m2 _ _ AG EC). intros a Ha.
      cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha. cbv beta.
      destruct (Z_lt_dec a l) as [L1|N1]; [left; exact L1|]. destruct (Z_le_dec h a) as [L2|N2]; [right; exact L2|].
      exfalso. apply (NXS a ltac:(clear - N1 N2; lia)). right. left. exact Ha. }
    split.
    { apply (GZ_SCHED_FRAME m1 m2 d1 SR WM). intros x Hx. apply OUT. intros Hr. apply (NXS _ Hr). right. right. exact Hx. }
    exact LS.
  Qed.

  

  Lemma gf_store_rep : forall (st1 : PState) (LB1 : list block) (m1 m2 : mem) (L : N -> option block) (p : Z) (g : gzst)
      (v160 v168 : Z),
    RHEAP st1 LB1 m1 -> GzStateP.gz_in_heap L g LB1 ->
    GzReadP.rep PS gz_defrep gz_infrep m1 L p g -> gz_has_def g = false ->
    Frame.munch [(p + 160, p + 172)] m1 m2 -> Frame.wmono PS m1 m2 -> 0 < p -> p + 248 <= 2^64 ->
    rw_cells PS m2 (p + 160) [C8 (Z_to_bv 64 v160)] -> rw_cells PS m2 (p + 168) [C4 (Z_to_bv 64 v168)] ->
    GzReadP.rep PS gz_defrep gz_infrep m2 L p g.
  Proof using FDH FIH GZ_RHEAP_BELOW.
    intros st1 LB1 m1 m2 L p g v160 v168 HRH HEAP REP HD MUN WM P0 P64 C160 C168.
    pose proof (@ATOP_hi rc) as HA1.
    unfold GzReadP.rep, GzStateP.gzrep in REP |- *.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & SELF & CELLS & LP1 & LP2 & LZ1 & LZ2 & RNG & REST & NOB & MODE & APART).
    exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, v160, v168, pad1, pad2, zr1, zr2.
    split; [exact SELF|]. split.
    { unfold gz_cells in CELLS |- *. rewrite HD.
      match type of CELLS with rw_cells _ _ _ ?cs =>
        change cs with (firstn 29 cs ++ nth 29 cs (CB 0 nil) :: nth 30 cs (CB 0 nil) :: skipn 31 cs) in CELLS end.
      match goal with |- rw_cells _ _ _ ?cs =>
        change cs with (firstn 29 cs ++ nth 29 cs (CB 0 nil) :: nth 30 cs (CB 0 nil) :: skipn 31 cs) end.
      cbn [firstn skipn nth] in CELLS |- *.
      refine (gf_cells_upd2 m1 m2 p _ _ _ _ _ _ (p + 160) (p + 172) CELLS WM MUN _ _ _ _ _ _ C160 _).
      - clear - P0. lia.
      - gf_zsz. clear - P64. lia.
      - gf_zsz. reflexivity.
      - gf_zsz. ring.
      - reflexivity.
      - reflexivity.
      - match goal with |- rw_cells _ _ ?X _ => replace X with (p + 168) by (gf_zsz; ring) end. exact C168. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|]. split; [exact RNG|].
    split; [| exact (conj NOB (conj MODE APART))].
    apply (GzStateP.gzrest_munch PS gz_defrep gz_infrep m1 m2 L p g pa ma ia oa FDH FIH REST APART WM).
    intros a Ha NW.
    assert (RA : 0 <= a < 2^64).
    { destruct Ha as [Ha|(b & k & Ib & Lk & Hk)]; [clear - Ha P0 P64; lia|].
      assert (Ib' : In b (gz_blks g)).
      { unfold GzStateP.gz_owned in Ib. destruct (gz_blks g) as [|x0 l0]; [destruct Ib| right; exact Ib]. }
      destruct (proj1 (proj2 HEAP) b Ib') as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st1 LB1 m1 k HRH Ik') as (B0 & B1 & B2). clear - Hk B0 B2 HA1. lia. }
    apply (GzErrNullP.munch1w m1 m2 _ _ (Mem.wa a) MUN). rewrite Mem.wa_unsigned by exact RA.
    unfold GzStateP.gz_state_w in NW. clear - NW. lia.
  Qed.

   
  Definition gf_ctx (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem) (ra sp tp : word) (fc : bv 32)
      (lo B p : Z) (g : gzst) (m0 : mem) (fr0 : cell) : Prop :=
    cpre DF TF m st d LB LBL ra sp tp fc lo B /\ 48 + DL <= DF /\ 48 + DD <= DF
    /\ 48 <= bv_unsigned sp <= 2^47
    /\ Frame.munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m0 /\ Frame.wmono PS m m0 /\ csize fr0 = 8%nat
    /\ cpre (DF - 48) TF m0 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B
    /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL)
    /\ (forall a, GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a)
    /\ (forall i, 0 <= i < 8 -> ~ GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned tp - 48 + i))
    /\ 0 < p /\ p + 248 <= 2^64.

   
  Definition gf_inv (sp tp : word) (LB LBL : list block) (lo B p : Z) (m0 : mem) (d : DS) (g : gzst)
      (ra s0 s1 s2 s3 : word) (fr0 : cell) (n : nat)
      (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32) : Prop :=
    accP (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m1 LBL1 fc1 g1
    /\ GzReadP.rep PS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1
    /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1)
    /\ gf_hpre g1 /\ GzReadPW2.rd_f2s g1 d1
    /\ GzReadFuelSPf.fj g1 (ZHooksS.gs0 d1) /\ GzReadFuelSPf.fm g1 (ZHooksS.gs0 d1) < Z.of_nat n
    /\ rw_cells PS m1 (bv_unsigned sp - 48) [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ mem_inv PS m1
    /\ DState.d_alloc_n d1 + GzReadRun.gz_phi g1 <= DState.d_alloc_n d + GzReadRun.gz_phi g.

  

  Definition gf_callq {A : Type} (retpc : Z) (spk gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (LB : list block) (lo B p : Z) (g1 : gzst) (d1 : DS) (m1 : mem) (LBL1 : list block)
      (rv : A -> Z) (gres : A -> gzst) (mdl : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (nb : A -> Z)
      (R : A -> list N -> Prop) : A * DS -> PState -> machine_state -> Prop :=
    fun r st2 ms2 =>
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F2 : bvmap 5 word) (fc2 : bv 32)
             (m2 : mem) (LBL2 : list block) (kept : list N) (gh2 : ZHooksS.zgS),
        ms2 = MS (mkR (Z_to_bv 64 retpc) spk gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (rv (fst r))) a1' a2' a3' a4' a5' a6' a7'
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                 F2 (Z_to_bv 64 retpc) fc2 None m2 (seg_rom PS)
        /\ cpost spk tp LB LBL1
             (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a) lo m1 st2 (snd r) m2
             LBL2 fc2 B
        /\ GzCallP.gz_lkeep bmapS d1 (snd r) LBL1 LBL2
        /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks (snd r)) LBL2) (gres (fst r)) (LB ++ LBL2)
        /\ GzReadPW2.rd_f2s (gres (fst r)) (snd r)
        /\ GzReadPW2.rd_hpostW2 PS gz_defrep gz_infrep gres p (fst r) m2 (bmapS (DState.d_blocks (snd r)) LBL2)
        /\ GzReadPW2.blk_mkeep g1 (gres (fst r)) (bmapS (DState.d_blocks d1) LBL1)
             (bmapS (DState.d_blocks (snd r)) LBL2)
        /\ GzReadRun.gz_msgok (gres (fst r)) /\ GzReadRun.gz_rdWB (gres (fst r))
        /\ DState.d_sched32 (snd r) = DState.d_sched32 d1 /\ DState.d_cfg (snd r) = DState.d_cfg d1
        /\ DState.d_alloc_n d1 <= DState.d_alloc_n (snd r) <= DState.d_alloc_n d1 + nb (fst r)
        /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks (snd r)) = Some e ->
              ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e \/ DState.d_alloc_n d1 <= Z.of_N x)
        /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
              ZHooksD.blk_lookup x (DState.d_blocks (snd r)) = Some e \/ In x (gz_blks g1))
        /\ R (fst r) kept
        /\ (forall b, In b kept -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b)
        /\ mdl (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1) = Prog.MRet (fst r, gh2)
        /\ DslZlibS.zt_sys (DState.d_t (snd r)) = ZHooksS.gs_sys gh2.

   
  Lemma gf_look_call : forall (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B p : Z) (g : gzst) (m0 : mem)
      (fr0 : cell) (n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32)
      (xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 xs2 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m0 fr0 ->
    gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 n g1 d1 st1 m1 LBL1 fc1 ->
    gz_how g1 = LOOK ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g1) d1)
      st1
      (gf_callq (AddrPS.f_gz_fetch + 116) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp (Z_to_bv 64 p) xs1 xs2 s3 s4 s5 s6 s7
         s8 s9 s10 s11 LB lo B p g1 d1 m1 LBL1 fst snd (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g1)
         (GzReadRunPf.n_look g1) (GzReadRunPf.rlookW g1))
      (MS (mkR xra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 (Z_to_bv 64 p) xs1 a0 a1 a2 a3 a4 a5 a6 a7 xs2 s3
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc1 None m1 (seg_rom PS)).
  Proof using GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT HLOOK TF8.
    intros DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1 m1 LBL1 fc1
      xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 xs2 t3 t4 t5 t6 F
      (PRE & HDL & HDD & F_SP & MUN & WM & FR0 & CPK & HEAP0 & HX0 & HXT0 & P0 & P64)
      (ACC & REP1 & HEAP1 & HPRE1 & DPRE1 & FJ & FM & FRW & MI1 & TK) HL.
    pose proof HPRE1 as ((RH & HV0) & WQ & UI & MOK & RDWB & CP0 & LOWU & SUMB & SZ0).
    pose proof DPRE1 as (F2 & SW & ERN).
    pose proof PRE as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAN & HAT & _ & _)).
    pose proof ACC as ((_ & _ & ND1 & IDS1) & _ & _ & _ & _ & _ & _ & A1).
    pose proof (GzReadRunPf.phi_range g) as PG. pose proof (GzReadRunPf.phi_range g1) as PG1.
    assert (A0 : 0 <= DState.d_alloc_n d1) by (clear - HAN A1; lia).
    assert (RUN : GzRunFacts.gz_runLd (GzReadRunPf.n_look g1) 4 ZHooksD.G0
                    (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g1) (gz_blks g1) (GzReadRunPf.rlookW g1)).
    { apply (GzReadRunPf.gz_look_runLdW GzReadUiPf.gz_init2_ui GzReadUiPf.gz_resetH_ui ZHooksD.G0 g1);
        [intros x y; unfold ZHooksD.G0; lia| apply GzReadRunPf.ilt_of_rhinvE; exact (conj RH MOK)| exact RH|
         exact (conj RDWB (conj WQ UI))]. }
    assert (NB : forall a, GzReadRunPf.n_look g1 a <= GzReadRun.gz_phi g1 + 1).
    { intros [r0 g']. rewrite GzReadRunPf.n_look_val. pose proof (GzReadRunPf.phi_range g'). destruct (r0 =? -1); lia. }
     
    pose proof REP1 as REP'. unfold GzReadP.rep in REP'.
    destruct REP' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & SELF & CELLS & _).
    unfold gz_cells, c4, c8, pick, gz_rd in CELLS.
    rewrite (proj1 RH), Z.eqb_refl in CELLS. cbn [negb] in CELLS. cbv beta iota in CELLS.
    split_groups CELLS GF_GROUPS.
    eapply implM_mono.
    { to_evtP.
      eapply gf_head_look with (p := p) (how := gz_how g1);
        [reflexivity| exact P0| exact P64| rewrite HL; reflexivity| eassumption| ].
      cbv beta.
      eapply (GzFetchTurnP.gf_leaves_run PS _ (GzReadRunPf.n_look g1) 4 (gz_blks g1) (GzReadRunPf.rlookW g1) d1 st1 _ _
                RUN SW).
      eapply (GzFetchTurnP.gf_leaves_blk PS _ (GzReadRunPf.n_look g1) 4 (gz_blks g1) (GzReadRunPf.rlookW g1) d1 st1 _ _
                RUN SW A0);
        [intros a; specialize (NB a); clear - NB TK PG PG1 HAT TF8; lia| exact ND1|
         intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS1) y Hy)| ].
      eapply (GzFetchTurnP.gf_leaves PS _ (GzReadRunPf.n_look g1) 4 (gz_blks g1) (GzReadRunPf.rlookW g1) d1 st1 _ _
                RUN SW A0);
        [intros a; specialize (NB a); clear - NB TK PG PG1 HAT TF8; lia| ].
      eapply (HLOOK p g1 a1 a2 d1 st1 LB LBL1 m1);
        [split; [rewrite unsigned_lit by (clear - P0 P64; lia); reflexivity| split; reflexivity]
        | | exact REP1| exact HEAP1
        | exact (conj (conj RH HV0) (conj WQ (conj UI (conj MOK (conj RDWB (conj HL (conj LOWU SUMB)))))))
        | exact DPRE1| exact I| intros a []| intros a []].
      eapply (gf_cpre_next (DF - 48) TF DL GzReadP.GZLOOK_TICKS_S m0 st d LB LBL ra _ _ tp fc lo B p g st1 d1 m1 LBL1
                fc1 g1 CPK ACC HX0 HXT0);
        [clear - HDL; lia| rewrite unsigned_lit by lia; reflexivity|
         unfold GzReadP.GZLOOK_TICKS_S; clear - TK PG PG1 HAT TF8; lia]. }
     
    intros [res d2] st2 ms2
      ((((t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F2' & fc2 & m2 & LBL2 & E
          & CP2 & LK2 & HEAP2 & DPOST2 & HP2 & MK2 & MOK2 & RDWB2)
         & S2 & C2 & A2 & _) & FR & DR & (kept & RK & GR)) & (gh2 & ERUN & SY)).
    cbn [fst snd] in *.
    match type of E with context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) in E by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    unfold gf_callq. cbn [fst snd].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F2', fc2, m2, LBL2, kept, gh2.
    split; [exact E|]. split; [exact CP2|]. split; [exact LK2|]. split; [exact HEAP2|]. split; [exact DPOST2|].
    split; [exact HP2|]. split; [exact MK2|]. split; [exact MOK2|]. split; [exact RDWB2|]. split; [exact S2|].
    split; [exact C2|]. split; [exact A2|]. split; [exact FR|]. split; [exact DR|]. split; [exact RK|].
    split; [exact GR|]. exact (conj ERUN SY).
  Qed.

  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.

   
  Lemma gf_arm_look : forall (KEEP : fetch_turn_keep_stmt) (f : nat) (DF : Z) (d : DS) (st : PState)
      (LB LBL : list block) (m : mem) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (lo B p : Z) (g : gzst) (m0 : mem) (fr0 : cell) (n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32) (xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (F : bvmap 5 word),
    gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m0 fr0 -> 48 <= DF ->
    gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 (S n) g1 d1 st1 m1 LBL1 fc1 ->
    gz_how g1 = LOOK ->
    (forall (g2 : gzst) (d2 : DS) (st2 : PState) (m2 : mem) (LBL2 : list block) (fc2 : bv 32)
            (yra u0 u1 u2 ys1 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F2 : bvmap 5 word),
       gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 n g2 d2 st2 m2 LBL2 fc2 ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f n g2) d2) st2
         (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g)
         (MS (mkR yra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 (Z_to_bv 64 p) ys1 b0 b1 b2 b3 b4 b5 b6 b7
                  (Z_to_bv 64 2) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
             F2 (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc2 None m2 (seg_rom PS))) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1
      (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g)
      (MS (mkR xra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 (Z_to_bv 64 p) xs1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc1 None m1 (seg_rom PS)).
  Proof using All.
    intros KEEP f DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1 m1
      LBL1 fc1 xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CTX HDF INV HL IH.
    pose proof CTX as (PRE & HDL & HDD & F_SP & MUN & WM & FR0 & CPK & HEAP0 & HX0 & HXT0 & P0 & P64).
    pose proof INV as (ACC & REP1 & HEAP1 & HPRE1 & DPRE1 & FJ & FM & FRW & MI1 & TK).
    pose proof HPRE1 as ((RH & HV0) & WQ & UI & MOK & RDWB & CP0 & LOWU & SUMB & SZ0).
    pose proof DPRE1 as (F21 & SW & ERN).
    pose proof PRE as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & ST & HLOD & MI & HSAP & HTPS) & HERRP & HSCH & HATOP
                        & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as HA0.
    assert (F_LO : 0 <= lo /\ lo + 48 <= bv_unsigned sp) by (clear - HATOP HA0 HLOD HDF; lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (clear - F_SP; rewrite unsigned_lit by lia; reflexivity).
    assert (HLb : (gz_how g1 =? LOOK) = true) by (rewrite HL; apply Z.eqb_refl).
    apply (GzFetchTurnP.gf_turn_look PS f n g1 d1 st1 _ _ _ HLb SW (conj (conj RH HV0) MOK) (conj RDWB (conj WQ UI))
             (gf_look_call DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 (S n) g1
                d1 st1 m1 LBL1 fc1 xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 2) t3 t4 t5 t6 F CTX INV HL)).
    intros [rc2 g2] d2 st2 ms2 HQ. unfold gf_callq in HQ. cbn [fst snd] in HQ.
    destruct HQ as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & LBL2 & kept
                    & gh2 & E & CP2 & LK2 & HEAP2 & DPOST2 & HP2x & MK2 & MOK2 & RDWB2 & S2 & C2 & A2 & FR & DR & RK & GR
                    & ERUN & SY).
    subst ms2. cbv beta in ERUN.
    destruct RK as ((PK & SELF2 & IL2) & RH2 & RW2). cbn [fst snd] in PK, SELF2, RH2, RW2.
    pose proof HP2x as HP2. unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost in HP2. cbn [snd] in HP2.
    destruct HP2 as ((REP2 & _) & WQ2 & UI2 & CP2').
    pose proof CP2 as ((MI2 & _) & _).
    pose proof ACC as ((DP1 & _) & _). destruct DP1 as (_ & _ & _ & RH1h & _).
    pose proof (gf_fpb st1 LB LBL1 m1 d1 p g1 (bv_unsigned sp - 48) lo RH1h REP1 HEAP1 HATOP
                  ltac:(clear - F_LO; lia)) as FPB1.
     
    assert (ACC2 : accP (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL lo B p GzReadP.no_buf m0 d g st2 d2 m2 LBL2 fc2 g2).
    { apply (gf_step (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL lo B p m0 d g st1 d1 m1 LBL1 fc1 g1 st2 d2 m2 LBL2 fc2
               g2 kept ACC HEAP0 HIDS CP2 LK2 HEAP2 MK2);
        [rewrite USP; exact FPB1| exact FR| exact DR| exact PK| exact GR| exact SELF2| exact S2| exact C2|
         exact (proj1 A2)]. }
     
    assert (FRW2 : rw_cells PS m2 (bv_unsigned sp - 48) [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { refine (GzErrNullP.keep_frame _ _ _ _ _ _ _ GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL1 _ tp _ lo m1 st2 d2 m2 LBL2
                fc2 B (bv_unsigned sp - 48) _ CP2 USP _ FRW).
      intros a Ha. cbn [cells_size csize] in Ha. rewrite FR0 in Ha.
      split.
      - intros [Hf|[]]. destruct (FPB1 a Hf) as [_ LT]. clear - LT Ha. lia.
      - apply (GzErrNullP.frame_not_xsys48 _ _ _ _ _ _ _ GZ_SCHED_BELOW DF TF m st d LB LBL ra sp tp fc lo B HDF PRE).
        clear - Ha. lia. }
     
    destruct (proj1 KEEP g1 (ZHooksS.gs0 d1) rc2 g2 gh2 (conj RH HV0) ERUN) as (RC01 & KP & KS & KZ).
    assert (RCR : -2^31 <= rc2 < 2^31) by (clear - RC01; lia).
    pose proof RH2 as (RMODE2 & RHOW2 & RBUF2 & RHV2 & RNX2 & RAI2 & _ & _ & _ & REOF2 & _ & _ & _ & _ & RSIZE2 & _).
    assert (HWR : -2^31 <= gz_how g2 < 2^31)
      by (destruct RHOW2 as [H|[H|H]]; rewrite H; cbv; (split; [discriminate| reflexivity])).
    assert (HVR : -2^31 <= gz_have g2 < 2^31).
    { destruct (Z_lt_dec 0 (gz_have g2)) as [PV|PV]; [destruct (RNX2 PV) as [N1 N2]; clear - RHV2 N1 N2 RSIZE2; lia|
                                                      clear - RHV2 PV; lia]. }
    assert (EFR : -2^31 <= gz_eof g2 < 2^31) by (clear - REOF2; lia).
    assert (AIR : -2^31 <= gz_avail_in g2 < 2^31) by (clear - RAI2 RSIZE2; lia).
     
    pose proof REP2 as REP2'. unfold GzReadP.rep in REP2'.
    destruct REP2' as (pa2 & ma2 & ia2 & oa2 & nx2 & sx2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pad12 & pad22
                       & zr12 & zr22 & SELFx & CELLS2 & _).
    unfold gz_cells, c4, c8, pick, gz_rd in CELLS2.
    rewrite RMODE2, Z.eqb_refl in CELLS2. cbn [negb] in CELLS2. cbv beta iota in CELLS2.
    split_groups CELLS2 GF_GROUPS.
    destruct (Z.eq_dec rc2 (-1)) as [RC|RC].
    {  
      apply (GzFetchTurnP.lift_run_eq PS _ (fun _ => ZIface.sret (-1, g2))).
      { unfold GzFetchModelP.frest_look. rewrite RC. reflexivity. }
      to_evtP. eapply gf_look_ret_err with (rc := rc2); [reflexivity| exact RC|]. cbv beta.
      eapply (gf_exit_ret DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 (-1) g2 d2 st2
                m2 LBL2 fc2);
        [exact PRE| exact HDF| exact F_SP| exact MUN| exact WM| exact ACC2| exact MI2| exact FR0| exact FRW2|
         exact HEAP2| exact DPOST2| exact HP2x| exact MOK2| exact RDWB2]. }
    assert (RCB : (rc2 =? -1) = false) by (apply Z.eqb_neq; exact RC).
    destruct (Z.eq_dec (gz_how g2) LOOK) as [HL2|HL2].
    {  
      apply (GzFetchTurnP.lift_run_eq PS _ (fun _ => ZIface.sret (0, g2))).
      { unfold GzFetchModelP.frest_look. rewrite RCB, HL2. reflexivity. }
      to_evtP.
      eapply gf_look_ret_look with (p := p) (rc := rc2) (how := gz_how g2);
        [reflexivity| exact RCR| exact RC| reflexivity| exact P0| exact P64| rewrite HL2; reflexivity| eassumption|].
      intros a0'. cbv beta.
      eapply (gf_exit_ret DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 0 g2 d2 st2 m2
                LBL2 fc2);
        [exact PRE| exact HDF| exact F_SP| exact MUN| exact WM| exact ACC2| exact MI2| exact FR0| exact FRW2|
         exact HEAP2| exact DPOST2| exact HP2x| exact MOK2| exact RDWB2]. }
    assert (HLB2 : (gz_how g2 =? LOOK) = false) by (apply Z.eqb_neq; exact HL2).
    destruct ((gz_have g2 =? 0) && ((gz_eof g2 =? 0) || (0 <? gz_avail_in g2))) eqn:AG.
    2:{  
      apply (GzFetchTurnP.lift_run_eq PS _ (fun _ => ZIface.sret (0, g2))).
      { unfold GzFetchModelP.frest_look, GzFetchModelP.fagain. rewrite RCB, HLB2, AG. reflexivity. }
      to_evtP.
      eapply gf_look_ret_go with (p := p) (rc := rc2) (how := gz_how g2);
        [reflexivity| exact RCR| exact RC| reflexivity| exact P0| exact P64| exact HWR| exact HL2| eassumption|].
      intros a0'. cbv beta. to_evtP.
      eapply gf_again_ret with (p := p) (have := gz_have g2) (eof := gz_eof g2) (ai := gz_avail_in g2);
        [reflexivity| exact P0| exact P64| exact HVR| exact EFR| exact AIR| | eassumption| eassumption| eassumption|].
      { apply andb_false_iff in AG. destruct AG as [A|A]; [left; apply Z.eqb_neq; exact A|].
        right. apply orb_false_iff in A. destruct A as [Y1 Y2]. apply Z.eqb_neq in Y1. apply Z.ltb_ge in Y2.
        split; [exact Y1| clear - Y2 RAI2; lia]. }
      intros a0''. cbv beta.
      eapply (gf_exit_ret DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 0 g2 d2 st2 m2
                LBL2 fc2);
        [exact PRE| exact HDF| exact F_SP| exact MUN| exact WM| exact ACC2| exact MI2| exact FR0| exact FRW2|
         exact HEAP2| exact DPOST2| exact HP2x| exact MOK2| exact RDWB2]. }
     
    pose proof AG as AGc. apply andb_true_iff in AG. destruct AG as [AG1 AG2]. apply Z.eqb_eq in AG1.
    assert (EV : gz_eof g2 = 0 \/ 0 < gz_avail_in g2)
      by (apply orb_true_iff in AG2; destruct AG2 as [A|A]; [left; apply Z.eqb_eq; exact A| right; apply Z.ltb_lt; exact A]).
    apply (GzFetchTurnP.lift_run_eq PS _ (GzFetchModelP.floop f n g2)).
    { unfold GzFetchModelP.frest_look, GzFetchModelP.fagain. rewrite RCB, HLB2, AGc. reflexivity. }
    to_evtP.
    eapply gf_look_ret_go with (p := p) (rc := rc2) (how := gz_how g2);
      [reflexivity| exact RCR| exact RC| reflexivity| exact P0| exact P64| exact HWR| exact HL2| eassumption|].
    intros a0'. cbv beta. to_evtP.
    eapply gf_again_loop with (p := p) (have := gz_have g2) (eof := gz_eof g2) (ai := gz_avail_in g2);
      [reflexivity| exact P0| exact P64| exact HVR| exact EFR| exact AIR| exact AG1| | eassumption| eassumption|
       eassumption|].
    { destruct EV as [A|A]; [left; exact A| right; clear - A; lia]. }
    intros a0''. cbv beta.
    apply (IH g2 d2 st2 m2 LBL2 fc2).
    destruct (GzReadFuelSPf.fl_turn_look g1 (ZHooksS.gs0 d1) rc2 g2 gh2 FJ HV0 HL ERUN RC HL2 AG1 EV) as (FJ2 & FM2).
    assert (SYE : ZHooksS.gs_sys gh2 = ZHooksS.gs_sys (ZHooksS.gs0 d2))
      by (cbn [ZHooksS.gs0 ZHooksS.gs_sys]; symmetry; exact SY).
    split; [exact ACC2|]. split; [exact REP2|]. split; [exact HEAP2|].
    split; [exact (gf_hpre_next_look g1 (ZHooksS.gs0 d1) rc2 g2 gh2 KEEP HPRE1 ERUN RC HL2 AG1 RH2 WQ2 UI2 MOK2 RDWB2
                     CP2')|].
    split; [exact DPOST2|].
    split; [exact (GzFetchModelP.fj_sys g2 gh2 (ZHooksS.gs0 d2) SYE FJ2)|].
    split; [rewrite <- (GzFetchModelP.fm_sys g2 gh2 (ZHooksS.gs0 d2) SYE); clear - FM FM2; lia|].
    split; [exact FRW2|]. split; [exact MI2|].
    pose proof A2 as A2'. rewrite GzReadRunPf.n_look_val, RCB in A2'. clear - A2' TK. lia.
  Qed.

  

  Definition gf_arm_stmt (f : nat) (HOW : gzst -> Prop) : Prop :=
    forall (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (lo B p : Z) (g : gzst) (m0 : mem) (fr0 : cell) (n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32) (xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (F : bvmap 5 word),
    gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m0 fr0 -> 48 <= DF ->
    gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 (S n) g1 d1 st1 m1 LBL1 fc1 ->
    HOW g1 ->
    (forall (g2 : gzst) (d2 : DS) (st2 : PState) (m2 : mem) (LBL2 : list block) (fc2 : bv 32)
            (yra u0 u1 u2 ys1 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F2 : bvmap 5 word),
       gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 n g2 d2 st2 m2 LBL2 fc2 ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f n g2) d2) st2
         (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g)
         (MS (mkR yra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 (Z_to_bv 64 p) ys1 b0 b1 b2 b3 b4 b5 b6 b7
                  (Z_to_bv 64 2) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
             F2 (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc2 None m2 (seg_rom PS))) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1
      (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g)
      (MS (mkR xra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 (Z_to_bv 64 p) xs1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc1 None m1 (seg_rom PS)).

  Lemma gf_arm_look_stmt : fetch_turn_keep_stmt -> forall f : nat, gf_arm_stmt f (fun g1 => gz_how g1 = LOOK).
  Proof using All.
    intros KEEP f. unfold gf_arm_stmt. intros. eapply (gf_arm_look KEEP f); eassumption.
  Qed.

  

  Lemma gf_decomp_call : forall (f : nat) (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B p : Z) (g : gzst) (m0 : mem)
      (fr0 : cell) (n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32)
      (xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m0 fr0 -> 48 <= DF ->
    gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 n g1 d1 st1 m1 LBL1 fc1 ->
    gz_how g1 = GZIP -> (GzReadM.GZ_RD_FUEL <= f)%nat ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => GzReadFuel.rd_decomp StrError.strerror_m f hk g1 GzReadM.GzToOut (2 * gz_size g1)) d1) st1
      (fun r st2 ms2 => exists m1' : mem,
         accP (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m1' LBL1 fc1 g1
         /\ GzReadP.rep PS gz_defrep gz_infrep m1' (bmapS (DState.d_blocks d1) LBL1) p g1
         /\ rw_cells PS m1' (bv_unsigned sp - 48) [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
         /\ gf_callq (AddrPS.f_gz_fetch + 96) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp (Z_to_bv 64 p) xs1 (Z_to_bv 64 2) s3
              s4 s5 s6 s7 s8 s9 s10 s11 LB lo B p g1 d1 m1' LBL1 (fun a : Z * list Z * gzst => fst (fst a)) snd
              (fun hk => GzReadFuel.rd_decomp StrError.strerror_m f hk g1 GzReadM.GzToOut (2 * gz_size g1))
              (GzReadRunPf.n_dout g1) (GzReadRun.rrelW g1) r st2 ms2)
      (MS (mkR xra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 (Z_to_bv 64 p) xs1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc1 None m1 (seg_rom PS)).
  Proof using All.
    intros f DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1 m1 LBL1 fc1
      xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
      (PRE & HDL & HDD & F_SP & MUN & WM & FR0 & CPK & HEAP0 & HX0 & HXT0 & P0 & P64) HDF
      (ACC & REP1 & HEAP1 & HPRE1 & DPRE1 & FJ & FM & FRW & MI1 & TK) HG HF.
    pose proof HPRE1 as ((RH & HV0) & WQ & UI & MOK & RDWB & CP0 & LOWU & SUMB & SZ0).
    pose proof DPRE1 as (F2 & SW & ERN).
    pose proof PRE as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & ST & HLOD & MI & HSAP & HTPS) & HERRP & HSCH & HATOP
                        & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof ACC as (CP1 & ACCR). pose proof CP1 as ((_ & _ & _ & RH1h & _) & _ & ND1 & IDS1).
    pose proof ACCR as (_ & _ & _ & _ & _ & _ & A1).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    assert (F_LO : 0 <= lo /\ lo + 48 <= bv_unsigned sp) by (clear - HATOP HA0 HLOD HDF; lia).
    pose proof (GzReadRunPf.phi_range g) as PG. pose proof (GzReadRunPf.phi_range g1) as PG1.
    assert (A0 : 0 <= DState.d_alloc_n d1) by (clear - HAN A1; lia).
    pose proof RH as (RMODE & RHOW & RBUF & RHV & RNX & RAI & RAIQ & RSK & RAG & REOF & RPAST & RGZ & RSZ & RWANT & RSIZE
                      & _).
    destruct RBUF as [(Z0 & _)|(SZP & bi & ii & bo & oo & EIN & LIN & EOUT & LOUT)];
      [exfalso; destruct (SZ0 Z0) as [HL _]; rewrite HG in HL; discriminate HL|].
    destruct (RGZ HG) as (zs & sti & ESTRM).
    assert (HD : gz_has_def g1 = false) by (unfold gz_has_def; rewrite ESTRM; reflexivity).
    assert (RUN : GzRunFacts.gz_runLd (GzReadRunPf.n_dout g1) 2 ZHooksD.G0
                    (fun hk => GzReadFuel.rd_decomp StrError.strerror_m f hk g1 GzReadM.GzToOut (2 * gz_size g1))
                    (gz_blks g1) (GzReadRun.rrelW g1)).
    { exact (GzReadRunPf.decomp_out_runLd GzReadUiPf.gz_inflate_hm_ui ZHooksD.G0 f g1 (conj RH MOK)
               (conj RDWB (conj WQ UI)) SZP). }
    assert (NB : forall a, GzReadRunPf.n_dout g1 a <= GzReadRun.gz_phi g1 + 1).
    { intros [[r0 b0] g']. rewrite GzReadRunPf.n_dout_val. pose proof (GzReadRunPf.phi_range g').
      destruct ((r0 =? -1) || GzReadRun.gz_atE g'); lia. }
    pose proof (gf_fpb st1 LB LBL1 m1 d1 p g1 (bv_unsigned sp - 48) lo RH1h REP1 HEAP1 HATOP
                  ltac:(clear - F_LO; lia)) as FPB1.
    assert (PTOP : p + 247 < bv_unsigned sp - 48).
    { apply (fun H => proj2 (FPB1 (p + 247) H)). left. clear. lia. }
     
    pose proof REP1 as REP'. unfold GzReadP.rep in REP'.
    destruct REP' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & SELF & CELLS & _ & _ & _ & _ & _ & REST & _).
    destruct REST as (_ & _ & _ & RBUFS & _).
    assert (BT : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff; apply Z.eqb_neq; clear - SZP; lia).
    destruct (RBUFS BT) as (_ & BOUT). rewrite EOUT in BOUT. unfold buf_ok in BOUT.
    destruct BOUT as ((ko & Lko & Ako & _) & _). subst oa.
    assert (IBO : In bo (gz_blks g1)).
    { pose proof (in_owned_out g1 bo oo EOUT) as Io. unfold gz_owned in Io.
      destruct (gz_blks g1) as [|x0 l0]; [destruct Io| right; exact Io]. }
    destruct (proj1 (proj2 HEAP1) bo IBO) as (ko' & Lko' & Iko). rewrite Lko in Lko'. injection Lko' as <-.
    destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 ko RH1h Iko) as (KB0 & KB1 & KB2).
    unfold gz_cells, c4, c8, pick, gz_rd in CELLS.
    rewrite RMODE, Z.eqb_refl in CELLS. cbn [negb] in CELLS. cbv beta iota in CELLS.
    split_groups CELLS GF_GROUPS.
    to_evtP.
    eapply gf_head_decomp with (p := p) (how := gz_how g1) (size := gz_size g1) (oa := blk_addr ko);
      [reflexivity| reflexivity| exact P0| exact P64| rewrite HG; reflexivity| clear - SZP RSIZE; lia|
       clear - KB0 KB1 KB2 HA1; lia| eassumption| eassumption| eassumption| eassumption| eassumption| exact MI1| ].
    intros m2 MUN2 WM2 MI2 C160 C168. cbv beta.
     
    assert (ACC2 : accP (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m2 LBL1 fc1 g1).
    { refine (conj _ ACCR).
      refine (gf_store_cpost _ tp LB LBL _ lo m0 st1 d1 m1 LBL1 fc1 B m2 (p + 160) (p + 172) CP1 HTP HATOP _ _ MUN2 WM2
                MI2 _).
      - clear - HSPB F_LO HATOP. lia.
      - intros k Ik. exact (proj2 (proj2 (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH Ik))).
      - intros a Ha. split; [left; left; clear - Ha; lia|].
        apply (fun H => proj1 (FPB1 a H)). left. clear - Ha. lia. }
    assert (REP2 : GzReadP.rep PS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d1) LBL1) p g1).
    { exact (gf_store_rep st1 (LB ++ LBL1) m1 m2 _ p g1 (blk_addr ko) (2 * gz_size g1) RH1h HEAP1 REP1 HD MUN2 WM2 P0 P64
               C160 C168). }
    assert (FRW2 : rw_cells PS m2 (bv_unsigned sp - 48) [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (DrvAgree.rw_cells_magree PS _ m1 m2 _ _ (GzErrNullP.magree1 m1 m2 _ _ MUN2 WM2) FRW). intros a Ha. cbv beta.
      right. clear - Ha PTOP. lia. }
    eapply implM_mono.
    { eapply (GzFetchTurnP.gf_leaves_run PS _ (GzReadRunPf.n_dout g1) 2 (gz_blks g1) (GzReadRun.rrelW g1) d1 st1 _ _
                RUN SW).
      eapply (GzFetchTurnP.gf_leaves_blk PS _ (GzReadRunPf.n_dout g1) 2 (gz_blks g1) (GzReadRun.rrelW g1) d1 st1 _ _
                RUN SW A0);
        [intros a; specialize (NB a); clear - NB TK PG PG1 HAT TF8; lia| exact ND1|
         intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS1) y Hy)| ].
      eapply (GzFetchTurnP.gf_leaves PS _ (GzReadRunPf.n_dout g1) 2 (gz_blks g1) (GzReadRun.rrelW g1) d1 st1 _ _
                RUN SW A0);
        [intros a; specialize (NB a); clear - NB TK PG PG1 HAT TF8; lia| ].
      eapply (HDECOMP p g1 _ a2 f HF d1 st1 LB LBL1 m2);
        [split; [rewrite unsigned_lit by (clear - P0 P64; lia); reflexivity| split; reflexivity]
        | | exact REP2| exact HEAP1
        | exact (conj (conj RH HV0) (conj HG (conj WQ (conj UI (conj MOK (conj RDWB (conj LOWU SUMB)))))))
        | exact DPRE1
        | exact (ex_intro _ bo (ex_intro _ oo (ex_intro _ ko (conj EOUT (conj Lko (conj C160 C168))))))
        | intros a []| intros a []].
      eapply (gf_cpre_next (DF - 48) TF DD GzReadPW2.GZDECOMP_TICKS_W m0 st d LB LBL ra _ _ tp fc lo B p g st1 d1 m2 LBL1
                fc1 g1 CPK ACC2 HX0 HXT0);
        [clear - HDD; lia| rewrite unsigned_lit by lia; reflexivity|
         unfold GzReadPW2.GZDECOMP_TICKS_W; clear - TK PG PG1 HAT TF8; lia]. }
     
    intros [res d2] st2 ms2
      ((((t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F2' & fc2 & m3 & LBL2 & E
          & CP2 & LK2 & HEAP2 & DPOST2 & HP2 & MK2 & MOK2 & RDWB2)
         & S2 & C2 & A2 & _) & FR & DR & (kept & RK & GR)) & (gh2 & ERUN & SY)).
    cbn [fst snd] in *.
    match type of E with context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) in E by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    exists m2. split; [exact ACC2|]. split; [exact REP2|]. split; [exact FRW2|].
    unfold gf_callq. cbn [fst snd].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F2', fc2, m3, LBL2, kept, gh2.
    split; [exact E|]. split; [exact CP2|]. split; [exact LK2|]. split; [exact HEAP2|]. split; [exact DPOST2|].
    split; [exact HP2|]. split; [exact MK2|]. split; [exact MOK2|]. split; [exact RDWB2|]. split; [exact S2|].
    split; [exact C2|]. split; [exact A2|]. split; [exact FR|]. split; [exact DR|]. split; [exact RK|].
    split; [exact GR|]. exact (conj ERUN SY).
  Qed.

   
  Lemma gf_arm_decomp_stmt : fetch_turn_keep_stmt -> forall f : nat, (GzReadM.GZ_RD_FUEL <= f)%nat ->
    gf_arm_stmt f (fun g1 => gz_how g1 = GZIP).
  Proof using All.
    intros KEEP f HF. unfold gf_arm_stmt.
    intros DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1 m1
      LBL1 fc1 xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CTX HDF INV HG IH.
    pose proof CTX as (PRE & HDL & HDD & F_SP & MUN & WM & FR0 & CPK & HEAP0 & HX0 & HXT0 & P0 & P64).
    pose proof INV as (ACC & REP1 & HEAP1 & HPRE1 & DPRE1 & FJ & FM & FRW & MI1 & TK).
    pose proof HPRE1 as ((RH & HV0) & WQ & UI & MOK & RDWB & CP0 & LOWU & SUMB & SZ0).
    pose proof DPRE1 as (F21 & SW & ERN).
    pose proof PRE as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & ST & HLOD & MI & HSAP & HTPS) & HERRP & HSCH & HATOP
                        & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as HA0.
    assert (F_LO : 0 <= lo /\ lo + 48 <= bv_unsigned sp) by (clear - HATOP HA0 HLOD HDF; lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (clear - F_SP; rewrite unsigned_lit by lia; reflexivity).
    apply (GzFetchTurnP.gf_turn_decomp PS f n g1 d1 st1 _ _ _ HG SW (conj (conj RH HV0) MOK) (conj RDWB (conj WQ UI))
             (gf_decomp_call f DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 (S n)
                g1 d1 st1 m1 LBL1 fc1 xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CTX HDF INV HG HF)).
    intros [[rc2 bytes2] g2] d2 st2 ms2 (m1' & ACC1 & REP1' & FRW1 & HQ). unfold gf_callq in HQ. cbn [fst snd] in HQ.
    destruct HQ as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & LBL2 & kept
                    & gh2 & E & CP2 & LK2 & HEAP2 & DPOST2 & HP2x & MK2 & MOK2 & RDWB2 & S2 & C2 & A2 & FR & DR & RK & GR
                    & ERUN & SY).
    subst ms2. cbv beta in ERUN.
    destruct RK as (((RH2 & _) & PK & SELF2) & RW2). cbn [fst snd] in PK, SELF2, RH2, RW2.
    pose proof HP2x as HP2. unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost in HP2. cbn [snd] in HP2.
    destruct HP2 as ((REP2 & _) & WQ2 & UI2 & CP2').
    pose proof CP2 as ((MI2 & _) & _).
    pose proof ACC1 as ((DP1 & _) & _). destruct DP1 as (_ & _ & _ & RH1h & _).
    pose proof (gf_fpb st1 LB LBL1 m1' d1 p g1 (bv_unsigned sp - 48) lo RH1h REP1' HEAP1 HATOP
                  ltac:(clear - F_LO; lia)) as FPB1.
     
    assert (ACC2 : accP (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL lo B p GzReadP.no_buf m0 d g st2 d2 m2 LBL2 fc2 g2).
    { apply (gf_step (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL lo B p m0 d g st1 d1 m1' LBL1 fc1 g1 st2 d2 m2 LBL2 fc2
               g2 kept ACC1 HEAP0 HIDS CP2 LK2 HEAP2 MK2);
        [rewrite USP; exact FPB1| exact FR| exact DR| exact PK| exact GR| exact SELF2| exact S2| exact C2|
         exact (proj1 A2)]. }
     
    assert (FRW2 : rw_cells PS m2 (bv_unsigned sp - 48) [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { refine (GzErrNullP.keep_frame _ _ _ _ _ _ _ GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL1 _ tp _ lo m1' st2 d2 m2 LBL2
                fc2 B (bv_unsigned sp - 48) _ CP2 USP _ FRW1).
      intros a Ha. cbn [cells_size csize] in Ha. rewrite FR0 in Ha.
      split.
      - intros [Hf|[]]. destruct (FPB1 a Hf) as [_ LT]. clear - LT Ha. lia.
      - apply (GzErrNullP.frame_not_xsys48 _ _ _ _ _ _ _ GZ_SCHED_BELOW DF TF m st d LB LBL ra sp tp fc lo B HDF PRE).
        clear - Ha. lia. }
     
    destruct (proj2 KEEP f g1 (ZHooksS.gs0 d1) rc2 bytes2 g2 gh2 (conj RH HV0) HG ERUN) as (RC01 & KP & KS & KZ).
    assert (RCR : -2^31 <= rc2 < 2^31) by (clear - RC01; lia).
    pose proof RH2 as (RMODE2 & RHOW2 & RBUF2 & RHV2 & RNX2 & RAI2 & _ & _ & _ & REOF2 & _ & _ & _ & _ & RSIZE2 & _).
    assert (HVR : -2^31 <= gz_have g2 < 2^31).
    { destruct (Z_lt_dec 0 (gz_have g2)) as [PV|PV]; [destruct (RNX2 PV) as [N1 N2]; clear - RHV2 N1 N2 RSIZE2; lia|
                                                      clear - RHV2 PV; lia]. }
    assert (EFR : -2^31 <= gz_eof g2 < 2^31) by (clear - REOF2; lia).
    assert (AIR : -2^31 <= gz_avail_in g2 < 2^31) by (clear - RAI2 RSIZE2; lia).
     
    pose proof REP2 as REP2'. unfold GzReadP.rep in REP2'.
    destruct REP2' as (pa2 & ma2 & ia2 & oa2 & nx2 & sx2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pad12 & pad22
                       & zr12 & zr22 & SELFx & CELLS2 & _).
    unfold gz_cells, c4, c8, pick, gz_rd in CELLS2.
    rewrite RMODE2, Z.eqb_refl in CELLS2. cbn [negb] in CELLS2. cbv beta iota in CELLS2.
    split_groups CELLS2 GF_GROUPS.
    destruct (Z.eq_dec rc2 (-1)) as [RC|RC].
    {  
      apply (GzFetchTurnP.lift_run_eq PS _ (fun _ => ZIface.sret (-1, g2))).
      { unfold GzFetchModelP.frest_decomp. rewrite RC. reflexivity. }
      to_evtP. eapply gf_decomp_ret_err with (rc := rc2); [reflexivity| exact RC|]. cbv beta.
      eapply (gf_exit_ret DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 (-1) g2 d2 st2
                m2 LBL2 fc2);
        [exact PRE| exact HDF| exact F_SP| exact MUN| exact WM| exact ACC2| exact MI2| exact FR0| exact FRW2|
         exact HEAP2| exact DPOST2| exact HP2x| exact MOK2| exact RDWB2]. }
    assert (RCB : (rc2 =? -1) = false) by (apply Z.eqb_neq; exact RC).
    destruct ((gz_have g2 =? 0) && ((gz_eof g2 =? 0) || (0 <? gz_avail_in g2))) eqn:AG.
    2:{  
      apply (GzFetchTurnP.lift_run_eq PS _ (fun _ => ZIface.sret (0, g2))).
      { unfold GzFetchModelP.frest_decomp, GzFetchModelP.fagain. rewrite RCB, AG. reflexivity. }
      to_evtP. eapply gf_decomp_ret_go with (rc := rc2); [reflexivity| exact RCR| exact RC|]. cbv beta. to_evtP.
      eapply gf_again_ret with (p := p) (have := gz_have g2) (eof := gz_eof g2) (ai := gz_avail_in g2);
        [reflexivity| exact P0| exact P64| exact HVR| exact EFR| exact AIR| | eassumption| eassumption| eassumption|].
      { apply andb_false_iff in AG. destruct AG as [A|A]; [left; apply Z.eqb_neq; exact A|].
        right. apply orb_false_iff in A. destruct A as [Y1 Y2]. apply Z.eqb_neq in Y1. apply Z.ltb_ge in Y2.
        split; [exact Y1| clear - Y2 RAI2; lia]. }
      intros a0''. cbv beta.
      eapply (gf_exit_ret DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 0 g2 d2 st2 m2
                LBL2 fc2);
        [exact PRE| exact HDF| exact F_SP| exact MUN| exact WM| exact ACC2| exact MI2| exact FR0| exact FRW2|
         exact HEAP2| exact DPOST2| exact HP2x| exact MOK2| exact RDWB2]. }
     
    pose proof AG as AGc. apply andb_true_iff in AG. destruct AG as [AG1 AG2]. apply Z.eqb_eq in AG1.
    assert (EV : gz_eof g2 = 0 \/ 0 < gz_avail_in g2)
      by (apply orb_true_iff in AG2; destruct AG2 as [A|A]; [left; apply Z.eqb_eq; exact A| right; apply Z.ltb_lt; exact A]).
    apply (GzFetchTurnP.lift_run_eq PS _ (GzFetchModelP.floop f n g2)).
    { unfold GzFetchModelP.frest_decomp, GzFetchModelP.fagain. rewrite RCB, AGc. reflexivity. }
    to_evtP. eapply gf_decomp_ret_go with (rc := rc2); [reflexivity| exact RCR| exact RC|]. cbv beta. to_evtP.
    eapply gf_again_loop with (p := p) (have := gz_have g2) (eof := gz_eof g2) (ai := gz_avail_in g2);
      [reflexivity| exact P0| exact P64| exact HVR| exact EFR| exact AIR| exact AG1| | eassumption| eassumption|
       eassumption|].
    { destruct EV as [A|A]; [left; exact A| right; clear - A; lia]. }
    intros a0''. cbv beta.
    apply (IH g2 d2 st2 m2 LBL2 fc2).
    destruct (GzReadFuelSPf.fl_turn_decomp f g1 (ZHooksS.gs0 d1) rc2 bytes2 g2 gh2
                (Nat.le_trans _ _ _ GzReadFuelSPf.CD_le HF) FJ HV0 HG ERUN RC AG1 EV) as (FJ2 & FM2).
    assert (SYE : ZHooksS.gs_sys gh2 = ZHooksS.gs_sys (ZHooksS.gs0 d2))
      by (cbn [ZHooksS.gs0 ZHooksS.gs_sys]; symmetry; exact SY).
    assert (ATE : GzReadRun.gz_atE g2 = false).
    { unfold GzReadRun.gz_atE. destruct EV as [E0|AP]; [rewrite E0; reflexivity|].
      replace (gz_avail_in g2 =? 0) with false by (symmetry; apply Z.eqb_neq; clear - AP; lia). apply andb_false_r. }
    split; [exact ACC2|]. split; [exact REP2|]. split; [exact HEAP2|].
    split; [exact (gf_hpre_next_decomp f g1 (ZHooksS.gs0 d1) rc2 bytes2 g2 gh2 KEEP HPRE1 HG ERUN AG1 RH2 WQ2 UI2 MOK2
                     RDWB2 CP2')|].
    split; [exact DPOST2|].
    split; [exact (GzFetchModelP.fj_sys g2 gh2 (ZHooksS.gs0 d2) SYE FJ2)|].
    split; [rewrite <- (GzFetchModelP.fm_sys g2 gh2 (ZHooksS.gs0 d2) SYE); clear - FM FM2; lia|].
    split; [exact FRW2|]. split; [exact MI2|].
    pose proof A2 as A2'. rewrite GzReadRunPf.n_dout_val, RCB, ATE in A2'. cbn [orb] in A2'. clear - A2' TK. lia.
  Qed.

  

  Lemma gf_loop : fetch_turn_keep_stmt -> forall f : nat,
    gf_arm_stmt f (fun g1 => gz_how g1 = GZIP) -> gf_arm_stmt f (fun g1 => gz_how g1 = COPY) ->
    forall (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (lo B p : Z) (g : gzst) (m0 : mem) (fr0 : cell),
    gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m0 fr0 -> 48 <= DF ->
    forall (n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32) (xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (F : bvmap 5 word),
    gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 n g1 d1 st1 m1 LBL1 fc1 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f n g1) d1) st1
      (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g)
      (MS (mkR xra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 (Z_to_bv 64 p) xs1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc1 None m1 (seg_rom PS)).
  Proof using All.
    intros KEEP f ARMD ARMC DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 CTX HDF.
    induction n as [|n IHn];
      intros g1 d1 st1 m1 LBL1 fc1 xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV.
    - exfalso. destruct INV as (_ & _ & _ & _ & _ & FJ & FM & _).
      pose proof (GzReadFuelSPf.fm_nonneg g1 _ FJ) as NN. change (Z.of_nat 0) with 0 in FM. clear - NN FM. lia.
    - pose proof INV as (_ & _ & _ & ((RH & _) & _) & _).
      destruct (proj1 (proj2 RH)) as [HL|[HC|HG]].
      + eapply (gf_arm_look_stmt KEEP f); [exact CTX| exact HDF| exact INV| exact HL|].
        intros. eapply IHn. eassumption.
      + eapply ARMC; [exact CTX| exact HDF| exact INV| exact HC|].
        intros. eapply IHn. eassumption.
      + eapply ARMD; [exact CTX| exact HDF| exact INV| exact HG|].
        intros. eapply IHn. eassumption.
  Qed.

  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.

   
  Lemma gz_fetch_go : fetch_turn_keep_stmt -> forall (f : nat) (p : Z) (g : gzst) (a1 a2 : word) (DF : Z),
    (GzReadM.GZ_RD_FUEL <= f)%nat ->
    gf_arm_stmt f (fun g1 => gz_how g1 = GZIP) -> gf_arm_stmt f (fun g1 => gz_how g1 = COPY) ->
    48 <= DF -> 48 + DL <= DF -> 48 + DD <= DF ->
    GzReadM.gz_serious g && (gz_again g =? 0) = false ->
    gf_contract DF p g a1 a2 f.
  Proof using All.
    intros KEEP f p g a1 a2 DF HF ARMD ARMC HDF HDL HDD HGO.
    unfold gf_contract, GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B (Ha0 & _ & _) PRE REP HEAP HPRE DPRE _ _ _.
    pose proof HPRE as HPRE0. destruct HPRE as ((RH & HV0) & WQ & UI & MOK & RDWB & CP0 & LOWU & SUMB & SZ0).
    pose proof RH as RH0.
    destruct RH as (RMODE & RHOW & RBUF & RHV & RNX & RAI & RAIQ & RSK & RAG & REOF & RPAST & RGZ & RSZ & RWANT & RSIZE
                    & RNOS & RCAR & RERR & RPATH).
    pose proof (GzErrNullP.word_range a0 p Ha0) as PR. pose proof (GzErrNullP.word_of_unsigned a0 p Ha0) as A0. subst a0.
    pose proof PRE as PRE'.
    destruct PRE' as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & ST & HLOD & MI & HSAP & HTPS) & HERRP & HSCH & HATOP & HBRK)
                      & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof REP as REP0. unfold GzReadP.rep in REP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & SELF & CELLS & LP1 & LP2 & LZ1 & LZ2 & RNG & REST & NOB & MODE & APART).
    destruct SELF as (kS & LkS & AkS & SkS).
    assert (ISELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
    destruct (proj1 (proj2 HEAP) (gz_self g) ISELF) as (kS' & LkS' & IkS). rewrite LkS in LkS'. injection LkS' as <-.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kS HRH IkS) as (BS0 & BS1 & BS2).
    pose proof (GZ_RHEAP_POS st (LB ++ LBL) m kS HRH IkS) as POS.
    assert (ERNG : -2^31 <= gz_err g < 2^31).
    { cbn [In] in RERR.
      cbv delta [ZIface.Z_OK ZIface.Z_BUF_ERROR ZIface.Z_ERRNO ZIface.Z_STREAM_ERROR ZIface.Z_DATA_ERROR
                 ZIface.Z_MEM_ERROR] in RERR. clear - RERR. lia. }
    assert (AGR : -2^31 <= gz_again g < 2^31) by (clear - RAG; lia).
    assert (F_P0 : 0 < p) by (clear - POS AkS; lia).
    assert (F_P1 : p + 248 <= bv_unsigned sp - 48) by (clear - BS2 AkS SkS HATOP HLOD HDF; lia).
    assert (F_SP : 48 <= bv_unsigned sp /\ bv_unsigned sp <= 2^47) by (clear - HSPB HB47 HLOD HATOP HA0 HDF; lia).
    assert (F_LO : 0 <= lo /\ lo + 48 <= bv_unsigned sp) by (clear - HATOP HA0 HLOD HDF; lia).
    assert (F_P64 : p + 248 <= 2^64) by (clear - F_P1 F_SP; lia).
    assert (SPM : bv_unsigned sp + -48 = bv_unsigned sp - 48) by (clear; lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (clear - F_SP; rewrite unsigned_lit by lia; reflexivity).
    assert (GO : gz_err g = 0 \/ gz_err g = -5 \/ gz_again g <> 0).
    { pose proof HGO as HG'. apply andb_false_iff in HG'. destruct HG' as [H|H].
      - unfold GzReadM.gz_serious in H. apply negb_false_iff in H. apply orb_true_iff in H.
        destruct H as [H|H]; apply Z.eqb_eq in H; [left; exact H| right; left; exact H].
      - right; right. apply Z.eqb_neq. exact H. }
    unfold gz_cells, c4, c8 in CELLS.
    split_groups CELLS GF_GROUPS.
    unfold GzReadP.wz.
    to_evtP.
    eapply gf_entry_go with (p := p) (err := gz_err g) (again := gz_again g) (lo := lo);
      [reflexivity| exact F_P0| exact F_P64| exact ERNG| exact AGR| exact GO| eassumption| eassumption| exact MI|
       exact ST| exact (proj1 F_LO)| exact (proj2 F_LO)| exact (proj2 F_SP)| exact SP16| exact F_P1| ].
    intros a0' a1'' m2 fr0 FR0 MUN WM MI2 ST2 FR. cbv beta.
    rewrite SPM in FR. rewrite SPM.
    apply (GzFetchTurnP.lift_run_eq PS _ (GzFetchModelP.floop f f g)).
    { unfold GzReadM.gz_fetch_m. rewrite HGO. reflexivity. }
    assert (S16 : (bv_unsigned sp - 48) mod 16 = 0).
    { rewrite <- (Z.mod_add (bv_unsigned sp - 48) 3 16) by (clear; lia).
      replace (bv_unsigned sp - 48 + 3 * 16) with (bv_unsigned sp) by (clear; lia). exact SP16. }
    assert (CPK0 : cpre 0 0 m2 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B).
    { eapply (@GzErrNullP.cpre_lower rc RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
                DF TF 48 0 0 m m2);
        [clear; lia| clear; lia| clear - HDF; lia| clear - TF8; lia| exact PRE|
         exact (fun x H => GzErrNullP.munch1w m m2 _ _ x MUN H)|
         exact (GzErrNullP.magree1 _ _ _ _ MUN WM)| exact WM| exact MI2| exact ST2| exact S16| exact HRA]. }
    assert (CPK : cpre (DF - 48) TF m2 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B).
    { eapply (@GzErrNullP.cpre_lower rc RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
                DF TF 48 (DF - 48) TF m m2);
        [clear; lia| clear - HDF; lia| clear; lia| clear; lia| exact PRE|
         exact (fun x H => GzErrNullP.munch1w m m2 _ _ x MUN H)|
         exact (GzErrNullP.magree1 _ _ _ _ MUN WM)| exact WM| exact MI2| exact ST2| exact S16| exact HRA]. }
    pose proof (gf_fpb st LB LBL m d p g (bv_unsigned sp - 48) lo HRH REP0 HEAP HATOP ltac:(clear - F_LO; lia)) as FPB0.
    assert (CTX : gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m2 fr0).
    { split; [exact PRE|]. split; [exact HDL|]. split; [exact HDD|]. split; [exact F_SP|]. split; [exact MUN|].
      split; [exact WM|]. split; [exact FR0|]. split; [exact CPK|]. split; [exact HEAP|].
      split; [intros a Ha; exact (proj1 (FPB0 a Ha))|].
      split; [| exact (conj F_P0 F_P64)].
      intros i Hi Hf. apply (GZ_RHEAP_TLS st (LB ++ LBL) m _ HRH (proj1 (FPB0 _ Hf))). rewrite HTP. clear - Hi. lia. }
    apply (gf_loop KEEP f ARMD ARMC DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m2 fr0
             CTX HDF f g d st m2 LBL fc).
    assert (REP2 : GzReadP.rep PS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d) LBL) p g).
    { apply (GzStateP.gzrep_agree PS gz_defrep gz_infrep m m2 _ _ p g FDH FIH REP0 WM (fun b _ => eq_refl)).
      intros a Ha. destruct (FPB0 a Ha) as [(k & Ik & Hk) LT].
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH Ik) as (B0 & _ & _).
      apply (GzErrNullP.munch1w m m2 (bv_unsigned sp - 48) (bv_unsigned sp) (Mem.wa a) MUN).
      rewrite Mem.wa_unsigned by (clear - B0 Hk LT F_SP; lia). clear - LT. lia. }
    assert (FJ0 : GzReadFuelSPf.fj g (ZHooksS.gs0 d)).
    { apply GzReadFuelSPf.fj_intro; [exact (conj RH0 MOK)| exact (conj RDWB (conj WQ UI))| exact (proj1 (proj2 DPRE))|
                                     exact CP0| exact (proj1 DPRE)]. }
    split.
    { apply (gf_acc0 m2 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B p g CPK0 MI2).
      rewrite USP. exact ST2. }
    split; [exact REP2|]. split; [exact HEAP|]. split; [exact HPRE0|]. split; [exact DPRE|]. split; [exact FJ0|].
    split.
    { pose proof (GzReadFuelSPf.fm_lt_fuel g _ FJ0) as LT. apply Nat2Z.inj_le in HF. clear - LT HF. lia. }
    split; [exact FR|]. split; [exact MI2|]. clear. lia.
  Qed.

  

  Lemma gz_fetch_contract : fetch_turn_keep_stmt -> forall (f : nat), (GzReadM.GZ_RD_FUEL <= f)%nat ->
    gf_arm_stmt f (fun g1 => gz_how g1 = GZIP) -> gf_arm_stmt f (fun g1 => gz_how g1 = COPY) ->
    forall (DF : Z), 48 <= DF -> 48 + DL <= DF -> 48 + DD <= DF ->
    forall (p : Z) (g : gzst) (a1 a2 : word), gf_contract DF p g a1 a2 f.
  Proof using All.
    intros KEEP f HF ARMD ARMC DF HDF HDL HDD p g a1 a2.
    destruct (GzReadM.gz_serious g && (gz_again g =? 0)) eqn:T.
    - exact (gz_fetch_ser p g a1 a2 f DF HDF T).
    - exact (gz_fetch_go KEEP f p g a1 a2 DF HF ARMD ARMC HDF HDL HDD T).
  Qed.

  Lemma gz_fetch_stmt_draft : fetch_turn_keep_stmt -> TF = GzReadPW2.GZFETCH_TICKS_W ->
    (forall f : nat, (GzReadM.GZ_RD_FUEL <= f)%nat ->
       gf_arm_stmt f (fun g1 => gz_how g1 = GZIP) /\ gf_arm_stmt f (fun g1 => gz_how g1 = COPY)) ->
    forall (DF : Z), 48 <= DF -> 48 + DL <= DF -> 48 + DD <= DF ->
    @GzReadPW2C.gz_fetch_stmtPW2 rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep AddrPS.f_gz_fetch DF.
  Proof using All.
    intros KEEP ETF ARMS DF HDF HDL HDD. apply (gf_contract_stmt DF ETF).
    intros p g a1 a2 f HF. destruct (ARMS f HF) as [ARMD ARMC].
    exact (gz_fetch_contract KEEP f HF ARMD ARMC DF HDF HDL HDD p g a1 a2).
  Qed.

   
  Lemma gz_fetch_stmt_draft2 : TF = GzReadPW2.GZFETCH_TICKS_W ->
    (forall f : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> gf_arm_stmt f (fun g1 => gz_how g1 = COPY)) ->
    forall (DF : Z), 48 <= DF -> 48 + DL <= DF -> 48 + DD <= DF ->
    @GzReadPW2C.gz_fetch_stmtPW2 rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep AddrPS.f_gz_fetch DF.
  Proof using All.
    intros ETF ARMC DF HDF HDL HDD. apply (gz_fetch_stmt_draft fetch_turn_keep ETF); [| exact HDF| exact HDL| exact HDD].
    intros f HF. exact (conj (gf_arm_decomp_stmt fetch_turn_keep f HF) (ARMC f HF)).
  Qed.

  

   
  #[local] Abbreviation K_CB2x := GzLoadWalkKitP.pf_cb2.

  Lemma gf_copy_facts : forall (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem) (ra sp tp : word)
      (fc : bv 32) (lo B p : Z) (g : gzst) (m0 : mem) (fr0 : cell) (s0 s1 s2 s3 : word) (n : nat) (g1 : gzst)
      (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32),
    gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m0 fr0 -> 96 <= DF ->
    gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 n g1 d1 st1 m1 LBL1 fc1 -> gz_how g1 = COPY ->
    exists (bo : N) (oo : list Z) (ko : block) (D0 : list byte) (hv nx ag : word),
      gz_out g1 = Some (bo, oo) /\ bmapS (DState.d_blocks d1) LBL1 bo = Some ko /\ In ko (LB ++ LBL1)
      /\ Z.of_nat (length oo) = 2 * gz_size g1 /\ 2 * gz_size g1 <= blk_size ko /\ 0 < gz_size g1 <= 65536
      /\ rw_cells PS m1 p [C4 hv] /\ rw_cells PS m1 (p + 8) [C8 nx]
      /\ rw_cells PS m1 (p + 28) [C4 (Z_to_bv 64 (gz_fd g1))]
      /\ rw_cells PS m1 (p + 40) [C4 (Z_to_bv 64 (gz_size g1))]
      /\ rw_cells PS m1 (p + 56) [C8 (Z_to_bv 64 (blk_addr ko))]
      /\ rw_cells PS m1 (p + 72) [C4 (Z_to_bv 64 (gz_how g1))]
      /\ rw_cells PS m1 (p + 76) [C4 ag] /\ rw_cells PS m1 (p + 88) [C4 (Z_to_bv 64 (gz_eof g1))]
      /\ rw_cells PS m1 (blk_addr ko) [CB (Z.to_nat (2 * gz_size g1)) D0]
      /\ TrampSysStmt.sys_cells PS SB m1 (DslZlibS.zt_sys (DState.d_t d1))
      /\ rw_cells PS m1 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d1)))]
      /\ stk PS m1 lo (bv_unsigned sp - 48) /\ mem_inv PS m1
      /\ (0 < p /\ p + 248 <= lo)
      /\ (lo <= bv_unsigned sp - 48 - 48 /\ bv_unsigned sp - 48 < 2 ^ 63)
      /\ (0 < blk_addr ko /\ blk_addr ko + 2 * gz_size g1 <= lo)
      /\ (164 <= bv_unsigned tp /\ errno_addr tp + 4 <= lo)
      /\ (TrampSysStmt.SYS_END SB <= bv_unsigned sp - 48 - 48 \/ bv_unsigned sp - 48 <= TrampSysStmt.PLAN_TAB SB)
      /\ (TrampSysStmt.SYS_END SB <= errno_addr tp \/ errno_addr tp + 4 <= TrampSysStmt.PLAN_TAB SB)
      /\ (blk_addr ko + 2 * gz_size g1 <= TrampSysStmt.PLAN_TAB SB \/ TrampSysStmt.SYS_END SB <= blk_addr ko)
      /\ (blk_addr ko + 2 * gz_size g1 <= errno_addr tp \/ errno_addr tp + 4 <= blk_addr ko)
      /\ (blk_addr ko + 2 * gz_size g1 <= p \/ p + 248 <= blk_addr ko)
      /\ (errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp)
      /\ (p + 248 <= TrampSysStmt.PLAN_TAB SB \/ TrampSysStmt.SYS_END SB <= p)
      /\ gz_ranges g1.
  Proof using All.
    intros DF d st LB LBL m ra sp tp fc lo B p g m0 fr0 s0 s1 s2 s3 n g1 d1 st1 m1 LBL1 fc1
      (PRE & HDL & HDD & F_SP & MUN & WM & FR0 & CPK & HEAP0 & HX0 & HXT0 & P0 & P64) HDF
      (ACC & REP1 & HEAP1 & HPRE1 & DPRE1 & FJ & FM & FRW & MI1 & TK) HC.
    pose proof HPRE1 as ((RH & HV0) & WQ & UI & MOK & RDWB & CP0 & LOWU & SUMB & SZ0).
    pose proof PRE as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & ST & HLOD & MI & HSAP & HTPS) & HERRP & HSCH & HATOP
                        & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof ACC as (CP1 & ACCR). pose proof CP1 as ((_ & _ & _ & RH1h & _) & _ & ND1 & IDS1).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (clear - F_SP; rewrite unsigned_lit by lia; reflexivity).
    pose proof (GzReadRunPf.phi_range g) as PG. pose proof (GzReadRunPf.phi_range g1) as PG1.
     
    assert (CPR : cpre 48 0 m1 st1 d1 LB LBL1 ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc1 lo B).
    { apply (gf_cpre_next (DF - 48) TF 48 0 m0 st d LB LBL ra ra _ tp fc lo B p g st1 d1 m1 LBL1 fc1 g1 CPK ACC HX0
               HXT0); [clear - HDF; lia| exact HRA| clear - TK PG PG1 HAT TF8; lia]. }
    destruct CPR as ((_ & _ & _ & _ & _ & (SC1 & ST1 & LOD1 & _ & SAP1 & TPS1) & (ER1 & EAP1 & ESY1) & _) & _).
    rewrite USP in ST1, LOD1, SAP1.
     
    pose proof RH as (RMODE & RHOW & RBUF & RHV & RNX & RAI & RAIQ & RSK & RAG & REOF & RPAST & RGZ & RSZ & RWANT & RSIZE
                      & _).
    destruct RBUF as [(Z0 & _)|(SZP & bi & ii & bo & oo & EIN & LIN & EOUT & LOUT)];
      [exfalso; destruct (SZ0 Z0) as [HL _]; rewrite HC in HL; discriminate HL|].
    pose proof REP1 as REP'. unfold GzReadP.rep in REP'.
    destruct REP' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & SELF & CELLS & _ & _ & _ & _ & RNG & REST & _ & _ & APART).
    destruct SELF as (kS & LkS & AkS & SkS).
    assert (ISELF : In (gz_self g1) (gz_blks g1)) by (unfold gz_blks; left; reflexivity).
    destruct (proj1 (proj2 HEAP1) (gz_self g1) ISELF) as (kS' & LkS' & IkS). rewrite LkS in LkS'. injection LkS' as <-.
    destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kS RH1h IkS) as (BS0 & BS1 & BS2).
    pose proof (GZ_RHEAP_POS st1 (LB ++ LBL1) m1 kS RH1h IkS) as POS.
    destruct REST as (_ & _ & _ & RBUFS & _).
    assert (BT : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff; apply Z.eqb_neq; clear - SZP; lia).
    destruct (RBUFS BT) as (_ & BOUT). rewrite EOUT in BOUT. unfold buf_ok in BOUT.
    destruct BOUT as ((ko & Lko & Ako & Sko) & (LV0 & LV1) & LV2 & j1 & j2 & BC). subst oa.
    assert (IBO : In bo (gz_blks g1)).
    { pose proof (in_owned_out g1 bo oo EOUT) as Io. unfold gz_owned in Io.
      destruct (gz_blks g1) as [|x0 l0]; [destruct Io| right; exact Io]. }
    destruct (proj1 (proj2 HEAP1) bo IBO) as (ko' & Lko' & Iko). rewrite Lko in Lko'. injection Lko' as <-.
    destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 ko RH1h Iko) as (KB0 & KB1 & KB2).
    pose proof (GZ_RHEAP_POS st1 (LB ++ LBL1) m1 ko RH1h Iko) as KPOS.
     
    match type of BC with rw_cells _ _ _ (?c1 :: ?rest) => change (c1 :: rest) with ([c1] ++ rest) in BC end.
    destruct (proj1 (rw_cells_app PS m1 _ _ _) BC) as [BC1 BC2].
    pose proof (K_CB2x PS m1 _ _ _ _ _ BC2) as BC3.
    pose proof (proj2 (rw_cells_app PS m1 (blk_addr ko) _ _) (conj BC1 BC3)) as BC4. cbn [app] in BC4.
    pose proof (K_CB2x PS m1 _ _ _ _ _ BC4) as BC5.
    match type of BC5 with rw_cells _ _ _ [CB ?k ?bs] =>
      replace k with (Z.to_nat (2 * gz_size g1)) in BC5 by (clear - LV0 LV1 LV2 LOUT; lia) end.
     
    unfold gz_cells, c4, c8, pick, gz_rd in CELLS.
    rewrite RMODE, Z.eqb_refl in CELLS. cbn [negb] in CELLS. cbv beta iota in CELLS.
    split_groups CELLS GF_GROUPS.
     
    destruct (gf_blk_apart st1 (LB ++ LBL1) m1 kS RH1h IkS ltac:(clear - SkS; lia)) as [AS1 AE1].
    destruct (gf_blk_apart st1 (LB ++ LBL1) m1 ko RH1h Iko ltac:(clear - Sko LOUT SZP; lia)) as [AS2 AE2].
    rewrite <- HTP in AE1, AE2.
    pose proof (APART bo ko (in_owned_out g1 bo oo EOUT) Lko) as APO.
    assert (TLS : errno_addr tp + 4 <= lo).
    { pose proof TLSB0 as TB. unfold GzCallP.GZ_TLS_BELOW in TB. rewrite <- HTP in TB.
      change (errno_addr tp) with (bv_unsigned tp + -164). clear - TB HATOP. lia. }
    do 3 eexists. eexists. do 3 eexists.
    split; [exact EOUT|]. split; [exact Lko|]. split; [exact Iko|]. split; [exact LOUT|].
    split; [clear - Sko LOUT; lia|]. split; [clear - SZP RSIZE; lia|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [exact BC5|]. split; [exact SC1|]. split; [exact ER1|]. split; [exact ST1|]. split; [exact MI1|].
    split; [clear - POS AkS SkS BS2 HATOP; lia|].
    split; [clear - LOD1 F_SP; lia|].
    split; [clear - KPOS KB2 Sko LOUT HATOP; lia|].
    split; [exact (conj TPS1 TLS)|].
    split; [exact SAP1|]. split; [exact ESY1|].
    split; [clear - AS2 Sko LOUT; lia|]. split; [clear - AE2 Sko LOUT; lia|].
    split; [clear - APO Sko LOUT; lia|]. split; [clear - AE1 AkS SkS; lia|].
    split; [clear - AS1 AkS SkS; lia| exact RNG].
  Qed.

  

  Lemma gf_step_x : forall (spk tp : word) (LB LBL : list block) (lo B p : Z) (m0 : mem) (d : DS) (g : gzst)
      (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (g2 : gzst) (kept : list N) (Xc : Z -> Prop),
    accP spk tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m1 LBL1 fc1 g1 ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
    cpost spk tp LB LBL1 Xc lo m1 st2 d2 m2 LBL2 fc2 B ->
    (forall a, Xc a -> GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ GzReadP.no_buf a) ->
    GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL2 ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d2) LBL2) g2 (LB ++ LBL2) ->
    GzReadPW2.blk_mkeep g1 g2 (bmapS (DState.d_blocks d1) LBL1) (bmapS (DState.d_blocks d2) LBL2) ->
    (forall a, GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a ->
               GzCallP.gz_in_blks (LB ++ LBL1) a /\ a < bv_unsigned spk) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e \/ DState.d_alloc_n d1 <= Z.of_N x) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e \/ In x (gz_blks g1)) ->
    Permutation (gz_blks g2) kept ->
    (forall b, In b kept -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
    gz_self g2 = gz_self g1 ->
    DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
    DState.d_alloc_n d1 <= DState.d_alloc_n d2 ->
    accP spk tp LB LBL lo B p GzReadP.no_buf m0 d g st2 d2 m2 LBL2 fc2 g2.
  Proof using BKEEP GZ_RCLIENT_HEAP GZ_RHEAP_DISJ GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RPRES_TRANS GZ_RPRES_WEAKEN LOOKUP
              NAMED NODUP UNKEPT.
    intros spk tp LB LBL lo B p m0 d g st1 d1 m1 LBL1 fc1 g1 st2 d2 m2 LBL2 fc2 g2 kept Xc
      ACC HEAP0 IDS0 CP2 HXc LK2 HEAP2 MK2 FPB FR DR PK GR SELF S2 C2 A2.
    pose proof ACC as (CP1 & LK1 & MK1 & FP1 & R0 & S1 & C1 & A1).
    destruct CP1 as (DP1 & XP1 & ND1 & IDS1).
    destruct DP1 as (_ & _ & _ & RH1 & R1 & _).
    pose proof CP2 as (DP2 & XP2 & ND2 & IDS2).
    destruct DP2 as (_ & _ & _ & RH2 & R2 & _ & _ & _ & _ & DROP2).
     
    assert (OLD0 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> Z.of_N x < DState.d_alloc_n d1).
    { intros x e Lx. pose proof (GzLiftSeqP.gzl_lookup_in x _ e Lx) as Ix.
      pose proof (proj1 (Forall_forall _ _) (proj1 IDS0) (x, e) Ix) as Hx. cbn [fst] in Hx. clear - Hx A1. lia. }
    assert (OLD1 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e -> Z.of_N x < DState.d_alloc_n d1).
    { intros x e Lx. pose proof (GzLiftSeqP.gzl_lookup_in x _ e Lx) as Ix.
      pose proof (proj1 (Forall_forall _ _) (proj1 IDS1) (x, e) Ix) as Hx. cbn [fst] in Hx. exact Hx. }
     
    assert (FRESH : forall b, In b (gz_blks g2) -> ~ In b (gz_blks g1) -> DState.d_alloc_n d1 <= Z.of_N b).
    { intros b Ib Nb. destruct (GR b (Permutation_in b PK Ib)) as [I1|GE]; [exact (False_ind _ (Nb I1))| exact GE]. }
     
    assert (ISELF2 : In (gz_self g2) (gz_blks g2)) by (unfold gz_blks; left; reflexivity).
    assert (DROPPED : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
              ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e \/ (In x (gz_blks g1) /\ x <> gz_self g1)).
    { intros x e Lx. destruct (DR x e Lx) as [KP|Ix]; [left; exact KP|].
      destruct (N.eq_dec x (gz_self g1)) as [EX|NX]; [| right; exact (conj Ix NX)].
      left. subst x. rewrite <- SELF in Lx |- *.
      destruct (proj1 (proj2 HEAP2) _ ISELF2) as (k2 & Lk2 & _).
      pose proof (LOOKUP _ _ _ _ R2 Lk2) as E2.
      destruct (FR _ _ E2) as [E1|GE].
      - rewrite Lx in E1. rewrite E1. exact E2.
      - exfalso. pose proof (OLD1 _ _ Lx) as LT. clear - GE LT. lia. }
    apply (GzLoopAccP.acc_step PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP
             spk tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d1 m1 LBL1 fc1 g1
             Xc
             st2 d2 m2 LBL2 fc2 g2 ACC CP2 HXc LK2).
    - intros x e L0x L2x. destruct (FR x e L2x) as [L1x|GE]; [exact L1x|].
      exfalso. pose proof (OLD0 x e L0x) as LT. clear - GE LT. lia.
    - exact MK2.
    - intros b0 I0 I2. destruct (GR b0 (Permutation_in b0 PK I2)) as [I1|GE]; [exact I1|].
      exfalso. destruct (proj1 (proj2 HEAP0) b0 I0) as (k0 & Lk0 & _).
      pose proof (OLD0 _ _ (LOOKUP _ _ _ _ R0 Lk0)) as LT. clear - GE LT. lia.
    - apply (GzLoopAccP.acc_fpm RHEAP bmapS NODUP GZ_RHEAP_DISJ LB LBL1 LBL2 p GzReadP.no_buf
               Xc
               d1 d2 g1 g2 st2 m2 RH2 SELF MK2 (proj1 (proj2 HEAP2)) DROP2 HXc (fun a H _ => H)).
      exact (GzLoopNewP.acc_new RHEAP lbl_relS bmapS UNKEPT NAMED LOOKUP st2 LB LBL1 LBL2 m2 d1 d2 g1 g2 RH2 R1 R2
               ND1 ND2 IDS1 FRESH DROPPED).
    - exact FPB.
    - intros a H _. exact H.
    - exact S2.
    - exact C2.
    - exact A2.
  Qed.

   
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS PS SB RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS PS SB RHEAP rauxv_okS RATPS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS SB sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : GzCallP.GZ_TSYS_BELOW SB RATPS.
  Hypothesis TSR : TrampSysStmt.tramp_sys_read_stmt PS SB AddrPS.f_tramp_sys_read.

   
  Lemma gfc_cells_eq : forall (ma mb : mem) (A : Z) (cs : list cell), rw_cells PS ma A cs -> Frame.wmono PS ma mb ->
    (forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> mb x = ma x) -> rw_cells PS mb A cs.
  Proof using Type.
    intros ma mb A cs H WMab EQ.
    apply (DrvAgree.rw_cells_magree PS (fun a => A <= a < A + Z.of_nat (cells_size cs)) ma mb A cs);
      [| exact H| intros a Ha; exact Ha].
    intros a Ha Hp. split; [apply EQ; rewrite wa_unsigned by lia; exact Hp| apply WMab].
  Qed.

  Section GfArmCopy.
    Variables (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B p : Z) (g : gzst) (m0 : mem)
      (fr0 : cell) (n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32).
    Hypothesis CTX : gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m0 fr0.
    Hypothesis HDF : 96 <= DF.
    Hypothesis INV : gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 (S n) g1 d1 st1 m1 LBL1 fc1.
    Hypothesis HG : gz_how g1 = COPY.
    #[local] Abbreviation spk := (bv_unsigned sp - 48).
    #[local] Abbreviation ea := (errno_addr tp).
    #[local] Abbreviation L1 := (bmapS (DState.d_blocks d1) LBL1).
    #[local] Abbreviation g0x := (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1).
    #[local] Abbreviation PT := (TrampSysStmt.PLAN_TAB SB).
    #[local] Abbreviation SE := (TrampSysStmt.SYS_END SB).

     
    

    Lemma gfc_mid : forall (bo : N) (oo : list Z) (ko : block) (D0 : list byte) (mh mX : mem) (bytes : list Z)
        (s' : SysState.sysS) (e' : Z) (g1' : gzst),
      gz_out g1 = Some (bo, oo) -> L1 bo = Some ko -> In ko (LB ++ LBL1) -> 2 * gz_size g1 <= blk_size ko ->
      0 < gz_size g1 <= 65536 ->
      0 < p /\ p + 248 <= lo -> lo <= spk - 48 /\ spk < 2 ^ 63 ->
      (blk_addr ko + 2 * gz_size g1 <= p \/ p + 248 <= blk_addr ko) ->
      (ea + 4 <= p \/ p + 248 <= ea) -> (p + 248 <= PT \/ SE <= p) ->
      Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 76, p + 80); (ea, ea + 4)] m1 mh -> Frame.wmono PS m1 mh ->
      rw_cells PS mh (p + 8) [C8 (Z_to_bv 64 (blk_addr ko))] -> rw_cells PS mh (p + 76) [C4 (Z_to_bv 64 0)] ->
      rw_cells PS mh (p + 88) [C4 (Z_to_bv 64 (gz_eof g1))] ->
      (g1' = gz_set_again 0 g0x \/ g1' = gz_set_again 1 (gz_set_again 0 g0x) \/ g1' = gz_set_eof 1 (gz_set_again 0 g0x)) ->
      Frame.munch [(spk - 48, spk); (PT, SE); (blk_addr ko, blk_addr ko + 2 * gz_size g1); (ea, ea + 4); (p, p + 4);
                   (p + 76, p + 80); (p + 88, p + 92)] mh mX ->
      Frame.wmono PS mh mX -> stk PS mX lo spk -> TrampSysStmt.sys_cells PS SB mX s' ->
      rw_cells PS mX ea [C4 (Z_to_bv 64 e')] ->
      rw_cells PS mX (blk_addr ko) [CB (length bytes) (zbytes bytes)] ->
      rw_cells PS mX (blk_addr ko + Z.of_nat (length bytes))
        [CB (Z.to_nat (2 * gz_size g1 - Z.of_nat (length bytes))) (skipn (length bytes) D0)] ->
      mem_inv PS mX -> rw_cells PS mX p [C4 (Z_to_bv 64 (Z.of_nat (length bytes)))] ->
      rw_cells PS mX (p + 76) [C4 (Z_to_bv 64 (gz_again g1'))] ->
      rw_cells PS mX (p + 88) [C4 (Z_to_bv 64 (gz_eof g1'))] ->
      Z.of_nat (length bytes) <= 2 * gz_size g1 -> Forall (fun b => 0 <= b < 256) bytes ->
      let g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1') in
      let d2 := ZliftSKitP.zexit
                  (ZHooksS.mkGS (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) s' e' []) d1 in
      cpost (Z_to_bv 64 spk) tp LB LBL1 (fun a => GzStateP.gzfp L1 p g1 a \/ GzReadP.no_buf a) lo m1 st1 d2 mX LBL1 fc1 B
      /\ accP (Z_to_bv 64 spk) tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d2 mX LBL1 fc1 g2
      /\ rw_cells PS mX spk [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
      /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks d2) LBL1) g2 (LB ++ LBL1)
      /\ GzReadP.rep PS gz_defrep gz_infrep mX L1 p g2
      /\ DState.d_blocks d2 = DState.d_blocks d1 /\ gz_blks g2 = gz_blks g1.
    Proof using All.
      intros bo oo ko D0 mh mX bytes s' e' g1' EOUT Lko Iko SKO HSZ HP HSP HPO HPE HPS MUH WMH C8h C76h C88h G1F MUX WMX
        STKX SCX ERX ACCX FREEX MIX CNTX C76X C88X LBY BYX.
      pose proof CTX as (PRE & HDL & HDD & F_SP & MUN & WM & FR0 & CPK & HEAP0 & HX0 & HXT0 & P0 & P64).
      pose proof INV as (ACC & REP1 & HEAP1 & HPRE1 & DPRE1 & FJ & FM & FRW & MI1 & TK).
      pose proof HPRE1 as ((RH & HV0) & WQ & UI & MOK & RDWB & CP0 & LOWU & SUMB & SZ0).
      pose proof PRE as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & ST & HLOD & MI & HSAP & HTPS) & HERRP & HSCH & HATOP
                          & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
      pose proof ACC as (CP1 & ACCR). pose proof CP1 as ((_ & _ & _ & RH1h & _) & _ & ND1 & IDS1).
      pose proof RH as (RMODE & RHOW & RBUF & RHV & RNX & RAI & RAIQ & RSK & RAG & REOF & RPAST & RGZ & RSZ & RWANT & RSIZE
                        & _).
      assert (HDF48 : 48 <= DF) by (clear - HDF; lia).
      assert (USP : bv_unsigned (Z_to_bv 64 spk) = spk) by (clear - F_SP; rewrite unsigned_lit by lia; reflexivity).
      pose proof (GzReadRunPf.phi_range g) as PG. pose proof (GzReadRunPf.phi_range g1) as PG1.
      assert (CPR : cpre 48 1 m1 st1 d1 LB LBL1 ra (Z_to_bv 64 spk) tp fc1 lo B).
      { apply (gf_cpre_next (DF - 48) TF 48 1 m0 st d LB LBL ra ra _ tp fc lo B p g st1 d1 m1 LBL1 fc1 g1 CPK ACC HX0
                 HXT0); [clear - HDF; lia| exact HRA| clear - TK PG PG1 HAT TF8; lia]. }
      pose proof CPR as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAN1 & HAT1 & _ & _)).
      assert (AL : 0 <= DState.d_alloc_n d1 /\ DState.d_alloc_n d1 + 1 < 2 ^ 31) by (clear - HAN1 HAT1; lia).
      cbv zeta.
      set (g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1')).
      set (gh2 := ZHooksS.mkGS (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) s' e' []) in *.
      set (d2 := ZliftSKitP.zexit gh2 d1).
      pose proof (ZliftSKitP.zexit_fields gh2 d1) as ZF. fold d2 in ZF.
      destruct ZF as (ZS & ZE & ZA & ZB & ZSC & ZC & _ & _).
      assert (FLD : gz_out g1' = gz_out g1 /\ gz_blks g1' = gz_blks g1)
        by (destruct G1F as [->|[->| ->]]; split; reflexivity).
      destruct FLD as (EO' & BK').
      assert (BLK2 : gz_blks g2 = gz_blks g1).
      { unfold g2. rewrite (GzFetchCopyModelP.cm_blks g1' bo oo _ _ (eq_trans EO' EOUT)). exact BK'. }
      pose proof (gf_fpb st1 LB LBL1 m1 d1 p g1 spk lo RH1h REP1 HEAP1 HATOP ltac:(clear - HSP; lia)) as FPB1.
      assert (IBO : In bo (gz_blks g1)).
      { pose proof (in_owned_out g1 bo oo EOUT) as Io. unfold gz_owned in Io.
        destruct (gz_blks g1) as [|x0 l0]; [destruct Io| right; exact Io]. }
      assert (NE : bo <> gz_self g1).
      { pose proof (proj1 HEAP1) as ND. pose proof (in_owned_out g1 bo oo EOUT) as Io.
        intros E.
        apply (GzFetchCopyRepP.cr_nodup_ne [gz_self g1] (gz_owned g1) (gz_self g1) bo ND (or_introl eq_refl) Io).
        symmetry. exact E. }
      assert (SELF2 : gz_self g2 = gz_self g1) by (unfold g2; destruct G1F as [->|[->| ->]]; reflexivity).
      pose (kept := gz_blks g1).
      assert (PK : Permutation (gz_blks g2) kept) by (unfold kept; rewrite BLK2; apply Permutation_refl).
      assert (GR : forall b, In b kept -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b)
        by (intros b Hb; left; exact Hb).
      set (oa := blk_addr ko) in *.
      pose proof (Frame.wmono_trans PS m1 mh mX WMH WMX) as WMT.
      set (WW := [(p, p + 4); (p + 8, p + 16); (p + 76, p + 80); (ea, ea + 4); (spk - 48, spk); (PT, SE);
                  (oa, oa + 2 * gz_size g1); (p + 88, p + 92)]).
      assert (MUW : Frame.munch WW m1 mX).
      { intros x Hx. unfold WW in Hx. cbn [Frame.outside] in Hx.
        destruct Hx as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _).
        transitivity (mh x).
        - apply MUX. cbn [Frame.outside].
          repeat split; first [exact O5 | exact O6 | exact O7 | exact O4 | exact O1 | exact O3 | exact O8].
        - apply MUH. cbn [Frame.outside]. repeat split; first [exact O1 | exact O2 | exact O3 | exact O4]. }
      assert (MEQ : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> ~ (oa <= bv_unsigned x < oa + 2 * gz_size g1)
                      -> ~ (spk - 48 <= bv_unsigned x < spk) -> ~ (PT <= bv_unsigned x < SE)
                      -> ~ (ea <= bv_unsigned x < ea + 4) -> mX x = m1 x).
      { intros x N1 N2 N3 N4 N5. apply MUW. unfold WW. cbn [Frame.outside].
        repeat split; first [exact N2 | exact N3 | exact N4 | exact N5 | clear - N1; lia]. }
       
      assert (CPR' : cpre 48 1 m1 st1 d1 LB LBL1 ra (Z_to_bv 64 spk) (Z_to_bv 64 RATPS) fc1 lo B)
        by (rewrite <- HTP; exact CPR).
      assert (CP2 : cpost (Z_to_bv 64 spk) tp LB LBL1 (fun a => GzStateP.gzfp L1 p g1 a \/ GzReadP.no_buf a) lo m1 st1
                      d2 mX LBL1 fc1 B).
      { rewrite HTP.
        apply (GzLoadWalkKitP.pf_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_BELOW
                 GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X
                 GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW 48 1 m1 mX st1 d1 LB LBL1 ra (Z_to_bv 64 spk) fc1 lo B
                 gh2 _ ltac:(lia) CPR').
        - intros a [Ha|[]]. exact (proj1 (FPB1 a Ha)).
        - intros x NS NX NT. rewrite USP in NS. rewrite <- HTP in NT. apply MEQ.
          + intros H. apply NX. left. left. exact H.
          + intros H. apply NX. left. right. exists bo, ko. split; [exact IBO|]. split; [exact NE|]. split; [exact Lko|].
            fold oa. clear - H SKO. lia.
          + clear - NS HSP. lia.
          + intros H. apply NT. left. exact H.
          + intros H. apply NT. right. exact H.
        - exact WMT.
        - exact MIX.
        - rewrite USP. exact STKX.
        - exact SCX.
        - rewrite <- HTP. exact ERX.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (LK2 : GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL1).
      { intros x e k _ _ Hk. eapply BMAP_IN. exact Hk. }
      assert (HEAP2 : GzStateP.gz_in_heap (bmapS (DState.d_blocks d2) LBL1) g2 (LB ++ LBL1)).
      { unfold GzStateP.gz_in_heap. rewrite ZB, BLK2. exact HEAP1. }
      assert (MK2 : GzReadPW2.blk_mkeep g1 g2 L1 (bmapS (DState.d_blocks d2) LBL1)).
      { intros b0 _ _. rewrite ZB. reflexivity. }
      assert (ACC2 : accP (Z_to_bv 64 spk) tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d2 mX LBL1 fc1 g2).
      { apply (gf_step (Z_to_bv 64 spk) tp LB LBL lo B p m0 d g st1 d1 m1 LBL1 fc1 g1 st1 d2 mX LBL1 fc1 g2 kept ACC HEAP0
                 HIDS CP2 LK2 HEAP2 MK2);
          [rewrite USP; exact FPB1| | | exact PK| exact GR| exact SELF2| exact ZSC| exact ZC| ].
        - intros x e Hx. left. rewrite <- ZB. exact Hx.
        - intros x e Hx. left. rewrite ZB. exact Hx.
        - rewrite ZA. apply Z.le_refl. }
      assert (FRW2 : rw_cells PS mX spk [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { refine (GzErrNullP.keep_frame _ _ _ _ _ _ _ GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL1 _ tp _ lo m1 st1 d2 mX LBL1
                  fc1 B spk _ CP2 USP _ FRW).
        intros a Ha. cbn [cells_size csize] in Ha. rewrite FR0 in Ha.
        split.
        - intros [Hf|[]]. destruct (FPB1 a Hf) as [_ LT]. clear - LT Ha. lia.
        - apply (GzErrNullP.frame_not_xsys48 _ _ _ _ _ _ _ GZ_SCHED_BELOW DF TF m st d LB LBL ra sp tp fc lo B HDF48 PRE).
          clear - Ha. lia. }
       
      assert (HD1 : GzStateP.gz_has_def g1 = false).
      { destruct (RSZ (proj1 HSZ)) as (z & sti & ES). unfold GzStateP.gz_has_def. rewrite ES. reflexivity. }
      assert (PB : 0 <= gz_pos g1 + Z.of_nat (length bytes)
                   /\ gz_pos g1 + gz_skip g1 + Z.of_nat (length bytes) <= GzBoundS.GZ_OFF_MAX).
      { cbv [GzBoundS.gz_lowU GzBoundS.gz_sum GzBoundS.GZ_BND GzBoundS.GZ_STEP] in LOWU, SUMB.
        unfold GzBoundS.GZ_OFF_MAX. clear - LOWU SUMB HV0 LBY HSZ. lia. }
      assert (REP2 : GzReadP.rep PS gz_defrep gz_infrep mX L1 p g2).
      { apply (GzFetchCopyRepP.gf_copy_rep RHEAP gz_defrep gz_infrep FDH FIH GZ_RHEAP_BELOW GZ_RHEAP_DISJ st1 (LB ++ LBL1)
                 m1 mX L1 p g1 g1' bo oo oa bytes WW RH1h HEAP1 REP1 HD1 EOUT (ex_intro _ ko (conj Lko eq_refl)) RH G1F
                 LBY BYX PB MUW WMT).
        - intros a NO HA.
          assert (NO' : ~ (~ (p <= a < p + 4) /\ ~ (p + 8 <= a < p + 16) /\ ~ (p + 76 <= a < p + 80)
                           /\ ~ (ea <= a < ea + 4) /\ ~ (spk - 48 <= a < spk) /\ ~ (PT <= a < SE)
                           /\ ~ (oa <= a < oa + 2 * gz_size g1) /\ ~ (p + 88 <= a < p + 92) /\ True)) by exact NO.
          clear NO. rename NO' into NO.
          destruct HA as [HH|(b & k & Ib & Lk & Rk)].
          + clear - NO HH HP HSP HPE HPS. lia.
          + destruct (proj1 (proj2 HEAP1) b (or_intror Ib)) as (k' & Lk' & Ik). rewrite Lk in Lk'. injection Lk' as <-.
            destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1h Ik) as (KB0 & KB1 & KB2).
            destruct (gf_blk_apart st1 (LB ++ LBL1) m1 k RH1h Ik ltac:(clear - Rk; lia)) as [AS AE].
            rewrite <- HTP in AE.
            clear - NO Rk KB2 HATOP HSP AS AE. lia.
        - exact CNTX.
        - apply (gfc_cells_eq mh mX (p + 8) _ C8h WMX). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
          apply MUX. cbn [Frame.outside].
          repeat split; clear - Hx HP HSP HPO HPE HPS; lia.
        - exact C76X.
        - exact C88X.
        - exact ACCX.
        - eexists. exact FREEX. }
      exact (conj CP2 (conj ACC2 (conj FRW2 (conj HEAP2 (conj REP2 (conj ZB BLK2)))))).
    Qed.

    Lemma gfc_exit : forall (f : nat) (bo : N) (oo : list Z) (ko : block) (D0 : list byte) (mh : mem) (F : bvmap 5 word)
        (bytes : list Z) (s' : SysState.sysS) (e' : Z) (agv efv : option Z) (g1' : gzst) (msX : machine_state),
      gz_out g1 = Some (bo, oo) -> L1 bo = Some ko -> In ko (LB ++ LBL1) -> 2 * gz_size g1 <= blk_size ko ->
      0 < gz_size g1 <= 65536 ->
      0 < p /\ p + 248 <= lo -> lo <= spk - 48 /\ spk < 2 ^ 63 ->
      (blk_addr ko + 2 * gz_size g1 <= p \/ p + 248 <= blk_addr ko) ->
      (ea + 4 <= p \/ p + 248 <= ea) -> (p + 248 <= PT \/ SE <= p) ->
      Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 76, p + 80); (ea, ea + 4)] m1 mh -> Frame.wmono PS m1 mh ->
      rw_cells PS mh (p + 8) [C8 (Z_to_bv 64 (blk_addr ko))] -> rw_cells PS mh (p + 76) [C4 (Z_to_bv 64 0)] ->
      rw_cells PS mh (p + 88) [C4 (Z_to_bv 64 (gz_eof g1))] ->
      (g1' = gz_set_again 0 g0x \/ g1' = gz_set_again 1 (gz_set_again 0 g0x) \/ g1' = gz_set_eof 1 (gz_set_again 0 g0x)) ->
      match agv with Some v => v = gz_again g1' | None => gz_again g1' = 0 end ->
      match efv with Some v => v = gz_eof g1' | None => gz_eof g1' = gz_eof g1 end ->
      GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g0x (2 * gz_size g1)
          (ZHooksS.gs0 d1)
        = Prog.MRet ((0, bytes, g1'),
                     ZHooksS.mkGS (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) s' e' []) ->
      GzFetchCopyLoopP.gf_copy_X p lo spk gp tp (blk_addr ko) (2 * gz_size g1) ea s4 s5 s6 s7 s8 s9 s10 s11 F fc1 mh D0
        agv efv 0 bytes s' e' msX ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1
        (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g) msX.
    Proof using All.
      intros f bo oo ko D0 mh F bytes s' e' agv efv g1' msX EOUT Lko Iko SKO HSZ HP HSP HPO HPE HPS MUH WMH C8h C76h
        C88h G1F AGV EFV ELM HX.
      pose proof CTX as (PRE & HDL & HDD & F_SP & MUN & WM & FR0 & CPK & HEAP0 & HX0 & HXT0 & P0 & P64).
      pose proof INV as (ACC & REP1 & HEAP1 & HPRE1 & DPRE1 & FJ & FM & FRW & MI1 & TK).
      pose proof HPRE1 as ((RH & HV0) & WQ & UI & MOK & RDWB & CP0 & LOWU & SUMB & SZ0).
      pose proof PRE as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & ST & HLOD & MI & HSAP & HTPS) & HERRP & HSCH & HATOP
                          & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
      pose proof ACC as (CP1 & ACCR). pose proof CP1 as ((_ & _ & _ & RH1h & _) & _ & ND1 & IDS1).
      pose proof RH as (RMODE & RHOW & RBUF & RHV & RNX & RAI & RAIQ & RSK & RAG & REOF & RPAST & RGZ & RSZ & RWANT & RSIZE
                        & _).
      assert (HDF48 : 48 <= DF) by (clear - HDF; lia).
      assert (USP : bv_unsigned (Z_to_bv 64 spk) = spk) by (clear - F_SP; rewrite unsigned_lit by lia; reflexivity).
      pose proof (GzReadRunPf.phi_range g) as PG. pose proof (GzReadRunPf.phi_range g1) as PG1.
      assert (CPR : cpre 48 1 m1 st1 d1 LB LBL1 ra (Z_to_bv 64 spk) tp fc1 lo B).
      { apply (gf_cpre_next (DF - 48) TF 48 1 m0 st d LB LBL ra ra _ tp fc lo B p g st1 d1 m1 LBL1 fc1 g1 CPK ACC HX0
                 HXT0); [clear - HDF; lia| exact HRA| clear - TK PG PG1 HAT TF8; lia]. }
      pose proof CPR as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAN1 & HAT1 & _ & _)).
      assert (AL : 0 <= DState.d_alloc_n d1 /\ DState.d_alloc_n d1 + 1 < 2 ^ 31) by (clear - HAN1 HAT1; lia).
      destruct HX as (ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & mX & Ems
                      & (MUX & WMX & STKX & SCX & ERX & ACCX & FREEX) & MIX & CNTX & AGX & EFX & LEX & BYX).
      subst msX.
      set (g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1')).
      set (gh2 := ZHooksS.mkGS (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) s' e' []) in *.
      set (d2 := ZliftSKitP.zexit gh2 d1).
      pose proof (GzFetchCopyModelP.gf_copy_model d1 g1 bo oo 0 bytes g1' gh2 RH WQ UI MOK RDWB DPRE1 (proj1 AL)
                    (proj2 AL) HG (CP0 HG) EOUT ELM) as MF.
      cbv zeta in MF. fold g2 in MF.
      destruct MF as (LDR & LBY & RH2 & WQ2 & UI2 & MOK2 & RDWB2 & CP2' & F2S & SELF2 & kept & PK & GR).
      pose proof (ZliftSKitP.zexit_fields gh2 d1) as ZF. fold d2 in ZF.
      destruct ZF as (ZS & ZE & ZA & ZB & ZSC & ZC & _ & _).
      assert (C76X : rw_cells PS mX (p + 76) [C4 (Z_to_bv 64 (gz_again g1'))]).
      { destruct agv as [v|]; [rewrite <- AGV; exact AGX|].
        rewrite AGV. apply (gfc_cells_eq mh mX (p + 76) _ C76h WMX). intros x Hx.
        cbn [cells_size csize Nat.add] in Hx. apply AGX. clear - Hx. lia. }
      assert (C88X : rw_cells PS mX (p + 88) [C4 (Z_to_bv 64 (gz_eof g1'))]).
      { destruct efv as [v|]; [rewrite <- EFV; exact EFX|].
        rewrite EFV. apply (gfc_cells_eq mh mX (p + 88) _ C88h WMX). intros x Hx.
        cbn [cells_size csize Nat.add] in Hx. apply EFX. clear - Hx. lia. }
      pose proof (gfc_mid bo oo ko D0 mh mX bytes s' e' g1' EOUT Lko Iko SKO HSZ HP HSP HPO HPE HPS MUH WMH C8h C76h C88h
                    G1F MUX WMX STKX SCX ERX ACCX FREEX MIX CNTX C76X C88X LBY BYX) as MID.
      cbv zeta in MID. destruct MID as (CP2 & ACC2 & FRW2 & HEAP2 & REP2 & _ & _).
      assert (HP2x : GzReadPW2.rd_hpostW2 PS gz_defrep gz_infrep snd p (0, g2) mX (bmapS (DState.d_blocks d2) LBL1)).
      { rewrite ZB. exact (conj (conj REP2 RH2) (conj WQ2 (conj UI2 CP2'))). }
       
      assert (RUNM : GzFetchModelP.floop f (S n) g1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1)
                     = Prog.MRet ((0, g2), gh2)).
      { rewrite (floop_copy f n g1 _ bo oo); [| rewrite HG; reflexivity| rewrite HG; reflexivity| exact EOUT].
        unfold ZIface.sbind. rewrite ELM. reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free PS _ ZHooksD.G0 _ d1 (0, g2) gh2 st1 _ _ RUNM)).
      refine (proj1 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (0, g2) d2 st1 _ _) _).
      eapply (gf_exit_ret DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 0 g2 d2 st1 mX
                LBL1 fc1);
        [exact PRE| exact HDF48| exact F_SP| exact MUN| exact WM| exact ACC2| exact MIX| exact FR0| exact FRW2|
         exact HEAP2| exact (F2S d2 ZS ZE)| exact HP2x| exact MOK2| exact RDWB2].
    Qed.
  End GfArmCopy.

  Section GfArmCopy2.
    Variables (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B p : Z) (g : gzst) (m0 : mem)
      (fr0 : cell) (n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32).
    Hypothesis CTX : gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m0 fr0.
    Hypothesis HDF : 96 <= DF.
    Hypothesis INV : gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 (S n) g1 d1 st1 m1 LBL1 fc1.
    Hypothesis HG : gz_how g1 = COPY.
    #[local] Abbreviation spk := (bv_unsigned sp - 48).
    #[local] Abbreviation ea := (errno_addr tp).
    #[local] Abbreviation L1 := (bmapS (DState.d_blocks d1) LBL1).
    #[local] Abbreviation g0x := (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1).
    #[local] Abbreviation sy := (DslZlibS.zt_sys (DState.d_t d1)).
    #[local] Abbreviation len := (2 * gz_size g1).

     
    Lemma gfc_arm_of : forall (f : nat) (F : bvmap 5 word)
        (xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      (forall (bo : N) (oo : list Z) (ko : block) (D0 : list byte) (mh : mem) (r : Z) (acc' : list Z)
              (s' : SysState.sysS) (e' : Z) (msE : machine_state),
         gz_out g1 = Some (bo, oo) -> L1 bo = Some ko ->
         Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 76, p + 80); (ea, ea + 4)] m1 mh -> Frame.wmono PS m1 mh ->
         rw_cells PS mh (p + 8) [C8 (Z_to_bv 64 (blk_addr ko))] -> rw_cells PS mh (p + 76) [C4 (Z_to_bv 64 0)] ->
         rw_cells PS mh (p + 88) [C4 (Z_to_bv 64 (gz_eof g1))] ->
         GzLoadKitP.load_run (S (Z.to_nat len)) (gz_fd g1) len [] sy 0 = (r, acc', s', e') ->
         r < 0 -> (e' <> 11 \/ acc' = []) ->
         GzFetchCopyLoopP.gf_copy_E p lo spk gp tp (blk_addr ko) len ea s4 s5 s6 s7 s8 s9 s10 s11 F fc1 mh D0 r acc' s' e'
           msE ->
         implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1
           (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g) msE) ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1
        (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g)
        (MS (mkR xra (Z_to_bv 64 spk) gp tp t0 t1 t2 (Z_to_bv 64 p) xs1 a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc1 None m1 (seg_rom PS)).
    Proof using All.
      intros f F xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HERR.
      destruct (gf_copy_facts DF d st LB LBL m ra sp tp fc lo B p g m0 fr0 s0 s1 s2 s3 (S n) g1 d1 st1 m1 LBL1 fc1 CTX HDF
                  INV HG)
        as (bo & oo & ko & D0 & hv & nx & ag & EOUT & Lko & Iko & LOO & SKO & HSZ & CH & CNX & CFD & CSZ & COA & CHOW
            & CAG & CEF & CBUF & SC & CER & STK & MI1 & HP & HSP & HOA & HTP2 & HSYF & HESY & HISY & HIE & HPO & HPE
            & HPS & RNG).
      pose proof INV as (_ & _ & _ & _ & (_ & SW & _) & _).
      pose proof RNG as (_ & _ & _ & HFD & _).
      rewrite HG in CHOW.
      assert (HTP3 : 164 <= bv_unsigned tp /\ 0 <= ea /\ ea + 4 <= lo).
      { destruct HTP2 as [T1 T2]. split; [exact T1|]. split; [| exact T2].
        change (errno_addr tp) with (bv_unsigned tp + -164). clear - T1. lia. }
      assert (HLEN : 0 < len < 2 ^ 30) by (clear - HSZ; lia).
      to_evtP.
       
      eapply evt_cut.
      { exact (GzFetchCopyLoopP.gf_copy_head p lo spk gp tp (gz_fd g1) (blk_addr ko) (gz_size g1) ea s4 s5 s6 s7 s8 s9 s10
                 s11 F fc1 m1 D0 sy hv nx ag (Z_to_bv 64 (gz_eof g1))
                 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d1))) eq_refl CH CNX CFD CSZ COA CHOW CAG CEF CER CBUF STK
                 SC MI1 HP HSP HSZ HOA HTP3 HESY HIE HPO HPE HPS xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 s3 t3 t4 t5
                 t6). }
      intros msI (mh & MUH & WMH & C8h & C76h & CFDh & C88h & HI).
       
      pose proof (GzFetchCopyLoopP.gf_copy_turn p lo spk gp tp (gz_fd g1) (blk_addr ko) len ea s4 s5 s6 s7 s8 s9 s10 s11 F
                    fc1 mh D0 TSR eq_refl CFDh HP HSP HLEN HOA HFD HTP3 HSYF HESY HISY HIE HPO HPE HPS) as TURN.
      eapply evt_cut.
      { exact (GzFetchCopyLoopP.gf_copy_loop p lo spk gp tp (gz_fd g1) (blk_addr ko) len ea s4 s5 s6 s7 s8 s9 s10 s11 F
                 fc1 mh D0 (proj1 HLEN) TURN sy 0 msI HI SW). }
      intros msE HE.
      remember (GzLoadKitP.load_run (S (Z.to_nat len)) (gz_fd g1) len [] sy 0) as lr eqn:RUN in HE.
      destruct lr as [[[r acc'] s'] e']. symmetry in RUN.
      cbv beta iota zeta in HE.
      destruct (Z_lt_dec 0 r) as [Hr|Hr].
      {  
        eapply evt_cut.
        { eapply GzFetchCopyLoopP.gf_copy_end_full; [.. | exact HE | exact Hr];
            first [exact HP | exact HSP | exact HLEN | exact HPO | exact HPE | exact HPS]. }
        intros msX HX. apply evt_done.
        apply (gfc_exit DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1
                 m1 LBL1 fc1 CTX HDF INV HG f bo oo ko D0 mh F acc' s' e' None None (gz_set_again 0 g0x) msX EOUT Lko Iko
                 SKO HSZ HP HSP HPO HPE HPS MUH WMH C8h C76h C88h (or_introl eq_refl) eq_refl eq_refl
                 (GzLoadKitP.gz_load_m_run_ok StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 g0x len _ _ _ sy _ []
                    r acc' s' e' RUN Hr)
                 HX). }
      destruct (Z.eq_dec r 0) as [Hr0|Hr0].
      {  
        eapply evt_cut.
        { eapply GzFetchCopyLoopP.gf_copy_end_eof; [.. | exact HE | exact Hr0];
            first [exact HP | exact HSP | exact HPO | exact HPE | exact HPS | exact C88h]. }
        intros msX HX. apply evt_done.
        apply (gfc_exit DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1
                 m1 LBL1 fc1 CTX HDF INV HG f bo oo ko D0 mh F acc' s' e' None (Some 1)
                 (gz_set_eof 1 (gz_set_again 0 g0x)) msX EOUT Lko Iko
                 SKO HSZ HP HSP HPO HPE HPS MUH WMH C8h C76h C88h (or_intror (or_intror eq_refl)) eq_refl eq_refl
                 (GzLoadKitP.gz_load_m_run_eof StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 g0x len _ _ _ sy _ []
                    r acc' s' e' RUN Hr0)
                 HX). }
      assert (Hneg : r < 0) by (clear - Hr Hr0; lia).
      destruct (Z.eq_dec e' 11) as [He|He]; [destruct acc' as [|c0 cT]|].
      - apply evt_done.
        exact (HERR bo oo ko D0 mh r [] s' e' msE EOUT Lko MUH WMH C8h C76h C88h RUN Hneg (or_intror eq_refl) HE).
      -  
        eapply evt_cut.
        { eapply GzFetchCopyLoopP.gf_copy_end_again; [.. | exact HE | exact Hneg | exact He | discriminate];
            first [exact HP | exact HSP | exact HLEN | exact HTP3 | exact HPO | exact HPE | exact HPS | exact C76h]. }
        intros msX HX. apply evt_done.
        apply (gfc_exit DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1
                 m1 LBL1 fc1 CTX HDF INV HG f bo oo ko D0 mh F (c0 :: cT) s' e' (Some 1) None
                 (gz_set_again 1 (gz_set_again 0 g0x)) msX EOUT Lko Iko
                 SKO HSZ HP HSP HPO HPE HPS MUH WMH C8h C76h C88h (or_intror (or_introl eq_refl)) eq_refl eq_refl
                 (GzLoadKitP.gz_load_m_run_again StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 g0x len _ _ _ sy _
                    [] r (c0 :: cT) s' e' RUN Hneg He ltac:(discriminate))
                 HX).
      - apply evt_done.
        exact (HERR bo oo ko D0 mh r acc' s' e' msE EOUT Lko MUH WMH C8h C76h C88h RUN Hneg (or_introl He) HE).
    Qed.
  End GfArmCopy2.

  

  Definition gfc_err_stmt (f : nat) : Prop :=
    forall (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B p : Z) (g : gzst) (m0 : mem)
      (fr0 : cell) (n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32)
      (F : bvmap 5 word) (bo : N) (oo : list Z) (ko : block) (D0 : list byte) (mh : mem) (r : Z) (acc' : list Z)
      (s' : SysState.sysS) (e' : Z) (msE : machine_state),
    gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m0 fr0 -> 96 <= DF ->
    gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 (S n) g1 d1 st1 m1 LBL1 fc1 -> gz_how g1 = COPY ->
    gz_out g1 = Some (bo, oo) -> bmapS (DState.d_blocks d1) LBL1 bo = Some ko ->
    Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 76, p + 80); (errno_addr tp, errno_addr tp + 4)] m1 mh ->
    Frame.wmono PS m1 mh ->
    rw_cells PS mh (p + 8) [C8 (Z_to_bv 64 (blk_addr ko))] -> rw_cells PS mh (p + 76) [C4 (Z_to_bv 64 0)] ->
    rw_cells PS mh (p + 88) [C4 (Z_to_bv 64 (gz_eof g1))] ->
    GzLoadKitP.load_run (S (Z.to_nat (2 * gz_size g1))) (gz_fd g1) (2 * gz_size g1) []
      (DslZlibS.zt_sys (DState.d_t d1)) 0 = (r, acc', s', e') ->
    r < 0 -> (e' <> 11 \/ acc' = []) ->
    GzFetchCopyLoopP.gf_copy_E p lo (bv_unsigned sp - 48) gp tp (blk_addr ko) (2 * gz_size g1) (errno_addr tp)
      s4 s5 s6 s7 s8 s9 s10 s11 F fc1 mh D0 r acc' s' e' msE ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1
      (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g) msE.

   
  Hypothesis DL_READ : 48 <= DL.

   
  Lemma gf_arm_copy_of : forall f : nat, gfc_err_stmt f -> gf_arm_stmt f (fun g1 => gz_how g1 = COPY).
  Proof using All.
    intros f HERR. unfold gf_arm_stmt.
    intros DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1 m1
      LBL1 fc1 xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CTX HDF INV HG IH.
    assert (HDF96 : 96 <= DF) by (destruct CTX as (_ & HDL & _); clear - HDL DL_READ; lia).
    apply (gfc_arm_of DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1
             m1 LBL1 fc1 CTX HDF96 INV HG f F xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6).
    intros bo oo ko D0 mh r acc' s' e' msE EOUT Lko MUH WMH C8h C76h C88h RUN Hneg HC HE.
    exact (HERR DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1 m1
             LBL1 fc1 F bo oo ko D0 mh r acc' s' e' msE CTX HDF96 INV HG EOUT Lko MUH WMH C8h C76h C88h RUN Hneg HC
             HE).
  Qed.

   
  Lemma gz_fetch_stmt_draft3 : TF = GzReadPW2.GZFETCH_TICKS_W ->
    (forall f : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> gfc_err_stmt f) ->
    forall (DF : Z), 48 <= DF -> 48 + DL <= DF -> 48 + DD <= DF ->
    @GzReadPW2C.gz_fetch_stmtPW2 rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep AddrPS.f_gz_fetch DF.
  Proof using All.
    intros ETF ERR DF HDF HDL HDD. apply (gz_fetch_stmt_draft2 ETF); [| exact HDF| exact HDL| exact HDD].
    intros f HF. exact (gf_arm_copy_of f (ERR f HF)).
  Qed.

  

  Lemma gfc_err_split : forall (f n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (bo : N) (oo : list Z) (r : Z)
      (acc : list Z) (s' : SysState.sysS) (e' : Z) (g' : gzst) (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop)
      (ms : machine_state),
    gz_how g1 = COPY -> gz_out g1 = Some (bo, oo) ->
    GzLoadKitP.load_run (S (Z.to_nat (2 * gz_size g1))) (gz_fd g1) (2 * gz_size g1) []
      (DslZlibS.zt_sys (DState.d_t d1)) 0 = (r, acc, s', e') ->
    r < 0 -> (e' <> 11 \/ acc = []) ->
    (e' <> 11 -> g' = gz_set_again 0 (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1)) ->
    (e' = 11 -> g' = gz_set_again 1 (gz_set_again 0 (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1))) ->
    let gS := gz_set_have (Z.of_nat (length acc)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 acc)) g') in
    let d2 := ZliftSKitP.zexit
                (ZHooksS.mkGS (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) s' e' []) d1 in
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk gS ZIface.Z_ERRNO (Some (StrError.strerror_m e')))
                             (fun g3 => ZIface.sret (-1, g3))) d2) st1 Q ms ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1 Q ms.
  Proof using Type.
    intros f n g1 d1 st1 bo oo r acc s' e' g' Q ms HG EOUT RUN Hneg HC GO GA. cbv zeta. intros H.
    set (ghR := ZHooksS.mkGS (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) s' e' []) in *.
    set (msg := Some (StrError.strerror_m e')) in *.
    assert (ELM : GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0)
                    (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1) (2 * gz_size g1) (ZHooksS.gs0 d1)
                  = ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g' ZIface.Z_ERRNO msg)
                      (fun g2 => ZIface.sret (-1, acc, g2)) ghR).
    { unfold ZHooksS.gs0, ghR, msg.
      destruct (Z.eq_dec e' 11) as [EA|NEA].
      - rewrite (GA EA). assert (BN : acc = []) by (destruct HC as [E|E]; [contradiction| exact E]).
        exact (GzLoadKitP.gz_load_m_run_again_err StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0
                 (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1) _ _ _ _ _ _ _ r acc s' e' RUN Hneg EA
                 BN).
      - rewrite (GO NEA).
        exact (GzLoadKitP.gz_load_m_run_err StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0
                 (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1) _ _ _ _ _ _ _ r acc s' e' RUN Hneg
                 NEA). }
    destruct (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g' ZIface.Z_ERRNO msg ghR) as [[gE ghE]|x1 x2|x1|x1]
      eqn:RE.
    2-4:  
      (unfold ZHooksS.zliftS; apply ZcLift.implMD_get_l; cbv beta;
       rewrite (floop_copy f n g1 _ bo oo) by first [exact EOUT | (rewrite HG; reflexivity)];
       unfold ZIface.sbind; rewrite ELM; unfold ZIface.sbind; rewrite RE; cbn [Prog.mbind]; apply implM_unr).
    set (g2f := gz_set_have (Z.of_nat (length acc)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 acc)) gE)).
     
    assert (RUNA : GzFetchModelP.floop f (S n) g1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1)
                   = Prog.MRet ((-1, g2f), ghE)).
    { rewrite (floop_copy f n g1 _ bo oo) by first [exact EOUT | (rewrite HG; reflexivity)].
      unfold ZIface.sbind. rewrite ELM. unfold ZIface.sbind. rewrite RE. reflexivity. }
     
    apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free PS _ ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1
                    (-1, g2f) ghE st1 Q _ RUNA)).
    apply (ZliftSKitP.replayD_zexit raw_malloc raw_free PS (rev (ZHooksS.gs_log ghE)) (-1, g2f) ghR ghE d1 st1 Q _).
    assert (GS1 : ZHooksS.gs0 (ZliftSKitP.zexit ghR d1) = ghR).
    { destruct (ZliftSKitP.zexit_fields ghR d1) as (Z1 & Z2 & Z3 & _ & Z5 & Z6 & _).
      unfold ZHooksS.gs0. rewrite Z1, Z2, Z3, Z5, Z6. reflexivity. }
    set (d2 := ZliftSKitP.zexit ghR d1) in *.
    set (gS := gz_set_have (Z.of_nat (length acc)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 acc)) g')) in *.
    pose (MERR := fun hk : ZHooksS.gzhooks ZHooksS.zgS =>
                    ZIface.sbind (GzErrorS.gz_error_h hk gS ZIface.Z_ERRNO msg) (fun g3 => ZIface.sret (-1, g3))).
    assert (RE' : GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) gS ZIface.Z_ERRNO msg ghR = Prog.MRet (g2f, ghE))
      by exact (GzFetchCopyRepP.gz_error_h_setho (ZHooksS.hooksS ZHooksD.G0) g' _ _ ZIface.Z_ERRNO msg ghR ghE gE RE).
    assert (RUN2 : MERR (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d2) = Prog.MRet ((-1, g2f), ghE)).
    { unfold MERR, ZIface.sbind. rewrite GS1, RE'. reflexivity. }
    apply (proj1 (ZliftSKitP.zliftS_unfold raw_malloc raw_free PS _ ZHooksD.G0 MERR d2 (-1, g2f) ghE st1 Q _ RUN2)).
    exact H.
  Qed.

   
  Lemma gfc_load_run_wf : forall (fuel : nat) (fd len : Z) (acc : list Z) (s : SysState.sysS) (e : Z) (r : Z)
      (acc' : list Z) (s' : SysState.sysS) (e' : Z),
    SysState.sys_wf s -> Z.of_nat (length acc) <= len ->
    GzLoadKitP.load_run fuel fd len acc s e = (r, acc', s', e') -> SysState.sys_wf s'.
  Proof using Type.
    induction fuel as [|k IH]; intros fd len acc s e r acc' s' e' WF HL RUN; cbn [GzLoadKitP.load_run] in RUN.
    - injection RUN as E1 E2 E3 E4. rewrite <- E3. exact WF.
    - pose proof (GzReadFacts.sys_read_ret_len s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false WF)
        as RLN.
      assert (N0 : 0 <= Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX)
        by (unfold GzReadM.GZ_LOAD_MAX; lia).
      pose proof (SysStateBody.sys_read_wf s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false WF N0)
        as WF'.
      destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
        as [[[r1 e1] bs] s1].
      cbn [snd] in WF'. cbv beta iota zeta in RUN, RLN.
      destruct (r1 <=? 0) eqn:R0; [injection RUN as E1 E2 E3 E4; rewrite <- E3; exact WF'|].
      apply Z.leb_gt in R0. specialize (RLN R0).
      destruct (Z.of_nat (length acc) + r1 <? len) eqn:RL; [| injection RUN as E1 E2 E3 E4; rewrite <- E3; exact WF'].
      apply Z.ltb_lt in RL.
      apply (IH fd len (acc ++ bs) s1 e1 r acc' s' e' WF'); [rewrite length_app, Nat2Z.inj_add; lia| exact RUN].
  Qed.

   
  Lemma gfc_load_run_rr : forall (fuel : nat) (fd len : Z) (acc : list Z) (s : SysState.sysS) (e : Z) (r : Z)
      (acc' : list Z) (s' : SysState.sysS) (e' : Z),
    GzLoadKitP.load_run fuel fd len acc s e = (r, acc', s', e') -> GzReadF2Keep.rr s s' fd.
  Proof using Type.
    induction fuel as [|k IH]; intros fd len acc s e r acc' s' e' RUN; cbn [GzLoadKitP.load_run] in RUN.
    - injection RUN as E1 E2 E3 E4. rewrite <- E3. apply GzReadF2Keep.rr_refl.
    - revert RUN.
      destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
        as [[[r1 e1] bs] s1] eqn:SR.
      intros RUN. pose proof (GzReadF2Keep.sys_read_rr _ _ _ _ _ _ _ _ SR) as R1. cbv beta iota zeta in RUN.
      destruct (r1 <=? 0); [injection RUN as E1 E2 E3 E4; rewrite <- E3; exact R1|].
      destruct (Z.of_nat (length acc) + r1 <? len); [| injection RUN as E1 E2 E3 E4; rewrite <- E3; exact R1].
      exact (GzReadF2Keep.rr_trans _ _ _ _ R1 (IH _ _ _ _ _ _ _ _ _ RUN)).
  Qed.

   
  Lemma gfc_err_m_fields : forall (g : gzst) (n : Z) (o : option (N * list Z)) (s : list Z) alloc,
    gz_self (gz_error_m (gz_set_have n (gz_set_out o g)) ZIface.Z_ERRNO (Some s) alloc) = gz_self g
    /\ gz_how (gz_error_m (gz_set_have n (gz_set_out o g)) ZIface.Z_ERRNO (Some s) alloc) = gz_how g
    /\ gz_avail_in (gz_error_m (gz_set_have n (gz_set_out o g)) ZIface.Z_ERRNO (Some s) alloc) = gz_avail_in g
    /\ gz_fd (gz_error_m (gz_set_have n (gz_set_out o g)) ZIface.Z_ERRNO (Some s) alloc) = gz_fd g.
  Proof using Type.
    intros g n o s alloc. unfold gz_error_m. destruct alloc; repeat split; reflexivity.
  Qed.

   
  Hypothesis STRERR_S : @GzStrErrCalleeS.strerror_gz_spec_S_stmt rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S AddrPS.f_strerror.
   
  Hypothesis GZE_D : @GzOpenS.gz_error_spec_s_stmtD rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    (fun _ _ => True) RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GzWriteDS.GZERROR_DEPTH_P.
  Hypothesis RNR : GzMsgRoKitP.RHEAP_NOT_RO PS RHEAP.

  Section GfArmCopyErr.
    Variables (DF : Z) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B p : Z) (g : gzst) (m0 : mem)
      (fr0 : cell) (n : nat) (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32).
    Hypothesis CTX : gf_ctx DF d st LB LBL m ra sp tp fc lo B p g m0 fr0.
    Hypothesis HDF : 96 <= DF.
    Hypothesis INV : gf_inv sp tp LB LBL lo B p m0 d g ra s0 s1 s2 s3 fr0 (S n) g1 d1 st1 m1 LBL1 fc1.
    Hypothesis HG : gz_how g1 = COPY.
     
    Hypothesis HD_ERR : 48 + GzWriteDS.GZERROR_DEPTH_P <= DF.
    #[local] Abbreviation spk := (bv_unsigned sp - 48).
    #[local] Abbreviation ea := (errno_addr tp).
    #[local] Abbreviation L1 := (bmapS (DState.d_blocks d1) LBL1).
    #[local] Abbreviation g0x := (GzReadM.gz_set_xfer (gz_have g1) 0 (gz_pos g1) (gz_skip g1) g1).
    #[local] Abbreviation PT := (TrampSysStmt.PLAN_TAB SB).
    #[local] Abbreviation SE := (TrampSysStmt.SYS_END SB).
    #[local] Abbreviation len := (2 * gz_size g1).

    

    Definition gfc_gz_entry (bo : N) (oo : list Z) (ko : block) (D0 : list byte) (F : bvmap 5 word) (acc : list Z)
        (s' : SysState.sysS) (e' : Z) (ms : machine_state) : Prop :=
      exists (g' : gzst) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 msgp : word) (mS : mem),
        let gS := gz_set_have (Z.of_nat (length acc)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 acc)) g') in
        let d2 := ZliftSKitP.zexit
                    (ZHooksS.mkGS (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) s' e' []) d1 in
        (e' <> 11 -> g' = gz_set_again 0 g0x) /\ (e' = 11 -> g' = gz_set_again 1 (gz_set_again 0 g0x))
        /\ ms = MS (mkR (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) (Z_to_bv 64 spk) gp tp t0 t1 t2 (Z_to_bv 64 p)
                        (Z_to_bv 64 (-1)) (Z_to_bv 64 p) (Z_to_bv 64 (-1)) msgp a3 a4 a5 a6 a7
                        (Z_to_bv 64 (blk_addr ko)) (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 AddrPS.f_gz_error) fc1 None mS (seg_rom PS)
        /\ GzStrErrCalleeS.ro_cstr PS mS (bv_unsigned msgp) (StrError.strerror_m e') /\ - 2 ^ 31 <= e' < 2 ^ 31
        /\ cpre GzWriteDS.GZERROR_DEPTH_P GzOpenS.GZERROR_TICKS mS st1 d2 LB LBL1
             (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) (Z_to_bv 64 spk) tp fc1 lo B
        /\ cpost (Z_to_bv 64 spk) tp LB LBL1 (fun a => GzStateP.gzfp L1 p g1 a \/ GzReadP.no_buf a) lo m1 st1 d2 mS LBL1
             fc1 B
        /\ accP (Z_to_bv 64 spk) tp LB LBL lo B p GzReadP.no_buf m0 d g st1 d2 mS LBL1 fc1 gS
        /\ rw_cells PS mS spk [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
        /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks d2) LBL1) gS (LB ++ LBL1)
        /\ GzReadP.rep PS gz_defrep gz_infrep mS L1 p gS
        /\ DState.d_blocks d2 = DState.d_blocks d1 /\ gz_blks gS = gz_blks g1
        /\ mem_inv PS mS
        /\ rw_cells PS mS p [C4 (Z_to_bv 64 (Z.of_nat (length acc)))]
        /\ rw_cells PS mS (p + 8) [C8 (Z_to_bv 64 (blk_addr ko))]
        /\ rw_cells PS mS (p + 76) [C4 (Z_to_bv 64 (gz_again g'))]
        /\ rw_cells PS mS (p + 88) [C4 (Z_to_bv 64 (gz_eof g'))]
        /\ rw_cells PS mS (blk_addr ko) [CB (length acc) (zbytes acc)]
        /\ rw_cells PS mS (blk_addr ko + Z.of_nat (length acc))
             [CB (Z.to_nat (len - Z.of_nat (length acc))) (skipn (length acc) D0)]
        /\ Z.of_nat (length acc) <= len /\ Forall (fun b => 0 <= b < 256) acc.

    Lemma gfc_err_entry : forall (bo : N) (oo : list Z) (ko : block) (D0 : list byte) (mh : mem) (F : bvmap 5 word)
        (r : Z) (acc : list Z) (s' : SysState.sysS) (e' : Z) (msE : machine_state),
      gz_out g1 = Some (bo, oo) -> L1 bo = Some ko -> In ko (LB ++ LBL1) -> 2 * gz_size g1 <= blk_size ko ->
      0 < gz_size g1 <= 65536 ->
      0 < p /\ p + 248 <= lo -> lo <= spk - 48 /\ spk < 2 ^ 63 ->
      164 <= bv_unsigned tp /\ 0 <= ea /\ ea + 4 <= lo ->
      (blk_addr ko + 2 * gz_size g1 <= p \/ p + 248 <= blk_addr ko) ->
      (ea + 4 <= p \/ p + 248 <= ea) -> (p + 248 <= PT \/ SE <= p) ->
      Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 76, p + 80); (ea, ea + 4)] m1 mh -> Frame.wmono PS m1 mh ->
      rw_cells PS mh (p + 8) [C8 (Z_to_bv 64 (blk_addr ko))] -> rw_cells PS mh (p + 76) [C4 (Z_to_bv 64 0)] ->
      rw_cells PS mh (p + 88) [C4 (Z_to_bv 64 (gz_eof g1))] ->
      r < 0 -> (e' <> 11 \/ acc = []) ->
      GzFetchCopyLoopP.gf_copy_E p lo spk gp tp (blk_addr ko) len ea s4 s5 s6 s7 s8 s9 s10 s11 F fc1 mh D0 r acc s' e'
        msE ->
      evt PS (gfc_gz_entry bo oo ko D0 F acc s' e') msE.
    Proof using All.
      intros bo oo ko D0 mh F r acc s' e' msE EOUT Lko Iko SKO HSZ HP HSP HTP3 HPO HPE HPS MUH WMH C8h C76h C88h Hneg HC
        HE.
      pose proof CTX as (PRE & HDL & HDD & F_SP & MUN & WM & FR0 & CPK & HEAP0 & HX0 & HXT0 & P0 & P64).
      pose proof INV as (ACC & _ & _ & _ & _ & _ & _ & _ & _ & TK).
      pose proof PRE as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAN & HAT & _ & _)).
      pose proof (GzReadRunPf.phi_range g) as PG. pose proof (GzReadRunPf.phi_range g1) as PG1.
       
      assert (HS : exists (agv : option Z) (g' : gzst),
                 (g' = gz_set_again 0 g0x \/ g' = gz_set_again 1 (gz_set_again 0 g0x))
                 /\ (e' <> 11 -> g' = gz_set_again 0 g0x) /\ (e' = 11 -> g' = gz_set_again 1 (gz_set_again 0 g0x))
                 /\ match agv with Some v => v = gz_again g' | None => gz_again g' = 0 end
                 /\ evt PS (GzFetchCopyLoopP.gf_copy_S p lo spk gp tp (blk_addr ko) len ea s4 s5 s6 s7 s8 s9 s10 s11 F fc1
                              mh D0 agv acc s' e') msE).
      { destruct (Z.eq_dec e' 11) as [He|He].
        - exists (Some 1), (gz_set_again 1 (gz_set_again 0 g0x)).
          split; [right; reflexivity|]. split; [intros N; contradiction|]. split; [intros _; reflexivity|].
          split; [reflexivity|].
          destruct HC as [N|A]; [contradiction|].
          eapply GzFetchCopyLoopP.gf_copy_end_s_again; [.. | exact HE | exact Hneg | exact He | exact A];
            first [exact HP | exact HSP | exact HTP3 | exact HPO | exact HPE | exact HPS | exact C76h].
        - exists None, (gz_set_again 0 g0x).
          split; [left; reflexivity|]. split; [intros _; reflexivity|]. split; [intros N; contradiction|].
          split; [reflexivity|].
          eapply GzFetchCopyLoopP.gf_copy_end_s_other; [.. | exact HE | exact Hneg | exact He];
            first [exact HP | exact HSP | exact HTP3 | exact HPO | exact HPE | exact HPS]. }
      destruct HS as (agv & g' & G1F' & GO & GA & AGV & EV).
      eapply evt_cut; [exact EV|]. intros msS HSs.
      destruct HSs as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & mS & EmS & ERNG
                       & (MUX & WMX & STKX & SCX & ERX & ACCX & FREEX) & MIX & CNTX & AGX & EFX & LEX & BYX).
      subst msS.
       
      assert (C8X : rw_cells PS mS (p + 8) [C8 (Z_to_bv 64 (blk_addr ko))]).
      { apply (gfc_cells_eq mh mS (p + 8) _ C8h WMX). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
        apply MUX. unfold GzFetchCopyLoopP.gf_copy_WX. cbn [Frame.outside].
        repeat split; clear - Hx HP HSP HPO HPE HPS; lia. }
      assert (C76X : rw_cells PS mS (p + 76) [C4 (Z_to_bv 64 (gz_again g'))]).
      { destruct agv as [v|]; [rewrite <- AGV; exact AGX|].
        rewrite AGV. apply (gfc_cells_eq mh mS (p + 76) _ C76h WMX). intros x Hx.
        cbn [cells_size csize Nat.add] in Hx. apply AGX. clear - Hx. lia. }
      assert (EFg : gz_eof g' = gz_eof g1) by (destruct G1F' as [->| ->]; reflexivity).
      assert (C88X : rw_cells PS mS (p + 88) [C4 (Z_to_bv 64 (gz_eof g'))]).
      { rewrite EFg. apply (gfc_cells_eq mh mS (p + 88) _ C88h WMX). intros x Hx.
        cbn [cells_size csize Nat.add] in Hx. apply EFX. clear - Hx. lia. }
      assert (G1F : g' = gz_set_again 0 g0x \/ g' = gz_set_again 1 (gz_set_again 0 g0x)
                    \/ g' = gz_set_eof 1 (gz_set_again 0 g0x))
        by (destruct G1F' as [E|E]; [left| right; left]; exact E).
       
      pose proof (gfc_mid DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1
                    m1 LBL1 fc1 CTX HDF INV HG bo oo ko D0 mh mS acc s' e' g' EOUT Lko Iko SKO HSZ HP HSP HPO HPE HPS MUH
                    WMH C8h C76h C88h G1F MUX WMX STKX SCX ERX ACCX FREEX MIX CNTX C76X C88X LEX BYX) as MID.
      cbv zeta in MID.
      set (gS := gz_set_have (Z.of_nat (length acc)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 acc)) g')) in *.
      set (gh2 := ZHooksS.mkGS (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) s' e' []) in *.
      set (d2 := ZliftSKitP.zexit gh2 d1) in *.
      destruct MID as (CP2 & ACC2 & FRW2 & HEAP2 & REP2 & ZB & BLK2).
       
      assert (ZA : DState.d_alloc_n d2 = DState.d_alloc_n d1)
        by exact (proj1 (proj2 (proj2 (ZliftSKitP.zexit_fields gh2 d1)))).
      assert (CPS : cpre 0 0 mS st1 d2 LB LBL1 (Z_to_bv 64 (AddrPS.f_gz_fetch + 368)) (Z_to_bv 64 spk) tp fc1 lo B).
      { apply (gf_cpre_next (DF - 48) TF 0 0 m0 st d LB LBL ra (Z_to_bv 64 (AddrPS.f_gz_fetch + 368)) _ tp fc lo B p g st1
                 d2 mS LBL1 fc1 gS CPK ACC2 HX0 HXT0);
          [clear - HDF; lia| rewrite unsigned_lit by lia; reflexivity| rewrite ZA; clear - TK PG PG1 HAT TF8; lia]. }
       
      assert (CPG : cpre GzWriteDS.GZERROR_DEPTH_P GzOpenS.GZERROR_TICKS mS st1 d2 LB LBL1
                      (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) (Z_to_bv 64 spk) tp fc1 lo B).
      { apply (gf_cpre_next (DF - 48) TF GzWriteDS.GZERROR_DEPTH_P GzOpenS.GZERROR_TICKS m0 st d LB LBL ra
                 (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) _ tp fc lo B p g st1 d2 mS LBL1 fc1 gS CPK ACC2 HX0 HXT0);
          [clear - HD_ERR; lia| rewrite unsigned_lit by lia; reflexivity|
           rewrite ZA; unfold GzOpenS.GZERROR_TICKS; clear - TK PG PG1 HAT TF8; lia]. }
      eapply evt_cut.
      { exact (STRERR_S (Z_to_bv 64 (AddrPS.f_gz_fetch + 368)) (Z_to_bv 64 spk) gp tp t0 t1 t2 (Z_to_bv 64 p)
                 (Z_to_bv 64 ea) (Z_to_bv 64 e') a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (blk_addr ko)) (Z_to_bv 64 len) s4 s5 s6
                 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc1 mS st1 d2 LB LBL1 e' lo B eq_refl ERNG CPS). }
      intros ms3 (a0' & a1' & a2' & Ems3 & CPO & ROC). subst ms3.
      replace (ret_pc (Z_to_bv 64 (AddrPS.f_gz_fetch + 368))) with (Z_to_bv 64 (AddrPS.f_gz_fetch + 368))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      eapply gf_copy_strerr_ret.
      exists g', t0, t1, t2, a3, a4, a5, a6, a7, t3, t4, t5, t6, a0', mS. cbv zeta.
      split; [exact GO|]. split; [exact GA|]. split; [reflexivity|]. split; [exact ROC|]. split; [exact ERNG|].
      split; [exact CPG|]. split; [exact CP2|]. split; [exact ACC2|]. split; [exact FRW2|]. split; [exact HEAP2|]. split; [exact REP2|].
      split; [exact ZB|]. split; [exact BLK2|]. split; [exact MIX|]. split; [exact CNTX|]. split; [exact C8X|].
      split; [exact C76X|]. split; [exact C88X|]. split; [exact ACCX|]. split; [exact FREEX|].
      exact (conj LEX BYX).
    Qed.

     

    Lemma gfc_err_end : forall (f : nat) (bo : N) (oo : list Z) (ko : block) (D0 : list byte) (F : bvmap 5 word) (r : Z)
        (acc : list Z) (s' : SysState.sysS) (e' : Z) (msY : machine_state),
      gz_out g1 = Some (bo, oo) -> 0 < p /\ p + 248 <= lo -> lo <= spk - 48 /\ spk < 2 ^ 63 ->
      GzLoadKitP.load_run (S (Z.to_nat len)) (gz_fd g1) len [] (DslZlibS.zt_sys (DState.d_t d1)) 0 = (r, acc, s', e') ->
      r < 0 -> (e' <> 11 \/ acc = []) ->
      gfc_gz_entry bo oo ko D0 F acc s' e' msY ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzFetchModelP.floop f (S n) g1) d1) st1
        (gf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL m lo B p g) msY.
    Proof using All.
      intros f bo oo ko D0 F r acc s' e' msY EOUT HP HSP RUN Hneg HC HY.
      destruct HY as (g' & t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & msgp & mS & HY).
      cbv zeta in HY.
      destruct HY as (GO & GA & Ems & ROC & ERNG & CPG & CP2 & ACC2 & FRW2 & HEAP2 & REP2 & ZB & BLK2 & MIS & CNTS & C8S
                      & C76S & C88S & ACCS & FREES & LES & BYS).
      subst msY.
      pose proof CTX as (PRE & HDL & HDD & F_SP & MUN & WM & FR0 & CPK & HEAP0 & HX0 & HXT0 & P0 & P64).
      pose proof INV as (ACC & REP1 & HEAP1 & HPRE1 & DPRE1 & FJ & FM & FRW & MI1 & TK).
      pose proof HPRE1 as ((RH & HV0) & WQ & UI & MOK & RDWB & CP0 & LOWU & SUMB & SZ0).
      pose proof PRE as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & ST & HLOD & MI & HSAP & HTPS) & HERRP & HSCH & HATOP
                          & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
      pose proof DPRE1 as (F21 & SW & ERN).
      assert (HDF48 : 48 <= DF) by (clear - HDF; lia).
      assert (USP : bv_unsigned (Z_to_bv 64 spk) = spk) by (clear - F_SP; rewrite unsigned_lit by lia; reflexivity).
       
      apply (gfc_err_split f n g1 d1 st1 bo oo r acc s' e' g' _ _ HG EOUT RUN Hneg HC GO GA). cbv zeta.
      set (gS := gz_set_have (Z.of_nat (length acc)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 acc)) g')) in *.
      set (gh2 := ZHooksS.mkGS (DState.d_alloc_n d1) (DState.d_sched32 d1) (DState.d_cfg d1) s' e' []) in *.
      assert (WF2 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t (ZliftSKitP.zexit gh2 d1)))).
      { rewrite (proj1 (ZliftSKitP.zexit_fields gh2 d1)).
        assert (HL0 : Z.of_nat (length (@nil Z)) <= len) by (cbn [length Z.of_nat]; clear - LES; lia).
        exact (gfc_load_run_wf _ _ _ _ _ _ _ _ _ _ SW HL0 RUN). }
      set (d2 := ZliftSKitP.zexit gh2 d1) in *.
      pose proof ACC2 as ((DP2 & _) & _). destruct DP2 as (_ & _ & _ & RH2h & _).
      pose proof ROC as (RA0 & RAE & RBY & RBR & RLEN & RRO & slack & RSL & RSLB).
      assert (REPg : GzStateP.gzrep PS gz_defrep gz_infrep mS (bmapS (DState.d_blocks d2) LBL1) p gS)
        by (rewrite ZB; exact REP2).
      assert (FLDg : gz_path gS = gz_path g1 /\ gz_err gS = gz_err g1 /\ gz_msg gS = gz_msg g1).
      { unfold gS. destruct (Z.eq_dec e' 11) as [E|E]; [rewrite (GA E)| rewrite (GO E)]; repeat split; reflexivity. }
      destruct FLDg as (EPATH & EERR & EMSG).
      assert (HPATH1 : GzPathS.gz_path_ok g1) by (pose proof RH as RHx; repeat (destruct RHx as [_ RHx]); exact RHx).
      eapply (@GzErrCallSegP.gz_error_call_segP_next) with (RHEAP := RHEAP) (rpresS := rpresS) (lbl_relS := lbl_relS)
        (sched_rep := sched_rep) (sched_fp := sched_fp) (rauxv_okS := rauxv_okS) (RATPS := RATPS) (prelro0S := prelro0S)
        (bmapS := bmapS) (rclientS := rclientS) (str_out := fun _ _ => True) (gz_defrep := gz_defrep)
        (gz_infrep := gz_infrep) (GZERROR_STACK_S := GzWriteDS.GZERROR_DEPTH_P) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
        (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (BMAPIN := BMAP_IN) (LOOKUP := LOOKUP) (HGERR := GZE_D)
        (k := fun g3 _ => ZIface.sret (-1, g3)) (err := ZIface.Z_ERRNO) (msg := Some (StrError.strerror_m e'))
        (n2 := 0) (j2 := 0) (own2 := fun _ => []) (R2 := fun _ _ _ => True) (fk := 48) (q := bv_unsigned sp) (p := p)
        (g := gS) (cs := [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      - exact CPG.
      - exact USP.
      - exact FRW2.
      - cbn [cells_size csize]. rewrite FR0. reflexivity.
      - intros a Ha. split.
        + intros [GX|[GX|(bm & HBm & bq & kq & Hbq & Hkq & Haq)]]; [clear - GX Ha HP HSP; lia| clear - GX Ha HP HSP; lia|].
          pose proof (BMAP_IN _ _ _ _ Hkq) as IkL.
          destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) mS kq RH2h (in_or_app _ _ _ (or_intror IkL))) as (KB0 & KB1 & KB2).
          clear - Haq KB2 HATOP HSP Ha. lia.
        + apply (GzErrNullP.frame_not_xsys48 _ _ _ _ _ _ _ GZ_SCHED_BELOW DF TF m st d LB LBL ra sp tp fc lo B HDF48 PRE).
          clear - Ha. lia.
      - rewrite unsigned_lit by (clear - P0 P64; lia). reflexivity.
      - vm_compute. reflexivity.
      - unfold gz_s32, ZIface.Z_ERRNO. clear. lia.
      - eapply GzMsgRoKitP.gz_msg_some_ok;
          [exact RA0| exact RAE| exact RBY| exact RBR| exact RLEN| exact RRO| exact RSL| exact RSLB| exact I|].
        eapply GzMsgRoKitP.gz_error_x_not_ro with (LB := @nil block);
          [exact RNR| exact MIS| exact REPg| exact HEAP2| exact RH2h].
      - exact (GzPathS.gz_path_ok_eq g1 gS EPATH HPATH1).
      - exact REPg.
      - exact HEAP2.
      - unfold GzReadRun.gz_msgok. rewrite EERR, EMSG. exact MOK.
      - exact WF2.
      - intros g3 kept _. apply GzRunFacts.gz_runL_ret; [clear; lia| clear; lia| exact I].
      - intros g3. apply GzRunFacts.gz_lfr_ret.
      - intros g3 d3 st3 m3 LBL3 F3 fc3 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' (alloc & Eg3) HF3 CPE
          BKE LKE LKP REPE HEAPE FRE S3 C3 A3 SY3 ERN3 OLD3 FRESH.
        replace (ret_pc (Z_to_bv 64 (AddrPS.f_gz_fetch + 388))) with (Z_to_bv 64 (AddrPS.f_gz_fetch + 388))
          by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        pose proof CP2 as (DP2c & XP2c & ND2c & IDS2c). destruct DP2c as (_ & _ & _ & _ & R2c & _).
        pose proof CPE as (DPEc & XPEc & NDEc & IDSEc). pose proof DPEc as (MI3 & _ & _ & RHE & RE3 & _).
        destruct (ZliftSKitP.zexit_fields gh2 d1) as (ZS2 & ZE2 & _). fold d2 in ZS2, ZE2.
         
        pose proof (gfc_err_m_fields g' (Z.of_nat (length acc)) (Some (bo, GzReadM.write_at oo 0 acc))
                      (StrError.strerror_m e') alloc) as FQg.
        fold gS in FQg. rewrite <- Eg3 in FQg. destruct FQg as (G1 & G2 & G3 & G4).
        assert (FG' : gz_how g' = gz_how g1 /\ gz_avail_in g' = gz_avail_in g1 /\ gz_fd g' = gz_fd g1)
          by (destruct (Z.eq_dec e' 11) as [E|E]; [rewrite (GA E)| rewrite (GO E)]; repeat split; reflexivity).
        destruct FG' as (K2 & K3 & K4).
        assert (FQ1 : gz_self g3 = gz_self gS) by (rewrite G1; reflexivity).
        assert (FQ2 : gz_how g3 = gz_how g1) by (rewrite G2; exact K2).
        assert (FQ3 : gz_avail_in g3 = gz_avail_in g1) by (rewrite G3; exact K3).
        assert (FQ4 : gz_fd g3 = gz_fd g1) by (rewrite G4; exact K4).
         
        assert (HI1 : GzReadSkipW.INVW g1) by exact (conj (conj RH MOK) (conj RDWB (conj WQ UI))).
        assert (HIx : GzReadSkipW.INVW g0x).
        { pose proof RH as (_ & _ & _ & R4 & R5 & _ & _ & R8 & _).
          apply GzReadReadW.rdl_INVW_xfer; [exact HI1| exact R4| | exact R8].
          intros Hh. destruct (R5 Hh) as (N0 & N1). split; lia. }
        assert (HI' : GzReadSkipW.INVW g').
        { destruct (Z.eq_dec e' 11) as [E|E]; [rewrite (GA E)| rewrite (GO E)].
          - apply GzReadReadW.rdl_INVW_again; [apply GzReadReadW.rdl_INVW_again; [exact HIx| left; reflexivity]|
                                               right; reflexivity].
          - apply GzReadReadW.rdl_INVW_again; [exact HIx| left; reflexivity]. }
        destruct HI' as ((RH' & MO') & (WB' & WQ' & UI')).
        assert (EOg' : gz_out g' = Some (bo, oo) /\ gz_next g' = 0 /\ gz_size g' = gz_size g1)
          by (destruct (Z.eq_dec e' 11) as [E|E]; [rewrite (GA E)| rewrite (GO E)]; repeat split;
              first [exact EOUT | reflexivity]).
        assert (RHS : GzReadM.gz_rhinv gS).
        { apply GzFetchCopyModelP.cm_rhinv_copy_out;
            [exact RH'| exact (proj1 EOg')| exact (proj1 (proj2 EOg'))| rewrite (proj2 (proj2 EOg')); exact LES]. }
        assert (HIS : GzReadSkipW.INVW gS) by exact (conj (conj RHS MO') (conj WB' (conj WQ' UI'))).
        assert (HI3 : GzReadSkipW.INVW g3).
        { rewrite Eg3. apply GzReadReadW.rdl_INVW_error; [exact HIS|]. cbn [In]. right. right. left. reflexivity. }
        destruct HI3 as ((RH3 & MO3) & (WB3 & WQ3 & UI3)).
         
        assert (MSGB : forall bm, gz_msg_freed gS = Some bm -> In bm (gz_owned gS)).
        { intros bm HBm. unfold gz_msg_freed in HBm.
          destruct (gz_msg gS) as [|bm0 sm0] eqn:EMg; cbv iota in HBm; [discriminate HBm|].
          match type of HBm with context [if ?c then _ else _] => destruct c end; cbv iota in HBm; [discriminate HBm|].
          injection HBm as EB. subst bm0. exact (in_owned_msg gS bm sm0 EMg). }
         
        assert (HXc : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d2) LBL1) p gS a ->
                        GzStateP.gzfp (bmapS (DState.d_blocks d2) LBL1) p gS a \/ GzReadP.no_buf a).
        { intros a [GX|[GX|(bm & HBm & bq & kq & Hbq & Hkq & Haq)]]; [left; left; clear - GX; lia| left; left; clear - GX; lia|].
          destruct Hbq as [Ebq|[]]. subst bq. pose proof (MSGB bm HBm) as HOm.
          left. right. exists bm, kq.
          split; [change (gz_blks gS) with (gz_self gS :: gz_owned gS); right; exact HOm|].
          split; [| split; [exact Hkq| exact Haq]].
          intros Es.
          apply (GzFetchCopyRepP.cr_nodup_ne [gz_self gS] (gz_owned gS) (gz_self gS) bm (proj1 HEAP2) (or_introl eq_refl)
                   HOm).
          symmetry. exact Es. }
         
        assert (HEAP3 : GzStateP.gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g3 (LB ++ LBL3)).
        { pose proof HEAPE as (H1 & H2 & H3). split; [exact H1|]. split; [| exact H3].
          intros b0 Hb0. destruct (H2 b0 Hb0) as (k0 & Hk0 & Ik0).
          exists k0. split; [exact Hk0| apply in_or_app; right; exact Ik0]. }
         
        assert (OLD2 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e -> Z.of_N x < DState.d_alloc_n d2).
        { intros x e Lx. pose proof (GzLiftSeqP.gzl_lookup_in x _ e Lx) as Ix.
          pose proof (proj1 (Forall_forall _ _) (proj1 IDS2c) (x, e) Ix) as Hx. cbn [fst] in Hx. exact Hx. }
         
        assert (MK3 : GzReadPW2.blk_mkeep gS g3 (bmapS (DState.d_blocks d2) LBL1) (bmapS (DState.d_blocks d3) LBL3)).
        { intros b0 Hb0S Hb03.
          destruct (proj1 (proj2 HEAP2) b0 Hb0S) as (k0 & Hk0 & Ik0).
          pose proof (LOOKUP _ _ _ _ R2c Hk0) as ELd.
          destruct (proj1 (proj2 HEAPE) b0 Hb03) as (k3 & Hk3 & Ik3).
          pose proof (LOOKUP _ _ _ _ RE3 Hk3) as EL3.
          pose proof (OLD3 _ _ (OLD2 _ _ ELd) EL3) as EL32.
          assert (ELd0 : ZHooksD.blk_lookup b0 (DState.d_blocks d3)
                         = ZHooksD.blk_lookup b0 (DState.d_blocks d2)) by (rewrite EL3, EL32; reflexivity).
          rewrite ELd in ELd0.
          pose proof (LKE b0 _ k0 ELd ELd0 Hk0) as K2IN.
          pose proof (NODUP _ _ _ RHE) as NDm. rewrite map_app in NDm. apply NoDup_app_remove_l in NDm.
          transitivity (Some k0); [| symmetry; exact Hk0].
          exact (BKEEP (DState.d_blocks d2) LBL1 (DState.d_blocks d3) LBL3 b0 k0 R2c RE3 NDm Hk0
                   (eq_trans ELd0 (eq_sym ELd)) K2IN). }
        pose proof (gf_fpb st1 LB LBL1 mS d2 p gS spk lo RH2h REPg HEAP2 HATOP ltac:(clear - HSP; lia)) as FPBS.
         
        assert (ACC3 : accP (Z_to_bv 64 spk) tp LB LBL lo B p GzReadP.no_buf m0 d g st3 d3 m3 LBL3 fc3 g3).
        { apply (gf_step_x (Z_to_bv 64 spk) tp LB LBL lo B p m0 d g st1 d2 mS LBL1 fc1 gS st3 d3 m3 LBL3 fc3 g3
                   (gz_blks g3) (GzOpenS.gz_error_x (bmapS (DState.d_blocks d2) LBL1) p gS) ACC2 HEAP0 HIDS CPE HXc LKE
                   HEAP3 MK3);
            [rewrite USP; exact FPBS| | | apply Permutation_refl| exact FRESH| exact FQ1| exact S3| exact C3|
             exact (proj1 A3)].
          - intros x e Lx. destruct (Z_lt_le_dec (Z.of_N x) (DState.d_alloc_n d2)) as [LT|GE];
              [left; exact (OLD3 x e LT Lx)| right; exact GE].
          - intros x e Lx. destruct (gz_msg_freed gS) as [bf|] eqn:EF.
            + destruct (N.eq_dec bf x) as [EX|NX].
              * right. subst bf. change (gz_blks gS) with (gz_self gS :: gz_owned gS). right. exact (MSGB x eq_refl).
              * left. apply (LKP x e Lx). rewrite EF. intros HH. injection HH as HH. exact (NX HH).
            + left. apply (LKP x e Lx). rewrite EF. discriminate. }
         
        pose proof (gfc_load_run_rr _ _ _ _ _ _ _ _ _ _ RUN) as (RS & RD).
        assert (F2S3 : GzReadPW2.rd_f2s g3 d3).
        { split; [| split].
          - unfold GzReadPW2.rd_f2. rewrite SY3, ZS2. intros Dn. change (ZHooksS.gs_sys gh2) with s' in Dn |- *.
            rewrite RS. apply F21. intros Dn0. apply Dn. rewrite FQ4. exact (RD Dn0).
          - rewrite SY3. exact WF2.
          - apply ERN3. rewrite ZE2. exact ERNG. }
        assert (HP3x : GzReadPW2.rd_hpostW2 PS gz_defrep gz_infrep snd p (-1, g3) m3 (bmapS (DState.d_blocks d3) LBL3)).
        { refine (conj (conj REPE RH3) (conj WQ3 (conj UI3 _))). intros _.
          change (gz_avail_in g3 = 0). rewrite FQ3. exact (CP0 HG). }
        eapply (gf_exit_ret DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 (-1) g3 d3 st3
                  m3 LBL3 fc3);
          [exact PRE| exact HDF48| exact F_SP| exact MUN| exact WM| exact ACC3| exact MI3| exact FR0| exact FRE|
           exact HEAP3| exact F2S3| exact HP3x| exact MO3| exact WB3].
    Qed.
  End GfArmCopyErr.

   
  Hypothesis DL_ERR : GzWriteDS.GZERROR_DEPTH_P <= DL.

  Lemma gfc_err_ok : forall f : nat, gfc_err_stmt f.
  Proof using All.
    intros f. unfold gfc_err_stmt.
    intros DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1 m1 LBL1 fc1 F
      bo oo ko D0 mh r acc' s' e' msE CTX HDF INV HG EOUT Lko MUH WMH C8h C76h C88h RUN Hneg HC HE.
    assert (HD_ERR : 48 + GzWriteDS.GZERROR_DEPTH_P <= DF) by (destruct CTX as (_ & HDL & _); clear - HDL DL_ERR; lia).
    destruct (gf_copy_facts DF d st LB LBL m ra sp tp fc lo B p g m0 fr0 s0 s1 s2 s3 (S n) g1 d1 st1 m1 LBL1 fc1 CTX HDF
                INV HG)
      as (bo2 & oo2 & ko2 & D02 & hv & nx & ag & EOUT2 & Lko2 & Iko & LOO & SKO & HSZ & CH & CNX & CFD & CSZ & COA & CHOW
          & CAG & CEF & CBUF & SC & CER & STK & MI1 & HP & HSP & HOA & HTP2 & HSYF & HESY & HISY & HIE & HPO & HPE
          & HPS & RNG).
    rewrite EOUT in EOUT2. injection EOUT2 as <- <-. rewrite Lko in Lko2. injection Lko2 as <-.
    assert (HTP3 : 164 <= bv_unsigned tp /\ 0 <= errno_addr tp /\ errno_addr tp + 4 <= lo).
    { destruct HTP2 as [T1 T2]. split; [exact T1|]. split; [| exact T2].
      change (errno_addr tp) with (bv_unsigned tp + -164). clear - T1. lia. }
    to_evtP.
    eapply evt_cut.
    { exact (gfc_err_entry DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1
               m1 LBL1 fc1 CTX HDF INV HG HD_ERR bo oo ko D0 mh F r acc' s' e' msE EOUT Lko Iko SKO HSZ HP HSP HTP3 HPO
               HPE HPS MUH WMH C8h C76h C88h Hneg HC HE). }
    intros msY HY. apply evt_done.
    exact (gfc_err_end DF d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B p g m0 fr0 n g1 d1 st1 m1
             LBL1 fc1 CTX HDF INV HG HD_ERR f bo oo ko D0 F r acc' s' e' msY EOUT HP HSP RUN Hneg HC HY).
  Qed.

   
  Theorem gz_fetch_walkP : TF = GzReadPW2.GZFETCH_TICKS_W ->
    forall (DF : Z), 48 <= DF -> 48 + DL <= DF -> 48 + DD <= DF ->
    @GzReadPW2C.gz_fetch_stmtPW2 rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep AddrPS.f_gz_fetch DF.
  Proof using All.
    intros ETF DF HDF HDL HDD. exact (gz_fetch_stmt_draft3 ETF (fun f _ => gfc_err_ok f) DF HDF HDL HDD).
  Qed.
End GzFetchPfP.
