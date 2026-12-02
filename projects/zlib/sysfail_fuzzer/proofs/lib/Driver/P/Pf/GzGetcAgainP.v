(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzReadRun GzRdOpsMF GzBoundS GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP AddrPS GzRdOpsP GzErrNullP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzFpKeepP GzLkeepSeqP GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsNrP GzGetcEntryP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunW2 GzRdSFuel GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcMachP GzGetcErrCallP GzGetcReadCallP GzGetcBytesP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SB := AddrPS.d_fabsent.
#[local] Abbreviation PS := DPSImg.psegsS.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation strerr := StrError.strerror_m.

Local Definition hide (P : Prop) : Prop := P.
Local Ltac hideH H := let T := type of H in change (hide T) in H.
Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

 
Lemma ag_frame_split : forall segs (m : mem) A j (a b : word),
  rw_cells segs m A [CB 16 j; C8 a; C8 b] ->
  exists j0 j1, rw_cells segs m A [CB 15 j0] /\ rw_cells segs m (A + 15) [CB 1 [j1]] /\ rw_cells segs m (A + 16) [C8 a; C8 b].
Proof.
  intros segs m A j a b H.
  pose proof H as [[[Hl _] _] _]. cbn in Hl.
  pose proof (rw_cells_split_CB segs m A [] 16 j [C8 a; C8 b] [15; 1]%nat H eq_refl) as H2.
  cbn [app mk_CB_cells] in H2.
  destruct (skipn 15 j) as [|x r] eqn:E.
  { pose proof (length_skipn 15 j) as SL. rewrite E in SL. cbn in SL. lia. }
  try rewrite E in H2. cbn [firstn] in H2.
  exists (firstn 15 j), x.
  pose proof (proj1 (rw_cells_app segs m A [CB 15 (firstn 15 j)] _) H2) as [Ha Hr].
  cbn [cells_size csize] in Hr. replace (A + Z.of_nat (15 + 0)) with (A + 15) in Hr by lia.
  pose proof (proj1 (rw_cells_app segs m (A + 15) [CB 1 [x]] _) Hr) as [Hb Hc].
  cbn [cells_size csize] in Hc. replace (A + 15 + Z.of_nat (1 + 0)) with (A + 16) in Hc by lia.
  exact (conj Ha (conj Hb Hc)).
Qed.

 
Definition kA (f sf : nat) (g1 : gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  if negb (gz_have g1 =? 0) then ZIface.sret (GzRdOpsM.gz_out_at g1 (gz_next g1), GzRdOpsM.gz_take1 g1)
  else ZIface.sbind
         (GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
            hk f sf f 1 g1)
         (fun r => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end).

Lemma ag_err0 : forall g alloc, gz_error_m g Z_OK None alloc = gz_set_errmsg Z_OK GzNoMsg g.
Proof. intros g alloc. reflexivity. Qed.

Lemma ag_rhinv0 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_errmsg Z_OK GzNoMsg g).
Proof.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
          (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj (or_introl eq_refl) H19)))))))))))))))))).
Qed.

Lemma ag_kA_runL : forall (f sf : nat) g alloc,
  GzReadRunW2.gz_read_runW2_stmt -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g -> gz_bytes_ok g ->
  GzRunFacts.gz_runL 8 8 ZHooksD.G0 (kA f sf (gz_error_m g Z_OK None alloc)) (gz_blks (gz_error_m g Z_OK None alloc))
    (fun _ _ => True).
Proof.
  intros f sf g alloc RW RH WD BY. rewrite ag_err0.
  unfold kA. destruct (gz_have (gz_set_errmsg Z_OK GzNoMsg g) =? 0) eqn:EH; cbn [negb].
  - refine (GzRunFacts.gz_runL_bind 8 8 0 0 ZHooksD.G0 _
              (fun r hk => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end)
              _ _ (fun _ _ => True) ltac:(lia)
              (GzGetcBytesP.gz_read_runL_bytes 8 8 _ _ f sf 1 _
                 (GzGetcBytesP.rd_rbc_errmsg0 g (GzGetcBytesP.rd_rbc_of g BY (proj1 WD) RH))
                 (RW _ f sf 1 ltac:(lia) (conj (ag_rhinv0 g RH) (fun _ => eq_refl)) WD)) _).
    intros a kept _. destruct (fst a) as [|b r]; apply GzRunFacts.gz_runL_ret; first [lia | exact I].
  - apply GzRunFacts.gz_runL_ret; first [lia | exact I].
Qed.

Lemma ag_kA_lfr : forall (f sf : nat) g1, GzRunFacts.gz_lfr ZHooksD.G0 (kA f sf g1).
Proof.
  intros f sf g1. unfold kA.
  apply (GzRunFacts.gz_lfr_if ZHooksD.G0 (negb (gz_have g1 =? 0))
           (fun _ => ZIface.sret (GzRdOpsM.gz_out_at g1 (gz_next g1), GzRdOpsM.gz_take1 g1))
           (fun hk => ZIface.sbind
              (GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                 (@GzReadFuel.rd_decomp strerr f) hk f sf f 1 g1)
              (fun r => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end))).
  - apply GzRunFacts.gz_lfr_ret.
  - apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
             (fun hk => GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                          (@GzReadFuel.rd_decomp strerr f) hk f sf f 1 g1)
             (fun r hk => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end)).
    + exact (GzReadLfrS.gz_read_m_lfr_rd strerr f ZHooksD.G0 f sf f 1 g1).
    + intros a. destruct (fst a); apply GzRunFacts.gz_lfr_ret.
Qed.

Lemma ag_msg_owned : forall g bm, gz_msg_freed g = Some bm -> In bm (gz_owned g).
Proof.
  intros g bm F. unfold gz_msg_freed in F. destruct (gz_msg g) as [|bm' sm] eqn:EM; [discriminate|].
  destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection F as <-.
  unfold gz_owned, gz_blks. rewrite EM. cbn [tl app]. right. rewrite !in_app_iff. cbn. intuition.
Qed.

Lemma ag_errx_fp : forall (L : N -> option block) p g a, NoDup (gz_blks g) ->
  GzOpenS.gz_error_x L p g a -> gzfp L p g a.
Proof.
  intros L p g a ND [H|[H|(bm & F & (b & k & Hb & Lb & Hk))]]; [left; lia| left; lia|].
  destruct Hb as [<-|[]]. right. exists bm, k. split; [|split; [| split; [exact Lb| exact Hk]]].
  - change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (ag_msg_owned g bm F).
  - intros E. apply NoDup_ListNoDup in ND. change (gz_blks g) with (gz_self g :: gz_owned g) in ND.
    apply NoDup_cons_iff in ND as [NI _].
    apply NI. rewrite <- E. exact (ag_msg_owned g bm F).
Qed.

Lemma ag_errx_blks : forall (L : N -> option block) (LB : list block) p g a,
  gz_in_heap L g LB -> blk_is L (gz_self g) p 248 -> GzOpenS.gz_error_x L p g a -> GzCallP.gz_in_blks LB a.
Proof.
  intros L LB p g a (ND & IN & _) (kS & LkS & AkS & SkS) HX.
  assert (ISELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn [app]; left; reflexivity).
  destruct (IN _ ISELF) as (k0 & Lk0 & Ik0). rewrite LkS in Lk0. injection Lk0 as <-.
  destruct HX as [H|[H|(bm & F & (b & k & Hb & Lb & Hk))]].
  - exists kS. split; [exact Ik0| lia].
  - exists kS. split; [exact Ik0| lia].
  - destruct Hb as [<-|[]].
    assert (IB : In bm (gz_blks g)).
    { change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (ag_msg_owned g bm F). }
    destruct (IN _ IB) as (k' & Lk' & Ik'). rewrite Lb in Lk'. injection Lk' as <-.
    exists k. split; [exact Ik'| exact Hk].
Qed.

Lemma ag_in_heap_app : forall L g LB LBL, gz_in_heap L g LBL -> gz_in_heap L g (LB ++ LBL).
Proof.
  intros L g LB LBL (ND & IN & ID). split; [exact ND|]. split; [|exact ID].
  intros b Hb. destruct (IN b Hb) as (k & Lk & Ik). exists k. split; [exact Lk| apply in_or_app; right; exact Ik].
Qed.

Section WA.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZGETC_DEPTH_S : Z.
  Hypothesis HDEPTH : 32 <= GZGETC_DEPTH_S.
  Hypothesis RPRES_REFL : forall LB sp X m, rpresS LB sp X m m.
  Hypothesis BMAPIN : GzCallP.BMAP_IN bmapS.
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
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME PS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME PS gz_infrep.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable GZREAD_DEPTH_S : Z.
  Hypothesis HD0 : 0 <= GZREAD_DEPTH_S.
  Hypothesis HD1 : GZREAD_DEPTH_S + 32 <= GZGETC_DEPTH_S.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT PS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_ABOVE : forall m1 m2 : mem, prelro0S m1 -> (forall x : word, bv_unsigned x < ATOP -> m2 x = m1 x) ->
    prelro0S m2.
  Hypothesis GZ_RPRES_SHIFT : @GzDpostSeqP.GZ_RPRES_SHIFT rc rpresS.
  Hypothesis HGREAD : @GzReadPW2.gz_read_stmtPW2 rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_read GZREAD_DEPTH_S.
  Hypothesis RUNW2 : GzReadRunW2.gz_read_runW2_stmt.
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis HE0 : 0 <= GZERROR_STACK_S.
  Hypothesis HE1 : GZERROR_STACK_S + 32 <= GZGETC_DEPTH_S.
  Hypothesis HGERR : @GzOpenS.gz_error_spec_s_stmtD rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SB RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SB sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Lemma ag_cpost_trans : forall (sp tp : word) (LB LBL LBL1 LBL2 : list block) (X1 X2 : Z -> Prop) (lo B : Z)
      (m m1 m2 : mem) (st1 st2 : PState) (d1 d2 : DS) (fc1 fc2 : bv 32),
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    cpost sp tp LB LBL1 X2 lo m1 st2 d2 m2 LBL2 fc2 B ->
    cpost sp tp LB LBL (fun a => X1 a \/ X2 a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN.
    intros sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 [D1 _] [D2 [XP2 [ND2 ID2]]].
    split; [| split; [exact XP2| split; [exact ND2| exact ID2]]].
    pose proof D1 as D1'. unfold GzCallP.gz_dpost in D1'.
    destruct D1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LV1).
    exact (GzDpostSeqP.gz_dpost_trans PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_TRANS
             GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 D1 D2 LV1).
  Qed.

  Theorem gzgetc_WRK_again : forall (p : Z) (g : gzst) (f sf : nat),
    (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat -> gz_again g <> 0 ->
    GzRdOpsP.rdo_contractKD PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
      gz_defrep gz_infrep (GzRdOpsP.rd_file_ok g) GZGETC_DEPTH_S GzRdOpsP.GZGETC_TICKS_W AddrPS.f_gzgetc
      (fun hk => GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                   (@GzReadFuel.rd_decomp strerr f) hk f sf f g)
      fst p g (GzRdOpsP.no_args3r p)
      (fun g0 => GzReadM.gz_rhinv g0 /\ GzReadRun.gz_rdW g0 /\ GzReadRun.gz_msgok g0
         /\ (gz_how g0 = COPY -> gz_avail_in g0 = 0)
         /\ (gz_how g0 <> COPY -> gz_eof g0 <> 0 -> gz_again g0 = 0 \/ gz_avail_in g0 = 0)
         /\ (gz_size g0 = 0 -> gz_how g0 = LOOK /\ gz_again g0 = 0)
         /\ GzBoundS.gz_bndU g0)
      (fun _ _ _ => True) GzReadP.no_buf
      (fun res m L m' L' => GzRdOpsP.rdo_hpostWRK PS gz_defrep gz_infrep snd p res m L m' L' /\ -1 <= fst res <= 255).
  Proof using BMAPIN FDH FIH GZ_BMAP_KEEP GZ_BMAP_LOOKUP GZ_HEAP_APART_XSYS GZ_PRELRO_ABOVE GZ_PRELRO_FRAME GZ_PRELRO_RPRES
    GZ_RAUXV_FRAME GZ_RAUXV_HSTORE GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RHEAP_HSTORE GZ_RHEAP_NODUP
    GZ_RHEAP_TLS GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_SHIFT GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_X GZ_SCHED_BELOW
    GZ_SCHED_FRAME GZ_TLS_CLIENT HD0 HD1 HDEPTH HE0 HE1 HGERR HGREAD RUNW2 TLSB0.
    intros p g f sf Hf Hsf AG.
    unfold GzRdOpsP.rdo_contractKD, GzRdOpsP.rdo_contractXD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep Hin Hh Hdp _ _.
    destruct Hh as (Hrh & Hrdw & Hmsg & Hcopy & Hea & Hzl & Hbnd).
    unfold GzRdOpsP.no_args3r in Hargs. destruct Hargs as [Ha0 Hp].
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (Hm & _ & _ & Hh0 & Hnx & _ & _ & _ & Hag01 & _ & _ & _ & _ & _ & Hsize & _).
    assert (Ag1 : gz_again g = 1) by (destruct Hag01; [exfalso; exact (AG H)| exact H]).
    assert (Hag : gz_again g = 0 \/ gz_again g = 1) by (right; exact Ag1).
    assert (HHV : gz_have g < 2 ^ 31).
    { destruct (Z.eq_dec (gz_have g) 0) as [H0|H0]; [lia|]. pose proof (Hnx ltac:(lia)). lia. }
    clear Hag01 Hnx Hsize. hideH Hag. hideH AG.
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & L1 & L2 & L3 & L4 & Hrg & Hrest & Hbf & Hmw & Hap).
    assert (HBY : gz_bytes_ok g).
    { destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HB & _).
      exact HB. }
    hideH Hcopy. hideH Hea. hideH Hbf. hideH Hmw. hideH Hrest. hideH Hap. hideH Hbnd. hideH Hzl.
    assert (EA : (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) = false).
    { replace (gz_again g =? 0) with false by (rewrite Ag1; reflexivity). rewrite andb_false_r. reflexivity. }
     
    apply (GzErrNullP.zliftS_run_eq _
             (fun hk => ZIface.sbind (GzRdOpsM.gz_again_clear (@GzErrorS.gz_error_h) hk g) (fun g1 => kA f sf g1 hk))).
    { unfold GzRdOpsM.gzgetc_m. rewrite Hm, Z.eqb_refl, EA. reflexivity. }
     
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (rdk_word_of_unsigned sp (bv_unsigned sp) eq_refl) as SPE.
    remember (bv_unsigned sp) as q eqn:EQ in *.
    subst sp.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof Hpre as PRE.
    destruct Hpre as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPv) & HERRP & HSCH
                       & HATOP & HBRK)
                      & (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    rewrite USP in HSTK, HLOD, HSP16, HSPB.
    clear HSAP.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    destruct Hs as (kS & LkS & AkS & SkS).
    pose proof Hin as (HNDb & HINb & HIDb).
    assert (ISELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn [app]; left; reflexivity).
    destruct (HINb _ ISELF) as (kS' & LkS' & IkS). rewrite LkS in LkS'. injection LkS' as <-.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kS HRH IkS) as (BS0 & BS1 & BS2).
    assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
    assert (LOQ : lo <= q - 32) by lia.
    assert (P248 : p + 248 <= lo) by lia.
    assert (P0 : 0 <= p) by lia.
    assert (GFP : forall a, GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a -> 0 <= a < ATOP).
    { intros a [Ha|(b & k & Ib & Nb & Lb & Hk)]; [lia|].
      destruct (HINb _ Ib) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH Ik) as (K0 & K1 & K2). lia. }
    assert (S16 : (q - 32) mod 16 = 0).
    { rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact HSP16. }
    assert (TR : GzReadPW2.GZREAD_TICKS_W <= GzRdOpsP.GZGETC_TICKS_W) by (vm_compute; discriminate).
    assert (TE : GzOpenS.GZERROR_TICKS <= GzRdOpsP.GZGETC_TICKS_W) by (vm_compute; discriminate).
    assert (TW : 0 <= GzReadPW2.GZREAD_TICKS_W) by (vm_compute; discriminate).
     
    to_evtP.
    apply (GzGetcEntryP.gzgetc_B_prefix ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
             zr2 _ Ha0 Hp Hm (rdk_ranges_err g Hrg) Hag ltac:(lia) EA Hc L1 L2 L3 L4).
    intros a2' a3'.
    apply (GzGetcMachP.gzgetc_frame_machine ra gp tp t0 t1 t2 s0 s1 a0 a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _
             Ha0 Hm Hag Hc L1 L2 L3 L4 HSTK LOQ SPR P248 HMI).
    intros m1 j a1' MU WM MI1 ST1 FR1 Hc1.
    replace (gz_again g =? 0) with false by (rewrite Ag1; reflexivity).
    cbv beta iota.
     
    assert (REP1 : GzStateP.gzrep PS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d) LBL) p g).
    { apply (GzStateP.gzrep_agree PS gz_defrep gz_infrep m m1 _ _ p g FDH FIH Hrep WM).
      - intros b _. reflexivity.
      - intros a Ha. pose proof (GFP a Ha) as A0.
        apply (GzErrNullP.munch1w m m1 (q - 32) q (wa a) MU). rewrite Mem.wa_unsigned by lia. lia. }
    assert (MU' : munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m m1) by (rewrite USP; exact MU).
     
    eapply (GzGetcErrCallP.gzgetc_again_callP RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
              rclientS str_out gz_defrep gz_infrep GZERROR_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME
              GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE BMAPIN HGERR
              (kA f sf) 8 8 gz_blks (fun _ _ _ => True) GZGETC_DEPTH_S GzRdOpsP.GZGETC_TICKS_W m m1 st d LB LBL
              ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc lo B q p g [CB 16 j; C8 s0; C8 ra] _
              PRE SPR HE0 HE1 TE USPK MU WM MI1 ST1 FR1 eq_refl Ha0 REP1 Hin Hrh Hmsg AG (proj1 (proj2 Hdp))
              (fun g1 kept H => match H with conj _ (ex_intro _ alloc E) =>
                 eq_ind_r (fun g2 => GzRunFacts.gz_runL 8 8 ZHooksD.G0 (kA f sf g2) (gz_blks g2) (fun _ _ => True))
                   (ag_kA_runL f sf g alloc RUNW2 Hrh Hrdw HBY) E end)
              (fun g1 => ag_kA_lfr f sf g1)).
    intros d1 st1 m2 LBL1 F1 fc1 t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' FREG CP1 BK1 LK1 ELK REP2 IH2 FR2
           ESCH ECFG ESYS EAL EER.
    pose proof CP1 as ((MI2 & STK2 & AUX2 & RH2 & LR2 & RP2 & SC2 & ER2 & SCH2 & LV2) & XP2 & ND2 & IDS2).
    rewrite USPK in STK2.
    pose proof (GzGetcReadCallP.gzgetc_glue_hpre g
                  (conj Hrh (conj (proj1 (proj2 Hrdw)) (conj (proj2 (proj2 Hrdw)) (conj Hmsg (conj (proj1 Hrdw)
                     (conj Hcopy (conj Hea (conj Hbnd Hzl))))))))) as GL.
    cbv zeta in GL.
    set (g1 := gz_set_errmsg Z_OK GzNoMsg g) in *.
    destruct GL as (Hrh1 & HWQ1 & HWU1 & Hmsg1 & HWB1 & Hcopy1 & Hea1 & Hbnd1 & Hzl1).
    assert (HP0 : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
    destruct (Z.eq_dec (gz_have g) 0) as [Hz|Hz].
    -  
      assert (Hz1 : gz_have g1 = 0) by exact Hz.
      pose (Mr := fun hk : GH => ZIface.sbind
                    (GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                       (@GzReadFuel.rd_decomp strerr f) hk f sf f 1 g1)
                    (fun r => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end)).
      apply (GzErrNullP.zliftS_run_eq _ Mr).
      { unfold kA, Mr. rewrite Hz1. reflexivity. }
       
      match goal with |- implM ?segs ?C ?s ?QQ ?ms =>
        apply (@implM_mono _ segs _ C s
                 (fun r s' ms' => (GzKeepSeqP.gz_oldkeep d1 (snd r) -> QQ r s' ms') /\ GzKeepSeqP.gz_oldkeep d1 (snd r))
                 QQ ms);
        [| intros r s' ms' [HQ HO]; exact (HQ HO)]
      end.
      assert (RLr : GzRunFacts.gz_runL 8 8 ZHooksD.G0
                      (fun hk => GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                   (@GzReadFuel.rd_decomp strerr f) hk f sf f 1 g1)
                      (gz_blks g1) (fun r kept => GzReadRun.rrelW g1 r kept /\ Forall (fun b => 0 <= b < 256) (fst r))).
      { exact (GzGetcBytesP.gz_read_runL_bytes 8 8 (gz_blks g1) (GzReadRun.rrelW g1) f sf 1 g1
                 (GzGetcBytesP.rd_rbc_errmsg0 g (GzGetcBytesP.rd_rbc_of g HBY (proj1 Hrdw) Hrh))
                 (RUNW2 g1 f sf 1 ltac:(lia) (conj Hrh1 Hmsg1) (conj HWB1 (conj HWQ1 HWU1)))). }
      assert (RLM : GzRunFacts.gz_runL 8 8 ZHooksD.G0 Mr (gz_blks g1) (fun _ _ => True)).
      { refine (GzRunFacts.gz_runL_bind 8 8 0 0 ZHooksD.G0 _
                  (fun r hk => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end)
                  (gz_blks g1) _ (fun _ _ => True) ltac:(lia) RLr _).
        intros a kept _. destruct (fst a) as [|b r]; apply GzRunFacts.gz_runL_ret; first [lia | exact I]. }
      apply (GzKeepSeqP.zliftS_oldkeep_runLd raw_malloc raw_free PS _ ZHooksD.G0 Mr (fun _ => 8) 8 d1 (gz_blks g1)
               (fun _ _ => True) 8 st1 _ _ (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RLM)).
      + rewrite ESYS. exact (proj1 (proj2 Hdp)).
      + intros _. lia.
      + exact (proj1 (NoDup_ListNoDup _) (proj1 IH2)).
      + intros b Hb. destruct (proj1 (proj2 IH2) b Hb) as (k & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ b _ (GZ_BMAP_LOOKUP _ _ _ _ LR2 Lk)).
      + exact ND2.
      + exact (proj1 IDS2).
      + rewrite EAL. exact HAN.
      + rewrite EAL. lia.
      +  
        assert (RA92 : bv_unsigned (Z_to_bv 64 (AddrPS.f_gzgetc + 92)) mod 2 = 0) by (vm_compute; reflexivity).
        assert (RA2 : bv_unsigned (Z_to_bv 64 (AddrPS.f_gzgetc + 156)) mod 2 = 0) by (vm_compute; reflexivity).
        assert (CP0 : cpre (GZGETC_DEPTH_S - 32) GzRdOpsP.GZGETC_TICKS_W m1 st d LB LBL
                        (Z_to_bv 64 (AddrPS.f_gzgetc + 92)) (Z_to_bv 64 (q - 32)) tp fc lo B).
        { pose proof (GzErrNullP.cpre_lower RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME
                        GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZGETC_DEPTH_S
                        GzRdOpsP.GZGETC_TICKS_W 32 (GZGETC_DEPTH_S - 32) GzRdOpsP.GZGETC_TICKS_W m m1 st d LB LBL ra
                        (Z_to_bv 64 (AddrPS.f_gzgetc + 92)) (Z_to_bv 64 q) tp fc lo B
                        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRE (fun x H => GzErrNullP.munch1w m m1 _ _ x MU' H)
                        (GzErrNullP.magree1 _ _ _ _ MU' WM) WM MI1) as CL.
          rewrite USP in CL. exact (CL ST1 S16 RA92). }
        assert (XIN : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g a ->
                        GzCallP.gz_in_blks (LB ++ LBL) a).
        { intros a Ha. exact (ag_errx_blks _ (LB ++ LBL) p g a Hin (ex_intro _ kS (conj LkS (conj AkS SkS))) Ha). }
        assert (CPR : cpre GZREAD_DEPTH_S GzReadPW2.GZREAD_TICKS_W m2 st1 d1 LB LBL1 (Z_to_bv 64 (AddrPS.f_gzgetc + 156))
                        (Z_to_bv 64 (q - 32)) tp fc1 lo B).
        { apply (GzDpostSeqP.gz_call_pre_next PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                   rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT (GZGETC_DEPTH_S - 32) GzRdOpsP.GZGETC_TICKS_W
                   GZREAD_DEPTH_S GzReadPW2.GZREAD_TICKS_W m1 st d LB LBL (Z_to_bv 64 (AddrPS.f_gzgetc + 92))
                   (Z_to_bv 64 (AddrPS.f_gzgetc + 156)) (Z_to_bv 64 (q - 32)) tp fc lo B
                   (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) st1 d1 m2 LBL1 fc1 CP0 CP1 XIN).
          - intros i Hi. rewrite HTP.
            exact (GzDpostSeqP.gz_tls_off_X RHEAP RATPS GZ_RHEAP_TLS st (LB ++ LBL) m _ HRH XIN i Hi).
          - lia.
          - exact RA2.
          - exact ESCH.
          - exact ECFG.
          - rewrite EAL. lia.
          - rewrite EAL. clear - HAT TR; lia. }
        destruct (ag_frame_split PS m2 (q - 32) j s0 ra FR2) as (j0 & j1 & FRa & FRb & FRc).
        replace (q - 32 + 15) with (q - 17) in FRb by lia. replace (q - 32 + 16) with (q - 16) in FRc by lia.
        eapply (GzGetcReadCallP.gzgetc_read_callP RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                  rclientS gz_defrep gz_infrep GZREAD_DEPTH_S GZ_RHEAP_BELOW GZ_SCHED_BELOW TLSB0 GZ_RPRES_CLIENT
                  GZ_RCLIENT_ABOVE BMAPIN GZ_PRELRO_ABOVE HGREAD f sf 8 8 (gz_blks g1) _ m2 st1 d1 LB LBL1
                  (Z_to_bv 64 (AddrPS.f_gzgetc + 92)) (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' (Z_to_bv 64 p) s1
                  (Z_to_bv 64 p) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F1 fc1 lo B q p g1
                  j0 j1 s0 ra _ HD0 CPR SPR HSPB USPK FRa FRb FRc HP0 REP2 (ag_in_heap_app _ _ LB _ IH2) Hz1
                  (conj Hrh1 (conj HWQ1 (conj HWU1 (conj Hmsg1 (conj HWB1 (conj Hcopy1 (conj Hea1 (conj Hbnd1 Hzl1))))))))
                  (GzGetcReadCallP.gzgetc_glue_f2s g d d1 Hdp ESYS EER) Hf Hsf RLr (fun a kept H => proj2 H)).
        intros res d2 st2 m3 LBL2 F2 fc2 c0 c1 c2 e2 e3 e4 e5 e6 e7 c3 c4 c5 c6 j1' CP2 LK2 HP2 BB2 MK2 FR2a FR2b
               FR2c (kept & RR) SC3 CF3 OK2.
        exists c0, c1, c2, (Z_to_bv 64 (match fst res with b :: _ => b | [] => -1 end)), e2, e3, e4, e5, e6, e7,
               c3, c4, c5, c6, F2, fc2, m3, LBL2.
        split; [reflexivity|].
        pose proof CP2 as ((MI3 & _) & _).
        pose proof (ag_cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP1 CP2) as CP12.
        split.
        { refine (GzDpostSeqP.gz_call_post_seq_wf PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                    prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT GZGETC_DEPTH_S
                    GzRdOpsP.GZGETC_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 32)) tp fc fc2 lo B
                    m1 m3 m3 _ _ st2 d2 LBL2 PRE _ _ WM CP12 _ (Frame.wmono_refl _ _) MI3 _ _).
          - rewrite USP, USPK. lia.
          - intros x H1 _. rewrite USP, USPK in H1.
            apply (GzErrNullP.munch1w m m1 (q - 32) q x MU). lia.
          - intros x _ _. reflexivity.
          - rewrite USP, USPK.
            assert (FRall : rw_cells PS m3 (q - 32) [CB 15 j0; CB 1 [j1']; C8 s0; C8 ra]).
            { apply (proj2 (rw_cells_app PS m3 (q - 32) [CB 15 j0] _)). split; [exact FR2a|].
              cbn [cells_size csize]. replace (q - 32 + Z.of_nat (15 + 0)) with (q - 17) by lia.
              apply (proj2 (rw_cells_app PS m3 (q - 17) [CB 1 [j1']] _)). split; [exact FR2b|].
              cbn [cells_size csize]. replace (q - 17 + Z.of_nat (1 + 0)) with (q - 16) by lia. exact FR2c. }
            pose proof (Frame.stk_of_rw_cells PS _ _ _ FRall) as SK. cbn [cells_size csize] in SK.
            replace (q - 32 + Z.of_nat (15 + (1 + (8 + (8 + 0))))) with q in SK by lia. exact SK.
          - intros a [H|[H|H]].
            + left. left. exact (ag_errx_fp _ p g a HNDb H).
            + left. left.
              exact (GzFpKeepP.gzfp_keep_err0 RHEAP lbl_relS bmapS GZ_BMAP_LOOKUP GZ_RHEAP_NODUP d d1 LB LBL LBL1 st1 m2
                       p g None a HLREL LR2 RH2 (GzGetcErrCallP.in_heap_lbl bmapS BMAPIN _ LB LBL g Hin) IH2 LK1 ELK H).
            + right. rewrite USP, USPK. unfold GzReadP.in_buf in H. lia. }
        split.
        { apply (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS GZ_BMAP_KEEP GZ_RHEAP_NODUP d d1 d2 LB LBL LBL1 LBL2
                   st1 m2 HLREL LR2 RH2 LK1 LK2).
          intros x e E0 E2. apply (OK2 x e); [| exact E2].
          rewrite EAL. destruct HIDS as (LT0 & _). rewrite Forall_forall in LT0.
          exact (LT0 _ (GzKeepSeqP.lookup_some_mem_k _ x e E0)). }
        unfold GzRdOpsP.rdo_hpostWRK. cbn [fst snd].
        destruct HP2 as ((REP3 & RH3) & WQ3 & UI3 & CO3).
        destruct RR as ((_ & RDW3) & BY3).
        split; [exact (conj REP3 (conj RH3 (conj RDW3 CO3)))|].
        destruct (fst res) as [|b r] eqn:EF; [lia|].
        inversion BY3 as [|x l Hb _]. lia.
    -  
      assert (Hh1 : 0 < gz_have g1) by (change (gz_have g1) with (gz_have g); lia).
      apply GzRdOpsNrP.nr_implM with (r := (GzRdOpsM.gz_out_at g1 (gz_next g1), GzRdOpsM.gz_take1 g1)).
      { unfold kA. cbv beta. replace (gz_have g1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
      pose proof REP2 as REP2'. unfold gzrep in REP2'.
      destruct REP2' as (pa' & ma' & ia' & oa' & nx' & st0' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pd1 & pd2
                         & zr1' & zr2' & Hs' & Hc' & L1' & L2' & L3' & L4' & Hrg' & Hrest' & Hbf' & Hmw' & Hap').
      pose proof Hrh1 as (Hm1 & _ & Hbuf1 & Hh01 & Hnx1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsize1 & _).
      specialize (Hnx1 Hh1).
      assert (HBY1 : gz_bytes_ok g1).
      { destruct Hrg' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HB & _).
        exact HB. }
      pose proof (GzRdOpsMF.take1_byte g1 Hrh1 HBY1 Hh1) as BY.
      destruct Hs' as (kS1 & LkS1 & AkS1 & SkS1).
      pose proof IH2 as (HNDb1 & HINb1 & HIDb1).
      assert (ISELF1 : In (gz_self g1) (gz_blks g1)) by (unfold gz_blks; cbn [app]; left; reflexivity).
      destruct (HINb1 _ ISELF1) as (kS1' & LkS1' & IkS1). rewrite LkS1 in LkS1'. injection LkS1' as <-.
      destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m2 kS1 RH2 (in_or_app _ _ _ (or_intror IkS1))) as (BT0 & BT1 & BT2).
      assert (OWN : forall b, In b (GzStateP.gz_owned g1) -> In b (gz_blks g1)).
      { intros b Hb. unfold GzStateP.gz_owned, gz_blks in Hb. cbn [app tl] in Hb.
        unfold gz_blks. cbn [app]. right. exact Hb. }
      assert (Hsz0 : 0 < gz_size g1) by lia.
      destruct Hbuf1 as [(Hz0 & _ & _)|(_ & bi & ii & bo & oo & Hin0 & Hli & Hout & Hlo)]; [lia|].
      destruct Hrest' as (Hpb & Hpc & Hmsg' & Hbo & Hstrm).
      assert (HB1 : GzStateP.gz_bufs g1 = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
      destruct (Hbo HB1) as [_ HBO]. rewrite Hout in HBO.
      unfold gz_out_live in HBO. rewrite Hm1, Z.eqb_refl in HBO.
      replace (0 <? gz_have g1) with true in HBO by (symmetry; apply Z.ltb_lt; exact Hh1). cbn [fst snd] in HBO.
      pose proof (rdk_live_byte PS m2 _ bo oo oa' (gz_next g1) (gz_have g1) HBO Hh1) as HBT.
      destruct HBO as ((kO & LkO & AkO & SkO) & _ & _ & _).
      pose proof (GzStateP.in_owned_out g1 bo oo Hout) as IOo.
      destruct (HINb1 _ (OWN _ IOo)) as (kO' & LkO' & IkO). rewrite LkO in LkO'. injection LkO' as <-.
      destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m2 kO RH2 (in_or_app _ _ _ (or_intror IkO))) as (BO0 & BO1 & BO2).
      pose proof (Hap' bo kO IOo LkO) as APo. rewrite AkS1 in *.
      assert (HNL : GzStateP.gz_next_live g1 = true).
      { unfold GzStateP.gz_next_live, GzStateP.gz_rd. rewrite Hm1, Z.eqb_refl. apply Z.ltb_lt. exact Hh1. }
      assert (HV1 : 0 < gz_have g1 < 2 ^ 31) by (clear - Hh1 Hnx1 Hsize1; lia).
      assert (OA0 : 0 <= oa' + gz_next g1) by (clear - AkO BO0 BO1 BO2 Hnx1; lia).
      assert (OAP : oa' + gz_next g1 + 1 <= p \/ p + 248 <= oa' + gz_next g1)
        by (clear - APo AkO SkO SkS1 Hnx1 Hh1 Hlo Hli BO0 BO1 BO2; lia).
      assert (OAL : oa' + gz_next g1 + 1 <= lo) by (clear - AkO SkO Hnx1 Hh1 Hlo Hli BO0 BO1 BO2 HATOP; lia).
      apply (GzGetcMachP.gzgetc_fast60_machine (Z_to_bv 64 (AddrPS.f_gzgetc + 92)) gp tp t0' t1' t2' (Z_to_bv 64 p) s1
               b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F1 fc1 m2 q lo p g1
               pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pd1 pd2 zr1' zr2'
               (Z_to_bv 8 (nth (Z.to_nat (gz_next g1)) oo 0)) j s0 ra _
               P0 Hm1 HV1 Hc' L1' L2' L3' L4' HNL HBT OA0 OAP FR2 STK2 LOQ SPR P248 OAL MI2).
      intros m' c1 c2 c3 c4 MU2 WM2 MI' ST' C0 C4 C16 C24 CB.
      clear APo.
      exists t0', t1', t2', c1, c2, c3, c4, b5, b6, b7, t3', t4', t5', t6', F1, fc1, m', LBL1.
      assert (EB : bv_unsigned (Z_to_bv 8 (nth (Z.to_nat (gz_next g1)) oo 0)) = GzRdOpsM.gz_out_at g1 (gz_next g1)).
      { unfold GzRdOpsM.gz_out_at in *. rewrite Hout in *. rewrite Z_to_bv_unsigned.
        unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact BY. }
      split; [rewrite EB; reflexivity|].
      split.
      { refine (GzDpostSeqP.gz_call_post_seq_wf PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                  GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT GZGETC_DEPTH_S
                  GzRdOpsP.GZGETC_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 32)) tp fc fc1 lo B
                  m1 m2 m' _ _ st1 d1 LBL1 PRE _ _ WM CP1 _ WM2 MI' _ _).
        - rewrite USP, USPK. lia.
        - intros x H1 _. rewrite USP, USPK in H1.
          apply (GzErrNullP.munch1w m m1 (q - 32) q x MU). lia.
        - intros x H1 H2. rewrite USP, USPK in H1.
          apply (GzErrNullP.munch2w m2 m' (q - 32) q p (p + 24) x MU2 H1).
          intros H3. apply H2. split; [left; left; clear - H3; lia|].
          exists kS1. split; [exact (in_or_app _ _ _ (or_intror IkS1))| clear - H3 AkS1 SkS1; lia].
        - rewrite USP, USPK. exact (proj2 (Frame.stk_split PS m' lo (q - 32) q ST' ltac:(lia))).
        - intros a H. left. left. exact (ag_errx_fp _ p g a HNDb H). }
      split; [exact LK1|].
      unfold GzRdOpsP.rdo_hpostWRK. cbn [fst snd].
      rewrite (swrap32_small (gz_have g1)) in C0 by lia.
      replace (gz_have g1 + -1) with (gz_have g1 - 1) in C0 by lia.
      assert (AGM : forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp (bmapS (DState.d_blocks d1) LBL1)
                                                    (GzStateP.gz_owned g1) a) ->
                      ~ GzStateP.gz_state_w p a -> m' (wa a) = m2 (wa a)).
      { intros a Ha Hw.
        assert (A0 : 0 <= a < ATOP).
        { destruct Ha as [Ha|(b & k & Ib & Lb & Hk)]; [clear - Ha BT0 BT2 SkS1; lia|].
          destruct (HINb1 _ (OWN _ Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
          destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m2 k RH2 (in_or_app _ _ _ (or_intror Ik))) as (K0 & K1 & K2).
          clear - Hk K0 K1 K2; lia. }
        assert (A64 : 0 <= a < 2 ^ 64) by (clear - A0 HA1; lia).
        assert (WA : bv_unsigned (wa a) = a) by (rewrite Mem.wa_unsigned by (clear - A64; lia); reflexivity).
        apply (GzErrNullP.munch2w m2 m' (q - 32) q p (p + 24) (wa a) MU2); rewrite WA; [clear - A0 HATOP LOQ; lia|].
        intros H. apply Hw. unfold GzStateP.gz_state_w. left. clear - H; lia. }
      split.
      { split.
        - unfold GzReadP.rep.
          exact (rdk_rep_take1 PS gz_defrep gz_infrep m2 m' _ p g1 pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no'
                   ao' pd1 pd2 zr1' zr2' FDH FIH (ex_intro _ kS1 (conj LkS1 (conj AkS1 SkS1))) L1' L2' L3' L4' Hrg'
                   (conj Hpb (conj Hpc (conj Hmsg' (conj Hbo Hstrm)))) Hbf' Hmw' Hap' Hm1 Hh1 WM2 AGM C0 C4 C16 C24).
        - split; [exact (GzRdOpsMF.take1_rhinv g1 Hrh1 Hh1)|].
          split; [exact (GzRdOpsMF.take1_rdW g1 (conj HWB1 (conj HWQ1 HWU1)))| exact (GzRdOpsMF.take1_copy g1 Hcopy1)]. }
      lia.
  Qed.
End WA.
