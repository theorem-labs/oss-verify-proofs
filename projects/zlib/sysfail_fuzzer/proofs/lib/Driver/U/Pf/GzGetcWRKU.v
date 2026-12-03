(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzReadRun GzRdOpsMF GzBoundS GzReadRunW2 GzRdSFuel GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBytesS GzBytesL GzBytesLC GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzFpKeepP GzLkeepSeqP GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW GzReadPW2 GzRdOpsP GzDpostSeqP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A40_bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzRdOpsSU GzReadSUW GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorNullU GzRdOpsNrSU GzGetcWalkU GzGetcReadCallU GzGetcErrCallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg DUSImgFacts.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SB := AddrUS.d_fabsent.
#[local] Abbreviation PS := DUSImg.psegsUS.
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation RBc := (GzBytesL.RB GzBytesLC.WBc).

 
Local Definition hide (P : Prop) : Prop := P.
Local Ltac hideH H := let T := type of H in change (hide T) in H.
Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

 
Lemma rdu_frame_split : forall segs (m : mem) A j (a b : word),
  rw_cells segs m A [CB 16 j; C8 a; C8 b] ->
  exists j0 j1, rw_cells segs m A [CB 15 j0] /\ rw_cells segs m (A + 15) [CB 1 [j1]] /\ rw_cells segs m (A + 16) [C8 a; C8 b].
Proof.
  intros segs m A j a b H.
  pose proof H as [[[Hl _] _] _]. cbn in Hl.
  pose proof (rw_cells_split_CB segs m A [] 16 j [C8 a; C8 b] [15; 1]%nat H eq_refl) as H2.
  cbn [app mk_CB_cells] in H2.
  destruct (skipn 15 j) as [|x r] eqn:E.
  { pose proof (skipn_length 15 j) as SL. rewrite E in SL. cbn in SL. lia. }
  cbn [firstn] in H2.
  exists (firstn 15 j), x.
  pose proof (proj1 (rw_cells_app segs m A [CB 15 (firstn 15 j)] _) H2) as [Ha Hr].
  cbn [cells_size csize] in Hr. replace (A + Z.of_nat (15 + 0)) with (A + 15) in Hr by lia.
  pose proof (proj1 (rw_cells_app segs m (A + 15) [CB 1 [x]] _) Hr) as [Hb Hc].
  cbn [cells_size csize] in Hc. replace (A + 15 + Z.of_nat (1 + 0)) with (A + 16) in Hc by lia.
  exact (conj Ha (conj Hb Hc)).
Qed.

 
Lemma rdu_c1_cb1 : forall segs (m : mem) A b, rw_cells segs m A [C1 b] -> rw_cells segs m A [CB 1 [b]].
Proof. intros segs m A b [[_ HB] HW]. split; [split; [cbn; repeat constructor| exact HB]| exact HW]. Qed.

 
Lemma rdu_take1_split : forall segs (m : mem) p g bp pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells segs m p (GzGetcWalkU.cells_take1 g bp pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells segs m p [C4 (Z_to_bv 64 (gz_have g - 1))] /\
  rw_cells segs m (p + 4) [CB 4 pad1; C8 (Z_to_bv 64 (bp + 1))] /\
  rw_cells segs m (p + 16) [C8 (Z_to_bv 64 (gz_pos g + 1))] /\
  rw_cells segs m (p + 24) (skipn 4 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
Proof.
  intros until zr2. intros H. unfold GzGetcWalkU.cells_take1, c4, c8 in H.
  change ([C4 (Z_to_bv 64 (gz_have g - 1)); CB 4 pad1; C8 (Z_to_bv 64 (bp + 1)); C8 (Z_to_bv 64 (gz_pos g + 1))]
          ++ skipn 4 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
    with ([C4 (Z_to_bv 64 (gz_have g - 1))] ++ ([CB 4 pad1; C8 (Z_to_bv 64 (bp + 1))]
          ++ ([C8 (Z_to_bv 64 (gz_pos g + 1))]
          ++ skipn 4 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))) in H.
  destruct (proj1 (rw_cells_app segs m p _ _) H) as [H0 H1].
  cbn [cells_size csize] in H1. replace (p + Z.of_nat (4 + 0)) with (p + 4) in H1 by lia.
  destruct (proj1 (rw_cells_app segs m (p + 4) _ _) H1) as [H2 H3].
  cbn [cells_size csize] in H3. replace (p + 4 + Z.of_nat (4 + (8 + 0))) with (p + 16) in H3 by lia.
  destruct (proj1 (rw_cells_app segs m (p + 16) _ _) H3) as [H4 H5].
  cbn [cells_size csize] in H5. replace (p + 16 + Z.of_nat (8 + 0)) with (p + 24) in H5 by lia.
  exact (conj H0 (conj H2 (conj H4 H5))).
Qed.

 
Lemma rdu_munch3w : forall (m m' : mem) l1 h1 p (x : word),
  Frame.munch [(l1, h1); (p, p + 4); (p + 8, p + 24)] m m' ->
  ~ (l1 <= bv_unsigned x < h1) -> ~ (p <= bv_unsigned x < p + 24) -> m' x = m x.
Proof. intros m m' l1 h1 p x MU H1 H2. apply MU. cbn [Frame.outside]. repeat split; try exact I; lia. Qed.

 
Lemma rdu_read_runL_bytes : forall (n j : Z) (own : list N) (R : list Z * gzst -> list N -> Prop) (f sf : nat) (len : Z)
    (g : gzst), RBc g ->
  GzRunFacts.gz_runL n j ZHooksD.G0
    (fun hk => GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                 hk f sf f len g) own R ->
  GzRunFacts.gz_runL n j ZHooksD.G0
    (fun hk => GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                 hk f sf f len g) own (fun a kept => R a kept /\ Forall (fun b => 0 <= b < 256) (fst a)).
Proof.
  intros n j own R f sf len g HB H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & HR).
  pose proof (S_A40_bytes.read40 f f sf f len g HB gh a gh' (proj1 (proj2 SW)) E) as ((BY & _) & _).
  exists a, gh', es.
  split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|]. split; [exact T|].
  split; [exact N|]. split; [exact Q|]. split; [exact P|]. split; [exact SW'|]. exact (conj HR BY).
Qed.

Lemma rdu_rbc_of : forall g, gz_bytes_ok g -> GzReadRun.gz_rdWB g -> GzReadM.gz_rhinv g -> RBc g.
Proof.
  intros g GB WB RH. split; [exact GB|]. split; [intros z st E; exact (proj1 WB z st E)|].
  pose proof (GzReadM.gz_rhinv_want g RH) as [[W1 W2] S2].
  destruct RH as (_ & _ & B & _).
  destruct B as [(S0 & I0 & _)|(Hp & bi & ii & bo & oo & Hi & Li & _)].
  - refine (conj _ (conj _ _)); [lia| lia|]. unfold GzBytesL.inlen_ok. rewrite I0. exact Logic.I.
  - refine (conj _ (conj _ _)); [lia| lia|]. unfold GzBytesL.inlen_ok. rewrite Hi. lia.
Qed.

Lemma rdu_rbc_errmsg0 : forall g, RBc g -> RBc (gz_set_errmsg Z_OK GzNoMsg g).
Proof.
  intros g [GB SB0]. split; [apply GzBytesS.gz_bytes_ok_set_errmsg; [exact GB| exact Logic.I]|].
  apply (GzBytesL.sb_eq _ g); [reflexivity| reflexivity| reflexivity| reflexivity| exact SB0].
Qed.

 
Lemma rdu_munch2h : forall (m m' : mem) p (x : word),
  Frame.munch [(p, p + 4); (p + 8, p + 24)] m m' -> ~ (p <= bv_unsigned x < p + 24) -> m' x = m x.
Proof. intros m m' p x MU H. apply MU. cbn [Frame.outside]. repeat split; try exact I; lia. Qed.

 
Definition kAU (f sf : nat) (g1 : gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  if negb (gz_have g1 =? 0) then ZIface.sret (GzRdOpsM.gz_out_at g1 (gz_next g1), GzRdOpsM.gz_take1 g1)
  else ZIface.sbind
         (GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
            hk f sf f 1 g1)
         (fun r => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end).

Lemma rdu_err0 : forall g alloc, gz_error_m g Z_OK None alloc = gz_set_errmsg Z_OK GzNoMsg g.
Proof. intros g alloc. reflexivity. Qed.

Lemma rdu_rhinv0 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_errmsg Z_OK GzNoMsg g).
Proof.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
          (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj (or_introl eq_refl) H19)))))))))))))))))).
Qed.

Lemma rdu_kA_runL : forall (f sf : nat) g alloc,
  GzReadRunW2.gz_read_runW2_stmt -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g -> gz_bytes_ok g ->
  GzRunFacts.gz_runL 8 8 ZHooksD.G0 (kAU f sf (gz_error_m g Z_OK None alloc)) (gz_blks (gz_error_m g Z_OK None alloc))
    (fun _ _ => True).
Proof.
  intros f sf g alloc RW RH WD BY. rewrite rdu_err0.
  unfold kAU. destruct (gz_have (gz_set_errmsg Z_OK GzNoMsg g) =? 0) eqn:EH; cbn [negb].
  - refine (GzRunFacts.gz_runL_bind 8 8 0 0 ZHooksD.G0 _
              (fun r hk => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end)
              _ _ (fun _ _ => True) ltac:(lia)
              (rdu_read_runL_bytes 8 8 _ _ f sf 1 _
                 (rdu_rbc_errmsg0 g (rdu_rbc_of g BY (proj1 WD) RH))
                 (RW _ f sf 1 ltac:(lia) (conj (rdu_rhinv0 g RH) (fun _ => eq_refl)) WD)) _).
    intros a kept _. destruct (fst a) as [|b r]; apply GzRunFacts.gz_runL_ret; first [lia | exact I].
  - apply GzRunFacts.gz_runL_ret; first [lia | exact I].
Qed.

Lemma rdu_kA_lfr : forall (f sf : nat) g1, GzRunFacts.gz_lfr ZHooksD.G0 (kAU f sf g1).
Proof.
  intros f sf g1. unfold kAU.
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

Lemma rdu_msg_owned : forall g bm, gz_msg_freed g = Some bm -> In bm (gz_owned g).
Proof.
  intros g bm F. unfold gz_msg_freed in F. destruct (gz_msg g) as [|bm' sm] eqn:EM; [discriminate|].
  destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection F as <-.
  unfold gz_owned, gz_blks. rewrite EM. cbn [tl app]. right. rewrite !in_app_iff. cbn. intuition.
Qed.

Lemma rdu_errx_fp : forall (L : N -> option block) p g a, NoDup (gz_blks g) ->
  GzOpenS.gz_error_x L p g a -> gzfp L p g a.
Proof.
  intros L p g a ND [H|[H|(bm & F & (b & k & Hb & Lb & Hk))]]; [left; lia| left; lia|].
  destruct Hb as [<-|[]]. right. exists bm, k. split; [|split; [| split; [exact Lb| exact Hk]]].
  - change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (rdu_msg_owned g bm F).
  - intros E. apply NoDup_ListNoDup in ND. change (gz_blks g) with (gz_self g :: gz_owned g) in ND.
    apply NoDup_cons_iff in ND as [NI _].
    apply NI. rewrite <- E. exact (rdu_msg_owned g bm F).
Qed.

Lemma rdu_errx_blks : forall (L : N -> option block) (LB : list block) p g a,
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
    { change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (rdu_msg_owned g bm F). }
    destruct (IN _ IB) as (k' & Lk' & Ik'). rewrite Lb in Lk'. injection Lk' as <-.
    exists k. split; [exact Ik'| exact Hk].
Qed.

Lemma rdu_in_heap_app : forall L g LB LBL, gz_in_heap L g LBL -> gz_in_heap L g (LB ++ LBL).
Proof.
  intros L g LB LBL (ND & IN & ID). split; [exact ND|]. split; [|exact ID].
  intros b Hb. destruct (IN b Hb) as (k & Lk & Ik). exists k. split; [exact Lk| apply in_or_app; right; exact Ik].
Qed.

Local Ltac peel_conj H :=
  lazymatch type of H with
  | ?A /\ ?B => split; [first [exact (proj1 H) | cbn; left; reflexivity]
                       | let H2 := fresh "H" in pose proof (proj2 H) as H2; peel_conj H2]
  | _ => first [exact H | cbn; left; reflexivity]
  end.

 
Lemma rdu_glue_hpre : forall g,
  GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
  /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
  /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
  /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0)
  /\ GzBoundS.gz_bndU g ->
  let g1 := gz_set_errmsg Z_OK GzNoMsg g in
  GzReadM.gz_rhinv g1 /\ GzReadRun.gz_wq g1 /\ GzReadRun.gz_ui g1 /\ GzReadRun.gz_msgok g1 /\ GzReadRun.gz_rdWB g1
  /\ (GzStateS.gz_how g1 = GzStateS.COPY -> GzStateS.gz_avail_in g1 = 0)
  /\ (GzStateS.gz_how g1 <> GzStateS.COPY -> GzStateS.gz_eof g1 <> 0 -> GzStateS.gz_again g1 = 0 \/ GzStateS.gz_avail_in g1 = 0)
  /\ (GzStateS.gz_size g1 = 0 -> GzStateS.gz_how g1 = GzStateS.LOOK /\ GzStateS.gz_again g1 = 0)
  /\ GzBoundS.gz_bndU g1.
Proof.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) g1.
  split; [unfold GzReadM.gz_rhinv in H1 |- *; peel_conj H1|].
  split; [exact H2|]. split; [exact H3|]. split; [intros _; reflexivity|].
  split; [exact H5|]. split; [exact H6|]. split; [exact H7|]. split; [exact H8| exact H9].
Qed.

Lemma rdu_glue_f2s : forall g d d1, GzReadPW2.rd_f2s g d ->
  DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
  DslZlibS.zt_errno (DState.d_t d1) = DslZlibS.zt_errno (DState.d_t d) ->
  GzReadPW2.rd_f2s (gz_set_errmsg Z_OK GzNoMsg g) d1.
Proof.
  intros g d d1 (F2 & SW & ER) E EE. unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2 in *. rewrite E, EE.
  split; [exact F2|]. split; [exact SW| exact ER].
Qed.



#[local] Strategy expand [GzRdSFuel.GZ_RD_SFUEL].
Lemma rdu_sfuel_errmsg : forall g sf, (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
  (GzRdSFuel.GZ_RD_SFUEL (gz_set_errmsg Z_OK GzNoMsg g) <= sf)%nat.
Proof. intros g sf H. unfold GzRdSFuel.GZ_RD_SFUEL in *. exact H. Qed.

Section W.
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
  Variable GZGETC_DEPTH_SU : Z.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variables GZREAD_DEPTH_SU GZERROR_STACK_SU : Z.
  Hypothesis HD0 : 0 <= GZREAD_DEPTH_SU.
  Hypothesis HE0 : 0 <= GZERROR_STACK_SU.
  Hypothesis HDG : 32 + Z.max GZREAD_DEPTH_SU GZERROR_STACK_SU <= GZGETC_DEPTH_SU.
  Hypothesis RPRES_REFL : forall LB sp X m, rpresS LB sp X m m.
  Hypothesis BMAPIN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc PS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
   
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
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
  Hypothesis GZ_RPRES_SHIFT : @GzDpostSeqP.GZ_RPRES_SHIFT rc rpresS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME PS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME PS gz_infrep.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT PS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_ABOVE : forall m1 m2 : mem, prelro0S m1 -> (forall x : word, bv_unsigned x < ATOP -> m2 x = m1 x) ->
    prelro0S m2.
  Hypothesis HGREAD : @GzReadSUW.gz_read_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS bmapS gz_defrep gz_infrep GZREAD_DEPTH_SU.
  Hypothesis HGERR : @GzOpenSU.gz_error_spec_sU_stmtD rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_SU.
  Hypothesis RUNW2 : GzReadRunW2.gz_read_runW2_stmt.
   
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SB RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SB sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Lemma rdu_cpost_trans : forall (sp tp : word) (LB LBL LBL1 LBL2 : list block) (X1 X2 : Z -> Prop) (lo B : Z)
      (m m1 m2 : mem) (st1 st2 : PState) (d1 d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (fc1 fc2 : bv 32),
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

  

  Lemma gzgetc_W2_again_U : forall (p : Z) (g : gzst) (f sf : nat),
    (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat -> gz_again g <> 0 ->
    @GzRdOpsP.rdo_contractKD rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
      gz_defrep gz_infrep _ (GzRdOpsP.rd_file_ok g) GZGETC_DEPTH_SU GzRdOpsP.GZGETC_TICKS_W AddrUS.f_gzgetc
      (fun hk => GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                   (@GzReadFuel.rd_decomp strerr f) hk f sf f g)
      fst p g (GzRdOpsP.no_args3 p)
      (fun g0 => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g0 /\ GzReadRun.gz_rdW g0 /\ GzReadRun.gz_msgok g0
         /\ (GzStateS.gz_how g0 = GzStateS.COPY -> GzStateS.gz_avail_in g0 = 0)
         /\ (GzStateS.gz_how g0 <> GzStateS.COPY -> GzStateS.gz_eof g0 <> 0 -> GzStateS.gz_again g0 = 0
               \/ GzStateS.gz_avail_in g0 = 0)
         /\ (GzStateS.gz_size g0 = 0 -> GzStateS.gz_how g0 = GzStateS.LOOK /\ GzStateS.gz_again g0 = 0)
         /\ GzBoundS.gz_bndU g0)
      (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf
      (fun res m L m' L' => GzRdOpsP.rdo_hpostWRK PS gz_defrep gz_infrep snd p res m L m' L' /\ -1 <= fst res <= 255).
  Proof.
    assert (HDR : 32 + GZREAD_DEPTH_SU <= GZGETC_DEPTH_SU)
      by (pose proof (Z.le_max_l GZREAD_DEPTH_SU GZERROR_STACK_SU); lia).
    assert (HDE : 32 + GZERROR_STACK_SU <= GZGETC_DEPTH_SU)
      by (pose proof (Z.le_max_r GZREAD_DEPTH_SU GZERROR_STACK_SU); lia).
    hideH HDG.
    intros p g f sf Hf Hsf AG.
    unfold GzRdOpsP.rdo_contractKD, GzRdOpsP.rdo_contractXD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Ha0 Hpre Hrep Hin Hh Hdp Hxp _.
    destruct Hh as (HPU & Hrh & Hrdw & Hmsg & Hcopy & Hea & Hzl & Hbnd).
    unfold GzRdOpsP.no_args3 in Ha0.
    pose proof HPU as (Hp0 & Hp8).
    pose proof Hrdw as (HWB & HWQ & HWU).
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (Hm & _ & _ & Hh0 & Hnx & _ & _ & _ & Hag01 & _ & _ & _ & _ & _ & Hsize & _).
    assert (Ag1 : gz_again g = 1) by (destruct Hag01; [exfalso; exact (AG H)| exact H]).
    assert (HHV : gz_have g < 2 ^ 31).
    { destruct (Z.eq_dec (gz_have g) 0) as [H0|H0]; [lia|]. pose proof (Hnx ltac:(lia)). lia. }
    clear Hag01 Hnx Hsize. hideH AG.
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & L1 & L2 & L3 & L4 & Hrg & Hrest & Hbf & Hmw & Hap).
    assert (HBY : gz_bytes_ok g).
    { destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HB & _).
      exact HB. }
    hideH Hcopy. hideH Hea. hideH Hbf. hideH Hmw. hideH Hrest. hideH Hap. hideH Hbnd. hideH Hzl.
    assert (EA : (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) = false).
    { replace (gz_again g =? 0) with false by (rewrite Ag1; reflexivity). rewrite andb_false_r. reflexivity. }
     
    apply (GzErrorNullU.zliftS_run_eq _
             (fun hk => ZIface.sbind (GzRdOpsM.gz_again_clear (@GzErrorS.gz_error_h) hk g) (fun g1 => kAU f sf g1 hk))).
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
    hideH HND. hideH HAUX. hideH HSYS. hideH HTPv. hideH HERRP. hideH HSCH. hideH HBRK. hideH HFRM. hideH HB47.
    hideH HPRL. hideH HLOC. hideH HS32. hideH HCFG. hideH HRA.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    destruct Hs as (kS & LkS & AkS & SkS).
    pose proof Hin as (HNDb & HINb & HIDb).
    assert (ISELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn [app]; left; reflexivity).
    destruct (HINb _ ISELF) as (kS' & LkS' & IkS). rewrite LkS in LkS'. injection LkS' as <-.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kS HRH IkS) as (BS0 & BS1 & BS2).
    assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
    assert (LOQ : lo <= q - 32) by lia.
    assert (P248 : p + 248 <= lo) by lia.
    assert (HP0 : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
    assert (GFP : forall a, GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a -> 0 <= a < ATOP).
    { intros a [Ha|(b & k & Ib & Nb & Lb & Hk)]; [lia|].
      destruct (HINb _ Ib) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH Ik) as (K0 & K1 & K2). lia. }
    assert (S16 : (q - 32) mod 16 = 0).
    { rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact HSP16. }
    hideH HSP16. hideH Hp8. hideH S16.
    assert (TE : GzOpenS.GZERROR_TICKS <= GzRdOpsP.GZGETC_TICKS_W) by (vm_compute; discriminate).
    assert (TG0 : 0 <= GzRdOpsP.GZGETC_TICKS_W) by (vm_compute; discriminate).
    assert (TR : GzReadPW2.GZREAD_TICKS_W <= GzRdOpsP.GZGETC_TICKS_W) by (vm_compute; discriminate).
    assert (TW : 0 <= GzReadPW2.GZREAD_TICKS_W) by (vm_compute; discriminate).
     
    to_evtP.
    apply (GzGetcWalkU.gzgetc_prefix_U ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
             t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha0 HPU Hm
             (rdk_ranges_err g Hrg) (or_intror Ag1) ltac:(lia) EA Hc L1 L2 L3 L4 HSTK LOQ SPR P248 HMI).
    intros m1 jk1 a2' a3' MU WM MI1 ST1 FR1 Hc1.
    apply (GzGetcWalkU.gzgetc_againN_U ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a2' a3' a4 a5 a6
             a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1
             pad2 zr1 zr2 _ Hm Ag1 Hc1 L1 L2 L3 L4).
    intros a1'.
    apply evt_done.
     
    assert (REP1 : GzStateP.gzrep PS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d) LBL) p g).
    { apply (GzStateP.gzrep_agree PS gz_defrep gz_infrep m m1 _ _ p g FDH FIH Hrep WM).
      - intros b _. reflexivity.
      - intros a Ha. pose proof (GFP a Ha) as A0.
        apply (GzErrorNullU.munch1w m m1 (q - 32) q (wa a) MU). rewrite Mem.wa_unsigned by lia. lia. }
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m m1)
      by (rewrite USP; exact MU).
     
    eapply (GzGetcErrCallU.gzgetc_again_callU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
              rclientS str_out gz_defrep gz_infrep GZERROR_STACK_SU GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME
              GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE BMAPIN HGERR
              (kAU f sf) 8 8 gz_blks (fun _ _ _ => True) GZGETC_DEPTH_SU GzRdOpsP.GZGETC_TICKS_W m m1 st d LB LBL
              ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B q p g [CB 16 jk1; C8 s0; C8 ra] _
              PRE SPR HE0 ltac:(lia) TE USPK MU WM MI1 ST1 FR1 eq_refl HP0 HPU REP1 Hin Hrh Hmsg AG
              (proj1 (proj2 Hdp))
              (fun g1 kept H => match H with conj _ (ex_intro _ alloc E) =>
                 eq_ind_r (fun g2 => GzRunFacts.gz_runL 8 8 ZHooksD.G0 (kAU f sf g2) (gz_blks g2) (fun _ _ => True))
                   (rdu_kA_runL f sf g alloc RUNW2 Hrh Hrdw HBY) E end)
              (fun g1 => rdu_kA_lfr f sf g1)).
    intros d1 st1 m2 LBL1 F1 fc1 t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' FREG CP1 BK1 LK1 ELK REP2 IH2 FR2
           ESCH ECFG ESYS EAL EER.
    pose proof CP1 as ((MI2 & STK2 & AUX2 & RH2 & LR2 & RP2 & SC2 & ER2 & SCH2 & LV2) & XP2 & ND2 & IDS2).
    rewrite USPK in STK2.
    pose proof (rdu_glue_hpre g
                  (conj Hrh (conj HWQ (conj HWU (conj Hmsg (conj HWB (conj Hcopy (conj Hea (conj Hzl Hbnd))))))))) as GL.
    cbv zeta in GL.
    set (g1 := gz_set_errmsg Z_OK GzNoMsg g) in *.
    destruct GL as (Hrh1 & HWQ1 & HWU1 & Hmsg1 & HWB1 & Hcopy1 & Hea1 & Hzl1 & Hbnd1).
    hideH Hcopy1. hideH Hea1. hideH Hzl1. hideH FREG. hideH BK1. hideH ELK. hideH AUX2. hideH RP2. hideH SC2.
    hideH ER2. hideH SCH2. hideH LV2. hideH XP2. hideH ND2. hideH IDS2.
    destruct (Z.eq_dec (gz_have g) 0) as [Hz|Hz].
    -  
      assert (Hz1 : gz_have g1 = 0) by exact Hz.
      pose (Mr := fun hk : ZHooksS.gzhooks ZHooksS.zgS => ZIface.sbind
                    (GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                       (@GzReadFuel.rd_decomp strerr f) hk f sf f 1 g1)
                    (fun r => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end)).
      apply (GzErrorNullU.zliftS_run_eq _ Mr).
      { unfold kAU, Mr. rewrite Hz1. reflexivity. }
       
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
      { exact (rdu_read_runL_bytes 8 8 (gz_blks g1) (GzReadRun.rrelW g1) f sf 1 g1
                 (rdu_rbc_errmsg0 g (rdu_rbc_of g HBY HWB Hrh))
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
      + rewrite EAL.
        lia.
      +  
        assert (RA100 : bv_unsigned (Z_to_bv 64 (AddrUS.f_gzgetc + 100)) mod 2 = 0) by (vm_compute; reflexivity).
        assert (RA2 : bv_unsigned (Z_to_bv 64 (AddrUS.f_gzgetc + 192)) mod 2 = 0) by (vm_compute; reflexivity).
        hideH RA100. hideH RA2.
        assert (CP0 : cpre (GZGETC_DEPTH_SU - 32) GzRdOpsP.GZGETC_TICKS_W m1 st d LB LBL
                        (Z_to_bv 64 (AddrUS.f_gzgetc + 100)) (Z_to_bv 64 (q - 32)) tp fc lo B).
        { pose proof (GzErrorNullU.cpre_lower RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME
                        GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZGETC_DEPTH_SU
                        GzRdOpsP.GZGETC_TICKS_W 32 (GZGETC_DEPTH_SU - 32) GzRdOpsP.GZGETC_TICKS_W m m1 st d LB LBL ra
                        (Z_to_bv 64 (AddrUS.f_gzgetc + 100)) (Z_to_bv 64 q) tp fc lo B
                        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRE
                        (fun x H => GzErrorNullU.munch1w m m1 _ _ x MU' H)
                        (GzErrorNullU.magree1 _ _ _ _ MU' WM) WM MI1) as CL.
          rewrite USP in CL. exact (CL ST1 S16 RA100). }
        assert (XIN : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g a ->
                        GzCallP.gz_in_blks (LB ++ LBL) a).
        { intros a Ha. exact (rdu_errx_blks _ (LB ++ LBL) p g a Hin (ex_intro _ kS (conj LkS (conj AkS SkS))) Ha). }
        assert (CPR : cpre GZREAD_DEPTH_SU GzReadPW2.GZREAD_TICKS_W m2 st1 d1 LB LBL1
                        (Z_to_bv 64 (AddrUS.f_gzgetc + 192)) (Z_to_bv 64 (q - 32)) tp fc1 lo B).
        { apply (GzDpostSeqP.gz_call_pre_next PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                   rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT (GZGETC_DEPTH_SU - 32)
                   GzRdOpsP.GZGETC_TICKS_W GZREAD_DEPTH_SU GzReadPW2.GZREAD_TICKS_W m1 st d LB LBL
                   (Z_to_bv 64 (AddrUS.f_gzgetc + 100)) (Z_to_bv 64 (AddrUS.f_gzgetc + 192)) (Z_to_bv 64 (q - 32)) tp fc
                   lo B (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) st1 d1 m2 LBL1 fc1 CP0 CP1 XIN).
          - intros i Hi. rewrite HTP.
            exact (GzDpostSeqP.gz_tls_off_X RHEAP RATPS GZ_RHEAP_TLS st (LB ++ LBL) m _ HRH XIN i Hi).
          - lia.
          - exact RA2.
          - exact ESCH.
          - exact ECFG.
          - rewrite EAL. lia.
          - rewrite EAL. lia. }
        destruct (rdu_frame_split PS m2 (q - 32) jk1 s0 ra FR2) as (j0 & j1 & FRa & FRb & FRc).
        replace (q - 32 + 15) with (q - 17) in FRb by lia. replace (q - 32 + 16) with (q - 16) in FRc by lia.
        eapply (GzGetcReadCallU.gzgetc_read_callU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  bmapS gz_defrep gz_infrep GZREAD_DEPTH_SU GZ_RHEAP_BELOW GZ_SCHED_BELOW TLSB0 GZ_RPRES_CLIENT
                  GZ_RCLIENT_ABOVE BMAPIN GZ_PRELRO_ABOVE HGREAD f sf 8 8 (gz_blks g1) _ m2 st1 d1 LB LBL1
                  (Z_to_bv 64 (AddrUS.f_gzgetc + 100)) (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' (Z_to_bv 64 p) s1
                  (Z_to_bv 64 p) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F1 fc1 lo B q p g1
                  j0 j1 s0 ra _ HD0 CPR SPR HSPB USPK FRa FRb FRc HP0 REP2 (rdu_in_heap_app _ _ LB _ IH2) Hz1
                  (conj HPU (conj Hrh1 (conj HWQ1 (conj HWU1 (conj Hmsg1 (conj HWB1 (conj Hcopy1 (conj Hea1
                    (conj Hzl1 Hbnd1)))))))))
                  (rdu_glue_f2s g d d1 Hdp ESYS EER) Hxp Hf (rdu_sfuel_errmsg g sf Hsf) RLr (fun a kept H => proj2 H)).
        intros res d2 st2 m3 LBL2 F2 fc2 c0 c1 c2 e1 e2 e3 e4 e5 e6 e7 c3 c4 c5 c6 j1' CP2 LK2 HP2 BB2 CO2 MK2 FR2a FR2b
               FR2c (kept & RR) SC3 CF3 OK2.
        exists c0, c1, c2, e1, e2, e3, e4, e5, e6, e7, c3, c4, c5, c6, F2, fc2, m3, LBL2.
        split; [reflexivity|].
        pose proof CP2 as ((MI3 & _) & _).
        pose proof (rdu_cpost_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP1 CP2) as CP12.
        split.
        { refine (GzDpostSeqP.gz_call_post_seq_wf PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                    prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT GZGETC_DEPTH_SU
                    GzRdOpsP.GZGETC_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 32)) tp fc fc2 lo B
                    m1 m3 m3 _ _ st2 d2 LBL2 PRE _ _ WM CP12 _ (Frame.wmono_refl _ _) MI3 _ _).
          - rewrite USP, USPK. lia.
          - intros x H1 _. rewrite USP, USPK in H1.
            apply (GzErrorNullU.munch1w m m1 (q - 32) q x MU). lia.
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
            + left. left. exact (rdu_errx_fp _ p g a HNDb H).
            + left. left.
              exact (GzFpKeepP.gzfp_keep_err0 RHEAP lbl_relS bmapS GZ_BMAP_LOOKUP GZ_RHEAP_NODUP d d1 LB LBL LBL1 st1 m2
                       p g None a HLREL LR2 RH2 (GzGetcErrCallU.in_heap_lblU bmapS BMAPIN _ LB LBL g Hin) IH2 LK1 ELK H).
            + right. rewrite USP, USPK. unfold GzReadP.in_buf in H. lia. }
        split.
        { apply (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS GZ_BMAP_KEEP GZ_RHEAP_NODUP d d1 d2 LB LBL LBL1 LBL2
                   st1 m2 HLREL LR2 RH2 LK1 LK2).
          intros x e E0 E2. apply (OK2 x e); [| exact E2].
          rewrite EAL. destruct HIDS as (LT0 & _). rewrite Forall_forall in LT0.
          exact (LT0 _ (GzKeepSeqP.lookup_some_mem_k _ x e E0)). }
        unfold GzRdOpsP.rdo_hpostWRK. cbn [fst snd].
        destruct HP2 as ((REP3 & RH3) & _).
        destruct RR as ((_ & RDW3) & BY3).
        split; [exact (conj REP3 (conj RH3 (conj RDW3 CO2)))|].
        destruct (fst res) as [|b r] eqn:EF; [lia|].
        inversion BY3 as [|x l Hb _]. lia.
    -  
      assert (Hh1 : 0 < gz_have g1) by (change (gz_have g1) with (gz_have g); lia).
      apply GzRdOpsNrSU.nr_implMU with (r := (GzRdOpsM.gz_out_at g1 (gz_next g1), GzRdOpsM.gz_take1 g1)).
      { unfold kAU. cbv beta. replace (gz_have g1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
      pose proof REP2 as REP2'. unfold gzrep in REP2'.
      destruct REP2' as (pa' & ma' & ia' & oa' & nx' & st0' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pd1 & pd2
                         & zr1' & zr2' & Hs' & Hc' & L1' & L2' & L3' & L4' & Hrg' & Hrest' & Hbf' & Hmw' & Hap').
      pose proof Hrh1 as (Hm1 & _ & Hbuf1 & Hh01 & Hnx1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsize1 & _).
      specialize (Hnx1 Hh1).
      assert (HBY1 : gz_bytes_ok g1).
      { destruct Hrg' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HB & _).
        exact HB. }
      assert (HPOS1 : -2^63 <= gz_pos g1 < 2^63 - 1).
      { destruct Hrg' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PB).
        unfold gz_posbound, GZ_OFF_MAX in PB. clear - PB Hh1 Hnx1 Hsize1. lia. }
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
      pose proof (GZ_RHEAP_POS st1 (LB ++ LBL1) m2 kO RH2 (in_or_app _ _ _ (or_intror IkO))) as BOP.
      pose proof (Hap' bo kO IOo LkO) as APo. rewrite AkS1 in *.
      assert (HV1 : 0 < gz_have g1 < 2 ^ 31) by (clear - Hh1 Hnx1 Hsize1; lia).
      assert (OB3 : 0 < oa' + gz_next g1 < 2^64 - 1) by (clear - AkO SkO Hlo Hli Hh1 BOP BO0 BO1 BO2 Hnx1 HA1; lia).
      assert (OB4 : oa' + gz_next g1 + 1 <= p \/ p + 248 <= oa' + gz_next g1)
        by (clear - APo AkO SkO SkS1 Hnx1 Hh1 Hlo Hli BO0 BO1 BO2; lia).
      assert (OB5 : oa' + gz_next g1 + 1 <= q - 32 \/ q <= oa' + gz_next g1)
        by (clear - AkO SkO Hnx1 Hh1 Hlo Hli BO0 BO1 BO2 HATOP LOQ; lia).
      apply (GzGetcWalkU.gzgetc_fast68_U (Z_to_bv 64 (AddrUS.f_gzgetc + 100)) gp tp t0' t1' t2' (Z_to_bv 64 p) s1
               b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F1 fc1 m2 q lo p g1 jk1 s0 ra
               pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pd1 pd2 zr1' zr2'
               (Z_to_bv 8 (nth (Z.to_nat (gz_next g1)) oo 0)) _
               HPU Hm1 HV1 HPOS1 OB3 OB4 OB5 Hc' L1' L2' L3' L4' (rdu_c1_cb1 PS m2 _ _ HBT) FR2 STK2 LOQ SPR P248 MI2).
      intros m' c1 c2 c3 c4 MU2 WM2 MI' ST' CT CBt.
      destruct (rdu_take1_split PS m' p g1 (oa' + gz_next g1) pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao'
                  pd1 pd2 zr1' zr2' CT) as (C0 & C4 & C16 & C24).
      clear APo. hideH OB4. hideH OB5. hideH Hpb. hideH Hpc. hideH Hbo. hideH Hstrm. hideH Hmsg'. hideH HBT. hideH CBt.
      exists t0', t1', t2', c1, c2, c3, c4, b5, b6, b7, t3', t4', t5', t6', F1, fc1, m', LBL1.
      assert (EB : bv_unsigned (Z_to_bv 8 (nth (Z.to_nat (gz_next g1)) oo 0)) = GzRdOpsM.gz_out_at g1 (gz_next g1)).
      { unfold GzRdOpsM.gz_out_at in *. rewrite Hout in *. rewrite Z_to_bv_unsigned.
        unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact BY. }
      split; [rewrite EB; reflexivity|].
      split.
      { refine (GzDpostSeqP.gz_call_post_seq_wf PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                  GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT GZGETC_DEPTH_SU
                  GzRdOpsP.GZGETC_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 32)) tp fc fc1 lo B
                  m1 m2 m' _ _ st1 d1 LBL1 PRE _ _ WM CP1 _ WM2 MI' _ _).
        - rewrite USP, USPK. lia.
        - intros x H1 _. rewrite USP, USPK in H1.
          apply (GzErrorNullU.munch1w m m1 (q - 32) q x MU). lia.
        - intros x H1 H2. rewrite USP, USPK in H1.
          apply (rdu_munch2h m2 m' p x MU2).
          intros H3. apply H2. split; [left; left; clear - H3; lia|].
          exists kS1. split; [exact (in_or_app _ _ _ (or_intror IkS1))| clear - H3 AkS1 SkS1; lia].
        - rewrite USP, USPK. exact (proj2 (Frame.stk_split PS m' lo (q - 32) q ST' ltac:(lia))).
        - intros a H. left. left. exact (rdu_errx_fp _ p g a HNDb H). }
      split; [exact LK1|].
      unfold GzRdOpsP.rdo_hpostWRK. cbn [fst snd].
      assert (AGM : forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp (bmapS (DState.d_blocks d1) LBL1)
                                                    (GzStateP.gz_owned g1) a) ->
                      ~ GzStateP.gz_state_w p a -> m' (wa a) = m2 (wa a)).
      { intros a Ha Hw.
        assert (A0 : 0 <= a < ATOP).
        { destruct Ha as [Ha|(b & k & Ib & Lb & Hk)]; [clear - Ha BT0 BT2 SkS1 AkS1; lia|].
          destruct (HINb1 _ (OWN _ Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
          destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m2 k RH2 (in_or_app _ _ _ (or_intror Ik))) as (K0 & K1 & K2).
          clear - Hk K0 K1 K2; lia. }
        assert (A64 : 0 <= a < 2 ^ 64) by (clear - A0 HA1; lia).
        assert (WA : bv_unsigned (wa a) = a) by (rewrite Mem.wa_unsigned by (clear - A64; lia); reflexivity).
        apply (rdu_munch2h m2 m' p (wa a) MU2). rewrite WA.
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

  Theorem gzgetc_W2_U :
    @GzRdOpsSU.gzgetc_stmtW2_U rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
      gz_infrep GZGETC_DEPTH_SU.
  Proof.
    assert (HDR : 32 + GZREAD_DEPTH_SU <= GZGETC_DEPTH_SU)
      by (pose proof (Z.le_max_l GZREAD_DEPTH_SU GZERROR_STACK_SU); lia).
    assert (HDE : 32 + GZERROR_STACK_SU <= GZGETC_DEPTH_SU)
      by (pose proof (Z.le_max_r GZREAD_DEPTH_SU GZERROR_STACK_SU); lia).
    hideH HDG.
    intros p g f sf Hf Hsf.
    destruct (Z.eq_dec (gz_again g) 0) as [AG0|AGN]; [| exact (gzgetc_W2_again_U p g f sf Hf Hsf AGN)].
    unfold GzRdOpsP.rdo_contractKD, GzRdOpsP.rdo_contractXD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Ha0 Hpre Hrep Hin Hh Hdp Hxp _.
    destruct Hh as (HPU & Hrh & Hrdw & Hmsg & Hcopy & Hea & Hsz0h & Hbnd).
    unfold GzRdOpsP.no_args3 in Ha0.
    pose proof HPU as (Hp0 & Hp8).
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (Hm & Hhow & Hbuf & Hh0 & Hnx & Hav0 & Hav1 & Hni & Hsk & Hag01 & Hef01 & Hpa01 & Hgz & Hsz & Hwant0
                      & Hwant1 & Hsize & _).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & L1 & L2 & L3 & L4 & Hrg & Hrest & Hbf & Hmw & Hap).
    pose proof (rdk_ranges_err g Hrg) as HER.
    pose proof Hrg as HRG0.
    destruct HRG0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HBY0 & HPOSB).
    unfold gz_posbound, GZ_OFF_MAX in HPOSB.
    hideH Hhow. hideH Hbuf. hideH Hnx. hideH Hni. hideH Hag01. hideH Hef01. hideH Hpa01. hideH Hgz. hideH Hsz.
    hideH Hcopy. hideH Hea. hideH Hsz0h. hideH Hbf. hideH Hmw. hideH Hrest. hideH Hap. hideH Hbnd. hideH HBY0.
     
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
    hideH HLREL. hideH HND. hideH HAUX. hideH HSYS. hideH HTPv. hideH HERRP. hideH HSCH. hideH HBRK.
    hideH HTP. hideH HRA. hideH HFRM. hideH HB47. hideH HPRL. hideH HLOC. hideH HS32. hideH HAN. hideH HAT. hideH HCFG.
    hideH HIDS. hideH HSP16.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof Hs as (kS & LkS & AkS & SkS).
    pose proof Hin as (HNDb & HINb & HIDb).
    assert (ISELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn [app]; left; reflexivity).
    destruct (HINb _ ISELF) as (kS' & LkS' & IkS). rewrite LkS in LkS'. injection LkS' as <-.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kS HRH IkS) as (BS0 & BS1 & BS2).
    destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) eqn:EA.
    -  
      apply andb_prop in EA. destruct EA as [EA Eh]. apply andb_prop in EA. destruct EA as [Es Eg].
      apply Z.eqb_eq in Eg. apply Z.eqb_eq in Eh.
      pose proof (rdk_serious_ne g Es) as [N0 N5].
      apply GzRdOpsNrSU.nr_implMU with (r := (-1, g)).
      { unfold GzRdOpsM.gzgetc_m. rewrite Hm, Z.eqb_refl, Es, Eg, Eh. reflexivity. }
      apply (GzGetcWalkU.gzgetc_early_U ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha0 HPU Hm HER N0 N5 Eg Eh
               Hc L1 L2 L3 L4 HSTK ltac:(lia) SPR ltac:(lia) HMI).
      intros m' a1' a2' a3' MU WM MI' ST' Hc'.
      assert (Uq : forall x : word, (bv_unsigned x < q - 32 \/ q <= bv_unsigned x) -> m' x = m x)
        by (intros x Hx; exact (GzRdOpsNrSU.munch1_wordU m m' (q - 32) q x MU Hx)).
      pose proof (GzRdOpsNrSU.magree_of_munch1U m m' (q - 32) q MU WM) as MA.
      exists t0, t1, t2, a1', a2', a3', a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
      split; [reflexivity|].
      split; [exact (GzRdOpsNrSU.nr_callpost RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                       GZGETC_DEPTH_SU GzRdOpsP.GZGETC_TICKS_W 32 m m' st d LB LBL ra (Z_to_bv 64 q) tp fc lo B q _
                       USP ltac:(lia) PRE Uq MA WM MI' ST')|].
      split; [unfold GzCallP.gz_lkeep; intros x e k _ _ Hk; exact (BMAPIN _ _ _ _ Hk)|].
      split; [unfold GzRdOpsP.rdo_hpostWRK; cbn [snd];
              exact (conj (proj1 (GzRdOpsNrSU.nr_reppost RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m' _ p g st
                                    (LB ++ LBL) lo q 32 ltac:(lia) ltac:(lia) HATOP ltac:(lia) ltac:(lia) HRH Hin Hrep
                                    Uq MA WM))
                          (conj Hrh (conj Hrdw Hcopy)))|].
      cbn [fst]. lia.
    - destruct (Z.eq_dec (gz_again g) 0) as [Ag|Ag]; [destruct (Z.eq_dec (gz_have g) 0) as [Hz|Hz]|].
      +  
        pose proof Hrdw as (HWB & HWQ & HWU).
        apply (GzErrorNullU.zliftS_run_eq _ (fun hk => ZIface.sbind
                 (GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                    (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f 1 g)
                 (fun r => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end))).
        { unfold GzRdOpsM.gzgetc_m. rewrite Hm, Z.eqb_refl, EA.
          unfold GzRdOpsM.gz_again_clear. rewrite Ag. cbn -[GzReadM.gz_read_m]. rewrite Hz.
          cbn -[GzReadM.gz_read_m]. reflexivity. }
        assert (GFP : forall a, GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a -> 0 <= a < ATOP).
        { intros a [Ha|(b & k & Ib & Nb & Lb & Hk)]; [lia|].
          destruct (HINb _ Ib) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
          destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH Ik) as (K0 & K1 & K2). lia. }
        to_evtP.
        apply (GzGetcWalkU.gzgetc_prefix_U ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha0 HPU Hm HER
                 (or_introl Ag) ltac:(lia) EA Hc L1 L2 L3 L4 HSTK ltac:(lia) SPR ltac:(lia) HMI).
        intros m1 jk1 a2' a3' MU WM MI1 ST1 FR1 Hc1.
        apply (GzGetcWalkU.gzgetc_again0_U ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a2' a3' a4 a5 a6
                 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1
                 pad2 zr1 zr2 _ Hm Ag Hc1 L1 L2 L3 L4).
        intros a1'.
        apply evt_done.
        destruct (rdu_frame_split PS m1 (q - 32) jk1 s0 ra FR1) as (j0 & j1 & FRa & FRb & FRc).
        replace (q - 32 + 15) with (q - 17) in FRb by lia. replace (q - 32 + 16) with (q - 16) in FRc by lia.
         
        assert (S16 : (q - 32) mod 16 = 0).
        { rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact HSP16. }
        assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m m1)
          by (rewrite USP; exact MU).
        assert (TR : GzReadPW2.GZREAD_TICKS_W <= GzRdOpsP.GZGETC_TICKS_W) by (vm_compute; discriminate).
        assert (RA2 : bv_unsigned (Z_to_bv 64 (AddrUS.f_gzgetc + 192)) mod 2 = 0) by (vm_compute; reflexivity).
        assert (CPR : @GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZREAD_DEPTH_SU
                        GzReadPW2.GZREAD_TICKS_W m1 st d LB LBL (Z_to_bv 64 (AddrUS.f_gzgetc + 192)) (Z_to_bv 64 (q - 32))
                        tp fc lo B).
        { pose proof (GzErrorNullU.cpre_lower RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME
                        GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZGETC_DEPTH_SU
                        GzRdOpsP.GZGETC_TICKS_W 32 GZREAD_DEPTH_SU GzReadPW2.GZREAD_TICKS_W m m1 st d LB LBL ra
                        (Z_to_bv 64 (AddrUS.f_gzgetc + 192)) (Z_to_bv 64 q) tp fc lo B
                        ltac:(lia) HD0 ltac:(lia) TR PRE (fun x H => GzErrorNullU.munch1w m m1 _ _ x MU' H)
                        (GzErrorNullU.magree1 _ _ _ _ MU' WM) WM MI1) as CL.
          rewrite USP in CL. exact (CL ST1 S16 RA2). }
         
        assert (REP1 : GzReadP.rep PS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d) LBL) p g).
        { unfold GzReadP.rep. apply (GzStateP.gzrep_agree PS gz_defrep gz_infrep m m1 _ _ p g FDH FIH Hrep WM).
          - intros b _. reflexivity.
          - intros a Ha. pose proof (GFP a Ha) as A0.
            apply (GzErrorNullU.munch1w m m1 (q - 32) q (wa a) MU). rewrite Mem.wa_unsigned by lia. lia. }
         
        pose proof (rdu_read_runL_bytes 8 8 (gz_blks g) (GzReadRun.rrelW g) f sf 1 g
                      (rdu_rbc_of g ltac:(destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                         & _ & _ & _ & _ & _ & _ & _ & HB & _); exact HB) HWB Hrh)
                      (RUNW2 g f sf 1 ltac:(lia) (conj Hrh Hmsg) Hrdw)) as RL.
        eapply (GzGetcReadCallU.gzgetc_read_callU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  bmapS gz_defrep gz_infrep GZREAD_DEPTH_SU GZ_RHEAP_BELOW GZ_SCHED_BELOW TLSB0 GZ_RPRES_CLIENT
                  GZ_RCLIENT_ABOVE BMAPIN GZ_PRELRO_ABOVE HGREAD f sf 8 8 (gz_blks g) _ m1 st d LB LBL ra
                  (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc lo B q p g j0 j1 s0 ra _ HD0 CPR SPR HSPB
                  ltac:(rewrite unsigned_lit by lia; reflexivity) FRa FRb FRc
                  ltac:(rewrite unsigned_lit by lia; reflexivity) REP1 Hin Hz
                  (conj HPU (conj Hrh (conj HWQ (conj HWU (conj Hmsg (conj HWB (conj Hcopy (conj Hea (conj Hsz0h Hbnd)))))))))
                  Hdp Hxp Hf Hsf RL (fun a kept H => proj2 H)).
        intros res d2 st2 m2 LBL2 F2 fc2 t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' j1' CP2 LK2 HP2 BB2 CO2 MK2
               FR2a FR2b FR2c (kept & RR) SC2 CF2.
        exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', F2, fc2, m2, LBL2.
        split; [reflexivity|].
        assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
        pose proof CP2 as ((MI2 & _) & _).
        split.
        { refine (GzDpostSeqP.gz_call_post_seq_wf PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT GZGETC_DEPTH_SU
                    GzRdOpsP.GZGETC_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 32)) tp fc fc2 lo B m1 m2
                    m2 _ _ st2 d2 LBL2 PRE _ _ WM CP2 _ (Frame.wmono_refl _ _) MI2 _ _).
          - rewrite USP, USPK. lia.
          - intros x H1 _. rewrite USP, USPK in H1.
            apply (GzErrorNullU.munch1w m m1 (q - 32) q x MU). lia.
          - intros x _ _. reflexivity.
          - rewrite USP, USPK.
            assert (FRall : rw_cells PS m2 (q - 32) [CB 15 j0; CB 1 [j1']; C8 s0; C8 ra]).
            { apply (proj2 (rw_cells_app PS m2 (q - 32) [CB 15 j0] _)). split; [exact FR2a|].
              cbn [cells_size csize]. replace (q - 32 + Z.of_nat (15 + 0)) with (q - 17) by lia.
              apply (proj2 (rw_cells_app PS m2 (q - 17) [CB 1 [j1']] _)). split; [exact FR2b|].
              cbn [cells_size csize]. replace (q - 17 + Z.of_nat (1 + 0)) with (q - 16) by lia. exact FR2c. }
            pose proof (Frame.stk_of_rw_cells PS _ _ _ FRall) as SK. cbn [cells_size csize] in SK.
            replace (q - 32 + Z.of_nat (15 + (1 + (8 + (8 + 0))))) with q in SK by lia. exact SK.
          - intros a [H|H]; [left; left; exact H| right; rewrite USP, USPK; unfold GzReadP.in_buf in H; lia]. }
        split; [exact LK2|].
        unfold GzRdOpsP.rdo_hpostWRK. cbn [fst snd].
        destruct HP2 as ((REP2 & RH2) & _).
        destruct RR as ((_ & RDW2) & BY2).
        split; [exact (conj REP2 (conj RH2 (conj RDW2 CO2)))|].
        destruct (fst res) as [|b r] eqn:EF; [lia|].
        inversion BY2 as [|x l Hb _]. lia.
      +  
        assert (Hh : 0 < gz_have g) by lia.
        unfold hide in Hnx, Hbuf, Hrest, Hap.
        specialize (Hnx Hh).
        assert (E0 : (gz_have g =? 0) = false) by (apply Z.eqb_neq; exact Hz).
        assert (HBY : gz_bytes_ok g).
        { destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HB & _).
          exact HB. }
        pose proof (GzRdOpsMF.take1_byte g Hrh HBY Hh) as BY.
        apply GzRdOpsNrSU.nr_implMU with (r := (GzRdOpsM.gz_out_at g (gz_next g), GzRdOpsM.gz_take1 g)).
        { unfold GzRdOpsM.gzgetc_m. rewrite Hm, Z.eqb_refl, E0, andb_false_r.
          unfold GzRdOpsM.gz_again_clear. rewrite Ag. cbn. rewrite E0. reflexivity. }
        assert (OWN : forall b, In b (GzStateP.gz_owned g) -> In b (gz_blks g)).
        { intros b Hb. unfold GzStateP.gz_owned, gz_blks in Hb. cbn [app tl] in Hb.
          unfold gz_blks. cbn [app]. right. exact Hb. }
         
        assert (Hsz0 : 0 < gz_size g) by lia.
        destruct Hbuf as [(Hz0 & _ & _)|(_ & bi & ii & bo & oo & Hin0 & Hli & Hout & Hlo)]; [lia|].
        destruct Hrest as (Hpb & Hpc & Hmsg' & Hbo & Hstrm).
        assert (HB1 : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
        destruct (Hbo HB1) as [_ HBO]. rewrite Hout in HBO.
        unfold gz_out_live in HBO. rewrite Hm, Z.eqb_refl in HBO.
        replace (0 <? gz_have g) with true in HBO by (symmetry; apply Z.ltb_lt; exact Hh). cbn [fst snd] in HBO.
        pose proof (rdk_live_byte PS m _ bo oo oa (gz_next g) (gz_have g) HBO Hh) as HBT.
        destruct HBO as ((kO & LkO & AkO & SkO) & _ & _ & _).
        pose proof (GzStateP.in_owned_out g bo oo Hout) as IOo.
        destruct (HINb _ (OWN _ IOo)) as (kO' & LkO' & IkO). rewrite LkO in LkO'. injection LkO' as <-.
        destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kO HRH IkO) as (BO0 & BO1 & BO2).
        pose proof (GZ_RHEAP_POS st (LB ++ LBL) m kO HRH IkO) as BOP.
        pose proof (Hap bo kO IOo LkO) as APo. rewrite AkS in *.
        assert (OB1 : 0 < gz_have g < 2^31) by lia.
        assert (OB2 : -2^63 <= gz_pos g < 2^63 - 1) by lia.
        assert (OB3 : 0 < oa + gz_next g < 2^64 - 1) by lia.
        assert (OB4 : oa + gz_next g + 1 <= p \/ p + 248 <= oa + gz_next g) by lia.
        assert (OB5 : oa + gz_next g + 1 <= q - 32 \/ q <= oa + gz_next g) by lia.
        assert (OB6 : lo <= q - 32) by lia.
        assert (OB7 : p + 248 <= lo) by lia.
        apply (GzGetcWalkU.gzgetc_fast_probe ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ _ Ha0 HPU Hm Ag
                 OB1 HER OB2 OB3 OB4 OB5 Hc L1 L2 L3 L4 (rdu_c1_cb1 PS m _ _ HBT) HSTK OB6 SPR OB7 HMI).
        intros m' a0' a1' a2'' a3'' a4' MU WM MI' ST' CT CBt Ea0'. subst a0'.
        hideH OB4. hideH OB5. hideH Hpb. hideH Hpc. hideH Hbo. hideH Hstrm. hideH Hmsg'. hideH HBT. hideH CBt.
        destruct (rdu_take1_split PS m' p g (oa + gz_next g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 CT)
          as (C0 & C4 & C16 & C24).
        clear APo.
        exists t0, t1, t2, a1', a2'', a3'', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
         
        assert (EB : bv_unsigned (Z_to_bv 8 (nth (Z.to_nat (gz_next g)) oo 0)) = GzRdOpsM.gz_out_at g (gz_next g)).
        { unfold GzRdOpsM.gz_out_at in *. rewrite Hout in *. rewrite Z_to_bv_unsigned.
          unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact BY. }
        split; [rewrite EB; reflexivity|].
         
        assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
        assert (S16 : (q - 32) mod 16 = 0).
        { rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact HSP16. }
        destruct (Frame.stk_split PS m lo (q - 32) q HSTK ltac:(lia)) as [STK1 _].
        assert (TW : 0 <= GzRdOpsP.GZGETC_TICKS_W) by (vm_compute; discriminate).
        assert (CPK : @GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S 0 0 m st d LB LBL
                        ra (Z_to_bv 64 (q - 32)) tp fc lo B).
        { pose proof (GzErrorNullU.cpre_lower RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME
                        GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZGETC_DEPTH_SU
                        GzRdOpsP.GZGETC_TICKS_W 32 0 0 m m st d LB LBL ra ra (Z_to_bv 64 q) tp fc lo B
                        ltac:(lia) ltac:(lia) ltac:(lia) TW PRE (fun x _ => eq_refl)
                        (GzErrorNullU.magree1 _ _ _ _ (Frame.munch_refl _ _) (Frame.wmono_refl _ _))
                        (Frame.wmono_refl _ _) HMI) as CL.
          rewrite USP in CL. exact (CL STK1 S16 HRA). }
        pose proof (GzDpostSeqP.gz_call_post_frame PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                      prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                      0 0 m st d LB LBL ra (Z_to_bv 64 (q - 32)) tp fc lo B (q - 32) m (fun _ => False) CPK
                      ltac:(rewrite USPK; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) HMI
                      ltac:(rewrite USPK; exact STK1)) as CPF.
        split.
        { refine (GzDpostSeqP.gz_call_post_seq_w PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZGETC_DEPTH_SU GzRdOpsP.GZGETC_TICKS_W m st d LB
                    LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 32)) tp fc fc lo B m m m' (fun _ => False) _ st d LBL
                    PRE _ _ (Frame.wmono_refl _ _) CPF _ WM MI' _ _).
          - rewrite USP, USPK. lia.
          - intros x _ _. reflexivity.
          - intros x H1 H2. rewrite USP, USPK in H1.
            apply (rdu_munch3w m m' (q - 32) q p x MU); [lia|].
            intros H3. apply H2. split; [left; left; lia|].
            exists kS. split; [exact IkS| lia].
          - rewrite USP, USPK. exact (proj2 (Frame.stk_split PS m' lo (q - 32) q ST' ltac:(lia))).
          - intros a []. }
        split; [unfold GzCallP.gz_lkeep; intros x e k _ _ Hk; exact (BMAPIN _ _ _ _ Hk)|].
         
        unfold GzRdOpsP.rdo_hpostWRK. cbn [fst snd].
        assert (AG : forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp (bmapS (DState.d_blocks d) LBL)
                                                    (GzStateP.gz_owned g) a) ->
                       ~ GzStateP.gz_state_w p a -> m' (wa a) = m (wa a)).
        { intros a Ha Hw.
          assert (A0 : 0 <= a < ATOP).
          { destruct Ha as [Ha|(b & k & Ib & Lb & Hk)]; [lia|].
            destruct (HINb _ (OWN _ Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
            destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH Ik) as (K0 & K1 & K2). lia. }
          apply (rdu_munch3w m m' (q - 32) q p (wa a) MU); rewrite Mem.wa_unsigned by lia; [lia|].
          intros H. apply Hw. unfold GzStateP.gz_state_w. left. lia. }
        split.
        { split.
          - unfold GzReadP.rep.
            exact (rdk_rep_take1 PS gz_defrep gz_infrep m m' _ p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                     zr1 zr2 FDH FIH (ex_intro _ kS (conj LkS (conj AkS SkS))) L1 L2 L3 L4 Hrg
                     (conj Hpb (conj Hpc (conj Hmsg' (conj Hbo Hstrm)))) Hbf Hmw Hap Hm Hh WM AG C0 C4 C16 C24).
          - split; [exact (GzRdOpsMF.take1_rhinv g Hrh Hh)|].
            split; [exact (GzRdOpsMF.take1_rdW g Hrdw)| exact (GzRdOpsMF.take1_copy g Hcopy)]. }
        lia.
      +  
        exfalso. exact (Ag AG0).
  Qed.
End W.
