(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap GzReadM GzReadRun GzPathS
  GzErrorS GzRunFacts GzErrorRun GzReadFacts GzReadRunPf GzReadCP0 StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC AddrPS RMalloc_iface RMalloc_ifaceP
  GzZrC0 GzZrC1 GzZrC1b GzZrC9a GzOpenS GzStrKeptRoP RoLitP SchedRepS GzDcL GzDcM GzDeflBridgeP GzStateRebuildP
  GzReadFrameP GzKeepSeqP GzFpResultInstP GzBmapLawsInstP GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocTree ZliftSRefileP GzReadP GzReadPW2 GzDcVK GzDcVS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcR GzDcL0 RHeapHdr4 RHeapHdr4Proof TrampSysStmt DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcEQ ZiStmtZcEQW ZiStmtHkP ZiCopyViewP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcRG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP ZiStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOk InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP P_zmsgstr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation RCLP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr.
#[local] Abbreviation RHEAPP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP.
#[local] Abbreviation RCLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_range.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma rhinv_hasdef : forall g, GzReadM.gz_rhinv g -> gz_has_def g = false.
Proof.
  intros g H. pose proof H as (_ & _ & BUF & _).
  unfold gz_has_def.
  destruct BUF as [(Z0 & _)|(Hp & _)].
  - rewrite (GzReadM.gz_rhinv_nostrm g H Z0). reflexivity.
  - destruct (GzReadM.gz_rhinv_bufs g H ltac:(lia)) as (_ & _ & (z & st & E)). rewrite E. reflexivity.
Qed.

Lemma rhinv_rd : forall g, GzReadM.gz_rhinv g -> gz_rd g = true.
Proof. intros g (M & _). unfold gz_rd. rewrite M. apply Z.eqb_refl. Qed.

 
Lemma bytes_at_skip : forall (m : mem) a l1 l2, Mem.bytes_at PS m a (l1 ++ l2) ->
  Mem.bytes_at PS m (a + Z.of_nat (length l1)) l2.
Proof.
  intros m a l1 l2 (H0 & H1 & H2). rewrite app_length in H1.
  split; [lia|]. split; [lia|].
  intros i Hi. specialize (H2 (length l1 + i)%nat ltac:(rewrite app_length; lia)).
  rewrite nth_error_app2 in H2 by lia. replace (length l1 + i - length l1)%nat with i in H2 by lia.
  rewrite <- H2. f_equal. f_equal. lia.
Qed.

 
Lemma gz_cells_junk_split : forall g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = firstn 12 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
    ++ [c4 (pick (gz_rd g) (gz_junk g) jk)] ++ skipn 13 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof. intros. reflexivity. Qed.

Lemma gz_cells_lo_size : forall g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  cells_size (firstn 12 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 68%nat.
Proof. intros. reflexivity. Qed.

Lemma gz_cells_hi_size : forall g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  cells_size (skipn 13 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 176%nat.
Proof. intros. reflexivity. Qed.

Lemma ranges_junk0 : forall g, gz_ranges g -> gz_ranges (gz_set_junk 0 g).
Proof.
  intros g H. unfold gz_ranges in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _
           (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18
           (conj H19 (conj H20 (conj H21 (conj H22 H23)))))))))))))))))))))).
  unfold gz_s32. cbn. lia.
Qed.

 
Lemma rw_cells_bytes_swap : forall (m : word -> option byte) A cs1 cs2, rw_cells PS m A cs1 -> cells_wf cs2 ->
  cells_bytes cs2 = cells_bytes cs1 -> cells_size cs2 = cells_size cs1 -> rw_cells PS m A cs2.
Proof.
  intros m A cs1 cs2 H W2 EB ES. unfold Step.rw_cells, Cells.cells_at in *. destruct H as [[W1 B1] R1].
  split; [split; [exact W2| rewrite EB; exact B1]| rewrite ES; exact R1].
Qed.

 
Lemma buf_ok_empty : forall (m : word -> option byte) L o a lo hi,
  buf_ok PS m L o a lo hi -> buf_ok PS m L o a 0 0.
Proof.
  intros m L [[b s]|] a lo hi H; [| exact I].
  destruct H as (BI & R1 & R2 & j1 & j2 & RC).
  split; [exact BI|]. split; [lia|]. split; [lia|].
  exists [], (j1 ++ zbytes (gz_slice s lo hi) ++ j2).
  apply (rw_cells_bytes_swap m a _ _ RC).
  - pose proof RC as RC'. unfold Step.rw_cells, Cells.cells_at in RC'. destruct RC' as [[W _] _].
    cbn [cells_wf cell_wf] in W |- *. destruct W as (W1 & W2 & W3 & _).
    split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
    rewrite !app_length, W1, W2, W3. lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

 
Lemma ranges_junkpath : forall g, gz_ranges g -> gz_ranges (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))).
Proof.
  intros g H. unfold gz_ranges in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & H22 & H23).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8
           (conj _ (conj H10 (conj H11 (conj _ (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18
           (conj H19 (conj _ (conj H21 (conj H22 H23)))))))))))))))))))))).
  - unfold gz_s32, LOOK. cbn. lia.
  - unfold gz_s32. cbn. lia.
  - unfold gz_u32. cbn. lia.
Qed.

Lemma rhinv_junkpath : forall g, GzReadM.gz_rhinv g ->
  GzReadM.gz_rhinv (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))).
Proof.
  intros g H.
  destruct H as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
  refine (conj R1 (conj _ (conj R3 (conj R4 (conj R5 (conj _ (conj _ (conj R8 (conj R9 (conj _ (conj R11 (conj _
           (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
  - left. reflexivity.
  - cbn. lia.
  - cbn. lia.
  - right. reflexivity.
  - cbn. unfold LOOK, GZIP. intros E. discriminate E.
Qed.

Lemma gzrest_junkpath : forall (m : word -> option byte) L p g pa ma ia oa,
  gzrest PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g pa ma ia oa ->
  gzrest PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g)))
    pa ma ia oa.
Proof.
  intros m L p g pa ma ia oa (Hpb & Hpc & Hmsg & Hbuf & Hs).
  split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hmsg|]. split; [|exact Hs].
  intros Bf. destruct (Hbuf Bf) as [Bi Bo]. split; [|exact Bo].
  assert (E : gz_in_live (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) = (0, 0)).
  { unfold gz_in_live. cbn [gz_next_in gz_avail_in gz_set_how gz_set_eof gz_set_avail_in].
    destruct (gz_next_in g); reflexivity. }
  rewrite E. cbn [fst snd]. exact (buf_ok_empty m L (gz_in g) ia _ _ Bi).
Qed.

 
Lemma err_x_fp : forall (L : N -> option block) p g x, List.NoDup (gz_blks g) ->
  GzOpenS.gz_error_x L p g x -> gzfp L p g x.
Proof.
  intros L p g x ND [H|[H|(b & Eb & (b' & k & Hb' & Lb & Ra))]]; [left; lia| left; lia|].
  cbn [In] in Hb'. destruct Hb' as [<-|[]].
  unfold gz_msg_freed in Eb. destruct (gz_msg g) as [|b0 s] eqn:Em; [discriminate|].
  destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection Eb as <-.
  right. exists b0, k. split; [|split; [|split; [exact Lb| exact Ra]]].
  - change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_msg g b0 s Em).
  - change (gz_blks g) with (gz_self g :: gz_owned g) in ND. apply NoDup_cons_iff in ND. destruct ND as (NI & _).
    intros E. apply NI. rewrite <- E. exact (in_owned_msg g b0 s Em).
Qed.

 
Lemma gz_cells_cursor_split : forall g pa ma ia oa nx st' jk hw ef rs fn ni no ao no' ao' pad1 pad2 zr1 zr2,
  gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = firstn 29 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no' ao' pad1 pad2 zr1 zr2)
    ++ [c8 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no); c4 (pick (gz_has_def g) (gz_avail_out g) ao)]
    ++ skipn 31 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no' ao' pad1 pad2 zr1 zr2).
Proof. intros. reflexivity. Qed.

Lemma gz_cells_lo29_size : forall g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  cells_size (firstn 29 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 160%nat.
Proof. intros. reflexivity. Qed.

 
Lemma repc_of_gzrep : forall (m : word -> option byte) L p g no ao,
  gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g -> gz_has_def g = false ->
  rw_cells PS m (p + 160) [C8 (Z_to_bv 64 no)] -> rw_cells PS m (p + 168) [C4 (Z_to_bv 64 ao)] ->
  exists (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte),
      blk_is L (gz_self g) p 248
      /\ rw_cells PS m p (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
      /\ gz_ranges g
      /\ gzrest PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g pa ma ia oa
      /\ (gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
      /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
      /\ gz_apart L g p.
Proof.
  intros m L p g no ao Hrep HD C1 C2.
  destruct Hrep as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no' & ao' & q1 & q2 & q3 & q4 &
                    BI & Hc & L1 & L2 & L3 & L4 & R).
  exists pa, ma, ia, oa, nx, st', jk, hw, ef, rs, fn, ni, q1, q2, q3, q4.
  split; [exact BI|]. split; [|exact (conj L1 (conj L2 (conj L3 (conj L4 R))))].
  rewrite (gz_cells_cursor_split g pa ma ia oa nx st' jk hw ef rs fn ni no ao no' ao' q1 q2 q3 q4).
  rewrite (gz_cells_cursor_split g pa ma ia oa nx st' jk hw ef rs fn ni no' ao' no' ao' q1 q2 q3 q4) in Hc.
  apply GzDeflBridgeP.rw_cells_split_d in Hc as (HP & HMS). apply GzDeflBridgeP.rw_cells_split_d in HMS as (_ & HS).
  rewrite gz_cells_lo29_size in HS.
  apply GzDeflBridgeP.rw_cells_app_d; [exact HP|]. apply GzDeflBridgeP.rw_cells_app_d.
  - rewrite gz_cells_lo29_size. unfold pick, c8, c4. rewrite HD.
    change ([Cells.C8 (Z_to_bv 64 no); Cells.C4 (Z_to_bv 64 ao)])
      with ([Cells.C8 (Z_to_bv 64 no)] ++ [Cells.C4 (Z_to_bv 64 ao)]).
    apply GzDeflBridgeP.rw_cells_app_d; [exact C1|].
    match goal with |- rw_cells _ _ ?A _ => replace A with (p + 168) by (cbn; lia) end.
    exact C2.
  - rewrite gz_cells_lo29_size. cbn [cells_size csize] in HS |- *. exact HS.
Qed.

Lemma gz_cells_lo26_size : forall g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  cells_size (firstn 26 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 136%nat.
Proof. intros. reflexivity. Qed.

 
Lemma bmap_ids : forall bl LBL b blk, LibBlkMap.bmap bl LBL b = Some blk -> In b (map fst bl).
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (N.eqb_spec b' b) as [E|N0]; [left; exact E| right; eapply IH; exact H].
Qed.

 
Lemma bmap_lookup : forall bl (LBL : list block) x k, LibBlkMap.lbl_rel bl LBL -> LibBlkMap.bmap bl LBL x = Some k ->
  ZHooksD.blk_lookup x bl = Some (blk_id k, blk_size k).
Proof.
  induction bl as [|[b' [q n]] bl IH]; intros [|k0 LBL] x k R H; cbn in R, H; try discriminate H; try contradiction R.
  destruct R as (E1 & E2 & R'). revert H. cbn [ZHooksD.blk_lookup].
  destruct (N.eqb b' x) eqn:E; intros H.
  - injection H as <-. rewrite E1, E2. reflexivity.
  - exact (IH LBL x k R' H).
Qed.

 
Lemma bkeep_app_fresh : forall (d d1 : DS) (nb : list (N * (bptr * Z))) (LBL : list block) (X : Z -> Prop),
  DState.d_blocks d1 = nb ++ DState.d_blocks d ->
  (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  GzCallP.gz_bkeep d d1 LBL X.
Proof.
  intros d d1 nb LBL X EB FR LT x e Lx. left. rewrite EB.
  assert (NIn : ~ In x (map fst nb)).
  { intros Hin. pose proof (FR x Hin) as H1.
    pose proof (GzKeepSeqP.lookup_some_in_k _ x e Lx) as Hx. apply in_map_iff in Hx.
    destruct Hx as ([y pq] & Ey & Hy). cbn in Ey. subst y. rewrite Forall_forall in LT. pose proof (LT _ Hy) as H2.
    cbn in H2. lia. }
  rewrite (ZliftSRefileP.rf_lookup_app_notin x nb _ NIn). exact Lx.
Qed.

 
Lemma msg_freed_some : forall g b, gz_msg_freed g = Some b -> exists s, gz_msg g = GzMsg b s.
Proof.
  intros g b H. unfold gz_msg_freed in H. revert H.
  destruct (gz_msg g) as [|b' s]; [intros H; discriminate H|].
  destruct (gz_err g =? Z_MEM_ERROR); intros H; [discriminate H|]. injection H as <-. exists s. reflexivity.
Qed.

 
Lemma bkeep_widen : forall (d d' : DS) LBL (X Y : Z -> Prop), GzCallP.gz_bkeep d d' LBL X -> (forall a, X a -> Y a) ->
  GzCallP.gz_bkeep d d' LBL Y.
Proof.
  intros d d' LBL X Y H HXY x e Lx. destruct (H x e Lx) as [L'|HX]; [left; exact L'| right].
  intros k Hk Eid a Ha. exact (HXY a (HX k Hk Eid a Ha)).
Qed.

Lemma wa_val : forall a, 0 <= a < 2^64 -> bv_unsigned (Mem.wa a) = a.
Proof. intros a Ha. unfold Mem.wa. apply unsigned_lit. lia. Qed.

Lemma in_blks_app_l : forall (L1 L2 : list block) a, GzCallP.gz_in_blks L2 a -> GzCallP.gz_in_blks (L1 ++ L2) a.
Proof. intros L1 L2 a (k & Hk & Ha). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. Qed.

 
Lemma heap_widen : forall (L : N -> option block) g (LB1 LB2 : list block), gz_in_heap L g LB2 -> gz_in_heap L g (LB1 ++ LB2).
Proof.
  intros L g LB1 LB2 (ND & HIN & INJ). split; [exact ND|]. split; [|exact INJ].
  intros b Hb. destruct (HIN b Hb) as (k & Lk & Hk). exists k. split; [exact Lk| apply in_or_app; right; exact Hk].
Qed.

Lemma heap_narrow : forall bl (LBL' : list block) g (LBx : list block),
  gz_in_heap (LibBlkMap.bmap bl LBL') g LBx -> gz_in_heap (LibBlkMap.bmap bl LBL') g LBL'.
Proof.
  intros bl LBL' g LBx (ND & HIN & INJ). split; [exact ND|]. split; [|exact INJ].
  intros b Hb. destruct (HIN b Hb) as (k & Lk & _). exists k. split; [exact Lk| exact (LibBlkMap.bmap_In _ _ _ _ Lk)].
Qed.

 
Lemma rw_cells_eq_on : forall (m m' : mem) A cs, rw_cells PS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells PS m' A cs.
Proof.
  intros m m' A cs RW H.
  refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rpres_except_rw_cells
            (fun a => a < A \/ A + Z.of_nat (cells_size cs) <= a) m m' A cs _ RW _).
  - intros a Ha Hn. pose proof (H a ltac:(lia)) as E. split; [exact E|].
    intros W. unfold wview in *. rewrite E. exact W.
  - intros a Ha. lia.
Qed.

 
Lemma out_in_blks : forall g bo oo, gz_out g = Some (bo, oo) -> In bo (gz_blks g).
Proof.
  intros g bo oo Eo.
  eapply Permutation_in; [exact (Permutation_sym (GzErrorRun.gz_blks_msg g))|]. apply in_or_app. right.
  unfold GzErrorRun.gz_blks_nomsg. rewrite Eo. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left.
  left. reflexivity.
Qed.

 
Lemma ma_of_ob : forall (L : N -> option block) g a, List.NoDup (gz_blks g) ->
  (forall b k, In b (gz_blks g) -> b <> gz_self g -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
     exists oo, gz_out g = Some (b, oo)) ->
  forall b s k, gz_msg g = GzMsg b s -> L b = Some k -> ~ (blk_addr k <= a < blk_addr k + blk_size k).
Proof.
  intros L g a ND OB b s k Em Lk Ra.
  assert (Hb : In b (gz_blks g))
    by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_msg g b s Em)).
  assert (Ns : b <> gz_self g).
  { pose proof ND as ND'. change (gz_blks g) with (gz_self g :: gz_owned g) in ND'. apply NoDup_cons_iff in ND'.
    destruct ND' as (NI & _). intros E. apply NI. rewrite <- E. exact (in_owned_msg g b s Em). }
  destruct (OB b k Hb Ns Lk Ra) as (oo & Eo).
  pose proof (Permutation_NoDup (GzErrorRun.gz_blks_msg g) ND) as NDp. rewrite Em in NDp.
  cbn [GzErrorRun.msgblk app] in NDp. apply NoDup_cons_iff in NDp. destruct NDp as (NI & _). apply NI.
  unfold GzErrorRun.gz_blks_nomsg. rewrite Eo. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left.
  left. reflexivity.
Qed.

 
Definition outk (L : N -> option block) (g : gzst) : option block :=
  match gz_out g with Some (bo, _) => L bo | None => None end.

Lemma outk_some : forall L g ko, outk L g = Some ko -> exists bo oo, gz_out g = Some (bo, oo) /\ L bo = Some ko.
Proof.
  intros L g ko. unfold outk. destruct (gz_out g) as [[bo oo]|]; intros E; [| discriminate E].
  exists bo, oo. split; [reflexivity| exact E].
Qed.

Lemma outk_dec : forall L g a, (exists ko, outk L g = Some ko /\ blk_addr ko <= a < blk_addr ko + blk_size ko)
  \/ ~ (exists ko, outk L g = Some ko /\ blk_addr ko <= a < blk_addr ko + blk_size ko).
Proof.
  intros L g a. destruct (outk L g) as [ko|].
  - destruct (GzFpResultInstP.in_blks_dec [ko] a) as [(k' & Hk' & Ra)|Nin].
    + left. cbn [In] in Hk'. destruct Hk' as [<-|[]]. exists ko. split; [reflexivity| exact Ra].
    + right. intros (ko' & E & Ra). injection E as <-. apply Nin. exists ko. split; [left; reflexivity| exact Ra].
  - right. intros (ko' & E & _). discriminate E.
Qed.

 
Lemma in_in_blks : forall g bi ii, gz_in g = Some (bi, ii) -> In bi (gz_blks g).
Proof.
  intros g bi ii Ei. unfold gz_blks. rewrite Ei. apply in_or_app. right. apply in_or_app. left. left. reflexivity.
Qed.

Lemma nodup_app_neq : forall {A} (l1 l2 : list A) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  intros A l1. induction l1 as [|a l1 IH]; intros l2 x y ND Hx Hy; [destruct Hx|].
  cbn in ND. apply NoDup_cons_iff in ND as (NI & ND'). destruct Hx as [<-|Hx].
  - intros ->. apply NI. apply in_or_app. right. exact Hy.
  - exact (IH l2 x y ND' Hx Hy).
Qed.

 
Lemma blks_parts : forall g bi ii bo oo, List.NoDup (gz_blks g) -> gz_in g = Some (bi, ii) -> gz_out g = Some (bo, oo) ->
  bi <> bo /\ (forall b, In b (gz_strm_blks (gz_strm g)) -> b <> bo /\ b <> bi /\ b <> gz_self g).
Proof.
  intros g bi ii bo oo ND Ei Eo. unfold gz_blks in ND. rewrite Ei, Eo in ND.
  pose proof ND as ND1. apply NoDup_app_remove_l in ND1.
  pose proof ND1 as ND2. cbn [app] in ND2. apply NoDup_cons_iff in ND2 as (NI & ND3).
  apply NoDup_cons_iff in ND3 as (NO & _).
  split.
  - intros E. apply NI. rewrite E. left. reflexivity.
  - intros b Hb. split; [|split].
    + intros ->. apply NO. apply in_or_app. right. exact Hb.
    + intros ->. apply NI. right. apply in_or_app. right. exact Hb.
    + intros ->. refine (nodup_app_neq [gz_self g; gz_path_blk g] _ (gz_self g) (gz_self g) ND _ _ eq_refl).
      * left. reflexivity.
      * cbn [app]. right. right. apply in_or_app. right. exact Hb.
Qed.

 
Lemma bytes_from_readable : forall (m : mem) (a : Z) (n : nat), 0 <= a -> a + Z.of_nat n <= 2^64 ->
  (forall i, (i < n)%nat -> exists b, Mem.mrd PS m (Mem.wa (a + Z.of_nat i)) = Some b) ->
  exists bs, length bs = n /\ Mem.bytes_at PS m a bs.
Proof.
  intros m a n. induction n as [|n IH]; intros H0 H1 H.
  - exists []. split; [reflexivity|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - destruct (IH H0 ltac:(lia) (fun i Hi => H i ltac:(lia))) as (bs & Lbs & BA).
    destruct (H n ltac:(lia)) as (b & Eb).
    exists (bs ++ [b]). split; [rewrite app_length; cbn; lia|].
    destruct BA as (B0 & B1 & B2). split; [lia|]. split; [rewrite app_length; cbn; lia|].
    intros i Hi. rewrite app_length in Hi. cbn in Hi.
    destruct (Nat.lt_ge_cases i (length bs)) as [Hl|Hl].
    + rewrite nth_error_app1 by lia. exact (B2 i Hl).
    + assert (Ei : i = n) by lia. subst i. rewrite nth_error_app2 by lia. rewrite Lbs, Nat.sub_diag. cbn. exact Eb.
Qed.

 
Lemma rw_cells_readable : forall (m : mem) A cs x, rw_cells PS m A cs -> A <= x < A + Z.of_nat (cells_size cs) ->
  exists b, Mem.mrd PS m (Mem.wa x) = Some b.
Proof.
  intros m A cs x RW Hx. unfold Step.rw_cells, Cells.cells_at in RW. destruct RW as [[W BA] _].
  destruct BA as (B0 & B1 & B2). pose proof (Cells.cells_bytes_length cs W) as Lb.
  pose proof (B2 (Z.to_nat (x - A)) ltac:(lia)) as E. rewrite Z2Nat.id in E by lia.
  replace (A + (x - A)) with x in E by lia.
  destruct (nth_error (cells_bytes cs) (Z.to_nat (x - A))) as [b|] eqn:En; [exists b; exact E|].
  apply nth_error_None in En. lia.
Qed.

 
Lemma mapped_readable : forall (m : mem) a n x, MemRel.mapped m a n -> a <= x < a + n -> 0 <= x < 2^64 ->
  exists b, Mem.mrd PS m (Mem.wa x) = Some b.
Proof.
  intros m a n x MP Hx Hr. assert (Hm : m (Mem.wa x) <> None) by (apply MP; rewrite wa_val by exact Hr; exact Hx).
  unfold Mem.mrd. destruct (m (Mem.wa x)) as [b|]; [exists b; reflexivity| contradiction].
Qed.

 
Lemma rw_cells_writable : forall (m : mem) A cs x, rw_cells PS m A cs -> A <= x < A + Z.of_nat (cells_size cs) ->
  wview PS m (Mem.wa x) <> None.
Proof.
  intros m A cs x RW Hx. unfold Step.rw_cells in RW. destruct RW as [_ (R1 & R2 & R3)].
  pose proof (R3 (x - A) ltac:(lia)) as W. replace (A + (x - A)) with x in W by lia. exact W.
Qed.

 
Lemma cells_collapse : forall (m : mem) A cs, rw_cells PS m A cs -> rw_cells PS m A [CB (cells_size cs) (cells_bytes cs)].
Proof.
  intros m A cs RW. apply (rw_cells_bytes_swap m A cs _ RW).
  - pose proof RW as RW'. unfold Step.rw_cells, Cells.cells_at in RW'. destruct RW' as [[W _] _].
    cbn [cells_wf cell_wf]. split; [exact (Cells.cells_bytes_length cs W)| exact I].
  - cbn [cells_bytes cbytes]. apply app_nil_r.
  - cbn [cells_size csize]. lia.
Qed.

 
Lemma cells_from_rw : forall (m : mem) A n, 0 <= A -> A + Z.of_nat n <= 2^64 ->
  (forall x, A <= x < A + Z.of_nat n -> (exists b, Mem.mrd PS m (Mem.wa x) = Some b) /\ wview PS m (Mem.wa x) <> None) ->
  exists bs, rw_cells PS m A [CB n bs].
Proof.
  intros m A n H0 H1 H.
  destruct (bytes_from_readable m A n H0 H1 (fun i Hi => proj1 (H (A + Z.of_nat i) ltac:(lia)))) as (bs & Lbs & BA).
  exists bs. unfold Step.rw_cells, Cells.cells_at. split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact Lbs| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BA.
  - cbn [cells_size csize]. split; [lia|]. split; [lia|]. intros i Hi. apply (H (A + i)). lia.
Qed.

 
Lemma rw_cells_cons : forall (m : mem) A c cs A', rw_cells PS m A [c] -> A' = A + Z.of_nat (csize c) ->
  rw_cells PS m A' cs -> rw_cells PS m A (c :: cs).
Proof.
  intros m A c cs A' H1 E H2. change (c :: cs) with ([c] ++ cs). apply GzDeflBridgeP.rw_cells_app_d; [exact H1|].
  replace (A + Z.of_nat (cells_size [c])) with A' by (subst A'; cbn; lia). exact H2.
Qed.



Lemma zs_cells_after : forall (m : mem) L HA pv z ist ni ai no ao j1 j2 j3,
  ZiRepP.srep_inf_h ZRepP.HK_ZC m L HA pv z ist -> ZiStmt2DP.zi_cursors m pv ni ai no ao ->
  rw_cells PS m (pv + 12) [CB 4 j1] -> rw_cells PS m (pv + 36) [CB 4 j2] -> rw_cells PS m (pv + 92) [CB 4 j3] ->
  exists zr1 zr2 : list byte, length zr1 = 12%nat /\ length zr2 = 76%nat
    /\ rw_cells PS m pv [C8 (Z_to_bv 64 ni); C4 (Z_to_bv 64 ai); CB 12 zr1; C8 (Z_to_bv 64 no); C4 (Z_to_bv 64 ao);
                       CB 76 zr2].
Proof.
  intros m L HA pv z ist ni ai no ao j1 j2 j3 SR (CNI & CAI & CNO & CAO) P1 P2 P3.
  unfold ZiRepP.srep_inf_h, ZiRepP.srep_inf_hz in SR. destruct SR as (s' & _ & X).
  unfold ZiRepP.srep_inf_x_hz in X. destruct X as (S & Wn & h & SAt).
  unfold ZiRepP.srep_inf_at_hz in SAt. destruct SAt as (ZS & _).
  unfold ZRepP.zsrep_hz in ZS.
  destruct ZS as (CS & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma & _ & CMSG) & (ni0 & ai0 & no0 & ao0 & rs0 & _ & _ & _ & _
                  & CRS) & _).
  assert (R1 : rw_cells PS m (pv + 12) [CB 4 j1; C8 (Z_to_bv 64 (ZIface.zs_total_in z))]).
  { apply (rw_cells_cons m _ _ _ (pv + 16) P1); [cbn; lia| exact CTI]. }
  assert (R2 : rw_cells PS m (pv + 36)
                 [CB 4 j2; C8 (Z_to_bv 64 (ZIface.zs_total_out z)); C8 (Z_to_bv 64 ma); C8 (Z_to_bv 64 S);
                  C8 (Z_to_bv 64 (ZRepP.hk_za ZRepP.HK_ZC)); C8 (Z_to_bv 64 (ZRepP.hk_zf ZRepP.HK_ZC)); C8 (Z_to_bv 64 0);
                  C4 (Z_to_bv 64 (ZIface.zs_data_type z)); CB 4 j3; C8 (Z_to_bv 64 (ZIface.zs_adler z)); C8 rs0]).
  { apply (rw_cells_cons m _ _ _ (pv + 40) P2); [cbn; lia|].
    apply (rw_cells_cons m _ _ _ (pv + 48) CTO); [cbn; lia|].
    apply (rw_cells_cons m _ _ _ (pv + 56) CMSG); [cbn; lia|].
    apply (rw_cells_cons m _ _ _ (pv + 64) CS); [cbn; lia|].
    apply (rw_cells_cons m _ _ _ (pv + 72) CZA); [cbn; lia|].
    apply (rw_cells_cons m _ _ _ (pv + 80) CZF); [cbn; lia|].
    apply (rw_cells_cons m _ _ _ (pv + 88) COP); [cbn; lia|].
    apply (rw_cells_cons m _ _ _ (pv + 92) CDT); [cbn; lia|].
    apply (rw_cells_cons m _ _ _ (pv + 96) P3); [cbn; lia|].
    apply (rw_cells_cons m _ _ _ (pv + 104) CAD); [cbn; lia|].
    exact CRS. }
  apply cells_collapse in R1. apply cells_collapse in R2.
  exists (cells_bytes [CB 4 j1; C8 (Z_to_bv 64 (ZIface.zs_total_in z))]),
    (cells_bytes [CB 4 j2; C8 (Z_to_bv 64 (ZIface.zs_total_out z)); C8 (Z_to_bv 64 ma); C8 (Z_to_bv 64 S);
                  C8 (Z_to_bv 64 (ZRepP.hk_za ZRepP.HK_ZC)); C8 (Z_to_bv 64 (ZRepP.hk_zf ZRepP.HK_ZC)); C8 (Z_to_bv 64 0);
                  C4 (Z_to_bv 64 (ZIface.zs_data_type z)); CB 4 j3; C8 (Z_to_bv 64 (ZIface.zs_adler z)); C8 rs0]).
  pose proof P1 as P1'. unfold Step.rw_cells, Cells.cells_at in P1'. destruct P1' as [[W1 _] _].
  pose proof P2 as P2'. unfold Step.rw_cells, Cells.cells_at in P2'. destruct P2' as [[W2 _] _].
  pose proof P3 as P3'. unfold Step.rw_cells, Cells.cells_at in P3'. destruct P3' as [[W3 _] _].
  cbn [cells_wf cell_wf] in W1, W2, W3. destruct W1 as (W1 & _). destruct W2 as (W2 & _). destruct W3 as (W3 & _).
  split; [cbn [cells_bytes cbytes]; rewrite !app_length, W1; reflexivity|].
  split; [cbn [cells_bytes cbytes]; rewrite !app_length, W2, W3; reflexivity|].
  replace (pv + AddrPS.o_z_stream__next_in) with pv in CNI by lia.
  apply (rw_cells_cons m _ _ _ (pv + 8) CNI); [cbn; lia|].
  apply (rw_cells_cons m _ _ _ (pv + 12) CAI); [cbn; lia|].
  apply (rw_cells_cons m _ _ _ (pv + 24) R1); [cbn; lia|].
  apply (rw_cells_cons m _ _ _ (pv + 32) CNO); [cbn; lia|].
  apply (rw_cells_cons m _ _ _ (pv + 36) CAO); [cbn; lia|].
  exact R2.
Qed.

 
Lemma blks_nd_facts : forall g, List.NoDup (gz_blks g) ->
  gz_path_blk g <> gz_self g /\ ~ In (gz_path_blk g) (gz_strm_blks (gz_strm g))
  /\ (forall bo oo, gz_out g = Some (bo, oo) -> gz_path_blk g <> bo)
  /\ (forall b s, gz_msg g = GzMsg b s ->
        b <> gz_self g /\ ~ In b (gz_strm_blks (gz_strm g)) /\ (forall bo oo, gz_out g = Some (bo, oo) -> b <> bo))
  /\ (forall bi ii, gz_in g = Some (bi, ii) -> bi <> gz_self g /\ ~ In bi (gz_strm_blks (gz_strm g))
        /\ (forall bo oo, gz_out g = Some (bo, oo) -> bi <> bo)).
Proof.
  intros g ND. pose proof ND as N0. unfold gz_blks in N0.
  cbn [app] in N0. apply NoDup_cons_iff in N0 as (NS & N1). apply NoDup_cons_iff in N1 as (NP & N2).
  split; [intros E; apply NS; rewrite <- E; left; reflexivity|].
  split; [intros H; apply NP; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact H|].
  split; [intros bo oo Eo E; apply NP; rewrite Eo; apply in_or_app; right; apply in_or_app; left; rewrite E; left;
          reflexivity|].
  split.
  - intros b s Em. split; [|split].
    + intros E. apply NS. right. rewrite <- E. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left.
      rewrite Em. left. reflexivity.
    + intros H. pose proof N2 as N3. apply NoDup_app_remove_l in N3. apply NoDup_app_remove_l in N3.
      rewrite Em in N3. cbn [app] in N3. apply NoDup_cons_iff in N3 as (NI & _). exact (NI H).
    + intros bo oo Eo E. pose proof N2 as N3. apply NoDup_app_remove_l in N3. rewrite Eo, Em in N3. cbn [app] in N3.
      apply NoDup_cons_iff in N3 as (NI & _). apply NI. left. exact E.
  - intros bi ii Ei. split; [|split].
    + intros E. apply NS. right. rewrite <- E. apply in_or_app; left. rewrite Ei. left. reflexivity.
    + intros H. rewrite Ei in N2. cbn [app] in N2. apply NoDup_cons_iff in N2 as (NI & _). apply NI.
      apply in_or_app; right. apply in_or_app; right. exact H.
    + intros bo oo Eo E. rewrite Ei, Eo in N2. cbn [app] in N2. apply NoDup_cons_iff in N2 as (NI & _). apply NI.
      left. symmetry. exact E.
Qed.

 
Lemma inbuf_reslice : forall (m : mem) ia (ii : list Z) q n k j1 j2,
  0 <= q -> 0 <= k <= n -> q + n <= Z.of_nat (length ii) ->
  rw_cells PS m ia [CB (Z.to_nat q) j1; CB (Z.to_nat (q + n - q)) (zbytes (gz_slice ii q (q + n)));
                    CB (length ii - Z.to_nat (q + n)) j2] ->
  exists j1' j2', rw_cells PS m ia [CB (Z.to_nat (q + k)) j1';
                                    CB (Z.to_nat (q + k + (n - k) - (q + k))) (zbytes (gz_slice ii (q + k) (q + k + (n - k))));
                                    CB (length ii - Z.to_nat (q + k + (n - k))) j2'].
Proof.
  intros m ia ii q n k j1 j2 Hq Hk Hn RC.
  set (S := gz_slice ii q (q + n)) in *.
  assert (LS : length S = Z.to_nat n).
  { unfold S, gz_slice. rewrite firstn_length_le; [lia|]. rewrite skipn_length. lia. }
  assert (ES : gz_slice ii (q + k) (q + k + (n - k)) = skipn (Z.to_nat k) S).
  { unfold S, gz_slice. rewrite skipn_firstn_comm, skipn_skipn. f_equal; [lia|]. f_equal. lia. }
  exists (j1 ++ zbytes (firstn (Z.to_nat k) S)), j2.
  apply (rw_cells_bytes_swap m ia _ _ RC).
  - pose proof RC as RC'. unfold Step.rw_cells, Cells.cells_at in RC'. destruct RC' as [[W _] _].
    cbn [cells_wf cell_wf] in W |- *. destruct W as (W1 & W2 & W3 & _).
    rewrite ES. unfold zbytes in *. rewrite app_length, !map_length, firstn_length_le by lia.
    rewrite skipn_length. split; [lia|]. split; [lia|]. split; [rewrite W3; f_equal; lia| exact I].
  - cbn [cells_bytes cbytes]. rewrite ES. unfold zbytes.
    replace (map (Z_to_bv 8) S) with (map (Z_to_bv 8) (firstn (Z.to_nat k) S) ++ map (Z_to_bv 8) (skipn (Z.to_nat k) S))
      by (rewrite <- map_app, firstn_skipn; reflexivity).
    rewrite <- !app_assoc. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

 
Lemma inbuf_empty : forall (m : mem) ia (ii : list Z) q n j1 j2,
  0 <= q -> 0 <= n -> q + n <= Z.of_nat (length ii) ->
  rw_cells PS m ia [CB (Z.to_nat q) j1; CB (Z.to_nat (q + n - q)) (zbytes (gz_slice ii q (q + n)));
                    CB (length ii - Z.to_nat (q + n)) j2] ->
  exists j1' j2', rw_cells PS m ia [CB (Z.to_nat 0) j1'; CB (Z.to_nat (0 - 0)) (zbytes (gz_slice ii 0 0));
                                    CB (length ii - Z.to_nat 0) j2'].
Proof.
  intros m ia ii q n j1 j2 Hq Hn Hl RC.
  exists [], (j1 ++ zbytes (gz_slice ii q (q + n)) ++ j2).
  apply (rw_cells_bytes_swap m ia _ _ RC).
  - pose proof RC as RC'. unfold Step.rw_cells, Cells.cells_at in RC'. destruct RC' as [[W _] _].
    cbn [cells_wf cell_wf] in W |- *. destruct W as (W1 & W2 & W3 & _).
    split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
    rewrite !app_length, W1, W2, W3. lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

 
Lemma rclr_sub : forall (LBx : list block) SP A n A' n', RCLR LBx SP A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  RCLR LBx SP A' n'.
Proof.
  intros LBx SP A n A' n' H H1 H2 H3.
  destruct H as [H|[(Ia & Ib & Ic & Id & Ie & If)|(k & Hk & K1 & K2)]]; [left; lia| right; left|].
  - split; [lia|]. split; [lia|].
    split; [destruct Ic; [left| right]; lia|]. split; [destruct Id; [left| right]; lia|].
    split; [destruct Ie; [left| right]; lia| destruct If; [left| right]; lia].
  - right; right. exists k. split; [exact Hk| lia].
Qed.

 
Lemma pad_place_of : forall (m : mem) inp, 4 <= inp -> inp <= 2^64 ->
  (forall x, inp - 4 <= x < inp -> exists b, Mem.mrd PS m (Mem.wa x) = Some b) -> InflPadPlace.pad_place PS m inp.
Proof.
  intros m inp H0 H1 H.
  destruct (bytes_from_readable m (inp - 4) 4 ltac:(lia) ltac:(cbn; lia)
              (fun i Hi => H (inp - 4 + Z.of_nat i) ltac:(lia))) as (bs & Lbs & BA).
  exists (map bv_unsigned bs). split.
  - split; [rewrite map_length; exact Lbs|]. intros i Hi.
    rewrite (nth_indep _ 0 (bv_unsigned (Z_to_bv 8 0))) by (rewrite map_length, Lbs; lia).
    rewrite map_nth. pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) bs (Z_to_bv 8 0))) as R.
    change (bv_modulus 8) with 256 in R. lia.
  - unfold Stdio.to_bytes. rewrite map_map.
    replace (map (fun x => Z_to_bv 8 (bv_unsigned x)) bs) with bs; [exact BA|].
    rewrite <- (map_id bs) at 1. apply map_ext. intros x. symmetry.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

 
Lemma bmap_app_front : forall nb (NL : list block) bl (LBL : list block) b, LibBlkMap.lbl_rel nb NL ->
  In b (map fst nb) -> exists k, LibBlkMap.bmap (nb ++ bl) (NL ++ LBL) b = Some k /\ In k NL.
Proof.
  induction nb as [|[b' [q n]] nb IH]; intros [|k0 NL] bl LBL b R Hb; cbn in R, Hb; try contradiction.
  destruct R as (E1 & E2 & R'). cbn [app LibBlkMap.bmap].
  destruct (N.eqb b' b) eqn:E.
  - exists k0. split; [reflexivity| left; reflexivity].
  - destruct Hb as [Hb|Hb]; [apply N.eqb_neq in E; contradiction|].
    destruct (IH NL bl LBL b R' Hb) as (k & Ek & Hk). exists k. split; [exact Ek| right; exact Hk].
Qed.

 
Lemma blks_dg2c : forall g ri, gz_blks (GzDcL0.dg2c g ri) =
  [gz_self g; gz_path_blk g] ++ (match gz_in g with Some (b, _) => [b] | None => [] end
  ++ (match gz_out g with Some (b, _) => [b] | None => [] end
  ++ (match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end ++ gz_inf_blks (fst (fst ri))))).
Proof. intros g ri. reflexivity. Qed.

Lemma blks_dg2c_cases : forall g ri z ist nbids b, gz_strm g = GzInf z ist ->
  Permutation (nbids ++ LibInvD.inf_blks ist) (LibInvD.inf_blks (fst (fst ri))) ->
  In b (gz_blks (GzDcL0.dg2c g ri)) -> In b nbids \/ In b (gz_blks g).
Proof.
  intros g ri z ist nbids b HS P Hb. rewrite blks_dg2c in Hb.
  assert (Eg : gz_blks g = [gz_self g; gz_path_blk g] ++ (match gz_in g with Some (b, _) => [b] | None => [] end
    ++ (match gz_out g with Some (b, _) => [b] | None => [] end
    ++ (match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end ++ gz_inf_blks ist))))
    by (unfold gz_blks; rewrite HS; reflexivity).
  rewrite Eg.
  apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [right; apply in_or_app; left; exact Hb|].
  apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [right; apply in_or_app; right; apply in_or_app; left; exact Hb|].
  apply in_app_or in Hb. destruct Hb as [Hb|Hb].
  { right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left. exact Hb. }
  apply in_app_or in Hb. destruct Hb as [Hb|Hb].
  { right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left. exact Hb. }
  assert (Hb' : In b (nbids ++ LibInvD.inf_blks ist)) by (apply (Permutation_in _ (Permutation_sym P)); exact Hb).
  apply in_app_or in Hb'. destruct Hb' as [Hb'|Hb']; [left; exact Hb'|].
  right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. exact Hb'.
Qed.

Lemma nodup_app_intro : forall {A} (l1 l2 : list A), List.NoDup l1 -> List.NoDup l2 ->
  (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|a l1 IH]; intros l2 N1 N2 D; [exact N2|]. cbn.
  apply NoDup_cons_iff in N1 as (NI & N1'). apply NoDup_cons.
  - intros H. apply in_app_or in H. destruct H as [H|H]; [exact (NI H)| exact (D a (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros x Hx; exact (D x (or_intror Hx))].
Qed.

Lemma perm_front : forall {A} (X S S' F : list A), Permutation (F ++ S) S' -> Permutation (X ++ S') (F ++ X ++ S).
Proof.
  intros A X S S' F H. apply Permutation_trans with (X ++ (F ++ S)).
  - apply Permutation_app_head. apply Permutation_sym. exact H.
  - apply Permutation_app_swap_app.
Qed.

 
Lemma blks_dg2c_nodup : forall g ri z ist nbids, gz_strm g = GzInf z ist ->
  Permutation (nbids ++ LibInvD.inf_blks ist) (LibInvD.inf_blks (fst (fst ri))) ->
  List.NoDup nbids -> List.NoDup (gz_blks g) -> (forall b, In b nbids -> ~ In b (gz_blks g)) ->
  List.NoDup (gz_blks (GzDcL0.dg2c g ri)).
Proof.
  intros g ri z ist nbids HS P N1 N2 D.
  set (X := [gz_self g; gz_path_blk g] ++ (match gz_in g with Some (b, _) => [b] | None => [] end
              ++ (match gz_out g with Some (b, _) => [b] | None => [] end
              ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end))).
  assert (E1 : gz_blks (GzDcL0.dg2c g ri) = X ++ LibInvD.inf_blks (fst (fst ri)))
    by (unfold X; rewrite <- !app_assoc; reflexivity).
  assert (E2 : gz_blks g = X ++ LibInvD.inf_blks ist)
    by (unfold X; rewrite <- !app_assoc; unfold gz_blks; rewrite HS; reflexivity).
  rewrite E1. apply (Permutation_NoDup (Permutation_sym (perm_front X _ _ nbids P))).
  rewrite <- E2. exact (nodup_app_intro nbids (gz_blks g) N1 N2 D).
Qed.

Section DcConc.
  Context {rc : runConstT}.
  Variables (Dz Tz : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : word) (j : list byte) (m1 : mem) (b0 : Z) (W : Z -> Prop).
  Hypothesis PRE0 : GzZrC0.ZCPRE Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDz : 96 <= Dz.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.

  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -96)).
   
  Variable ra1 : word.
  Hypothesis PRE1 : GzZrC0.ZCPRE (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.

   
  Lemma pre0_facts : ATOP <= lo /\ lo <= bv_unsigned sp - Dz /\ tp = Z_to_bv 64 GzCallConcP.gzc_RATP
                     /\ bv_unsigned sp <= 2^47.
  Proof.
    destruct (GzZrC1b.zcpre_mem Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (_ & _ & Hlo).
    pose proof PRE0 as [DP XP].
    destruct DP as (_ & _ & _ & _ & HSPB & _ & _ & _ & HAT & _). destruct XP as (Etp & _ & _ & _ & HB47 & _).
    split; [exact HAT|]. split; [exact Hlo|]. split; [exact Etp| lia].
  Qed.

  Lemma spk_val : bv_unsigned spk = bv_unsigned sp + -96.
  Proof.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof (@ATOP_lo rc) as AL.
    apply unsigned_lit. lia.
  Qed.

  Lemma heap_below : forall st (LBx : list block) m a, RHEAPP st LBx m -> GzCallP.gz_in_blks LBx a ->
    a < bv_unsigned spk.
  Proof.
    intros st LBx m a RH (k & Hk & Ha).
    destruct (GzCallConcP.gzc_rheap_below st LBx m k RH Hk) as (_ & _ & H2).
    destruct pre0_facts as (HAT & Hlo & _ & _). rewrite spk_val. lia.
  Qed.
  Definition Xe (a : Z) : Prop := gzfp (Lof d0 LBL0) p g0 a.
  Definition Fr (a : Z) : Prop :=
    ~ RCLP (LB ++ LBL0) (bv_unsigned spk) a /\ ~ GzCallP.gz_in_blks LBL0 a.
  Definition Xc (a : Z) : Prop := Xe a \/ W a \/ Fr a.
   
  Definition frc : list cell :=
    [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

   
  Definition repc (m : mem) (L : N -> option block) (g : gzst) (no ao : Z) : Prop :=
    exists (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte),
      blk_is L (gz_self g) p 248
      /\ rw_cells PS m p (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
      /\ gz_ranges g
      /\ gzrest PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g pa ma ia oa
      /\ (gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
      /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
      /\ gz_apart L g p.

  Lemma repc_gzrep : forall m L g no ao, repc m L g no ao -> gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g.
  Proof.
    intros m L g no ao (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & H).
    exists pa, ma, ia, oa, nx, st', jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2. exact H.
  Qed.

   
  Lemma repc_cursor : forall m L g no ao, repc m L g no ao -> gz_has_def g = false ->
    rw_cells PS m (p + 160) [C8 (Z_to_bv 64 no)] /\ rw_cells PS m (p + 168) [C4 (Z_to_bv 64 ao)].
  Proof.
    intros m L g no ao (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & _ & Hc & _) HD.
    rewrite (gz_cells_cursor_split g pa ma ia oa nx st' jk hw ef rs fn ni no ao no ao q1 q2 q3 q4) in Hc.
    apply GzDeflBridgeP.rw_cells_split_d in Hc as (_ & HMS). apply GzDeflBridgeP.rw_cells_split_d in HMS as (HM & _).
    rewrite gz_cells_lo29_size in HM. unfold pick, c8, c4 in HM. rewrite HD in HM.
    change (rw_cells PS m (p + Z.of_nat 160) ([Cells.C8 (Z_to_bv 64 no)] ++ [Cells.C4 (Z_to_bv 64 ao)])) in HM.
    apply GzDeflBridgeP.rw_cells_split_d in HM as (H1 & H2).
    change (Z.of_nat 160) with 160 in H1. split; [exact H1|].
    match type of H2 with rw_cells _ _ ?A _ => replace A with (p + 168) in H2 by (cbn; lia) end. exact H2.
  Qed.

  

  Variable POUT : Z -> Z -> Prop.
  Definition outf (had : Z) : Prop :=
    had < 2^31 /\ 0 < b0 /\ POUT b0 had /\ b0 + had <= B
    /\ (forall a, b0 <= a < b0 + had -> W a)
    /\ (forall a, b0 <= a < b0 + had -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
    /\ 0 < had /\ (forall a, b0 <= a < b0 + had -> a < bv_unsigned spk \/ bv_unsigned sp <= a).

   
  Definition INVC (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) (had : Z) (acc : list Z)
      : Prop :=
    (forall (D T : Z) (ra' : word), 0 <= D -> D + 96 <= Dz -> 0 <= T -> DState.d_alloc_n d + T < 2^31 ->
       bv_unsigned ra' mod 2 = 0 -> GzZrC0.ZCPRE D T m st d LB LBL ra' spk tp fc lo B)
    /\ GzZrC1.ZCPOSTC spk tp LB LBL0 Xc lo m1 st d m LBL fc B
    /\ (forall k, In k LBL0 -> In k LBL \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> Xe a))
    /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d0 d LBL0 LBL
    /\ (forall a, gzfp (Lof d LBL) p g a -> Xe a \/ ~ GzCallP.gz_in_blks (LB ++ LBL0) a)
    /\ rw_cells PS m (bv_unsigned sp + -96) frc
    /\ (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a)
    /\ DState.d_alloc_n d0 <= DState.d_alloc_n d
    /\ repc m (Lof d LBL) g (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc))
    /\ gz_in_heap (Lof d LBL) g LBL
    /\ (exists junk : list byte,
          rw_cells PS m b0 [CB (length acc) (zbytes acc); CB (Z.to_nat (had - Z.of_nat (length acc))) junk])
    /\ (forall a, b0 <= a < b0 + had -> ~ (p <= a < p + 248))
    /\ Z.of_nat (length acc) <= had /\ 0 <= b0 /\ b0 + had < 2^64
    /\ GzReadM.gz_rhinv g /\ -2^31 <= gz_junk g < 2^31
    /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
    /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))
    /\ (forall a, b0 <= a < b0 + had -> RCLP (LB ++ LBL) (bv_unsigned spk) a
                                         /\ ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a)
    /\ (forall a, b0 <= a < b0 + had -> forall b s k, gz_msg g = GzMsg b s -> Lof d LBL b = Some k ->
          ~ (blk_addr k <= a < blk_addr k + blk_size k))
    /\ 0 < gz_size g /\ gz_how g <> COPY
    /\ (forall a, b0 <= a < b0 + had -> forall b k, In b (gz_blks g) -> b <> gz_self g -> Lof d LBL b = Some k ->
          blk_addr k <= a < blk_addr k + blk_size k -> exists oo, gz_out g = Some (b, oo))
    /\ outf had
    /\ gz_have g = 0
    /\ RCLR (LB ++ LBL) (bv_unsigned spk) b0 had
    /\ (forall b, In b (gz_blks g0) -> In b (gz_blks g) -> Lof d LBL b = Lof d0 LBL0 b).

   
  Lemma inv_mi : forall m st d LBL fc g had acc, INVC m st d LBL fc g had acc -> mem_inv PS m.
  Proof.
    intros m st d LBL fc g had acc (_ & CP & _). destruct CP as [DP _]. destruct DP as (MI & _). exact MI.
  Qed.

  Lemma inv_heap : forall m st d LBL fc g had acc, INVC m st d LBL fc g had acc ->
    RHEAPP st (LB ++ LBL) m.
  Proof.
    intros m st d LBL fc g had acc (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & RH & _). exact RH.
  Qed.

   
  Lemma inv_state_listed : forall m st d LBL fc g had acc, INVC m st d LBL fc g had acc ->
    exists k, In k (LB ++ LBL) /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k.
  Proof.
    intros m st d LBL fc g had acc INV.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & REP & _).
    destruct REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & BI & _).
    destruct BI as (k & Ek & Eka & Hks).
    exists k. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek)| lia].
  Qed.

  Lemma inv_freed_listed : forall (d : DS) (LBL : list block) g (b : N) (k : block),
    gz_msg_freed g = Some b -> Lof d LBL b = Some k -> In k (LB ++ LBL).
  Proof. intros d LBL g b k _ Ek. apply in_or_app; right. exact (LibBlkMap.bmap_In _ _ _ _ Ek). Qed.

   
  Lemma HX_cells_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    (exists (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
       rw_cells PS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
       /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
       /\ ao = had - Z.of_nat (length acc))
    /\ GzStateP.gz_has_def g = false /\ GzStateP.gz_rd g = true /\ mem_inv PS m.
  Proof.
    intros had acc g m st d LBL fc INV.
    pose proof (inv_mi m st d LBL fc g had acc INV) as MI.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & REP & _ & _ & _ & _ & _ & _ & RH & _).
    destruct REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 &
                     _ & Hc & L1 & L2 & L3 & L4 & _).
    split; [| split; [exact (rhinv_hasdef g RH)| split; [exact (rhinv_rd g RH)| exact MI]]].
    exists pa, ma, ia, oa, nx, st', jk, hw, ef, rs, fn, ni, (b0 + Z.of_nat (length acc)), (had - Z.of_nat (length acc)),
      pad1, pad2, zr1, zr2.
    exact (conj Hc (conj L1 (conj L2 (conj L3 (conj L4 eq_refl))))).
  Qed.

  Lemma HX_junkr_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc -> -2^31 <= gz_junk g < 2^31.
  Proof.
    intros had acc g m st d LBL fc INV.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & JR & _). lia.
  Qed.

  Lemma HX_errw_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc -> sx32 (wz (gz_err g)) = wz (gz_err g).
  Proof.
    intros had acc g m st d LBL fc INV.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RH & _).
    destruct RH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). cbn [In] in E.
    destruct E as [E|[E|[E|[E|[E|[E|[]]]]]]]; rewrite <- E; vm_compute; reflexivity.
  Qed.

  Lemma HX_errr_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc -> gz_s32 (gz_err g).
  Proof.
    intros had acc g m st d LBL fc INV.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & REP & _).
    destruct REP as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & _ & _ & _ & _ & _ & _
                     & RG & _).
    destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G19 & _). exact G19.
  Qed.

  Lemma HX_req_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    forall s, Z.of_nat (length s) <= 40 -> forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s)).
  Proof.
    intros had acc g m st d LBL fc INV s Hs b.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RH & _).
    pose proof (GzReadM.gz_rhinv_path_req g RH) as PR.
    cbn [ZLiftFacts.req_okT]. unfold gz_msg_size.
    match goal with |- _ <= _ <= ?M => assert (EM : M = 8388640) by reflexivity; rewrite EM end.
    lia.
  Qed.

   
  Lemma lit_clause : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (a : Z) (s : list Z),
    INVC m st d LBL fc g had acc ->
    RoLitP.ro_lit a s -> GzDcM.slack_ok_b (a + Z.of_nat (length s) + 1) = true ->
    0 < a -> Z.of_nat (length s) <= 40 -> a + Z.of_nat (length s) + 8 <= 2^47 ->
    GzDcL.msg_clause p spk tp LB m LBL d g a s.
  Proof.
    intros had acc g m st d LBL fc a s INV RL SB Ha Hl Hb.
    pose proof (inv_mi m st d LBL fc g had acc INV) as MI.
    pose proof (inv_heap m st d LBL fc g had acc INV) as RHP.
    pose proof (inv_state_listed m st d LBL fc g had acc INV) as STB.
    pose proof RL as (RO & _).
    unfold GzDcL.msg_clause.
    exact (GzDcM.lit_msg_pre (fun _ _ => True) RCLP SchedRepS.sched_fpS AddrPS.d_fabsent m (LB ++ LBL)
             spk tp (Lof d LBL) p g a s MI RL SB Ha Hl Hb I
             (fun x Hx => GzDcM.ro_not_error_x st (LB ++ LBL) m (Lof d LBL) p g x RHP STB
                            (fun b k Eb Ek => inv_freed_listed d LBL g b k Eb Ek) (RO x Hx) ltac:(lia))).
  Qed.

  Lemma HX_lit_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    GzDcL.msg_clause p spk tp LB m LBL d g AddrPS.a_gz_decomp_1 GzReadM.msg_inflate_corrupt
    /\ GzDcL.msg_clause p spk tp LB m LBL d g AddrPS.a_gz_decomp_2 GzReadM.msg_oom
    /\ GzDcL.msg_clause p spk tp LB m LBL d g AddrPS.a_gz_decomp_3 GzReadM.msg_data_error.
  Proof.
    intros had acc g m st d LBL fc INV.
    split; [|split].
    - apply (lit_clause had acc g m st d LBL fc); [exact INV| | vm_compute; reflexivity| lia| vm_compute; easy| vm_compute; easy].
      apply RoLitP.gz_ro_lits_ok. unfold RoLitP.gz_ro_lits. cbn [In]. repeat first [left; reflexivity | right].
    - apply (lit_clause had acc g m st d LBL fc); [exact INV| | vm_compute; reflexivity| lia| vm_compute; easy| vm_compute; easy].
      apply RoLitP.gz_ro_lits_ok. unfold RoLitP.gz_ro_lits. cbn [In]. repeat first [left; reflexivity | right].
    - apply (lit_clause had acc g m st d LBL fc); [exact INV| | vm_compute; reflexivity| lia| vm_compute; easy| vm_compute; easy].
      apply RoLitP.gz_ro_lits_ok. unfold RoLitP.gz_ro_lits. cbn [In]. repeat first [left; reflexivity | right].
  Qed.

  Lemma HX_lit4_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc -> GzDcL.msg_clause p spk tp LB m LBL d g AddrPS.a_gz_decomp_4 GzReadM.msg_unexpected_eof.
  Proof.
    intros had acc g m st d LBL fc INV.
    apply (lit_clause had acc g m st d LBL fc); [exact INV| | vm_compute; reflexivity| lia| vm_compute; easy| vm_compute; easy].
    apply RoLitP.gz_ro_lits_ok. unfold RoLitP.gz_ro_lits. cbn [In]. repeat first [left; reflexivity | right].
  Qed.

   
  Lemma zmsgP_eq : forall msg, ZRepP.zmsgP msg = ZdStmtDP.zmsgP msg.
  Proof. intros msg. reflexivity. Qed.

  Lemma HX_mw_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    exists mw, rw_cells PS m (p + 184) [C8 (wz mw)] /\ 0 <= mw < 2^64
      /\ (mw =? 0) = (ZIface.zs_msg z =? ZIface.MSG_NULL)
      /\ (mw <> 0 -> GzDcL.msg_clause p spk tp LB m LBL d g mw (ZApiMisc.zmsg (ZIface.zs_msg z))).
  Proof.
    intros had acc g m st d LBL fc z ist INV HS.
    pose proof (inv_mi m st d LBL fc g had acc INV) as MI.
    pose proof (inv_heap m st d LBL fc g had acc INV) as RHP.
    pose proof (inv_state_listed m st d LBL fc g had acc INV) as STB.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & REP & _).
    destruct REP as (pa & ma0 & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 &
                     _ & _ & _ & _ & _ & _ & _ & RST & _).
    destruct RST as (_ & _ & _ & _ & SOK).
    unfold gz_strm_ok in SOK. rewrite HS in SOK.
    unfold GzRepsC.gz_infrepC in SOK. destruct SOK as (HA & SR).
    unfold ZiRepP.srep_inf_h, ZiRepP.srep_inf_hz in SR. destruct SR as (s' & _ & X).
    unfold ZiRepP.srep_inf_x_hz in X. destruct X as (S & Wn & h & SAt).
    unfold ZiRepP.srep_inf_at_hz in SAt. destruct SAt as (ZS & _).
    unfold ZRepP.zsrep_hz in ZS.
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & ZM & CELL) & _).
    exists ma.
    match type of CELL with rw_cells _ _ ?A _ => replace A with (p + 184) in CELL by lia end.
    pose proof ZM as ZM'. rewrite zmsgP_eq in ZM'.
    pose proof (P_zmsgstr.zmsgPr2_null (ZIface.zs_msg z) ma ZM') as NUL.
    split; [exact CELL|].
    destruct (Z.eq_dec ma 0) as [E0|N0].
    - subst ma. split; [lia|]. split.
      + rewrite Z.eqb_refl. symmetry. apply Z.eqb_eq. apply NUL. reflexivity.
      + intros C. exfalso. apply C. reflexivity.
    - destruct (P_zmsgstr.zmsgPr2_str m (ZIface.zs_msg z) ma MI ZM' N0)
        as (BY & _ & SL7 & L40 & RNG & _).
      split; [lia|]. split.
      + rewrite (proj2 (Z.eqb_neq ma 0) N0). symmetry. apply Z.eqb_neq. intros E. apply N0. apply NUL. exact E.
      + intros _.
        pose proof (RoLitP.zmsg_ro_lit (ZIface.zs_msg z) ma ZM N0) as RL.
        pose proof RL as (RO & BYS & FB).
        set (s := ZApiMisc.zmsg (ZIface.zs_msg z)) in *.
        set (sl := Stdio.to_bytes (P_zmsgstr.zmsg_slackP_r2 (ZIface.zs_msg z))) in *.
        assert (LS : length (Stdio.to_bytes s) = length s) by (unfold Stdio.to_bytes; apply map_length).
        assert (L40' : Z.of_nat (length s) <= 40) by (rewrite <- LS; lia).
        assert (SLB : Mem.bytes_at PS m (ma + Z.of_nat (length s) + 1) sl).
        { assert (BY' : Mem.bytes_at PS m ma ((Stdio.to_bytes s ++ [Z_to_bv 8 0]) ++ sl))
            by (rewrite <- app_assoc; exact BY).
          pose proof (bytes_at_skip m ma _ _ BY') as SK. rewrite app_length, LS in SK. cbn [length] in SK.
          replace (ma + Z.of_nat (length s + 1)) with (ma + Z.of_nat (length s) + 1) in SK by lia. exact SK. }
        unfold GzDcL.msg_clause.
        split; [unfold GzCallP.cstr_at; split; [exact (BYS m MI)| split; [exact FB| exact I]]|].
        split; [lia|]. split; [exact L40'|].
        exists sl. rewrite SL7.
        split; [|split; [|split]].
        * unfold GzOpenS.msg_slack. split; [exact SLB|].
          pose proof (Z.mod_pos_bound (- (ma + Z.of_nat (length s) + 1)) 8 ltac:(lia)). cbn [Z.of_nat Pos.of_succ_nat]. lia.
        * intros x Hx. right. apply RO. cbn [Z.of_nat Pos.of_succ_nat] in Hx. lia.
        * intros x Hx. cbn [Z.of_nat Pos.of_succ_nat] in Hx.
          exact (GzDcM.ro_not_error_x st (LB ++ LBL) m (Lof d LBL) p g x RHP STB
                   (fun b k Eb Ek => inv_freed_listed d LBL g b k Eb Ek) (RO x ltac:(lia)) ltac:(lia)).
        * cbn [Z.of_nat Pos.of_succ_nat]. lia.
  Qed.

   
   
  Lemma frame_store : forall (m m' : mem) (Wn : Z -> Prop), Frame.wmono PS m m' ->
    (forall x : word, ~ Wn (bv_unsigned x) -> m' x = m x) -> (forall a, Wn a -> a < bv_unsigned spk) ->
    rw_cells PS m (bv_unsigned sp + -96) frc -> rw_cells PS m' (bv_unsigned sp + -96) frc.
  Proof.
    intros m m' Wn WM Hout HW FR.
    apply (GzStateP.rw_cells_agree PS m m' _ _ FR WM).
    intros a Ha. change (Z.of_nat (cells_size frc)) with 96 in Ha.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof spk_val as Ek. pose proof (@ATOP_lo rc) as AL.
    apply Hout. rewrite (wa_val a ltac:(lia)). intros Hw. pose proof (HW a Hw). lia.
  Qed.

   
  Lemma HX_junk0_c : forall (had : Z) (acc : list Z) (g : gzst) (m m' : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    INVC m st d LBL fc g had acc ->
    rw_cells PS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    munch [(p + 68, p + 72)] m m' -> wmono PS m m' -> mem_inv PS m' ->
    rw_cells PS m' p (GzStateP.gz_cells (gz_set_junk 0 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    INVC m' st d LBL fc (gz_set_junk 0 g) had acc.
  Proof.
    intros had acc g m m' st d LBL fc pa ma ia oa nx st0' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 INV Hc0 MU WM MI' Hc1.
    pose proof (inv_heap m st d LBL fc g had acc INV) as RHP.
    destruct INV as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RH & JR & WQ & UI & MO
                     & RW & SW & ABD).
    assert (Hout : forall x : word, ~ (p + 68 <= bv_unsigned x < p + 72) -> m' x = m x).
    { intros x Hx. apply MU. cbn [outside]. split; [lia| exact I]. }
    assert (Hout' : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x) by (intros x Hx; apply Hout; lia).
    assert (SBb : forall a, p <= a < p + 248 -> a < bv_unsigned spk)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RHP (in_blks_app_l LB LBL a (SB a Ha)))).
    pose proof (rhinv_rd g RH) as RD.
    assert (RD' : gz_rd (gz_set_junk 0 g) = true) by exact RD.
    assert (AT : ATOP < 2^64) by (pose proof (@ATOP_hi rc); lia).
     
    assert (REP' : repc m' (Lof d LBL) (gz_set_junk 0 g) (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc))).
    { destruct REP as (pa' & ma' & ia' & oa' & nx' & sr & jk' & hw' & ef' & rs' & fn' & ni' & q1 & q2 & q3 & q4 &
                       BI & Hc & L1 & L2 & L3 & L4 & RG & RST & BF & MD & AP).
      exists pa', ma', ia', oa', nx', sr, jk', hw', ef', rs', fn', ni', q1, q2, q3, q4.
      split; [exact BI|]. split.
      - rewrite gz_cells_junk_split in Hc, Hc1 |- *.
        apply GzDeflBridgeP.rw_cells_split_d in Hc as (HP & HJS).
        apply GzDeflBridgeP.rw_cells_split_d in HJS as (_ & HS).
        apply GzDeflBridgeP.rw_cells_split_d in Hc1 as (_ & HJS1).
        apply GzDeflBridgeP.rw_cells_split_d in HJS1 as (HJ1 & _).
        apply GzDeflBridgeP.rw_cells_app_d; [|apply GzDeflBridgeP.rw_cells_app_d].
        + apply (GzStateP.rw_cells_agree PS m m' p _ HP WM).
          intros a Ha. rewrite gz_cells_lo_size in Ha. apply Hout. rewrite wa_val by lia. lia.
        + rewrite gz_cells_lo_size in HJ1 |- *.
          unfold pick in HJ1 |- *. rewrite RD' in HJ1 |- *. exact HJ1.
        + rewrite gz_cells_lo_size in HS |- *. cbn [cells_size csize c4] in HS |- *.
          apply (GzStateP.rw_cells_agree PS m m' _ _ HS WM).
          intros a Ha. rewrite gz_cells_hi_size in Ha. apply Hout. rewrite wa_val by lia. lia.
      - split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
        split; [exact (ranges_junk0 g RG)|].
        split; [|split; [exact BF| split; [exact MD| exact AP]]].
        refine (GzStateRebuildP.gzrest_munch_fp PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m' (Lof d LBL) p g pa' ma' ia' oa'
                  GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok RST AP WM _).
        intros a Ha Hw. unfold gz_state_w in Hw.
        assert (AR : 0 <= a < 2^64).
        { destruct Ha as [Ha|(b & k & Hb & Lb & Ra)]; [lia|].
          destruct (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RHP
                      (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lb)))) as (K1 & _ & K3 & K4 & _).
          lia. }
        apply Hout. rewrite wa_val by exact AR. lia. }
    refine (conj _ (conj _ (conj BK (conj LK (conj _ (conj _ (conj SB (conj AN (conj REP' (conj HEAP (conj _
              (conj OAP (conj LA (conj B0 (conj B0H (conj RH (conj _ (conj WQ (conj UI (conj MO (conj RW (conj SW ABD)))))))))))))))))))))).
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzZrC9a.zpre_stores (Dz - 96) T D T m m' st d LB LBL ra' ra' spk tp fc lo B (fun a => p <= a < p + 248)
               (P1 (Dz - 96) T ra' ltac:(lia) ltac:(lia) HT0 HT Hra) ltac:(lia)
               (fun a Ha => in_blks_app_l LB LBL a (SB a Ha)) Hout' WM MI' ltac:(lia) Hra HT).
    - apply (GzZrC1b.cpost_stores (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc m st d LBL fc m' PRE1 ltac:(lia)
               CP); [| exact WM| exact MI'].
      intros x Hx. apply Hout'. intros Hr. apply Hx. split.
      + left. unfold Xe, gzfp. left. exact Hr.
      + exact (in_blks_app_l LB LBL _ (SB _ Hr)).
    - intros a Ha. exact (FP a Ha).
    - exact (frame_store m m' (fun a => p <= a < p + 248) WM Hout' SBb FR).
    - destruct OUT as (junk & OB). exists junk.
      apply (GzStateP.rw_cells_agree PS m m' _ _ OB WM).
      intros a Ha. cbn [cells_size csize] in Ha.
      assert (HA2 : b0 <= a < b0 + had) by lia.
      pose proof (OAP a HA2) as NS.
      apply Hout. rewrite wa_val by lia. lia.
    - unfold gz_set_junk. cbn [gz_junk]. lia.
  Qed.

   
  Lemma HX_junkw_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    exists (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
      rw_cells PS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
      /\ (forall m' : mem,
            munch [(p + 72, p + 148)] m m' -> wmono PS m m' -> mem_inv PS m' ->
            rw_cells PS m' p (GzStateP.gz_cells (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) pa ma ia oa nx st0
                                jk hw ef rs fn (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
                                no ao pad1 pad2 zr1 zr2) ->
            INVC m' st d LBL fc (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) had acc).
  Proof using PRE0 HDz HPB PRE1.
    intros had acc g m st d LBL fc INV.
    pose proof (inv_heap m st d LBL fc g had acc INV) as RHP.
    destruct INV as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RH & JR & WQ & UI & MO
                     & RW & SW & ABD).
    destruct REP as (pa' & ma' & ia' & oa' & nx' & sr & jk' & hw' & ef' & rs' & fn' & ni' & q1 & q2 & q3 & q4 &
                     BI & Hc & L1 & L2 & L3 & L4 & RG & RST & BF & MD & AP).
    exists pa', ma', ia', oa', nx', sr, jk', hw', ef', rs', fn', ni', (b0 + Z.of_nat (length acc)),
      (had - Z.of_nat (length acc)), q1, q2, q3, q4.
    split; [exact Hc|]. split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
    intros m' MU WM MI' Hc1.
    set (g' := gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) in *.
    assert (Hout : forall x : word, ~ (p + 72 <= bv_unsigned x < p + 148) -> m' x = m x).
    { intros x Hx. apply MU. cbn [outside]. split; [lia| exact I]. }
    assert (Hout' : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x) by (intros x Hx; apply Hout; lia).
    assert (SBb : forall a, p <= a < p + 248 -> a < bv_unsigned spk)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RHP (in_blks_app_l LB LBL a (SB a Ha)))).
    assert (AT : ATOP < 2^64) by (pose proof (@ATOP_hi rc); lia).
    assert (REP' : repc m' (Lof d LBL) g' (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc))).
    { exists pa', ma', ia', oa', nx', sr, jk', hw', ef', rs', fn',
        (if gz_avail_in g =? 0 then ni' else GzStateP.gz_ptr_val ia' (gz_next_in g)), q1, q2, q3, q4.
      split; [exact BI|]. split; [exact Hc1|].
      split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
      split; [exact (ranges_junkpath g RG)|].
      split; [|split; [exact BF| split; [exact MD| exact AP]]].
      apply gzrest_junkpath.
      refine (GzStateRebuildP.gzrest_munch_fp PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m' (Lof d LBL) p g pa' ma' ia' oa'
                GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok RST AP WM _).
      intros a Ha Hw. unfold gz_state_w in Hw.
      assert (AR : 0 <= a < 2^64).
      { destruct Ha as [Ha|(b & k & Hb & Lb & Ra)]; [lia|].
        destruct (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RHP
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lb)))) as (K1 & _ & K3 & K4 & _).
        lia. }
      apply Hout. rewrite wa_val by exact AR. lia. }
    destruct ABD as (CLx & MAx & SZx & _ & OBx).
    refine (conj _ (conj _ (conj BK (conj LK (conj _ (conj _ (conj SB (conj AN (conj REP' (conj HEAP (conj _
              (conj OAP (conj LA (conj B0 (conj B0H (conj (rhinv_junkpath g RH) (conj JR (conj WQ (conj UI (conj MO
              (conj RW (conj SW (conj CLx (conj MAx (conj SZx (conj _ OBx)))))))))))))))))))))))))).
    6:{ unfold g'. cbn. unfold LOOK, COPY. intros E. discriminate E. }
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzZrC9a.zpre_stores (Dz - 96) T D T m m' st d LB LBL ra' ra' spk tp fc lo B (fun a => p <= a < p + 248)
               (P1 (Dz - 96) T ra' ltac:(lia) ltac:(lia) HT0 HT Hra) ltac:(lia)
               (fun a Ha => in_blks_app_l LB LBL a (SB a Ha)) Hout' WM MI' ltac:(lia) Hra HT).
    - apply (GzZrC1b.cpost_stores (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc m st d LBL fc m' PRE1 ltac:(lia)
               CP); [| exact WM| exact MI'].
      intros x Hx. apply Hout'. intros Hr. apply Hx. split.
      + left. unfold Xe, gzfp. left. exact Hr.
      + exact (in_blks_app_l LB LBL _ (SB _ Hr)).
    - intros a Ha. exact (FP a Ha).
    - exact (frame_store m m' (fun a => p <= a < p + 248) WM Hout' SBb FR).
    - destruct OUT as (junk & OB). exists junk.
      apply (GzStateP.rw_cells_agree PS m m' _ _ OB WM).
      intros a Ha. cbn [cells_size csize] in Ha.
      assert (HA2 : b0 <= a < b0 + had) by lia.
      pose proof (OAP a HA2) as NS.
      apply Hout. rewrite wa_val by lia. lia.
  Qed.

   
  Variable GZERROR_STACK_S : Z.
  Hypothesis HDE : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= Dz.

   
  Lemma HX_tab_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    List.NoDup (gz_blks g) /\ incl (gz_blks g) (map fst (DState.d_blocks d))
    /\ List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
    /\ 0 <= DState.d_alloc_n d.
  Proof.
    intros had acc g m st d LBL fc INV.
    destruct INV as (_ & CP & _ & _ & _ & _ & _ & AN & _ & HEAP & _).
    destruct CP as (_ & _ & ND & LT & _).
    destruct HEAP as (NDb & HIN & _).
    pose proof PRE0 as [_ XP]. destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & A0 & _).
    split; [apply NoDup_ListNoDup; exact NDb|]. split; [|split; [exact ND| split; [exact LT| lia]]].
    intros b Hb. destruct (HIN b Hb) as (k & Lk & _). exact (bmap_ids _ _ _ _ Lk).
  Qed.

  Lemma HX_err_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc -> DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    GzZrC0.ZCPRE GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL (wz (AddrPS.f_gz_decomp + 312)) spk tp fc lo B
    /\ GzPathS.gz_path_ok g
    /\ GzStateP.gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (LibBlkMap.bmap (DState.d_blocks d) LBL) p g
    /\ GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL
    /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))
    /\ (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg)
    /\ List.NoDup (gz_blks g) /\ incl (gz_blks g) (map fst (DState.d_blocks d))
    /\ List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
    /\ 0 <= DState.d_alloc_n d.
  Proof.
    intros had acc g m st d LBL fc INV HT.
    pose proof (HX_tab_c had acc g m st d LBL fc INV) as TAB.
    destruct INV as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RH & JR & WQ & UI & MO
                     & RW & SW & CL).
    split.
    - apply P1; [lia| lia| unfold GzOpenS.GZERROR_TICKS; lia| exact HT|].
      rewrite unsigned_lit by lia. reflexivity.
    - split; [exact (GzReadM.gz_rhinv_path g RH)|].
      split; [exact (repc_gzrep _ _ _ _ _ REP)|].
      split; [exact HEAP|]. split; [exact SW|]. split; [exact MO| exact TAB].
  Qed.

   
  Lemma ids0 : List.NoDup (map fst (DState.d_blocks d0)) /\
               Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d0) (DState.d_blocks d0)
               /\ LibBlkMap.lbl_rel (DState.d_blocks d0) LBL0.
  Proof.
    pose proof PRE0 as [DP XP]. destruct DP as (_ & LR & ND & _).
    destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ID). destruct ID as [LT _]. auto.
  Qed.

  Lemma inv_lr : forall m st d LBL fc g had acc, INVC m st d LBL fc g had acc ->
    LibBlkMap.lbl_rel (DState.d_blocks d) LBL.
  Proof.
    intros m st d LBL fc g had acc (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & _ & LR & _). exact LR.
  Qed.

  Lemma inv_ids : forall m st d LBL fc g had acc, INVC m st d LBL fc g had acc ->
    List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Proof. intros m st d LBL fc g had acc (_ & CP & _). destruct CP as (_ & _ & ND & LT & _). auto. Qed.

  Lemma fp_listed : forall (d : DS) (LBL : list block) g a, (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros d LBL g a HS [Hp|(b & k & _ & _ & Ek & Ha)]; [exact (HS a Hp)|].
    exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Ha].
  Qed.

  Lemma xsys_below : forall a, GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a -> a < ATOP.
  Proof.
    intros a H. destruct pre0_facts as (_ & _ & Etp & _).
    destruct H as [H|[H|H]].
    - apply (GzCallConcP.gzc_tsys_below a). left. exact H.
    - apply (GzCallConcP.gzc_tsys_below a). right. rewrite <- Etp. exact H.
    - exact (proj2 (GzCallConcP.gzc_sched_below a H)).
  Qed.

   
  Lemma frame_kept2 : forall (LBx : list block) (X : Z -> Prop) (m m' : mem),
    PSpPres.rpres LBx (bv_unsigned spk) (fun a => X a \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a)
      m m' ->
    (forall a, X a -> a < bv_unsigned spk \/ bv_unsigned sp <= a) ->
    rw_cells PS m (bv_unsigned sp + -96) frc -> rw_cells PS m' (bv_unsigned sp + -96) frc.
  Proof.
    intros LBx X m m' RP HX FR.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof spk_val as Ek.
    pose proof (@ATOP_lo rc) as AL.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rpres_except_rw_cells
              (fun a => a < bv_unsigned spk \/ bv_unsigned sp <= a) m m' _ _ _ FR _).
    - intros a Ha Hn.
      exact (RP a Ha ltac:(left; lia)
               ltac:(intros [Hx|Hx]; [destruct (HX a Hx); lia| pose proof (xsys_below a Hx); lia])).
    - intros a Ha. change (Z.of_nat (cells_size frc)) with 96 in Ha. lia.
  Qed.

  Lemma inv_post_c : forall (m : mem) st d LBL fc gc had acc (m' : mem) st' d' LBL' fc' g2 had2 acc2,
    INVC m st d LBL fc gc had acc ->
    GzZrC1.ZCPOSTC spk tp LB LBL (gzfp (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc) -> GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d' LBL LBL' ->
    GzKeepSeqP.gz_oldkeep d d' ->
    gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' ->
    repc m' (Lof d' LBL') g2 (b0 + Z.of_nat (length acc2)) (had2 - Z.of_nat (length acc2)) ->
    gz_in_heap (Lof d' LBL') g2 LBL' ->
    (exists junk : list byte,
       rw_cells PS m' b0 [CB (length acc2) (zbytes acc2); CB (Z.to_nat (had2 - Z.of_nat (length acc2))) junk]) ->
    (forall a, b0 <= a < b0 + had2 -> ~ (p <= a < p + 248)) ->
    Z.of_nat (length acc2) <= had2 -> b0 + had2 < 2^64 ->
    GzReadM.gz_rhinv g2 -> -2^31 <= gz_junk g2 < 2^31 ->
    GzReadRun.gz_wq g2 -> GzReadRun.gz_ui g2 -> GzReadRun.gz_msgok g2 -> GzReadRun.gz_rdWB g2 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d')) ->
    (forall a, b0 <= a < b0 + had2 -> RCLP (LB ++ LBL') (bv_unsigned spk) a
                                      /\ ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a) ->
    (forall a, b0 <= a < b0 + had2 -> forall b s k, gz_msg g2 = GzMsg b s -> Lof d' LBL' b = Some k ->
       ~ (blk_addr k <= a < blk_addr k + blk_size k)) ->
    0 < gz_size g2 -> gz_how g2 <> COPY ->
    (forall a, b0 <= a < b0 + had2 -> forall b k, In b (gz_blks g2) -> b <> gz_self g2 -> Lof d' LBL' b = Some k ->
       blk_addr k <= a < blk_addr k + blk_size k -> exists oo, gz_out g2 = Some (b, oo)) ->
    outf had2 -> gz_have g2 = 0 -> RCLR (LB ++ LBL') (bv_unsigned spk) b0 had2 ->
    (forall b, In b (gz_blks g0) -> In b (gz_blks g2) -> Lof d' LBL' b = Lof d0 LBL0 b) ->
    INVC m' st' d' LBL' fc' g2 had2 acc2.
  Proof.
    intros m st d LBL fc gc had acc m' st' d' LBL' fc' g2 had2 acc2 INV CP BK LK OK Eself BREL Esc Ecf AM
      REP2 HEAP2 OUT2 OAP2 LA2 B0H2 RH2' JR2 WQ2 UI2 MO2 RW2 SW2 ABD2 MA2 SZ2 HW2 OB2 OF2 HV2 RR2 MK2.
    pose proof (inv_heap m st d LBL fc gc had acc INV) as RH.
    pose proof (inv_lr m st d LBL fc gc had acc INV) as R1.
    destruct (inv_ids m st d LBL fc gc had acc INV) as (ND1 & LT1).
    destruct ids0 as (_ & LT0 & R0).
    destruct INV as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                     & MO & RW & SW & ABD).
    set (X2 := gzfp (Lof d LBL) p gc) in *.
    assert (X2in : forall a, X2 a -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (in_blks_app_l LB LBL a (fp_listed d LBL gc a SB Ha))).
    assert (X2b : forall a, X2 a -> a < bv_unsigned spk)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RH (X2in a Ha))).
    pose proof CPc as CPc0. destruct CPc0 as [DPc _].
    destruct DPc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LVc).
    pose proof CP as CP0. destruct CP0 as [DP2 [_ [ND2 _]]].
    destruct DP2 as (_ & _ & _ & RHn & LR2 & RP2 & _ & _ & _ & LV2).
    assert (X2Xc : forall a, X2 a -> Xc a).
    { intros a Ha. destruct (FP a Ha) as [He|Hn]; [left; exact He| right; right].
      split.
      - exact (GzRpresFreshP.gz_rclient_freshP st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) a RH (X2in a Ha) Hn
                 (X2b a Ha)).
      - intros HL. apply Hn. exact (in_blks_app_l LB LBL0 a HL). }
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj REP2 (conj HEAP2 (conj OUT2
              (conj OAP2 (conj LA2 (conj B0 (conj B0H2 (conj RH2' (conj JR2 (conj WQ2 (conj UI2 (conj MO2
              (conj RW2 (conj SW2 (conj ABD2 (conj MA2 (conj SZ2 (conj HW2 (conj OB2 (conj OF2 (conj HV2 (conj RR2 MK2)))))))))))))))))))))))))))))).
    -  
      intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzZrC9a.zpre_next (Dz - 96) 0 D T m st d LB LBL ra' ra' spk tp fc lo B X2 st' d' m' LBL' fc'
               (P1 (Dz - 96) 0 ra' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hra) CP X2in ltac:(lia) Hra Esc Ecf AM HT).
     
    -  
      apply (GzZrC1.cpost_shrink spk tp LB LBL0 LBL' Xc X2 lo B m1 m' st' d' fc'
               (GzZrC1.cpost_trans spk tp LB LBL0 LBL LBL' Xc X2 lo B m1 m m' st st' d d' fc fc' CPc CP)).
      intros a Ha. left. exact (X2Xc a Ha).
    -  
      intros k Hk. destruct (BK0 k Hk) as [HkL|HXe]; [| right; exact HXe].
      destruct (LV2 k HkL) as [HkL'|HX2]; [left; exact HkL'| right].
      intros a Ha. destruct (FP a (HX2 a Ha)) as [He|Hn]; [exact He|].
      exfalso. apply Hn. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
    -  
      assert (NDL1 : List.NoDup (map blk_id LBL)).
      { pose proof (GzBmapLawsInstP.rheap_nodup_P st (LB ++ LBL) m RH) as NDA.
        rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
      exact (GzKeepSeqP.gz_lkeep_trans d0 d d' LBL0 LBL LBL' LK0 LK OK LT0 AN R0 R1 NDL1).
    -  
      intros a Ha.
      destruct (GzFpResultInstP.gz_fp_keepP st' d d' LB LBL LBL' m' p gc g2 X2 RHn R1 ND1 LR2 ND2 LV2 BK (conj LT1 ND1)
                  Eself BREL a Ha) as [H1|[H1|H1]].
      + exact (FP a H1).
      + exact (FP a H1).
      + destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL0) a) as [(k0 & Hk0 & Ha0)|Hn]; [| right; exact Hn].
        apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
        * exfalso. apply H1. exists k0. split; [apply in_or_app; left; exact Hk0| exact Ha0].
        * destruct (BK0 k0 Hk0) as [HkL|HXe].
          -- exfalso. apply H1. exists k0. split; [apply in_or_app; right; exact HkL| exact Ha0].
          -- left. exact (HXe a Ha0).
    -  
      exact (frame_kept2 (LB ++ LBL) X2 m m' RP2 (fun a Ha => or_introl (X2b a Ha)) FR).
    -  
      destruct REP2 as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & _).
      destruct BI as (k & Ek & Eka & Hks).
      intros a Ha. exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| lia].
    - lia.
  Qed.

  Lemma cpost_widen : forall (spx tpx : word) LBL (X Y : Z -> Prop) (m : mem) st' d' (m' : mem) LBL' fc',
    GzZrC1.ZCPOSTC spx tpx LB LBL X lo m st' d' m' LBL' fc' B -> (forall a, X a -> Y a) ->
    GzZrC1.ZCPOSTC spx tpx LB LBL Y lo m st' d' m' LBL' fc' B.
  Proof.
    intros spx tpx LBL X Y m st' d' m' LBL' fc' H HXY.
    destruct H as [DP [XP [ND IDS]]].
    destruct DP as (MI & STK & AUX & RH & LR & RP & SC & ER & SR & LV).
    refine (conj (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SC (conj ER (conj SR _)))))))))
              (conj XP (conj ND IDS))).
    - exact (PSpPres.rpres_weaken _ _ _ _ _ _ m m' RP (Z.le_refl _) (fun b Hb => Hb)
               (fun a Ha => match Ha with or_introl Hx => or_introl (HXY a Hx) | or_intror Hs => or_intror Hs end)).
    - intros k Hk. destruct (LV k Hk) as [Hk'|HX]; [left; exact Hk'| right; intros a Ha; exact (HXY a (HX a Ha))].
  Qed.

   
  Lemma cells_kept : forall (LBx : list block) (X : Z -> Prop) (m m' : mem) A cs,
    PSpPres.rpres LBx (bv_unsigned spk) X m m' -> rw_cells PS m A cs ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> RCLP LBx (bv_unsigned spk) a /\ ~ X a) ->
    rw_cells PS m' A cs.
  Proof.
    intros LBx X m m' A cs RP RW H.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rpres_except_rw_cells
              (fun a => a < A \/ A + Z.of_nat (cells_size cs) <= a) m m' A cs _ RW _).
    - intros a Ha Hn. destruct (H a ltac:(lia)) as [C1 C2]. exact (RP a Ha C1 C2).
    - intros a Ha. lia.
  Qed.

  

  Lemma ma_fresh : forall st (m : mem) (d : DS) (LBL : list block) st3 (m3 : mem) (d3 : DS) (LBL3 : list block)
      (X : Z -> Prop) a b2 k2,
    RHEAPP st (LB ++ LBL) m -> LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    RHEAPP st3 (LB ++ LBL3) m3 -> LibBlkMap.lbl_rel (DState.d_blocks d3) LBL3 ->
    List.NoDup (map fst (DState.d_blocks d3)) ->
    (forall k, In k LBL -> In k LBL3 \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    GzCallP.gz_bkeep d d3 LBL X ->
    RCLP (LB ++ LBL) (bv_unsigned spk) a -> ~ X a ->
    Lof d3 LBL3 b2 = Some k2 -> blk_addr k2 <= a < blk_addr k2 + blk_size k2 ->
    (Lof d LBL b2 = Some k2 -> False) -> False.
  Proof.
    intros st m d LBL st3 m3 d3 LBL3 X a b2 k2 RH LR ND RH3 LR3 ND3 LV BK CL NX L2 R2 K.
    assert (K2in : In k2 LBL3) by exact (LibBlkMap.bmap_In _ _ _ _ L2).
    assert (K2in' : In k2 (LB ++ LBL3)) by (apply in_or_app; right; exact K2in).
    assert (IB2 : GzCallP.gz_in_blks (LB ++ LBL3) a) by (exists k2; split; [exact K2in'| exact R2]).
    pose proof (heap_below st3 (LB ++ LBL3) m3 a RH3 IB2) as Hlt.
    pose proof (GzBmapLawsInstP.rheap_nodup_P st3 (LB ++ LBL3) m3 RH3) as NDA.
    assert (NDL3 : List.NoDup (map blk_id LBL3))
      by (pose proof NDA as N'; rewrite map_app in N'; exact (NoDup_app_remove_l _ _ N')).
    destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL) a) as [(k & Hk & Ra)|NIB].
    2:{ exact (GzRpresFreshP.gz_rclient_freshP st3 (LB ++ LBL) (LB ++ LBL3) m3 (bv_unsigned spk) a RH3 IB2 NIB Hlt CL). }
    assert (Kin : In k (LB ++ LBL3)).
    { apply in_app_or in Hk. destruct Hk as [Hk|Hk]; [apply in_or_app; left; exact Hk|].
      destruct (LV k Hk) as [H|H]; [apply in_or_app; right; exact H| exfalso; exact (NX (H a Ra))]. }
    assert (NNE : ~ blk_id k <> blk_id k2).
    { intros NE. destruct (GzCallConcP.gzc_rheap_disj st3 (LB ++ LBL3) m3 k k2 RH3 Kin K2in' NE); lia. }
    apply NNE. intros Eid.
    pose proof (GzFpResultInstP.nodup_map_eq blk_id (LB ++ LBL3) k k2 NDA Kin K2in' Eid) as ->.
    apply in_app_or in Hk. destruct Hk as [Hk|Hk].
    - exact (GzFpResultInstP.nodup_map_app_neq blk_id LB LBL3 k2 k2 NDA Hk K2in eq_refl).
    - destruct (GzFpResultInstP.bmap_named _ _ _ LR ND Hk) as (x & Lx).
      pose proof (bmap_lookup _ _ _ _ LR Lx) as Ex.
      destruct (BK x _ Ex) as [Ex3|HX]; [| exact (NX (HX k2 Hk eq_refl a R2))].
      assert (Lx3 : Lof d3 LBL3 x = Some k2).
      { apply (GzCallConcP.gzc_bmap_keep (DState.d_blocks d) LBL (DState.d_blocks d3) LBL3 x k2 LR LR3 NDL3 Lx);
          [| exact K2in].
        rewrite Ex3, Ex. reflexivity. }
      pose proof (GzFpResultInstP.bmap_inj _ _ x b2 k2 LR3 ND3 NDL3 Lx3 L2) as ->.
      exact (K Lx).
  Qed.

   
  Lemma rr_keep : forall (LBL LBL' : list block) A n,
    RCLR (LB ++ LBL) (bv_unsigned spk) A n ->
    (forall k, In k LBL -> blk_addr k <= A -> A + n <= blk_addr k + blk_size k ->
       exists k', In k' (LB ++ LBL') /\ blk_addr k' <= A /\ A + n <= blk_addr k' + blk_size k') ->
    RCLR (LB ++ LBL') (bv_unsigned spk) A n.
  Proof.
    intros LBL LBL' A n H K. destruct H as [H|[H|(k & Hk & H1 & H2)]]; [left; exact H| right; left; exact H|].
    right; right. apply in_app_or in Hk. destruct Hk as [Hk|Hk].
    - exists k. split; [apply in_or_app; left; exact Hk| split; assumption].
    - exact (K k Hk H1 H2).
  Qed.

   
  Hypothesis HG0 : forall b, In b (gz_blks g0) -> Z.of_N b < DState.d_alloc_n d0.

   
  Lemma mk_keep : forall (d d' : DS) (LBL LBL' : list block) g g' st' (m' : mem),
    (forall b, In b (gz_blks g0) -> In b (gz_blks g) -> Lof d LBL b = Lof d0 LBL0 b) ->
    gz_in_heap (Lof d LBL) g LBL -> incl (gz_blks g) (map fst (DState.d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> LibBlkMap.lbl_rel (DState.d_blocks d') LBL' ->
    DState.d_alloc_n d0 <= DState.d_alloc_n d ->
    GzKeepSeqP.gz_oldkeep d d' -> GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d' LBL LBL' ->
    (forall b, In b (gz_blks g') -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
    gz_in_heap (Lof d' LBL') g' LBL' -> RHEAPP st' (LB ++ LBL') m' ->
    forall b, In b (gz_blks g0) -> In b (gz_blks g') -> Lof d' LBL' b = Lof d0 LBL0 b.
  Proof.
    intros d d' LBL LBL' g g' st' m' MK HEAP INC LT LR LR' AN OK LK BREL HEAP' RH' b H0 H'.
    destruct (BREL b H') as [Hg|AL]; [| pose proof (HG0 b H0); lia].
    rewrite <- (MK b H0 Hg).
    destruct HEAP as (_ & HIN & _). destruct (HIN b Hg) as (k & Lk & Hk).
    destruct HEAP' as (_ & HIN' & _). destruct (HIN' b H') as (k' & Lk' & Hk').
    pose proof (bmap_lookup _ _ _ _ LR Lk) as E1.
    pose proof (bmap_lookup _ _ _ _ LR' Lk') as E2.
    assert (Hb : Z.of_N b < DState.d_alloc_n d).
    { pose proof (INC b Hg) as Hb'. apply in_map_iff in Hb'. destruct Hb' as (x & Ex & Hx).
      rewrite Forall_forall in LT. pose proof (LT x Hx) as Hl. rewrite Ex in Hl. exact Hl. }
    pose proof (OK b _ Hb E2) as E3. rewrite E1 in E3. injection E3 as Eid Esz.
    assert (Kin : In k LBL').
    { apply (LK b (blk_id k, blk_size k) k E1); [rewrite E2, <- Eid, <- Esz; reflexivity| exact Lk]. }
    pose proof (GzBmapLawsInstP.rheap_nodup_P st' (LB ++ LBL') m' RH') as NDA.
    rewrite map_app in NDA. apply NoDup_app_remove_l in NDA.
    assert (Ek : k = k') by exact (GzFpResultInstP.nodup_map_eq blk_id LBL' k k' NDA Kin Hk' Eid).
    rewrite Lk', Lk, Ek. reflexivity.
  Qed.

   
  Lemma ob_keep : forall st (m : mem) (d : DS) (LBL : list block) st3 (m3 : mem) (d3 : DS) (LBL3 : list block)
      (X : Z -> Prop) gc g3 a,
    RHEAPP st (LB ++ LBL) m -> LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    RHEAPP st3 (LB ++ LBL3) m3 -> LibBlkMap.lbl_rel (DState.d_blocks d3) LBL3 ->
    List.NoDup (map fst (DState.d_blocks d3)) ->
    (forall k, In k LBL -> In k LBL3 \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    GzCallP.gz_bkeep d d3 LBL X ->
    RCLP (LB ++ LBL) (bv_unsigned spk) a -> ~ X a ->
    (forall b k, In b (gz_blks gc) -> b <> gz_self gc -> Lof d LBL b = Some k ->
       blk_addr k <= a < blk_addr k + blk_size k -> exists oo, gz_out gc = Some (b, oo)) ->
    gz_self g3 = gz_self gc -> gz_out g3 = gz_out gc ->
    (forall b, In b (gz_blks g3) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    forall b k, In b (gz_blks g3) -> b <> gz_self g3 -> Lof d3 LBL3 b = Some k ->
      blk_addr k <= a < blk_addr k + blk_size k -> exists oo, gz_out g3 = Some (b, oo).
  Proof.
    intros st m d LBL st3 m3 d3 LBL3 X gc g3 a RH LR ND LT RH3 LR3 ND3 LV BK CL NX OB Es Eo BREL b k Hb Ns Lk Ra.
    rewrite Eo.
    assert (FALSE : (forall oo, gz_out gc <> Some (b, oo)) -> False).
    { intros NO. apply (ma_fresh st m d LBL st3 m3 d3 LBL3 X a b k RH LR ND RH3 LR3 ND3 LV BK CL NX Lk Ra).
      intros Lk0. destruct (BREL b Hb) as [Hb0|AL].
      - rewrite Es in Ns. destruct (OB b k Hb0 Ns Lk0 Ra) as (oo & Eoo). exact (NO oo Eoo).
      - pose proof (bmap_ids _ _ _ _ Lk0) as Hid. apply in_map_iff in Hid. destruct Hid as (x & Ex & Hx).
        rewrite Forall_forall in LT. pose proof (LT x Hx) as Hlt. rewrite Ex in Hlt. lia. }
    destruct (gz_out gc) as [[bo oo]|] eqn:Eoc.
    - destruct (N.eq_dec bo b) as [<-|Nb]; [exists oo; reflexivity|].
      exfalso. apply FALSE. intros oo' E. rewrite ?Eoc in E. injection E as E1 _. exact (Nb E1).
    - exfalso. apply FALSE. intros oo' E. rewrite ?Eoc in E. discriminate E.
  Qed.

   
  Lemma HX_post_err_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (err : Z) (msg : option (list Z)) (g3 : gzst) (d3 : DS) (st3 : PState)
      (m3 : mem) (LBL3 : list block) (fc3 : bv 32),
    INVC m st d LBL fc g had acc ->
    In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err msg) (gz_blks g)
      (fun g1 kept => Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc) ->
    (exists alloc, g3 = gz_error_m g err msg alloc) ->
    GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      spk tp LB LBL (GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) lo m st3 d3 m3 LBL3 fc3 B ->
    GzCallP.gz_bkeep d d3 LBL (GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) ->
    GzCallP.gz_lkeep LibBlkMap.bmap d d3 LBL LBL3 ->
    GzStateP.gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 (LibBlkMap.bmap (DState.d_blocks d3) LBL3) p g3 ->
    GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d3) LBL3) g3 LBL3 ->
    GzKeepSeqP.gz_oldkeep d d3 ->
    (forall b, In b (gz_blks g3) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d3 = DState.d_sched32 d -> DState.d_cfg d3 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d3 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3)) ->
    INVC m3 st3 d3 LBL3 fc3 g3 had acc.
  Proof.
    intros had acc g m st d LBL fc err msg g3 d3 st3 m3 LBL3 fc3 INV Herr _ (alloc & E3) CP3 BK3 LK3 REP3 HEAP3 OK3
      BREL3 Esc Ecf AM3 SW3.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & _).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof (inv_lr m st d LBL fc g had acc INV) as LR.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct pre0_facts as (_ & _ & Etp & _).
    assert (RH3 : GzReadM.gz_rhinv g3) by (rewrite E3; exact (GzReadFacts.rhinv_error_m g err msg alloc RHv Herr)).
    destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & mm & Eg & HM & _).
    rewrite Eg in E3. subst g3.
    pose proof CP3 as CP3'. destruct CP3' as [DP3 [_ [ND3 _]]].
    destruct DP3 as (_ & _ & _ & RHn & LR3 & RP3 & _ & _ & _ & LV3).
     
    assert (NX : forall a, b0 <= a < b0 + had -> ~ GzOpenS.gz_error_x (Lof d LBL) p g a).
    { intros a Ha [H|[H|(b & Eb & (b' & k & Hb' & Lb & Ra))]]; [pose proof (OAP a Ha); lia| pose proof (OAP a Ha); lia|].
      cbn [In] in Hb'. destruct Hb' as [<-|[]].
      destruct (msg_freed_some g b Eb) as (sm & Em).
      exact (MA a Ha b sm k Em Lb Ra). }
     
    assert (SK : forall a, p <= a < p + 248 -> ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
               RCLP (LB ++ LBL) (bv_unsigned spk) a
               /\ ~ (GzOpenS.gz_error_x (Lof d LBL) p g a
                     \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a)).
    { intros a Ha N1 N2.
      assert (IB : GzCallP.gz_in_blks (LB ++ LBL) a) by exact (in_blks_app_l LB LBL a (SB a Ha)).
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr; right; right; exact IB|].
      intros [[H|[H|(b & Eb & (b' & k & Hb' & Lb & Ra))]]|Hx]; [lia| lia| |].
      - cbn [In] in Hb'. destruct Hb' as [<-|[]].
        destruct (msg_freed_some g b Eb) as (sm & Em).
        destruct REP as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 &
                         _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AP).
        destruct (AP b k (in_owned_msg g b sm Em) Lb); lia.
      - rewrite Etp in Hx. exact (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a RH IB Hx). }
     
    destruct (repc_cursor m (Lof d LBL) g _ _ REP (rhinv_hasdef g RHv)) as (CN & CA).
    assert (CN3 : rw_cells PS m3 (p + 160) [C8 (Z_to_bv 64 (b0 + Z.of_nat (length acc)))]).
    { apply (cells_kept (LB ++ LBL) _ m m3 _ _ RP3 CN). intros a Ha. simpl in Ha.
      exact (SK a ltac:(lia) ltac:(lia) ltac:(lia)). }
    assert (CA3 : rw_cells PS m3 (p + 168) [C4 (Z_to_bv 64 (had - Z.of_nat (length acc)))]).
    { apply (cells_kept (LB ++ LBL) _ m m3 _ _ RP3 CA). intros a Ha. simpl in Ha.
      exact (SK a ltac:(lia) ltac:(lia) ltac:(lia)). }
     
    assert (OUT3 : exists junk : list byte,
               rw_cells PS m3 b0 [CB (length acc) (zbytes acc); CB (Z.to_nat (had - Z.of_nat (length acc))) junk]).
    { destruct OUT as (junk & OBy). exists junk. apply (cells_kept (LB ++ LBL) _ m m3 _ _ RP3 OBy).
      intros a Ha. cbn [cells_size csize] in Ha. assert (HA2 : b0 <= a < b0 + had) by lia.
      destruct (CL a HA2) as (C1 & C2). split; [exact C1|]. intros [Hx|Hx]; [exact (NX a HA2 Hx)| exact (C2 Hx)]. }
     
    assert (CL3 : forall a, b0 <= a < b0 + had -> RCLP (LB ++ LBL3) (bv_unsigned spk) a
                    /\ ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a).
    { intros a Ha. destruct (CL a Ha) as (C1 & C2). split; [|exact C2].
      apply (GzCallConcP.gzc_rclient_mono (LB ++ LBL) (LB ++ LBL3) (bv_unsigned spk) (bv_unsigned spk) a C1
               (Z.le_refl _)).
      intros (k & Hk & Hka). apply in_app_or in Hk. destruct Hk as [Hk|Hk].
      - exists k. split; [apply in_or_app; left; exact Hk| exact Hka].
      - destruct (LV3 k Hk) as [Hk'|HX]; [| exfalso; exact (NX a Ha (HX a Hka))].
        exists k. split; [apply in_or_app; right; exact Hk'| exact Hka]. }
     
    assert (MA3 : forall a, b0 <= a < b0 + had -> forall b s k, gz_msg (gz_set_errmsg e mm g) = GzMsg b s ->
                    Lof d3 LBL3 b = Some k -> ~ (blk_addr k <= a < blk_addr k + blk_size k)).
    { intros a Ha b2 sq k2 Em2 Lk2 Ra2. change (mm = GzMsg b2 sq) in Em2.
      destruct (CL a Ha) as (C1 & _).
      apply (ma_fresh st m d LBL st3 m3 d3 LBL3 _ a b2 k2 RH LR NDd RHn LR3 ND3 LV3 BK3 C1 (NX a Ha) Lk2 Ra2).
      intros Lk.
      assert (IB3 : In b2 (gz_blks (gz_set_errmsg e mm g))).
      { eapply Permutation_in; [exact (Permutation_sym (GzErrorRun.blks_errmsg e mm g))|].
        rewrite Em2. cbn. left. reflexivity. }
      destruct (BREL3 b2 IB3) as [IBg|AL].
      - assert (IBg' : In b2 (GzErrorRun.msgblk (gz_msg g) ++ GzErrorRun.gz_blks_nomsg g))
          by (eapply Permutation_in; [exact (GzErrorRun.gz_blks_msg g)| exact IBg]).
        apply in_app_or in IBg'. destruct IBg' as [IBm|IBn].
        + revert IBm. unfold GzErrorRun.msgblk. destruct (gz_msg g) as [|bm sm] eqn:Em; intros IBm; [destruct IBm|].
          destruct IBm as [<-|[]].
          first [exact (MA a Ha bm sm k2 Em Lk Ra2) | exact (MA a Ha bm sm k2 eq_refl Lk Ra2)].
        + assert (ND3g : List.NoDup (gz_blks (gz_set_errmsg e mm g))) by (apply NoDup_ListNoDup; exact (proj1 HEAP3)).
          pose proof (Permutation_NoDup (GzErrorRun.blks_errmsg e mm g) ND3g) as NDp.
          rewrite Em2 in NDp. cbn [GzErrorRun.msgblk app] in NDp.
          apply NoDup_cons_iff in NDp. exact (proj1 NDp IBn).
      - pose proof (bmap_ids _ _ _ _ Lk) as Hid. apply in_map_iff in Hid. destruct Hid as (x & Ex & Hx).
        rewrite Forall_forall in LTd. pose proof (LTd x Hx) as Hlt. rewrite Ex in Hlt. lia. }
     
    assert (OB3 : forall a, b0 <= a < b0 + had -> forall b k, In b (gz_blks (gz_set_errmsg e mm g)) ->
                    b <> gz_self (gz_set_errmsg e mm g) -> Lof d3 LBL3 b = Some k ->
                    blk_addr k <= a < blk_addr k + blk_size k -> exists oo, gz_out (gz_set_errmsg e mm g) = Some (b, oo)).
    { intros a Ha. destruct (CL a Ha) as (C1 & _).
      exact (ob_keep st m d LBL st3 m3 d3 LBL3 _ g (gz_set_errmsg e mm g) a RH LR NDd LTd RHn LR3 ND3 LV3 BK3 C1
               (NX a Ha) (OB a Ha) eq_refl eq_refl BREL3). }
     
    assert (RR3 : RCLR (LB ++ LBL3) (bv_unsigned spk) b0 had).
    { pose proof OF as (_ & _ & _ & _ & _ & _ & HPOS & _).
      apply (rr_keep LBL LBL3 b0 had RR). intros k Hk H1 H2.
      destruct (LV3 k Hk) as [Hk'|HX].
      - exists k. split; [apply in_or_app; right; exact Hk'| split; assumption].
      - exfalso. exact (NX b0 ltac:(lia) (HX b0 ltac:(lia))). }
    destruct AM3 as (AM3a & _).
    exact (inv_post_c m st d LBL fc g had acc m3 st3 d3 LBL3 fc3 (gz_set_errmsg e mm g) had acc INV
             (cpost_widen spk tp LBL _ _ m st3 d3 m3 LBL3 fc3 CP3 (fun a H => err_x_fp _ p g a NDg H))
             (bkeep_widen d d3 LBL _ _ BK3 (fun a H => err_x_fp _ p g a NDg H))
             LK3 OK3 eq_refl BREL3 Esc Ecf AM3a
             (repc_of_gzrep m3 _ p _ _ _ REP3 (rhinv_hasdef _ RH3) CN3 CA3)
             HEAP3 OUT3 OAP LA B0H RH3 JR WQ UI HM RW SW3 CL3 MA3 SZ HW OB3 OF HV RR3
             (mk_keep d d3 LBL LBL3 g (gz_set_errmsg e mm g) st3 m3 MK HEAP INCg LTd LR LR3 AN OK3 LK3 BREL3 HEAP3 RHn)).
  Qed.

  

  Lemma bkeep_of_okeep : forall st (m : mem) (d d' : DS) (LBL LBL' : list block) gc g2,
    RHEAPP st (LB ++ LBL) m -> gz_in_heap (Lof d LBL) gc LBL ->
    LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> LibBlkMap.lbl_rel (DState.d_blocks d') LBL' ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ~ In x (gz_blks gc) ->
       ZHooksD.blk_lookup x (DState.d_blocks d') = Some e) ->
    (forall b, In b (gz_blks gc) -> In b (gz_blks g2) -> Lof d' LBL' b = Lof d LBL b) ->
    gz_self g2 = gz_self gc ->
    GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc).
  Proof.
    intros st m d d' LBL LBL' gc g2 RH HEAP LR LR' KO MK Eself x e Lx.
    destruct (in_dec N.eq_dec x (gz_blks gc)) as [Hin|Hn]; [| left; exact (KO x e Lx Hn)].
    destruct HEAP as (_ & HIN & _).
    destruct (HIN x Hin) as (kx & Lkx & Hkx).
    pose proof (bmap_lookup _ _ _ _ LR Lkx) as Ex. rewrite Lx in Ex. injection Ex as Ee. subst e.
    destruct (N.eq_dec x (gz_self gc)) as [Es|Ns].
    - left. assert (Hin2 : In x (gz_blks g2))
        by (change (gz_blks g2) with (gz_self g2 :: gz_owned g2); left; congruence).
      pose proof (MK x Hin Hin2) as E2. rewrite Lkx in E2.
      exact (bmap_lookup _ _ _ _ LR' E2).
    - right. intros k Hk Eid a Ha.
      pose proof (GzBmapLawsInstP.rheap_nodup_P st (LB ++ LBL) m RH) as NDA.
      rewrite map_app in NDA. apply NoDup_app_remove_l in NDA.
      pose proof (GzFpResultInstP.nodup_map_eq blk_id LBL k kx NDA Hk (LibBlkMap.bmap_In _ _ _ _ Lkx) Eid) as Ek.
      subst k. right. exists x, kx. split; [exact Hin|]. split; [exact Ns|]. split; [exact Lkx| exact Ha].
  Qed.

   
  Lemma inv_init : forall (had : Z),
    rw_cells PS m1 (bv_unsigned sp + -96) frc ->
    GzStateP.gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m1 (Lof d0 LBL0) p g0 ->
    rw_cells PS m1 (p + 160) [C8 (Z_to_bv 64 b0)] -> rw_cells PS m1 (p + 168) [C4 (Z_to_bv 64 had)] ->
    gz_in_heap (Lof d0 LBL0) g0 LBL0 ->
    (exists junk : list byte, rw_cells PS m1 b0 [CB (Z.to_nat had) junk]) ->
    (forall a, b0 <= a < b0 + had -> ~ (p <= a < p + 248)) ->
    0 <= had -> 0 <= b0 -> b0 + had < 2^64 ->
    GzReadM.gz_rhinv g0 -> -2^31 <= gz_junk g0 < 2^31 ->
    GzReadRun.gz_wq g0 -> GzReadRun.gz_ui g0 -> GzReadRun.gz_msgok g0 -> GzReadRun.gz_rdWB g0 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d0)) ->
    (forall a, b0 <= a < b0 + had -> RCLP (LB ++ LBL0) (bv_unsigned spk) a
                                     /\ ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a) ->
    (forall a, b0 <= a < b0 + had -> forall b s k, gz_msg g0 = GzMsg b s -> Lof d0 LBL0 b = Some k ->
       ~ (blk_addr k <= a < blk_addr k + blk_size k)) ->
    0 < gz_size g0 -> gz_how g0 <> COPY ->
    (forall a, b0 <= a < b0 + had -> forall b k, In b (gz_blks g0) -> b <> gz_self g0 -> Lof d0 LBL0 b = Some k ->
       blk_addr k <= a < blk_addr k + blk_size k -> exists oo, gz_out g0 = Some (b, oo)) ->
    outf had -> gz_have g0 = 0 -> RCLR (LB ++ LBL0) (bv_unsigned spk) b0 had ->
    INVC m1 st0 d0 LBL0 fc0 g0 had [].
  Proof.
    intros had FR1 REP1 CN CA HEAP1 OUT1 OAP1 HA0 HB0 HBH RH1 JR1 WQ1 UI1 MO1 RW1 SW1 CL1 MA1 SZ1 HW1 OB1 OF1 HV1 RR1.
    assert (REPc : repc m1 (Lof d0 LBL0) g0 (b0 + Z.of_nat (length (@nil Z))) (had - Z.of_nat (length (@nil Z)))).
    { change (Z.of_nat (length (@nil Z))) with 0. rewrite Z.add_0_r, Z.sub_0_r.
      exact (repc_of_gzrep m1 _ p g0 b0 had REP1 (rhinv_hasdef g0 RH1) CN CA). }
    assert (SB1 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL0 a).
    { destruct REPc as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & _).
      destruct BI as (k & Ek & Eka & Hks).
      intros a Ha. exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| lia]. }
    refine (conj _ (conj (GzZrC1b.cpost_refl (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc PRE1 ltac:(lia))
              (conj _ (conj _ (conj _ (conj FR1 (conj SB1 (conj (Z.le_refl _) (conj REPc (conj HEAP1 (conj _
              (conj OAP1 (conj _ (conj HB0 (conj HBH (conj RH1 (conj JR1 (conj WQ1 (conj UI1 (conj MO1 (conj RW1
              (conj SW1 (conj CL1 (conj MA1 (conj SZ1 (conj HW1 (conj OB1 (conj OF1 (conj HV1 (conj RR1
              (fun b _ _ => eq_refl))))))))))))))))))))))))))))))).
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzZrC9a.zpre_next (Dz - 96) 0 D T m1 st0 d0 LB LBL0 ra1 ra' spk tp fc0 lo B (fun _ => False) st0 d0 m1 LBL0
               fc0 PRE1 (GzZrC1b.cpost_refl (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B (fun _ => False) PRE1
                           ltac:(lia))
               (fun a H => False_ind _ H) ltac:(lia) Hra eq_refl eq_refl (Z.le_refl _) HT).
    - intros k Hk. left. exact Hk.
    - intros x e k _ _ Ekx. exact (LibBlkMap.bmap_In _ _ _ _ Ekx).
    - intros a Ha. left. exact Ha.
    - destruct OUT1 as (junk & OB). exists junk.
      apply (rw_cells_bytes_swap m1 b0 _ _ OB).
      + pose proof OB as OB'. unfold Step.rw_cells, Cells.cells_at in OB'. destruct OB' as [[W1 _] _].
        cbn [cells_wf cell_wf] in W1 |- *. destruct W1 as (W1 & _). split; [reflexivity|].
        change (Z.of_nat (length (@nil Z))) with 0. rewrite Z.sub_0_r. split; [exact W1| exact I].
      + change (Z.of_nat (length (@nil Z))) with 0. rewrite Z.sub_0_r. reflexivity.
      + change (Z.of_nat (length (@nil Z))) with 0. rewrite Z.sub_0_r. reflexivity.
    - cbn [length Z.of_nat]. lia.
  Qed.

  

  Lemma zpre_next_w : forall (D T D2 T2 : Z) (m : mem) (st : PState) (d : DS) (LBx LBLx : list block)
      (rax ra2 spx tpx : word) (fc : bv 32) (lox Bx : Z) (X : Z -> Prop) (st' : PState) (d' : DS) (m' : mem)
      (LBL' : list block) (fc' : bv 32),
    GzZrC0.ZCPRE D T m st d LBx LBLx rax spx tpx fc lox Bx ->
    GzZrC1.ZCPOSTC spx tpx LBx LBLx X lox m st' d' m' LBL' fc' Bx ->
    GzCallConcP.gzc_prelro0 m' ->
    (forall i, 0 <= i < 8 -> ~ X (bv_unsigned tpx - 48 + i)) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2^31 ->
    GzZrC0.ZCPRE D2 T2 m' st' d' LBx LBL' ra2 spx tpx fc' lox Bx.
  Proof.
    intros D T D2 T2 m st d LBx LBLx rax ra2 spx tpx fc lox Bx X st' d' m' LBL' fc' PRE POST HPRE' HXT HD2 Hra2 HS32'
      HCFG' HAN HANT2.
    unfold GzZrC0.ZCPRE, GzZrC1.ZCPOSTC, GzCallP.gz_call_pre, GzCallP.gz_call_post, GzCallP.gz_dpre, GzCallP.gz_xpre,
      GzCallP.gz_dpost, GzCallP.gz_xpost in PRE, POST |- *.
    destruct PRE as [(HRH & HLR & HND & HRA & HSPB & HSYS & HERR & HSCH & HATOP & HBRK)
                     (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)].
    destruct POST as ((HMI' & HSTK' & HRA' & HRH' & HLR' & HRP & HSC' & HERR' & HSCH' & HKEEP) & (HFRM' & HBRK') & HND'
                      & HIDS').
    subst tpx.
    unfold TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct HSYS as (HSC & HSTK & HLO & HMI & HWIN & HTP164).
    destruct HERR as (HEC & HEW1 & HEW2).
    assert (HLOC' : GzCallP.gz_locale_ok PS m' (Z_to_bv 64 GzCallConcP.gzc_RATP)).
    { destruct HLOC as (H48 & L & c & HL & Hc & Hrom).
      split; [exact H48|].
      pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 GzCallConcP.gzc_RATP)) as Htp.
      change (bv_modulus 64) with (2 ^ 64) in Htp.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_at_bound _ _ _ _ Hc) as [HcA HcB].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize]
        in HcB.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom PS m' (bv_unsigned L + 40) ltac:(lia) ltac:(lia) Hrom) as [c' Hc'].
      exists L, c'. split; [|split; [exact Hc'|exact Hrom]].
      apply (GzDpostSeqP.gzpn_ro_cells_agree PS m m' _ _ HL).
      intros i Hi. cbn in Hi.
      destruct (GzCallConcP.gzc_tls_client (LBx ++ LBLx) (bv_unsigned spx) (Z.of_nat i) ltac:(lia)) as [Hcl Hxs].
      refine (proj1 (GzCallConcP.gzc_rpres_client (LBx ++ LBLx) (bv_unsigned spx) _ m m' _ HRP _ Hcl _)); [lia|].
      intros [HXa | HXs]; [exact (HXT (Z.of_nat i) ltac:(lia) HXa) | exact (Hxs HXs)]. }
    split.
    - refine (conj HRH' (conj HLR' (conj HND' (conj HRA' (conj HSPB (conj _ (conj _ (conj HSCH' (conj HATOP HBRK'))))))))).
      + refine (conj HSC' (conj HSTK' (conj _ (conj HMI' (conj _ HTP164))))); lia.
      + refine (conj HERR' (conj _ HEW2)). lia.
    - refine (conj eq_refl (conj HSP16 (conj Hra2 (conj HFRM' (conj HB47 (conj HPRE' (conj HLOC'
               (conj _ (conj _ (conj HANT2 (conj _ HIDS'))))))))))).
      + rewrite HS32'. exact HS32.
      + lia.
      + rewrite HCFG'. exact HCFG.
  Qed.

  

  Variables (s10 s11 : word) (GZAVAIL_DEPTH_S : Z).
  Hypothesis HDA : 0 <= GZAVAIL_DEPTH_S /\ GZAVAIL_DEPTH_S + 96 <= Dz.
  Hypothesis GZAVAIL_K : forall p g a1 a2,
    GzReadPW2.rdo_contractBKDH (rc:=rc) GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC
      GZAVAIL_DEPTH_S GzReadP.GZAVAIL_TICKS_S AddrPS.f_gz_avail
      (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
      fst p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      (fun g => GzReadM.gz_rhinv g /\ 0 < gz_size g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ gz_how g <> COPY)
      (fun _ => True)
      (fun _ _ _ => True) GzReadP.no_buf
      snd (fun _ _ => True)
      (fun r m L m' L' => GzReadPW2.rd_hpostW2 GzCallConcP.gzc_psegs GzRepsC.gz_defrepC GzRepsC.gz_infrepC snd p r m' L'
         /\ GzReadPW2.blk_mkeep g (snd r) L L'
         /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
         /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
               forall a, blk_addr k <= a < blk_addr k + blk_size k -> m' (Mem.wa a) = m (Mem.wa a))).

  Lemma HX_avail_c : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVC m st d LBL fc g had acc -> gz_avail_in g = 0 -> DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S < 2^31 ->
    exists QA : (Z * gzst) * DS -> PState -> machine_state -> Prop,
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) d) st QA
        (MS (mkR (wz (AddrPS.f_gz_decomp + 104)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p) a1 a2 a3 a4 a5 a6 a7
                 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6)
            F (wz AddrPS.f_gz_avail) fc None m (seg_rom PS))
      /\ (forall rc g1 d1 st1 ms1, QA ((rc, g1), d1) st1 ms1 ->
            GzKeepSeqP.gz_oldkeep d d1 ->
            (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
            DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
            DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S ->
            SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
            exists (m' : mem) (LBL' : list block) (fc' : bv 32) (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word)
                   (F' : bvmap 5 word),
              ms1 = MS (mkR (wz (AddrPS.f_gz_decomp + 104)) spk gp tp u0 u1 u2 (wz p) (wz ret) (wz rc) ua1 ua2 ua3 ua4
                            ua5 ua6 ua7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2)
                            (wz (-2)) s10 s11 u3 u4 u5 u6)
                       F' (wz (AddrPS.f_gz_decomp + 104)) fc' None m' (seg_rom PS)
              /\ INVC m' st1 d1 LBL' fc' g1 had acc).
  Proof.
    intros had ret acc g m st d LBL fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HA0 TK.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & A0d).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof (inv_lr m st d LBL fc g had acc INV) as LR.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK0).
     
    destruct (GzReadRunPf.gz_avail_runW g (conj RHv MO) (conj RW (conj WQ UI)) SZ (ZHooksS.gs0 d) SW)
      as (a & gh' & es & E & EL & _ & _ & EV & _ & EN & _ & _ & _ & R).
    cbn [ZHooksS.gs_log ZHooksS.gs0] in EL. rewrite app_nil_r in EL.
    cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV.
    pose proof (GzDcVS.gz_avail_skj StrError.strerror_m _ g _ a gh' E) as SKJ.
    pose proof (GzReadCP0.gz_avail_how StrError.strerror_m _ g _ a gh' E) as HOW.
     
    assert (HP0 : GzZrC0.ZCPRE GZAVAIL_DEPTH_S GzReadP.GZAVAIL_TICKS_S m st d LB LBL (wz (AddrPS.f_gz_decomp + 104))
                    spk tp fc lo B).
    { apply P1; [lia| lia| unfold GzReadP.GZAVAIL_TICKS_S; lia| exact TK|]. rewrite unsigned_lit by lia. reflexivity. }
    assert (ARG : bv_unsigned (wz p) = p /\ a1 = a1 /\ a2 = a2)
      by (split; [apply unsigned_lit; lia| split; reflexivity]).
    pose proof (GZAVAIL_K p g a1 a2 d st LB LBL m (wz (AddrPS.f_gz_decomp + 104)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p)
                  a1 a2 a3 a4 a5 a6 a7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2))
                  s10 s11 t3 t4 t5 t6 F fc lo B ARG HP0 (repc_gzrep _ _ _ _ _ REP) (heap_widen _ _ LB LBL HEAP)
                  (conj RHv (conj SZ (conj WQ (conj UI HW)))) I I (fun x H => False_ind _ H) (fun x H => False_ind _ H))
      as HC1.
     
    pose proof (GzDcVK.zliftS_okeep_res raw_malloc raw_free PS _ ZHooksD.G0
                  (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) 1 d (gz_blks g) st _ _
                  a gh' es E EL EV EN NDg INCg NDd LTd A0d ltac:(unfold GzReadP.GZAVAIL_TICKS_S in TK; lia) HC1) as HC.
    eexists. split; [exact HC|].
    intros rcv g1 d1 st1 ms1 (HP & Ea & KO) OK BREL Esc Ecf AM SW1.
    cbn [fst snd] in Ea, KO. subst a.
    destruct HP as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m' & LBL'
                    & Ems & CP1 & LK1 & HEAP1 & _ & Q1).
    destruct Q1 as (((REP1 & RH1) & WQ1 & UI1 & _) & MK & CUR & OUTK).
    destruct R as ((RHE & PERM & ESELF) & RDW). destruct RHE as (RH1' & MO1). destruct RDW as (RW1 & WQ1' & UI1').
    destruct SKJ as (SZE & JE & OE & HVE).
    cbn [snd] in REP1, RH1, WQ1, UI1, MK, HEAP1, ESELF, MO1, RW1, SZE, JE, OE, HVE, HOW.
    pose proof CP1 as CP1'. destruct CP1' as [DP1 [_ [ND1 _]]].
    destruct DP1 as (_ & _ & _ & RHn & LR1 & RP1 & _ & _ & _ & LV1).
     
    pose proof (bkeep_of_okeep st m d d1 LBL LBL' g g1 RH HEAP LR LR1 KO MK ESELF) as BK1.
    pose proof (bkeep_widen d d1 LBL _ (fun x => gzfp (Lof d LBL) p g x \/ GzReadP.no_buf x) BK1 (fun x H => or_introl H))
      as BK1'.
    assert (XW : forall x, gzfp (Lof d LBL) p g x \/ GzReadP.no_buf x -> gzfp (Lof d LBL) p g x)
      by (intros x [H|H]; [exact H| exact (False_ind _ H)]).
     
    assert (NXo : forall x, b0 <= x < b0 + had ->
                    ~ (exists ko, outk (Lof d LBL) g = Some ko /\ blk_addr ko <= x < blk_addr ko + blk_size ko) ->
                    ~ (gzfp (Lof d LBL) p g x \/ GzReadP.no_buf x)).
    { intros x Hx NO [[Hp|(b & k & Hb & Ns & Lk & Ra)]|Hn]; [exact (OAP x Hx Hp)| |exact Hn].
      destruct (OB x Hx b k Hb Ns Lk Ra) as (oo & Eo). apply NO. exists k.
      split; [unfold outk; rewrite Eo; exact Lk| exact Ra]. }
     
    assert (OUTL : forall bo oo ko, gz_out g = Some (bo, oo) -> Lof d LBL bo = Some ko -> Lof d1 LBL' bo = Some ko).
    { intros bo oo ko Eo Lo. rewrite (MK bo (out_in_blks g bo oo Eo) (out_in_blks g1 bo oo (eq_trans OE Eo))). exact Lo. }
     
    destruct (repc_cursor m (Lof d LBL) g _ _ REP (rhinv_hasdef g RHv)) as (CN & CA).
    assert (CN1 : rw_cells PS m' (p + 160) [C8 (Z_to_bv 64 (b0 + Z.of_nat (length acc)))]).
    { apply (rw_cells_eq_on m m' _ _ CN). intros x Hx. simpl in Hx. apply CUR. lia. }
    assert (CA1 : rw_cells PS m' (p + 168) [C4 (Z_to_bv 64 (had - Z.of_nat (length acc)))]).
    { apply (rw_cells_eq_on m m' _ _ CA). intros x Hx. simpl in Hx. apply CUR. lia. }
    assert (BYTE : forall x, b0 <= x < b0 + had -> m' (Mem.wa x) = m (Mem.wa x)).
    { intros x Hx. destruct (outk_dec (Lof d LBL) g x) as [(ko & Eko & Ra)|NO].
      - destruct (outk_some _ _ _ Eko) as (bo & oo & Eo & Lo). exact (OUTK bo oo ko Eo Lo x Ra).
      - destruct (CL x Hx) as (C1 & C2).
        exact (proj1 (RP1 x ltac:(lia) C1 (fun H => match H with or_introl h => NXo x Hx NO h | or_intror h => C2 h end))). }
    assert (OUT1 : exists junk : list byte,
               rw_cells PS m' b0 [CB (length acc) (zbytes acc); CB (Z.to_nat (had - Z.of_nat (length acc))) junk]).
    { destruct OUT as (junk & OBy). exists junk. apply (rw_cells_eq_on m m' _ _ OBy).
      intros x Hx. cbn [cells_size csize] in Hx. apply BYTE. lia. }
     
    assert (CL1 : forall x, b0 <= x < b0 + had -> RCLP (LB ++ LBL') (bv_unsigned spk) x
                    /\ ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp x).
    { intros x Hx. destruct (CL x Hx) as (C1 & C2). split; [|exact C2].
      apply (GzCallConcP.gzc_rclient_mono (LB ++ LBL) (LB ++ LBL') (bv_unsigned spk) (bv_unsigned spk) x C1
               (Z.le_refl _)).
      intros (k & Hk & Hka). apply in_app_or in Hk. destruct Hk as [Hk|Hk].
      - exists k. split; [apply in_or_app; left; exact Hk| exact Hka].
      - destruct (LV1 k Hk) as [Hk'|HX]; [exists k; split; [apply in_or_app; right; exact Hk'| exact Hka]|].
        destruct (outk_dec (Lof d LBL) g x) as [(ko & Eko & Ra)|NO].
        + destruct (outk_some _ _ _ Eko) as (bo & oo & Eo & Lo).
          exists ko. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ (OUTL bo oo ko Eo Lo))| exact Ra].
        + exfalso. exact (NXo x Hx NO (HX x Hka)). }
     
    assert (OB1 : forall x, b0 <= x < b0 + had -> forall b k, In b (gz_blks g1) -> b <> gz_self g1 ->
                    Lof d1 LBL' b = Some k -> blk_addr k <= x < blk_addr k + blk_size k -> exists oo, gz_out g1 = Some (b, oo)).
    { intros x Hx b k Hb Ns Lk Ra. destruct (CL x Hx) as (C1 & _).
      destruct (outk_dec (Lof d LBL) g x) as [(ko & Eko & Rao)|NO].
      - destruct (outk_some _ _ _ Eko) as (bo & oo & Eo & Lo).
        pose proof (OUTL bo oo ko Eo Lo) as Lo1.
        rewrite OE, Eo. destruct (N.eq_dec b bo) as [->|Nb]; [exists oo; reflexivity|]. exfalso.
        pose proof (GzBmapLawsInstP.rheap_nodup_P st1 (LB ++ LBL') m' RHn) as NDA.
        assert (NDL : List.NoDup (map blk_id LBL'))
          by (pose proof NDA as N'; rewrite map_app in N'; exact (NoDup_app_remove_l _ _ N')).
        assert (NE : blk_id k <> blk_id ko).
        { intros Eid. apply Nb.
          pose proof (GzFpResultInstP.nodup_map_eq blk_id LBL' k ko NDL (LibBlkMap.bmap_In _ _ _ _ Lk)
                        (LibBlkMap.bmap_In _ _ _ _ Lo1) Eid) as Ek.
          subst k. exact (GzFpResultInstP.bmap_inj _ _ b bo ko LR1 ND1 NDL Lk Lo1). }
        destruct (GzCallConcP.gzc_rheap_disj st1 (LB ++ LBL') m' k ko RHn
                    ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk))
                    ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lo1)) NE); lia.
      - exact (ob_keep st m d LBL st1 m' d1 LBL' _ g g1 x RH LR NDd LTd RHn LR1 ND1 LV1 BK1' C1 (NXo x Hx NO) (OB x Hx)
                 ESELF OE BREL b k Hb Ns Lk Ra). }
    assert (ND1g : List.NoDup (gz_blks g1)) by (apply NoDup_ListNoDup; exact (proj1 HEAP1)).
     
    assert (RR1 : RCLR (LB ++ LBL') (bv_unsigned spk) b0 had).
    { pose proof OF as (_ & _ & _ & _ & _ & _ & HPOS & _).
      apply (rr_keep LBL LBL' b0 had RR). intros k Hk H1 H2.
      destruct (LV1 k Hk) as [Hk'|HX].
      - exists k. split; [apply in_or_app; right; exact Hk'| split; assumption].
      - destruct (outk_dec (Lof d LBL) g b0) as [(ko & Eko & Ra)|NO].
        + destruct (outk_some _ _ _ Eko) as (bo & oo & Eo & Lo).
          exists ko. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ (OUTL bo oo ko Eo Lo))|].
          pose proof (GzBmapLawsInstP.rheap_nodup_P st (LB ++ LBL) m RH) as NDA0.
          assert (Kin : In k (LB ++ LBL)) by (apply in_or_app; right; exact Hk).
          assert (Koin : In ko (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lo)).
          assert (NNE : ~ blk_id k <> blk_id ko).
          { intros NE. destruct (GzCallConcP.gzc_rheap_disj st (LB ++ LBL) m k ko RH Kin Koin NE); lia. }
          destruct (Z.le_gt_cases (blk_addr ko) b0) as [L1|L1];
            destruct (Z.le_gt_cases (b0 + had) (blk_addr ko + blk_size ko)) as [L2|L2];
            [split; assumption| | |];
            exfalso; apply NNE; intros Eid;
            pose proof (GzFpResultInstP.nodup_map_eq blk_id (LB ++ LBL) k ko NDA0 Kin Koin Eid) as Ek;
            subst k; lia.
        + exfalso. exact (NXo b0 ltac:(lia) NO (HX b0 ltac:(lia))). }
    destruct AM as (AMa & _).
    exists m', LBL', fc', u0, u1, u2, ua1, ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, F'. split.
    - rewrite Ems.
      replace (ret_pc (wz (AddrPS.f_gz_decomp + 104))) with (wz (AddrPS.f_gz_decomp + 104))
        by (symmetry; apply ret_pc_even; [lia | reflexivity]).
      reflexivity.
    - refine (inv_post_c m st d LBL fc g had acc m' st1 d1 LBL' fc' g1 had acc INV
               (cpost_widen spk tp LBL _ _ m st1 d1 m' LBL' fc' CP1 XW) BK1 LK1 OK ESELF BREL Esc Ecf AMa
               (repc_of_gzrep m' _ p g1 _ _ REP1 (rhinv_hasdef g1 RH1) CN1 CA1)
               (heap_narrow _ _ _ _ HEAP1) OUT1 OAP LA B0H RH1 _ WQ1 UI1 MO1 RW1 SW1 CL1
               (fun x Hx => ma_of_ob (Lof d1 LBL') g1 x ND1g (OB1 x Hx)) _ _ OB1 OF _ RR1
               (mk_keep d d1 LBL LBL' g g1 st1 m' MK0 HEAP INCg LTd LR LR1 AN OK LK1 BREL (heap_narrow _ _ _ _ HEAP1) RHn)).
      + rewrite JE. exact JR.
      + rewrite SZE. exact SZ.
      + rewrite HOW. exact HW.
      + rewrite HVE. exact HV.
  Qed.

  

  Hypothesis HDI : 0 <= ZiStmtDP.ZI_STACK_P /\ ZiStmtDP.ZI_STACK_P + 96 <= Dz.
  Hypothesis INFQ : GzDcRG.infl_stmt_g POUT.
   
  Hypothesis HPOUT_w : forall o c, POUT o c ->
    (o + c <= AddrPS.img_lo \/ AddrPS.img_hi <= o) \/ ZiStmtZcEQW.zi_out_rw_ok o c.
  Hypothesis HPOUT_sub : forall o c o' c', POUT o c -> o <= o' -> o' + c' <= o + c -> POUT o' c'.
  Hypothesis HRELRO : forall m1 m2 : mem, GzCallConcP.gzc_prelro0 m1 ->
    (forall x : word, ~ W (bv_unsigned x) -> m2 x = m1 x) -> GzCallConcP.gzc_prelro0 m2.
  Hypothesis HWdec : forall a : Z, {W a} + {~ W a}.
  Hypothesis HHDR_IMG : forall s (LBx : list block) (m : mem) (k : block), RHEAPP s LBx m -> In k LBx ->
    blk_addr k + blk_size k <= AddrPS.img_lo \/ AddrPS.img_hi + 4 <= blk_addr k.

  Lemma infl_call_c : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist -> 0 < gz_avail_in g -> Z.of_nat (length acc) < had ->
    DState.d_alloc_n d + ZiStmt2DP.ZI2_TICKS < 2^31 ->
    exists (bi : N) (ii : list Z) (q : Z) (kin : block),
      gz_in g = Some (bi, ii) /\ gz_next_in g = GpBuf q /\ Lof d LBL bi = Some kin /\ 0 <= q
      /\ exists HA : Z -> option Z,
      GzZrC0.ZCPRE ZiStmtDP.ZI_STACK_P ZiStmt2DP.ZI2_TICKS m st d LB LBL (wz (AddrPS.f_gz_decomp + 128)) spk tp fc lo B
      /\ implM PS (ZHooksS.zliftZC raw_malloc raw_free (ZiStmtHkP.hi_req ZiStmtHkP.HI_ZC) ZHooksD.G0
                     (fun hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist
                                  (ZIface.mkZCall (GzReadM.gz_in_bytes g) (had - Z.of_nat (length acc)) z)
                                  ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) st
           (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
              ZiStmtZcE.zi_hook_postE
                (GzDcR.infl_X (LibBlkMap.bmap (DState.d_blocks d) LBL) HA (p + 136) ist (b0 + Z.of_nat (length acc))
                   (had - Z.of_nat (length acc)) ist' zr hd') d st LB LBL m
                (wz (AddrPS.f_gz_decomp + 128)) spk gp tp (wz p) (wz ret) (wz (p + 136)) (sx32 (wz had)) (wz (-1))
                (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 lo B (ZIface.zr_rc zr) d' st'
                (GzDcR.infl_P HA (p + 136) (blk_addr kin + q) (GzReadM.gz_in_bytes g) (b0 + Z.of_nat (length acc))
                   (had - Z.of_nat (length acc)) ist ist' zr hd')
                ms')
           (MS (mkR (wz (AddrPS.f_gz_decomp + 128)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136))
                    (wz ZIface.Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4))
                    (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6)
               F (wz ZiStmt2DP.P_INFLATE) fc None m (seg_rom PS))
      /\ (forall i zr h x, TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= x < TrampSysStmt.SYS_END AddrPS.d_fabsent ->
            ~ GzDcR.infl_X (LibBlkMap.bmap (DState.d_blocks d) LBL) HA (p + 136) ist (b0 + Z.of_nat (length acc))
                (had - Z.of_nat (length acc)) i zr h x).
  Proof.
    intros had ret acc g m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HS HAI HLT TK.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & A0d).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct OF as (OF1 & OF2 & OF3 & OF4 & OF5 & OF6 & OF7 & OF8).
    pose proof OF3 as OF3p. apply HPOUT_w in OF3.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof RHv as RHv'. destruct RHv' as (_ & _ & BUF & _ & _ & AIN & NIN & _).
    destruct BUF as [(Z0 & _)|(SZp & bi & ii & bo & oo & Ei & Lii & Eo & Loo)]; [lia|].
    destruct (NIN HAI) as (q & Eq & Q0 & Q1).
    pose proof HEAP as (NDs & HIN & INJ).
    destruct (HIN bi (in_in_blks g bi ii Ei)) as (kin & Lkin & Hkin).
    assert (Hkin' : In kin (LB ++ LBL)) by (apply in_or_app; right; exact Hkin).
    destruct (blks_parts g bi ii bo oo NDg Ei Eo) as (Nio & STRM).
    assert (Nsi : gz_self g <> bi).
    { intros E. pose proof NDg as N'. unfold gz_blks in N'. rewrite Ei in N'. cbn [app] in N'.
      apply NoDup_cons_iff in N' as (NI & _). apply NI. rewrite E. right. left. reflexivity. }
     
    pose proof REP as REP'.
    destruct REP' as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & Hc & L1 & L2 & L3 & L4
                      & RG & RST & BF & MD & AP).
    destruct RST as (_ & _ & _ & BUFS & _).
    assert (Ebufs : gz_bufs g = true)
      by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
    destruct (BUFS Ebufs) as (BIN & _).
    rewrite Ei in BIN. unfold gz_in_live in BIN. rewrite Eq in BIN.
    rewrite (proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia)) in BIN. cbn [fst snd] in BIN.
    destruct BIN as (BIi & R1 & R2 & j1 & j2 & RC).
    destruct BIi as (kin' & Lk' & Eia & Hsz). rewrite Lkin in Lk'. injection Lk' as <-.
     
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m kin RH Hkin') as (K1 & K2 & K3 & K4 & K5).
    pose proof (RHeapHdr4Proof.rheap_hdr4_spec st (LB ++ LBL) m kin RH Hkin') as (HAP & HMP).
    pose proof (HHDR_IMG st (LB ++ LBL) m kin RH Hkin') as HIMG.
    assert (LIN : ZIface.zlength (GzReadM.gz_in_bytes g) <= gz_avail_in g).
    { unfold GzReadM.gz_in_bytes, ZIface.zlength. rewrite Ei, Eq.
      pose proof (firstn_le_length (Z.to_nat (gz_avail_in g)) (skipn (Z.to_nat q) ii)) as Hf. lia. }
     
    assert (PAD : InflPadPlace.pad_place PS m (blk_addr kin + q)).
    { apply pad_place_of; [lia| lia|].
      intros x Hx. destruct (Z_lt_le_dec x (blk_addr kin)) as [Lx|Lx].
      - apply (mapped_readable m (blk_addr kin - 4) 4 x HMP); lia.
      - apply (rw_cells_readable m ia _ x RC). cbn [cells_size csize].
        first [solve [clear - Lx Hx Eia R1 R2; lia] | lia]. }
    assert (PIMG : blk_addr kin + q + ZIface.zlength (GzReadM.gz_in_bytes g) <= AddrPS.img_lo
                   \/ AddrPS.img_hi <= blk_addr kin + q - 4)
      by (destruct HIMG as [H|H]; [left| right]; lia).
     
    assert (APK : forall b' k', In b' (gz_blks g) -> b' <> bi -> Lof d LBL b' = Some k' ->
                    forall x, blk_addr kin + q - 4 <= x < blk_addr kin + q ->
                    ~ (blk_addr k' <= x < blk_addr k' + blk_size k')).
    { intros b' k' Hb' Nb Lk x Hx Rx.
      assert (NE : blk_id k' <> blk_id kin)
        by (intros Eid; exact (Nb (INJ b' bi k' kin Hb' (in_in_blks g bi ii Ei) Lk Lkin Eid))).
      assert (Hk'' : In k' (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)).
      destruct (Z_lt_le_dec x (blk_addr kin)) as [Lx|Lx].
      - assert (Nk : k' <> kin) by (intros ->; exact (NE eq_refl)).
        destruct (HAP k' Hk'' Nk) as [H|H]; first [solve [clear - Hx Lx Rx H; lia] | lia].
      - destruct (GzCallConcP.gzc_rheap_disj st (LB ++ LBL) m k' kin RH Hk'' Hkin' NE) as [H|H];
          first [solve [clear - Hx Lx Rx H Hsz Eia R1 R2; lia] | lia]. }
    assert (STB : forall b', In b' (LibInvD.inf_blks ist) -> In b' (gz_blks g) /\ b' <> bo /\ b' <> bi /\ b' <> gz_self g).
    { intros b' Hb'. assert (Hb'' : In b' (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb').
      split; [|exact (STRM b' Hb'')].
      unfold gz_blks. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
      exact Hb''. }
    assert (PADAP : forall x, blk_addr kin + q - 4 <= x < blk_addr kin + q ->
                      ~ LibRepP.fp_strm (p + 136) x /\ ~ LibRepP.fp_blks (Lof d LBL) (LibInvD.inf_blks ist) x).
    { intros x Hx. split.
      - intros Hs. cbv [LibRepP.fp_strm] in Hs. change (Z.of_N _) with 112 in Hs.
        destruct BI as (ks & Lks & Eks & Hks).
        refine (APK (gz_self g) ks _ Nsi Lks x Hx _); [unfold gz_blks; left; reflexivity| lia].
      - intros (b' & k' & Hb' & Lk & Rx). destruct (STB b' Hb') as (Hb'' & _ & Nb & _).
        exact (APK b' k' Hb'' Nb Lk x Hx Rx). }
     
    destruct (repc_cursor m (Lof d LBL) g _ _ REP (rhinv_hasdef g RHv)) as (CNO & CAO).
    assert (OUTB : exists junk, rw_cells PS m (b0 + Z.of_nat (length acc))
                                  [CB (Z.to_nat (had - Z.of_nat (length acc))) junk]).
    { destruct OUT as (junk & OBy). exists junk.
      change [CB (length acc) (zbytes acc); CB (Z.to_nat (had - Z.of_nat (length acc))) junk]
        with ([CB (length acc) (zbytes acc)] ++ [CB (Z.to_nat (had - Z.of_nat (length acc))) junk]) in OBy.
      apply GzDeflBridgeP.rw_cells_split_d in OBy as (_ & OB2).
      match type of OB2 with rw_cells _ _ ?A _ => replace A with (b0 + Z.of_nat (length acc)) in OB2 by (cbn; lia) end.
      exact OB2. }
    destruct OUTB as (junk & OUTB).
    assert (HOUT2 : RCLR (LB ++ LBL) (bv_unsigned spk) (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc))).
    { apply (rclr_sub _ _ b0 had); [exact RR| lia| lia| lia]. }
    assert (HOUTAP : forall x, b0 + Z.of_nat (length acc) <= x < b0 + Z.of_nat (length acc) + (had - Z.of_nat (length acc)) ->
               ~ LibRepP.fp_strm (p + 136) x /\ ~ LibRepP.fp_blks (Lof d LBL) (LibInvD.inf_blks ist) x
               /\ ~ (blk_addr kin + q - 4 <= x < blk_addr kin + q + ZIface.zlength (GzReadM.gz_in_bytes g))
               /\ ~ ZiStmtHkP.hi_X ZiStmtHkP.HI_ZC x).
    { intros x Hx. assert (Hx' : b0 <= x < b0 + had) by lia.
      split; [|split; [|split]].
      - intros Hs. apply (OAP x Hx'). cbv [LibRepP.fp_strm] in Hs. change (Z.of_N _) with 112 in Hs. lia.
      - intros (b' & k' & Hb' & Lk & Rx). destruct (STB b' Hb') as (Hb'' & Nbo & _ & Nbs).
        destruct (OB x Hx' b' k' Hb'' Nbs Lk Rx) as (oo' & Eo'). rewrite Eo in Eo'. injection Eo' as E1 _.
        exact (Nbo (eq_sym E1)).
      - intros Hin. destruct (Z_lt_le_dec x (blk_addr kin)) as [Lx|Lx].
        + destruct (CL x Hx') as (C1 & _).
          assert (KB : blk_addr kin < bv_unsigned spk)
            by (apply (heap_below st (LB ++ LBL) m (blk_addr kin) RH); exists kin; split; [exact Hkin'| lia]).
          destruct C1 as [C|[C|(k' & Hk' & Rk)]].
          * lia.
          * destruct HIMG as [H|H]; lia.
          * assert (Nk : k' <> kin) by (intros ->; lia).
            destruct (HAP k' Hk' Nk) as [H|H]; lia.
        + assert (Rx : blk_addr kin <= x < blk_addr kin + blk_size kin) by lia.
          destruct (OB x Hx' bi kin (in_in_blks g bi ii Ei) (fun E => Nsi (eq_sym E)) Lkin Rx) as (oo' & Eo').
          rewrite Eo in Eo'. injection Eo' as E1 _. exact (Nio (eq_sym E1)).
      - cbn [ZiStmtHkP.hi_X ZiStmtHkP.HI_ZC]. unfold ZiStmtHkP.zc_X, DPSImg.PAEF_BLOCK. intros Hz.
        unfold ZiStmtZcEQW.zi_out_rw_ok in OF3.
        first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia]. }
    assert (PRE : GzZrC0.ZCPRE ZiStmtDP.ZI_STACK_P ZiStmt2DP.ZI2_TICKS m st d LB LBL (wz (AddrPS.f_gz_decomp + 128))
                    spk tp fc lo B).
    { apply P1; [lia| lia| unfold ZiStmt2DP.ZI2_TICKS; lia| exact TK|]. rewrite unsigned_lit by lia. reflexivity. }
    destruct (GzDcR.infl_at_rep INFQ ZiStmtDP.ZI_STACK_P ZiStmt2DP.ZI2_TICKS m st d LB LBL (wz (AddrPS.f_gz_decomp + 128))
                spk gp tp t0 t1 t2 (wz p) (wz ret) a2 a3 a4 a5 a6 a7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3))
                (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6 F fc lo B p g z ist q (blk_addr kin + q)
                (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc)) junk PRE (Z.le_refl _) (Z.le_refl _)
                (repc_gzrep _ _ _ _ _ REP) (heap_widen _ _ LB LBL HEAP) RHv HS HAI
                (ex_intro _ bi (ex_intro _ ii (ex_intro _ kin (conj Ei (conj Lkin (conj Eq eq_refl)))))) PAD PIMG PADAP
                CNO CAO OUTB ltac:(lia) ltac:(split; [lia| apply (HPOUT_sub _ _ _ _ OF3p); lia]) HOUT2 ltac:(lia) HOUTAP)
      as (HA & IMP).
    exists bi, ii, q, kin. split; [exact Ei|]. split; [exact Eq|]. split; [exact Lkin|]. split; [exact Q0|].
    exists HA. split; [exact PRE|]. split; [exact IMP|].
    intros i zr h x Hx Hxi. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Hx.
    unfold GzDcR.infl_X, ZiStmtHkP.zi2X_h in Hxi.
    destruct Hxi as [Hs|[(b' & k' & Hb' & Lk & Rx)|[Ho|[(Hhp & _)|Hz]]]].
    - cbv [LibRepP.fp_strm] in Hs. change (Z.of_N _) with 112 in Hs.
      destruct BI as (ks & Lks & Eks & Hks).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m ks RH
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lks)))) as (_ & _ & _ & _ & Kks). lia.
    - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k' RH
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk)))) as (_ & _ & _ & _ & Kk). lia.
    -  
      destruct (CL x ltac:(lia)) as (_ & NX). apply NX. unfold GzCallP.gz_xsys. left.
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
    - exact (Hhp eq_refl).
    - cbn [ZiStmtHkP.hi_X ZiStmtHkP.HI_ZC] in Hz. unfold ZiStmtHkP.zc_X, DPSImg.PAEF_BLOCK in Hz. lia.
  Qed.

   
  Lemma cpost_drop_xsys : forall (LBLx : list block) (X Y : Z -> Prop) stx (mx : mem) st' d' (m' : mem) LBL' fc',
    RHEAPP stx (LB ++ LBLx) mx ->
    GzZrC1.ZCPOSTC spk tp LB LBLx (fun a => X a \/ Y a) lo mx st' d' m' LBL' fc' B ->
    (forall a, Y a -> GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a) ->
    GzZrC1.ZCPOSTC spk tp LB LBLx X lo mx st' d' m' LBL' fc' B.
  Proof.
    intros LBLx X Y stx mx st' d' m' LBL' fc' RHx H HY.
    destruct pre0_facts as (_ & _ & Etp & _).
    destruct H as [DP [XP [ND IDS]]].
    destruct DP as (MI & STK & AUX & RH & LR & RP & SC & ER & SR & LV).
    refine (conj (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SC (conj ER (conj SR _)))))))))
              (conj XP (conj ND IDS))).
    - exact (PSpPres.rpres_weaken _ _ _ _ _ _ mx m' RP (Z.le_refl _) (fun b Hb => Hb)
               (fun a Ha => match Ha with
                            | or_introl (or_introl Hx) => or_introl Hx
                            | or_introl (or_intror Hy) => or_intror (HY a Hy)
                            | or_intror Hs => or_intror Hs end)).
    - intros k Hk. destruct (LV k Hk) as [Hk'|HX]; [left; exact Hk'| right]. intros a Ha.
      destruct (HX a Ha) as [Hx|Hy]; [exact Hx|]. exfalso.
      apply (GzCallConcP.gzc_heap_apart_xsys stx (LB ++ LBLx) mx a RHx
               (ex_intro _ k (conj (in_or_app _ _ _ (or_intror Hk)) Ha))).
      pose proof (HY a Hy) as Hs. rewrite Etp in Hs. exact Hs.
  Qed.

   
  Lemma oldkeep_app_fresh : forall (d d1 : DS) (nb : list (N * (bptr * Z))),
    DState.d_blocks d1 = nb ++ DState.d_blocks d ->
    (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b) -> GzKeepSeqP.gz_oldkeep d d1.
  Proof.
    intros d d1 nb EB FR x e Hx Hl. rewrite EB in Hl.
    assert (NIn : ~ In x (map fst nb)) by (intros Hin; pose proof (FR x Hin); lia).
    rewrite (ZliftSRefileP.rf_lookup_app_notin x nb _ NIn) in Hl. exact Hl.
  Qed.

  

  Lemma prelro_after : forall st (LBx : list block) (m m' : mem) (X Xh : Z -> Prop),
    GzCallConcP.gzc_prelro0 m -> RHEAPP st LBx m ->
    (forall a, Xh a -> GzCallP.gz_in_blks LBx a) ->
    PSpPres.rpres LBx (bv_unsigned spk)
      (fun a => X a \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a) m m' ->
    (forall a, X a -> Xh a \/ W a \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a) ->
    GzCallConcP.gzc_prelro0 m'.
  Proof.
    intros st LBx m m' X Xh PR RH HXh RP HX.
    destruct pre0_facts as (_ & _ & Etp & _).
    pose (mm := fun x : word => if HWdec (bv_unsigned x) then m x else m' x).
    assert (PRm : GzCallConcP.gzc_prelro0 mm).
    { refine (GzCallConcP.gzc_prelro_rpres st LBx (bv_unsigned spk) Xh m mm PR RH HXh _).
      intros a Ha Hc Hn.
      assert (E : mm (Mem.wa a) = m (Mem.wa a)).
      { unfold mm. rewrite wa_val by exact Ha. destruct (HWdec a) as [Hw|Hw]; [reflexivity|].
        refine (proj1 (RP a Ha Hc _)). intros [Hx|Hs].
        - destruct (HX a Hx) as [H|[H|H]].
          + exact (Hn (or_introl H)).
          + exact (Hw H).
          + apply Hn. right. rewrite Etp in H. exact H.
        - apply Hn. right. rewrite Etp in Hs. exact Hs. }
      split; [exact E|]. intros Wv. unfold wview in *. rewrite E. exact Wv. }
    apply (HRELRO mm m' PRm). intros x Hx. unfold mm. destruct (HWdec (bv_unsigned x)) as [Hw|Hw]; [contradiction| reflexivity].
  Qed.

   
  Lemma xi_parts : forall L HA ist outp cap a, GzDcL.XI p L HA ist outp cap a ->
    LibRepP.fp_strm (p + 136) a \/ LibRepP.fp_blks L (LibInvD.inf_blks ist) a \/ (outp <= a < outp + cap)
    \/ ZiStmtHkP.zc_X a.
  Proof.
    intros L HA ist outp cap a (i & zr & h & H). unfold GzDcR.infl_X, ZiStmtHkP.zi2X_h in H.
    destruct H as [H|[H|[H|[(Hh & _)|H]]]].
    - left. exact H.
    - right. left. exact H.
    - right. right. left. exact H.
    - exfalso. exact (Hh eq_refl).
    - right. right. right. exact H.
  Qed.

   
  Lemma strm_blk_ok : forall g b, List.NoDup (gz_blks g) -> In b (gz_strm_blks (gz_strm g)) ->
    In b (gz_blks g) /\ b <> gz_self g.
  Proof.
    intros g b ND Hb.
    assert (Hb' : In b (gz_blks g)).
    { unfold gz_blks. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
      exact Hb. }
    split; [exact Hb'|]. intros ->.
    refine (nodup_app_neq [gz_self g; gz_path_blk g] _ (gz_self g) (gz_self g) ND _ _ eq_refl); [left; reflexivity|].
    apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. exact Hb.
  Qed.

   
  Lemma zcx_xsys : forall a, ZiStmtHkP.zc_X a -> GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a.
  Proof.
    intros a Ha. right. right. unfold ZiStmtHkP.zc_X in Ha. unfold SchedRepS.sched_fpS. left. lia.
  Qed.

  

  Lemma infl_ctl_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z) (d1 : DS) (st1 : PState)
      (m' : mem) (fc' : bv 32) (nb : list (N * (bptr * Z))) (NL : list block),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      spk tp LB LBL (GzDcL.XI p (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)))
      lo m st1 d1 m' (NL ++ LBL) fc' B ->
    GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d1 LBL (NL ++ LBL) ->
    DState.d_blocks d1 = nb ++ DState.d_blocks d ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 ->
    (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d1) ->
    (forall (D T : Z) (ra' : word), 0 <= D -> D + 96 <= Dz -> 0 <= T -> DState.d_alloc_n d1 + T < 2^31 ->
       bv_unsigned ra' mod 2 = 0 -> GzZrC0.ZCPRE D T m' st1 d1 LB (NL ++ LBL) ra' spk tp fc' lo B)
    /\ GzZrC1.ZCPOSTC spk tp LB LBL0 Xc lo m1 st1 d1 m' (NL ++ LBL) fc' B
    /\ (forall k, In k LBL0 -> In k (NL ++ LBL) \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> Xe a))
    /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d0 d1 LBL0 (NL ++ LBL)
    /\ rw_cells PS m' (bv_unsigned sp + -96) frc
    /\ (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (NL ++ LBL) a)
    /\ DState.d_alloc_n d0 <= DState.d_alloc_n d1.
  Proof.
    intros had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL INV HS CP1 LK1 EB Esc Ecf AMa FRS.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & A0d).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof (inv_lr m st d LBL fc g had acc INV) as LR.
    destruct ids0 as (_ & LT0 & R0).
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct OF as (OF1 & OF2 & OF3 & OF4 & OF5 & OF6 & OF7 & OF8).
    pose proof OF3 as OF3p. apply HPOUT_w in OF3.
    destruct pre0_facts as (HAT & Hlo & Etp & HSB).
    pose proof spk_val as Ek. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof CP1 as CP1'. destruct CP1' as [DP1 [_ [ND1 _]]].
    destruct DP1 as (_ & _ & _ & RHn & LR1 & RP1 & _ & _ & _ & LV1).
    pose proof PRE1 as [DPE _]. destruct DPE as (RH1 & _).
    set (XI1 := GzDcL.XI p (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                  (had - Z.of_nat (length acc))) in *.
    set (Xh := fun a => LibRepP.fp_strm (p + 136) a \/ LibRepP.fp_blks (Lof d LBL) (LibInvD.inf_blks ist) a).
    assert (XHp : forall a, Xh a -> gzfp (Lof d LBL) p g a).
    { intros a [Hs|(b' & k' & Hb' & Lk & Ra)].
      - left. cbv [LibRepP.fp_strm] in Hs. change (Z.of_N _) with 112 in Hs. lia.
      - right. assert (Hb'' : In b' (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb').
        destruct (strm_blk_ok g b' NDg Hb'') as (Hb3 & Ns).
        exists b', k'. split; [exact Hb3|]. split; [exact Ns|]. split; [exact Lk| exact Ra]. }
    assert (XHl : forall a, Xh a -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (in_blks_app_l LB LBL a (fp_listed d LBL g a SB (XHp a Ha)))).
    assert (XHb : forall a, Xh a -> a < bv_unsigned spk)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RH (XHl a Ha))).
    assert (HIMGX : forall a, GzCallP.gz_in_blks (LB ++ LBL) a -> a < AddrPS.img_lo \/ AddrPS.img_hi <= a).
    { intros a (k & Hk & Ra).
      destruct (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RH Hk) as (_ & _ & _ & _ & K5). lia. }
    assert (XPART : forall a, XI1 a -> Xh a \/ (b0 <= a < b0 + had) \/ ZiStmtHkP.zc_X a).
    { intros a Ha. destruct (xi_parts _ _ _ _ _ a Ha) as [H|[H|[H|H]]].
      - left. left. exact H.
      - left. right. exact H.
      - right. left. lia.
      - right. right. exact H. }
     
    assert (TLS : forall i, 0 <= i < 8 -> ~ XI1 (bv_unsigned tp - 48 + i)).
    { intros i Hi Hx. rewrite Etp in Hx. unfold GzCallConcP.gzc_RATP, RMallocRep.RATP in Hx.
      rewrite unsigned_lit in Hx by lia.
      destruct (XPART _ Hx) as [H|[H|H]].
      - destruct (HIMGX _ (XHl _ H)) as [H'|H']; lia.
      - apply (OF6 _ H). rewrite Etp. unfold GzCallConcP.gzc_RATP, RMallocRep.RATP. rewrite unsigned_lit by lia. lia.
      - unfold ZiStmtHkP.zc_X, DPSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQW.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia]. }
    split.
    { intros D T ra' HD0 HD HT0 HT Hra.
      pose proof (P1 (Dz - 96) 0 ra' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hra) as P0.
      pose proof P0 as [_ XP0]. destruct XP0 as (_ & _ & _ & _ & _ & PR0 & _).
      assert (PR1 : GzCallConcP.gzc_prelro0 m').
      { refine (prelro_after st (LB ++ LBL) m m' XI1 Xh PR0 RH XHl RP1 _).
        intros a Ha. destruct (XPART a Ha) as [H|[H|H]]; [left; exact H| right; left; exact (OF5 a H)|].
        right; right. exact (zcx_xsys a H). }
      exact (zpre_next_w (Dz - 96) 0 D T m st d LB LBL ra' ra' spk tp fc lo B XI1 st1 d1 m' (NL ++ LBL) fc' P0 CP1
               PR1 TLS ltac:(lia) Hra Esc Ecf AMa HT). }
    split.
    { pose proof (GzZrC1.cpost_trans spk tp LB LBL0 LBL (NL ++ LBL) Xc XI1 lo B m1 m m' st st1 d d1 fc fc' CPc CP1) as CT.
      pose proof (cpost_widen spk tp LBL0 _ (fun a => (Xc a \/ Xh a) \/ ZiStmtHkP.zc_X a) m1 st1 d1 m' (NL ++ LBL) fc'
                    CT ltac:(intros a [Ha|Ha]; [left; left; exact Ha|];
                             destruct (XPART a Ha) as [H|[H|H]];
                             [left; right; exact H| left; left; right; left; exact (OF5 a H)| right; exact H])) as CT1.
      pose proof (cpost_drop_xsys LBL0 (fun a => Xc a \/ Xh a) ZiStmtHkP.zc_X st0 m1 st1 d1 m' (NL ++ LBL) fc' RH1 CT1
                    zcx_xsys) as CT2.
      apply (GzZrC1.cpost_shrink spk tp LB LBL0 (NL ++ LBL) Xc Xh lo B m1 m' st1 d1 fc' CT2).
      intros a Ha. destruct (FP a (XHp a Ha)) as [He|Hn]; [left; left; exact He| right].
      split.
      - exact (GzRpresFreshP.gz_rclient_freshP st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) a RH (XHl a Ha) Hn
                 (XHb a Ha)).
      - intros HL. apply Hn. exact (in_blks_app_l LB LBL0 a HL). }
    split.
    { intros k Hk. destruct (BK0 k Hk) as [H|H]; [left; apply in_or_app; right; exact H| right; exact H]. }
    split.
    { assert (NDL1 : List.NoDup (map blk_id LBL)).
      { pose proof (GzBmapLawsInstP.rheap_nodup_P st (LB ++ LBL) m RH) as NDA.
        rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
      exact (GzKeepSeqP.gz_lkeep_trans d0 d d1 LBL0 LBL (NL ++ LBL) LK0 LK1
               (oldkeep_app_fresh d d1 nb EB (fun b Hb => proj1 (FRS b Hb))) LT0 AN R0 LR NDL1). }
    split.
    { refine (frame_kept2 (LB ++ LBL) XI1 m m' RP1 _ FR).
      intros a Ha. destruct (XPART a Ha) as [H|[H|H]]; [left; exact (XHb a H)| exact (OF8 a H)|].
      left. unfold ZiStmtHkP.zc_X, DPSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQW.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia]. }
    split.
    { intros a Ha. destruct (SB a Ha) as (k & Hk & Hka). exists k. split; [apply in_or_app; right; exact Hk| exact Hka]. }
    lia.
  Qed.

   
  Lemma infl_hnd_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z) (d1 : DS) (st1 : PState)
      (m' : mem) (fc' : bv 32) (nb : list (N * (bptr * Z))) (NL : list block) ri,
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      spk tp LB LBL (GzDcL.XI p (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)))
      lo m st1 d1 m' (NL ++ LBL) fc' B ->
    DState.d_blocks d1 = nb ++ DState.d_blocks d ->
    (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d1) ->
    List.NoDup (map fst nb) -> LibBlkMap.lbl_rel nb NL ->
    Permutation (map fst nb ++ LibInvD.inf_blks ist) (LibInvD.inf_blks (fst (fst ri))) ->
    (forall a, gzfp (Lof d1 (NL ++ LBL)) p (GzDcL0.dg2c g ri) a -> Xe a \/ ~ GzCallP.gz_in_blks (LB ++ LBL0) a)
    /\ gz_in_heap (Lof d1 (NL ++ LBL)) (GzDcL0.dg2c g ri) (NL ++ LBL)
    /\ (forall a, b0 <= a < b0 + had -> forall b s k, gz_msg (GzDcL0.dg2c g ri) = GzMsg b s ->
          Lof d1 (NL ++ LBL) b = Some k -> ~ (blk_addr k <= a < blk_addr k + blk_size k))
    /\ (forall a, b0 <= a < b0 + had -> forall b k, In b (gz_blks (GzDcL0.dg2c g ri)) ->
          b <> gz_self (GzDcL0.dg2c g ri) -> Lof d1 (NL ++ LBL) b = Some k ->
          blk_addr k <= a < blk_addr k + blk_size k -> exists oo, gz_out (GzDcL0.dg2c g ri) = Some (b, oo))
    /\ (forall a, b0 <= a < b0 + had -> RCLP (LB ++ NL ++ LBL) (bv_unsigned spk) a
                                     /\ ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a)
    /\ RCLR (LB ++ NL ++ LBL) (bv_unsigned spk) b0 had.
  Proof.
    intros had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL ri INV HS CP1 EB FRS NDnb LRnb PERM.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & A0d).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    pose proof CP1 as CP1'. destruct CP1' as [DP1 [_ [ND1 _]]].
    destruct DP1 as (_ & _ & _ & RHn & LR1 & RP1 & _ & _ & _ & LV1).
    pose proof (GzBmapLawsInstP.rheap_nodup_P st1 (LB ++ NL ++ LBL) m' RHn) as NDA'.
    assert (NDNL : List.NoDup (map blk_id (NL ++ LBL)))
      by (pose proof NDA' as N'; rewrite map_app in N'; exact (NoDup_app_remove_l _ _ N')).
     
    assert (OLDID : forall b, In b (gz_blks g) -> ~ In b (map fst nb)).
    { intros b Hb Hin. pose proof (INCg b Hb) as Hb'. apply in_map_iff in Hb'. destruct Hb' as (x & Ex & Hx).
      rewrite Forall_forall in LTd. pose proof (LTd x Hx) as Hlt. rewrite Ex in Hlt. pose proof (FRS b Hin). lia. }
    assert (LOLD : forall b, ~ In b (map fst nb) -> Lof d1 (NL ++ LBL) b = Lof d LBL b).
    { intros b NIn. rewrite EB. exact (LibBlkMap.bmap_app_new nb NL (DState.d_blocks d) LBL b LRnb NIn). }
    assert (LNEW : forall b k, In b (map fst nb) -> Lof d1 (NL ++ LBL) b = Some k -> In k NL).
    { intros b k Hin Lk. destruct (bmap_app_front nb NL (DState.d_blocks d) LBL b LRnb Hin) as (k' & Ek & Hk').
      rewrite EB in Lk. rewrite Ek in Lk. injection Lk as <-. exact Hk'. }
     
    assert (NEWAP : forall k a, In k NL -> blk_addr k <= a < blk_addr k + blk_size k ->
                      forall k0, In k0 (LB ++ LBL) -> ~ (blk_addr k0 <= a < blk_addr k0 + blk_size k0)).
    { intros k a Hk Ra k0 Hk0 Ra0.
      assert (NE : blk_id k0 <> blk_id k).
      { apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
        - exact (GzFpResultInstP.nodup_map_app_neq blk_id LB (NL ++ LBL) k0 k NDA' Hk0 (in_or_app _ _ _ (or_introl Hk))).
        - intros Eid. exact (GzFpResultInstP.nodup_map_app_neq blk_id NL LBL k k0 NDNL Hk Hk0 (eq_sym Eid)). }
      assert (Hk0' : In k0 (LB ++ NL ++ LBL)).
      { apply in_app_or in Hk0. apply in_or_app. destruct Hk0 as [Hk0|Hk0]; [left; exact Hk0|].
        right. apply in_or_app. right. exact Hk0. }
      assert (Hk' : In k (LB ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hk).
      destruct (GzCallConcP.gzc_rheap_disj st1 (LB ++ NL ++ LBL) m' k0 k RHn Hk0' Hk' NE); lia. }
     
    assert (OUTNEW : forall k a, In k NL -> blk_addr k <= a < blk_addr k + blk_size k -> b0 <= a < b0 + had -> False).
    { intros k a Hk Ra Ha. destruct (CL a Ha) as (C1 & _).
      assert (Hk' : In k (LB ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hk).
      destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL) a) as [(k0 & Hk0 & Ra0)|NIB].
      - exact (NEWAP k a Hk Ra k0 Hk0 Ra0).
      - exact (GzRpresFreshP.gz_rclient_freshP st1 (LB ++ LBL) (LB ++ NL ++ LBL) m' (bv_unsigned spk) a RHn
                 (ex_intro _ k (conj Hk' Ra)) NIB (heap_below st1 (LB ++ NL ++ LBL) m' a RHn (ex_intro _ k (conj Hk' Ra)))
                 C1). }
    split.
    { intros a [Hp|(b & k & Hb & Ns & Lk & Ra)]; [exact (FP a (or_introl Hp))|].
      destruct (in_dec N.eq_dec b (map fst nb)) as [Hin|NIn].
      - pose proof (LNEW b k Hin Lk) as Hk.
        destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL0) a) as [(k0 & Hk0 & Ra0)|Hn]; [| right; exact Hn].
        apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
        + exfalso. exact (NEWAP k a Hk Ra k0 (in_or_app _ _ _ (or_introl Hk0)) Ra0).
        + destruct (BK0 k0 Hk0) as [HkL|HXe]; [| left; exact (HXe a Ra0)].
          exfalso. exact (NEWAP k a Hk Ra k0 (in_or_app _ _ _ (or_intror HkL)) Ra0).
      - destruct (blks_dg2c_cases g ri z ist (map fst nb) b HS PERM Hb) as [Hb'|Hb']; [contradiction|].
        rewrite (LOLD b NIn) in Lk. apply FP. right. exists b, k. split; [exact Hb'|]. split; [exact Ns| split; assumption]. }
    split.
    { split.
      - apply NoDup_ListNoDup. apply (blks_dg2c_nodup g ri z ist (map fst nb) HS PERM NDnb NDg).
        intros b Hb Hb'. exact (OLDID b Hb' Hb).
      - split.
        + intros b Hb. destruct (in_dec N.eq_dec b (map fst nb)) as [Hin|NIn].
          * destruct (bmap_app_front nb NL (DState.d_blocks d) LBL b LRnb Hin) as (k & Ek & Hk).
            exists k. split; [rewrite EB; exact Ek| apply in_or_app; left; exact Hk].
          * destruct (blks_dg2c_cases g ri z ist (map fst nb) b HS PERM Hb) as [Hb'|Hb']; [contradiction|].
            destruct HEAP as (_ & HIN & _). destruct (HIN b Hb') as (k & Lk & Hk).
            exists k. split; [rewrite (LOLD b NIn); exact Lk| apply in_or_app; right; exact Hk].
        + intros b1 b2 k1 k2 _ _ L1 L2 Eid.
          assert (Ek : k1 = k2)
            by exact (GzFpResultInstP.nodup_map_eq blk_id (NL ++ LBL) k1 k2 NDNL (LibBlkMap.bmap_In _ _ _ _ L1)
                        (LibBlkMap.bmap_In _ _ _ _ L2) Eid).
          subst k2. exact (GzFpResultInstP.bmap_inj _ _ b1 b2 k1 LR1 ND1 NDNL L1 L2). }
    split.
    { intros a Ha b s k Em Lk. change (gz_msg g = GzMsg b s) in Em.
      assert (Hb : In b (gz_blks g))
        by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_msg g b s Em)).
      rewrite (LOLD b (OLDID b Hb)) in Lk. exact (MA a Ha b s k Em Lk). }
    split.
    { intros a Ha b k Hb Ns Lk Ra. change (exists oo, gz_out g = Some (b, oo)). change (b <> gz_self g) in Ns.
      destruct (in_dec N.eq_dec b (map fst nb)) as [Hin|NIn].
      - exfalso. exact (OUTNEW k a (LNEW b k Hin Lk) Ra Ha).
      - destruct (blks_dg2c_cases g ri z ist (map fst nb) b HS PERM Hb) as [Hb'|Hb']; [contradiction|].
        rewrite (LOLD b NIn) in Lk. exact (OB a Ha b k Hb' Ns Lk Ra). }
    split.
    { intros a Ha. destruct (CL a Ha) as (C1 & C2). split; [|exact C2].
      apply (GzCallConcP.gzc_rclient_mono (LB ++ LBL) (LB ++ NL ++ LBL) (bv_unsigned spk) (bv_unsigned spk) a C1
               (Z.le_refl _)).
      intros (k & Hk & Hka). exists k. split; [|exact Hka].
      apply in_app_or in Hk. apply in_or_app. destruct Hk as [Hk|Hk]; [left; exact Hk|].
      right. apply in_or_app. right. exact Hk. }
    { apply (rr_keep LBL (NL ++ LBL) b0 had RR). intros k Hk H1 H2.
      exists k. split; [apply in_or_app; right; apply in_or_app; right; exact Hk| split; assumption]. }
  Qed.

   
  Lemma out_not_strm : forall g bo oo, List.NoDup (gz_blks g) -> gz_out g = Some (bo, oo) ->
    ~ In bo (gz_strm_blks (gz_strm g)).
  Proof.
    intros g bo oo ND Eo Hb. unfold gz_blks in ND. rewrite Eo in ND.
    apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. cbn [app] in ND.
    apply NoDup_cons_iff in ND as (NI & _). apply NI. apply in_or_app. right. exact Hb.
  Qed.

   
  Lemma infl_out_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z) (d1 : DS) (st1 : PState)
      (m' : mem) (fc' : bv 32) (NL : list block) (out : list Z) (junk' : list byte),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      spk tp LB LBL (GzDcL.XI p (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)))
      lo m st1 d1 m' (NL ++ LBL) fc' B ->
    rw_cells PS m' (b0 + Z.of_nat (length acc))
      [CB (length out) (Stdio.to_bytes out); CB (Z.to_nat ((had - Z.of_nat (length acc)) - ZIface.zlength out)) junk'] ->
    ZIface.zlength out <= had - Z.of_nat (length acc) ->
    exists junk2 : list byte, rw_cells PS m' b0 [CB (length (acc ++ out)) (zbytes (acc ++ out));
                                              CB (Z.to_nat (had - Z.of_nat (length (acc ++ out)))) junk2].
  Proof.
    intros had acc g m st d LBL fc z ist HA d1 st1 m' fc' NL out junk' INV HS CP1 ON LO.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & _ & _ & _ & _).
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct OF as (OF1 & OF2 & OF3 & OF4 & OF5 & OF6 & OF7 & OF8).
    pose proof OF3 as OF3p. apply HPOUT_w in OF3.
    pose proof CP1 as CP1'. destruct CP1' as [DP1 _]. destruct DP1 as (_ & _ & _ & _ & _ & RP1 & _).
    destruct OUT as (junk & OBy).
    change [CB (length acc) (zbytes acc); CB (Z.to_nat (had - Z.of_nat (length acc))) junk]
      with ([CB (length acc) (zbytes acc)] ++ [CB (Z.to_nat (had - Z.of_nat (length acc))) junk]) in OBy.
    apply GzDeflBridgeP.rw_cells_split_d in OBy as (OB1 & _).
    assert (OB1' : rw_cells PS m' b0 [CB (length acc) (zbytes acc)]).
    { apply (cells_kept (LB ++ LBL) _ m m' b0 _ RP1 OB1). intros a Ha. cbn [cells_size csize] in Ha.
      assert (Ha' : b0 <= a < b0 + had) by lia.
      destruct (CL a Ha') as (C1 & C2). split; [exact C1|]. intros [Hx|Hs]; [|exact (C2 Hs)].
      destruct (xi_parts _ _ _ _ _ a Hx) as [H|[(b' & k' & Hb' & Lk & Ra)|[H|H]]].
      - apply (OAP a Ha'). cbv [LibRepP.fp_strm] in H. change (Z.of_N _) with 112 in H. lia.
      - assert (Hb'' : In b' (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb').
        destruct (strm_blk_ok g b' NDg Hb'') as (Hb3 & Ns).
        destruct (OB a Ha' b' k' Hb3 Ns Lk Ra) as (oo & Eo). exact (out_not_strm g b' oo NDg Eo Hb'').
      - lia.
      - unfold ZiStmtHkP.zc_X, DPSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQW.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia]. }
    exists junk'.
    assert (J : rw_cells PS m' b0 ([CB (length acc) (zbytes acc)] ++
                  [CB (length out) (Stdio.to_bytes out);
                   CB (Z.to_nat ((had - Z.of_nat (length acc)) - ZIface.zlength out)) junk'])).
    { apply GzDeflBridgeP.rw_cells_app_d; [exact OB1'|].
      match goal with |- rw_cells _ _ ?A _ => replace A with (b0 + Z.of_nat (length acc)) by (cbn; lia) end.
      exact ON. }
    apply (rw_cells_bytes_swap m' b0 _ _ J).
    - pose proof J as J'. unfold Step.rw_cells, Cells.cells_at in J'. destruct J' as [[W1 _] _].
      cbn [cells_wf cell_wf app] in W1 |- *. destruct W1 as (W1 & W2 & W3 & _).
      split; [unfold zbytes; rewrite map_length; reflexivity|]. split; [|exact I].
      rewrite W3. unfold ZIface.zlength. rewrite app_length. f_equal. lia.
    - cbn [cells_bytes cbytes app]. unfold zbytes, Stdio.to_bytes. rewrite map_app, !app_nil_r, <- app_assoc.
      reflexivity.
    - cbn [cells_size csize app]. unfold ZIface.zlength. rewrite app_length. lia.
  Qed.

   
  Lemma owned_kept : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z) b' k',
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    In b' (gz_blks g) -> b' <> gz_self g -> ~ In b' (gz_strm_blks (gz_strm g)) ->
    (forall oo, gz_out g <> Some (b', oo)) -> Lof d LBL b' = Some k' ->
    forall a, blk_addr k' <= a < blk_addr k' + blk_size k' ->
      RCLP (LB ++ LBL) (bv_unsigned spk) a
      /\ ~ (GzDcL.XI p (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
              (had - Z.of_nat (length acc)) a
            \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a).
  Proof.
    intros had acc g m st d LBL fc z ist HA b' k' INV HS Hb Ns Nst No Lk a Ra.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & _ & _ & _ & _).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct pre0_facts as (_ & _ & Etp & _).
    pose proof HEAP as (_ & _ & INJ).
    destruct REP as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & AP).
    assert (Hk : In k' (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)).
    assert (IB : GzCallP.gz_in_blks (LB ++ LBL) a) by (exists k'; split; [exact Hk| exact Ra]).
    assert (Ho : In b' (gz_owned g)).
    { pose proof Hb as Hb0. change (gz_blks g) with (gz_self g :: gz_owned g) in Hb0.
      destruct Hb0 as [E|Hb0]; [exfalso; exact (Ns (eq_sym E))| exact Hb0]. }
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr; right; right; exact IB|].
    intros [Hx|Hs].
    - destruct (xi_parts _ _ _ _ _ a Hx) as [H|[(b2 & k2 & Hb2 & L2 & Ra2)|[H|H]]].
      + cbv [LibRepP.fp_strm] in H. change (Z.of_N _) with 112 in H.
        destruct (AP b' k' Ho Lk); lia.
      + assert (Hb2' : In b2 (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb2).
        destruct (strm_blk_ok g b2 NDg Hb2') as (Hb3 & _).
        assert (NE : blk_id k2 <> blk_id k').
        { intros Eid. pose proof (INJ b2 b' k2 k' Hb3 Hb L2 Lk Eid) as E. subst b2. exact (Nst Hb2'). }
        destruct (GzCallConcP.gzc_rheap_disj st (LB ++ LBL) m k2 k' RH
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ L2))) Hk NE); lia.
      + destruct (OB a ltac:(lia) b' k' Hb Ns Lk Ra) as (oo & Eo). exact (No oo Eo).
      + destruct (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k' RH Hk) as (_ & _ & _ & _ & K5).
        unfold ZiStmtHkP.zc_X, DPSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQW.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia].
    - rewrite Etp in Hs. exact (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a RH IB Hs).
  Qed.

   
  Lemma state_pre_kept : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    forall a, p <= a < p + 136 ->
      RCLP (LB ++ LBL) (bv_unsigned spk) a
      /\ ~ (GzDcL.XI p (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
              (had - Z.of_nat (length acc)) a
            \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a).
  Proof.
    intros had acc g m st d LBL fc z ist HA INV HS a Ha.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & _ & _ & _ & _).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct pre0_facts as (_ & _ & Etp & _).
    destruct REP as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & AP).
    assert (IB : GzCallP.gz_in_blks (LB ++ LBL) a) by exact (in_blks_app_l LB LBL a (SB a ltac:(lia))).
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr; right; right; exact IB|].
    intros [Hx|Hs].
    - destruct (xi_parts _ _ _ _ _ a Hx) as [H|[(b2 & k2 & Hb2 & L2 & Ra2)|[H|H]]].
      + cbv [LibRepP.fp_strm] in H. change (Z.of_N _) with 112 in H. lia.
      + assert (Hb2' : In b2 (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb2).
        destruct (strm_blk_ok g b2 NDg Hb2') as (Hb3 & Ns2).
        assert (Ho : In b2 (gz_owned g)).
        { pose proof Hb3 as Hb0. change (gz_blks g) with (gz_self g :: gz_owned g) in Hb0.
          destruct Hb0 as [E|Hb0]; [exfalso; exact (Ns2 (eq_sym E))| exact Hb0]. }
        destruct (AP b2 k2 Ho L2); lia.
      + apply (OAP a ltac:(lia)). lia.
      + destruct IB as (k & Hk & Rk).
        destruct (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RH Hk) as (_ & _ & _ & _ & K5).
        unfold ZiStmtHkP.zc_X, DPSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQW.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia].
    - rewrite Etp in Hs. exact (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a RH IB Hs).
  Qed.

   
  Lemma infl_rep_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z) (d1 : DS) (st1 : PState)
      (m' : mem) (fc' : bv 32) (nb : list (N * (bptr * Z))) (NL : list block) ri (bi : N) (ii : list Z) (q : Z)
      (kin : block),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist -> 0 < gz_avail_in g ->
    gz_in g = Some (bi, ii) -> gz_next_in g = GpBuf q -> Lof d LBL bi = Some kin ->
    GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      spk tp LB LBL (GzDcL.XI p (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)))
      lo m st1 d1 m' (NL ++ LBL) fc' B ->
    DState.d_blocks d1 = nb ++ DState.d_blocks d ->
    (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d1) ->
    List.NoDup (map fst nb) -> LibBlkMap.lbl_rel nb NL ->
    GzDcR.infl_P HA (p + 136) (blk_addr kin + q) (GzReadM.gz_in_bytes g) (b0 + Z.of_nat (length acc))
      (had - Z.of_nat (length acc)) ist (fst (fst ri)) (snd (fst ri)) (snd ri) m'
      (LibBlkMap.bmap (DState.d_blocks d1) (NL ++ LBL)) nb [] ->
    GzReadRunPf.dinv (GzDcL0.dg2c g ri) ->
    0 <= ZIface.zr_consumed (snd (fst ri)) ->
    (exists j1 j2 j3 : list byte, rw_cells PS m' (p + 148) [CB 4 j1] /\ rw_cells PS m' (p + 172) [CB 4 j2]
       /\ rw_cells PS m' (p + 228) [CB 4 j3]) ->
    repc m' (Lof d1 (NL ++ LBL)) (GzDcL0.dg2c g ri) (b0 + Z.of_nat (length (GzDcL0.dacc acc ri)))
      (had - Z.of_nat (length (GzDcL0.dacc acc ri))).
  Proof.
    intros had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL ri bi ii q kin INV HS HAI Ei Eq Lkin CP1 EB FRS NDnb LRnb
      IP DINV KPOS (j1 & j2 & j3 & PA1 & PA2 & PA3).
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & A0d).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct OF as (OF1 & OF2 & OF3 & OF4 & OF5 & OF6 & OF7 & OF8).
    pose proof OF3 as OF3p. apply HPOUT_w in OF3.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof CP1 as CP1'. destruct CP1' as [DP1 [_ [ND1 _]]].
    destruct DP1 as (_ & _ & _ & RHn & LR1 & RP1 & _ & _ & _ & LV1).
    pose proof (GzBmapLawsInstP.rheap_nodup_P st1 (LB ++ NL ++ LBL) m' RHn) as NDA'.
    assert (NDNL : List.NoDup (map blk_id (NL ++ LBL)))
      by (pose proof NDA' as N'; rewrite map_app in N'; exact (NoDup_app_remove_l _ _ N')).
    assert (OLDID : forall b, In b (gz_blks g) -> ~ In b (map fst nb)).
    { intros b Hb Hin. pose proof (INCg b Hb) as Hb'. apply in_map_iff in Hb'. destruct Hb' as (x & Ex & Hx).
      rewrite Forall_forall in LTd. pose proof (LTd x Hx) as Hlt. rewrite Ex in Hlt. pose proof (FRS b Hin). lia. }
    assert (LOLD : forall b, ~ In b (map fst nb) -> Lof d1 (NL ++ LBL) b = Lof d LBL b).
    { intros b NIn. rewrite EB. exact (LibBlkMap.bmap_app_new nb NL (DState.d_blocks d) LBL b LRnb NIn). }
    destruct IP as (_ & PERM & SR & CUR & (junk' & ON) & KR & LO & _ & _).
    match type of LO with ?Lf _ <= _ =>
      change Lf with (fun l : list Z => Z.of_nat (length l)) in CUR, ON, LO; cbv beta in CUR, ON, LO end.
    pose proof RHv as RHv'. destruct RHv' as (MODE & _ & BUF & _ & _ & AIN & NIN & _).
    destruct BUF as [(Z0 & _)|(SZp & bi' & ii' & bo & oo & Ei' & Lii & Eo & Loo)]; [lia|].
    rewrite Ei in Ei'. injection Ei' as <- <-.
    destruct (NIN HAI) as (q' & Eq' & Q0 & Q1). rewrite Eq in Eq'. injection Eq' as <-.
    destruct (blks_nd_facts g NDg) as (NPS & NPST & NPO & NMSG & NIN_).
    destruct (NIN_ bi ii Ei) as (NBS & NBST & NBO).
    assert (LIN : Z.of_nat (length (GzReadM.gz_in_bytes g)) = gz_avail_in g).
    { unfold GzReadM.gz_in_bytes. rewrite Ei, Eq.
      rewrite firstn_length_le; [lia| rewrite skipn_length; lia]. }
    pose proof DINV as (RHE' & _ & _). destruct RHE' as (RH' & _).
    pose proof RH' as RH''. destruct RH'' as (_ & _ & _ & _ & _ & AIN' & _).
    change (0 <= gz_avail_in g - ZIface.zr_consumed (snd (fst ri)) <= gz_size g) in AIN'.
    pose proof (GzReadM.gz_rhinv_want g RHv) as (_ & SZB).
    pose proof REP as REP'.
    destruct REP' as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & Hc & L1 & L2 & L3 & L4
                      & RG & RST & BF & MD & AP).
    destruct RST as (PB & PC & MSGOK & BUFS & SOK).
    assert (Ebufs : gz_bufs g = true)
      by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
    destruct (BUFS Ebufs) as (BIN & BOUT).
    rewrite Ei in BIN. unfold gz_in_live in BIN. rewrite Eq in BIN.
    rewrite (proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia)) in BIN. cbn [fst snd] in BIN.
    destruct BIN as (BIi & R1 & R2 & jb1 & jb2 & RC).
    destruct BIi as (kin' & Lk' & Eia & Hsz). rewrite Lkin in Lk'. injection Lk' as <-.
    assert (EOL : gz_out_live g = (0, 0)) by (unfold gz_out_live; rewrite MODE, HV; reflexivity).
    rewrite Eo, EOL in BOUT. cbn [fst snd] in BOUT.
    destruct BOUT as (BOi & _ & _ & jo1 & jo2 & ROC).
    destruct BOi as (ko & Lko & Eoa & Hosz).
    assert (Eni' : gz_next_in (GzDcL0.dg2c g ri) = GpBuf (q + ZIface.zr_consumed (snd (fst ri))))
      by (unfold GzDcL0.dg2c; cbn; rewrite Eq; reflexivity).
     
    assert (PA1' : rw_cells PS m' (p + 136 + 12) [CB 4 j1]) by (replace (p + 136 + 12) with (p + 148) by lia; exact PA1).
    assert (PA2' : rw_cells PS m' (p + 136 + 36) [CB 4 j2]) by (replace (p + 136 + 36) with (p + 172) by lia; exact PA2).
    assert (PA3' : rw_cells PS m' (p + 136 + 92) [CB 4 j3]) by (replace (p + 136 + 92) with (p + 228) by lia; exact PA3).
    destruct (zs_cells_after m' _ HA (p + 136) _ _ _ _ _ _ j1 j2 j3 SR CUR PA1' PA2' PA3') as (zr1 & zr2 & Lz1 & Lz2 & ZC).
    rewrite LIN in ZC.
    replace (b0 + Z.of_nat (length acc) + Z.of_nat (length (ZIface.zr_output (snd (fst ri)))))
      with (b0 + Z.of_nat (length (GzDcL0.dacc acc ri))) in ZC
      by (unfold GzDcL0.dacc; rewrite app_length; lia).
    replace (had - Z.of_nat (length acc) - Z.of_nat (length (ZIface.zr_output (snd (fst ri)))))
      with (had - Z.of_nat (length (GzDcL0.dacc acc ri))) in ZC
      by (unfold GzDcL0.dacc; rewrite app_length; lia).
    exists pa, ma, ia, oa, nx, sr, jk, hw, ef, rs, fn, (blk_addr kin + q + ZIface.zr_consumed (snd (fst ri))),
      q1, q2, zr1, zr2.
    split.
    { destruct BI as (ks & Lks & Eks & Hks). exists ks.
      change (gz_self (GzDcL0.dg2c g ri)) with (gz_self g).
      rewrite (LOLD (gz_self g) (OLDID (gz_self g) ltac:(unfold gz_blks; left; reflexivity))).
      split; [exact Lks| split; assumption]. }
    split.
    { rewrite <- (firstn_skipn 26 (gz_cells (GzDcL0.dg2c g ri) pa ma ia oa nx sr jk hw ef rs fn
                     (blk_addr kin + q + ZIface.zr_consumed (snd (fst ri)))
                     (b0 + Z.of_nat (length (GzDcL0.dacc acc ri))) (had - Z.of_nat (length (GzDcL0.dacc acc ri)))
                     q1 q2 zr1 zr2)).
      apply GzDeflBridgeP.rw_cells_app_d.
      - change (firstn 26 (gz_cells (GzDcL0.dg2c g ri) pa ma ia oa nx sr jk hw ef rs fn
                             (blk_addr kin + q + ZIface.zr_consumed (snd (fst ri)))
                             (b0 + Z.of_nat (length (GzDcL0.dacc acc ri))) (had - Z.of_nat (length (GzDcL0.dacc acc ri)))
                             q1 q2 zr1 zr2))
          with (firstn 26 (gz_cells g pa ma ia oa nx sr jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                             (had - Z.of_nat (length acc)) q1 q2 q3 q4)).
        rewrite <- (firstn_skipn 26 (gz_cells g pa ma ia oa nx sr jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                                      (had - Z.of_nat (length acc)) q1 q2 q3 q4)) in Hc.
        apply GzDeflBridgeP.rw_cells_split_d in Hc as (HF & _).
        apply (cells_kept (LB ++ LBL) _ m m' p _ RP1 HF).
        intros a Ha. rewrite gz_cells_lo26_size in Ha.
        exact (state_pre_kept had acc g m st d LBL fc z ist HA INV HS a ltac:(lia)).
      - rewrite gz_cells_lo26_size. change (Z.of_nat 136) with 136.
        cbn [skipn gz_cells].
        destruct (gz_avail_in (GzDcL0.dg2c g ri) =? 0); [exact ZC|].
        rewrite Eni'. cbn [gz_ptr_val].
        replace (ia + (q + ZIface.zr_consumed (snd (fst ri)))) with (blk_addr kin + q + ZIface.zr_consumed (snd (fst ri)))
          by lia.
        exact ZC. }
    split; [exact L1|]. split; [exact L2|]. split; [exact Lz1|]. split; [exact Lz2|].
    split.
    { destruct RG as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19
                      & G20 & G21 & G22 & G23).
      refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj G6 (conj G7 (conj G8 (conj G9 (conj G10 (conj G11 (conj G12
                (conj G13 (conj G14 (conj G15 (conj G16 (conj G17 (conj G18 (conj G19 (conj _ (conj G21 (conj G22 G23)))))))))))))))))))))).
      unfold gz_u32. change (gz_avail_in (GzDcL0.dg2c g ri)) with (gz_avail_in g - ZIface.zr_consumed (snd (fst ri))).
      lia. }
    split.
    { split.
      { change (gz_path_blk (GzDcL0.dg2c g ri)) with (gz_path_blk g). change (gz_path (GzDcL0.dg2c g ri)) with (gz_path g).
        destruct PB as (kp & Lkp & Epa & Hpsz). exists kp.
        rewrite (LOLD _ (OLDID _ ltac:(unfold gz_blks; right; left; reflexivity))).
        split; [exact Lkp| split; assumption]. }
      split.
      { destruct PB as (kp & Lkp & Epa & Hpsz).
        apply (cells_kept (LB ++ LBL) _ m m' pa _ RP1 PC). intros a Ha. cbn [cells_size csize] in Ha.
        exact (owned_kept had acc g m st d LBL fc z ist HA (gz_path_blk g) kp INV HS
                 ltac:(unfold gz_blks; right; left; reflexivity) NPS NPST (fun oo E => NPO _ _ E eq_refl) Lkp a
                 ltac:(lia)). }
      split.
      { unfold msg_ok in MSGOK |- *.
        change (gz_msg (GzDcL0.dg2c g ri)) with (gz_msg g). change (gz_err (GzDcL0.dg2c g ri)) with (gz_err g).
        revert MSGOK. destruct (gz_msg g) as [|bm sm] eqn:Em; intros MSGOK; [exact MSGOK|].
        destruct MSGOK as (NE & (km & Lkm & Ema & Hmsz) & CM).
        destruct (NMSG bm sm ltac:(first [exact Em | reflexivity])) as (NMS & NMST & NMO).
        assert (Hbm : In bm (gz_blks g))
          by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_msg g bm sm Em)).
        split; [exact NE|]. split.
        - exists km. rewrite (LOLD bm (OLDID bm Hbm)). split; [exact Lkm| split; assumption].
        - apply (cells_kept (LB ++ LBL) _ m m' ma _ RP1 CM). intros a Ha. cbn [cells_size csize] in Ha.
          exact (owned_kept had acc g m st d LBL fc z ist HA bm km INV HS Hbm NMS NMST (fun oo E => NMO _ _ E eq_refl) Lkm a
                   ltac:(lia)). }
      split.
      { intros _. split.
        - change (gz_in (GzDcL0.dg2c g ri)) with (gz_in g). rewrite Ei.
          unfold gz_in_live. rewrite Eni'.
          change (gz_avail_in (GzDcL0.dg2c g ri)) with (gz_avail_in g - ZIface.zr_consumed (snd (fst ri))).
          assert (RC' : rw_cells PS m' ia [CB (Z.to_nat q) jb1;
                          CB (Z.to_nat (q + gz_avail_in g - q)) (zbytes (gz_slice ii q (q + gz_avail_in g)));
                          CB (length ii - Z.to_nat (q + gz_avail_in g)) jb2]).
          { apply (cells_kept (LB ++ LBL) _ m m' ia _ RP1 RC). intros a Ha. cbn [cells_size csize] in Ha.
            exact (owned_kept had acc g m st d LBL fc z ist HA bi kin INV HS (in_in_blks g bi ii Ei) NBS NBST
                     (fun oo E => NBO _ _ E eq_refl) Lkin a ltac:(lia)). }
          assert (BI2 : blk_is (Lof d1 (NL ++ LBL)) bi ia (Z.of_nat (length ii))).
          { exists kin. rewrite (LOLD bi (OLDID bi (in_in_blks g bi ii Ei))). split; [exact Lkin| split; assumption]. }
          destruct (gz_avail_in g - ZIface.zr_consumed (snd (fst ri)) =? 0) eqn:EA; cbn [fst snd].
          + destruct (inbuf_empty m' ia ii q (gz_avail_in g) jb1 jb2 Q0 ltac:(lia) ltac:(lia) RC') as (j1' & j2' & RC2).
            split; [exact BI2|]. split; [lia|]. split; [lia|]. exists j1', j2'. exact RC2.
          + apply Z.eqb_neq in EA.
            destruct (inbuf_reslice m' ia ii q (gz_avail_in g) (ZIface.zr_consumed (snd (fst ri))) jb1 jb2 Q0
                        ltac:(lia) ltac:(lia) RC') as (j1' & j2' & RC2).
            split; [exact BI2|]. split; [lia|]. split; [lia|]. exists j1', j2'. exact RC2.
        - change (gz_out (GzDcL0.dg2c g ri)) with (gz_out g). rewrite Eo.
          assert (EOL' : gz_out_live (GzDcL0.dg2c g ri) = (0, 0)).
          { unfold gz_out_live. change (gz_mode (GzDcL0.dg2c g ri)) with (gz_mode g).
            change (gz_have (GzDcL0.dg2c g ri)) with (gz_have g). rewrite MODE, HV. reflexivity. }
          rewrite EOL'. cbn [fst snd].
          assert (Hbo : In bo (gz_blks g)) by exact (out_in_blks g bo oo Eo).
          split.
          { exists ko. rewrite (LOLD bo (OLDID bo Hbo)). split; [exact Lko| split; assumption]. }
          split; [lia|]. split; [lia|].
          pose proof HEAP as (_ & _ & INJ).
          pose proof (out_not_strm g bo oo NDg Eo) as NOS.
          assert (NBOS : bo <> gz_self g).
          { intros E. pose proof NDg as N'. unfold gz_blks in N'. rewrite Ei, Eo in N'. cbn [app] in N'.
            apply NoDup_cons_iff in N' as (NI & _). apply NI. rewrite <- E. right. right. left. reflexivity. }
          assert (Hko : In ko (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lko)).
          assert (Ho : In bo (gz_owned g)).
          { pose proof Hbo as H'. change (gz_blks g) with (gz_self g :: gz_owned g) in H'.
            destruct H' as [E'|H']; [exfalso; exact (NBOS (eq_sym E'))| exact H']. }
          destruct (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m ko RH Hko) as (K1 & _ & _ & K4 & K5).
          assert (KXg : forall x, oa <= x < oa + Z.of_nat (length oo) ->
                    ~ (b0 + Z.of_nat (length acc) <= x < b0 + Z.of_nat (length acc) + (had - Z.of_nat (length acc))) ->
                    RCLP (LB ++ LBL) (bv_unsigned spk) x
                    /\ ~ (GzDcL.XI p (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                            (had - Z.of_nat (length acc)) x
                          \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp x)).
          { intros x Hx Nx.
            assert (IBx : GzCallP.gz_in_blks (LB ++ LBL) x) by (exists ko; split; [exact Hko| lia]).
            split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr; right; right; exact IBx|].
            intros [Hxi|Hs].
            - destruct (xi_parts _ _ _ _ _ x Hxi) as [H|[(b2 & k2 & Hb2 & Lk2 & Ra2)|[H|H]]].
              + cbv [LibRepP.fp_strm] in H. change (Z.of_N _) with 112 in H. destruct (AP bo ko Ho Lko); lia.
              + assert (Hb2' : In b2 (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb2).
                destruct (strm_blk_ok g b2 NDg Hb2') as (Hb3 & _).
                assert (NE : blk_id k2 <> blk_id ko).
                { intros Eid. pose proof (INJ b2 bo k2 ko Hb3 Hbo Lk2 Lko Eid) as E. subst b2. exact (NOS Hb2'). }
                destruct (GzCallConcP.gzc_rheap_disj st (LB ++ LBL) m k2 ko RH
                            (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk2))) Hko NE); lia.
              + exact (Nx H).
              + unfold ZiStmtHkP.zc_X, DPSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQW.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia].
            - destruct pre0_facts as (_ & _ & Etp & _). rewrite Etp in Hs.
              exact (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m x RH IBx Hs). }
          assert (PBY : forall x, oa <= x < oa + Z.of_nat (length oo) ->
                          (exists b, Mem.mrd PS m' (Mem.wa x) = Some b) /\ wview PS m' (Mem.wa x) <> None).
          { intros x Hx.
            destruct (Z_lt_le_dec x (b0 + Z.of_nat (length acc))) as [Lx|Lx];
              [|destruct (Z_lt_le_dec x (b0 + Z.of_nat (length acc) + (had - Z.of_nat (length acc)))) as [Ux|Ux]].
            2:{ split; [apply (rw_cells_readable m' _ _ x ON)| apply (rw_cells_writable m' _ _ x ON)];
                cbn [cells_size csize]; lia. }
            all: destruct (KXg x Hx ltac:(lia)) as (C1 & C2).
            all: destruct (RP1 x ltac:(lia) C1 C2) as (Ex & Wx).
            all: match type of ROC with rw_cells _ _ _ ?cs =>
                   assert (Hxo : oa <= x < oa + Z.of_nat (cells_size cs))
                     by (cbn [cells_size csize]; first [solve [clear - Hx; lia] | lia]) end.
            all: split; [destruct (rw_cells_readable m oa _ x ROC Hxo) as (bx & Bx);
                         exists bx; unfold Mem.mrd in Bx |- *; rewrite Ex; exact Bx
                        | exact (Wx (rw_cells_writable m oa _ x ROC Hxo))]. }
          destruct (cells_from_rw m' oa (length oo) ltac:(lia) ltac:(lia) PBY) as (bs & RB).
          exists (@nil byte). exists bs. apply (rw_cells_bytes_swap m' oa _ _ RB).
          + pose proof RB as RB'. unfold Step.rw_cells, Cells.cells_at in RB'. destruct RB' as [[Wb _] _].
            cbn [cells_wf cell_wf] in Wb |- *. destruct Wb as (Wb & _).
            split; [reflexivity|]. split; [reflexivity|]. split; [rewrite Wb; lia| exact I].
          + cbn [cells_bytes cbytes]. reflexivity.
          + cbn [cells_size csize]. lia. }
      { unfold gz_strm_ok. change (gz_strm (GzDcL0.dg2c g ri)) with (GzInf (ZIface.zr_strm (snd (fst ri))) (fst (fst ri))).
        exists HA. exact SR. } }
    split; [exact BF|]. split; [exact MD|].
    intros b k Hb Lk.
    assert (ND' : List.NoDup (gz_blks (GzDcL0.dg2c g ri))).
    { apply (blks_dg2c_nodup g ri z ist (map fst nb) HS PERM NDnb NDg). intros b2 Hb2 Hb2'. exact (OLDID b2 Hb2' Hb2). }
    assert (Hb' : In b (gz_blks (GzDcL0.dg2c g ri)))
      by (change (gz_blks (GzDcL0.dg2c g ri)) with (gz_self g :: gz_owned (GzDcL0.dg2c g ri)); right; exact Hb).
    assert (Nbs : b <> gz_self g).
    { intros E. change (gz_blks (GzDcL0.dg2c g ri)) with (gz_self g :: gz_owned (GzDcL0.dg2c g ri)) in ND'.
      apply NoDup_cons_iff in ND' as (NI & _). apply NI. rewrite <- E. exact Hb. }
    destruct BI as (ks & Lks & Eks & Hks).
    destruct (in_dec N.eq_dec b (map fst nb)) as [Hin|NIn].
    - destruct (bmap_app_front nb NL (DState.d_blocks d) LBL b LRnb Hin) as (k' & Ek & Hk').
      rewrite EB in Lk. rewrite Ek in Lk. injection Lk as <-.
      assert (Hks' : In ks LBL) by exact (LibBlkMap.bmap_In _ _ _ _ Lks).
      assert (NE : blk_id k' <> blk_id ks)
        by exact (GzFpResultInstP.nodup_map_app_neq blk_id NL LBL k' ks NDNL Hk' Hks').
      destruct (GzCallConcP.gzc_rheap_disj st1 (LB ++ NL ++ LBL) m' k' ks RHn
                  (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hk'))))
                  (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hks')))) NE); lia.
    - destruct (blks_dg2c_cases g ri z ist (map fst nb) b HS PERM Hb') as [Hb2|Hb2]; [contradiction|].
      rewrite (LOLD b NIn) in Lk.
      assert (Ho : In b (gz_owned g)).
      { pose proof Hb2 as H'. change (gz_blks g) with (gz_self g :: gz_owned g) in H'.
        destruct H' as [E'|H']; [exfalso; exact (Nbs (eq_sym E'))| exact H']. }
      exact (AP b k Ho Lk).
  Qed.

  

  Lemma blk_rw4 : forall s (LBx : list block) (m : mem) A,
    RHEAPP s LBx m -> (forall a, A <= a < A + 4 -> GzCallP.gz_in_blks LBx a) ->
    exists j, rw_cells PS m A [CB 4 j].
  Proof.
    intros s LBx m A RHx IB.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    destruct (IB A ltac:(lia)) as (k & Hk & Hka).
    destruct (RMalloc_ifaceP.RHEAP_block_range_proof s LBx m k RHx Hk) as (K1 & _ & _ & K4 & _).
    destruct (IB (A + 3) ltac:(lia)) as (k3 & Hk3 & Hka3).
    destruct (RMalloc_ifaceP.RHEAP_block_range_proof s LBx m k3 RHx Hk3) as (_ & _ & _ & K4' & _).
    apply (cells_from_rw m A 4); [lia| cbn; lia|].
    intros x Hx. destruct (IB x ltac:(cbn in Hx; lia)) as (kx & Hkx & Hkxa).
    destruct (ZiCopyViewP.rheap_block_bytes s LBx m kx x 1 RHx Hkx ltac:(lia) ltac:(lia) ltac:(lia))
      as (WA & bs & Lbs & BA).
    change (Z.to_nat 1) with 1%nat in Lbs.
    assert (RC : rw_cells PS m x [CB (length bs) bs]).
    { apply ZiCopyViewP.cb_of_bytes; [exact BA| rewrite Lbs; exact WA]. }
    rewrite Lbs in RC.
    split; [apply (rw_cells_readable m x _ x RC)| apply (rw_cells_writable m x _ x RC)]; cbn [cells_size csize]; lia.
  Qed.

   
  Lemma HX_infl_c : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist -> 0 < gz_avail_in g -> Z.of_nat (length acc) < had ->
    DState.d_alloc_n d + ZiStmt2DP.ZI2_TICKS < 2^31 ->
    exists (HA : Z -> option Z) (inp outp : Z),
      GzZrC0.ZCPRE ZiStmtDP.ZI_STACK_P ZiStmt2DP.ZI2_TICKS m st d LB LBL (wz (AddrPS.f_gz_decomp + 128)) spk tp fc lo B
      /\ implM PS (ZHooksS.zliftZC raw_malloc raw_free (ZiStmtHkP.hi_req ZiStmtHkP.HI_ZC) ZHooksD.G0
                     (fun hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist
                                  (ZIface.mkZCall (GzReadM.gz_in_bytes g) (had - Z.of_nat (length acc)) z)
                                  ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) st
           (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
              ZiStmtZcE.zi_hook_postE
                (GzDcR.infl_X (LibBlkMap.bmap (DState.d_blocks d) LBL) HA (p + 136) ist outp (had - Z.of_nat (length acc))
                   ist' zr hd') d st LB LBL m
                (wz (AddrPS.f_gz_decomp + 128)) spk gp tp (wz p) (wz ret) (wz (p + 136)) (sx32 (wz had)) (wz (-1))
                (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 lo B (ZIface.zr_rc zr) d' st'
                (GzDcR.infl_P HA (p + 136) inp (GzReadM.gz_in_bytes g) outp (had - Z.of_nat (length acc)) ist ist' zr hd')
                ms')
           (MS (mkR (wz (AddrPS.f_gz_decomp + 128)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136))
                    (wz ZIface.Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4))
                    (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6)
               F (wz ZiStmt2DP.P_INFLATE) fc None m (seg_rom PS))
      /\ (forall i zr h x, TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= x < TrampSysStmt.SYS_END AddrPS.d_fabsent ->
            ~ GzDcR.infl_X (LibBlkMap.bmap (DState.d_blocks d) LBL) HA (p + 136) ist outp (had - Z.of_nat (length acc))
                i zr h x)
      /\ (forall ri d1 st1 m' fc' nb NL,
            GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
              GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
              spk tp LB LBL (GzDcL.XI p (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist outp (had - Z.of_nat (length acc)))
              lo m st1 d1 m' (NL ++ LBL) fc' B ->
            GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d1 LBL (NL ++ LBL) ->
            DState.d_blocks d1 = nb ++ DState.d_blocks d ->
            DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
            DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
            DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + ZiStmt2DP.ZI2_TICKS ->
            (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d1) ->
            List.NoDup (map fst nb) -> LibBlkMap.lbl_rel nb NL ->
            GzReadRunPf.dinv (GzDcL0.dg2c g ri) ->
            GzDcR.infl_P HA (p + 136) inp (GzReadM.gz_in_bytes g) outp (had - Z.of_nat (length acc)) ist
              (fst (fst ri)) (snd (fst ri)) (snd ri) m' (LibBlkMap.bmap (DState.d_blocks d1) (NL ++ LBL)) nb [] ->
            0 <= ZIface.zr_consumed (snd (fst ri)) ->
            INVC m' st1 d1 (NL ++ LBL) fc' (GzDcL0.dg2c g ri) had (GzDcL0.dacc acc ri)).
  Proof.
    intros had ret acc g m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HS HAI HLT TK.
    destruct (infl_call_c had ret acc g m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HS HAI HLT TK)
      as (bi & ii & q & kin & Ei & Eq & Lkin & Q0 & HA & PRE & RUN & TAB).
    exists HA, (blk_addr kin + q), (b0 + Z.of_nat (length acc)).
    split; [exact PRE|]. split; [exact RUN|]. split; [exact TAB|].
    intros ri d1 st1 m' fc' nb NL CP1 LK1 EB Esc Ecf Esys AM FRS NDnb LRnb DINV IP KPOS.
    destruct AM as (AMa & _).
    pose proof INV as INV0.
    destruct INV0 as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct (infl_ctl_c had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL INV HS CP1 LK1 EB Esc Ecf AMa FRS)
      as (P1' & CP' & BK' & LK' & FR' & SB' & AN').
    pose proof IP as IP'. destruct IP' as (_ & PERM & _ & _ & (junk' & ON) & _ & LO & _ & _).
    match type of LO with ?Lf _ <= _ =>
      change Lf with (fun l : list Z => Z.of_nat (length l)) in ON, LO; cbv beta in ON, LO end.
    destruct (infl_hnd_c had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL ri INV HS CP1 EB FRS NDnb LRnb PERM)
      as (FP' & HEAP' & MA' & OB' & CL' & RR').
    destruct (infl_out_c had acc g m st d LBL fc z ist HA d1 st1 m' fc' NL (ZIface.zr_output (snd (fst ri))) junk'
                INV HS CP1 ON LO) as (junk2 & OUT').
     
    assert (PADS : exists j1 j2 j3 : list byte, rw_cells PS m' (p + 148) [CB 4 j1] /\ rw_cells PS m' (p + 172) [CB 4 j2]
                     /\ rw_cells PS m' (p + 228) [CB 4 j3]).
    { pose proof CP1 as CP1'. destruct CP1' as [DP1 _]. destruct DP1 as (_ & _ & _ & RHn & _).
      assert (IBS : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ NL ++ LBL) a).
      { intros a Ha. destruct (SB' a Ha) as (k & Hk & Hka). exists k. split; [apply in_or_app; right; exact Hk| exact Hka]. }
      destruct (blk_rw4 st1 _ m' (p + 148) RHn (fun a Ha => IBS a ltac:(lia))) as (j1 & R1).
      destruct (blk_rw4 st1 _ m' (p + 172) RHn (fun a Ha => IBS a ltac:(lia))) as (j2 & R2).
      destruct (blk_rw4 st1 _ m' (p + 228) RHn (fun a Ha => IBS a ltac:(lia))) as (j3 & R3).
      exists j1, j2, j3. split; [exact R1| split; [exact R2| exact R3]]. }
    pose proof (infl_rep_c had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL ri bi ii q kin INV HS HAI Ei Eq Lkin CP1 EB
                  FRS NDnb LRnb IP DINV KPOS PADS) as REP'.
     
    assert (MK' : forall b, In b (gz_blks g0) -> In b (gz_blks (GzDcL0.dg2c g ri)) ->
                    Lof d1 (NL ++ LBL) b = Lof d0 LBL0 b).
    { intros b H0 H1. pose proof (HG0 b H0) as Hlt.
      destruct (blks_dg2c_cases g ri z ist (map fst nb) b HS PERM H1) as [Hn|Hg].
      - exfalso. pose proof (FRS b Hn). lia.
      - assert (NIn : ~ In b (map fst nb)) by (intros Hn; pose proof (FRS b Hn); lia).
        rewrite EB. rewrite <- (MK b H0 Hg). exact (LibBlkMap.bmap_app_new nb NL (DState.d_blocks d) LBL b LRnb NIn). }
    destruct DINV as ((RH2 & MO2) & SZ2 & (RW2 & WQ2 & UI2)).
    split; [exact P1'|]. split; [exact CP'|]. split; [exact BK'|]. split; [exact LK'|]. split; [exact FP'|].
    split; [exact FR'|]. split; [exact SB'|]. split; [exact AN'|]. split; [exact REP'|]. split; [exact HEAP'|].
    split; [exists junk2; exact OUT'|]. split; [exact OAP|].
    split; [unfold GzDcL0.dacc; rewrite app_length; lia|]. split; [exact B0|]. split; [exact B0H|].
    split; [exact RH2|]. split; [exact JR|]. split; [exact WQ2|]. split; [exact UI2|]. split; [exact MO2|].
    split; [exact RW2|]. split; [rewrite Esys; exact SW|]. split; [exact CL'|]. split; [exact MA'|].
    split; [exact SZ|]. split; [exact HW|]. split; [exact OB'|]. split; [exact OF|]. split; [exact HV|].
    split; [exact RR'|]. exact MK'.
  Qed.
End DcConc.
