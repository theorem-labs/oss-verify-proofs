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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap GzReadM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzErrorS GzRunFacts GzErrorRun GzReadFacts GzReadRunPf
  GzReadCP0 StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc InflatePadOk InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzKeepSeqP GzFpResultInstP ZliftSRefileP GzDcL0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocTree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzAvailPfU GzDecompWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP TrampSysStmt GzBmapLawsInstP GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRpresFreshU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RoLitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_zmsgstrU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzFpResultU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzDcVS GzDcVK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation DEFC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation INFC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation RCLP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
#[local] Abbreviation RHEAPP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
#[local] Abbreviation RCLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range.
#[local] Abbreviation wz z := (Z_to_bv 64 z).


 
Lemma rw_cells_split_g : forall m A l1 l2, rw_cells PS m A (l1 ++ l2) ->
  rw_cells PS m A l1 /\ rw_cells PS m (A + Z.of_nat (cells_size l1)) l2.
Proof. exact GzAvailPfU.rw_cells_split2. Qed.

Lemma rw_cells_app_g : forall m A l1 l2, rw_cells PS m A l1 -> rw_cells PS m (A + Z.of_nat (cells_size l1)) l2 ->
  rw_cells PS m A (l1 ++ l2).
Proof. exact GzAvailPfU.rw_cells_join2. Qed.

 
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
  gzrest PS DEFC INFC m L p g pa ma ia oa ->
  gzrest PS DEFC INFC m L p (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g)))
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
  gzrep PS DEFC INFC m L p g -> gz_has_def g = false ->
  rw_cells PS m (p + 160) [C8 (Z_to_bv 64 no)] -> rw_cells PS m (p + 168) [C4 (Z_to_bv 64 ao)] ->
  exists (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte),
      blk_is L (gz_self g) p 248
      /\ rw_cells PS m p (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
      /\ gz_ranges g
      /\ gzrest PS DEFC INFC m L p g pa ma ia oa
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
  apply rw_cells_split_g in Hc as (HP & HMS). apply rw_cells_split_g in HMS as (_ & HS).
  rewrite gz_cells_lo29_size in HS.
  apply rw_cells_app_g; [exact HP|]. apply rw_cells_app_g.
  - rewrite gz_cells_lo29_size. unfold pick, c8, c4. rewrite HD.
    change ([Cells.C8 (Z_to_bv 64 no); Cells.C4 (Z_to_bv 64 ao)])
      with ([Cells.C8 (Z_to_bv 64 no)] ++ [Cells.C4 (Z_to_bv 64 ao)]).
    apply rw_cells_app_g; [exact C1|].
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
  refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rpres_except_rw_cells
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
  intros m A c cs A' H1 E H2. change (c :: cs) with ([c] ++ cs). apply rw_cells_app_g; [exact H1|].
  replace (A + Z.of_nat (cells_size [c])) with A' by (subst A'; cbn; lia). exact H2.
Qed.



Lemma zs_cells_after : forall (m : mem) L HA pv z ist ni ai no ao j1 j2 j3,
  ZiRepU.srep_inf_h ZRepU.HK_ZC m L HA pv z ist -> ZiStmt2DU.zi_cursors m pv ni ai no ao ->
  rw_cells PS m (pv + 12) [CB 4 j1] -> rw_cells PS m (pv + 36) [CB 4 j2] -> rw_cells PS m (pv + 92) [CB 4 j3] ->
  exists zr1 zr2 : list byte, length zr1 = 12%nat /\ length zr2 = 76%nat
    /\ rw_cells PS m pv [C8 (Z_to_bv 64 ni); C4 (Z_to_bv 64 ai); CB 12 zr1; C8 (Z_to_bv 64 no); C4 (Z_to_bv 64 ao);
                       CB 76 zr2].
Proof.
  intros m L HA pv z ist ni ai no ao j1 j2 j3 SR (CNI & CAI & CNO & CAO) P1 P2 P3.
  unfold ZiRepU.srep_inf_h, ZiRepU.srep_inf_hz in SR. destruct SR as (s' & _ & X).
  unfold ZiRepU.srep_inf_x_hz in X. destruct X as (S & Wn & h & SAt).
  unfold ZiRepU.srep_inf_at_hz in SAt. destruct SAt as (ZS & _).
  unfold ZRepU.zsrep_hz in ZS.
  destruct ZS as (CS & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma & _ & CMSG) & (ni0 & ai0 & no0 & ao0 & rs0 & _ & _ & _ & _
                  & CRS) & _).
  assert (R1 : rw_cells PS m (pv + 12) [CB 4 j1; C8 (Z_to_bv 64 (ZIface.zs_total_in z))]).
  { apply (rw_cells_cons m _ _ _ (pv + 16) P1); [cbn; lia| exact CTI]. }
  assert (R2 : rw_cells PS m (pv + 36)
                 [CB 4 j2; C8 (Z_to_bv 64 (ZIface.zs_total_out z)); C8 (Z_to_bv 64 ma); C8 (Z_to_bv 64 S);
                  C8 (Z_to_bv 64 (ZRepU.hk_za ZRepU.HK_ZC)); C8 (Z_to_bv 64 (ZRepU.hk_zf ZRepU.HK_ZC)); C8 (Z_to_bv 64 0);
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
                  C8 (Z_to_bv 64 (ZRepU.hk_za ZRepU.HK_ZC)); C8 (Z_to_bv 64 (ZRepU.hk_zf ZRepU.HK_ZC)); C8 (Z_to_bv 64 0);
                  C4 (Z_to_bv 64 (ZIface.zs_data_type z)); CB 4 j3; C8 (Z_to_bv 64 (ZIface.zs_adler z)); C8 rs0]).
  pose proof P1 as P1'. unfold Step.rw_cells, Cells.cells_at in P1'. destruct P1' as [[W1 _] _].
  pose proof P2 as P2'. unfold Step.rw_cells, Cells.cells_at in P2'. destruct P2' as [[W2 _] _].
  pose proof P3 as P3'. unfold Step.rw_cells, Cells.cells_at in P3'. destruct P3' as [[W3 _] _].
  cbn [cells_wf cell_wf] in W1, W2, W3. destruct W1 as (W1 & _). destruct W2 as (W2 & _). destruct W3 as (W3 & _).
  split; [cbn [cells_bytes cbytes]; rewrite !app_length, W1; reflexivity|].
  split; [cbn [cells_bytes cbytes]; rewrite !app_length, W2, W3; reflexivity|].
  replace (pv + AddrUS.o_z_stream__next_in) with pv in CNI by lia.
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
  Permutation (nbids ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.LibInvD.inf_blks ist) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.LibInvD.inf_blks (fst (fst ri))) ->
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
  assert (Hb' : In b (nbids ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.LibInvD.inf_blks ist)) by (apply (Permutation_in _ (Permutation_sym P)); exact Hb).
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
  Permutation (nbids ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.LibInvD.inf_blks ist) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.LibInvD.inf_blks (fst (fst ri))) ->
  List.NoDup nbids -> List.NoDup (gz_blks g) -> (forall b, In b nbids -> ~ In b (gz_blks g)) ->
  List.NoDup (gz_blks (GzDcL0.dg2c g ri)).
Proof.
  intros g ri z ist nbids HS P N1 N2 D.
  set (X := [gz_self g; gz_path_blk g] ++ (match gz_in g with Some (b, _) => [b] | None => [] end
              ++ (match gz_out g with Some (b, _) => [b] | None => [] end
              ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end))).
  assert (E1 : gz_blks (GzDcL0.dg2c g ri) = X ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.LibInvD.inf_blks (fst (fst ri)))
    by (unfold X; rewrite <- !app_assoc; reflexivity).
  assert (E2 : gz_blks g = X ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.LibInvD.inf_blks ist)
    by (unfold X; rewrite <- !app_assoc; unfold gz_blks; rewrite HS; reflexivity).
  rewrite E1. apply (Permutation_NoDup (Permutation_sym (perm_front X _ _ nbids P))).
  rewrite <- E2. exact (nodup_app_intro nbids (gz_blks g) N1 N2 D).
Qed.

 
 
Definition rom_bU (x : Z) : byte :=
  match seg_rom PS (Z_to_bv 64 x) with Some b => b | None => Z_to_bv 8 0 end.
 
Definition slack7U (x : Z) : list byte :=
  [rom_bU x; rom_bU (x + 1); rom_bU (x + 2); rom_bU (x + 3); rom_bU (x + 4); rom_bU (x + 5); rom_bU (x + 6)].
 
Definition slack_ok_bU (x : Z) : bool :=
  forallb (fun j => match seg_rom PS (Z_to_bv 64 (x + j)) with Some _ => true | None => false end)
    [0; 1; 2; 3; 4; 5; 6].

 
Lemma rom_readU : forall (m : mem) x, Mem.mem_inv PS m -> 0 <= x < 2^64 ->
  Mem.ro_addr PS (Z_to_bv 64 x) = true -> seg_rom PS (Z_to_bv 64 x) <> None ->
  Mem.mrd PS m (Mem.wa x) = Some (rom_bU x).
Proof.
  intros m x MI Hx R S. unfold Mem.wa. rewrite (RoLitU.ro_mrd_romU m _ MI R). unfold rom_bU.
  destruct (seg_rom PS (Z_to_bv 64 x)) as [b|]; [reflexivity| congruence].
Qed.

Lemma slack_ok_atU : forall x j, slack_ok_bU x = true -> In j [0; 1; 2; 3; 4; 5; 6] ->
  seg_rom PS (Z_to_bv 64 (x + j)) <> None.
Proof.
  intros x j H Hj. unfold slack_ok_bU in H. rewrite forallb_forall in H. specialize (H j Hj).
  destruct (seg_rom PS (Z_to_bv 64 (x + j))); [discriminate| discriminate H].
Qed.

 
Lemma slack7_bytesU : forall (m : mem) x, Mem.mem_inv PS m -> 0 <= x -> x + 7 <= 2^64 ->
  (forall y, x <= y < x + 7 -> Mem.ro_addr PS (Z_to_bv 64 y) = true) -> slack_ok_bU x = true ->
  Mem.bytes_at PS m x (slack7U x).
Proof.
  intros m x MI H0 H7 RO SB. unfold Mem.bytes_at. split; [lia|]. split; [unfold slack7U; cbn [length]; lia|].
  intros i Hi. unfold slack7U in Hi. cbn [length] in Hi.
  assert (E : forall j, In j [0; 1; 2; 3; 4; 5; 6] -> Mem.mrd PS m (Mem.wa (x + j)) = Some (rom_bU (x + j))).
  { intros j Hj. assert (Rj : 0 <= j <= 6) by (cbn in Hj; lia).
    apply rom_readU; [exact MI| lia| apply RO; lia| exact (slack_ok_atU x j SB Hj)]. }
  unfold slack7U. rewrite (E (Z.of_nat i)) by (cbn; lia).
  do 7 (destruct i as [|i]; [cbn [nth_error]; f_equal; f_equal; lia|]).
  lia.
Qed.
Section DcConcU.
  Context {rc : runConstT}.
   
  #[local] Abbreviation ZCPREU := (@GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU
                                     GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU
                                     GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U).
  #[local] Abbreviation ZCPOSTCU := (GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU
                                       GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                                       GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU).
  Lemma cpost_trans : forall (sp tp : word) (LB LBL LBL1 LBL2 : list block) (X1 X2 : Z -> Prop) (lo B : Z)
      (m m1 m2 : mem) (st1 st2 : PState) (d1 d2 : DS) (fc1 fc2 : bv 32),
    ZCPOSTCU sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    ZCPOSTCU sp tp LB LBL1 X2 lo m1 st2 d2 m2 LBL2 fc2 B ->
    ZCPOSTCU sp tp LB LBL (fun a => X1 a \/ X2 a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using.
    intros sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 [D1 _] [D2 [XP2 [ND2 ID2]]].
    split; [| split; [exact XP2| split; [exact ND2| exact ID2]]].
    pose proof D1 as D1'. unfold GzCallP.gz_dpost in D1'.
    destruct D1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LV1).
    exact (GzDpostSeqP.gz_dpost_trans GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
             GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
             GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
             GzCallConcU.gzc_rpres_listU sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 D1 D2 LV1).
  Qed.

  Lemma cpost_shrink : forall (sp tp : word) (LB LBL LBL' : list block) (X Y : Z -> Prop) (lo B : Z) (m m' : mem)
      (st' : PState) (d' : DS) (fc' : bv 32),
    ZCPOSTCU sp tp LB LBL (fun a => X a \/ Y a) lo m st' d' m' LBL' fc' B ->
    (forall a, Y a -> X a \/ (~ RCLP (LB ++ LBL) (bv_unsigned sp) a
                            /\ ~ GzCallP.gz_in_blks LBL a)) ->
    ZCPOSTCU sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof using.
    intros sp tp LB LBL LBL' X Y lo B m m' st' d' fc' [D XP] HY.
    split; [| exact XP].
    unfold GzCallP.gz_dpost in D |- *.
    destruct D as (MI & STK & AUX & RH & LR & RP & SC & ER & SCH & LV).
    refine (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SC (conj ER (conj SCH _))))))))).
    - intros a Ha HC HX. apply (RP a Ha HC).
      intros [[H1|H1]|H1].
      + exact (HX (or_introl H1)).
      + destruct (HY a H1) as [H2|[H2 _]]; [exact (HX (or_introl H2))| exact (H2 HC)].
      + exact (HX (or_intror H1)).
    - intros k Hk. destruct (LV k Hk) as [HL|HA]; [left; exact HL| right].
      intros a Ha. destruct (HA a Ha) as [H1|H1]; [exact H1|].
      destruct (HY a H1) as [H2|[_ H2]]; [exact H2|].
      exfalso. apply H2. exists k. split; [exact Hk| exact Ha].
  Qed.

  Lemma zcpre_mem : forall D T m st d LB LBL ra sp tp fc lo B,
    ZCPREU D T m st d LB LBL ra sp tp fc lo B ->
    mem_inv GzCallConcU.gzc_psegsU m /\ stk GzCallConcU.gzc_psegsU m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - D.
  Proof using.
    intros D T m st d LB LBL ra sp tp fc lo B [DP _].
    unfold GzCallP.gz_dpre in DP. destruct DP as (_ & _ & _ & _ & _ & SY & _).
    unfold TrampSysStmt.sys_pre in SY. destruct SY as (_ & ST & LO & MI & _). auto.
  Qed.

  Lemma cpost_refl : forall D T m st d LB LBL ra sp tp fc lo B X,
    ZCPREU D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    ZCPOSTCU sp tp LB LBL X lo m st d m LBL fc B.
  Proof using.
    intros D T m st d LB LBL ra sp tp fc lo B X HC HD.
    destruct (zcpre_mem D T m st d LB LBL ra sp tp fc lo B HC) as (MI & ST & LO).
    eapply (GzDpostSeqP.gz_call_post_frame GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
              GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
              GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
              GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_stkU
              GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
              D T m st d LB LBL ra sp tp fc lo B (bv_unsigned sp) m X HC).
    - lia.
    - apply munch_refl.
    - apply wmono_refl.
    - exact MI.
    - exact ST.
  Qed.

  Lemma cpost_stores : forall D T m st d LB LBL ra sp tp fc lo B X m1 st1 d1 LBL1 fc1 m2,
    ZCPREU D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    ZCPOSTCU sp tp LB LBL X lo m st1 d1 m1 LBL1 fc1 B ->
    (forall x : word, ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL1) (bv_unsigned x)) -> m2 x = m1 x) ->
    Frame.wmono GzCallConcU.gzc_psegsU m1 m2 -> mem_inv GzCallConcU.gzc_psegsU m2 ->
    ZCPOSTCU sp tp LB LBL X lo m st1 d1 m2 LBL1 fc1 B.
  Proof using.
    intros D T m st d LB LBL ra sp tp fc lo B X m1 st1 d1 LBL1 fc1 m2 HC HD HP HA WM MI.
    pose proof HP as HP0. destruct HP0 as [DP _]. unfold GzCallP.gz_dpost in DP.
    destruct DP as (_ & ST1 & _).
    eapply (GzDpostSeqP.gz_call_post_seq_w GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
              GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
              GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
              GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
              GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
              GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
              D T m st d LB LBL ra sp sp tp fc fc1 lo B m m1 m2 X X st1 d1 LBL1 HC).
    - lia.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact HP.
    - intros x _ HX. exact (HA x HX).
    - exact WM.
    - exact MI.
    - apply (stk_empty GzCallConcU.gzc_psegsU m2 (bv_unsigned sp)).
      pose proof (bv_unsigned_in_range 64 sp) as R. change (bv_modulus 64) with (2 ^ 64) in R. lia.
    - intros a Ha. exact Ha.
  Qed.

  Lemma tls_off : forall (st : PState) (LB : list block) (m : mem) (X : Z -> Prop) (tp : word),
    RHEAPP st LB m -> tp = Z_to_bv 64 GzCallConcU.gzc_RATPU ->
    (forall a, X a -> GzCallP.gz_in_blks LB a) ->
    forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i).
  Proof using.
    intros st LB m X tp RH -> HX.
    exact (GzDpostSeqP.gz_tls_off_X _ _ GzRpresLawsU.gz_rheap_tls_U st LB m X RH HX).
  Qed.

  Lemma zpre_next : forall (D T D2 T2 : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra ra2 sp tp : word)
      (fc : bv 32) (lo B : Z) (X : Z -> Prop) (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32),
    ZCPREU D T m st d LB LBL ra sp tp fc lo B ->
    ZCPOSTCU sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall a, X a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2^31 ->
    ZCPREU D2 T2 m' st' d' LB LBL' ra2 sp tp fc' lo B.
  Proof using.
    intros D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc' PRE POST HX HD Hra Es Ec Ea Et.
    pose proof PRE as [DP XP]. destruct DP as (RH & _). destruct XP as (Etp & _).
    exact (GzDpostSeqP.gz_call_pre_next PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
             GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
             GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
             GzCallConcU.gzc_prelro_rpresU GzCallConcU.gzc_rpres_clientU GzCallConcU.gzc_tls_clientU
             D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc' PRE POST HX
             (tls_off st (LB ++ LBL) m X tp RH Etp HX) HD Hra Es Ec Ea Et).
  Qed.

  Lemma zpre_push : forall (Dz Tz D T : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp tp : word) (fc : bv 32) (lo B : Z),
    ZCPREU Dz Tz m st d LB LBL ra sp tp fc lo B ->
    0 <= D -> D + 48 <= Dz -> 0 <= Tz -> DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m1 -> Frame.wmono PS m m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp - 48) ->
    ZCPREU D T m1 st d LB LBL ra' (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B.
  Proof using.
    intros Dz Tz D T m m1 st d LB LBL ra ra' sp tp fc lo B PRE HD0 HD HTz HT Hra MU WM MI ST.
    destruct (zcpre_mem Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as (_ & _ & Hlo).
    pose proof (GzDpostSeqP.gz_call_pre_push PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
                  GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                  GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rauxv_frameU
                  GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU GzCallConcU.gzc_prelro_frameU
                  GzRpresLawsU.gz_tls_belowU
                  Dz Tz D 0 m m1 st d LB LBL ra ra' sp tp fc (bv_unsigned sp - 48) lo B PRE HD0 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 48)) with 48 by lia; reflexivity)
                  ltac:(lia) Hra MU WM MI ST) as P1.
    apply (zpre_next D 0 D T m1 st d LB LBL ra' ra' _ tp fc lo B (fun _ => False) st d m1 LBL fc P1
             (cpost_refl D 0 m1 st d LB LBL ra' _ tp fc lo B (fun _ => False) P1 HD0)
             (fun a H => False_ind _ H) (Z.le_refl D) Hra eq_refl eq_refl (Z.le_refl _) HT).
  Qed.

  Lemma zpre_stores : forall (D T D2 T2 : Z) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z) (W : Z -> Prop),
    ZCPREU D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    (forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) -> Frame.wmono PS m m' -> mem_inv PS m' ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d + T2 < 2^31 ->
    ZCPREU D2 T2 m' st d LB LBL ra2 sp tp fc lo B.
  Proof using.
    intros D T D2 T2 m m' st d LB LBL ra ra2 sp tp fc lo B W PRE HD0 HW HA WM MI HD Hra HT.
    pose proof (cpost_stores D T m st d LB LBL ra sp tp fc lo B W m st d LBL fc m' PRE HD0
                  (cpost_refl D T m st d LB LBL ra sp tp fc lo B W PRE HD0)
                  ltac:(intros x Hx; apply HA; intros Hw; exact (Hx (conj Hw (HW _ Hw)))) WM MI) as POST.
    exact (zpre_next D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B W st d m' LBL fc PRE POST HW HD Hra eq_refl eq_refl
             (Z.le_refl _) HT).
  Qed.

  Lemma zpost_wf : forall (D T : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp spk tp : word)
      (fc fc' : bv 32) (lo B : Z) (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PState) (d' : DS) (LBL' : list block),
    ZCPREU D T m st d LB LBL ra sp tp fc lo B ->
    bv_unsigned sp - D <= bv_unsigned spk <= bv_unsigned sp ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned sp) -> ~ X (bv_unsigned x) -> m1 x = m x) ->
    Frame.wmono PS m m1 ->
    ZCPOSTCU spk tp LB LBL Xk lo m1 st' d' m2 LBL' fc' B ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned sp) ->
       ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL') (bv_unsigned x)) -> m' x = m2 x) ->
    Frame.wmono PS m2 m' -> mem_inv PS m' -> stk PS m' (bv_unsigned spk) (bv_unsigned sp) ->
    (forall a, Xk a -> X a \/ bv_unsigned spk <= a < bv_unsigned sp) ->
    ZCPOSTCU sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof using.
    intros D T m st d LB LBL ra sp spk tp fc fc' lo B m1 m2 m' Xk X st' d' LBL' PRE HS HA1 WM1 POST HA2 WM2 MI ST HX.
    exact (GzDpostSeqP.gz_call_post_seq_wf PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
             GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
             GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
             GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
             GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
             GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
             GzRpresLawsU.gz_rpres_shiftU
             D T m st d LB LBL ra sp spk tp fc fc' lo B m1 m2 m' Xk X st' d' LBL'
             PRE HS HA1 WM1 POST HA2 WM2 MI ST HX).
  Qed.
  Variables (Dz Tz : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : word) (j : list byte) (m1 : mem) (b0 : Z) (W : Z -> Prop).
  Hypothesis PRE0 : ZCPREU Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDz : 96 <= Dz.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.

  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -96)).
   
  Variable ra1 : word.
  Hypothesis PRE1 : ZCPREU (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.

   
  Lemma pre0_facts : ATOP <= lo /\ lo <= bv_unsigned sp - Dz /\ tp = Z_to_bv 64 GzCallConcU.gzc_RATPU
                     /\ bv_unsigned sp <= 2^47.
  Proof using PRE0.
    destruct (zcpre_mem Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (_ & _ & Hlo).
    pose proof PRE0 as [DP XP].
    destruct DP as (_ & _ & _ & _ & HSPB & _ & _ & _ & HAT & _). destruct XP as (Etp & _ & _ & _ & HB47 & _).
    split; [exact HAT|]. split; [exact Hlo|]. split; [exact Etp| lia].
  Qed.

  Lemma spk_val : bv_unsigned spk = bv_unsigned sp + -96.
  Proof using PRE0 HDz.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof (@ATOP_lo rc) as AL.
    apply unsigned_lit. lia.
  Qed.

  Lemma heap_below : forall st (LBx : list block) m a, RHEAPP st LBx m -> GzCallP.gz_in_blks LBx a ->
    a < bv_unsigned spk.
  Proof using PRE0 HDz.
    intros st LBx m a RH (k & Hk & Ha).
    destruct (GzCallConcU.gzc_rheap_belowU st LBx m k RH Hk) as (_ & _ & H2).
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
      /\ gzrest PS DEFC INFC m L p g pa ma ia oa
      /\ (gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
      /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
      /\ gz_apart L g p.

  Lemma repc_gzrep : forall m L g no ao, repc m L g no ao -> gzrep PS DEFC INFC m L p g.
  Proof using.
    intros m L g no ao (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & H).
    exists pa, ma, ia, oa, nx, st', jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2. exact H.
  Qed.

   
  Lemma repc_cursor : forall m L g no ao, repc m L g no ao -> gz_has_def g = false ->
    rw_cells PS m (p + 160) [C8 (Z_to_bv 64 no)] /\ rw_cells PS m (p + 168) [C4 (Z_to_bv 64 ao)].
  Proof using.
    intros m L g no ao (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & _ & Hc & _) HD.
    rewrite (gz_cells_cursor_split g pa ma ia oa nx st' jk hw ef rs fn ni no ao no ao q1 q2 q3 q4) in Hc.
    apply rw_cells_split_g in Hc as (_ & HMS). apply rw_cells_split_g in HMS as (HM & _).
    rewrite gz_cells_lo29_size in HM. unfold pick, c8, c4 in HM. rewrite HD in HM.
    change (rw_cells PS m (p + Z.of_nat 160) ([Cells.C8 (Z_to_bv 64 no)] ++ [Cells.C4 (Z_to_bv 64 ao)])) in HM.
    apply rw_cells_split_g in HM as (H1 & H2).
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
       bv_unsigned ra' mod 2 = 0 -> ZCPREU D T m st d LB LBL ra' spk tp fc lo B)
    /\ ZCPOSTCU spk tp LB LBL0 Xc lo m1 st d m LBL fc B
    /\ (forall k, In k LBL0 -> In k LBL \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> Xe a))
    /\ GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d0 d LBL0 LBL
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
                                         /\ ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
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
  Proof using.
    intros m st d LBL fc g had acc (_ & CP & _). destruct CP as [DP _]. destruct DP as (MI & _). exact MI.
  Qed.

  Lemma inv_heap : forall m st d LBL fc g had acc, INVC m st d LBL fc g had acc ->
    RHEAPP st (LB ++ LBL) m.
  Proof using.
    intros m st d LBL fc g had acc (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & RH & _). exact RH.
  Qed.

   
  Lemma inv_state_listed : forall m st d LBL fc g had acc, INVC m st d LBL fc g had acc ->
    exists k, In k (LB ++ LBL) /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k.
  Proof using.
    intros m st d LBL fc g had acc INV.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & REP & _).
    destruct REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & BI & _).
    destruct BI as (k & Ek & Eka & Hks).
    exists k. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek)| lia].
  Qed.

  Lemma inv_freed_listed : forall (d : DS) (LBL : list block) g (b : N) (k : block),
    gz_msg_freed g = Some b -> Lof d LBL b = Some k -> In k (LB ++ LBL).
  Proof using. intros d LBL g b k _ Ek. apply in_or_app; right. exact (LibBlkMap.bmap_In _ _ _ _ Ek). Qed.

  Lemma HX_tab_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    List.NoDup (gz_blks g) /\ incl (gz_blks g) (map fst (DState.d_blocks d))
    /\ List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
    /\ 0 <= DState.d_alloc_n d.
  Proof using PRE0.
    intros had acc g m st d LBL fc INV.
    destruct INV as (_ & CP & _ & _ & _ & _ & _ & AN & _ & HEAP & _).
    destruct CP as (_ & _ & ND & LT & _).
    destruct HEAP as (NDb & HIN & _).
    pose proof PRE0 as [_ XP]. destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & A0 & _).
    split; [apply NoDup_ListNoDup; exact NDb|]. split; [|split; [exact ND| split; [exact LT| lia]]].
    intros b Hb. destruct (HIN b Hb) as (k & Lk & _). exact (bmap_ids _ _ _ _ Lk).
  Qed.


  Lemma ids0 : List.NoDup (map fst (DState.d_blocks d0)) /\
               Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d0) (DState.d_blocks d0)
               /\ LibBlkMap.lbl_rel (DState.d_blocks d0) LBL0.
  Proof using PRE0.
    pose proof PRE0 as [DP XP]. destruct DP as (_ & LR & ND & _).
    destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ID). destruct ID as [LT _]. auto.
  Qed.

  Lemma inv_lr : forall m st d LBL fc g had acc, INVC m st d LBL fc g had acc ->
    LibBlkMap.lbl_rel (DState.d_blocks d) LBL.
  Proof using.
    intros m st d LBL fc g had acc (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & _ & LR & _). exact LR.
  Qed.

  Lemma inv_ids : forall m st d LBL fc g had acc, INVC m st d LBL fc g had acc ->
    List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Proof using. intros m st d LBL fc g had acc (_ & CP & _). destruct CP as (_ & _ & ND & LT & _). auto. Qed.

  Lemma fp_listed : forall (d : DS) (LBL : list block) g a, (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks LBL a.
  Proof using.
    intros d LBL g a HS [Hp|(b & k & _ & _ & Ek & Ha)]; [exact (HS a Hp)|].
    exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Ha].
  Qed.

  Lemma xsys_below : forall a, GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a -> a < ATOP.
  Proof using PRE0.
    intros a H. destruct pre0_facts as (_ & _ & Etp & _).
    destruct H as [H|[H|H]].
    - apply (GzCallConcU.gzc_tsys_belowU a). left. exact H.
    - apply (GzCallConcU.gzc_tsys_belowU a). right. rewrite <- Etp. exact H.
    - exact (proj2 (GzCallConcU.gzc_sched_belowU a H)).
  Qed.

   
  Lemma frame_kept2 : forall (LBx : list block) (X : Z -> Prop) (m m' : mem),
    GzCallConcU.gzc_rpresU LBx (bv_unsigned spk) (fun a => X a \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
      m m' ->
    (forall a, X a -> a < bv_unsigned spk \/ bv_unsigned sp <= a) ->
    rw_cells PS m (bv_unsigned sp + -96) frc -> rw_cells PS m' (bv_unsigned sp + -96) frc.
  Proof using PRE0 HDz.
    intros LBx X m m' RP HX FR.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof spk_val as Ek.
    pose proof (@ATOP_lo rc) as AL.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rpres_except_rw_cells
              (fun a => a < bv_unsigned spk \/ bv_unsigned sp <= a) m m' _ _ _ FR _).
    - intros a Ha Hn.
      exact (RP a Ha ltac:(left; lia)
               ltac:(intros [Hx|Hx]; [destruct (HX a Hx); lia| pose proof (xsys_below a Hx); lia])).
    - intros a Ha. change (Z.of_nat (cells_size frc)) with 96 in Ha. lia.
  Qed.


  Lemma cpost_widen : forall (spx tpx : word) LBL (X Y : Z -> Prop) (m : mem) st' d' (m' : mem) LBL' fc',
    ZCPOSTCU spx tpx LB LBL X lo m st' d' m' LBL' fc' B -> (forall a, X a -> Y a) ->
    ZCPOSTCU spx tpx LB LBL Y lo m st' d' m' LBL' fc' B.
  Proof using.
    intros spx tpx LBL X Y m st' d' m' LBL' fc' H HXY.
    destruct H as [DP [XP [ND IDS]]].
    destruct DP as (MI & STK & AUX & RH & LR & RP & SC & ER & SR & LV).
    refine (conj (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SC (conj ER (conj SR _)))))))))
              (conj XP (conj ND IDS))).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_weaken _ _ _ _ _ _ m m' RP (Z.le_refl _) (fun b Hb => Hb)
               (fun a Ha => match Ha with or_introl Hx => or_introl (HXY a Hx) | or_intror Hs => or_intror Hs end)).
    - intros k Hk. destruct (LV k Hk) as [Hk'|HX]; [left; exact Hk'| right; intros a Ha; exact (HXY a (HX a Ha))].
  Qed.

   
  Lemma cells_kept : forall (LBx : list block) (X : Z -> Prop) (m m' : mem) A cs,
    GzCallConcU.gzc_rpresU LBx (bv_unsigned spk) X m m' -> rw_cells PS m A cs ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> RCLP LBx (bv_unsigned spk) a /\ ~ X a) ->
    rw_cells PS m' A cs.
  Proof using.
    intros LBx X m m' A cs RP RW H.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rpres_except_rw_cells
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
  Proof using PRE0 HDz.
    intros st m d LBL st3 m3 d3 LBL3 X a b2 k2 RH LR ND RH3 LR3 ND3 LV BK CL NX L2 R2 K.
    assert (K2in : In k2 LBL3) by exact (LibBlkMap.bmap_In _ _ _ _ L2).
    assert (K2in' : In k2 (LB ++ LBL3)) by (apply in_or_app; right; exact K2in).
    assert (IB2 : GzCallP.gz_in_blks (LB ++ LBL3) a) by (exists k2; split; [exact K2in'| exact R2]).
    pose proof (heap_below st3 (LB ++ LBL3) m3 a RH3 IB2) as Hlt.
    pose proof (GzBmapLawsInstP.rheap_nodup_U st3 (LB ++ LBL3) m3 RH3) as NDA.
    assert (NDL3 : List.NoDup (map blk_id LBL3))
      by (pose proof NDA as N'; rewrite map_app in N'; exact (NoDup_app_remove_l _ _ N')).
    destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL) a) as [(k & Hk & Ra)|NIB].
    2:{ exact (GzRpresFreshU.gz_rclient_freshU st3 (LB ++ LBL) (LB ++ LBL3) m3 (bv_unsigned spk) a RH3 IB2 NIB Hlt CL). }
    assert (Kin : In k (LB ++ LBL3)).
    { apply in_app_or in Hk. destruct Hk as [Hk|Hk]; [apply in_or_app; left; exact Hk|].
      destruct (LV k Hk) as [H|H]; [apply in_or_app; right; exact H| exfalso; exact (NX (H a Ra))]. }
    assert (NNE : ~ blk_id k <> blk_id k2).
    { intros NE. destruct (GzCallConcU.gzc_rheap_disjU st3 (LB ++ LBL3) m3 k k2 RH3 Kin K2in' NE); lia. }
    apply NNE. intros Eid.
    pose proof (GzFpResultInstP.nodup_map_eq blk_id (LB ++ LBL3) k k2 NDA Kin K2in' Eid) as ->.
    apply in_app_or in Hk. destruct Hk as [Hk|Hk].
    - exact (GzFpResultInstP.nodup_map_app_neq blk_id LB LBL3 k2 k2 NDA Hk K2in eq_refl).
    - destruct (GzFpResultInstP.bmap_named _ _ _ LR ND Hk) as (x & Lx).
      pose proof (bmap_lookup _ _ _ _ LR Lx) as Ex.
      destruct (BK x _ Ex) as [Ex3|HX]; [| exact (NX (HX k2 Hk eq_refl a R2))].
      assert (Lx3 : Lof d3 LBL3 x = Some k2).
      { apply (GzCallConcU.gzc_bmap_keepU (DState.d_blocks d) LBL (DState.d_blocks d3) LBL3 x k2 LR LR3 NDL3 Lx);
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
  Proof using.
    intros LBL LBL' A n H K. destruct H as [H|[H|(k & Hk & H1 & H2)]]; [left; exact H| right; left; exact H|].
    right; right. apply in_app_or in Hk. destruct Hk as [Hk|Hk].
    - exists k. split; [apply in_or_app; left; exact Hk| split; assumption].
    - exact (K k Hk H1 H2).
  Qed.

   

  Lemma zpre_next_w : forall (D T D2 T2 : Z) (m : mem) (st : PState) (d : DS) (LBx LBLx : list block)
      (rax ra2 spx tpx : word) (fc : bv 32) (lox Bx : Z) (X : Z -> Prop) (st' : PState) (d' : DS) (m' : mem)
      (LBL' : list block) (fc' : bv 32),
    ZCPREU D T m st d LBx LBLx rax spx tpx fc lox Bx ->
    ZCPOSTCU spx tpx LBx LBLx X lox m st' d' m' LBL' fc' Bx ->
    GzCallConcU.gzc_prelro0U m' ->
    (forall i, 0 <= i < 8 -> ~ X (bv_unsigned tpx - 48 + i)) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2^31 ->
    ZCPREU D2 T2 m' st' d' LBx LBL' ra2 spx tpx fc' lox Bx.
  Proof using.
    intros D T D2 T2 m st d LBx LBLx rax ra2 spx tpx fc lox Bx X st' d' m' LBL' fc' PRE POST HPRE' HXT HD2 Hra2 HS32'
      HCFG' HAN HANT2.
    unfold ZCPREU, ZCPOSTCU, GzCallP.gz_call_pre, GzCallP.gz_call_post, GzCallP.gz_dpre, GzCallP.gz_xpre,
      GzCallP.gz_dpost, GzCallP.gz_xpost in PRE, POST |- *.
    destruct PRE as [(HRH & HLR & HND & HRA & HSPB & HSYS & HERR & HSCH & HATOP & HBRK)
                     (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)].
    destruct POST as ((HMI' & HSTK' & HRA' & HRH' & HLR' & HRP & HSC' & HERR' & HSCH' & HKEEP) & (HFRM' & HBRK') & HND'
                      & HIDS').
    subst tpx.
    unfold TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct HSYS as (HSC & HSTK & HLO & HMI & HWIN & HTP164).
    destruct HERR as (HEC & HEW1 & HEW2).
    assert (HLOC' : GzCallP.gz_locale_ok PS m' (Z_to_bv 64 GzCallConcU.gzc_RATPU)).
    { destruct HLOC as (H48 & L & c & HL & Hc & Hrom).
      split; [exact H48|].
      pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 GzCallConcU.gzc_RATPU)) as Htp.
      change (bv_modulus 64) with (2 ^ 64) in Htp.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_at_bound _ _ _ _ Hc) as [HcA HcB].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize]
        in HcB.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom PS m' (bv_unsigned L + 40) ltac:(lia) ltac:(lia) Hrom) as [c' Hc'].
      exists L, c'. split; [|split; [exact Hc'|exact Hrom]].
      apply (GzDpostSeqP.gzpn_ro_cells_agree PS m m' _ _ HL).
      intros i Hi. cbn in Hi.
      destruct (GzCallConcU.gzc_tls_clientU (LBx ++ LBLx) (bv_unsigned spx) (Z.of_nat i) ltac:(lia)) as [Hcl Hxs].
      refine (proj1 (GzCallConcU.gzc_rpres_clientU (LBx ++ LBLx) (bv_unsigned spx) _ m m' _ HRP _ Hcl _)); [lia|].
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

   
   
  Lemma cell_nth : forall m A cs n, rw_cells PS m A cs ->
    rw_cells PS m (A + Z.of_nat (cells_size (firstn n cs))) (firstn 1 (skipn n cs)).
  Proof using.
    intros m A cs n H. rewrite <- (firstn_skipn n cs) in H.
    destruct (rw_cells_split_g m A _ _ H) as [_ H2].
    rewrite <- (firstn_skipn 1 (skipn n cs)) in H2.
    destruct (rw_cells_split_g m _ _ _ H2) as [H3 _]. exact H3.
  Qed.

   
  Lemma inv_cells : forall m st d LBL fc g had acc, INVC m st d LBL fc g had acc ->
    exists (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte),
      rw_cells PS m p (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                         (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2)
      /\ GzReadM.gz_rhinv g /\ gz_ranges g.
  Proof using.
    intros m st d LBL fc g had acc INV.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & REP & _ & _ & _ & _ & _ & _ & RH & _).
    destruct REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 &
                     _ & Hc & _ & _ & _ & _ & RG & _).
    exists pa, ma, ia, oa, nx, st', jk, hw, ef, rs, fn, ni, pad1, pad2, zr1, zr2.
    split; [exact Hc| split; [exact RH| exact RG]].
  Qed.

  Lemma HX_junk_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    rw_cells PS m (p + 68) [C4 (wz (gz_junk g))] /\ -2^31 <= gz_junk g < 2^31 /\ mem_inv PS m.
  Proof using.
    intros had acc g m st d LBL fc INV.
    pose proof (inv_mi m st d LBL fc g had acc INV) as MI.
    pose proof INV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & JR & _).
    destruct (inv_cells m st d LBL fc g had acc INV)
      as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & Hc & RH & _).
    pose proof (cell_nth m p _ 12 Hc) as H. cbn [firstn skipn gz_cells cells_size csize] in H.
    unfold c4, pick in H. rewrite (rhinv_rd g RH) in H.
    split; [exact H| split; [exact JR| exact MI]].
  Qed.

  Lemma HX_ag_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    rw_cells PS m (p + 76) [C4 (wz (gz_again g))] /\ -2^31 <= gz_again g < 2^31.
  Proof using.
    intros had acc g m st d LBL fc INV.
    destruct (inv_cells m st d LBL fc g had acc INV)
      as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & Hc & _ & RG).
    pose proof (cell_nth m p _ 14 Hc) as H. cbn [firstn skipn gz_cells cells_size csize] in H. unfold c4 in H.
    split; [exact H|].
    destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & AG & _). exact AG.
  Qed.

  Lemma HX_errc_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    rw_cells PS m (p + 120) [C4 (wz (gz_err g))] /\ -2^31 <= gz_err g < 2^31.
  Proof using.
    intros had acc g m st d LBL fc INV.
    destruct (inv_cells m st d LBL fc g had acc INV)
      as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & Hc & _ & RG).
    pose proof (cell_nth m p _ 23 Hc) as H. cbn [firstn skipn gz_cells cells_size csize] in H. unfold c4 in H.
    split; [exact H|].
    destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER & _). exact ER.
  Qed.

  Lemma HX_ain_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    rw_cells PS m (p + 144) [C4 (wz (gz_avail_in g))] /\ 0 <= gz_avail_in g < 2^31.
  Proof using.
    intros had acc g m st d LBL fc INV.
    destruct (inv_cells m st d LBL fc g had acc INV)
      as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & Hc & RH & _).
    pose proof (cell_nth m p _ 27 Hc) as H. cbn [firstn skipn gz_cells cells_size csize] in H. unfold c4 in H.
    split; [exact H|].
    destruct RH as (_ & _ & _ & _ & _ & AV & _ & _ & _ & _ & _ & _ & _ & _ & SZ & _). lia.
  Qed.

  Lemma HX_aout_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc -> rw_cells PS m (p + 168) [C4 (wz (had - Z.of_nat (length acc)))].
  Proof using.
    intros had acc g m st d LBL fc INV.
    destruct (inv_cells m st d LBL fc g had acc INV)
      as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & Hc & RH & _).
    pose proof (cell_nth m p _ 30 Hc) as H. cbn [firstn skipn gz_cells cells_size csize] in H.
    unfold c4, pick in H. rewrite (rhinv_hasdef g RH) in H. exact H.
  Qed.

   
  Variable GZERROR_STACK_S : Z.
  Hypothesis HDE : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= Dz.

  

  Lemma HX_err_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc -> DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    ZCPREU GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL (wz GzDecompWalkU.GD_140) spk tp fc lo B
    /\ (exists cs, rw_cells PS m (bv_unsigned spk) cs /\ Z.of_nat (cells_size cs) = 96)
    /\ (forall a, bv_unsigned spk <= a < bv_unsigned spk + 96 ->
          ~ GzOpenS.gz_error_x (Lof d LBL) p g a
          /\ ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
    /\ GzPathS.gz_path_ok g
    /\ gzrep PS DEFC INFC m (Lof d LBL) p g
    /\ gz_in_heap (Lof d LBL) g (LB ++ LBL)
    /\ GzReadRun.gz_msgok g
    /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)).
  Proof using PRE0 HDz HDE.
    intros had acc g m st d LBL fc INV HT.
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH0.
    destruct INV as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RH & JR & WQ & UI & MO
                     & RW & SW & _).
    pose proof spk_val as SPK. destruct pre0_facts as (HAT & Hlo & Etp & HSP).
    split.
    { apply P1; [lia | lia | unfold GzOpenS.GZERROR_TICKS; lia | exact HT |].
      unfold GzDecompWalkU.GD_140. rewrite unsigned_lit by lia. reflexivity. }
    split.
    { exists frc. split; [rewrite SPK; exact FR | reflexivity]. }
    split.
    { intros a Ha. split.
      - intros HX. pose proof HEAP as (NDg & _ & _).
        pose proof (err_x_fp _ _ _ _ (proj1 (NoDup_ListNoDup _) NDg) HX) as HF.
        pose proof (fp_listed d LBL g a SB HF) as HB.
        pose proof (heap_below st (LB ++ LBL) m a RH0 (in_blks_app_l LB LBL a HB)) as HL. lia.
      - intros HXs. pose proof (xsys_below a HXs) as HB. lia. }
    split; [exact (GzReadM.gz_rhinv_path g RH)|].
    split; [exact (repc_gzrep _ _ _ _ _ REP)|].
    split; [exact (heap_widen _ g LB LBL HEAP)|].
    split; [exact MO| exact SW].
  Qed.

   
  Lemma frame_store : forall (m m' : mem) (Wn : Z -> Prop), Frame.wmono PS m m' ->
    (forall x : word, ~ Wn (bv_unsigned x) -> m' x = m x) -> (forall a, Wn a -> a < bv_unsigned spk) ->
    rw_cells PS m (bv_unsigned sp + -96) frc -> rw_cells PS m' (bv_unsigned sp + -96) frc.
  Proof using PRE0 HDz.
    intros m m' Wn WM Hout HW FR.
    apply (GzStateP.rw_cells_agree PS m m' _ _ FR WM).
    intros a Ha. change (Z.of_nat (cells_size frc)) with 96 in Ha.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof spk_val as Ek. pose proof (@ATOP_lo rc) as AL.
    apply Hout. rewrite (wa_val a ltac:(lia)). intros Hw. pose proof (HW a Hw). lia.
  Qed.

  

  Lemma HX_junk0_c : forall (had : Z) (acc : list Z) (g : gzst) (m m' : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    munch [(p + 68, p + 72)] m m' -> wmono PS m m' -> mem_inv PS m' ->
    rw_cells PS m' (p + 68) [C4 (wz 0)] ->
    INVC m' st d LBL fc (gz_set_junk 0 g) had acc.
  Proof using PRE0 HDz HPB PRE1.
    intros had acc g m m' st d LBL fc INV MU WM MI' HJ0.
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
      - rewrite gz_cells_junk_split in Hc |- *.
        apply rw_cells_split_g in Hc as (HP & HJS).
        apply rw_cells_split_g in HJS as (_ & HS).
        apply rw_cells_app_g; [|apply rw_cells_app_g].
        + apply (GzStateP.rw_cells_agree PS m m' p _ HP WM).
          intros a Ha. rewrite gz_cells_lo_size in Ha. apply Hout. rewrite wa_val by lia. lia.
        + rewrite gz_cells_lo_size. unfold pick, c4. rewrite RD'. exact HJ0.
        + rewrite gz_cells_lo_size in HS |- *. cbn [cells_size csize c4] in HS |- *.
          apply (GzStateP.rw_cells_agree PS m m' _ _ HS WM).
          intros a Ha. rewrite gz_cells_hi_size in Ha. apply Hout. rewrite wa_val by lia. lia.
      - split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
        split; [exact (ranges_junk0 g RG)|].
        split; [|split; [exact BF| split; [exact MD| exact AP]]].
        refine (GzStateRebuildP.gzrest_munch_fp PS DEFC INFC m m' (Lof d LBL) p g pa' ma' ia' oa'
                  GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok RST AP WM _).
        intros a Ha Hw. unfold GzStateP.gz_state_w in Hw.
        assert (AR : 0 <= a < 2^64).
        { destruct Ha as [Ha|(b & k & Hb & Lb & Ra)]; [lia|].
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RHP
                      (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lb)))) as (K1 & _ & K3 & K4 & _).
          lia. }
        apply Hout. rewrite wa_val by exact AR. lia. }
    refine (conj _ (conj _ (conj BK (conj LK (conj _ (conj _ (conj SB (conj AN (conj REP' (conj HEAP (conj _
              (conj OAP (conj LA (conj B0 (conj B0H (conj RH (conj _ (conj WQ (conj UI (conj MO (conj RW (conj SW ABD)))))))))))))))))))))).
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (zpre_stores (Dz - 96) T D T m m' st d LB LBL ra' ra' spk tp fc lo B (fun a => p <= a < p + 248)
               (P1 (Dz - 96) T ra' ltac:(lia) ltac:(lia) HT0 HT Hra) ltac:(lia)
               (fun a Ha => in_blks_app_l LB LBL a (SB a Ha)) Hout' WM MI' ltac:(lia) Hra HT).
    - apply (cpost_stores (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc m st d LBL fc m' PRE1 ltac:(lia)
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

   
  Lemma rw_cells_cut7 : forall (m : mem) A l1 c1 l2 c2 l3 c3 l4 o2 o4 o6,
    rw_cells PS m A (l1 ++ [c1] ++ l2 ++ [c2] ++ l3 ++ [c3] ++ l4) ->
    o2 = Z.of_nat (cells_size l1 + csize c1) -> o4 = o2 + Z.of_nat (cells_size l2 + csize c2) ->
    o6 = o4 + Z.of_nat (cells_size l3 + csize c3) ->
    rw_cells PS m A l1 /\ rw_cells PS m (A + o2) l2 /\ rw_cells PS m (A + o4) l3 /\ rw_cells PS m (A + o6) l4.
  Proof using.
    intros m A l1 c1 l2 c2 l3 c3 l4 o2 o4 o6 H E2 E4 E6.
    apply rw_cells_split_g in H as (H1 & R1).
    apply rw_cells_split_g in R1 as (_ & R2).
    apply rw_cells_split_g in R2 as (H2 & R3).
    apply rw_cells_split_g in R3 as (_ & R4).
    apply rw_cells_split_g in R4 as (H3 & R5).
    apply rw_cells_split_g in R5 as (_ & H4).
    cbn [cells_size] in H2, H3, H4.
    split; [exact H1|].
    split; [match type of H2 with rw_cells _ _ ?X _ => replace (A + o2) with X by lia end; exact H2|].
    split; [match type of H3 with rw_cells _ _ ?X _ => replace (A + o4) with X by lia end; exact H3|].
    match type of H4 with rw_cells _ _ ?X _ => replace (A + o6) with X by lia end; exact H4.
  Qed.

  Lemma rw_cells_join7 : forall (m : mem) A l1 c1 l2 c2 l3 c3 l4 o1 o2 o3 o4 o5 o6,
    rw_cells PS m A l1 -> rw_cells PS m (A + o1) [c1] -> rw_cells PS m (A + o2) l2 -> rw_cells PS m (A + o3) [c2] ->
    rw_cells PS m (A + o4) l3 -> rw_cells PS m (A + o5) [c3] -> rw_cells PS m (A + o6) l4 ->
    o1 = Z.of_nat (cells_size l1) -> o2 = o1 + Z.of_nat (csize c1) -> o3 = o2 + Z.of_nat (cells_size l2) ->
    o4 = o3 + Z.of_nat (csize c2) -> o5 = o4 + Z.of_nat (cells_size l3) -> o6 = o5 + Z.of_nat (csize c3) ->
    rw_cells PS m A (l1 ++ [c1] ++ l2 ++ [c2] ++ l3 ++ [c3] ++ l4).
  Proof using.
    intros m A l1 c1 l2 c2 l3 c3 l4 o1 o2 o3 o4 o5 o6 H1 H2 H3 H4 H5 H6 H7 E1 E2 E3 E4 E5 E6.
    apply rw_cells_app_g; [exact H1|].
    replace (A + Z.of_nat (cells_size l1)) with (A + o1) by lia.
    apply rw_cells_app_g; [exact H2|].
    replace (A + o1 + Z.of_nat (cells_size [c1])) with (A + o2) by (cbn [cells_size]; lia).
    apply rw_cells_app_g; [exact H3|].
    replace (A + o2 + Z.of_nat (cells_size l2)) with (A + o3) by lia.
    apply rw_cells_app_g; [exact H4|].
    replace (A + o3 + Z.of_nat (cells_size [c2])) with (A + o4) by (cbn [cells_size]; lia).
    apply rw_cells_app_g; [exact H5|].
    replace (A + o4 + Z.of_nat (cells_size l3)) with (A + o5) by lia.
    apply rw_cells_app_g; [exact H6|].
    replace (A + o5 + Z.of_nat (cells_size [c3])) with (A + o6) by (cbn [cells_size]; lia).
    exact H7.
  Qed.

  

  Lemma cells_junkw : forall (m m' : mem) A g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    gz_rd g = true ->
    rw_cells PS m A (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    Frame.wmono PS m m' ->
    (forall x : word, ~ (A + 72 <= bv_unsigned x < A + 76) -> ~ (A + 88 <= bv_unsigned x < A + 92) ->
       ~ (A + 144 <= bv_unsigned x < A + 148) -> m' x = m x) ->
    rw_cells PS m' (A + 72) [C4 (wz 0)] -> rw_cells PS m' (A + 88) [C4 (wz 1)] -> rw_cells PS m' (A + 144) [C4 (wz 0)] ->
    rw_cells PS m' A (gz_cells (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) pa ma ia oa nx st' jk hw ef rs fn
                         (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) no ao pad1 pad2 zr1 zr2).
  Proof using.
    intros m m' A g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 RD Hc WM Hout C72 C88 C144.
    assert (HB : 0 <= A /\ A + 248 <= 2^64) by exact (Step.rw_cells_bound PS m A _ Hc).
    set (cs := gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
    assert (E0 : cs = firstn 13 cs ++ [c4 (pick (gz_rd g) (gz_how g) hw)] ++ firstn 2 (skipn 14 cs)
                      ++ [c4 (pick (gz_rd g) (gz_eof g) ef)] ++ firstn 10 (skipn 17 cs) ++ [c4 (gz_avail_in g)]
                      ++ skipn 28 cs) by reflexivity.
    rewrite E0 in Hc.
    destruct (rw_cells_cut7 m A _ _ _ _ _ _ _ 76 92 148 Hc eq_refl eq_refl eq_refl) as (P1 & P2 & P3 & P4).
    assert (P1' : rw_cells PS m' A (firstn 13 cs)).
    { apply (GzStateP.rw_cells_agree PS m m' _ _ P1 WM).
      intros a Ha. change (Z.of_nat (cells_size (firstn 13 cs))) with 72 in Ha.
      apply Hout; rewrite wa_val by lia; lia. }
    assert (P2' : rw_cells PS m' (A + 76) (firstn 2 (skipn 14 cs))).
    { apply (GzStateP.rw_cells_agree PS m m' _ _ P2 WM).
      intros a Ha. change (Z.of_nat (cells_size (firstn 2 (skipn 14 cs)))) with 12 in Ha.
      apply Hout; rewrite wa_val by lia; lia. }
    assert (P3' : rw_cells PS m' (A + 92) (firstn 10 (skipn 17 cs))).
    { apply (GzStateP.rw_cells_agree PS m m' _ _ P3 WM).
      intros a Ha. change (Z.of_nat (cells_size (firstn 10 (skipn 17 cs)))) with 52 in Ha.
      apply Hout; rewrite wa_val by lia; lia. }
    assert (P4' : rw_cells PS m' (A + 148) (skipn 28 cs)).
    { apply (GzStateP.rw_cells_agree PS m m' _ _ P4 WM).
      intros a Ha. change (Z.of_nat (cells_size (skipn 28 cs))) with 100 in Ha.
      apply Hout; rewrite wa_val by lia; lia. }
    set (g' := gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))).
    assert (RD' : gz_rd g' = true) by exact RD.
    assert (E1 : gz_cells g' pa ma ia oa nx st' jk hw ef rs fn (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))
                   no ao pad1 pad2 zr1 zr2
                 = firstn 13 cs ++ [c4 (pick (gz_rd g') (gz_how g') hw)] ++ firstn 2 (skipn 14 cs)
                   ++ [c4 (pick (gz_rd g') (gz_eof g') ef)] ++ firstn 10 (skipn 17 cs) ++ [c4 (gz_avail_in g')]
                   ++ skipn 28 cs) by reflexivity.
    assert (X13 : c4 (pick (gz_rd g') (gz_how g') hw) = C4 (wz 0)) by (unfold pick, c4; rewrite RD'; reflexivity).
    assert (X16 : c4 (pick (gz_rd g') (gz_eof g') ef) = C4 (wz 1)) by (unfold pick, c4; rewrite RD'; reflexivity).
    assert (X27 : c4 (gz_avail_in g') = C4 (wz 0)) by reflexivity.
    rewrite E1, X13, X16, X27.
    exact (rw_cells_join7 m' A _ _ _ _ _ _ _ 72 76 88 92 144 148 P1' C72 P2' C88 P3' C144 P4'
             eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  Qed.

   
  Lemma HX_junkw_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    exists w72 w88 w144 : word,
      rw_cells PS m (p + 72) [C4 w72] /\ rw_cells PS m (p + 88) [C4 w88]
      /\ rw_cells PS m (p + 144) [C4 w144]
      /\ (forall m' : mem,
            munch [(p + 72, p + 76); (p + 88, p + 92); (p + 144, p + 148)] m m' -> wmono PS m m' ->
            mem_inv PS m' -> rw_cells PS m' (p + 72) [C4 (wz 0)] -> rw_cells PS m' (p + 88) [C4 (wz 1)] ->
            rw_cells PS m' (p + 144) [C4 (wz 0)] ->
            INVC m' st d LBL fc (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) had acc).
  Proof using PRE0 HDz HPB PRE1.
    intros had acc g m st d LBL fc INV.
    pose proof (inv_heap m st d LBL fc g had acc INV) as RHP.
    destruct INV as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RH & JR & WQ & UI & MO
                     & RW & SW & ABD).
    destruct REP as (pa' & ma' & ia' & oa' & nx' & sr & jk' & hw' & ef' & rs' & fn' & ni' & q1 & q2 & q3 & q4 &
                     BI & Hc & L1 & L2 & L3 & L4 & RG & RST & BF & MD & AP).
    pose proof (rhinv_rd g RH) as RD.
    pose proof (cell_nth m p _ 13 Hc) as C13. cbn [firstn skipn gz_cells cells_size csize] in C13. unfold c4 in C13.
    pose proof (cell_nth m p _ 16 Hc) as C16. cbn [firstn skipn gz_cells cells_size csize] in C16. unfold c4 in C16.
    pose proof (cell_nth m p _ 27 Hc) as C27. cbn [firstn skipn gz_cells cells_size csize] in C27. unfold c4 in C27.
    exists (wz (pick (gz_rd g) (gz_how g) hw')), (wz (pick (gz_rd g) (gz_eof g) ef')), (wz (gz_avail_in g)).
    split; [exact C13|]. split; [exact C16|]. split; [exact C27|].
    intros m' MU WM MI' H72 H88 H144.
    assert (Hout3 : forall x : word, ~ (p + 72 <= bv_unsigned x < p + 76) -> ~ (p + 88 <= bv_unsigned x < p + 92) ->
                      ~ (p + 144 <= bv_unsigned x < p + 148) -> m' x = m x).
    { intros x X1 X2 X3. apply MU. cbn [outside]. split; [lia| split; [lia| split; [lia| exact I]]]. }
    pose proof (cells_junkw m m' p g pa' ma' ia' oa' nx' sr jk' hw' ef' rs' fn' ni' (b0 + Z.of_nat (length acc))
                  (had - Z.of_nat (length acc)) q1 q2 q3 q4 RD Hc WM Hout3 H72 H88 H144) as Hc1.
    set (g' := gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) in *.
    assert (Hout : forall x : word, ~ (p + 72 <= bv_unsigned x < p + 148) -> m' x = m x)
      by (intros x Hx; apply Hout3; lia).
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
      refine (GzStateRebuildP.gzrest_munch_fp PS DEFC INFC m m' (Lof d LBL) p g pa' ma' ia' oa'
                GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok RST AP WM _).
      intros a Ha Hw. unfold GzStateP.gz_state_w in Hw.
      assert (AR : 0 <= a < 2^64).
      { destruct Ha as [Ha|(b & k & Hb & Lb & Ra)]; [lia|].
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RHP
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lb)))) as (K1 & _ & K3 & K4 & _).
        lia. }
      apply Hout. rewrite wa_val by exact AR. lia. }
    destruct ABD as (CLx & MAx & SZx & _ & OBx).
    refine (conj _ (conj _ (conj BK (conj LK (conj _ (conj _ (conj SB (conj AN (conj REP' (conj HEAP (conj _
              (conj OAP (conj LA (conj B0 (conj B0H (conj (rhinv_junkpath g RH) (conj JR (conj WQ (conj UI (conj MO
              (conj RW (conj SW (conj CLx (conj MAx (conj SZx (conj _ OBx)))))))))))))))))))))))))).
    6:{ unfold g'. cbn. unfold LOOK, COPY. intros E. discriminate E. }
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (zpre_stores (Dz - 96) T D T m m' st d LB LBL ra' ra' spk tp fc lo B (fun a => p <= a < p + 248)
               (P1 (Dz - 96) T ra' ltac:(lia) ltac:(lia) HT0 HT Hra) ltac:(lia)
               (fun a Ha => in_blks_app_l LB LBL a (SB a Ha)) Hout' WM MI' ltac:(lia) Hra HT).
    - apply (cpost_stores (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc m st d LBL fc m' PRE1 ltac:(lia)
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

   
  

  Lemma lit_msg_preU : forall (str_out : Z -> Z -> Prop) (rclientS : list block -> Z -> Z -> Prop)
      (sched_fp : Z -> Prop) (SYS_B : Z) (m : mem) (LBs : list block) (sp tp : word) (L : N -> option block)
      (p : Z) (g : gzst) (a : Z) (s : list Z),
    Mem.mem_inv PS m -> RoLitU.ro_lit a s ->
    slack_ok_bU (a + Z.of_nat (length s) + 1) = true ->
    0 < a -> Z.of_nat (length s) <= 40 -> a + Z.of_nat (length s) + 8 <= 2^47 ->
    str_out a (Z.of_nat (length s) + 1) ->
    (forall x, a <= x < a + Z.of_nat (length s) + 8 -> ~ GzOpenS.gz_error_x L p g x) ->
    GzOpenS.cstr PS str_out m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
    /\ exists slack : list byte, GzOpenS.msg_slack PS m a s slack
         /\ GzOpenS.kept_ro PS SYS_B sched_fp rclientS LBs sp tp a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
         /\ GzOpenS.msg_avoids_x L p g a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
         /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47.
  Proof using.
    intros str_out rclientS sched_fp SYS_B m LBs sp' tp' L p' g a s MI (RO & BY & FB) SB Ha Hl Hb HS HX.
    split; [unfold GzOpenS.cstr, GzCallP.cstr_at; split; [exact (BY m MI)| split; [exact FB| exact HS]]|].
    split; [exact Ha|]. split; [exact Hl|].
    exists (slack7U (a + Z.of_nat (length s) + 1)).
    assert (L7 : Z.of_nat (length (slack7U (a + Z.of_nat (length s) + 1))) = 7) by reflexivity.
    rewrite L7. split; [|split; [|split]].
    - unfold GzOpenS.msg_slack. split.
      + apply slack7_bytesU; [exact MI| lia| lia| intros y Hy; apply RO; lia| exact SB].
      + rewrite L7. pose proof (Z.mod_pos_bound (- (a + Z.of_nat (length s) + 1)) 8 ltac:(lia)). lia.
    - intros x Hx. right. apply RO. lia.
    - intros x Hx. apply HX. lia.
    - lia.
  Qed.

  

  Lemma ro_not_error_xU : forall (st : PState) (LBH : list block) (m : mem) (L : N -> option block) (p : Z) (g : gzst) x,
    RHEAPP st LBH m ->
    (exists k, In k LBH /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k) ->
    (forall b k, gz_msg_freed g = Some b -> L b = Some k -> In k LBH) ->
    Mem.ro_addr PS (Z_to_bv 64 x) = true -> 0 <= x < 2^64 ->
    ~ GzOpenS.gz_error_x L p g x.
  Proof using.
    intros st LBH m L p' g x RH (k & Hk & K1 & K2) HF RO Hx.
    rewrite p_ro_addr in RO. rewrite unsigned_lit in RO by lia.
    apply andb_true_iff in RO. destruct RO as [R1 R2]. apply Z.leb_le in R1. apply Z.ltb_lt in R2.
    assert (S2 : AddrUS.seg2_lo <= AddrUS.img_hi) by (cbv; discriminate).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st LBH m k RH Hk)
      as (_ & _ & _ & _ & KR).
    intros [H|[H|(b & Eb & (b' & k' & Hb' & Lb' & B1 & B2))]].
    - lia.
    - lia.
    - cbn [In] in Hb'. destruct Hb' as [<-|[]].
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st LBH m k' RH
                  (HF b k' Eb Lb')) as (_ & _ & _ & _ & KR').
      lia.
  Qed.

   
  Definition litc (m : mem) (LBL : list block) (d : DS) (g : gzst) (a : Z) (s : list Z) : Prop :=
    GzOpenS.cstr PS (fun _ _ => True) m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
    /\ exists slack : list byte, GzOpenS.msg_slack PS m a s slack
         /\ GzOpenS.kept_ro PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU RCLP (LB ++ LBL) spk tp a
              (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
         /\ GzOpenS.msg_avoids_x (Lof d LBL) p g a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
         /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47.

   
  Lemma lit_clause : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (a : Z) (s : list Z),
    INVC m st d LBL fc g had acc ->
    RoLitU.ro_lit a s -> slack_ok_bU (a + Z.of_nat (length s) + 1) = true ->
    0 < a -> Z.of_nat (length s) <= 40 -> a + Z.of_nat (length s) + 8 <= 2^47 ->
    litc m LBL d g a s.
  Proof using.
    intros had acc g m st d LBL fc a s INV RL SB Ha Hl Hb.
    pose proof (inv_mi m st d LBL fc g had acc INV) as MI.
    pose proof (inv_heap m st d LBL fc g had acc INV) as RHP.
    pose proof (inv_state_listed m st d LBL fc g had acc INV) as STB.
    pose proof RL as (RO & _).
    unfold litc.
    exact (lit_msg_preU (fun _ _ => True) RCLP GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_SYS_BU m (LB ++ LBL)
             spk tp (Lof d LBL) p g a s MI RL SB Ha Hl Hb I
             (fun x Hx => ro_not_error_xU st (LB ++ LBL) m (Lof d LBL) p g x RHP STB
                            (fun b k Eb Ek => inv_freed_listed d LBL g b k Eb Ek) (RO x Hx) ltac:(lia))).
  Qed.

  Lemma HX_lit_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc ->
    litc m LBL d g AddrUS.a_gz_decomp_1 GzReadM.msg_inflate_corrupt
    /\ litc m LBL d g AddrUS.a_gz_decomp_2 GzReadM.msg_oom
    /\ litc m LBL d g AddrUS.a_gz_decomp_3 GzReadM.msg_data_error.
  Proof using.
    intros had acc g m st d LBL fc INV.
    split; [|split].
    - apply (lit_clause had acc g m st d LBL fc); [exact INV| | vm_compute; reflexivity| cbv; reflexivity| vm_compute; discriminate| vm_compute; discriminate].
      apply RoLitU.gz_ro_lits_ok. unfold RoLitU.gz_ro_lits. cbn [In]. repeat first [left; reflexivity | right].
    - apply (lit_clause had acc g m st d LBL fc); [exact INV| | vm_compute; reflexivity| cbv; reflexivity| vm_compute; discriminate| vm_compute; discriminate].
      apply RoLitU.gz_ro_lits_ok. unfold RoLitU.gz_ro_lits. cbn [In]. repeat first [left; reflexivity | right].
    - apply (lit_clause had acc g m st d LBL fc); [exact INV| | vm_compute; reflexivity| cbv; reflexivity| vm_compute; discriminate| vm_compute; discriminate].
      apply RoLitU.gz_ro_lits_ok. unfold RoLitU.gz_ro_lits. cbn [In]. repeat first [left; reflexivity | right].
  Qed.

  Lemma HX_lit4_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVC m st d LBL fc g had acc -> litc m LBL d g AddrUS.a_gz_decomp_4 GzReadM.msg_unexpected_eof.
  Proof using.
    intros had acc g m st d LBL fc INV.
    apply (lit_clause had acc g m st d LBL fc); [exact INV| | vm_compute; reflexivity| cbv; reflexivity| vm_compute; discriminate| vm_compute; discriminate].
    apply RoLitU.gz_ro_lits_ok. unfold RoLitU.gz_ro_lits. cbn [In]. repeat first [left; reflexivity | right].
  Qed.

   
  Lemma HX_mw_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    exists mw, rw_cells PS m (p + 184) [C8 (wz mw)] /\ 0 <= mw < 2^64
      /\ (mw =? 0) = (ZIface.zs_msg z =? ZIface.MSG_NULL)
      /\ (mw <> 0 -> litc m LBL d g mw (ZApiMisc.zmsg (ZIface.zs_msg z))).
  Proof using.
    intros had acc g m st d LBL fc z ist INV HS.
    pose proof (inv_mi m st d LBL fc g had acc INV) as MI.
    pose proof (inv_heap m st d LBL fc g had acc INV) as RHP.
    pose proof (inv_state_listed m st d LBL fc g had acc INV) as STB.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & REP & _).
    destruct REP as (pa & ma0 & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 &
                     _ & _ & _ & _ & _ & _ & _ & RST & _).
    destruct RST as (_ & _ & _ & _ & SOK).
    unfold gz_strm_ok in SOK. rewrite HS in SOK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC in SOK. destruct SOK as (HA & SR).
    unfold ZiRepU.srep_inf_h, ZiRepU.srep_inf_hz in SR. destruct SR as (s' & _ & X).
    unfold ZiRepU.srep_inf_x_hz in X. destruct X as (S & Wn & h & SAt).
    unfold ZiRepU.srep_inf_at_hz in SAt. destruct SAt as (ZS & _).
    unfold ZRepU.zsrep_hz in ZS.
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & ZM & CELL) & _).
    exists ma.
    match type of CELL with rw_cells _ _ ?A _ => replace A with (p + 184) in CELL by lia end.
    pose proof (U_zmsgstrU.zmsgU_nullSU (ZIface.zs_msg z) ma ZM) as NUL.
    split; [exact CELL|].
    destruct (Z.eq_dec ma 0) as [E0|N0].
    - subst ma. split; [lia|]. split.
      + rewrite Z.eqb_refl. symmetry. apply Z.eqb_eq. apply NUL. reflexivity.
      + intros C. exfalso. apply C. reflexivity.
    - destruct (U_zmsgstrU.zmsgU_strSU m (ZIface.zs_msg z) ma MI ZM N0)
        as (BY & _ & SL7 & L40 & RNG & _).
      split; [lia|]. split.
      + rewrite (proj2 (Z.eqb_neq ma 0) N0). symmetry. apply Z.eqb_neq. intros E. apply N0. apply NUL. exact E.
      + intros _.
        pose proof (RoLitU.zmsg_ro_lit (ZIface.zs_msg z) ma ZM N0) as RL.
        pose proof RL as (RO & BYS & FB).
        set (s := ZApiMisc.zmsg (ZIface.zs_msg z)) in *.
        set (sl := Stdio.to_bytes (U_zmsgstrU.zmsg_slackSU (ZIface.zs_msg z))) in *.
        assert (LS : length (Stdio.to_bytes s) = length s) by (unfold Stdio.to_bytes; apply map_length).
        assert (L40' : Z.of_nat (length s) <= 40) by (rewrite <- LS; lia).
        assert (SLB : Mem.bytes_at PS m (ma + Z.of_nat (length s) + 1) sl).
        { assert (BY' : Mem.bytes_at PS m ma ((Stdio.to_bytes s ++ [Z_to_bv 8 0]) ++ sl))
            by (rewrite <- app_assoc; exact BY).
          pose proof (bytes_at_skip m ma _ _ BY') as SK. rewrite app_length, LS in SK. cbn [length] in SK.
          replace (ma + Z.of_nat (length s + 1)) with (ma + Z.of_nat (length s) + 1) in SK by lia. exact SK. }
        unfold litc.
        split; [unfold GzOpenS.cstr, GzCallP.cstr_at; split; [exact (BYS m MI)| split; [exact FB| exact I]]|].
        split; [lia|]. split; [exact L40'|].
        exists sl. rewrite SL7.
        split; [|split; [|split]].
        * unfold GzOpenS.msg_slack. split; [exact SLB|].
          pose proof (Z.mod_pos_bound (- (ma + Z.of_nat (length s) + 1)) 8 ltac:(lia)). cbn [Z.of_nat Pos.of_succ_nat]. lia.
        * intros x Hx. right. apply RO. cbn [Z.of_nat Pos.of_succ_nat] in Hx. lia.
        * intros x Hx. cbn [Z.of_nat Pos.of_succ_nat] in Hx.
          exact (ro_not_error_xU st (LB ++ LBL) m (Lof d LBL) p g x RHP STB
                   (fun b k Eb Ek => inv_freed_listed d LBL g b k Eb Ek) (RO x ltac:(lia)) ltac:(lia)).
        * cbn [Z.of_nat Pos.of_succ_nat]. lia.
  Qed.

  Lemma inv_post_c : forall (m : mem) st d LBL fc gc had acc (m' : mem) st' d' LBL' fc' g2 had2 acc2,
    INVC m st d LBL fc gc had acc ->
    ZCPOSTCU spk tp LB LBL (gzfp (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc) -> GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d' LBL LBL' ->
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
                                      /\ ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) ->
    (forall a, b0 <= a < b0 + had2 -> forall b s k, gz_msg g2 = GzMsg b s -> Lof d' LBL' b = Some k ->
       ~ (blk_addr k <= a < blk_addr k + blk_size k)) ->
    0 < gz_size g2 -> gz_how g2 <> COPY ->
    (forall a, b0 <= a < b0 + had2 -> forall b k, In b (gz_blks g2) -> b <> gz_self g2 -> Lof d' LBL' b = Some k ->
       blk_addr k <= a < blk_addr k + blk_size k -> exists oo, gz_out g2 = Some (b, oo)) ->
    outf had2 -> gz_have g2 = 0 -> RCLR (LB ++ LBL') (bv_unsigned spk) b0 had2 ->
    (forall b, In b (gz_blks g0) -> In b (gz_blks g2) -> Lof d' LBL' b = Lof d0 LBL0 b) ->
    INVC m' st' d' LBL' fc' g2 had2 acc2.
  Proof using PRE0 HDz HPB PRE1.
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
      - exact (GzRpresFreshU.gz_rclient_freshU st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) a RH (X2in a Ha) Hn
                 (X2b a Ha)).
      - intros HL. apply Hn. exact (in_blks_app_l LB LBL0 a HL). }
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj REP2 (conj HEAP2 (conj OUT2
              (conj OAP2 (conj LA2 (conj B0 (conj B0H2 (conj RH2' (conj JR2 (conj WQ2 (conj UI2 (conj MO2
              (conj RW2 (conj SW2 (conj ABD2 (conj MA2 (conj SZ2 (conj HW2 (conj OB2 (conj OF2 (conj HV2 (conj RR2 MK2)))))))))))))))))))))))))))))).
    -  
      intros D T ra' HD0 HD HT0 HT Hra.
      exact (zpre_next (Dz - 96) 0 D T m st d LB LBL ra' ra' spk tp fc lo B X2 st' d' m' LBL' fc'
               (P1 (Dz - 96) 0 ra' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hra) CP X2in ltac:(lia) Hra Esc Ecf AM HT).
     
    -  
      apply (cpost_shrink spk tp LB LBL0 LBL' Xc X2 lo B m1 m' st' d' fc'
               (cpost_trans spk tp LB LBL0 LBL LBL' Xc X2 lo B m1 m m' st st' d d' fc fc' CPc CP)).
      intros a Ha. left. exact (X2Xc a Ha).
    -  
      intros k Hk. destruct (BK0 k Hk) as [HkL|HXe]; [| right; exact HXe].
      destruct (LV2 k HkL) as [HkL'|HX2]; [left; exact HkL'| right].
      intros a Ha. destruct (FP a (HX2 a Ha)) as [He|Hn]; [exact He|].
      exfalso. apply Hn. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
    -  
      assert (NDL1 : List.NoDup (map blk_id LBL)).
      { pose proof (GzBmapLawsInstP.rheap_nodup_U st (LB ++ LBL) m RH) as NDA.
        rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
      exact (GzKeepSeqP.gz_lkeep_trans d0 d d' LBL0 LBL LBL' LK0 LK OK LT0 AN R0 R1 NDL1).
    -  
      intros a Ha.
      destruct (GzFpResultU.gz_fp_keepU st' d d' LB LBL LBL' m' p gc g2 X2 RHn R1 ND1 LR2 ND2 LV2 BK (conj LT1 ND1)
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



   
  Hypothesis HG0 : forall b, In b (gz_blks g0) -> Z.of_N b < DState.d_alloc_n d0.

   
  Lemma mk_keep : forall (d d' : DS) (LBL LBL' : list block) g g' st' (m' : mem),
    (forall b, In b (gz_blks g0) -> In b (gz_blks g) -> Lof d LBL b = Lof d0 LBL0 b) ->
    gz_in_heap (Lof d LBL) g LBL -> incl (gz_blks g) (map fst (DState.d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> LibBlkMap.lbl_rel (DState.d_blocks d') LBL' ->
    DState.d_alloc_n d0 <= DState.d_alloc_n d ->
    GzKeepSeqP.gz_oldkeep d d' -> GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d' LBL LBL' ->
    (forall b, In b (gz_blks g') -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
    gz_in_heap (Lof d' LBL') g' LBL' -> RHEAPP st' (LB ++ LBL') m' ->
    forall b, In b (gz_blks g0) -> In b (gz_blks g') -> Lof d' LBL' b = Lof d0 LBL0 b.
  Proof using HG0.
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
    pose proof (GzBmapLawsInstP.rheap_nodup_U st' (LB ++ LBL') m' RH') as NDA.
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
  Proof using PRE0 HDz.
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



  

  Lemma bkeep_of_okeep : forall st (m : mem) (d d' : DS) (LBL LBL' : list block) gc g2,
    RHEAPP st (LB ++ LBL) m -> gz_in_heap (Lof d LBL) gc LBL ->
    LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> LibBlkMap.lbl_rel (DState.d_blocks d') LBL' ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ~ In x (gz_blks gc) ->
       ZHooksD.blk_lookup x (DState.d_blocks d') = Some e) ->
    (forall b, In b (gz_blks gc) -> In b (gz_blks g2) -> Lof d' LBL' b = Lof d LBL b) ->
    gz_self g2 = gz_self gc ->
    GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc).
  Proof using.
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
      pose proof (GzBmapLawsInstP.rheap_nodup_U st (LB ++ LBL) m RH) as NDA.
      rewrite map_app in NDA. apply NoDup_app_remove_l in NDA.
      pose proof (GzFpResultInstP.nodup_map_eq blk_id LBL k kx NDA Hk (LibBlkMap.bmap_In _ _ _ _ Lkx) Eid) as Ek.
      subst k. right. exists x, kx. split; [exact Hin|]. split; [exact Ns|]. split; [exact Lkx| exact Ha].
  Qed.

   
  Lemma HX_post_err_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (err : Z) (msg : option (list Z)) (cs : list cell) (g3 : gzst) (d3 : DS)
      (st3 : PState) (m3 : mem) (LBL3 : list block) (fc3 : bv 32),
    INVC m st d LBL fc g had acc ->
    In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
    rw_cells PS m (bv_unsigned spk) cs ->
    (exists alloc, g3 = gz_error_m g err msg alloc) ->
    ZCPOSTCU spk tp LB LBL (GzOpenS.gz_error_x (Lof d LBL) p g) lo m st3 d3 m3 LBL3 fc3 B ->
    GzCallP.gz_bkeep d d3 LBL (GzOpenS.gz_error_x (Lof d LBL) p g) ->
    GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d3 LBL LBL3 ->
    GzOpenS.gz_error_lookup_keep g d d3 ->
    gzrep PS DEFC INFC m3 (Lof d3 LBL3) p g3 ->
    gz_in_heap (Lof d3 LBL3) g3 LBL3 ->
    rw_cells PS m3 (bv_unsigned spk) cs ->
    DState.d_sched32 d3 = DState.d_sched32 d -> DState.d_cfg d3 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d3 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS ->
    DslZlibS.zt_sys (DState.d_t d3) = DslZlibS.zt_sys (DState.d_t d) ->
    (-2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31 -> -2^31 <= DslZlibS.zt_errno (DState.d_t d3) < 2^31) ->
    GzKeepSeqP.gz_oldkeep d d3 ->
    (forall b, In b (gz_blks g3) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
    INVC m3 st3 d3 LBL3 fc3 g3 had acc.
  Proof using PRE0 HDz HPB PRE1 HG0.
    intros had acc g m st d LBL fc err msg cs g3 d3 st3 m3 LBL3 fc3 INV Herr _ (alloc & E3) CP3 BK3 LK3 _ REP3 HEAP3 _
      Esc Ecf AM3 ESYS _ OK3 BREL3.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & _).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof (inv_lr m st d LBL fc g had acc INV) as LR.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    assert (SW3 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3))) by (rewrite ESYS; exact SW).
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
                     \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)).
    { intros a Ha N1 N2.
      assert (IB : GzCallP.gz_in_blks (LB ++ LBL) a) by exact (in_blks_app_l LB LBL a (SB a Ha)).
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr; right; right; exact IB|].
      intros [[H|[H|(b & Eb & (b' & k & Hb' & Lb & Ra))]]|Hx]; [lia| lia| |].
      - cbn [In] in Hb'. destruct Hb' as [<-|[]].
        destruct (msg_freed_some g b Eb) as (sm & Em).
        destruct REP as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 &
                         _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AP).
        destruct (AP b k (in_owned_msg g b sm Em) Lb); lia.
      - rewrite Etp in Hx. exact (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m a RH IB Hx). }
     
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
                    /\ ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a).
    { intros a Ha. destruct (CL a Ha) as (C1 & C2). split; [|exact C2].
      apply (GzCallConcU.gzc_rclient_monoU (LB ++ LBL) (LB ++ LBL3) (bv_unsigned spk) (bv_unsigned spk) a C1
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

  

  Hypothesis HDA : 0 <= GZAVAIL_DEPTH_S /\ GZAVAIL_DEPTH_S + 96 <= Dz.
  Hypothesis HP8 : p mod 8 = 0.
  Hypothesis GZAVAIL_K : forall p g a1 a2,
    GzReadPW2.rdo_contractBKDH (rc:=rc) GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
      GzCallConcU.gzc_bmapU DEFC INFC
      GZAVAIL_DEPTH_S GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_avail
      (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
      fst p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ 0 < gz_size g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
         /\ gz_how g <> COPY)
      (fun _ => True)
      (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf
      snd (fun _ _ => True)
      (fun r m L m' L' => GzReadPW2.rd_hpostW2 GzCallConcU.gzc_psegsU DEFC INFC snd p r m' L'
         /\ GzReadPW2.blk_mkeep g (snd r) L L'
         /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
         /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
               forall a, blk_addr k <= a < blk_addr k + blk_size k -> m' (Mem.wa a) = m (Mem.wa a))).

   
  Lemma errno_al : errno_addr tp mod 4 = 0.
  Proof using PRE0 HDz.
    destruct pre0_facts as (_ & _ & Etp & _). rewrite Etp. vm_compute. reflexivity.
  Qed.

  Lemma HX_avail_c : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVC m st d LBL fc g had acc -> gz_avail_in g = 0 -> DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S < 2^31 ->
    exists QA : (Z * gzst) * DS -> PState -> machine_state -> Prop,
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) d) st QA
        (MS (mkR (wz GzDecompWalkU.GD_70) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p) a1 a2 a3 a4 a5 a6 a7
                 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6)
            F (wz AddrUS.f_gz_avail) fc None m (seg_rom PS))
      /\ (forall rc g1 d1 st1 ms1, QA ((rc, g1), d1) st1 ms1 ->
            GzKeepSeqP.gz_oldkeep d d1 ->
            (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
            DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
            DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S ->
            SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
            exists (m' : mem) (LBL' : list block) (fc' : bv 32) (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word)
                   (F' : bvmap 5 word),
              ms1 = MS (mkR (wz GzDecompWalkU.GD_70) spk gp tp u0 u1 u2 (wz p) (wz ret) (wz rc) ua1 ua2 ua3 ua4
                            ua5 ua6 ua7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2))
                            (wz 2) s10 s11 u3 u4 u5 u6)
                       F' (wz GzDecompWalkU.GD_70) fc' None m' (seg_rom PS)
              /\ INVC m' st1 d1 LBL' fc' g1 had acc).
  Proof using PRE0 HDz HPB PRE1 HG0 HDA HP8 GZAVAIL_K.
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
     
    assert (HP0 : ZCPREU GZAVAIL_DEPTH_S GzReadP.GZAVAIL_TICKS_S m st d LB LBL (wz GzDecompWalkU.GD_70)
                    spk tp fc lo B).
    { apply P1; [lia| lia| unfold GzReadP.GZAVAIL_TICKS_S; lia| exact TK|].
      unfold GzDecompWalkU.GD_70. rewrite unsigned_lit by lia. reflexivity. }
    assert (ARG : bv_unsigned (wz p) = p /\ a1 = a1 /\ a2 = a2)
      by (split; [apply unsigned_lit; lia| split; reflexivity]).
    assert (PTR : GzHandleSU.gz_ptrU p) by (split; [lia| exact HP8]).
    pose proof (GZAVAIL_K p g a1 a2 d st LB LBL m (wz GzDecompWalkU.GD_70) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p)
                  a1 a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2)
                  s10 s11 t3 t4 t5 t6 F fc lo B ARG HP0 (repc_gzrep _ _ _ _ _ REP) (heap_widen _ _ LB LBL HEAP)
                  (conj PTR (conj RHv (conj SZ (conj WQ (conj UI HW))))) I errno_al
                  (fun x H => False_ind _ H) (fun x H => False_ind _ H))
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
                    /\ ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp x).
    { intros x Hx. destruct (CL x Hx) as (C1 & C2). split; [|exact C2].
      apply (GzCallConcU.gzc_rclient_monoU (LB ++ LBL) (LB ++ LBL') (bv_unsigned spk) (bv_unsigned spk) x C1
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
        pose proof (GzBmapLawsInstP.rheap_nodup_U st1 (LB ++ LBL') m' RHn) as NDA.
        assert (NDL : List.NoDup (map blk_id LBL'))
          by (pose proof NDA as N'; rewrite map_app in N'; exact (NoDup_app_remove_l _ _ N')).
        assert (NE : blk_id k <> blk_id ko).
        { intros Eid. apply Nb.
          pose proof (GzFpResultInstP.nodup_map_eq blk_id LBL' k ko NDL (LibBlkMap.bmap_In _ _ _ _ Lk)
                        (LibBlkMap.bmap_In _ _ _ _ Lo1) Eid) as Ek.
          subst k. exact (GzFpResultInstP.bmap_inj _ _ b bo ko LR1 ND1 NDL Lk Lo1). }
        destruct (GzCallConcU.gzc_rheap_disjU st1 (LB ++ LBL') m' k ko RHn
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
          pose proof (GzBmapLawsInstP.rheap_nodup_U st (LB ++ LBL) m RH) as NDA0.
          assert (Kin : In k (LB ++ LBL)) by (apply in_or_app; right; exact Hk).
          assert (Koin : In ko (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lo)).
          assert (NNE : ~ blk_id k <> blk_id ko).
          { intros NE. destruct (GzCallConcU.gzc_rheap_disjU st (LB ++ LBL) m k ko RH Kin Koin NE); lia. }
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
      rewrite (ret_pc_even GzDecompWalkU.GD_70); [reflexivity | unfold GzDecompWalkU.GD_70; lia | reflexivity].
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

   
  Lemma inv_init : forall (had : Z),
    rw_cells PS m1 (bv_unsigned sp + -96) frc ->
    GzStateP.gzrep PS DEFC INFC m1 (Lof d0 LBL0) p g0 ->
    rw_cells PS m1 (p + 160) [C8 (Z_to_bv 64 b0)] -> rw_cells PS m1 (p + 168) [C4 (Z_to_bv 64 had)] ->
    gz_in_heap (Lof d0 LBL0) g0 LBL0 ->
    (exists junk : list byte, rw_cells PS m1 b0 [CB (Z.to_nat had) junk]) ->
    (forall a, b0 <= a < b0 + had -> ~ (p <= a < p + 248)) ->
    0 <= had -> 0 <= b0 -> b0 + had < 2^64 ->
    GzReadM.gz_rhinv g0 -> -2^31 <= gz_junk g0 < 2^31 ->
    GzReadRun.gz_wq g0 -> GzReadRun.gz_ui g0 -> GzReadRun.gz_msgok g0 -> GzReadRun.gz_rdWB g0 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d0)) ->
    (forall a, b0 <= a < b0 + had -> RCLP (LB ++ LBL0) (bv_unsigned spk) a
                                     /\ ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) ->
    (forall a, b0 <= a < b0 + had -> forall b s k, gz_msg g0 = GzMsg b s -> Lof d0 LBL0 b = Some k ->
       ~ (blk_addr k <= a < blk_addr k + blk_size k)) ->
    0 < gz_size g0 -> gz_how g0 <> COPY ->
    (forall a, b0 <= a < b0 + had -> forall b k, In b (gz_blks g0) -> b <> gz_self g0 -> Lof d0 LBL0 b = Some k ->
       blk_addr k <= a < blk_addr k + blk_size k -> exists oo, gz_out g0 = Some (b, oo)) ->
    outf had -> gz_have g0 = 0 -> RCLR (LB ++ LBL0) (bv_unsigned spk) b0 had ->
    INVC m1 st0 d0 LBL0 fc0 g0 had [].
  Proof using PRE0 HDz HPB PRE1.
    intros had FR1 REP1 CN CA HEAP1 OUT1 OAP1 HA0 HB0 HBH RH1 JR1 WQ1 UI1 MO1 RW1 SW1 CL1 MA1 SZ1 HW1 OB1 OF1 HV1 RR1.
    assert (REPc : repc m1 (Lof d0 LBL0) g0 (b0 + Z.of_nat (length (@nil Z))) (had - Z.of_nat (length (@nil Z)))).
    { change (Z.of_nat (length (@nil Z))) with 0. rewrite Z.add_0_r, Z.sub_0_r.
      exact (repc_of_gzrep m1 _ p g0 b0 had REP1 (rhinv_hasdef g0 RH1) CN CA). }
    assert (SB1 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL0 a).
    { destruct REPc as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & _).
      destruct BI as (k & Ek & Eka & Hks).
      intros a Ha. exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| lia]. }
    refine (conj _ (conj (cpost_refl (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc PRE1 ltac:(lia))
              (conj _ (conj _ (conj _ (conj FR1 (conj SB1 (conj (Z.le_refl _) (conj REPc (conj HEAP1 (conj _
              (conj OAP1 (conj _ (conj HB0 (conj HBH (conj RH1 (conj JR1 (conj WQ1 (conj UI1 (conj MO1 (conj RW1
              (conj SW1 (conj CL1 (conj MA1 (conj SZ1 (conj HW1 (conj OB1 (conj OF1 (conj HV1 (conj RR1
              (fun b _ _ => eq_refl))))))))))))))))))))))))))))))).
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (zpre_next (Dz - 96) 0 D T m1 st0 d0 LB LBL0 ra1 ra' spk tp fc0 lo B (fun _ => False) st0 d0 m1 LBL0
               fc0 PRE1 (cpost_refl (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B (fun _ => False) PRE1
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
End DcConcU.
