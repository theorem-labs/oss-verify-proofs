(* zlib 1.4 (      ,           ): the PLAIN twin of my 1.4                  , made by                      (my copy of
   mmap-port's                 with the 1.4 map: compress2_z's offsets 8 lower from + 0x48 on, the wrappers' return pcs
   compress2 + 0x20 / compress + 0x24). Checked first (`                   `): the laid 1.3.1 P text was the old map's
   image of the 1.3.1 U text but for its header and the two ZcRep0P lines. New here as on U: the inner statement
   compress2z_stmtP (compress2_z's body), compress2_proof and compress_proof by the wrapper walks
   (ZcC2TopP.c2w_pro / c2w_epi, cw_pro / cw_epi). At 1.3.1 compress was its own copy of the body on the plain image
   (ZcCLoopP / ZcCTopP / ZcCMainP); at 1.4 it is a wrapper, and ZcLibDP takes compress_proof from here. *)
(** *                  compress2_stmtP (unit-d's ZC_U text, P twin by mmap-port), from the laid deflate_stmtP at HK_ZC and the two library calls of
    ZcHkStmtP (DINIT_ZC, deflateEnd at HK_ZC).

    The model is ONE zliftD of compress2_m. It runs at the empty block table and is carried back to the caller's table
    (ZcLift.zliftD_tbl: every free hits a block of this call). It splits at deflateInit2_m's return
    (ZcLift.zliftD_seq, the ghost runs from DslSpec/ZLogCompress), and again at deflateEnd_m's. The machine side is
    ZcC2TopU's walks around ZcC2LoopU's loop. *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
(*                          speed only (proof only; FOR G10, author          ;            ), as          's ZcU2MainP
                                                                                                                           
   lia itself is not redefined), the INNER dispatches in four sentences by premise kind;                's EXT cell size
   by change. One Require (LiaFastL ed.4         ,     ); statements unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP U2Kit RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdLawsHkP ZdEndWalk1P. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP ZdStmt2DP.   (*      ZdStmtDP ZdStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalk1U.   (* image free: de_frees, deflateEnd_run *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcRep0P.   (* srep_def_zc0P, DEF's stream (C1p rider) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcStmtDP ZcC2LoopP ZcC2TopP ZcHkStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcLift ZcHwlU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** a fact lia must not case-split on (the main proof's context carries a dozen disjunctions); unfolded where used *)
Definition hide (P : Prop) : Prop := P.
Ltac hideH H := let T := type of H in change (hide T) in H.

(** ** Model-side helpers *)

(** compress2's parameters pass deflateInit2_'s check *)
Lemma di_bad_c2 : forall level, -1 <= level <= 9 ->
  di_bad level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY = false.
Proof.
  intros level H. unfold di_bad, di_chk, di_level.
  destruct (Z.eqb_spec level Z_DEFAULT_COMPRESSION) as [E|E]; [reflexivity|].
  replace (level <? 0) with false by (symmetry; apply Z.ltb_ge; unfold Z_DEFAULT_COMPRESSION in E; lia).
  replace (9 <? level) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

(** allocations then their frees in reverse order free only what was allocated *)
Lemma frees_ok_lifo : forall (es tail : list zev) (I : list N), ZLogCompress.allocs_only es ->
  ZcLift.frees_ok (es ++ ZLogCompress.frees_of es ++ tail) I <-> ZcLift.frees_ok tail I.
Proof.
  induction es as [|e es IH]; intros tail I HA; [reflexivity|].
  inversion HA as [|e0 es0 He HA']; subst.
  destruct e as [b r| tk| b]; [| | destruct He].
  - cbn [app ZLogCompress.frees_of ZcLift.frees_ok]. rewrite <- app_assoc.
    rewrite (IH ([ZF b] ++ tail) (b :: I) HA'). cbn [app ZcLift.frees_ok ZcLift.nrem]. rewrite N.eqb_refl.
    split; [intros [_ H]; exact H| intros H; split; [left; reflexivity| exact H]].
  - cbn [app ZLogCompress.frees_of ZcLift.frees_ok]. exact (IH tail I HA').
Qed.

Lemma nodup_app_both : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x ND H1 H2; [destruct H1|]. inversion ND as [|? ? NI ND']; subst.
  destruct H1 as [->|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND' H1 H2)].
Qed.

(** deflateEnd frees the state's blocks, newest first *)
Lemma de_frees_rev : forall ds, ZdEndWalk1U.de_frees ds = rev (def_blks ds).
Proof.
  intros ds. unfold ZdEndWalk1U.de_frees, def_blks, oblk.
  destruct (ds_window_blk ds), (ds_prev_blk ds), (ds_head_blk ds), (ds_pending_buf_blk ds); reflexivity.
Qed.

Lemma nrem_perm : forall b l, In b l -> Permutation l (b :: ZcLift.nrem b l).
Proof.
  induction l as [|x l IH]; cbn; intros H; [destruct H|].
  destruct (N.eqb_spec x b) as [->|NE]; [apply Permutation_refl|].
  destruct H as [H|H]; [congruence|]. etransitivity; [apply perm_skip, IH, H| apply perm_swap].
Qed.

(** removing every id of a table, in any order, leaves nothing *)
Lemma rems_all : forall F (bl : list (N * (bptr * Z))) LBL, lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  Permutation F (map fst bl) -> lrems F bl LBL = [] /\ brems F bl = [].
Proof.
  induction F as [|b F IH]; intros bl LBL R ND P; cbn [lrems brems].
  - apply Permutation_nil in P. destruct bl as [|e bl]; [| discriminate P].
    rewrite (lbl_rel_nil_inv LBL R). split; reflexivity.
  - assert (IB : In b (map fst bl)) by (eapply Permutation_in; [exact P| left; reflexivity]).
    apply IH.
    + apply lrem_brem_rel. exact R.
    + apply NoDup_brem. exact ND.
    + rewrite brem_remove. destruct (ZcLift.blk_remove_app_in b bl [] IB) as [_ EM]. rewrite EM.
      apply (Permutation_cons_inv (a := b)). etransitivity; [exact P| apply nrem_perm; exact IB].
Qed.

Section Lift.
  Context {rc : runConstT}.

  (** a post reached by machine steps after the model returned *)
  Lemma impl_post_evt : forall {R} (t : itree node R) (Q1 Q : R -> machine_state -> Prop) ms,
    impl psegs (at_node psegs) t Q1 ms -> (forall r ms', Q1 r ms' -> evt psegs (Q r) ms') -> impl psegs (at_node psegs) t Q ms.
  Proof.
    induction t as [r|n k IH]; intros Q1 Q ms H K; cbn in H |- *.
    - eapply evt_cut; [exact H|]. intros ms' H'. exact (K r ms' H').
    - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. exact (IH rsp Q1 Q _ (Hk rsp) K).
  Qed.

  Lemma implM_post_evt : forall {A} (c : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState A) s (Q1 Q : A -> PState -> machine_state -> Prop) ms,
    implM psegs c s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> evt psegs (Q a s') ms') -> implM psegs c s Q ms.
  Proof.
    intros A c s Q1 Q ms H K. unfold implM in *. eapply impl_post_evt; [exact H|].
    intros [|[a s']] ms' H'; cbn in H' |- *; [apply evt_done; exact I| exact (K a s' ms' H')].
  Qed.

  (** the zliftD of a return *)
  Lemma zliftD_ret : forall {A} req garb (a : A) (d : DS) s Q ms,
    evt psegs (Q (a, d) s) ms -> implM psegs (zliftD raw_malloc raw_free req garb (fun _ => ZIface.sret a) d) s Q ms.
  Proof.
    intros A req garb a d s Q ms H.
    apply (proj2 (ZcLift.zliftD_unfold psegs raw_malloc raw_free req garb (fun _ => ZIface.sret a) d a
                    (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) s Q ms eq_refl)).
    change (implM psegs (retD a (sd_alloc_n d (d_alloc_n d))) s Q ms).
    replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
    apply implM_ret. exact H.
  Qed.

  Lemma sdb_sched : forall (d : DS) bs, d_sched32 (sd_blocks d bs) = d_sched32 d.  Proof. intros d bs. destruct d; reflexivity. Qed.
  Lemma sdb_alloc : forall (d : DS) bs, d_alloc_n (sd_blocks d bs) = d_alloc_n d.  Proof. intros d bs. destruct d; reflexivity. Qed.
  Lemma sdb_cfg : forall (d : DS) bs, d_cfg (sd_blocks d bs) = d_cfg d.  Proof. intros d bs. destruct d; reflexivity. Qed.

  (**          's cells read the D-state's schedule, counter and configuration only *)
  Lemma aef_cells_eqd : forall (m : mem) (d d' : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_cfg d' = d_cfg d -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d'.
  Proof. intros m d d' H E1 E2 E3. unfold aef_cells in *. rewrite E1, E2, E3. exact H. Qed.

  (** a client range is a window a write may touch without breaking the heap *)
  Lemma rcr_write_ok : forall LB SP A n, rclient_range LB SP A n -> ATOP <= SP -> rclient_write_ok LB (A, A + n).
  Proof.
    intros LB SP A n R AT. unfold rclient_write_ok. cbn [fst snd].
    destruct R as [R|[(R1 & R2 & R3 & _ & R5 & R6)|(b & Hb & R1 & R2)]].
    - left. lia.
    - right; left. exact (conj R1 (conj R2 (conj R3 (conj R5 R6)))).
    - right; right. exists b. split; [exact Hb| lia].
  Qed.

  (** writes inside [W] keep every client address outside [X] that [W] misses *)
  Lemma rpres_of_munch_gen : forall LB SP (X : Z -> Prop) (m m' : mem) W,
    munch W m m' -> wmono psegs m m' ->
    (forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ X a -> outside W a) -> rpres LB SP X m m'.
  Proof.
    intros LB SP X m m' W MU WM H a Ha HC NX. split; [| intros W0; apply WM; exact W0].
    apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC NX).
  Qed.

  Lemma rpres_restrict : forall LB SP (X X' : Z -> Prop) (m m' : mem), rpres LB SP X m m' ->
    (forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> X a -> X' a) -> rpres LB SP X' m m'.
  Proof. intros LB SP X X' m m' H K a Ha HC NX. apply H; [exact Ha| exact HC| intros Xa; exact (NX (K a Ha HC Xa))]. Qed.

  (** the stack between ATOP and sp holds no client address of the caller *)
  Lemma stack_not_client : forall (st : PState) LB (m : mem) SP a, RHEAP st LB m -> ATOP <= a < SP -> ~ rclient_addr LB SP a.
  Proof.
    intros st LB m SP a HP Ha HC. pose proof (@ATOP_lo rc) as AL.
    destruct HC as [H|[[H _]|(b & Hb & H1 & H2)]]; [lia| lia|].
    pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (_ & _ & _ & R & _). lia.
  Qed.

  (** above the image a writable window is a stack window *)
  Lemma stk_of_wr_at_above : forall (m : mem) A n, wr_at psegs m A n -> AddrP.img_hi <= A -> 0 <= n -> stk psegs m A (A + n).
  Proof.
    intros m A n (W0 & W1 & W) HA Hn. split; [lia|]. split; [lia|]. intros a Ha.
    pose proof (W (a - A) ltac:(lia)) as Wa. replace (A + (a - A)) with a in Wa by ring.
    split; [exact Wa|]. rewrite DP.U2Kit.wview_above in Wa by lia. unfold mrd.
    destruct (m (wa a)) as [b|]; [exists b; reflexivity| contradiction].
  Qed.

  (** the relro overlay and          's cells survive a call that keeps the caller's client addresses outside [X] *)
  Lemma urelro_rpres : forall LB SP (X : Z -> Prop) (m m' : mem), DP.Tr2.ArmStmtP.prelro_cells0 m -> rpres LB SP X m m' ->
    (forall a, DP.RDriver_iface.PRELRO_LO <= a < DP.RDriver_iface.PRELRO_HI -> ~ X a) -> DP.Tr2.ArmStmtP.prelro_cells0 m'.
  Proof.
    intros LB SP X m m' UR PR NX a Ha. pose proof Ha as Ha'. unfold DP.RDriver_iface.PRELRO_LO, DP.RDriver_iface.PRELRO_HI in Ha'.
    assert (HC : rclient_addr LB SP a).
    { right; left. split; [lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia. }
    destruct (PR a ltac:(lia) HC (NX a Ha)) as [E _]. unfold wz. unfold wa in E. rewrite E. exact (UR a Ha).
  Qed.

  Lemma aef_cells_rpres : forall LB SP (X : Z -> Prop) (m m' : mem) (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    rpres LB SP X m m' -> (forall a, PAEF_EXT <= a < PAEF_BLOCK + 24 -> ~ X a) -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    intros LB SP X m m' d (A1 & A2 & A3 & rest & LR & A4) PR NX. unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rpres_rw_cells; [exact PR| exact A1| |]; cbn [cells_size csize].
      + right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
      + intros a Ha. apply NX. lia.
    - eapply rpres_rw_cells; [exact PR| exact A2| |]; cbn [cells_size csize].
      + right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
      + intros a Ha. apply NX. lia.
    - eapply rpres_rw_cells; [exact PR| exact A3| |]; cbn [cells_size csize].
      + right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
      + intros a Ha. apply NX. lia.
    - exists rest. split; [exact LR|]. eapply rpres_rw_cells; [exact PR| exact A4| |];
        try (match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096%Z end).
      + right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia.
      + intros a Ha. apply NX. lia.
  Qed.

  (** a fresh block of the full list lies apart from every client range of the caller's list *)
  Lemma rcr_apart_new : forall (st : PState) LB NL (m : mem) SP A n blk, RHEAP st (LB ++ NL) m -> rclient_range LB SP A n ->
    ATOP <= SP -> In blk NL -> A + n <= blk_addr blk \/ blk_addr blk + blk_size blk <= A.
  Proof.
    intros st LB NL m SP A n blk HP R AT IN. pose proof (@ATOP_lo rc) as AL.
    assert (INX : In blk (LB ++ NL)) by (apply in_or_app; right; exact IN).
    pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP INX) as (_ & _ & _ & R4 & R5).
    destruct R as [R|[(R1 & R2 & _)|(b & Hb & R1 & R2)]]; [lia| lia|].
    assert (INB : In b (LB ++ NL)) by (apply in_or_app; left; exact Hb).
    pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (NE : blk_id b <> blk_id blk).
    { intros E. pose proof (ZcC2LoopP.nodup_map_eq blk_id (LB ++ NL) b blk ND INB INX E) as EQ. subst b.
      rewrite map_app in ND. exact (nodup_app_both _ _ _ ND (in_map _ _ _ Hb) (in_map _ _ _ IN)). }
    pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INB INX NE). lia.
  Qed.

  Lemma rcr_lower : forall LB SP SP' A n, rclient_range LB SP A n -> SP' <= SP -> rclient_range LB SP' A n.
  Proof. intros LB SP SP' A n R H. destruct R as [R|R]; [left; lia| right; exact R]. Qed.

  Lemma rcr_weaken : forall LB L SP SP' A n, rclient_range LB SP A n -> SP' <= SP -> rclient_range (LB ++ L) SP' A n.
  Proof.
    intros LB L SP SP' A n R H.
    destruct R as [R|[R|(b & Hb & R1 & R2)]]; [left; lia| right; left; exact R| right; right; exists b; split; [apply in_or_app; left; exact Hb| lia]].
  Qed.

  (** the cursor cells and the total_out cell of a represented stream *)
  Lemma cur_hk : forall hk (m : mem) L HA pv z ds, ZdRepP.srep_def_h hk m L HA pv z ds ->
    exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
  Proof.
    intros hk m L HA pv z ds (ds2 & _ & (S & p & gh & ZS & _) & _).
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & _).
    exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))).
  Qed.

  Lemma tot_hk : forall hk (m : mem) L HA pv z ds, ZdRepP.srep_def_h hk m L HA pv z ds ->
    rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 (zs_total_out z))].
  Proof. intros hk m L HA pv z ds (ds2 & _ & (S & p & gh & ZS & _) & _). destruct ZS as (_ & _ & _ & _ & _ & TOT & _). exact TOT. Qed.

  (** a represented stream survives any change that keeps its struct and its blocks *)
  Lemma srep_agree : forall hk (m m' : mem) L HA pv z ds, 0 <= ZRepP.hk_hdr hk -> ZdRepP.srep_def_h hk m L HA pv z ds ->
    (forall a, DP.Tr2.LibRepP.fp_strm pv a \/ DP.Tr2.LibRepP.fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) ->
    ZdRepP.srep_def_h hk m' L HA pv z ds.
  Proof.
    intros hk m m' L HA pv z ds H0 S AG.
    destruct (cur_hk _ _ _ _ _ _ _ S) as (ni & ai & no & ao & (C1 & C2 & C3 & C4)).
    apply (ZdLawsHkP.curf_hkP hk m m' L HA pv z ds H0 S).
    - intros a [[Ha _]|Ha]; apply AG; [left; exact Ha| right; exact Ha].
    - exists ni, ai, no, ao.
      assert (AGS : forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)).
      { intros x Hx. apply AG. left. unfold DP.Tr2.LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia. }
      split; [| split; [| split]]; eapply ZRepLawsP.rw_cells_agree; try eassumption; intros x Hx; apply AGS; cbn in Hx; lia.
  Qed.

  Lemma sda_alloc : forall (d : DS) t, d_alloc_n (sd_alloc_n d t) = t.  Proof. intros d t. destruct d; reflexivity. Qed.
  Lemma sda_sched : forall (d : DS) t, d_sched32 (sd_alloc_n d t) = d_sched32 d.  Proof. intros d t. destruct d; reflexivity. Qed.
  Lemma sda_cfg : forall (d : DS) t, d_cfg (sd_alloc_n d t) = d_cfg d.  Proof. intros d t. destruct d; reflexivity. Qed.
  Lemma sda_blocks : forall (d : DS) t, d_blocks (sd_alloc_n d t) = d_blocks d.  Proof. intros d t. destruct d; reflexivity. Qed.

  (** a client range of the caller lies above its sp or below the stack, at a positive address *)
  Lemma rcr_side : forall (st : PState) LB (m : mem) (SP lo A n : Z), RHEAP st LB m -> rclient_range LB SP A n -> 0 <= n ->
    ATOP <= lo -> lo <= SP -> (SP <= A \/ A + n <= lo) /\ 0 < A.
  Proof.
    intros st LB m SP lo A n HP R N0 ATL LS. pose proof (@ATOP_lo rc) as AL.
    destruct R as [R|[R|(b & Hb & R1 & R2)]].
    - split; [left; exact R| lia].
    - split; [right; lia| lia].
    - pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B0 & _ & _ & B1 & _). split; [right; lia| lia].
  Qed.
End Lift.

Section Main.
  Context {rc : runConstT}.
  (* C1 rider (                   ): DEF's stream is at the zc hooks AND a Z_NULL gzhead (srep_def_zc0) *)
  Hypothesis DEF : ZdStmt2DP.deflate_stmtP ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).
  Hypothesis DINIT : ZcHkStmtP.deflateInit2_zcP.
  Hypothesis DEND : ZcHkStmtP.deflateEnd_hkP ZRepP.HK_ZC req_zc.

  (* zlib 1.4 (      ,           ; NOT BUILT: ZcHkStmtP is behind s2's DU/Zd reds). The body compress2 had at 1.3.1
     is compress2_z's now (want_def+0x268); compress2 (dsl_cstr+0x7c) and compress (want_inf+0xc) are 32-byte wrappers that copy
     *destLen into their own frame word, call compress2_z on it and copy it back. So the walk below proves the INNER
     statement [compress2z_stmtP]: ZcStmtDP.compress2_stmtP with the entry f_compress2_z and 32 bytes less stack (the
     wrappers' frame). STILL OWED: compress2_proof : ZcStmtDP.compress2_stmtP (and a compress statement for U's arm 1)
     from compress2z_proof by the wrapper walk; ZcLibDU needs it. *)
  Definition compress2z_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src dlen level : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + (ZcStmtDP.ZC_STACK_P - 32) <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZcStmtDP.ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegs m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 < src ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      -1 <= level <= 9 ->
      rclient_range LB (bv_unsigned sp) (src - 1) (zlength inb + 1) -> rclient_range LB (bv_unsigned sp) (dst - 1) (dlen + 1) ->
      rclient_range LB (bv_unsigned sp) dlc 8 ->
      (src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) -> (dlc + 8 <= src \/ src + zlength inb <= dlc) ->
      DP.Tr2.ArmStmtP.prelro_cells0 m -> (dst + dlen <= AddrP.img_lo \/ AddrP.img_hi <= dst) ->
      (dlc + 8 <= AddrP.img_lo \/ AddrP.img_hi <= dlc) -> (src + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= src) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d) st
        (fun r st' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
                          ZcStmtDP.zc_post d st LB m lo ab dst dlen dlc 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' 0 d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 level) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrP.f_compress2_z) fc None m (seg_rom psegs)).

  Theorem compress2z_proof : compress2z_stmtP.
  Proof.
    unfold compress2z_stmtP.
    intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab dst dlc src dlen level inb junk errv
           HP AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RA2 FRM DS32 DAN DAT DCF
           INB INBB INL SRC0 DSTC DL DST0 DLC DLC8 LV RSRC RDST1 RDLC AP1' AP2 AP3 UR DSTIMG DLCIMG SRCIMG DSTAB DLCAB SRCAB.
    (* dest from its first byte, and the old apartness (the loop's E7.0 form) *)
    assert (RDST : rclient_range LB (bv_unsigned sp) dst dlen).
    { pose proof (ZcC2LoopP.rclient_range_sub _ _ _ _ 1 dlen RDST1 ltac:(lia) ltac:(lia) ltac:(lia)) as R.
      replace (dst - 1 + 1) with dst in R by ring. exact R. }
    assert (AP1 : src + zlength inb <= dst \/ dst + dlen <= src - 1) by lia.
    hideH AP1'. hideH AP1. hideH AP2. hideH AP3. hideH DSTIMG. hideH DLCIMG. hideH SRCIMG.
    (* the whole run, at the empty table *)
    destruct (ZLogCompress.compress2_run (d_alloc_n d) (d_sched32 d) (d_cfg d) dlen inb level)
      as (aR & gR & E & _ & _ & _ & es & fr & HA & _ & _ & _ & HL & HB).
    change (ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 0 []) with (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) in E.
    destruct (HB ltac:(lia) INBB) as (Hfr & _ & _). subst fr.
    apply (ZcLift.zliftD_tbl psegs raw_malloc raw_free req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d aR gR st _ _ E).
    { rewrite HL, <- (app_nil_r (ZLogCompress.frees_of es)). apply (proj2 (frees_ok_lifo es [] [] HA)). exact I. }
    (* the prologue, to deflateInit2_'s entry *)
    pose proof (@ATOP_lo rc) as AL.
    destruct (rcr_side st LB m (bv_unsigned sp) lo dlc 8 HP RDLC ltac:(lia) ATL ltac:(unfold ZcStmtDP.ZC_STACK_P in LOSP; lia))
      as (DSEP & DLC0).
    match goal with |- implM _ ?C _ ?Q _ => refine (implM_evt psegs C st Q (fun ms => implM psegs C st Q ms) _ _ (fun ms' H => H)) end.
    assert (INL0 : 0 <= zlength inb) by apply zlength_nonneg.   (* stated with THIS text's zlength (Prelim's); the lemma is ZIface's *)
    (* zlength_nonneg is ZIface's, the statement's zlength is Prelim's (the later Import): one atom for lia *)
    assert (SRCR : 0 < src < 2^63) by (clear - SRC0 SRCAB AB INL0; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia).
    assert (SLR : 0 <= zlength inb < 2^63) by (clear - INL0 INL; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia).
    apply (ZcC2TopP.c2_pro _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             lo dst dlc src (zlength inb) dlen level MI ST ltac:(unfold ZcStmtDP.ZC_STACK_P in LOSP; lia) SP16 ltac:(lia)
             DLC DLC0 DLC8 ltac:(lia) DSEP ltac:(lia) SRCR SLR).
    intros m1 j0 j1 MI1 ST1 FR1 DLC1 MU1 WM1. apply evt_done. hideH DSEP.
    (* ---- the facts deflateInit2_ takes, at m1 ---- *)
    assert (SPL : ATOP <= bv_unsigned sp + -160) by (unfold ZcStmtDP.ZC_STACK_P in LOSP; lia).
    assert (LOS : lo + 32736 <= bv_unsigned sp) by (unfold ZcStmtDP.ZC_STACK_P in LOSP; lia).
    assert (W1OUT : ZcC2LoopP.wout [(bv_unsigned sp + -160, bv_unsigned sp); (dlc, dlc + 8)]).
    { unfold ZcC2LoopP.wout. constructor; [| constructor; [| constructor]]; cbn [fst snd]; [right; lia| exact DLCIMG]. }
    assert (HP1 : RHEAP st (LB ++ []) m1).
    { rewrite app_nil_r. eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|].
      constructor; [| constructor; [| constructor]].
      - left. cbn [fst]. lia.
      - exact (@rcr_write_ok rc LB (bv_unsigned sp) dlc 8 RDLC ltac:(lia)). }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 (sd_blocks d [])).
    { apply (aef_cells_eqd m1 d); [exact (ZcC2LoopP.aef_cells_frame_out m m1 _ d AEF MU1 WM1 W1OUT)| apply sdb_sched| apply sdb_alloc| apply sdb_cfg]. }
    assert (UR1 : DP.Tr2.ArmStmtP.prelro_cells0 m1) by exact (ZcC2LoopP.urelro_frame_out m m1 _ UR MU1 W1OUT).
    assert (ERR1 : rw_cells psegs m1 RERRNO [C4 errv]).
    { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR| exact MU1| exact WM1| exact W1OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX1 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL.
      constructor; [| constructor; [| constructor]]; cbn [fst snd]; (split; [lia|]); [right; lia| unfold hide in DLCIMG; lia]. }
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 _ [CB 64 j0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j1]
                    [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])) in FR1.
    destruct FR1 as [ZS1 SAV1]. cbn [cells_size csize] in SAV1.
    replace (bv_unsigned sp + -160 + Z.of_nat (64 + (8 + (8 + (8 + (24 + 0))))))%Z with (bv_unsigned sp + -160 + 112) in SAV1 by lia.
    pose proof (DINIT (sd_blocks d []) st LB [] m1 (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x7c))) (Z_to_bv 64 (bv_unsigned sp + -160))
                  gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 dlen) (Z_to_bv 64 src)
                  s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab (bv_unsigned sp + -160) level MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY
                  errv j0 j1) as H1.
    rewrite !unsigned_lit in H1 by lia. rewrite ZcLift.d_blocks_sdb, sdb_sched, sdb_alloc, sdb_cfg in H1.
    assert (RCR1 : rclient_range (LB ++ []) (bv_unsigned sp + -160) (bv_unsigned sp + -160) ZdStmtDP.ZSTRM_SIZE) by (left; lia).
    assert (PLC1 : (exists b, In b LB /\ blk_addr b <= bv_unsigned sp + -160
                              /\ bv_unsigned sp + -160 + ZdStmtDP.ZSTRM_SIZE <= blk_addr b + blk_size b)
                   \/ (bv_unsigned sp + -160 <= bv_unsigned sp + -160 /\ bv_unsigned sp + -160 + ZdStmtDP.ZSTRM_SIZE <= ab))
      by (right; unfold ZdStmtDP.ZSTRM_SIZE; lia).
    specialize (H1 HP1 I AEF1 ERR1 AUX1 MI1 UR1 ST1 ATL ltac:(unfold ZdStmtDP.ZD_STACK_P, ZcStmtDP.ZC_STACK_P in *; LiaFastL.alia)
                   ltac:(LiaFastL.alia) AB ltac:(clear - SP16; Z.div_mod_to_equations; LiaFastL.alia) TP eq_refl FRM DS32 DAN
                   ltac:(unfold ZdStmtDP.ZD_TICKS, ZcStmtDP.ZC_TICKS in *; LiaFastL.alia) DCF (ids_ok_nil _) ZS1
                   ltac:(clear - SP16; Z.div_mod_to_equations; LiaFastL.alia) ltac:(LiaFastL.alia) RCR1 PLC1
                   ltac:(LiaFastL.alia) ltac:(unfold MAX_WBITS; LiaFastL.alia) ltac:(unfold DEF_MEM_LEVEL; LiaFastL.alia) ltac:(unfold Z_DEFAULT_STRATEGY; LiaFastL.alia)).
    hideH PLC1.
    match type of H1 with implM _ _ _ ?Q _ => set (Q1 := Q) in H1 end.
    match goal with |- implM _ _ _ ?Q _ => set (QT := Q) end.
    (* ---- what the prologue kept ---- *)
    destruct (rcr_side st LB m (bv_unsigned sp) lo dst dlen HP RDST ltac:(lia) ATL ltac:(unfold ZcStmtDP.ZC_STACK_P in LOSP; lia))
      as (DSEP' & DST0').
    assert (DST1 : rw_cells psegs m1 dst [CB (Z.to_nat dlen) junk]).
    { eapply rw_cells_transport; [exact DSTC| exact MU1| exact WM1|]. apply ZcC2LoopP.Forall_disjoint.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      constructor; [| constructor; [| constructor]]; cbn [fst snd];
        [unfold ZcStmtDP.ZC_STACK_P in LOSP; clear - DSEP' LOSP; lia| unfold hide in AP2; clear - AP2; lia]. }
    hideH DSEP'.
    assert (R01 : rpres LB (bv_unsigned sp) (ZcStmtDP.zcX dst dlen dlc 0) m m1).
    { apply (rpres_of_munch_gen _ _ _ m m1 _ MU1 WM1). intros a Ha HC NX. cbn [outside]. split; [| split; [| exact I]].
      - intros Hin. exact (stack_not_client st LB m (bv_unsigned sp) a HP ltac:(lia) HC).
      - intros Hin. apply NX. unfold ZcStmtDP.zcX. right; left. exact Hin. }
    (* ---- the failure tail: deflateInit2_ refused, nothing granted is kept ---- *)
    assert (FAILK : forall r1 d1 stF ms1, Q1 ((None, r1), d1) stF ms1 ->
              implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun _ => ZIface.sret (zr_rc r1, @nil Z, 0)) d1) stF QT ms1).
    { intros r1 d1 stF ms1 POST1. unfold Q1 in POST1. cbv beta iota in POST1.
      destruct POST1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2 & errv' & nb & NL
                         & -> & FRM' & ED1 & TK1 & _ & _ & _ & HP2 & SO2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & PR2 & WR2 & RCR2 & RC1 & -> & ->).
      apply zliftD_ret. ret_pc_lits.
      assert (SAV2 : rw_cells psegs m2 (bv_unsigned sp + -160 + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply rpres_rw_cells; [exact PR2| exact SAV1| left; lia|]. cbn [cells_size csize].
        intros a Ha. unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE, PAEF_BLOCK. intros [X|X]; lia. }
      apply (ZcC2TopP.c2_fail _ m2 FR' fc' _ gp tp t0' t1' t2' _ _ a1' a2' a3' a4' a5' a6' a7' _ _ _ s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
               ra s0 s1 s2 s3 s4 (bv_unsigned sp + -160) (zr_rc r1) SAV2 ltac:(lia) ltac:(lia) RCR2 ltac:(unfold Z_OK in RC1; exact RC1)).
      apply evt_done. unfold QT. cbv beta iota. unfold ZcStmtDP.zc_post. cbn [fst snd].
      replace (bv_unsigned sp + -160 + 160) with (bv_unsigned sp) by ring. rewrite Z_to_bv_bv_unsigned.
      cbn [app] in HP2. rewrite app_nil_r in HP2.
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m2, errv', junk.
      split; [reflexivity|]. split; [exact FRM'|]. split; [exact HP2|]. split; [exact SO2|].
      split; [rewrite ED1; destruct d; reflexivity|].
      split; [rewrite sdb_alloc; unfold ZcStmtDP.ZC_TICKS, ZdStmtDP.ZD_TICKS in *; clear - TK1; lia|].
      split; [apply (aef_cells_eqd m2 d1); [exact AEF2| apply sdb_sched| apply sdb_alloc| apply sdb_cfg]|].
      split; [exact MI2|].
      split.
      { pose proof (stk_of_wr_at_above m2 _ _ WR2 ltac:(lia) ltac:(unfold ZdStmtDP.ZSTRM_SIZE; lia)) as SA.
        pose proof (stk_of_rw_cells psegs m2 _ _ SAV2) as SB. cbn [cells_size csize] in SB. unfold ZdStmtDP.ZSTRM_SIZE in SA.
        replace (bv_unsigned sp + -160 + 112 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))%Z with (bv_unsigned sp) in SB by lia.
        exact (stk_merge psegs m2 lo (bv_unsigned sp + -160) (bv_unsigned sp) ST2
                 (stk_merge psegs m2 _ _ _ SA SB ltac:(lia)) ltac:(lia)). }
      split; [exact ERR2|]. split; [exact AUX2|].
      split; [apply (Z.le_trans _ 0); [apply Z.le_refl| clear - DL; lia]|]. split; [constructor|].
      split.
      { assert (DST2 : rw_cells psegs m2 dst [CB (Z.to_nat dlen) junk]).
        { eapply rpres_rw_cells; [exact PR2| exact DST1| |].
          - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
            destruct RDST as [X|[X|(b & Hb & X1 & X2)]]; [left; lia| right; left; exact X| right; right; exists b; split; [apply in_or_app; left; exact Hb| lia]].
          - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. intros a Ha. unfold hide in DSEP', DSTIMG.
            unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE, PAEF_BLOCK. intros [X|X]; lia. }
        change (rw_cells psegs m2 dst [CB 0 []; CB (Z.to_nat (dlen - 0)) junk]).
        rewrite Z.sub_0_r.
        eapply rw_cells_recast; [exact DST2| | |].
        - destruct DST2 as [[W _] _]. split; [cbn; reflexivity|]. exact W.
        - cbn. reflexivity.
        - cbn. reflexivity. }
      split.
      { eapply rpres_rw_cells; [exact PR2| exact DLC1| |].
        - cbn [cells_size csize]. destruct RDLC as [X|[X|(b & Hb & X1 & X2)]]; [left; lia| right; left; exact X| right; right; exists b; split; [apply in_or_app; left; exact Hb| lia]].
        - cbn [cells_size csize]. intros a Ha. unfold hide in DSEP, DLCIMG.
          unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE, PAEF_BLOCK. intros [X|X]; lia. }
      split; [intros C; exfalso; exact (C eq_refl)|].
      split.
      { eapply rpres_trans; [exact R01|]. eapply rpres_restrict.
        - eapply rpres_weaken; [exact PR2| lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Xa; exact Xa].
        - intros a Ha HC Xa. unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE in Xa. destruct Xa as [Xa|Xa].
          + exfalso. exact (stack_not_client st LB m (bv_unsigned sp) a HP ltac:(lia) HC).
          + unfold ZcStmtDP.zcX. right; right; right. exact Xa. }
      split; [exact RCR2|]. split; [reflexivity|]. lia. }
    (* ---- the ghost runs of deflateInit2_m, by the schedule's five bits; then ONE zliftD from two ---- *)
    pose proof (di_bad_c2 level LV) as Hbad.
    destruct (ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 0) eqn:F0.
    { (* the state block denied: Z_MEM_ERROR, nothing granted *)
      pose proof (ZLogCompress.init_fail0 (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level [] Hbad F0) as E1.
      change (ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 0 []) with (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) in E1.
      eapply (ZcLift.zliftD_seq psegs raw_malloc raw_free req_zc G0
                (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY)
                (fun ri _ => ZIface.sret (zr_rc (snd ri), @nil Z, 0)) (fun hk => compress2_m hk dlen inb level) (sd_blocks d []));
        [rewrite sdb_alloc, sdb_sched, sdb_cfg; exact E1| | rewrite sdb_sched, sdb_cfg; reflexivity| exact H1| ].
      - rewrite sdb_alloc, sdb_sched, sdb_cfg. unfold compress2_m. rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1). cbv beta iota zeta. reflexivity.
      - intros d1 stF ms1 POST1. exact (FAILK _ d1 stF ms1 POST1). }
    pose proof (ZLogCompress.init_granted (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level [] Hbad F0) as HI.
    rewrite app_nil_r in HI.
    change (ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 0 []) with (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) in HI.
    destruct (ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 1 || ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 2
              || ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 3 || ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 4) eqn:F.
    { (* an array block denied: deflateInit2_ frees what it got, Z_MEM_ERROR *)
      rewrite (ZLogCompress.k5_fail (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level F
                 (ZLogCompress.dinit_evs (d_alloc_n d) (d_sched32 d) (d_cfg d))) in HI.
      (* the cleanup's log and result stay abstract (generalize, not clearbody: the kernel unfolds let-bodies) *)
      match type of HI with _ = Prog.MRet ((None, ?R), ZLogCompress.gh _ _ _ 5 ?LL) =>
        revert HI; generalize LL as L5; generalize R as R2; intros R2 L5 HI end.
      (* the second part's run, given in full (an inferred tick unfolds ticks 5 in the kernel) *)
      eapply (ZcLift.zliftD_seq psegs raw_malloc raw_free req_zc G0
                (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY)
                (fun ri _ => ZIface.sret (zr_rc (snd ri), @nil Z, 0)) (fun hk => compress2_m hk dlen inb level) (sd_blocks d [])
                (None, R2) (ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 5 L5) (zr_rc R2, @nil Z, 0)
                (ZLogCompress.tk (d_alloc_n d) 5) []);
        [rewrite sdb_alloc, sdb_sched, sdb_cfg; exact HI| | rewrite sdb_sched, sdb_cfg; reflexivity| exact H1| ].
      - rewrite sdb_alloc, sdb_sched, sdb_cfg. unfold compress2_m. rewrite (ZLogFacts.sbind_run _ _ _ _ _ HI). cbv beta iota zeta. reflexivity.
      - intros d1 stF ms1 POST1. exact (FAILK _ d1 stF ms1 POST1). }
    (* all five granted: the stream, the loop, deflateEnd *)
    apply Bool.orb_false_elim in F as [F F4]. apply Bool.orb_false_elim in F as [F F3]. apply Bool.orb_false_elim in F as [F1 F2].
    rewrite (ZLogCompress.k5_ok (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level F1 F2 F3 F4
               (ZLogCompress.dinit_evs (d_alloc_n d) (d_sched32 d) (d_cfg d))) in HI.
    set (SOK := ZLogCompress.sOK (d_alloc_n d) (mkZCall [] 0 zstrm0) level) in HI.
    set (x0 := mkC2 SOK (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) dlen (ZIface.zlength inb) 0 0 0 [] Z_OK).
    set (X := compress2_loop (Z.to_nat (dlen + ZIface.zlength inb + 2)) inb x0).
    pose proof (ZLogCompress.CI_init (d_alloc_n d) dlen inb level Hbad ltac:(lia)) as C0.
    assert (CX : ZLogCompress.CI (def_blks SOK) dlen X) by (apply ZLogCompress.c2_loop_CI; [exact INBB| exact C0]).
    pose proof (DeflateInv.cf_check _ (proj1 (ZLogCompress.ci_DI _ _ _ CX))) as CHK.
    set (RES := ((if c2_err X =? Z_STREAM_END then Z_OK else c2_err X), List.rev_append (c2_out_rev X) [], zs_total_out (c2_z X))).
    eapply (ZcLift.zliftD_seq psegs raw_malloc raw_free req_zc G0
              (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY)
              (fun _ hk => ZIface.sbind (deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X))) (fun _ => ZIface.sret RES))
              (fun hk => compress2_m hk dlen inb level) (sd_blocks d []) _ _ RES _ (ZLogFacts.dend_frees (c2_s X)));
      [rewrite sdb_alloc, sdb_sched, sdb_cfg; exact HI| | | exact H1| ].
    - rewrite sdb_alloc, sdb_sched, sdb_cfg. unfold compress2_m. rewrite (ZLogFacts.sbind_run _ _ _ _ _ HI). cbv beta iota zeta.
      rewrite (ZLogFacts.sbind_run _ _ _ _ _ (ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)).
      reflexivity.
    - rewrite sdb_sched, sdb_cfg.
      rewrite (ZLogFacts.sbind_run _ _ _ _ _ (ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)).
      cbn [zg_tick zg_sched32 zg_cfg zg_log ZIface.sret]. rewrite app_nil_r. reflexivity.
    - intros d1 stS ms1 POST1. unfold Q1 in POST1. cbv beta iota in POST1.
      destruct POST1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2 & errv' & nb & NL
                         & -> & FRM' & ED1 & TK1 & IDS1 & ND1 & LBR1 & HP2 & SO2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & PR2 & WR2 & RCR2
                         & RC0 & PERM & SREP & GZ0).
      rewrite RC0. ret_pc_lits. rewrite !app_nil_r in ED1, HP2, SREP.
      pose proof (SREP (fun _ => None)) as SR2. rewrite ?app_nil_r in SR2.
      (* ---- the caller's facts at m2 ---- *)
      assert (RSRC0 : rclient_range LB (bv_unsigned sp) src (zlength inb)).
      { pose proof (ZcC2LoopP.rclient_range_sub _ _ _ _ 1 (zlength inb) RSRC ltac:(lia) ltac:(apply zlength_nonneg) ltac:(lia)) as R.
        replace (src - 1 + 1) with src in R by ring. exact R. }
      destruct (rcr_side st LB m (bv_unsigned sp) lo src (zlength inb) HP RSRC0 ltac:(apply zlength_nonneg) ATL ltac:(lia))
        as (SSEP & _).
      hideH SSEP.
      assert (SAV2 : rw_cells psegs m2 (bv_unsigned sp + -160 + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply rpres_rw_cells; [exact PR2| exact SAV1| left; lia|]. cbn [cells_size csize].
        intros a Ha. unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE, PAEF_BLOCK. intros [X0|X0]; lia. }
      assert (DST2 : rw_cells psegs m2 dst [CB (Z.to_nat dlen) junk]).
      { eapply rpres_rw_cells; [exact PR2| exact DST1| |]; cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia.
        - apply (rcr_weaken _ _ _ _ _ _ RDST). lia.
        - intros a Ha. unfold hide in DSEP', DSTIMG. unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE, PAEF_BLOCK. intros [X0|X0]; lia. }
      assert (DLC2 : rw_cells psegs m2 dlc [C8 (Z_to_bv 64 0)]).
      { eapply rpres_rw_cells; [exact PR2| exact DLC1| |]; cbn [cells_size csize].
        - apply (rcr_weaken _ _ _ _ _ _ RDLC). lia.
        - intros a Ha. unfold hide in DSEP, DLCIMG. unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE, PAEF_BLOCK. intros [X0|X0]; lia. }
      assert (INB1 : bytes_at psegs m1 src (to_bytes inb)).
      { eapply bytes_at_transport; [exact INB| exact MU1|]. unfold to_bytes. rewrite length_map. unfold hide in SSEP, AP3.
        apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor; [| constructor]]; cbn [fst snd]; unfold zlength in *; lia. }
      assert (INB2 : bytes_at psegs m2 src (to_bytes inb)).
      { eapply rpres_bytes_at; [exact PR2| exact INB1| |]; unfold to_bytes; rewrite length_map.
        - apply (rcr_weaken _ _ _ _ _ _ RSRC0). lia.
        - intros a Ha. unfold hide in SSEP, SRCIMG. unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE, PAEF_BLOCK. unfold zlength in *.
          intros [X0|X0]; lia. }
      assert (UR2 : DP.Tr2.ArmStmtP.prelro_cells0 m2).
      { apply (urelro_rpres _ _ _ m1 m2 UR1 PR2). intros a Ha. unfold DP.RDriver_iface.PRELRO_LO, DP.RDriver_iface.PRELRO_HI in Ha.
        unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE, PAEF_BLOCK. intros [X0|X0]; lia. }
      assert (R12 : rpres LB (bv_unsigned sp) (ZcStmtDP.zcX dst dlen dlc 0) m1 m2).
      { eapply rpres_restrict.
        - eapply rpres_weaken; [exact PR2| lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Xa; exact Xa].
        - intros a Ha HC Xa. unfold ZcHkStmtP.zdcX, ZdStmtDP.ZSTRM_SIZE in Xa. destruct Xa as [Xa|Xa].
          + exfalso. exact (stack_not_client st LB m (bv_unsigned sp) a HP ltac:(lia) HC).
          + unfold ZcStmtDP.zcX. right; right; right. exact Xa. }
      (* ---- the cursors (+0x64 .. +0xa4) ---- *)
      match goal with |- implM _ ?C _ ?Q _ => refine (implM_evt psegs C stS Q (fun ms => implM psegs C stS Q ms) _ _ (fun ms' H => H)) end.
      destruct (cur_hk _ _ _ _ _ _ _ SR2) as (ni & ai & no & ao & CUR2).
      change (Z_to_bv 64 Z_OK) with (Z_to_bv 64 0).
      apply (ZcC2TopP.c2_ok0 _ m2 FR' fc' _ gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' ni ai no ao
               (bv_unsigned sp + -160) dlc (zlength inb) dst src dlen MI2 CUR2).
      intros m3 a1'' MI3 MU3 WM3 CUR3.
      set (W3 := [(bv_unsigned sp + -160, bv_unsigned sp + -160 + 12); (bv_unsigned sp + -160 + 24, bv_unsigned sp + -160 + 36)]) in MU3.
      assert (W3OUT : ZcC2LoopP.wout W3).
      { unfold ZcC2LoopP.wout, W3. constructor; [| constructor; [| constructor]]; cbn [fst snd]; right; lia. }
      assert (W3D : forall A n, (bv_unsigned sp <= A \/ A + n <= lo) -> disjoint_from W3 A n).
      { intros A n HA0. apply ZcC2LoopP.Forall_disjoint. unfold W3. constructor; [| constructor; [| constructor]]; cbn [fst snd]; lia. }
      (* ---- the loop's entry facts at m3 ---- *)
      assert (SR3 : ZdRepP.srep_def_h ZRepP.HK_ZC m3 (bmap nb NL) (fun _ => None) (bv_unsigned sp + -160)
                      (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) SOK).
      { apply (ZdLawsHkP.curf_hkP ZRepP.HK_ZC m2 m3 _ _ _ _ _ ltac:(cbn; lia) SR2).
        - intros a Ha. destruct Ha as [(Hs & Hc)|(b & blk & Hb & Lb & Hr)].
          + unfold DP.Tr2.LibRepP.fp_strm, DslZlib.SIZEOF_z_stream in Hs. cbn in Hs. unfold ZRepLawsP.cur_ivlP in Hc.
            apply MU3. rewrite wa_unsigned by lia. unfold W3. cbn [outside]. split; [| split; [| exact I]]; lia.
          + pose proof (bmap_In _ _ _ _ Lb) as INNL.
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP2 (in_or_app _ _ _ (or_intror INNL))) as (B0 & _ & _ & B4 & _).
            apply MU3. rewrite wa_unsigned by lia. unfold W3. cbn [outside]. split; [| split; [| exact I]]; lia.
        - exists (Z_to_bv 64 src), (Z_to_bv 64 0), (Z_to_bv 64 dst), (Z_to_bv 64 0). exact CUR3. }
      assert (DST3 : rw_cells psegs m3 dst [CB (Z.to_nat dlen) junk]).
      { eapply rw_cells_transport; [exact DST2| exact MU3| exact WM3|]. apply W3D. cbn [cells_size csize].
        rewrite Nat.add_0_r, Z2Nat.id by lia. unfold hide in DSEP'. lia. }
      assert (DLC3 : rw_cells psegs m3 dlc [C8 (Z_to_bv 64 0)]).
      { eapply rw_cells_transport; [exact DLC2| exact MU3| exact WM3|]. apply W3D. cbn [cells_size csize]. unfold hide in DSEP. lia. }
      assert (INB3 : bytes_at psegs m3 src (to_bytes inb)).
      { eapply bytes_at_transport; [exact INB2| exact MU3|]. apply W3D. unfold to_bytes; rewrite length_map.
        unfold hide in SSEP. unfold zlength in SSEP. lia. }
      assert (FRB3 : rw_cells psegs m3 (bv_unsigned sp + -160 + 112) [CB 48 (cells_bytes [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])]).
      { eapply rw_cells_recast.
        - eapply rw_cells_transport; [exact SAV2| exact MU3| exact WM3|]. apply ZcC2LoopP.Forall_disjoint. unfold W3.
          cbn [cells_size csize]. constructor; [| constructor; [| constructor]]; cbn [fst snd]; lia.
        - split; [cbn; reflexivity| exact I].
        - cbn. rewrite ?app_nil_r. reflexivity.
        - reflexivity. }
      assert (WR3 : wr_at psegs m3 (bv_unsigned sp + -160) 112) by exact (wr_at_transport psegs m2 m3 _ _ WR2 WM3).
      assert (HP3 : RHEAP stS (LB ++ NL) m3).
      { eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. unfold W3.
        constructor; [| constructor; [| constructor]]; left; cbn [fst]; lia. }
      assert (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d1) by exact (ZcC2LoopP.aef_cells_frame_out m2 m3 _ d1 AEF2 MU3 WM3 W3OUT).
      assert (UR3 : DP.Tr2.ArmStmtP.prelro_cells0 m3) by exact (ZcC2LoopP.urelro_frame_out m2 m3 _ UR2 MU3 W3OUT).
      assert (ERR3 : rw_cells psegs m3 RERRNO [C4 errv']).
      { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR2| exact MU3| exact WM3| exact W3OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
      assert (AUX3 : rauxv_ok m3 ab).
      { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL, W3.
        apply Forall_cons; [cbn [fst snd]; split; [lia| right; lia]|]. apply Forall_cons; [cbn [fst snd]; split; [lia| right; lia]|]. apply Forall_nil. }
      assert (ST3 : stk psegs m3 lo (bv_unsigned sp + -160)) by exact (DP.U2Kit.stk_wmono m2 m3 lo _ ST2 ltac:(lia) WM3).
      assert (R23 : rpres LB (bv_unsigned sp) (ZcStmtDP.zcX dst dlen dlc 0) m2 m3).
      { apply (rpres_of_munch_gen _ _ _ m2 m3 _ MU3 WM3). intros a Ha HC NX. unfold W3. cbn [outside].
        split; [| split; [| exact I]]; intros Hin; exact (stack_not_client st LB m (bv_unsigned sp) a HP ltac:(lia) HC). }
      assert (BLKX : forall b blk, bmap nb NL b = Some blk -> In blk (LB ++ NL) /\ ~ In blk LB).
      { intros b blk Hb. pose proof (bmap_In _ _ _ _ Hb) as INNL. split; [apply in_or_app; right; exact INNL|].
        intros INLB. pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND. rewrite map_app in ND.
        exact (nodup_app_both _ _ _ ND (in_map _ _ _ INLB) (in_map _ _ _ INNL)). }
      assert (DSP : rw_cells psegs m3 dst ([CB 0 []] ++ [CB (Z.to_nat dlen) junk])).
      { eapply rw_cells_recast; [exact DST3| | |].
        - destruct DST3 as [[W _] _]. split; [cbn; reflexivity|]. exact W.
        - cbn. reflexivity.
        - cbn. reflexivity. }
      apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m3 dst _ _)) in DSP. destruct DSP as [DS0 DS1].
      (* ---- the loop ---- *)
      apply (ZcC2LoopP.c2_loop0 DEF inb src dst dlen dlc LB (LB ++ NL) (bmap nb NL) stS d1 lo (bv_unsigned sp + -160) (bv_unsigned sp) ab
               errv' m (cells_bytes [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) (def_blks SOK)
               ltac:(ring) ATL ltac:(unfold ZdStmtDP.ZD_STACK_P; lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia) SPAB AB INBB INL SRC0
               DL DST0 DSTIMG DSTAB RSRC SRCAB RDST1 RDLC AP1' AP2 (fun blk H => in_or_app _ _ _ (or_introl H)) BLKX
               (Z.to_nat (dlen + ZIface.zlength inb + 2)) _ x0 m3 FR' fc' _ gp tp t0' t1' t2' (Z_to_bv 64 0) a1'' a2' a3' a4' a5' a6' a7'
               s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6').
      + unfold ZcC2LoopP.c2M, x0. cbn [c2_avail_in c2_sourceLen c2_avail_out c2_left]. unfold ZIface.zlength in *.
        rewrite Z2Nat.id by lia. lia.
      + exact C0.
      + unfold x0, SOK, ZLogCompress.sOK. cbn [c2_s]. apply ZcHwlU.HWL_LM.
      + unfold ZcC2LoopP.c2_book, ZcC2LoopP.c2_out, x0. cbn. unfold ZIface.zlength, zlength.
        repeat split; try lia; try (left; reflexivity); try constructor.
      + unfold ZcC2LoopP.c2_mem, ZcC2LoopP.c2_out, x0. cbn [c2_s c2_z c2_in_pos c2_avail_in c2_avail_out c2_out_rev List.rev_append].
        refine (conj SR3 (conj _ (conj DS0 (conj _ (conj MI3 (conj ST3 (conj UR3 (conj INB3 (conj FRB3 (conj WR3 (conj DLC3
                  (conj HP3 (conj AEF3 (conj ERR3 (conj AUX3 (conj _ _)))))))))))))))).
        * replace (zlength (@nil Z)) with 0 by reflexivity. rewrite !Z.add_0_r. exact CUR3.
        * exists junk. replace (zlength (@nil Z)) with 0 by reflexivity. rewrite Z.sub_0_r. cbn [cells_size csize] in DS1.
          change (dst + Z.of_nat (0 + 0)) with (dst + 0) in DS1. rewrite Z.add_0_r in DS1. rewrite Z.add_0_r. exact DS1.
        * eapply rpres_trans; [exact R01|]. eapply rpres_trans; [exact R12| exact R23].
        * (* E7.0f: HDRP of deflateInit2_'s state *) unfold SOK, ZLogCompress.sOK. apply ZcC2LoopP.hdrp_LM.
      + exact FRM'.
      + reflexivity.
      + (* ---- the loop's exit (+0xf4): *destLen = total_out, then deflateEnd ---- *)
        unfold ZcC2LoopP.c2_X. fold X.
        intros mY fcY raY t0Y t1Y t2Y a1Y a2Y a3Y a4Y a5Y a6Y a7Y t3Y t4Y t5Y t6Y BKY MMY FRMY ERRY ENOK.
        destruct MMY as (SRY & CURY & OUTY & (junkY & RESTY) & MIY & STY & URY & INBY & FRBY & WRY & DLCY & HPY & AEFY & ERRvY & AUXY & PRY & HDY).
        (* zlib 1.4: *destLen = next_out - dest: the next_out cell of the cursors, and the model's total_out is that
           length (ci_tot) *)
        assert (TOTE : zs_total_out (c2_z X) = zlength (ZcC2LoopP.c2_out X)).
        { pose proof (ZLogCompress.ci_tot _ _ _ CX ltac:(lia)) as TOT. rewrite TOT.
          unfold ZcC2LoopP.c2_out. rewrite ZcC2LoopP.zlength_rev_append_Z. unfold ZIface.zlength, zlength. cbn. lia. }
        pose proof CURY as (_ & _ & CNOY & _).
        apply (ZcC2TopP.c2_exit _ mY FR' fcY raY gp tp t0Y t1Y t2Y a1Y a2Y a3Y a4Y a5Y a6Y a7Y (Z_to_bv 64 (c2_sourceLen X))
                 (Z_to_bv 64 (c2_left X)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3Y t4Y t5Y t6Y (bv_unsigned sp + -160) dlc dst
                 (c2_err X) (zlength (ZcC2LoopP.c2_out X)) MIY CNOY DLCY).
        intros m4 a1Z MI4 MU4 WM4 DLC4. rewrite <- TOTE in DLC4. apply evt_done.
        assert (W4OUT : ZcC2LoopP.wout [(dlc, dlc + 8)]).
        { unfold ZcC2LoopP.wout. constructor; [| constructor]. cbn [fst snd]. unfold hide in DLCIMG. exact DLCIMG. }
        assert (DB1 : d_blocks d1 = nb) by (rewrite ED1, sda_blocks; destruct d; reflexivity).
        assert (SR4 : ZdRepP.srep_def_h ZRepP.HK_ZC m4 (bmap (d_blocks d1) NL) (fun _ => None) (bv_unsigned sp + -160) (c2_z X) (c2_s X)).
        { rewrite DB1. apply (srep_agree ZRepP.HK_ZC mY m4 _ _ _ _ _ ltac:(cbn; lia) SRY).
          intros a Ha. apply MU4. unfold hide in DSEP.
          destruct Ha as [Hs|(b & blk & Hb & Lb & Hr)].
          - unfold DP.Tr2.LibRepP.fp_strm, DslZlib.SIZEOF_z_stream in Hs. cbn in Hs.
            rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I]. lia.
          - pose proof (bmap_In _ _ _ _ Lb) as INNL.
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HPY (in_or_app _ _ _ (or_intror INNL))) as (B0 & _ & _ & B4 & _).
            pose proof (rcr_apart_new stS LB NL mY (bv_unsigned sp) dlc 8 blk HPY RDLC ltac:(lia) INNL) as AP.
            rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I]. lia. }
        assert (HP4 : RHEAP stS (LB ++ NL) m4).
        { eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HPY| exact MU4| exact WM4|].
          constructor; [| constructor]. exact (@rcr_write_ok rc (LB ++ NL) (bv_unsigned sp) dlc 8 (rcr_weaken LB NL _ _ dlc 8 RDLC (Z.le_refl _)) ltac:(lia)). }
        assert (LBR4 : lbl_rel (d_blocks d1) NL) by (rewrite DB1; exact LBR1).
        assert (ND4 : List.NoDup (map fst (d_blocks d1))) by (rewrite DB1; exact ND1).
        assert (ERR4 : rw_cells psegs m4 RERRNO [C4 errv']).
        { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERRvY| exact MU4| exact WM4| exact W4OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
        assert (AUX4 : rauxv_ok m4 ab).
        { eapply rauxv_ok_frame; [exact AUXY| exact MU4| exact WM4|]. unfold RAUXV_CELL. unfold hide in DLCIMG.
          apply Forall_cons; [cbn [fst snd]; split; lia| apply Forall_nil]. }
        assert (ST4 : stk psegs m4 lo (bv_unsigned sp + -160)) by exact (DP.U2Kit.stk_wmono mY m4 lo _ STY ltac:(lia) WM4).
        (* ---- deflateEnd (HK_ZC), then compress2's rc and the epilogue ---- *)
        pose proof (DEND d1 stS LB NL m4 (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x124))) (Z_to_bv 64 (bv_unsigned sp + -160)) gp tp
                      t0Y t1Y t2Y (Z_to_bv 64 (c2_err X)) (Z_to_bv 64 dst) a1Z
                      a2Y a3Y a4Y a5Y a6Y a7Y (Z_to_bv 64 (c2_sourceLen X)) (Z_to_bv 64 (c2_left X)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11
                      t3Y t4Y t5Y t6Y FR' fcY lo ab errv' (fun _ => None) (c2_s X) (c2_z X) (bv_unsigned sp + -160)) as H1E.
        rewrite !unsigned_lit in H1E by lia.
        specialize (H1E SR4 HP4 LBR4 ND4 ERR4 AUX4 MI4 ST4 ATL ltac:(unfold ZdEndWalk1P.DE_STACK_P; LiaFastL.alia) ltac:(LiaFastL.alia) AB TP eq_refl FRMY
                        ltac:(left; LiaFastL.alia) ltac:(unfold ZdStmtDP.ZSTRM_SIZE; LiaFastL.alia) ltac:(right; LiaFastL.alia)).
        eapply (ZcLift.zliftD_seq psegs raw_malloc raw_free req_zc G0
                  (fun hk => deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X)))
                  (fun _ _ => ZIface.sret RES)
                  (fun hk => ZIface.sbind (deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X))) (fun _ => ZIface.sret RES))
                  d1 _ _ RES (d_alloc_n d1) []);
          [exact (ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)| | reflexivity| exact H1E| ].
        * rewrite (ZLogFacts.sbind_run _ _ _ _ _ (ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)).
          reflexivity.
        * intros dE sE msE POSTE. cbv beta iota in POSTE.
          destruct POSTE as (t0E & t1E & t2E & a1E & a2E & a3E & a4E & a5E & a6E & a7E & t3E & t4E & t5E & t6E & fcE & m5
                             & -> & FRME & EZR & EDE & HP5 & SO5 & MI5 & ST5 & ERR5 & AUX5 & SC5 & PR5).
          apply zliftD_ret. ret_pc_lits.
          (* ST5 / PR5 already read sp - 160 (H1E was rewritten) *)
          (* the saved registers, at m5 *)
          assert (SAV4 : rw_cells psegs m4 (bv_unsigned sp + -160 + 112) [CB 48 (cells_bytes [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])]).
          { eapply rw_cells_transport; [exact FRBY| exact MU4| exact WM4|]. apply ZcC2LoopP.Forall_disjoint.
            constructor; [| constructor]. cbn [fst snd cells_size csize]. unfold hide in DSEP. lia. }
          assert (SAV5' : rw_cells psegs m5 (bv_unsigned sp + -160 + 112) [CB 48 (cells_bytes [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])]).
          { eapply rpres_rw_cells; [exact PR5| exact SAV4| left; lia|]. cbn [cells_size csize]. intros a Ha. lia. }
          assert (SAV5 : rw_cells psegs m5 (bv_unsigned sp + -160 + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { eapply rw_cells_recast; [exact SAV5'| cbn; tauto| cbn; rewrite ?app_nil_r; reflexivity| reflexivity]. }
          apply (ZcC2TopP.c2_endpost _ m5 FR' fcE _ gp tp t0E t1E t2E _ _ a1E a2E a3E a4E a5E a6E a7E _ _ _ s5 s6 s7 s8 s9 s10 s11
                   t3E t4E t5E t6E ra s0 s1 s2 s3 s4 (bv_unsigned sp + -160) (c2_err X) SAV5 ltac:(lia) ltac:(lia) ERRY).
          intros a0' ->. apply evt_done.
          (* ---- compress2's post ---- *)
          unfold QT, RES. cbv beta iota. unfold ZcStmtDP.zc_post. cbn [fst snd].
          replace (bv_unsigned sp + -160 + 160) with (bv_unsigned sp) by ring. rewrite Z_to_bv_bv_unsigned.
          pose proof BKY as (BK1 & BK2 & BK3 & BK4 & BK5 & BK6 & BK7 & BK8 & BK9 & BK10).
          assert (PERMF : Permutation (ZdEndWalk1U.de_frees (c2_s X)) (map fst nb)).
          { rewrite de_frees_rev, (ZLogCompress.ci_blks _ _ _ CX).
            etransitivity; [apply Permutation_sym, Permutation_rev| apply Permutation_sym; exact PERM]. }
          destruct (rems_all _ _ _ LBR1 ND1 PERMF) as [LR0 BR0].
          rewrite DB1, LR0, app_nil_r in HP5. rewrite DB1, LR0, app_nil_r in PR5.
          rewrite DB1, BR0 in EDE.
          (* the dest cells at m5 *)
          assert (OUT4 : rw_cells psegs m4 dst ([CB (length (ZcC2LoopP.c2_out X)) (to_bytes (ZcC2LoopP.c2_out X))]
                                               ++ [CB (Z.to_nat (dlen - zlength (ZcC2LoopP.c2_out X))) junkY])).
          { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m4 dst _ _)). cbn [cells_size csize].
            assert (ZO : 0 <= zlength (ZcC2LoopP.c2_out X)) by apply zlength_nonneg.
            unfold hide in AP2. split.
            - eapply rw_cells_transport; [exact OUTY| exact MU4| exact WM4|]. apply ZcC2LoopP.Forall_disjoint.
              constructor; [| constructor]. cbn [fst snd cells_size csize]. unfold zlength in *. lia.
            - replace (dst + Z.of_nat (length (ZcC2LoopP.c2_out X) + 0)) with (dst + zlength (ZcC2LoopP.c2_out X))
                by (unfold zlength; rewrite Nat.add_0_r; ring).
              eapply rw_cells_transport; [exact RESTY| exact MU4| exact WM4|]. apply ZcC2LoopP.Forall_disjoint.
              constructor; [| constructor]. cbn [fst snd cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. lia. }
          assert (OUT5 : rw_cells psegs m5 dst ([CB (length (ZcC2LoopP.c2_out X)) (to_bytes (ZcC2LoopP.c2_out X))]
                                               ++ [CB (Z.to_nat (dlen - zlength (ZcC2LoopP.c2_out X))) junkY])).
          { eapply rpres_rw_cells; [exact PR5| exact OUT4| |].
            - assert (CS : Z.of_nat (cells_size ([CB (length (ZcC2LoopP.c2_out X)) (to_bytes (ZcC2LoopP.c2_out X))]
                                               ++ [CB (Z.to_nat (dlen - zlength (ZcC2LoopP.c2_out X))) junkY])) = dlen).
              { cbn [cells_size csize app]. unfold zlength in *. rewrite Nat.add_0_r. lia. }
              rewrite CS. apply (rcr_lower _ _ _ _ _ RDST). lia.
            - intros a Ha. unfold hide in DSEP'.
              assert (CS : Z.of_nat (cells_size ([CB (length (ZcC2LoopP.c2_out X)) (to_bytes (ZcC2LoopP.c2_out X))]
                                               ++ [CB (Z.to_nat (dlen - zlength (ZcC2LoopP.c2_out X))) junkY])) = dlen).
              { cbn [cells_size csize app]. unfold zlength in *. rewrite Nat.add_0_r. lia. }
              rewrite CS in Ha. cbv beta. clear - Ha DSEP' LOS. lia. }
          assert (DLC5 : rw_cells psegs m5 dlc [C8 (Z_to_bv 64 (zs_total_out (c2_z X)))]).
          { eapply rpres_rw_cells; [exact PR5| exact DLC4| apply (rcr_lower _ _ _ _ _ RDLC); lia|].
            cbn [cells_size csize]. intros a Ha. unfold hide in DSEP. lia. }
          assert (WR5 : wr_at psegs m5 (bv_unsigned sp + -160) 112).
          { pose proof (wr_at_transport psegs mY m4 _ _ WRY WM4) as (W0 & W1 & W). split; [lia|]. split; [lia|]. intros i Hi.
            destruct (Z_lt_dec i 56) as [I1|I1]; [| destruct (Z_lt_dec i 64) as [I2|I2]].
            - destruct (PR5 (bv_unsigned sp + -160 + i) ltac:(lia) ltac:(left; lia) ltac:(cbv beta; lia)) as [_ WW]. exact (WW (W i Hi)).
            - destruct SC5 as [_ (_ & _ & WC)]. pose proof (WC (i - 56) ltac:(cbn; lia)) as Wc.
              replace (bv_unsigned sp + -160 + 56 + (i - 56)) with (bv_unsigned sp + -160 + i) in Wc by ring. exact Wc.
            - destruct (PR5 (bv_unsigned sp + -160 + i) ltac:(lia) ltac:(left; lia) ltac:(cbv beta; lia)) as [_ WW]. exact (WW (W i Hi)). }
          exists t0E, t1E, t2E, a1E, a2E, a3E, a4E, a5E, a6E, a7E, t3E, t4E, t5E, t6E, FR', fcE, m5, errv', junkY.
          split; [reflexivity|]. split; [exact FRME|]. split; [exact HP5|]. split; [rewrite SO5; exact SO2|].
          split; [rewrite EDE, ED1; destruct d; reflexivity|].
          split; [rewrite sdb_alloc, EDE, sda_alloc; unfold ZcStmtDP.ZC_TICKS, ZdStmtDP.ZD_TICKS in *; clear - TK1; lia|].
          split.
          { apply (aef_cells_eqd m5 d1).
            - eapply (aef_cells_rpres _ _ _ m4 m5 d1); [| exact PR5| intros a Ha; unfold PAEF_EXT, PAEF_BLOCK in Ha; cbv beta; lia].
              exact (ZcC2LoopP.aef_cells_frame_out mY m4 _ d1 AEFY MU4 WM4 W4OUT).
            - rewrite sdb_sched, EDE, sda_sched, sdb_sched. reflexivity.
            - rewrite sdb_alloc, EDE, sda_alloc. reflexivity.
            - rewrite sdb_cfg, EDE, sda_cfg, sdb_cfg. reflexivity. }
          split; [exact MI5|].
          split.
          { pose proof (stk_of_wr_at_above m5 _ _ WR5 ltac:(lia) ltac:(lia)) as SA.
            pose proof (stk_of_rw_cells psegs m5 _ _ SAV5) as SB. cbn [cells_size csize] in SB.
            replace (bv_unsigned sp + -160 + 112 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))%Z with (bv_unsigned sp) in SB by lia.
            exact (stk_merge psegs m5 lo (bv_unsigned sp + -160) (bv_unsigned sp) ST5
                     (stk_merge psegs m5 _ _ _ SA SB ltac:(lia)) ltac:(lia)). }
          split; [exact ERR5|]. split; [exact AUX5|].
          split; [unfold zlength in *; unfold ZcC2LoopP.c2_out in BK7, BK10; lia|].
          split; [exact BK10|].
          split; [exact OUT5|].
          split; [exact DLC5|].
          split; [intros C; exfalso; exact (C eq_refl)|].
          split.
          { eapply rpres_trans; [exact PRY|]. eapply rpres_trans.
            - apply (rpres_of_munch_gen _ _ _ mY m4 _ MU4 WM4). intros a Ha HC NX. cbn [outside]. split; [| exact I].
              intros Hin. apply NX. unfold ZcStmtDP.zcX. right; left. exact Hin.
            - eapply rpres_restrict.
              + eapply rpres_weaken; [exact PR5| lia| intros b Hb; exact Hb| intros a Xa; exact Xa].
              + intros a Ha HC Xa. cbv beta in Xa. exfalso. exact (stack_not_client st LB m (bv_unsigned sp) a HP ltac:(lia) HC). }
          split; [destruct (c2_err X =? Z_STREAM_END); unfold Z_OK; lia|].
          split.
          { pose proof (ZLogCompress.ci_tot _ _ _ CX ltac:(lia)) as TOT. rewrite TOT.
            change (ZIface.zlength (c2_out_rev X) = zlength (ZcC2LoopP.c2_out X)).
            unfold ZcC2LoopP.c2_out. rewrite ZcC2LoopP.zlength_rev_append_Z. unfold ZIface.zlength, zlength. cbn. lia. }
          lia.
  Qed.

  (* zlib 1.4 (      ,           ): compress2 is a 32-byte wrapper over compress2_z (ZcC2TopP.c2w_pro / c2w_epi):
     it copies *destLen into its own frame word at sp - 24, calls compress2_z on that word, and copies it back.
     ZcStmtDP.compress2_stmtP (the statement the arms take, unchanged) from the inner statement above: the inner
     call runs at sp - 32 with the length cell at sp - 24, a stack word above its own sp. *)
  (* zlib 1.4 (      ,           ): the disjunctive premises stay hidden in the two wrapper proofs below ([hide]): a
     `lia` that sees all nine case-splits on every one (512 ways; this text took about 800 s, nearly all of it in the
     wrappers). lw1 / lw3 open the named ones for ONE arithmetic goal. *)
  Ltac unhideW H X := pose proof H as X; unfold hide in X.
  Ltac lw1 H := let X := fresh "UH" in unhideW H X; LiaFastL.alia.
  Ltac lw3 H1 H2 H3 :=
    let X := fresh "UH" in let Y := fresh "UH" in let Z := fresh "UH" in unhideW H1 X; unhideW H2 Y; unhideW H3 Z; LiaFastL.alia.

  Theorem compress2_proof : ZcStmtDP.compress2_stmtP.
  Proof.
    unfold ZcStmtDP.compress2_stmtP, ZcStmtDP.P_COMPRESS2.
    intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab dst dlc src dlen level inb junk errv
           HP AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RA2 FRM DS32 DAN DAT DCF
           INB INBB INL SRC0 DSTC DL DST0 DLC DLC8 LV RSRC RDST1 RDLC AP1 AP2 AP3 UR DSTIMG DLCIMG SRCIMG DSTAB DLCAB SRCAB.
    pose proof (@ATOP_lo rc) as AL. unfold ZcStmtDP.ZC_STACK_P in LOSP.
    hideH AP1. hideH AP2. hideH AP3. hideH DSTIMG. hideH DLCIMG. hideH SRCIMG.
    assert (INL0 : 0 <= zlength inb) by apply zlength_nonneg.   (* stated with THIS text's zlength (Prelim's); the lemma is ZIface's *)
    destruct (rcr_side st LB m (bv_unsigned sp) lo dlc 8 HP RDLC ltac:(lia) ATL ltac:(lia)) as (DSEP & DLC0). hideH DSEP.
    destruct (rcr_side st LB m (bv_unsigned sp) lo (src - 1) (zlength inb + 1) HP RSRC ltac:(lia) ATL ltac:(lia)) as (SSEP & _). hideH SSEP.
    destruct (rcr_side st LB m (bv_unsigned sp) lo (dst - 1) (dlen + 1) HP RDST1 ltac:(lia) ATL ltac:(lia)) as (TSEP & _). hideH TSEP.
    (* the wrapper's prologue, to compress2_z's entry *)
    match goal with |- implM _ ?C _ ?Q _ => refine (implM_evt psegs C st Q (fun ms => implM psegs C st Q ms) _ _ (fun ms' H => H)) end.
    apply (ZcC2TopP.c2w_pro _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb))
             (Z_to_bv 64 level) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen MI ST ltac:(lia) SP16 ltac:(lia)
             DLC DLC0 DLC8 ltac:(lia) DSEP).
    intros m1 j0 MI1 ST1 FR1 DLC1 MU1 WM1. apply evt_done.
    (* ---- the caller's facts at m1: the prologue wrote its frame only ---- *)
    assert (W1OUT : ZcC2LoopP.wout [(bv_unsigned sp + -32, bv_unsigned sp)]).
    { unfold ZcC2LoopP.wout. constructor; [| constructor]. cbn [fst snd]. right. lia. }
    assert (HP1 : RHEAP st LB m1).
    { eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [| constructor]. left. cbn [fst]. lia. }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d) by exact (ZcC2LoopP.aef_cells_frame_out m m1 _ d AEF MU1 WM1 W1OUT).
    assert (UR1 : DP.Tr2.ArmStmtP.prelro_cells0 m1) by exact (ZcC2LoopP.urelro_frame_out m m1 _ UR MU1 W1OUT).
    assert (ERR1 : rw_cells psegs m1 RERRNO [C4 errv]).
    { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR| exact MU1| exact WM1| exact W1OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX1 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL.
      constructor; [| constructor]. cbn [fst snd]. split; [lia|]. right; lia. }
    assert (INB1 : bytes_at psegs m1 src (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB| exact MU1|]. unfold to_bytes. rewrite length_map.
      apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. unfold zlength in *. lw1 SSEP. }
    assert (DST1 : rw_cells psegs m1 dst [CB (Z.to_nat dlen) junk]).
    { eapply rw_cells_transport; [exact DSTC| exact MU1| exact WM1|]. apply ZcC2LoopP.Forall_disjoint.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      constructor; [| constructor]. cbn [fst snd]. lw1 TSEP. }
    (* the wrapper's frame, in its three parts *)
    pose proof FR1 as FRS.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 _ [CB 8 j0] [C8 (Z_to_bv 64 dlen); C8 s0; C8 ra])) in FRS.
    destruct FRS as [FJ1 FRS].
    match type of FRS with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) in FRS by (cbn; lia) end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 _ [C8 (Z_to_bv 64 dlen)] [C8 s0; C8 ra])) in FRS.
    destruct FRS as [FD1 FS1].
    match type of FS1 with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -16) in FS1 by (cbn; lia) end.
    (* ---- the inner call ---- *)
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof (compress2z_proof d st LB m1 (Z_to_bv 64 (addr! (AddrP.f_compress2 + 0x20))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp
                  t0 t1 t2 (Z_to_bv 64 dlc) s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                  lo ab dst (bv_unsigned sp + -24) src dlen level inb junk errv) as INNER.
    rewrite !USP in INNER.
    eapply implM_post_evt.
    - (*               speed, as          's ZcU2MainP: the inner call's premises in four sentences by kind (    ; the
         same alternatives as one `first`, any order) *)
      apply INNER; clear INNER;
        try first [ exact HP1 | exact AEF1 | exact ERR1 | exact AUX1 | exact MI1 | exact ST1 | exact ATL | exact AB | exact TP | exact FRM
              | exact DS32 | exact DAN | exact DAT | exact DCF | exact INB1 | exact INBB | exact INL | exact SRC0 | exact DST1
              | exact DL | exact DST0 | exact FD1 | exact LV | exact AP1 | exact UR1 | exact DSTIMG | exact SRCIMG
              | exact DSTAB | exact SRCAB ].
      all: try first [ (apply (rcr_lower _ _ _ _ _ RSRC); LiaFastL.alia) | (apply (rcr_lower _ _ _ _ _ RDST1); LiaFastL.alia)
                     | (lazymatch goal with |- _ mod 2 = 0 => vm_compute; reflexivity end) ].
      all: try (lazymatch goal with |- _ \/ _ =>
                  first [ (lw1 TSEP) | (lw1 SSEP) | (left; LiaFastL.alia) | (right; LiaFastL.alia) ] end).
      all: first [ LiaFastL.alia | (unfold ZcStmtDP.ZC_STACK_P; LiaFastL.alia) | (lw1 TSEP) | (lw1 SSEP)
                 | (left; LiaFastL.alia) | (right; LiaFastL.alia) ].
    - intros [[[rcv out] dlen'] d'] st' ms' POST. cbv beta iota in POST. unfold ZcStmtDP.zc_post in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2 & errv' & junk'
                        & -> & FRM' & HP2 & SO2 & ED2 & TK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & OL2 & OB2 & OUT2 & DLC2 & _ & PR2
                        & RCR & DLE & _).
      ret_pc_lits. rewrite ?USP in ST2. rewrite ?USP in PR2.
      (* the frame at m2: the saved words by the call's frame law, the length word by its post *)
      assert (FJ2 : rw_cells psegs m2 (bv_unsigned sp + -32) [CB 8 j0]).
      { eapply rpres_rw_cells; [exact PR2| exact FJ1| left; cbn [cells_size csize]; lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw1 TSEP. }
      assert (FS2 : rw_cells psegs m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
      { eapply rpres_rw_cells; [exact PR2| exact FS1| left; cbn [cells_size csize]; lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw1 TSEP. }
      assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -32) [CB 8 j0; C8 (Z_to_bv 64 dlen'); C8 s0; C8 ra]).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m2 _ [CB 8 j0] [C8 (Z_to_bv 64 dlen'); C8 s0; C8 ra])). split; [exact FJ2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) by (cbn; lia) end.
        apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 dlen')] [C8 s0; C8 ra])). split; [exact DLC2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -16) by (cbn; lia) end. exact FS2. }
      assert (DLO2 : rw_cells psegs m2 dlc [C8 (Z_to_bv 64 dlen)]).
      { eapply rpres_rw_cells; [exact PR2| exact DLC1| apply (rcr_lower _ _ _ _ _ RDLC); lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw3 AP2 DSEP DLCIMG. }
      (* the copy out and the epilogue *)
      apply (ZcC2TopP.c2w_epi _ m2 FR' fc' _ gp tp t0' t1' t2' s1 _ a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' ra s0 (Z_to_bv 64 dlen) (bv_unsigned sp + -32) dlc dlen' j0 MI2 FR2 DLO2
               ltac:(LiaFastL.alia) ltac:(LiaFastL.alia) DLC0 ltac:(LiaFastL.alia) ltac:(lw1 DSEP)).
      intros m3 a1'' MI3 MU3 WM3 DLC3. apply evt_done.
      (* ---- compress2's post, at the caller's sp ---- *)
      unfold ZcStmtDP.zc_post.
      replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) by ring. rewrite Z_to_bv_bv_unsigned.
      assert (W3OUT : ZcC2LoopP.wout [(dlc, dlc + 8)]).
      { unfold ZcC2LoopP.wout. constructor; [| constructor]. cbn [fst snd]. exact DLCIMG. }
      exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m3, errv', junk'.
      split; [reflexivity|]. split; [exact FRM'|].
      split.
      { eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. constructor; [| constructor].
        exact (@rcr_write_ok rc LB (bv_unsigned sp) dlc 8 RDLC ltac:(lia)). }
      split; [exact SO2|]. split; [exact ED2|]. split; [exact TK2|].
      split; [exact (ZcC2LoopP.aef_cells_frame_out m2 m3 _ d' AEF2 MU3 WM3 W3OUT)|].
      split; [exact MI3|].
      split.
      { pose proof (stk_of_rw_cells psegs m2 _ _ FR2) as SB.
        match type of SB with stk _ _ _ ?B => replace B with (bv_unsigned sp) in SB by (cbn; lia) end.
        pose proof (stk_merge psegs m2 lo (bv_unsigned sp + -32) (bv_unsigned sp) ST2 SB ltac:(lia)) as ST2'.
        eapply stk_transport_disjoint; [exact ST2'| exact MU3| exact WM3|].
        apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. lw1 DSEP. }
      split.
      { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR2| exact MU3| exact WM3| exact W3OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
      split.
      { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL.
        constructor; [| constructor]. cbn [fst snd]. split; [lia|]. lw1 DLCIMG. }
      split; [exact OL2|]. split; [exact OB2|].
      split.
      { eapply rw_cells_transport; [exact OUT2| exact MU3| exact WM3|]. apply ZcC2LoopP.Forall_disjoint.
        constructor; [| constructor]. cbn [fst snd cells_size csize]. unfold zlength in *. lw1 AP2. }
      split; [exact DLC3|].
      split; [intros C; exfalso; exact (C eq_refl)|].
      split.
      { eapply rpres_trans; [| eapply rpres_trans].
        - (* the prologue wrote the wrapper's frame only *)
          apply (rpres_of_munch_gen _ _ _ m m1 _ MU1 WM1). intros a Ha HC NX. cbn [outside]. split; [| exact I].
          intros Hin. exact (stack_not_client st LB m (bv_unsigned sp) a HP ltac:(lia) HC).
        - (* the inner call: its length word is the wrapper's, not a client address of the caller *)
          eapply rpres_restrict.
          + eapply rpres_weaken; [exact PR2| lia| intros b Hb; exact Hb| intros a Xa; exact Xa].
          + intros a Ha HC Xa. unfold ZcStmtDP.zcX in Xa |- *.
            destruct Xa as [Xa|[Xa|[Xa|Xa]]]; [left; exact Xa| | exfalso; lia| right; right; right; exact Xa].
            exfalso. exact (stack_not_client st LB m (bv_unsigned sp) a HP ltac:(lia) HC).
        - (* the copy out wrote *destLen *)
          apply (rpres_of_munch_gen _ _ _ m2 m3 _ MU3 WM3). intros a Ha HC NX. cbn [outside]. split; [| exact I].
          intros Hin. apply NX. unfold ZcStmtDP.zcX. right; left. exact Hin. }
      split; [exact RCR|]. split; [exact DLE|]. lia.
  Qed.

  (* zlib 1.4 (      ,           ): compress is its own 32-byte wrapper over compress2_z (ZcC2TopP.cw_pro / cw_epi):
     compress2's wrapper with `li a4,-1` before the call. ZcStmtDP.compress_stmtP (NEW at 1.4: arm 1's flag-clear
     branch calls compress, which at 1.3.1 was an entry into compress2) from the inner statement, as compress2_proof,
     at level -1. *)
  Theorem compress_proof : ZcStmtDP.compress_stmtP.
  Proof.
    unfold ZcStmtDP.compress_stmtP, ZcStmtDP.P_COMPRESS, Deflate.compress_m, ZIface.Z_DEFAULT_COMPRESSION.
    intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab dst dlc src dlen inb junk errv
           HP AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RA2 FRM DS32 DAN DAT DCF
           INB INBB INL SRC0 DSTC DL DST0 DLC DLC8 RSRC RDST1 RDLC AP1 AP2 AP3 UR DSTIMG DLCIMG SRCIMG DSTAB DLCAB SRCAB.
    pose proof (@ATOP_lo rc) as AL. unfold ZcStmtDP.ZC_STACK_P in LOSP.
    hideH AP1. hideH AP2. hideH AP3. hideH DSTIMG. hideH DLCIMG. hideH SRCIMG.
    assert (INL0 : 0 <= zlength inb) by apply zlength_nonneg.   (* stated with THIS text's zlength (Prelim's); the lemma is ZIface's *)
    destruct (rcr_side st LB m (bv_unsigned sp) lo dlc 8 HP RDLC ltac:(lia) ATL ltac:(lia)) as (DSEP & DLC0). hideH DSEP.
    destruct (rcr_side st LB m (bv_unsigned sp) lo (src - 1) (zlength inb + 1) HP RSRC ltac:(lia) ATL ltac:(lia)) as (SSEP & _). hideH SSEP.
    destruct (rcr_side st LB m (bv_unsigned sp) lo (dst - 1) (dlen + 1) HP RDST1 ltac:(lia) ATL ltac:(lia)) as (TSEP & _). hideH TSEP.
    (* the wrapper's prologue, to compress2_z's entry *)
    match goal with |- implM _ ?C _ ?Q _ => refine (implM_evt psegs C st Q (fun ms => implM psegs C st Q ms) _ _ (fun ms' H => H)) end.
    apply (ZcC2TopP.cw_pro _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb))
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen MI ST ltac:(lia) SP16 ltac:(lia)
             DLC DLC0 DLC8 ltac:(lia) DSEP).
    intros m1 j0 MI1 ST1 FR1 DLC1 MU1 WM1. apply evt_done.
    (* ---- the caller's facts at m1: the prologue wrote its frame only ---- *)
    assert (W1OUT : ZcC2LoopP.wout [(bv_unsigned sp + -32, bv_unsigned sp)]).
    { unfold ZcC2LoopP.wout. constructor; [| constructor]. cbn [fst snd]. right. lia. }
    assert (HP1 : RHEAP st LB m1).
    { eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [| constructor]. left. cbn [fst]. lia. }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d) by exact (ZcC2LoopP.aef_cells_frame_out m m1 _ d AEF MU1 WM1 W1OUT).
    assert (UR1 : DP.Tr2.ArmStmtP.prelro_cells0 m1) by exact (ZcC2LoopP.urelro_frame_out m m1 _ UR MU1 W1OUT).
    assert (ERR1 : rw_cells psegs m1 RERRNO [C4 errv]).
    { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR| exact MU1| exact WM1| exact W1OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX1 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL.
      constructor; [| constructor]. cbn [fst snd]. split; [lia|]. right; lia. }
    assert (INB1 : bytes_at psegs m1 src (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB| exact MU1|]. unfold to_bytes. rewrite length_map.
      apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. unfold zlength in *. lw1 SSEP. }
    assert (DST1 : rw_cells psegs m1 dst [CB (Z.to_nat dlen) junk]).
    { eapply rw_cells_transport; [exact DSTC| exact MU1| exact WM1|]. apply ZcC2LoopP.Forall_disjoint.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      constructor; [| constructor]. cbn [fst snd]. lw1 TSEP. }
    (* the wrapper's frame, in its three parts *)
    pose proof FR1 as FRS.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 _ [CB 8 j0] [C8 (Z_to_bv 64 dlen); C8 s0; C8 ra])) in FRS.
    destruct FRS as [FJ1 FRS].
    match type of FRS with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) in FRS by (cbn; lia) end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 _ [C8 (Z_to_bv 64 dlen)] [C8 s0; C8 ra])) in FRS.
    destruct FRS as [FD1 FS1].
    match type of FS1 with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -16) in FS1 by (cbn; lia) end.
    (* ---- the inner call ---- *)
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof (compress2z_proof d st LB m1 (Z_to_bv 64 (addr! (AddrP.f_compress + 0x24))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp
                  t0 t1 t2 (Z_to_bv 64 dlc) s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                  lo ab dst (bv_unsigned sp + -24) src dlen (-1) inb junk errv) as INNER.
    rewrite !USP in INNER.
    eapply implM_post_evt.
    - (*               speed, as          's ZcU2MainP: the inner call's premises in four sentences by kind (    ; the
         same alternatives as one `first`, any order) *)
      apply INNER; clear INNER;
        try first [ exact HP1 | exact AEF1 | exact ERR1 | exact AUX1 | exact MI1 | exact ST1 | exact ATL | exact AB | exact TP | exact FRM
              | exact DS32 | exact DAN | exact DAT | exact DCF | exact INB1 | exact INBB | exact INL | exact SRC0 | exact DST1
              | exact DL | exact DST0 | exact FD1 | exact AP1 | exact UR1 | exact DSTIMG | exact SRCIMG
              | exact DSTAB | exact SRCAB ].
      all: try first [ (apply (rcr_lower _ _ _ _ _ RSRC); LiaFastL.alia) | (apply (rcr_lower _ _ _ _ _ RDST1); LiaFastL.alia)
                     | (lazymatch goal with |- _ mod 2 = 0 => vm_compute; reflexivity end) ].
      all: try (lazymatch goal with |- _ \/ _ =>
                  first [ (lw1 TSEP) | (lw1 SSEP) | (left; LiaFastL.alia) | (right; LiaFastL.alia) ] end).
      all: first [ LiaFastL.alia | (unfold ZcStmtDP.ZC_STACK_P; LiaFastL.alia) | (lw1 TSEP) | (lw1 SSEP)
                 | (left; LiaFastL.alia) | (right; LiaFastL.alia) ].
    - intros [[[rcv out] dlen'] d'] st' ms' POST. cbv beta iota in POST. unfold ZcStmtDP.zc_post in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2 & errv' & junk'
                        & -> & FRM' & HP2 & SO2 & ED2 & TK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & OL2 & OB2 & OUT2 & DLC2 & _ & PR2
                        & RCR & DLE & _).
      ret_pc_lits. rewrite ?USP in ST2. rewrite ?USP in PR2.
      (* the frame at m2: the saved words by the call's frame law, the length word by its post *)
      assert (FJ2 : rw_cells psegs m2 (bv_unsigned sp + -32) [CB 8 j0]).
      { eapply rpres_rw_cells; [exact PR2| exact FJ1| left; cbn [cells_size csize]; lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw1 TSEP. }
      assert (FS2 : rw_cells psegs m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
      { eapply rpres_rw_cells; [exact PR2| exact FS1| left; cbn [cells_size csize]; lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw1 TSEP. }
      assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -32) [CB 8 j0; C8 (Z_to_bv 64 dlen'); C8 s0; C8 ra]).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m2 _ [CB 8 j0] [C8 (Z_to_bv 64 dlen'); C8 s0; C8 ra])). split; [exact FJ2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) by (cbn; lia) end.
        apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 dlen')] [C8 s0; C8 ra])). split; [exact DLC2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -16) by (cbn; lia) end. exact FS2. }
      assert (DLO2 : rw_cells psegs m2 dlc [C8 (Z_to_bv 64 dlen)]).
      { eapply rpres_rw_cells; [exact PR2| exact DLC1| apply (rcr_lower _ _ _ _ _ RDLC); lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDP.zcX, PAEF_BLOCK in X. lw3 AP2 DSEP DLCIMG. }
      (* the copy out and the epilogue *)
      apply (ZcC2TopP.cw_epi _ m2 FR' fc' _ gp tp t0' t1' t2' s1 _ a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' ra s0 (Z_to_bv 64 dlen) (bv_unsigned sp + -32) dlc dlen' j0 MI2 FR2 DLO2
               ltac:(LiaFastL.alia) ltac:(LiaFastL.alia) DLC0 ltac:(LiaFastL.alia) ltac:(lw1 DSEP)).
      intros m3 a1'' MI3 MU3 WM3 DLC3. apply evt_done.
      (* ---- compress2's post, at the caller's sp ---- *)
      unfold ZcStmtDP.zc_post.
      replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) by ring. rewrite Z_to_bv_bv_unsigned.
      assert (W3OUT : ZcC2LoopP.wout [(dlc, dlc + 8)]).
      { unfold ZcC2LoopP.wout. constructor; [| constructor]. cbn [fst snd]. exact DLCIMG. }
      exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m3, errv', junk'.
      split; [reflexivity|]. split; [exact FRM'|].
      split.
      { eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. constructor; [| constructor].
        exact (@rcr_write_ok rc LB (bv_unsigned sp) dlc 8 RDLC ltac:(lia)). }
      split; [exact SO2|]. split; [exact ED2|]. split; [exact TK2|].
      split; [exact (ZcC2LoopP.aef_cells_frame_out m2 m3 _ d' AEF2 MU3 WM3 W3OUT)|].
      split; [exact MI3|].
      split.
      { pose proof (stk_of_rw_cells psegs m2 _ _ FR2) as SB.
        match type of SB with stk _ _ _ ?B => replace B with (bv_unsigned sp) in SB by (cbn; lia) end.
        pose proof (stk_merge psegs m2 lo (bv_unsigned sp + -32) (bv_unsigned sp) ST2 SB ltac:(lia)) as ST2'.
        eapply stk_transport_disjoint; [exact ST2'| exact MU3| exact WM3|].
        apply ZcC2LoopP.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. lw1 DSEP. }
      split.
      { eapply ZcC2LoopP.rw_cells_img_frame; [exact ERR2| exact MU3| exact WM3| exact W3OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
      split.
      { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL.
        constructor; [| constructor]. cbn [fst snd]. split; [lia|]. lw1 DLCIMG. }
      split; [exact OL2|]. split; [exact OB2|].
      split.
      { eapply rw_cells_transport; [exact OUT2| exact MU3| exact WM3|]. apply ZcC2LoopP.Forall_disjoint.
        constructor; [| constructor]. cbn [fst snd cells_size csize]. unfold zlength in *. lw1 AP2. }
      split; [exact DLC3|].
      split; [intros C; exfalso; exact (C eq_refl)|].
      split.
      { eapply rpres_trans; [| eapply rpres_trans].
        - (* the prologue wrote the wrapper's frame only *)
          apply (rpres_of_munch_gen _ _ _ m m1 _ MU1 WM1). intros a Ha HC NX. cbn [outside]. split; [| exact I].
          intros Hin. exact (stack_not_client st LB m (bv_unsigned sp) a HP ltac:(lia) HC).
        - (* the inner call: its length word is the wrapper's, not a client address of the caller *)
          eapply rpres_restrict.
          + eapply rpres_weaken; [exact PR2| lia| intros b Hb; exact Hb| intros a Xa; exact Xa].
          + intros a Ha HC Xa. unfold ZcStmtDP.zcX in Xa |- *.
            destruct Xa as [Xa|[Xa|[Xa|Xa]]]; [left; exact Xa| | exfalso; lia| right; right; right; exact Xa].
            exfalso. exact (stack_not_client st LB m (bv_unsigned sp) a HP ltac:(lia) HC).
        - (* the copy out wrote *destLen *)
          apply (rpres_of_munch_gen _ _ _ m2 m3 _ MU3 WM3). intros a Ha HC NX. cbn [outside]. split; [| exact I].
          intros Hin. apply NX. unfold ZcStmtDP.zcX. right; left. exact Hin. }
      split; [exact RCR|]. split; [exact DLE|]. lia.
  Qed.

End Main.
