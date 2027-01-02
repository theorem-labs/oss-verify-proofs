(*                       arm 27 (mutate) on r2 PLAIN, glue part 4: from the arm's entry to the GROW state, and the arm.
                     w2                        (m1_views l.134, mut_ph1 l.430, mutate_okP l.847) and P_fr_mut.v (chb_obyte
   l.326), over          's Tr2/Sp/P_mut_model (flagD, choiceD, hgetD, *_pure, *_fun, hscan_mscan), P_vop_lib (dsl_u16_pure,
   u16D_fun) and       's Tr2/Sp/P_fr_mut4 (dsl_flag_run0, implMD_run_bind, zgrantP*, rd_fields, hbytes_of_dinv, u16_fun_eq,
   rd5_eq, boxed, b2z_odd_mod2). r2 changes: the r2 walk lemmas (P_A27_W1..W5), the r2 frame (op word @264 and sn @280 in two
   cells, scratch 56 + saves @56, locals @1168), AtTail_r2 at target_run+0x3958 with       's acct_post_t3788_r2, the hput
   step PH3 (Section hypothesis, proved in part 5 from       's PA_hput). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_fr_core P_u16_u64 P_mut_lib P_tr_M P_vop_lib P_mut_model P_fr_mut2 P_fr_mut4 P_fr_td.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_post_r2 anote_sitePx_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require A26D.   (* qualified only: its pointwise *_run lemmas (no funext) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A27_W1 P_A27_W2 P_A27_W3 P_A27_W4 P_A27_W5 P_A27_G1 P_A27_G2 P_A27_G3.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (MD PState bptr DslZlib.zt DslZlib.zobj).

(** the op word's cell as a word (r2 pscratch keeps it as CB 8) *)
Lemma op_split1 : forall m A (hn : list byte), rw_cells psegs m A [CB 8 hn] -> exists z0 : Z, rw_cells psegs m A [C8 (Z_to_bv 64 z0)].
Proof.
  intros m A hn H.
  assert (R : rw_cells psegs m A ([] ++ CB (8 * 1) hn :: [])) by exact H.
  apply rw_cells_cb_words in R. cbn [app] in R.
  pose proof (zjunks_length 1 hn) as LZ.
  destruct (zjunks 1 hn) as [|z0 [|z1 l]]; cbn in LZ; try lia.
  exists z0. exact R.
Qed.

(** 11-15 P_fr_mut.v l.326 *)
Lemma chb_obyte : forall v payload, chb v payload = fst (obyte (mv_frame_end v) payload (mv_pc v)) /\ chpc v = snd (obyte (mv_frame_end v) payload (mv_pc v)).
Proof. intros v payload. unfold chb, chpc, obyte. destruct (mv_pc v <? mv_frame_end v); split; reflexivity. Qed.

(** the three inlined reads of tr_M1 as iterated [obyte] (11-15 P_fr_mut4.v l.134) *)
Lemma m1_views : forall v payload,
  flag_b v payload = fst (obyte (mv_frame_end v) payload (mv_pc v))
  /\ mode_b v payload = fst (obyte (mv_frame_end v) payload (snd (obyte (mv_frame_end v) payload (mv_pc v))))
  /\ mode_vmc v payload = set_pc (set_bits (set_pc v (snd (obyte (mv_frame_end v) payload (mv_pc v)))) (fst (obyte (mv_frame_end v) payload (mv_pc v)) / 2) 7)
                              (snd (obyte (mv_frame_end v) payload (snd (obyte (mv_frame_end v) payload (mv_pc v)))))
  /\ chb (mode_vmc v payload) payload = fst (obyte (mv_frame_end v) payload (snd (obyte (mv_frame_end v) payload (snd (obyte (mv_frame_end v) payload (mv_pc v))))))
  /\ chpc (mode_vmc v payload) = snd (obyte (mv_frame_end v) payload (snd (obyte (mv_frame_end v) payload (snd (obyte (mv_frame_end v) payload (mv_pc v)))))).
Proof.
  intros v payload.
  assert (EM : mode_vmc v payload = set_pc (set_bits (set_pc v (snd (obyte (mv_frame_end v) payload (mv_pc v)))) (fst (obyte (mv_frame_end v) payload (mv_pc v)) / 2) 7)
                                          (snd (obyte (mv_frame_end v) payload (snd (obyte (mv_frame_end v) payload (mv_pc v)))))).
  { unfold mode_vmc, flag_vmc. destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [b p]. cbn [fst snd]. destruct v; reflexivity. }
  pose proof (chb_obyte (mode_vmc v payload) payload) as [C1 C2]. rewrite C1, C2, EM.
  unfold flag_b, mode_b, flag_vmc. destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [b p]. cbn [fst snd]. destruct v; cbn; repeat split; reflexivity.
Qed.

(** pointwise runs of the three model primitives the head reads.      's P_mut_model.dsl_choice_pure / dsl_hget_pure and
    P_vop_lib.dsl_u16_pure are FUNCTION equalities proved with functional_extensionality (Print Assumptions would show it);
    ArmD/A26D's *_run lemmas are pointwise and axiom-free, over definitions textually equal to P_mut_model's choiceD / hgetD
    and P_vop_lib's u16D (so [exact] closes them by conversion). Used with       's implMD_run_bind. *)
Lemma choice_run27 : forall n (d : DS) (st : PState), (DslPrimD.dsl_choice n : MDP N) d st = mret (choiceD n d) st.
Proof. intros n d st. exact (A26D.dsl_choice_run n d st). Qed.
Lemma hget_run27 : forall kind (d : DS) (st : PState),
  (DslPrimD.dsl_hget DslZlib.Lz kind : MDP _) d st = mret (hgetD DslZlib.Lz kind d) st.
Proof. intros kind d st. exact (A26D.dsl_hget_run kind d st). Qed.
Lemma u16_run27 : forall (d : DS) (st : PState), (DslPrimD.dsl_u16 : MDP Z) d st = mret (u16D d) st.
Proof. intros d st. exact (A26D.dsl_u16_run d st). Qed.

Section ArmG4.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis TW : towrite_stmt.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis anote_sitePx_r2 : anote_sitePx_r2_stmt.
  Hypothesis acct_post_t3788_r2 : acct_post_t3788_r2_stmt librep hp.
  Hypothesis PH3 : PH3_stmt zkill_def zkill_inf librep hp.

  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation AINVx := (AINV librep hp).
  #[local] Abbreviation ATT := (AtTail_r2 librep hp).
  #[local] Abbreviation OPMUT := (@op_mutateD PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf).

  (** the scratch layer rides through anything that keeps the old blocks' cells and dsl.c's pointer cells (11-15 P_fr_mut4.v l.237) *)
  Lemma scratch_ok_keep : forall m m' (d d' : DS) LA,
    (forall b A cs, In b LA -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
    (forall cs, cells_size cs = 32%nat -> rw_cells psegs m (PDSL_STATICS + 8) cs -> rw_cells psegs m' (PDSL_STATICS + 8) cs) ->
    scratch_ok m d LA -> d_t d' = d_t d -> scratch_ok m' d' LA.
  Proof.
    intros m m' d d' LA KB KS (O1 & O2 & O3 & O4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & PC & J1 & J2 & J3) ET.
    unfold scratch_ok. rewrite ET. split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
    assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    split; [apply KS; [reflexivity| exact PC]|].
    split; [apply (KB _ _ _ I1); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]|].
    split; [apply (KB _ _ _ I2); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]|].
    apply (KB _ _ _ I3); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; lia| exact J3].
  Qed.

  (** the client's view through the allocator ([rheap_pres] at sp = SPF) (11-15 P_fr_mut4.v l.302) *)
  Lemma presP_of_rheap_pres : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> rheap_pres (ac_lb F ++ L) (ac_sp F) m m' -> presP F W m m'.
  Proof.
    intros F st L m m' W HP PR a Ha HC. apply PR; [exact Ha|]. unfold rclient_addr.
    unfold pclient, plib_w, PRELRO_LO, GLOBALS_TOP in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; lia| right; right| right; left].
    - destruct HC as (b & Hb & Hr). exists b. split; [apply in_or_app; left; exact Hb| exact Hr].
    - split; [lia|]. intros R. apply NU. right. left. exact R.
  Qed.
  (** ... and through tr_M34_r2's edits (the whole fresh block + V's arena/live words) (11-15 P_fr_mut4.v l.312; V @520) *)
  Lemma presP_of_m34 : forall F st LA LBL m m' p A n,
    pactx_ok F -> RHEAP st (ac_lb F ++ ((p, A, n + 16) :: LA) ++ LBL) m ->
    munch [(A, A + (n + 16)); (ac_sp F + 520 + 176, ac_sp F + 520 + 192)] m m' -> wmono psegs m m' ->
    presP F (winArmP F) m m'.
  Proof.
    intros F st LA LBL m m' p A n AOK HP MU WM a Ha HC. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclient, winArmP, PRELRO_LO, GLOBALS_TOP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in HC. cbn.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      pose proof (P_A27_G2.fresh_disjoint F st LA LBL m p A (n + 16) b HP (or_intror Hb)) as DJ. lia.
    - lia.
  Qed.

  (* ==================================================================== *)
  (** ** PH1: from the arm's entry to the GROW state, then PH2 (11-15 P_fr_mut4.mut_ph1) *)
  (* ==================================================================== *)
  (**      /      Qed split: the GOPEN state after M34, out of mut_ph1_r2 (its GO assertion, body unchanged); the premises
      are exactly the facts that body uses, under the same names, with c3 / d8 / c8 as the same local definitions *)
  Lemma mut_go_r2 : forall F (d : DS) st (m m2 m3 m4 m5 : mem) (c : vmc) (LA LBL : list block)
      (b0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 nn newn A : Z) (p : bptr) (s' : PState) (errv4 : word),
    let c3 := set_pc (set_pc (set_bits (set_pc c pc1) (b0 / 2) 7) pc2) pc3 in
    let d8 := sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc8 in
    let c8 := set_arena (set_pc c3 pc8) A (mv_live (set_pc c3 pc8) + (newn + 16)) in
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m -> arena_chain psegs m (mv_arena c) (d_arena d) LA ->
    scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    stdout_file m (ps_so st) -> bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> ATOP <= ac_lo F -> ac_lo F + 65536 <= ac_sp F -> ac_sp F + 1328 <= ac_ab F -> ac_ab F <= 2 ^ 47 ->
    In (ac_buf F) (ac_lb F) -> 0 < blk_addr (ac_buf F) -> blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP ->
    0 <= d_op_off d <= d_pc d -> d_fe d <= zlength (d_prog d) -> 0 <= d_live d <= 4194304 -> AddrP.img_hi <= ac_sp F /\ ac_sp F + 1328 <= 2 ^ 64 ->
    0 <= b0 < 256 -> d_pc d <= pc1 <= d_fe d -> pc1 <= pc2 <= d_fe d -> pc2 <= pc3 <= d_fe d -> Z.shiftr b0 1 = b0 / 2 ->
    pc3 <= pc4 <= d_fe d -> pc4 <= pc5 <= d_fe d -> pc5 <= pc6 <= d_fe d -> pc6 <= pc7 <= d_fe d -> pc7 <= pc8 <= d_fe d ->
    1 <= newn <= nn -> mv_h c3 = mv_h c ->
    munch [(ac_sp F + 536, ac_sp F + 544); (ac_sp F + 1096, ac_sp F + 1104); (ac_sp F + 264, ac_sp F + 272); (ac_sp F + 280, ac_sp F + 288)] m m2 ->
    wmono psegs m m2 -> newn <= 65536 -> d_live d + (newn + 16) <= 4194304 -> munch [(ac_sp F + 56, ac_sp F + 80)] m2 m3 ->
    rw_cells psegs m4 RERRNO [C4 errv4] -> rauxv_ok m4 (ac_ab F) -> rheap_pres (ac_lb F ++ LA ++ LBL) (ac_sp F) m3 m4 -> ps_so s' = ps_so st ->
    0 < A -> A + (newn + 16) <= ATOP -> A + (newn + 16) <= 65536 \/ AddrP.img_hi <= A ->
    (forall bq : block, In bq (LA ++ LBL) \/ In bq (ac_lb F) -> blk_addr bq + blk_size bq <= A \/ A + (newn + 16) <= blk_addr bq) ->
    VAT psegs m5 (ac_sp F + 520) c8 -> munch [(A, A + (newn + 16)); (ac_sp F + 520 + 176, ac_sp F + 520 + 192)] m4 m5 -> wmono psegs m4 m5 ->
    mem_inv psegs m5 -> rw_cells psegs m5 A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 (newn + 16))] ->
    (forall A0 cs, rw_cells psegs m2 A0 cs -> ac_sp F + 80 <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2^64 ->
       (A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 + 176 \/ ac_sp F + 520 + 192 <= A0) -> rw_cells psegs m5 A0 cs) ->
    (forall bq A0 cs, In bq (LA ++ LBL) -> blk_addr bq <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr bq + blk_size bq ->
       rw_cells psegs m A0 cs -> rw_cells psegs m5 A0 cs) ->
    (forall A0 cs, rw_cells psegs m A0 cs -> PRELRO_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= AddrP.img_hi ->
       (A0 + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A0) -> (A0 + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A0) ->
       (A0 + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A0) -> (A0 + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A0) ->
       rw_cells psegs m5 A0 cs) ->
    (forall a, 0 <= a < 2^64 -> PRELRO_LO <= a < AddrP.img_hi -> ~ ralloc_static a -> m5 (wa a) = m (wa a)) ->
    stk psegs m5 (ac_lo F) (ac_sp F) -> RHEAP s' (ac_lb F ++ ((p, A, newn + 16) :: LA) ++ LBL) m5 ->
    P_A27_G2.GOPEN librep hp F d8 (zgrantP d8 p (newn + 16)) s' m5 c8 LA LBL errv4 p A newn.
  Proof.
    intros F d st m m2 m3 m4 m5 c LA LBL b0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 nn newn A p s' errv4 c3 d8 c8
      REL WF BAND CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 UP UR CE ALO AAB AB47 INB R1 R4 VC1 VC3 VLV SPB B0R
      P1R P2R P3R ESH P4R P5R P6R P7R P8R NWR C3H MU12 WM12 NC1 NC2 MU3 ERR4 AUX4 HPR SOE BA1 BB4 BB5 DJ V5 MU5 WM5 MI5
      HDR5 RIDE5 TBLK STAT PNT ST5 HP5.
    unfold PRELRO_LO in STAT, PNT.
    pose proof (zgrantP_fields d8 p (newn + 16)) as (ZS & ZN & ZC & ZP & ZH & ZT & ZB & ZA & ZL & ZO).
    pose proof (rd_fields d pc1 (Z.shiftr b0 1) 7 pc8) as (DS8 & DN8 & DC8 & DP8 & DH8 & DT8 & DB8 & DA8 & DL8 & DO8 & DPC8 & DFE8). fold d8 in DS8, DN8, DC8, DP8, DH8, DT8, DB8, DA8, DL8, DO8, DPC8, DFE8.
    unfold P_A27_G2.GOPEN.
    split; [exact V5|].
    split; [subst c8 d8 c3; unfold zgrantP; rewrite ESH; vm_rel_from REL|].
    split; [subst d8; unfold zgrantP; rewrite ESH; destruct WF; constructor; dvcbn; try assumption; clear - NC2 NWR VC1 VC3 P1R P8R P2R P3R P4R P5R P6R P7R B0R VLV; lia|].
    split. { destruct BAND as (af & rp & BD1 & BD2). exists af, rp. unfold PCONSTS, P_BAND_OFF, P_PRIME_OFF in *. split.
             - apply RIDE5; [eapply rw_cells_transport; [exact BD1| exact MU12| exact WM12| rewrite const_cells_size; cbn; clear - SPB; lia]| clear - SPB; lia
                            | rewrite const_cells_size; clear - SPB; lia| rewrite const_cells_size; left; clear - SPB; lia].
             - apply RIDE5; [eapply rw_cells_transport; [exact BD2| exact MU12| exact WM12| cbn; clear - SPB; lia]| clear - SPB; lia| cbn; clear - SPB; lia
                            | cbn; left; clear - SPB; lia]. }
    split. { exists (mv_arena c). split; [exact HDR5|]. rewrite DA8.
             eapply arena_chain_keep; [| exact CH]. intros bq A0 cs Hb Ba Bb H. apply (TBLK bq); [apply in_or_app; left; exact Hb| exact Ba| exact Bb| exact H]. }
    split. { eapply scratch_ok_keep; [| | exact SC| exact DT8].
             - intros bq A0 cs Hb Ba Bb H. apply (TBLK bq); [apply in_or_app; left; exact Hb| exact Ba| exact Bb| exact H].
             - intros cs CS H. apply STAT; [exact H| unfold PDSL_STATICS, PRELRO_LO; (clear; lia)| unfold PDSL_STATICS; rewrite CS; lia
                 | unfold PDSL_STATICS, RLIBC; rewrite CS; (clear; lia)| unfold PDSL_STATICS, RERRNO; rewrite CS; (clear; lia)| unfold PDSL_STATICS, RSSP_GUARD; rewrite CS; (clear; lia)| unfold PDSL_STATICS, RGOT_SSP; rewrite CS; (clear; lia)]. }
    split; [exact HP5|].
    (*       the closed conjuncts below are abstracted, so mut_ph1_r2's Qed does not re-check them *)
    split. { abstract (
             unfold pws; replace (mv_h c8) with (mv_h c) by (subst c8; rewrite <- C3H; clear; destruct c3; reflexivity); fold (pws c);
             apply (LR_VM m5 d d8 (pws c) LA LBL); [| exact DH8| exact DT8| exact DB8| exact DA8];
             apply (LR_FRAME m m5 d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of; exact CH];
             intros a Ha; destruct Ha as [(bq & Hb & Hr)|[(bq & Hb & Hr)|Ha]];
             [ assert (HbL : In bq (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb);
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (W1q & _ & _ & W4q & _);
               pose proof (DJ bq (or_introl (in_or_app _ _ _ (or_intror Hb)))) as DJq;
               assert (AR : 0 <= a < 2^64) by (clear - Hr W1q W4q CE ALO AAB AB47; lia);
               rewrite (MU5 (wa a)) by (rewrite wa_unsigned by (clear - AR; lia); cbn; clear - Hr W1q W4q DJq CE ALO; lia);
               rewrite (proj1 (HPR a AR ltac:(right; right; exists bq; split; [exact HbL| exact Hr])));
               rewrite (MU3 (wa a)) by (rewrite wa_unsigned by (clear - AR; lia); cbn; clear - Hr W1q W4q CE ALO; lia);
               rewrite (MU12 (wa a)) by (rewrite wa_unsigned by (clear - AR; lia); cbn; clear - Hr W1q W4q CE ALO; lia); reflexivity
             | apply in_lib_arena in Hb;
               assert (HbL : In bq (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb);
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (W1q & _ & _ & W4q & _);
               pose proof (DJ bq (or_introl (in_or_app _ _ _ (or_introl Hb)))) as DJq;
               assert (AR : 0 <= a < 2^64) by (clear - Hr W1q W4q CE ALO AAB AB47; lia);
               rewrite (MU5 (wa a)) by (rewrite wa_unsigned by (clear - AR; lia); cbn; clear - Hr W1q W4q DJq CE ALO; lia);
               rewrite (proj1 (HPR a AR ltac:(right; right; exists bq; split; [exact HbL| exact Hr])));
               rewrite (MU3 (wa a)) by (rewrite wa_unsigned by (clear - AR; lia); cbn; clear - Hr W1q W4q CE ALO; lia);
               rewrite (MU12 (wa a)) by (rewrite wa_unsigned by (clear - AR; lia); cbn; clear - Hr W1q W4q CE ALO; lia); reflexivity
             | unfold PLIB_W_LO, PLIB_W_HI in Ha; apply PNT; [clear - Ha; lia| clear - Ha; lia| clear - Ha; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia] ]). }
    split. { unfold aef_cells in AEF |- *. rewrite ZS, ZN, ZC, DS8, DN8, DC8.
             destruct AEF as (Y1 & Y2 & Y3 & rest' & LRr & Y4). unfold PAEF_BLOCK, PAEF_EXT in *.
             split; [apply STAT; [exact Y1| (clear; lia)| cbn; (clear; lia)| cbn; unfold RLIBC; (clear; lia)| cbn; unfold RERRNO; (clear; lia)| cbn; unfold RSSP_GUARD; (clear; lia)| cbn; unfold RGOT_SSP; (clear; lia)]|].
             split; [apply STAT; [exact Y2| (clear; lia)| cbn; (clear; lia)| cbn; unfold RLIBC; (clear; lia)| cbn; unfold RERRNO; (clear; lia)| cbn; unfold RSSP_GUARD; (clear; lia)| cbn; unfold RGOT_SSP; (clear; lia)]|].
             split; [apply STAT; [exact Y3| (clear; lia)| cbn; (clear; lia)| cbn; unfold RLIBC; (clear; lia)| cbn; unfold RERRNO; (clear; lia)| cbn; unfold RSSP_GUARD; (clear; lia)| cbn; unfold RGOT_SSP; (clear; lia)]|].
             exists rest'. split; [exact LRr|].
             apply STAT; [exact Y4| (clear; lia)| | | | |]; change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest')])) with 4096; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; (clear; lia). }
    split. { abstract (rewrite SOE; destruct SO as (flags & fmode & ftail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6); exists flags, fmode, ftail, bufbytes;
             split; [apply STAT; [exact F1| cbn; (clear; lia)| cbn; (clear; lia)| cbn; unfold RLIBC; (clear; lia)| cbn; unfold RERRNO; (clear; lia)| cbn; unfold RSSP_GUARD; (clear; lia)| cbn; unfold RGOT_SSP; (clear; lia)]|]; split; [exact F2|];
             split; [apply STAT; [exact F3| cbn; (clear; lia)| | | | |]; change (Z.of_nat (cells_size [CB 1024 bufbytes])) with 1024; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; (clear; lia)| auto]). }
    assert (TB5 : forall A0 bs0, bytes_at psegs m A0 bs0 -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs0) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> bytes_at psegs m5 A0 bs0).
    { abstract (intros A0 bs0 H B1q B2q; pose proof (DJ (ac_buf F) (or_intror INB)) as DJq;
      eapply bytes_at_transport; [| exact MU5| cbn; clear - B1q B2q R1 R4 DJq CE ALO; lia];
      eapply rheap_pres_bytes_at; [exact HPR| | right; right; exists (ac_buf F); split; [apply in_or_app; left; exact INB| clear - B1q B2q; lia]];
      eapply bytes_at_transport; [| exact MU3| cbn; clear - B1q B2q R1 R4 CE ALO; lia];
      eapply bytes_at_transport; [exact H| exact MU12| cbn; clear - B1q B2q R1 R4 CE ALO; lia]). }
    rewrite ZP, ZC, DP8, DC8.
    split; [apply TB5; [exact PAY| clear - IB1 IB2 IB3; unfold zlength in *; lia| rewrite to_bytes_length; clear - IB1 IB2 IB3; unfold zlength in *; lia]|].
    split; [apply TB5; [exact CFG| clear - IB1; lia| rewrite to_bytes_length; clear - IB1 IB2 IB3; unfold zlength in *; lia]|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [unfold RERRNO in *; eapply rw_cells_transport; [exact ERR4| exact MU5| exact WM5| cbn; clear - BB5 BB4 CE ALO; lia]|].
    split. { destruct UP as [U1 U2]. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *.
             split; (apply STAT; [eassumption| (clear; lia)| cbn; (clear; lia)| cbn; unfold RLIBC; (clear; lia)| cbn; unfold RERRNO; (clear; lia)| cbn; unfold RSSP_GUARD; (clear; lia)| cbn; unfold RGOT_SSP; (clear; lia)]). }
    split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in UR |- *. intros a Ha. unfold wz.
             rewrite PNT; [apply UR; exact Ha| clear - Ha; lia| clear - Ha; lia| clear - Ha; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia]. }
    split; [exact MI5|]. split; [exact ST5|].
    split; [eapply rauxv_ok_frame; [exact AUX4| exact MU5| exact WM5|]; unfold RAUXV_CELL; constructor; [cbn; clear - BB5 BB4 CE ALO AAB; lia| constructor; [cbn; lia| constructor]]|].
    split; [subst c8; reflexivity|]. split; [exact BA1|]. split; [clear - NC1 NWR; lia|].
    rewrite ZA, ZH, ZT, ZB. repeat split; reflexivity.
  Qed.

  (**      /      second Qed split (             the gate is 2.0 s at load <= 144): THE MALLOC CONTINUATION of mut_ph1_r2's
      granted branch, from dsl_dup's malloc post (dup_site's Some case, the block A and the heap's post destructed) to
      PH2. Statement = the goal and the context entries the moved proof uses (a Show dump at the cut; generated by my
                      ), local definitions as let; the proof is mut_ph1_r2's old tail, unchanged *)
  Lemma mut_mal_r2 :
    forall (F : actxP),
    forall (d : DS),
    forall (st : PState),
    forall (m : mem),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (AOK : pactx_ok F),
    forall (c : vmc),
    forall (LA LBL : list block),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (BAND : PCONSTS_any F m),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SC : scratch_ok m d LA),
    forall (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m),
    forall (LR : librep m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (ps_so st)),
    let P := to_bytes (d_prog d) : list byte in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (UP : stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (DINV : dinv d),
    forall (FRM : frm0 fc),
    forall (CE : ATOP <= ac_lo F),
    forall (ALO : ac_lo F + 65536 <= ac_sp F),
    forall (AAB : ac_sp F + 1328 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (S1 : ATOP + 65536 <= ac_sp F),
    forall (S2 : 446464 + 65536 <= ac_sp F),
    forall (R1 : 0 < blk_addr (ac_buf F)),
    forall (R4 : blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP),
    forall (VC1 : 0 <= d_op_off d <= d_pc d),
    forall (VC2 : d_pc d <= d_fe d),
    forall (VC3 : d_fe d <= zlength (d_prog d)),
    forall (VLV : 0 <= d_live d <= 4194304),
    forall (SPB : 446464 <= ac_sp F ∧ ac_sp F + 1328 <= 2 ^ 64),
    forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
    forall (scr : list byte),
    forall (loc : list byte),
    forall (LC : rw_cells psegs m (ac_sp F + 1168) [CB 56 loc]),
    forall (rest : list byte),
    let b0 := (obyte (d_fe d) P (d_pc d)).1 : Z in
    forall (B0R : 0 <= b0 < 256),
    let pc1 := (obyte (d_fe d) P (d_pc d)).2 : Z in
    forall (P1R : d_pc d <= pc1 <= d_fe d),
    let b1 := (obyte (d_fe d) P pc1).1 : Z in
    let pc2 := (obyte (d_fe d) P pc1).2 : Z in
    forall (P2R : pc1 <= pc2 <= d_fe d),
    let kf := Z.odd b0 : bool in
    let kind := if kf then K_ZBUF else K_RAW : Z in
    let pc3 := (obyte (d_fe d) P pc2).2 : Z in
    forall (P3R : pc2 <= pc3 <= d_fe d),
    forall (EKF : Z.b2z kf = b0 mod 2),
    forall (EKD : kind = b0 mod 2 + 1),
    let c3 := set_pc (set_pc (set_bits (set_pc c pc1) (b0 / 2) 7) pc2) pc3 : vmc in
    forall (ESH : b0 ≫ 1 = b0 / 2),
    forall (pp nn : Z),
    forall (PPR : 0 <= pp < 2 ^ 64),
    forall (bs : list Z),
    forall (ENN : nn = zlength bs),
    forall (SRCB : bytes_at psegs m pp (to_bytes bs)),
    forall (pb : bptr),
    forall (Ab tb : Z),
    forall (EPV : pp = Ab + 16),
    forall (TB : 16 + zlength bs <= tb),
    forall (INbL : In (pb, Ab, tb) LA),
    forall (Q4 : Ab + tb <= ATOP),
    forall (FBS : Forall (λ b : Z, 0 <= b < 256) bs),
    forall (SNR : 0 < nn <= 65536),
    let pc4 := (obyte (d_fe d) P pc3).2 : Z in
    forall (P4R : pc3 <= pc4 <= d_fe d),
    let pc5 := (obyte (d_fe d) P pc4).2 : Z in
    forall (P5R : pc4 <= pc5 <= d_fe d),
    let b5 := (obyte (d_fe d) P pc5).1 : Z in
    forall (B5R : 0 <= b5 < 256),
    let pc6 := (obyte (d_fe d) P pc5).2 : Z in
    forall (P6R : pc5 <= pc6 <= d_fe d),
    let b6 := (obyte (d_fe d) P pc6).1 : Z in
    forall (B6R : 0 <= b6 < 256),
    let pc7 := (obyte (d_fe d) P pc6).2 : Z in
    forall (P7R : pc6 <= pc7 <= d_fe d),
    let b7 := (obyte (d_fe d) P pc7).1 : Z in
    let pc8 := (obyte (d_fe d) P pc7).2 : Z in
    forall (P8R : pc7 <= pc8 <= d_fe d),
    let d8 := sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (b0 ≫ 1)) 7) pc8 : DS in
    forall (modeN : N),
    forall (EMODE : Z.of_N modeN = b1 mod 3),
    forall (MR : (modeN < 3)%N),
    forall (off : Z),
    forall (OFR : 0 <= off < nn),
    forall (len : Z),
    forall (LRR : 1 <= len <= nn),
    forall (mask : Z),
    forall (EMK : mask_of b7 = mask),
    forall (MKR : 1 <= mask < 256),
    forall (newn : Z),
    forall (NWR : 1 <= newn <= nn),
    forall (NSN : modeN ≠ 1%N → newn = nn),
    forall (Elen : 1 + (b5 + 256 * b6) mod nn = len),
    forall (C3LV : mv_live c3 = d_live d),
    forall (C3H : mv_h c3 = mv_h c),
    forall (C3A : mv_arena c3 = mv_arena c),
    forall (m2 : mem),
    forall (V2 : VAT psegs m2 (ac_sp F + 520) (set_pc c3 pc8)),
    forall (MU12 : munch [(ac_sp F + 536, ac_sp F + 544); (ac_sp F + 1096, ac_sp F + 1104); (ac_sp F + 264, ac_sp F + 272); (ac_sp F + 280, ac_sp F + 288)] m m2),
    forall (WM12 : wmono psegs m m2),
    forall (SCR56 : rw_cells psegs m2 (ac_sp F) [CB 56 (firstn 56 scr)]),
    forall (WFC8 : vmc_wf (set_pc c3 pc8)),
    forall (KS2 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 27)]),
    forall (LN2 : rw_cells psegs m2 (ac_sp F + 280) [C8 (Z_to_bv 64 nn); CB 232 rest]),
    forall (m3 : mem),
    forall (NC1 : newn <= 65536),
    forall (NC2 : d_live d + (newn + 16) <= 4194304),
    forall (SV3 : rw_cells psegs m3 (ac_sp F + 56) [C8 (Z_to_bv 64 b5); C8 (Z_to_bv 64 (mask_of b7)); C8 (Z_to_bv 64 (b1 mod 3))]),
    forall (MU3 : munch [(ac_sp F + 56, ac_sp F + 80)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    forall (HP2 : RHEAP st (ac_lb F ++ LA ++ LBL) m2),
    forall (HP3 : RHEAP st (ac_lb F ++ LA ++ LBL) m3),
    forall (p : bptr),
    forall (s' : PState),
    forall (u0 u1 u2 q1 q2 q3 q4 q5 q6 q7 u3 u4 u5 u6 : word),
    forall (m4 : mem),
    forall (errv4 : word),
    forall (MI4 : mem_inv psegs m4),
    forall (ST4 : stk psegs m4 (ac_lo F) (bv_unsigned (wz (ac_sp F)))),
    forall (ERR4 : rw_cells psegs m4 (bv_unsigned (wz RATP) + -164) [C4 errv4]),
    forall (AUX4 : rauxv_ok m4 (ac_ab F)),
    forall (HPR : rheap_pres (ac_lb F ++ LA ++ LBL) (bv_unsigned (wz (ac_sp F))) m3 m4),
    forall (SOE : ps_so s' = ps_so st),
    forall (A : Z),
    forall (junk : list byte),
    forall (HEAP4 : RHEAP s' ((p, A, newn + 16) :: ac_lb F ++ LA ++ LBL) m4),
    forall (BLK : rw_cells psegs m4 A [CB (Z.to_nat (newn + 16)) junk]),
    forall (BA1 : 0 < A),
    implM psegs ((' (copy', lenr) <- (if (modeN =? 0)%N then ret (set_nthN (Z.to_N off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) (Z.lxor (nthN (Z.to_N off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) 0) mask), 0) else if (modeN =? 2)%N then fb <- dsl_fill (Z.to_N (if newn - off <? len then newn - off else len));; ret (firstn (Z.to_nat off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) ++ fb ++ skipn (Z.to_nat (off + (if newn - off <? len then newn - off else len))) (map byte_of (zfirstn newn bs) ++ repeatN 0 0), if newn - off <? len then newn - off else len) else ret (map byte_of (zfirstn newn bs) ++ repeatN 0 0, len));; znote ps_so set_so_ps (s "mutate kind=" ++ (if kf then s "zbuf" else s "raw") ++ s " mode=" ++ udecN modeN ++ s " src=" ++ udecZ nn ++ s " off=" ++ udecZ off ++ s " len=" ++ udecZ (if (modeN =? 2)%N then lenr else 0) ++ s " mask=" ++ hex2 mask ++ nl);;; zreport ps_so set_so_ps (s "  out") 0 copy';;; dsl_hput Lz (z_killD zkill_def zkill_inf) kind (Some (obj_of_kind kind copy')) newn;;; ret DSL_OK) (zgrantP d8 p (newn + 16))) s' (ATT F d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 P27_RA_MALLOC) (wz (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (wz RATP) u0 u1 u2 (Z_to_bv 64 (b0 mod 2)) (Z_to_bv 64 (256 * b6)) (Z_to_bv 64 A) q1 q2 q3 q4 q5 q6 q7 (Z_to_bv 64 newn) (Z_to_bv 64 (b0 mod 2 + 1)) (Z_to_bv 64 nn) (Z_to_bv 64 (newn + 16)) (Z_to_bv 64 off) (Z_to_bv 64 (ac_sp F + 1096)) (Z_to_bv 64 (Z.of_N modeN)) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 pp) (Z_to_bv 64 2) u3 u4 u5 u6) FR (ret_pc (Z_to_bv 64 P27_RA_MALLOC)) fc None m4 (seg_rom psegs)).
  Proof.
    intros F d st m FR fc AOK c LA LBL REL WF BAND CH SC HP LR AEF SO P PAY CFG IB1 IB2 IB3 UP UR DINV FRM CE ALO AAB AB47 INB S1 S2 R1 R4 VC1 VC2 VC3 VLV SPB RM3 scr loc LC rest b0 B0R pc1 P1R b1 pc2 P2R kf kind pc3 P3R EKF EKD c3 ESH pp nn PPR bs ENN SRCB pb Ab tb EPV TB INbL Q4 FBS SNR pc4 P4R pc5 P5R b5 B5R pc6 P6R b6 B6R pc7 P7R b7 pc8 P8R d8 modeN EMODE MR off OFR len LRR mask EMK MKR newn NWR NSN Elen C3LV C3H C3A m2 V2 MU12 WM12 SCR56 WFC8 KS2 LN2 m3 NC1 NC2 SV3 MU3 WM3 HP2 HP3 p s' u0 u1 u2 q1 q2 q3 q4 q5 q6 q7 u3 u4 u5 u6 m4 errv4 MI4 ST4 ERR4 AUX4 HPR SOE A junk HEAP4 BLK BA1.
    rewrite ?(unsigned_lit (ac_sp F)) in ST4, HPR by lia. rewrite (unsigned_lit RATP) in ERR4 by (unfold RATP; lia). unfold RATP in ERR4.
    replace (RTP + -164) with RERRNO in ERR4 by reflexivity.
    rewrite (ret_pc_even P27_RA_MALLOC) by (unfold P27_RA_MALLOC; cbn; lia).
    assert (HEAP4' : RHEAP s' (ac_lb F ++ ((p, A, newn + 16) :: LA) ++ LBL) m4).
    { eapply RMalloc_iface.RHEAP_perm; [exact HEAP4|]. apply Permutation_cons_app. apply Permutation_refl. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HEAP4' ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as (BB1 & BB2 & BB3 & BB4 & BB5).
    cbn [blk_addr blk_size fst snd] in BB1, BB2, BB3, BB4, BB5.
    assert (FBS' : Forall (fun b => 0 <= b < 256) (zfirstn newn bs)) by (unfold zfirstn; apply bytes_ok_firstn; exact FBS).
    assert (ECOPY : map byte_of (zfirstn newn bs) ++ repeatN 0 0 = zfirstn newn bs) by (rewrite (map_byte_of_id _ FBS'); cbn; rewrite app_nil_r; reflexivity).
    rewrite !ECOPY.
    assert (CL : zlength (zfirstn newn bs) = newn) by (clear - NWR ENN; change DslBytes.byte with Z in *; unfold zfirstn, zlength in *; rewrite length_firstn; lia).
    assert (CLn : Z.of_nat (length (zfirstn newn bs)) = newn) by (unfold zlength in CL; exact CL).
    assert (PPE : Ab + 16 = pp /\ pp + newn <= Ab + tb /\ Ab + tb <= ATOP) by (clear - EPV TB Q4 NWR ENN; change DslBytes.byte with Z in *; unfold zlength in *; lia).
    assert (SRCB4 : bytes_at psegs m4 pp (to_bytes (zfirstn newn bs))).
    { assert (SRC0 : bytes_at psegs m pp (to_bytes (zfirstn newn bs))).
      { unfold zfirstn. rewrite to_bytes_firstn. rewrite <- (firstn_skipn (Z.to_nat newn) (to_bytes bs)) in SRCB. apply (proj1 (proj1 (bytes_at_app _ _ _ _ _) SRCB)). }
      eapply rheap_pres_bytes_at; [exact HPR| | right; right; exists (pb, Ab, tb); split; [apply in_or_app; right; apply in_or_app; left; exact INbL| cbn [blk_addr blk_size fst snd]; rewrite to_bytes_length; change DslBytes.byte with Z in *; clear - PPE CLn; lia]].
      eapply bytes_at_transport; [eapply bytes_at_transport; [exact SRC0| exact MU12| cbn; rewrite to_bytes_length; change DslBytes.byte with Z in *; clear - PPE CLn S1; lia]| exact MU3| cbn; rewrite to_bytes_length; change DslBytes.byte with Z in *; clear - PPE CLn S1; lia]. }
    assert (RIDE4 : forall A0 cs, rw_cells psegs m2 A0 cs -> ac_sp F + 80 <= A0 -> rw_cells psegs m4 A0 cs).
    { intros A0 cs H LO0. eapply rheap_pres_rw_cells; [exact HPR| | left; lia]. eapply rw_cells_transport; [exact H| exact MU3| exact WM3| cbn; lia]. }
    assert (V4 : VAT psegs m4 (ac_sp F + 520) (set_pc c3 pc8)) by (unfold VAT in *; apply RIDE4; [exact V2| lia]).
    assert (SV4 : rw_cells psegs m4 (ac_sp F + 56) [C8 (Z_to_bv 64 b5); C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 (Z.of_N modeN))]).
    { rewrite EMK, <- EMODE in SV3. eapply rheap_pres_rw_cells; [exact HPR| exact SV3| left; lia]. }
    assert (DJ : forall bq, In bq (LA ++ LBL) \/ In bq (ac_lb F) -> blk_addr bq + blk_size bq <= A \/ A + (newn + 16) <= blk_addr bq).
    { intros bq Hb. exact (P_A27_G2.fresh_disjoint F s' LA LBL m4 p A (newn + 16) bq HEAP4' Hb). }
    (* ---- M34: memset, header, memcpy ---- *)
    apply implM_prefix.
    eapply (tr_M34_r2 _ (ac_sp F) (b0 mod 2) (b0 mod 2 + 1) pp nn (Z.of_N modeN) b5 b6 mask off newn A (set_pc c3 pc8) junk (to_bytes (zfirstn newn bs)) m4 FR fc);
      [clear - SPB; lia| clear - SPB; lia| exact V4| exact WFC8| exact MI4| exact SV4| exact BLK| exact BA1| clear - BB4 CE ALO; lia| exact SRCB4| rewrite to_bytes_length; clear - CLn; change DslBytes.byte with Z in *; lia
      | pose proof (DJ (pb, Ab, tb) (or_introl (in_or_app _ _ _ (or_introl INbL)))) as X; cbn [blk_addr blk_size fst snd] in X; clear - X EPV TB NWR ENN; change DslBytes.byte with Z in *; unfold zlength in *; lia
      | clear - Q4 EPV TB NWR ENN S1; change DslBytes.byte with Z in *; unfold zlength in *; lia
      | clear; lia| clear; lia| exact (proj1 PPR)| clear - PPE CE ALO AAB AB47; lia| clear - SNR; lia| clear - MR; lia| exact B5R| exact B6R
      | clear - MKR; lia| exact OFR| clear - NC1 NWR; lia
      | replace (mv_live (set_pc c3 pc8)) with (mv_live c3) by (clear; destruct c3; reflexivity); rewrite C3LV; exact NC2|].
    cbv zeta. intros m5 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 V5 BLK5 SV5 SRC5 MU5 WM5 MI5. apply evt_done.
    replace ((b5 + 256 * b6) mod nn + 1) with len by (clear - Elen; lia). clear Elen.
    replace (len - 1 + 1) with len by lia || idtac.
    rewrite <- EKD, <- EKF.
    set (c8 := set_arena (set_pc c3 pc8) A (mv_live (set_pc c3 pc8) + (newn + 16))) in *.
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) BLK5) as [HDR5 CPY5]. cbn [cells_size csize Nat.add] in CPY5.
    replace (A + Z.of_nat 16) with (A + 16) in CPY5 by lia.
    assert (EA38 : mv_arena (set_pc c3 pc8) = mv_arena c) by (rewrite <- C3A; clear; destruct c3; reflexivity). rewrite EA38 in HDR5.
    assert (EL38 : mv_live (set_pc c3 pc8) = d_live d) by (rewrite <- C3LV; clear; destruct c3; reflexivity).
    assert (RIDE5 : forall A0 cs, rw_cells psegs m2 A0 cs -> ac_sp F + 80 <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2^64 ->
                    (A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 + 176 \/ ac_sp F + 520 + 192 <= A0) -> rw_cells psegs m5 A0 cs).
    { intros A0 cs H LO0 HI0 DV. eapply rw_cells_transport; [apply RIDE4; [exact H| exact LO0]| exact MU5| exact WM5| cbn; clear - LO0 HI0 DV BB4 CE ALO; lia]. }
    assert (TBLK : forall bq A0 cs, In bq (LA ++ LBL) -> blk_addr bq <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr bq + blk_size bq -> rw_cells psegs m A0 cs -> rw_cells psegs m5 A0 cs).
    { intros bq A0 cs Hb B1q B2q H.
      assert (HbL : In bq (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (W1q & _ & _ & W4q & _).
      pose proof (DJ bq (or_introl Hb)) as DJq.
      eapply rw_cells_transport; [| exact MU5| exact WM5| cbn; clear - B1q B2q W1q W4q DJq CE ALO; lia].
      eapply rheap_pres_rw_cells; [exact HPR| | right; right; exists bq; split; [exact HbL| lia]].
      eapply rw_cells_transport; [| exact MU3| exact WM3| cbn; clear - B1q B2q W1q W4q CE ALO; lia].
      eapply rw_cells_transport; [exact H| exact MU12| exact WM12| cbn; clear - B1q B2q W1q W4q CE ALO; lia]. }
    assert (STAT : forall A0 cs, rw_cells psegs m A0 cs -> PRELRO_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= AddrP.img_hi ->
                   (A0 + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A0) -> (A0 + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A0) ->
                   (A0 + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A0) -> (A0 + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A0) ->
                   rw_cells psegs m5 A0 cs).
    { intros A0 cs H G1 G2 X1 X2 X3 X4.
      eapply rw_cells_transport; [| exact MU5| exact WM5| cbn; unfold PRELRO_LO in G1; clear - G1 G2 BB5 BB4 CE ALO; lia].
      eapply rheap_pres_rw_cells; [exact HPR| | right; left; repeat split; assumption].
      eapply rw_cells_transport; [| exact MU3| exact WM3| cbn; unfold PRELRO_LO in G1; clear - G1 G2 S2; lia].
      eapply rw_cells_transport; [exact H| exact MU12| exact WM12| cbn; unfold PRELRO_LO in G1; clear - G1 G2 S2; lia]. }
    assert (PNT : forall a, 0 <= a < 2^64 -> PRELRO_LO <= a < AddrP.img_hi -> ~ ralloc_static a -> m5 (wa a) = m (wa a)).
    { intros a Ha G1 G2. rewrite (MU5 (wa a)) by (rewrite wa_unsigned by lia; cbn; unfold PRELRO_LO in G1; clear - G1 BB5 BB4 CE ALO; lia).
      rewrite (proj1 (HPR a Ha ltac:(right; left; split; [exact G1| exact G2]))).
      rewrite (MU3 (wa a)) by (rewrite wa_unsigned by lia; cbn; unfold PRELRO_LO in G1; clear - G1 S2; lia).
      rewrite (MU12 (wa a)) by (rewrite wa_unsigned by lia; cbn; unfold PRELRO_LO in G1; clear - G1 S2; lia). reflexivity. }
    unfold PRELRO_LO in STAT, PNT.   (* PRELRO_LO is a Definition over an AddrP numeral notation: lia sees the numeral *)
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST4| exact MU5| exact WM5| cbn; clear - BB4 CE ALO; lia]).
    assert (HP5 : RHEAP s' (ac_lb F ++ ((p, A, newn + 16) :: LA) ++ LBL) m5).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP4'| exact MU5| exact WM5|].
      constructor; [right; right; exists (p, A, newn + 16); split; [apply in_or_app; right; apply in_or_app; left; left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor]. }
    assert (DINV8 : dinv d8).
    { subst d8. destruct DINV as [W0 L0 A0' H0 HB HID]. constructor; dproj; try assumption.
      rewrite ESH. clear - WF B0R P1R P2R P3R P4R P5R P6R P7R P8R. destruct WF; constructor; dvcbn; try assumption; try lia. }
    assert (MF8 : mf 0 d d8) by (subst d8; clear - VC2 P1R P2R P3R P4R P5R P6R P7R P8R; constructor; dvcbn; try reflexivity; try lia; eexists []; reflexivity).
    pose proof SC as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _).
    assert (LA3 : (3 <= length LA)%nat) by (rewrite ELA, length_app; cbn; lia).
    (* ---- GOPEN at m5 ---- *)
    pose proof (zgrantP_fields d8 p (newn + 16)) as (ZS & ZN & ZC & ZP & ZH & ZT & ZB & ZA & ZL & ZO).
    pose proof (rd_fields d pc1 (Z.shiftr b0 1) 7 pc8) as (DS8 & DN8 & DC8 & DP8 & DH8 & DT8 & DB8 & DA8 & DL8 & DO8 & DPC8 & DFE8). fold d8 in DS8, DN8, DC8, DP8, DH8, DT8, DB8, DA8, DL8, DO8, DPC8, DFE8.
    assert (GO : P_A27_G2.GOPEN librep hp F d8 (zgrantP d8 p (newn + 16)) s' m5 c8 LA LBL errv4 p A newn)
      by (exact (mut_go_r2 F d st m m2 m3 m4 m5 c LA LBL b0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 nn newn A p s' errv4
                   REL WF BAND CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 UP UR CE ALO AAB AB47 INB R1 R4 VC1 VC3 VLV SPB B0R
                   P1R P2R P3R ESH P4R P5R P6R P7R P8R NWR C3H MU12 WM12 NC1 NC2 MU3 ERR4 AUX4 HPR SOE BA1 BB4 BB5 DJ V5 MU5 WM5 MI5
                   HDR5 RIDE5 TBLK STAT PNT ST5 HP5)).
    (* ---- the rest: PH2 ---- *)
    assert (EPW8 : pws c8 = pws c) by (unfold pws; subst c8; rewrite <- C3H; clear; destruct c3; reflexivity).
    assert (K275 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 27)])
      by (apply RIDE5; [exact KS2| clear - SPB; lia| cbn; clear - SPB; lia| cbn; left; clear - SPB; lia]).
    assert (LN5 : rw_cells psegs m5 (ac_sp F + 280) [C8 (Z_to_bv 64 nn); CB 232 rest])
      by (apply RIDE5; [exact LN2| clear - SPB; lia| cbn; clear - SPB; lia| cbn; left; clear - SPB; lia]).
    assert (PR5 : presP F (winArmP F) m m5).
    { eapply presP_trans; [eapply presP_of_munch_in; [exact HP| lia| exact MU12| exact WM12| unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF]|].
      { constructor; [cbn; clear; intros; lia|]. constructor; [cbn; clear; intros; lia|]. constructor; [cbn; clear; intros; lia|]. constructor; [cbn; clear; intros; lia| constructor]. }
      eapply presP_trans; [eapply presP_of_munch_in; [exact HP2| lia| exact MU3| exact WM3| unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF]|].
      { constructor; [cbn; clear; intros; lia| constructor]. }
      eapply presP_trans; [eapply (presP_of_rheap_pres F st (LA ++ LBL)); [exact HP3| exact HPR]|].
      eapply (presP_of_m34 F s' LA LBL m4 m5 p A newn); [exact AOK| exact HEAP4'| exact MU5| exact WM5]. }
    eapply (mut_ph2_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_VM LR_ARENA LR_BYTES TW anote_sitePx_r2 PH3
              F d m d8 (zgrantP d8 p (newn + 16)) s' m5 c8 LA LBL errv4 p A kind kf modeN nn off len mask newn pp (zfirstn newn bs) (firstn 56 scr) (Z_to_bv 64 b5));
      try first [exact AOK| reflexivity| exact FRM| exact GO| exact LA3| exact CL| exact FBS'| exact MR| exact SNR| exact OFR| exact LRR| exact MKR| exact NSN| exact SV5| exact K275| exact PR5].
    * intros i oo Hi HPo LP. rewrite ZH, DH8 in HPo. rewrite EPW8. exact (LR_ZSTRM m d (pws c) LA LBL i oo LR Hi HPo LP).
    * replace (length (to_bytes (zfirstn newn bs))) with (Z.to_nat newn) by (rewrite to_bytes_length; clear - CLn; change DslBytes.byte with Z in *; lia). exact CPY5.
    * clear - NWR NC1. lia.
    * rewrite EKF. exact EKD.
    * clear - NWR. lia.
    * exact PPR.
    * eapply rw_cells_transport; [| exact MU5| exact WM5| cbn; clear - BB4 CE ALO; lia].
      eapply rheap_pres_rw_cells; [exact HPR| | left; lia]. eapply rw_cells_transport; [exact SCR56| exact MU3| exact WM3| cbn; lia].
    * exists (le8 (Z_to_bv 64 nn) ++ rest). apply line_merge1. exact LN5.
    * exists loc. apply RIDE5; [eapply rw_cells_transport; [exact LC| exact MU12| exact WM12| cbn; clear - SPB; lia]| clear - SPB; lia| cbn; clear - SPB; lia
                              | cbn; right; clear - SPB; lia].
    * apply zgrantP_dinv; [exact DINV8| clear - NWR NC1; lia| rewrite DL8; exact NC2].
    * apply zgrantP_mf. exact MF8.
    * rewrite ZO, DO8. clear - RM3. lia.
  Qed.

  Lemma mut_ph1_r2 : forall F (d : DS) st m (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MINV F d st m -> pscratch F m -> dinv d -> arm_room d ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 -> frm0 fc ->
    implM psegs (OPMUT d) st (ATT F d m (wz (ac_gp F)) (wz RATP))
      (MS (arm_regsP F ra (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz 27) s11 t3 t4 t5 t6)
          FR (wz (P_ARM_ENTRY 27)) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK MI PSCR DINV ROOM NOK NLE NSK NB0 FRM.
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BAND & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (AI : AINVx F d st m c LA LBL errv) by (repeat (split; [assumption|]); assumption).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (aminv_machine hp F d st m c _ LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & EB1 & EB2).
    pose proof (vw_cur _ WF) as (VC1 & VC2 & VC3). pose proof (vw_prog _ WF) as VPR. pose proof (vw_h_len _ WF) as DHL. pose proof (vw_live _ WF) as VLV.
    (*     speed: the bounds the FOUND branch's side goals need, proved once here while the context is small *)
    assert (KEY : (0 <= d_pc d /\ d_fe d < 2^64) /\ mv_prog c + mv_prog_len c <= ac_lo F /\ (AddrP.img_hi <= ac_sp F /\ ac_sp F + 1328 <= 2^64))
      by (unfold zlength in *; lia).
    destruct KEY as (FEB & HPROG & SPB).
    pose proof (hs_rel_length _ _ _ HSR) as HL. rewrite DHL in HL.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    pose proof PSCR as ((scr & SCR) & (hn & HN0) & (hl & HL0) & (loc & LC)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in HN0, HL0, LC.
    destruct (op_split1 m _ hn HN0) as (k0 & KS). clear HN0.
    destruct (line_split1 m _ hl HL0) as (sn0 & rest & HLN). clear HL0.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) HLN) as [SS REST]. cbn [cells_size csize Nat.add] in REST.
    replace (ac_sp F + 280 + Z.of_nat 8) with (ac_sp F + 288) in REST by lia.
    unfold wz in *.
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite E1; exact PAY).
    assert (PL : Z.of_nat (length P) = mv_prog_len c) by (subst P; rewrite to_bytes_length, E2; reflexivity).
    (* ---- the model's head: flag, choice(3), hget ---- *)
    unfold op_mutateD.
    eapply (implMD_run_bind _ flagD); [intros st0; apply dsl_flag_run0; exact NB0|].
    rewrite (flagD_fun d VPR ltac:(lia)). cbn [fst snd]. fold P.
    pose proof (obyte_range (d_fe d) P (d_pc d) VC2) as [B0R P1R].
    set (b0 := fst (obyte (d_fe d) P (d_pc d))) in *. set (pc1 := snd (obyte (d_fe d) P (d_pc d))) in *.
    eapply implMD_run_bind; [intros st0; apply choice_run27|].
    rewrite (choiceD_fun 3 (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) ltac:(dproj; exact VPR) ltac:(dproj; lia)). cbn [fst snd N.eqb]. dproj. fold P.
    pose proof (obyte_range (d_fe d) P pc1 ltac:(lia)) as [B1R P2R].
    set (b1 := fst (obyte (d_fe d) P pc1)) in *. set (pc2 := snd (obyte (d_fe d) P pc1)) in *.
    cbv zeta.
    set (kf := Z.odd b0). set (kind := if kf then K_ZBUF else K_RAW).
    eapply implMD_run_bind; [intros st0; apply hget_run27|]. unfold hgetD.
    rewrite (choiceD_fun (DSL_HANDLES DslZlib.Lz) (sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc2) ltac:(dproj; exact VPR) ltac:(dproj; lia)). cbn [fst snd]. dproj. fold P.
    change (DSL_HANDLES DslZlib.Lz) with 16%N. cbn [N.eqb]. change (N.to_nat 16) with 16%nat.
    pose proof (obyte_range (d_fe d) P pc2 ltac:(lia)) as [B2R P3R].
    set (b2 := fst (obyte (d_fe d) P pc2)) in *. set (pc3 := snd (obyte (d_fe d) P pc2)) in *.
    rewrite ?sd_pc_sd_pc.
    set (d3 := sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc3) in *.
    assert (ED3h : d_h d3 = d_h d) by (subst d3; reflexivity).
    assert (KFR : 0 <= Z.b2z kf < 2) by (subst kf; destruct (Z.odd b0); cbn; lia).
    assert (EKF : Z.b2z kf = b0 mod 2) by (subst kf; apply b2z_odd_mod2).
    assert (EKD : kind = b0 mod 2 + 1) by (subst kind kf; rewrite <- EKF; unfold K_ZBUF, K_RAW; destruct (Z.odd b0); reflexivity).
    assert (KD12 : kind = K_RAW \/ kind = K_ZBUF) by (subst kind; destruct kf; [right| left]; reflexivity).
    pose proof (hscan_mscan hp 16 0 b2 kind (d_h d) (mv_h c) HSR DHL B2R ltac:(lia)) as HSC. cbn [Z.to_N] in HSC.
    rewrite HSC.
    (* the machine's view of the three reads *)
    pose proof (m1_views c P) as (EFB & EMB & EMV & ECHB & ECHP). rewrite E5, E3 in EFB, EMB, EMV, ECHB, ECHP.
    fold b0 pc1 in EFB, EMB, EMV, ECHB, ECHP. fold pc1 in EMB, EMV, ECHB, ECHP. fold b1 pc2 in EMB, EMV, ECHB, ECHP. fold pc2 in ECHB, ECHP. fold b2 in ECHB. fold pc3 in ECHP.
    assert (EV3 : set_pc (mode_vmc c P) (chpc (mode_vmc c P)) = set_pc (set_pc (set_bits (set_pc c pc1) (b0 / 2) 7) pc2) pc3) by (rewrite ECHP, EMV; reflexivity).
    set (c3 := set_pc (set_pc (set_bits (set_pc c pc1) (b0 / 2) 7) pc2) pc3) in *.
    assert (ESH : Z.shiftr b0 1 = b0 / 2) by (rewrite (Z.shiftr_div_pow2 b0 1) by lia; reflexivity).
    assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3) by (subst d3 c3; rewrite ESH; vm_rel_from REL).
    assert (WF3 : vm_wf d3) by (subst d3; rewrite ESH; destruct WF; constructor; dvcbn; try assumption; try lia).
    assert (MF3 : mf 0 d d3) by (subst d3; constructor; dvcbn; try reflexivity; try lia; eexists []; reflexivity).
    (* ---- M1 on the machine ---- *)
    apply implM_prefix.
    change (arm_regsP F ra (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 27) s11 t3 t4 t5 t6)
      with (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) ra (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 27) s11 t3 t4 t5 t6).
    eapply (tr_M1_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) 27 c P (Z_to_bv 64 k0) (Z_to_bv 64 sn0) m FR fc);
      [lia| lia| exact V| exact WFC| exact MEMI| exact PB| exact PL| lia| rewrite E3, E5; exact VC2| rewrite E5, E2; exact VC3| exact KS| exact SS| lia| |].
    - (* SKIP: no live handle of the kind / an empty one / a null one *)
      cbv zeta. intros m1 y10 y11 y12 y13 y14 y15 y16 y20 COND V1 KS1 [sv SS1] MU1 WM1 MI1. apply evt_done.
      rewrite EV3 in V1. rewrite ECHB, EFB, EMB in *. rewrite <- EKD in COND.
      assert (LN1 : rw_cells psegs m1 (ac_sp F + 280) [C8 sv; CB 232 rest]).
      { apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact SS1|]. cbn [cells_size csize Nat.add]. replace (ac_sp F + 280 + Z.of_nat 8) with (ac_sp F + 288) by lia.
        eapply rw_cells_transport; [exact REST| exact MU1| exact WM1| cbn; lia]. }
      assert (GO : implM psegs (ret DSL_SKIP d3) st (ATT F d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
                     (MS (mkR (Z_to_bv 64 P27_RA_HGET) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (b0 mod 2)) s1 y10 y11 y12 y13 y14 y15 y16 a7 s2
                              (Z_to_bv 64 (b0 mod 2 + 1)) y20 (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + 1096)) (Z_to_bv 64 (b1 mod 3)) (Z_to_bv 64 P_FNV_BASIS)
                              (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 2) t3 t4 t5 t6) FR (Z_to_bv 64 P27_SKIP) fc None m1 (seg_rom psegs))).
      { apply implMD_ret. unfold DSL_SKIP.
        assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
        eapply (mut_skip_r2 librep hp LR_FRAME LR_VM F d d3 st m m1 c c3 LA LBL errv _ scr loc rest sv);
          try first [exact AOK| exact FRM| exact AI| exact DINV| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL3| exact WF3| exact MF3| exact KS1| exact LN1].
        + unfold wbelow, P_LOCALS_OFF. clear - F ALO. repeat constructor; cbn; lia.
        + subst c3. reflexivity.
        + subst c3. reflexivity.
        + subst d3. reflexivity. + subst d3. reflexivity. + subst d3. reflexivity. + subst d3. reflexivity.
        + subst d3. reflexivity. + subst d3. reflexivity. + subst d3. reflexivity. + subst d3. reflexivity. + subst d3. reflexivity.
        + eapply rw_cells_transport; [exact SCR| exact MU1| exact WM1| cbn; lia].
        + eapply rw_cells_transport; [exact LC| exact MU1| exact WM1| cbn; lia].
        + clear - F ALO. repeat constructor; cbn; lia. }
      destruct COND as [NONE|(slot & SOME & ZZ)].
      + rewrite NONE. exact GO.
      + rewrite SOME. pose proof (mscan_range _ _ _ _ _ _ SOME) as [SR SK].
        destruct (nth_error (mv_h c) (Z.to_nat slot)) as [[[kd pp] nn]|] eqn:NTH; [| apply nth_error_None in NTH; lia].
        pose proof (hs_rel_nth_error hp _ _ _ _ _ _ HSR NTH) as (HK & HPP & PPR & HNN). rewrite nthN_nth.
        rewrite ?Z_nat_N by lia. try replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) by lia.
        rewrite (nth_error_nth _ _ hzero NTH) in ZZ. unfold hnn, hpp in ZZ. cbn [fst snd] in ZZ.
        destruct (h_p (nth (Z.to_nat slot) (d_h d) h_empty)) as [o|] eqn:EP.
        * destruct ZZ as [ZN|ZP]; [rewrite <- HNN, ZN; cbn [Z.eqb]; exact GO|].
          exfalso. subst pp. pose proof (LR_HP_NZ o 0 HPP). lia.
        * exact GO.
    - (* found: a live handle of the kind with n <> 0 *)
      cbv zeta. intros m1 slot y11 y12 y13 y14 y15 y16 SOME HN1 HP1 V1 KS1 SS1 MU1 WM1 MI1. apply evt_done.
      rewrite EV3 in V1. rewrite ECHB, EFB, EMB in *. rewrite <- EKD in SOME. rewrite SOME. cbv beta iota.
      pose proof (mscan_range _ _ _ _ _ _ SOME) as [SR SK].
      destruct (nth_error (mv_h c) (Z.to_nat slot)) as [[[kd pp] nn]|] eqn:NTH; [| exfalso; apply nth_error_None in NTH; lia].
      pose proof (hs_rel_nth_error hp _ _ _ _ _ _ HSR NTH) as (HK & HPP & PPR & HNN).
      rewrite (nth_error_nth _ _ hzero NTH) in HN1, HP1, SS1, SK |- *. unfold hnn, hpp, hkd in HN1, HP1, SS1, SK |- *. cbn [fst snd] in HN1, HP1, SS1, SK |- *.
      rewrite nthN_nth. rewrite ?Z_nat_N by lia. try replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) by lia.
      set (eD := nth (Z.to_nat slot) (d_h d) h_empty) in *.
      destruct (h_p eD) as [o|] eqn:EP.
      2:{ exfalso. apply HP1. apply (proj1 (LR_HP_NONE pp)). exact HPP. }
      cbv beta iota. rewrite <- HNN. replace (nn =? 0) with false by (symmetry; apply Z.eqb_neq; exact HN1).
      assert (IN : In eD (d_h d)) by (subst eD; apply nth_In; lia).
      pose proof (LR_KINDS m d (pws c) LA LBL eD LR IN) as (KDF & KIF & K0F & _ & KRF & KZF).
      assert (OBS : exists bs, o = ZO_raw bs \/ o = ZO_zbuf bs).
      { rewrite HK in SK. destruct KD12 as [K1|K2].
        - destruct (proj1 KRF ltac:(congruence)) as [bs Hb]. exists bs. left. congruence.
        - destruct (proj1 KZF ltac:(congruence)) as [bs Hb]. exists bs. right. congruence. }
      destruct OBS as [bs OBS].
      assert (EPN : h_p (nthN (Z.to_N slot) (d_h d) h_empty) = Some o)
        by (rewrite nthN_nth; replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) by lia; exact EP).
      pose proof (LR_BYTES m d (pws c) LA LBL (Z.to_N slot) o bs LR ltac:(lia) EPN OBS) as (ENN & SRCB & pb & Ab & tb & INb & EPV & TB).
      rewrite (pws_nthN c slot kd pp nn ltac:(lia) NTH) in SRCB, EPV.
      rewrite nthN_nth in ENN. replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) in ENN by lia. fold eD in ENN. rewrite <- HNN in ENN.
      assert (EZB : zobj_bytes o = bs) by (destruct OBS as [-> | ->]; reflexivity). rewrite EZB.
      pose proof (in_lib_arena _ _ INb) as INbL.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact INbL)) as (Q1 & Q2 & Q3 & Q4 & Q5).
      cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
      pose proof (arena_chain_sizes _ _ _ _ _ CH INbL) as TBR. cbn [blk_size snd] in TBR.
      pose proof (hbytes_of_dinv d (Z.to_N slot) o bs DINV EPN OBS) as FBS.
      assert (SNR : 0 < nn <= 65536) by (unfold zlength in ENN, TB; lia).
      (*     speed: the propositional facts used up above (iffs / disjunctions / disequalities) leave the context, so later lias
         do not case-split over them *)
      clear SR SK HN1 HP1 IN KDF KIF K0F KRF KZF OBS KD12 EP KFR.
      (* ---- the five operand bytes ---- *)
      subst d3.
      eapply implMD_run_bind; [intros st0; apply u16_run27|].
      rewrite (u16D_fun (sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc3) ltac:(dproj; exact VPR) ltac:(dproj; lia)). cbn [fst snd]. dproj. fold P. rewrite u16_fun_eq. cbn [fst snd].
      pose proof (obyte_range (d_fe d) P pc3 ltac:(lia)) as [B3R P4R].
      set (b3 := fst (obyte (d_fe d) P pc3)) in *. set (pc4 := snd (obyte (d_fe d) P pc3)) in *.
      pose proof (obyte_range (d_fe d) P pc4 ltac:(lia)) as [B4R P5R].
      set (b4 := fst (obyte (d_fe d) P pc4)) in *. set (pc5 := snd (obyte (d_fe d) P pc4)) in *.
      eapply implMD_run_bind; [intros st0; apply u16_run27|].
      rewrite (u16D_fun (sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc5) ltac:(dproj; exact VPR) ltac:(dproj; lia)). cbn [fst snd]. dproj. fold P. rewrite u16_fun_eq. cbn [fst snd].
      pose proof (obyte_range (d_fe d) P pc5 ltac:(lia)) as [B5R P6R].
      set (b5 := fst (obyte (d_fe d) P pc5)) in *. set (pc6 := snd (obyte (d_fe d) P pc5)) in *.
      pose proof (obyte_range (d_fe d) P pc6 ltac:(lia)) as [B6R P7R].
      set (b6 := fst (obyte (d_fe d) P pc6)) in *. set (pc7 := snd (obyte (d_fe d) P pc6)) in *.
      eapply implMD_run_bind; [intros st0; apply choice_run27|].
      rewrite (choiceD_fun 255 (sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc7) ltac:(dproj; exact VPR) ltac:(dproj; lia)). cbn [fst snd N.eqb]. dproj. fold P.
      pose proof (obyte_range (d_fe d) P pc7 ltac:(lia)) as [B7R P8R].
      set (b7 := fst (obyte (d_fe d) P pc7)) in *. set (pc8 := snd (obyte (d_fe d) P pc7)) in *.
      set (d8 := sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc8) in *.
      set (modeN := (Z.to_N b1 mod 3)%N) in *. assert (EmodeN : modeN = (Z.to_N b1 mod 3)%N) by reflexivity. clearbody modeN.
      assert (EMODE : Z.of_N modeN = b1 mod 3) by (rewrite EmodeN, N2Z.inj_mod, Z2N.id by lia; reflexivity).
      assert (MR : (modeN < 3)%N) by (rewrite EmodeN; apply N.mod_upper_bound; lia). clear EmodeN.
      set (off := (b3 + 256 * b4) mod nn) in *. assert (Eoff : (b3 + 256 * b4) mod nn = off) by reflexivity. clearbody off.
      assert (OFR : 0 <= off < nn) by (rewrite <- Eoff; apply Z.mod_pos_bound; lia).
      set (len := 1 + (b5 + 256 * b6) mod nn) in *. assert (Elen : 1 + (b5 + 256 * b6) mod nn = len) by reflexivity. clearbody len.
      assert (LRR : 1 <= len <= nn) by (rewrite <- Elen; pose proof (Z.mod_pos_bound (b5 + 256 * b6) nn ltac:(lia)); lia).
      set (mask := 1 + Z.of_N (Z.to_N b7 mod 255)) in *. assert (Emask : 1 + Z.of_N (Z.to_N b7 mod 255) = mask) by reflexivity. clearbody mask.
      assert (EMK : mask_of b7 = mask).
      { rewrite <- Emask. unfold mask_of. destruct (Z.eqb_spec b7 255) as [E|NE].
        - rewrite E. reflexivity.
        - rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 255) with 255. rewrite Z.mod_small by lia. lia. }
      assert (MKR : 1 <= mask < 256) by (rewrite <- EMK; unfold mask_of; clear - B7R; destruct (Z.eqb_spec b7 255); lia). clear Emask.
      set (newn := if (modeN =? 1)%N then (if off =? 0 then 1 else off) else nn) in *.
      assert (Enewn : (if (modeN =? 1)%N then (if off =? 0 then 1 else off) else nn) = newn) by reflexivity. clearbody newn.
      assert (ENW : newn_of (Z.of_N modeN) off nn = newn).
      { rewrite <- Enewn. unfold newn_of. destruct (N.eqb_spec modeN 1) as [EM1|EM1]; destruct (Z.eqb_spec (Z.of_N modeN) 1) as [EM2|EM2]; try reflexivity; exfalso; clear - EM1 EM2; lia. }
      assert (NWR : 1 <= newn <= nn /\ (modeN <> 1%N -> newn = nn)).
      { rewrite <- Enewn. clear - MR OFR. destruct (N.eqb_spec modeN 1); [destruct (Z.eqb_spec off 0)|]; split; intros; first [lia| congruence]. }
      destruct NWR as [NWR NSN].
      clear Enewn.
      assert (EQS : boxed ((b3 + 256 * b4) mod nn = off /\ 1 + (b5 + 256 * b6) mod nn = len)) by (split; [exact Eoff| exact Elen]). clear Eoff Elen.
      assert (EL8 : d_live d8 = d_live d) by (subst d8; dproj; reflexivity).
      assert (C3F : mv_prog c3 = mv_prog c /\ mv_prog_len c3 = mv_prog_len c /\ mv_frame_end c3 = d_fe d /\ mv_pc c3 = pc3 /\ mv_live c3 = d_live d /\ mv_h c3 = mv_h c /\ mv_arena c3 = mv_arena c)
        by (subst c3; destruct c; cbn; rewrite <- E5, <- E26; cbn; repeat split; reflexivity).
      destruct C3F as (C3P & C3L & C3FE & C3PC & C3LV & C3H & C3A).
      pose proof (vw_prog_len _ WF) as VPL.
      assert (WFC3 : vmc_wf c3)
        by (subst c3; clear - WFC FEB VC2 B0R P1R P2R P3R; apply set_pc_wf; [apply set_pc_wf; [apply set_bits_wf; [apply set_pc_wf; [exact WFC| lia]| lia| lia]| lia]| lia]).
      assert (PB1 : u8ro psegs m1 (mv_prog c) P) by (unfold u8ro in PB |- *; eapply bytes_at_transport; [exact PB| exact MU1| cbn; clear - HPROG PL ALO; lia]).
      (* ---- M2a: the five operand reads on the machine ---- *)
      apply implM_prefix.
      eapply (tr_M2a_r2 _ (ac_sp F) (ac_cfg F) (b0 mod 2) (b0 mod 2 + 1) pp nn (b1 mod 3) c3 P m1 FR fc);
        [clear - SPB; lia| clear - SPB; lia| exact V1| exact WFC3| exact MI1| rewrite C3P; exact PB1| rewrite C3L; exact PL| rewrite C3P, C3L; clear - HPROG ALO; lia
        | rewrite C3PC, C3FE; clear - P3R; lia| rewrite C3FE, C3L, E2; exact VC3
        | clear; lia| clear; lia| exact PPR| clear - SNR; lia| clear; lia|].
      intros m2 y11' y12'. rewrite C3FE, C3PC, rd5_eq. cbv zeta. cbn [fst snd].
      fold b3 pc4. fold pc4. fold b4 pc5. fold pc5. fold b5 pc6. fold pc6. fold b6 pc7. fold pc7. fold b7 pc8. fold pc8.
      intros V2 MU2 WM2 MI2.
      assert (MU12 : munch [(ac_sp F + 536, ac_sp F + 544); (ac_sp F + 1096, ac_sp F + 1104); (ac_sp F + 264, ac_sp F + 272); (ac_sp F + 280, ac_sp F + 288)] m m2).
      { eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn. intros x Hx. clear - Hx. tauto. }
      assert (WM12 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      assert (SCR2 : rw_cells psegs m2 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact SCR| exact MU12| exact WM12| cbn; lia]).
      destruct (scr_split3 m2 (ac_sp F) scr SCR2) as (w1 & w2 & w3 & SCR56 & SV2).
      assert (WFC8 : vmc_wf (set_pc c3 pc8)) by (apply set_pc_wf; [exact WFC3| clear - FEB VC2 P1R P2R P3R P4R P5R P6R P7R P8R; lia]).
      assert (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU12| exact WM12| cbn; lia]).
      assert (KS2 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 27)]) by (eapply rw_cells_transport; [exact KS1| exact MU2| exact WM2| cbn; lia]).
      assert (LN2 : rw_cells psegs m2 (ac_sp F + 280) [C8 (Z_to_bv 64 nn); CB 232 rest]).
      { apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [eapply rw_cells_transport; [exact SS1| exact MU2| exact WM2| cbn; lia]|].
        cbn [cells_size csize Nat.add]. replace (ac_sp F + 280 + Z.of_nat 8) with (ac_sp F + 288) by lia.
        eapply rw_cells_transport; [exact REST| exact MU12| exact WM12| cbn; lia]. }
      eapply (tr_M2b_r2 _ (ac_sp F) (ac_cfg F) (b0 mod 2) (b0 mod 2 + 1) pp nn (b1 mod 3) b3 b4 b5 b6 (mask_of b7) (set_pc c3 pc8) w1 w2 w3 m2 FR fc);
        [clear - SPB; lia| clear - SPB; lia| exact V2| exact WFC8| exact MI2| exact SV2| clear; lia| clear; lia| exact PPR| clear - SNR; lia| clear; lia
        | exact B3R| exact B4R| exact B5R| exact B6R
        | unfold mask_of; clear - B7R; destruct (Z.eqb_spec b7 255); lia
        | replace (mv_live (set_pc c3 pc8)) with (mv_live c3) by (clear; destruct c3; reflexivity); rewrite C3LV; clear - VLV; lia| |].
      + (* a cap refuses: SKIP *)
        cbv zeta. intros y10' y11'' y18 y21 CAP. apply evt_done.
        unfold boxed in EQS. destruct EQS as [Eoff Elen]. rewrite Eoff in CAP. rewrite Eoff. rewrite EMK. rewrite <- EMODE in CAP. rewrite <- EMODE. rewrite ENW in CAP. clear Eoff Elen.
        eapply (dup_refuse newn bs _ d8 st); [clear - NWR ENN; change DslBytes.byte with Z in *; unfold zlength in *; lia| rewrite EL8, <- C3LV; replace (mv_live c3) with (mv_live (set_pc c3 pc8)) by (clear; destruct c3; reflexivity); exact CAP|].
        cbv beta iota. apply implMD_ret. unfold DSL_SKIP. rewrite <- EKD, EMODE.
        eapply (mut_skip_r2 librep hp LR_FRAME LR_VM F d d8 st m m2 c (set_pc c3 pc8) LA LBL errv _ (firstn 56 scr ++ le8 w1 ++ le8 w2 ++ le8 w3) loc rest (Z_to_bv 64 nn));
          try first [exact AOK| exact FRM| exact AI| exact DINV| exact MU12| exact WM12| exact MI2| exact ST2| exact V2| exact KS2| exact LN2].
        * unfold wbelow, P_LOCALS_OFF. clear - F ALO. repeat constructor; cbn; lia.
        * subst d8 c3. rewrite ESH. vm_rel_from REL.
        * subst d8. rewrite ESH. clear - WF B0R P1R P2R P3R P4R P5R P6R P7R P8R. destruct WF; constructor; dvcbn; try assumption; try lia.
        * rewrite <- C3A. destruct c3; reflexivity.
        * rewrite <- C3H. destruct c3; reflexivity.
        * subst d8; dproj; reflexivity. * subst d8; dproj; reflexivity. * subst d8; reflexivity. * subst d8; reflexivity.
        * subst d8; dproj; reflexivity. * subst d8; reflexivity. * subst d8; reflexivity. * subst d8; reflexivity. * exact EL8.
        * subst d8. clear - VC2 P1R P2R P3R P4R P5R P6R P7R P8R. constructor; dvcbn; try reflexivity; try lia; eexists []; reflexivity.
        * apply scr3_merge; [exact SCR56| exact SV2].
        * eapply rw_cells_transport; [exact LC| exact MU12| exact WM12| cbn; lia].
        * clear - F ALO. repeat constructor; cbn; lia.
      + (* granted: at malloc's entry *)
        intros m3 y11'' NC1 NC2 SV3 MU3 WM3 MI3. apply evt_done.
        unfold boxed in EQS. destruct EQS as [Eoff Elen]. rewrite Eoff in NC1, NC2 |- *. rewrite EMK. rewrite <- EMODE in NC1, NC2 |- *. rewrite ENW in NC1, NC2 |- *. clear Eoff.
        replace (mv_live (set_pc c3 pc8)) with (mv_live c3) in NC2 by (clear; destruct c3; reflexivity). rewrite C3LV in NC2.
        assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]).
        assert (HP2 : RHEAP st (ac_lb F ++ LA ++ LBL) m2).
        { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU12| exact WM12|]. unfold rclient_write_ok. repeat constructor; cbn; lia. }
        assert (HP3 : RHEAP st (ac_lb F ++ LA ++ LBL) m3).
        { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. unfold rclient_write_ok. repeat constructor; cbn; lia. }
        assert (AUX3 : rauxv_ok m3 (ac_ab F)).
        { eapply rauxv_ok_frame; [eapply rauxv_ok_frame; [exact AUX| exact MU12| exact WM12|]| exact MU3| exact WM3|]; unfold RAUXV_CELL;
            clear - SPB CE ALO AAB AL; repeat constructor; cbn; lia. }
        assert (ERR3 : rw_cells psegs m3 RERRNO [C4 errv]).
        { unfold RERRNO in *. eapply rw_cells_transport; [eapply rw_cells_transport; [exact ERR| exact MU12| exact WM12| cbn; lia]| exact MU3| exact WM3| cbn; lia]. }
        eapply (dup_site MALLOC newn bs _ d8 st (ac_lb F ++ LA ++ LBL) (ac_sp F) (ac_lo F) (ac_ab F) errv);
          [clear - NC1 NWR; lia| clear - NWR ENN; change DslBytes.byte with Z in *; unfold zlength in *; lia| rewrite EL8; clear - VLV; lia| rewrite EL8; clear - NC2; lia
          | exact HP3| exact AUX3| lia| exact ST3| exact CE| unfold RMALLOC_STACK; lia| lia| exact ERR3| exact MI3|].
        intros r s' ms' PO. destruct r as [p|]; [| exact I].
        destruct PO as (u0 & u1 & u2 & ra0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & m4 & errv4 & -> & MI4 & ST4 & ERR4 & AUX4 & HPR & FAE & SOE & RR).
        destruct RR as (A & junk & -> & BR & HEAP4 & BLK & _). pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
        exact (mut_mal_r2 F d st m FR fc AOK c LA LBL REL WF BAND CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 UP UR DINV FRM CE ALO AAB AB47 INB S1 S2 R1 R4 VC1 VC2 VC3 VLV SPB RM3 scr loc LC rest B0R P1R P2R P3R EKF EKD ESH pp nn PPR bs ENN SRCB pb Ab tb EPV TB INbL Q4 FBS SNR P4R P5R B5R P6R B6R P7R P8R modeN EMODE MR off OFR len LRR mask EMK MKR newn NWR NSN Elen C3LV C3H C3A m2 V2 MU12 WM12 SCR56 WFC8 KS2 LN2 m3 NC1 NC2 SV3 MU3 WM3 HP2 HP3 p s' u0 u1 u2 q1 q2 q3 q4 q5 q6 q7 u3 u4 u5 u6 m4 errv4 MI4 ST4 ERR4 AUX4 HPR SOE A junk HEAP4 BLK BA1).
  Qed.

  (* ==================================================================== *)
  (** ** THE ARM CORE: op 27 [mutate] on r2 P, arm_stmtP form (11-15 P_fr_mut4.mutate_okP) *)
  (* ==================================================================== *)
  Theorem mutate_okP_r2 : mutate_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold mutate_stmtP, arm_stmtP.
    intros F d s ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m AOK MI PSCR DINV ROOM NOK NLE NSK NB0 -> -> -> FRM.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 27%N d) with (OPMUT d).
    eapply implMD_bind.
    - eapply mut_ph1_r2; [exact AOK| exact MI| exact PSCR| exact DINV| exact ROOM| exact NOK| exact NLE| exact NSK| exact NB0| exact FRM].
    - intros rcv d4 st' ms' AT. change (Z.of_N 27) with 27.
      exact (mut_acct_r2 librep hp LR_FRAME LR_VM acct_post_t3788_r2 F d m rcv d4 st' ms' AOK NOK NLE NSK AT).
  Qed.
End ArmG4.
