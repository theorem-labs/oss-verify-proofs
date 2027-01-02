(*                       the CORE of segment P_A20: arm_stmtP .. 20 (arm 20 inf_push inlined in target_run, r2 PLAIN pin
              , api         , lps         ) over the FREE zstepD, zkill_*, zser_*, librep, hp. PORT of the 11-15
   D17b/DP/Sp/P_infpushO.infpush_O (w2 plain text l.1756-2967) over the r2 machine walk P_A20_head.v and the r2 sites.
   Section hypotheses: the 11-15 ones carried to r2 (sources at each), the     arm_machP field shapes (LR_FRAME, LR_VM,
   LR_ZSTRM), the     LibRep theme statements, the R3 /     sites. Every lemma closed by Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateHead GzHeader.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import A_ipushL A_notecntL A_rihL.   (* image-free: zline_inf_push, zline_tin, zline_done *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmGrowP.   (* hstore_dinv, hstore_mf0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import
  note_siteG_r2 report_siteGP_r2 note_msg_siteO_r2 want_inf_site_stmtO_r2 stage_siteP_stmt_r2 inflate_siteP_r2
  keep_cur_infO_stmt_r2 LibRepMsg_r2 LibRepCurDef_r2 LibRepCurInf_r2 LibRepRih_r2 acct_post_r2 stage_consts_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.   (* boundedD, choiceD, u8D, dsl_bounded_run, dsl_choice_run *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_fr_lib PA_hnO PA_minv PA_lib PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_fr_lib.   (* presP_trans, in_lib_arena: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_infO_lib.   (*        r1 aeaa0243: rw_cells_C8_eqO, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_fr_mut2.    (*         hexw_length, bytes_ok_hexw, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_a26.       (*            boundedD_prstep, bounded_sim, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A20_head.   (* LAST: the r2 walk (same tree root) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the arm's own window (r2 port of P_infpushO.v l.84 presP_W17V)     *)
(* ===================================================================== *)
Section ArmW.
Context {rc : runConstT}.
(** a munch inside the arm's own bands [SPF, SPF+80) and [SPF+280, SPF+1224) keeps what [presP F (winArmP F)] protects *)
Lemma presP_armW : forall F st LA LBL m m' W,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_sp F <= fst iv /\ snd iv <= ac_sp F + 80) \/ (ac_sp F + 280 <= fst iv /\ snd iv <= ac_sp F + 1224)) W ->
  presP F (winArmP F) m m'.
Proof.
  intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F <= x < ac_sp F + 80) /\ ~ (ac_sp F + 280 <= x < ac_sp F + 1224)))
                -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. lia. }
  unfold pclient, winArmP, plib_w, GLOBALS_TOP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF, PRELRO_LO, PRELRO_HI,
    PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. lia.
  - unfold ralloc_static in NU. apply OUT. lia.
Qed.

(**      11-15                       l.143 implMD_bind_cps (no built Tr2 twin), restated under the same name *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** the S band [SPF+280, SPF+520) whole again from the hn word and the rest (11-15 P_infpushO.v l.1835-1842, r2 offsets) *)
Lemma sband_merge : forall m A (w : word) (h2 : list byte),
  rw_cells psegs m A [C8 w] -> rw_cells psegs m (A + 8) [CB 232 h2] -> exists hl, rw_cells psegs m A [CB 240 hl].
Proof.
  intros m A w h2 N S.
  pose proof (proj2 (rw_cells_app psegs m A [C8 w] [CB 232 h2])) as J.
  cbn [cells_size csize Nat.add app] in J. change (Z.of_nat 8) with 8 in J.
  pose proof (J (conj N S)) as J3.
  pose proof (rw_cells_merge psegs m A [] [C8 w; CB 232 h2] [] ltac:(rewrite app_nil_r; exact J3)) as J4.
  cbn [cells_size csize Nat.add app] in J4. eexists. exact J4.
Qed.

(**     (no built twin;          's P_A22_proof.v l.469,         ): the non-scratch arena of a scratch_ok chain *)
Lemma lib_arena_split : forall (LA0 : list block) b4 b3 b2 b1, lib_arena (LA0 ++ [b4; b3; b2; b1]) = LA0 ++ [b4].
Proof.
  intros. unfold lib_arena. rewrite length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite firstn_app. rewrite firstn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.

(**     (         's P_A22_proof.v l.315): two members of the two halves of a NoDup id list have different ids *)
Lemma nodup_app_disj : forall {A B} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1 l2 x y. induction l1 as [|z l1 IH]; intros ND Hx Hy E; [destruct Hx|].
  cbn [app map] in ND. apply NoDup_cons_iff in ND as [NI ND'].
  destruct Hx as [<-|Hx].
  - apply NI. rewrite map_app. apply in_or_app. right. rewrite E. apply in_map. exact Hy.
  - exact (IH ND' Hx Hy E).
Qed.

(**     (         's P_A22_proof.v l.511 presP_heapO, over a list of intervals; 11-15 the cursor stores' rpres): stores
    inside a heap block of [L] (not the caller's) keep [presP] for any window *)
Lemma presP_heapW : forall F st (L : list block) m m' (W : Z -> Prop) b (IV : list (Z * Z)),
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> In b L ->
  Forall (fun iv : Z * Z => blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) IV ->
  munch IV m m' -> wmono psegs m m' -> presP F W m m'.
Proof.
  intros F st L m m' W b IV HP AOK Hb FIV MU WM a Ha HC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
  assert (HbL : In b (ac_lb F ++ L)) by (apply in_or_app; right; exact Hb).
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia.
  assert (OUT : ~ (blk_addr b <= a < blk_addr b + blk_size b) -> outside IV a).
  { intros NB. clear MU. induction IV as [|[l h] IV IH]; cbn; [exact I|]. inversion FIV as [|iv IV' F1 F2]; subst. cbn in F1.
    split; [lia| apply IH; exact F2]. }
  apply OUT. intros Hin.
  unfold pclient, GLOBALS_TOP, PRELRO_LO in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
  - lia.
  - destruct HC as (b' & Hb' & Hr).
    assert (Hb'L : In b' (ac_lb F ++ L)) by (apply in_or_app; left; exact Hb').
    assert (NE : blk_id b' <> blk_id b) by (eapply nodup_app_disj; [exact ND| exact Hb'| exact Hb]).
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb'L HbL NE); lia.
  - lia.
Qed.

(**     (11-15 P_infpushO.v l.204 implMD_hd_get20, no built twin): hd_get is a pure read of the header table *)
Lemma implMD_hd_get20 : forall {B} (id : Z) (k : GzHeader.gz_header -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms -> implM psegs (bindD (ZArmsGen.hd_get id) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.

(** the machine's flush (the r2 rodata table at the choice index) is the model's (11-15 P_infpushO.v l.188 inf_flush_choice
    with the table values) *)
Lemma ip_flush_model : forall b, 0 <= b < 256 -> ip_flush (b mod 5) = ZArmsGen.inf_flushes (Z.to_N b mod 5).
Proof.
  intros b Hb.
  replace (Z.to_N b mod 5)%N with (Z.to_N (b mod 5)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  assert (C : b mod 5 = 0 \/ b mod 5 = 1 \/ b mod 5 = 2 \/ b mod 5 = 3 \/ b mod 5 = 4) by (pose proof (Z.mod_pos_bound b 5); lia).
  destruct C as [E|[E|[E|[E|E]]]]; rewrite E; reflexivity.
Qed.

Lemma ip_flush_range : forall b, 0 <= ip_flush (b mod 5) <= 6.
Proof.
  intros b. assert (C : b mod 5 = 0 \/ b mod 5 = 1 \/ b mod 5 = 2 \/ b mod 5 = 3 \/ b mod 5 = 4) by (pose proof (Z.mod_pos_bound b 5); lia).
  destruct C as [E|[E|[E|[E|E]]]]; rewrite E; cbv; split; discriminate.
Qed.

(**     (11-15 P_infpushO.v l.601 implMD_hd_put_sync20, over the site's pure hd_put_sync_d_r2 instead of ZtLawsP.put_sync):
    the model's hd_put_sync *)
Lemma implMD_hd_put_sync20 : forall {B} (id : Z) (h : GzHeader.gz_header) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (d : DS) st Q ms,
  implM psegs (k tt (hd_put_sync_d_r2 id h d)) st Q ms -> implM psegs (bindD (ZArmsGen.hd_put_sync id h) k d) st Q ms.
Proof.
  intros B id h k d st Q ms H. unfold ZArmsGen.hd_put_sync. unfold hd_put_sync_d_r2 in H.
  destruct (id =? 0).
  - eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, d) /\ s' = st /\ ms' = ms).
    + apply implMD_ret. apply evt_done. auto.
    + intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
  - eapply implMD_bind with (Q1 := fun r s' ms' =>
        r = (tt, sd_t d (let t1 := zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h) in
                         zt_set_ibufs t1 (ib_update (zt_ibufs t1) id (ib_sync (ib_lookup (zt_ibufs t1) id) h)))) /\ s' = st /\ ms' = ms).
    + unfold ZArmsGen.hd_put.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h))) /\ s' = st /\ ms' = ms).
      * unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
      * intros [] d' s' ms' (E & -> & ->). injection E as ->. unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
        unfold DslPrimD.tput. apply implMD_modify. apply evt_done. split; [reflexivity| auto].
    + intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
Qed.

(**    , the D-state bookkeeping after a hooked call that grants [nb] (11-15 P_infpushO.v l.486 dinv_hookS, l.492 mf_hookS,
    l.620 nodup_app_intro20, l.626 ids_ok_grant20, l.644 dinv_sd_t20, l.646 mf_sd_t20; no built twins), verbatim *)
Lemma dinv_hookS : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
Lemma mf_hookS : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma nodup_app_intro20 : forall {A} (l1 l2 : list A), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|x l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|]. inversion N1 as [|x' l' NI N1']; subst. constructor.
  - intros H. apply in_app_or in H. destruct H as [H|H]; [exact (NI H)| exact (D x (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros y Hy; apply D; right; exact Hy].
Qed.
Lemma ids_ok_grant20 : forall (nb bl : list (N * (bptr * Z))) n0 n, ids_ok bl n0 -> n0 <= n ->
  (forall b, In b (map fst nb) -> n0 <= Z.of_N b < n) -> List.NoDup (map fst nb) -> ids_ok (nb ++ bl) n.
Proof.
  intros nb bl n0 n [FA ND] Hn HB NDb. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (HB (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FA]. cbn. intros x Hx. lia.
  - rewrite map_app. apply nodup_app_intro20; [exact NDb| exact ND|].
    intros x Hx Hy. pose proof (HB x Hx) as B1. apply in_map_iff in Hy. destruct Hy as (y & <- & Hy).
    rewrite Forall_forall in FA. pose proof (FA y Hy). lia.
Qed.
Lemma dinv_sd_t20 : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
Lemma mf_sd_t20 : forall k (d0 d : DS) t, mf k d0 d -> mf 0 d (sd_t d t).
Proof.
  intros k d0 d t F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(**     (11-15 P_infpushO.v l.639 rw_cells_CB_bytes20): one CB cell's bytes *)
Lemma rw_cells_CB_bytes20 : forall m A n bs, rw_cells psegs m A [CB n bs] -> bytes_at psegs m A bs.
Proof. intros m A n bs [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. Qed.

(**     (         's P_A22_proof.v l.458 vnote_d_ob, over PA_model.vnote_d = note_siteG_r2's vnote_d_r2) *)
Lemma vnote_d_ob : forall fold l (d : DS), d_out_bytes (PA_model.vnote_d fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold PA_model.vnote_d. destruct (d_terse d); [reflexivity|].
  destruct (262144 <? d_out_written d + zlength l); reflexivity.
Qed.

Lemma zlength_firstn239 : forall (l : list Z), zlength (firstn 239 l) <= 239.
Proof. intros l. unfold zlength. rewrite length_firstn. lia. Qed.

(* ---- report_ihdr helpers (     11-15 P_infpushO.v l.685-760, l.817-858; vnote_d = PA_model.vnote_d, the vmc update =
        note_siteG_r2's vnote_vmc_f_r2 / vnote_emitted_r2) ---- *)
Definition rih_note_line (g : GzHeader.gz_header) : list Z :=
  DslBytes.s "  " ++ DslBytes.s "hdr" ++ DslBytes.s " done=" ++ sdecZ (GzHeader.gzh_done g) ++ DslBytes.s " text=" ++ sdecZ (GzHeader.gzh_text g)
  ++ DslBytes.s " time=" ++ udecZ (GzHeader.gzh_time g) ++ DslBytes.s " xf=" ++ sdecZ (GzHeader.gzh_xflags g) ++ DslBytes.s " os="
  ++ sdecZ (GzHeader.gzh_os g) ++ DslBytes.s " xlen=" ++ udecZ (GzHeader.gzh_extra_len g) ++ DslBytes.s " hcrc="
  ++ sdecZ (GzHeader.gzh_hcrc g) ++ nl.
Definition rih_opt (what : list Z) (o : option (list Z)) : list (list Z) :=
  match o with Some bs => [firstn 239 (report_line what 0 bs)] | None => [] end.
Definition rih_lines (t : DslZlib.zt) : list (list Z) :=
  if zt_ihdr t =? 0 then []
  else let b := ib_lookup (zt_ibufs t) (zt_ihdr t) in
       [rih_note_line (hd_lookup (zt_heads t) (zt_ihdr t))] ++ rih_opt (DslBytes.s "  hdr_extra") (ib_extra b)
       ++ rih_opt (DslBytes.s "  hdr_name") (ib_name b) ++ rih_opt (DslBytes.s "  hdr_comm") (ib_comm b).
Definition vnotes_d (ls : list (list Z)) (d : DS) : DS := fold_left (fun d l => PA_model.vnote_d true l d) ls d.
Definition vnotes_vmc (ls : list (list Z)) (c : vmc) : vmc :=
  fold_left (fun c l => vnote_vmc_f_r2 true l c (zlength l) (vnote_emitted_r2 c (zlength l))) ls c.

Lemma vnotes_d_snoc : forall ls l d, vnotes_d (ls ++ [l]) d = PA_model.vnote_d true l (vnotes_d ls d).
Proof. intros. unfold vnotes_d. rewrite fold_left_app. reflexivity. Qed.
Lemma vnotes_vmc_snoc : forall ls l c,
  vnotes_vmc (ls ++ [l]) c = vnote_vmc_f_r2 true l (vnotes_vmc ls c) (zlength l) (vnote_emitted_r2 (vnotes_vmc ls c) (zlength l)).
Proof. intros. unfold vnotes_vmc. rewrite fold_left_app. reflexivity. Qed.
Lemma vnote_d_t : forall l (d : DS), d_t (PA_model.vnote_d true l d) = d_t d.
Proof. intros l d. unfold PA_model.vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; reflexivity. Qed.
Lemma vnotes_d_t : forall ls (d : DS), d_t (vnotes_d ls d) = d_t d.
Proof. induction ls as [|l ls IH]; intros d; [reflexivity|]. unfold vnotes_d in *. cbn [fold_left]. rewrite IH. apply vnote_d_t. Qed.
Lemma vnotes_out_bytes : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
  d_out_bytes (vnotes_d ls d) <= d_out_bytes d + 239 * Z.of_nat (length ls).
Proof.
  induction ls as [|l ls IH]; intros d HF; [cbn; lia|]. inversion HF as [|? ? H1 H2]; subst.
  unfold vnotes_d in *. cbn [fold_left length]. pose proof (IH (PA_model.vnote_d true l d) H2) as X. rewrite vnote_d_ob in X. lia.
Qed.
Lemma rih_note_line_len : forall g, 0 <= GzHeader.gzh_time g < 2^64 -> 0 <= GzHeader.gzh_extra_len g < 2^32 ->
  1 <= zlength (rih_note_line g) <= 239.
Proof.
  intros g T X. unfold rih_note_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length (GzHeader.gzh_time g)) as L1. pose proof (udecZ_length (GzHeader.gzh_extra_len g)) as L2.
  pose proof (sdecZ_length (GzHeader.gzh_done g)) as L3. pose proof (sdecZ_length (GzHeader.gzh_text g)) as L4.
  pose proof (sdecZ_length (GzHeader.gzh_xflags g)) as L5. pose proof (sdecZ_length (GzHeader.gzh_os g)) as L6.
  pose proof (sdecZ_length (GzHeader.gzh_hcrc g)) as L7.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
  generalize dependent (udecZ (GzHeader.gzh_time g)). generalize dependent (udecZ (GzHeader.gzh_extra_len g)).
  generalize dependent (sdecZ (GzHeader.gzh_done g)). generalize dependent (sdecZ (GzHeader.gzh_text g)).
  generalize dependent (sdecZ (GzHeader.gzh_xflags g)). generalize dependent (sdecZ (GzHeader.gzh_os g)).
  generalize dependent (sdecZ (GzHeader.gzh_hcrc g)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma rih_note_line_bytes : forall g, Forall (fun ch => 0 <= ch < 256) (rih_note_line g).
Proof.
  intros. unfold rih_note_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.
Lemma rih_mod64_mod32 : forall x, bv_unsigned (Z_to_bv 64 x) mod 2^32 = x mod 2^32.
Proof.
  intros x. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
Qed.
Lemma rih_sx32_mod32 : forall x, bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 x)) mod 2^32 = x mod 2^32.
Proof.
  intros x. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32. rewrite rih_mod64_mod32. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
Lemma rih_cells_peel : forall m A c cs, rw_cells psegs m A (c :: cs) -> rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (cells_size [c])) cs.
Proof. intros m A c cs H. exact (proj1 (rw_cells_app psegs m A [c] cs) H). Qed.
Lemma rih_ihdr_split : forall m A wh we wn wc wem wnm wcm pad,
  rw_cells psegs m A [C8 wh; C8 we; C8 wn; C8 wc; C4 wem; C4 wnm; C4 wcm; CB 4 pad] ->
  rw_cells psegs m A [C8 wh] /\ rw_cells psegs m (A + 8) [C8 we] /\ rw_cells psegs m (A + 16) [C8 wn]
  /\ rw_cells psegs m (A + 24) [C8 wc] /\ rw_cells psegs m (A + 32) [C4 wem] /\ rw_cells psegs m (A + 36) [C4 wnm]
  /\ rw_cells psegs m (A + 40) [C4 wcm].
Proof.
  intros m A wh we wn wc wem wnm wcm pad H.
  destruct (rih_cells_peel _ _ _ _ H) as [H1 H']. change (Z.of_nat (cells_size [C8 wh])) with 8 in H'.
  destruct (rih_cells_peel _ _ _ _ H') as [H2 H'']. change (Z.of_nat (cells_size [C8 we])) with 8 in H''. clear H'.
  destruct (rih_cells_peel _ _ _ _ H'') as [H3 H']. change (Z.of_nat (cells_size [C8 wn])) with 8 in H'. clear H''.
  destruct (rih_cells_peel _ _ _ _ H') as [H4 H'']. change (Z.of_nat (cells_size [C8 wc])) with 8 in H''. clear H'.
  destruct (rih_cells_peel _ _ _ _ H'') as [H5 H']. change (Z.of_nat (cells_size [C4 wem])) with 4 in H'. clear H''.
  destruct (rih_cells_peel _ _ _ _ H') as [H6 H'']. change (Z.of_nat (cells_size [C4 wnm])) with 4 in H''. clear H'.
  destruct (rih_cells_peel _ _ _ _ H'') as [H7 _].
  replace (A + 8 + 8) with (A + 16) in H3 by lia. replace (A + 8 + 8 + 8) with (A + 24) in H4 by lia.
  replace (A + 8 + 8 + 8 + 8) with (A + 32) in H5 by lia. replace (A + 8 + 8 + 8 + 8 + 4) with (A + 36) in H6 by lia.
  replace (A + 8 + 8 + 8 + 8 + 4 + 4) with (A + 40) in H7 by lia.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 H7)))))).
Qed.
Lemma vnotes_vmc_pws : forall ls c, pws (vnotes_vmc ls c) = pws c.
Proof. induction ls as [|l ls IH]; intros c; [reflexivity|]. unfold vnotes_vmc in *. cbn [fold_left]. rewrite IH. reflexivity. Qed.
(** 11-15 P_syncO.v l.151 nm_lineO_len, over note_msg_siteO_r2's nm_lineP_r2 (         's l.387) *)
Lemma nm_lineO_len : forall z, zlength (nm_lineP_r2 z) <= 239.
Proof.
  intros z. unfold nm_lineP_r2. destruct (zs_msg z =? MSG_NULL); [unfold zlength; cbn; lia| apply zlength_firstn239].
Qed.
(** a munch whose intervals lie at/above SPF inside a window [Win] keeps what [presP F Win] protects (the general form of
    presP_armW / presP_WRI) *)
Lemma presP_munch_in : forall F st L m m' W (Win : Z -> Prop),
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ forall a, fst iv <= a < snd iv -> Win a) W -> presP F Win m m'.
Proof.
  intros F st L m m' W Win HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (NW : (ac_sp F <= a /\ ~ Win a) \/ a < ac_sp F).
  { unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [H|[HC|[HC _]]]; [left; exact H| right| right].
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
    - lia. }
  clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' [F0 F1] F2]; subst. cbn in F0, F1.
  split; [| apply IH; exact F2]. intros Hin. destruct NW as [[NW1 NW2]|NW]; [exact (NW2 (F1 a Hin))| lia].
Qed.
Lemma rih_opt_ok : forall w o, Forall (fun l => zlength l <= 239) (rih_opt w o) /\ (length (rih_opt w o) <= 1)%nat.
Proof.
  intros w [bs|]; cbn [rih_opt length].
  - split; [| lia]. constructor; [| constructor]. unfold zlength. rewrite length_firstn. lia.
  - split; [constructor| lia].
Qed.

(**     (         's P_A22_proof.v l.456 vnote_d_h, l.462 nthN_set_nthN_eq) *)
Lemma vnote_d_h : forall fold l (d : DS), d_h (PA_model.vnote_d fold l d) = d_h d.
Proof. intros fold l d. unfold PA_model.vnote_d. destruct (d_terse d); [reflexivity|]. destruct (262144 <? d_out_written d + zlength l); reflexivity. Qed.
Lemma vnotes_d_h : forall ls (d : DS), d_h (vnotes_d ls d) = d_h d.
Proof. induction ls as [|l ls IH]; intros d; [reflexivity|]. unfold vnotes_d in *. cbn [fold_left]. rewrite IH. apply vnote_d_h. Qed.
(** several notes: dinv and the frame step (PA_model.vnote_d_dinv / vnote_d_mf, folded) *)
Lemma vnotes_d_dinv : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
  d_out_bytes d + 239 * Z.of_nat (length ls) < 2^63 -> dinv d -> dinv (vnotes_d ls d).
Proof.
  induction ls as [|l ls IH]; intros d HF OB DI; [exact DI|]. inversion HF as [|? ? H1 H2]; subst.
  unfold vnotes_d in *. cbn [fold_left length] in *.
  apply IH; [exact H2| rewrite vnote_d_ob; lia| apply vnote_d_dinv; [exact H1| lia| exact DI]].
Qed.
Lemma vnotes_d_mf : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls -> d_pc d <= d_fe d ->
  mf (Z.of_nat (length ls)) d (vnotes_d ls d).
Proof.
  induction ls as [|l ls IH]; intros d HF PC; [apply mf_refl; [cbn; lia| exact PC]|]. inversion HF as [|? ? H1 H2]; subst.
  unfold vnotes_d in *. cbn [fold_left length].
  pose proof (vnote_d_mf true l d H1 PC) as M1. pose proof (IH _ H2 (mf_pcfe _ _ _ M1)) as M2.
  replace (Z.of_nat (S (length ls))) with (1 + Z.of_nat (length ls)) by lia.
  eapply mf_trans; [exact M1| exact M2| lia| lia].
Qed.
Lemma nthN_set_nthN_eq {A} : forall (i : N) (l : list A) (v d : A), (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) d = v.
Proof.
  intros i l v d. rewrite nthN_nth, set_nthN_set_nth. generalize (N.to_nat i) as k. clear i.
  induction l as [|x l IH]; intros [|k] H; cbn in *; try lia; [reflexivity| apply IH; lia].
Qed.

(**     (         's P_A22_proof.v l.343-361,         ): digit-string lengths and the 64/32 mod *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma mod64_mod32_sO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** the push line (11-15 P_infpushO.v l.165 ipush_line; dsl.c fa6ddf48 l.1369 "inf_push wb=%d flush=%d in=%lu cap=%lu rc=%d
    left=%lu\n") and its size / byte range (11-15 l.169 / l.180, in          's r2 proof style) *)
Definition ipush_line (wb flush inn cap rcz left : Z) : list Z :=
  DslBytes.s "inf_push wb=" ++ sdecZ wb ++ DslBytes.s " flush=" ++ sdecZ flush ++ DslBytes.s " in="
  ++ udecZ inn ++ DslBytes.s " cap=" ++ udecZ cap ++ DslBytes.s " rc=" ++ sdecZ rcz
  ++ DslBytes.s " left=" ++ udecZ left ++ nl.
Lemma ipush_line_len : forall wb flush inn cap rcz left, 1 <= zlength (ipush_line wb flush inn cap rcz left) <= 239.
Proof.
  intros wb flush inn cap rcz left. unfold ipush_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (sdecZ_length flush) as L2. pose proof (udecZ_length inn) as L3.
  pose proof (udecZ_length cap) as L4. pose proof (sdecZ_length rcz) as L5. pose proof (udecZ_length left) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ flush). generalize dependent (udecZ inn).
  generalize dependent (udecZ cap). generalize dependent (sdecZ rcz). generalize dependent (udecZ left). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
(** the counters line (11-15 P_infpushO.v l.537 nc_line, l.540 nc_line_len, l.550 nc_line_bytes; ZArmsGen.note_counters) *)
Definition nc_line (z : zstrm) : list Z :=
  DslBytes.s "  tin=" ++ udecZ (zs_total_in z) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out z) ++ DslBytes.s " adler="
  ++ DslZlib.hex8 (zs_adler z) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type z) ++ nl.
Lemma nc_line_len : forall z, 1 <= zlength (nc_line z) <= 239.
Proof.
  intros z. unfold nc_line, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (udecZ_length (zs_total_in z)) as L1. pose proof (udecZ_length (zs_total_out z)) as L2.
  pose proof (P_fr_mut2.hexw_length 8 (zs_adler z)) as L3. pose proof (sdecZ_length (zs_data_type z)) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ (zs_total_in z)). generalize dependent (udecZ (zs_total_out z)).
  generalize dependent (DslZlib.hexw 8 (zs_adler z)). generalize dependent (sdecZ (zs_data_type z)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma nc_line_bytes : forall z, Forall (fun ch => 0 <= ch < 256) (nc_line z).
Proof.
  intros. unfold nc_line, nl, DslZlib.hex8.
  repeat first [apply P_fr_mut2.bytes_ok_hexw| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma ipush_line_bytes : forall wb flush inn cap rcz left, Forall (fun ch => 0 <= ch < 256) (ipush_line wb flush inn cap rcz left).
Proof.
  intros. unfold ipush_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
End ArmW.

Section Arm20Core.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  (*      the arm_machP field lr_zstrm (Tr2/ArmStmtP l.397); 11-15 P_infpushO.v l.2007-2010 had it from LibRepP.lux_slot_rep *)
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis TW : towrite_stmt.
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  Hypothesis inflate_siteP_r2 : inflate_siteP_r2_stmt librep hp.
  Hypothesis keep_cur_infO_stmt_r2 : keep_cur_infO_stmt_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
  Hypothesis LR_INF_MSG : LR_INF_MSG_stmt librep.
  Hypothesis LibRepCur_inf4_cells_r2 : LibRepCur_inf4_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_inf4_frame_r2 : LibRepCur_inf4_frame_r2_stmt librep hp.
  Hypothesis LibRepCur_inf_cnt_r2 : LibRepCur_inf_cnt_r2_stmt librep hp.
  Hypothesis LR_RIH : LR_RIH_stmt librep.
  Hypothesis Z20 : zstepD 20%N = ZArmsGen.op_inf_push raw_malloc raw_free ps_so set_so_ps.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (* ===================================================================== *)
  (** ** report_ihdr, inlined (r2 port of 11-15 P_infpushO.v l.1380-1698)  *)
  (* ===================================================================== *)
  (** arm 20's write window in target_run's frame for report_ihdr: V and the two outgoing stack words *)
  Definition WRI (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F <= a < ac_sp F + 16).

  (** (11-15 l.1385 presP_WRI, r2 pactx_ok) *)
  Lemma presP_WRI : forall F st LA LBL m m' W,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ snd iv <= ac_sp F + 16) W -> presP F (WRI F) m m'.
  Proof.
    intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F <= x < ac_sp F + 16))) -> outside W x).
    { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. lia. }
    unfold pclient, WRI, winVP, plib_w, GLOBALS_TOP, P_V_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT. lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT. lia.
    - unfold ralloc_static in NU. apply OUT. lia.
  Qed.

  (** between the site's calls (r2 registers after oip_r0: s3 := s10, s4 := SPF + 712, s5 := 1, s6 := s11, s10 := s6), [ls]
      printed so far (11-15 l.1404 rihOM; the ihdr cells are re-derived from the relation by LR_RIH, not carried) *)
  Definition rihOM (F : actxP) (d0 : DS) (c0 : vmc) (m0 : mem) (pc : Z)
      (x8 x9 x18 x22 x23 x25 x26 x27 : word) (ls : list (list Z)) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x26 (wz (ac_sp F + 712)) (wz 1) x27 x23 (wz PDSL_STATICS) x25 x22 x27 t3 t4 t5 t6) FR' (wz pc) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ snd r = vnotes_d ls d0 /\ MINVC F (snd r) st' m' (vnotes_vmc ls c0)
      /\ (exists scr' : list byte, rw_cells psegs m' (ac_sp F) [CB 80 scr'])
      /\ presP F (WRI F) m0 m' /\ munch (noteW_G_r2 F (ac_sp F + 16)) m0 m' /\ wmono psegs m0 m'.

  (** a note / report of the site lands in [rihOM] (11-15 l.1414 rihOM_step; r2: no rih_cells carried, CB 80 scratch) *)
  Lemma rihOM_step : forall F (d0 : DS) c0 m0 (pc : Z) (x8 x9 x18 x22 x23 x25 x26 x27 : word) ls ls' l
      (d1 : DS) c1 m1 r st2 ms2,
    pactx_ok F -> ls' = ls ++ [l] -> d1 = vnotes_d ls d0 -> c1 = vnotes_vmc ls c0 -> ret_pc (wz pc) = wz pc ->
    (exists scr' : list byte, rw_cells psegs m1 (ac_sp F) [CB 80 scr']) -> presP F (WRI F) m0 m1 ->
    munch (noteW_G_r2 F (ac_sp F + 16)) m0 m1 -> wmono psegs m0 m1 ->
    noteG_post_r2 librep hp F (ac_sp F) d1 c1 l m1 [] (wz pc) x8 x9 x18 x26 (wz (ac_sp F + 712)) (wz 1) x27 x23 (wz PDSL_STATICS)
      x25 x22 x27 r st2 ms2 ->
    rihOM F d0 c0 m0 pc x8 x9 x18 x22 x23 x25 x26 x27 ls' r st2 ms2.
  Proof.
    intros until ms2. intros AOK -> -> -> RPC SC1 PR1 MU1 WM1 PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & D2 & MC2 & FR2 & PR2 & MU2 & WM2).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    exists (wz pc), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [rewrite RPC; reflexivity|]. split; [exact FRM'|].
    rewrite vnotes_d_snoc, vnotes_vmc_snoc. split; [exact D2|]. split; [exact MC2|].
    split; [destruct SC1 as [scr1 SC1]; exists scr1; eapply rw_cells_transport; [exact SC1| exact MU2| exact WM2|];
            unfold noteW_G_r2, P_V_OFF; cbn; lia|].
    split; [eapply P_fr_lib.presP_trans; [exact PR1| eapply presP_weakenO; [| exact PR2]; intros a X; left; exact X]|].
    split; [| eapply wmono_trans; [exact WM1| exact WM2]].
    eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp, noteW_G_r2; cbn [outside]; intros; lia.
  Qed.

  (** the lines report_ihdr prints: at most four, each at most 239 bytes (from the ihdr record's field ranges) *)
  Lemma rih_lines_ok : forall m t, rih_cells_r2 m t ->
    Forall (fun l => zlength l <= 239) (rih_lines t) /\ (length (rih_lines t) <= 4)%nat.
  Proof.
    intros m t (h & e & n & cc & emax & nmax & cmax & pad & IH & RCASE). unfold rih_lines.
    destruct (zt_ihdr t =? 0) eqn:IZ; [split; [constructor| cbn; lia]|].
    try rewrite IZ in RCASE. cbv beta iota zeta in RCASE |- *.
    destruct RCASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RTI & _ & _ & RXL & _ & _ & _ & _ & _).
    pose proof (rih_note_line_len _ RTI RXL) as L0.
    destruct (rih_opt_ok (DslBytes.s "  hdr_extra") (ib_extra (ib_lookup (zt_ibufs t) (zt_ihdr t)))) as [F1 N1].
    destruct (rih_opt_ok (DslBytes.s "  hdr_name") (ib_name (ib_lookup (zt_ibufs t) (zt_ihdr t)))) as [F2 N2].
    destruct (rih_opt_ok (DslBytes.s "  hdr_comm") (ib_comm (ib_lookup (zt_ibufs t) (zt_ihdr t)))) as [F3 N3].
    split.
    - apply Forall_app; split; [constructor; [lia| constructor]|].
      apply Forall_app; split; [exact F1|]. apply Forall_app; split; [exact F2| exact F3].
    - rewrite !length_app. cbn [length]. lia.
  Qed.

  (** THE SITE: from note_msg's return (target_run+0x2250) to keep's call (target_run+0x2308) (11-15 l.1437 rih_siteO_IP) *)
  Lemma rih_siteO_IP : forall F (d : DS) st m c (ws0 ws1 : word) (r64 : list byte)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MINVC F d st m c ->
    rw_cells psegs m (ac_sp F) [C8 ws0; C8 ws1; CB 64 r64] ->
    d_out_bytes d + 4 * 239 < 2^63 -> frm0 fc ->
    implM psegs (ZArmsGen.report_ihdr ps_so set_so_ps (DslBytes.s "hdr") d) st
      (rihOM F d c m P_IP_KEEP x8 x9 x18 x22 x23 x25 x26 x27 (rih_lines (d_t d)))
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 (wz PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31) FR (wz P_IP_RET_MSG) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK MI SW OBR FRM0.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (LR_RIH st (ac_lb F) m d (pws c) LA LBL LR HP) as RC.
    pose proof RC as RC0. destruct RC as (h & e & n & cc & emax & nmax & cmax & pad & IH & RCASE).
    pose proof (rih_ihdr_split _ _ _ _ _ _ _ _ _ _ IH) as (IH0 & IH8 & IH16 & IH24 & IH32 & IH36 & IH40).
    unfold ZArmsGen.report_ihdr, DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    unfold wz in *.
    destruct (zt_ihdr (d_t d) =? 0) eqn:IZ.
    - (* ===== no header requested: straight to keep ===== *)
      try rewrite IZ in RCASE. subst h.
      apply implMD_ret.
      eapply (oip_r0 _ (ac_sp F) 0 m FR fc); [ lia | exact IH0 | | ].
      + intros _. apply evt_done.
        exists x1, x5, x6, x7, (Z_to_bv 64 0), x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
        unfold rih_lines. rewrite IZ. cbn [vnotes_d vnotes_vmc fold_left snd].
        split; [reflexivity|]. split; [exact FRM0|]. split; [reflexivity|]. split; [exact MI|].
        split; [pose proof (rw_cells_merge psegs m (ac_sp F) [] [C8 ws0; C8 ws1; CB 64 r64] [] ltac:(rewrite app_nil_r; exact SW)) as J4;
                cbn [cells_size csize Nat.add app] in J4; eexists; exact J4|].
        split; [intros a Ha HC; split; [reflexivity| intros X; exact X]|].
        split; [apply munch_refl| apply wmono_refl].
      + intros NZ. exfalso. apply NZ. reflexivity.
    - (* ===== a header was requested (11-15 l.1473-1694; r2: the ihdr record re-read by LR_RIH at each memory) ===== *)
      try rewrite IZ in RCASE.
      set (g := hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) in *.
      set (b := ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) in *.
      destruct RCASE as (H0 & H8 & HA & HI & GT & GTI & GX & GO & GXL & GH & GD & RT & RTI & RX & RO & RXL & RH & RD & BE & BN & BC).
      fold (rih_note_line g).
      assert (L0 : 1 <= zlength (rih_note_line g) <= 239) by (apply rih_note_line_len; [exact RTI| exact RXL]).
      pose proof (proj1 (rw_cells_app psegs m (ac_sp F) [C8 ws0; C8 ws1] [CB 64 r64]) SW) as [SW2 SR].
      cbn [cells_size csize Nat.add] in SR. change (Z.of_nat 16) with 16 in SR.
      (* ---- the ihdr test, the fields, the two stack words, the header line ---- *)
      eapply implMD_bind with (Q1 := rihOM F d c m P_IP_RET_RIH x8 x9 x18 x22 x23 x25 x26 x27 [rih_note_line g]).
      { apply implM_prefix'.
        eapply (oip_r0 _ (ac_sp F) h m FR fc); [clear - H0 HA AH; lia | exact IH0 | | ].
        - intros HZ. exfalso. clear - HZ H0. lia.
        - intros _.
          eapply (oip_r1 _ (ac_sp F) h (Z_to_bv 64 (GzHeader.gzh_text g)) (Z_to_bv 64 (GzHeader.gzh_time g))
                    (Z_to_bv 64 (GzHeader.gzh_xflags g)) (Z_to_bv 64 (GzHeader.gzh_os g)) (Z_to_bv 64 (GzHeader.gzh_extra_len g))
                    (Z_to_bv 64 (GzHeader.gzh_hcrc g)) (Z_to_bv 64 (GzHeader.gzh_done g)) ws0 ws1 m FR fc);
            [ clear - CE ALO AL AH; lia | clear - AAB AB47; lia | clear - H0; lia | clear - HA AH; lia | exact MEMI
            | exact GT | exact GTI | exact GX | exact GO | exact GXL | exact GH | exact GD | exact SW2 | ].
          intros m1 SW1 MU1 WM1 MI1. apply evt_done.
          rewrite !(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small (GzHeader.gzh_done g)),
                  !(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small (GzHeader.gzh_text g)),
                  !(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small (GzHeader.gzh_xflags g)),
                  !(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small (GzHeader.gzh_os g)),
                  !(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.sx32_small (GzHeader.gzh_hcrc g)) in * by (clear - RD RT RX RO RH; lia).
          (* the relation at m1 (the stores hit only the outgoing-args band) *)
          assert (V1 : VAT psegs m1 (ac_sp F + 520) c).
          { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
          assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
          assert (BAND1 : PCONSTS_any F m1).
          { eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]. }
          assert (MC1 : MINVC F d st m1 c).
          { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
              try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                        | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
            all: try (eapply arena_chain_blocks_of; exact CH).
            all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
            all: unfold zlength in *; lia. }
          assert (PR1 : presP F (WRI F) m m1).
          { eapply (presP_WRI F st LA LBL m m1 _); [exact HP| exact AOK| exact MU1| exact WM1|]. repeat constructor; cbn; lia. }
          assert (SR1 : rw_cells psegs m1 (ac_sp F + 16) [CB 64 r64]) by (eapply rw_cells_transport; [exact SR| exact MU1| exact WM1| cbn; lia]).
          assert (SC1 : exists scr' : list byte, rw_cells psegs m1 (ac_sp F) [CB 80 scr']).
          { pose proof (proj2 (rw_cells_app psegs m1 (ac_sp F) [_; _] [CB 64 r64]) (conj SW1 SR1)) as J.
            pose proof (rw_cells_merge psegs m1 (ac_sp F) [] _ [] ltac:(rewrite app_nil_r; exact J)) as J4.
            cbn [cells_size csize Nat.add app] in J4. eexists. exact J4. }
          eapply P_vnote.implM_post_evt_sp.
          { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d st m1 c ZF_done (rih_note_line g)
                      [PA_s (DslBytes.s "hdr"); PA_i (GzHeader.gzh_done g); PA_i (GzHeader.gzh_text g); PA_lu (GzHeader.gzh_time g);
                       PA_i (GzHeader.gzh_xflags g); PA_i (GzHeader.gzh_os g); PA_u (GzHeader.gzh_extra_len g); PA_i (GzHeader.gzh_hcrc g)]
                      P_IP_HFMT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 (GzHeader.gzh_extra_len g)); Z_to_bv 64 (GzHeader.gzh_hcrc g)] []);
              [ exact AOK | exact MC1 | apply P_infO_lib.rw_cells_nil17; clear - CE ALO AL AH AAB AB47; lia | cbn; clear; lia | exact A16
              | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
              | change (u64s [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 (GzHeader.gzh_extra_len g)); Z_to_bv 64 (GzHeader.gzh_hcrc g)])
                  with (cells_bytes [C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 (GzHeader.gzh_extra_len g)));
                                     C8 (Z_to_bv 64 (GzHeader.gzh_hcrc g))]);
                apply rw_cells_bytes_at; exact SW1
              | vm_compute; reflexivity
              | cbn [args_static_r2 arg_static_r2 app]
              | unfold rih_note_line, nl; apply zline_done; [unfold zlength; cbn; lia| exact RD| exact RT| exact RTI| exact RX| exact RO| exact RXL| exact RH]
              | vm_compute; reflexivity
              | exact L0
              | apply rih_note_line_bytes
              | unfold zlength; cbn [length Z.of_nat]; clear; lia
              | clear - OBR; lia
              | exact FRM0 ].
            split; [vm_compute; reflexivity|].
            split; [split; [exact RD| apply rih_mod64_mod32]|].
            split; [split; [exact RT| apply rih_mod64_mod32]|].
            split; [split; [exact RTI| rewrite unsigned_lit by exact RTI; reflexivity]|].
            split; [split; [exact RX| apply rih_mod64_mod32]|].
            split; [split; [exact RO| apply rih_mod64_mod32]|].
            split; [split; [exact RXL| rewrite rih_sx32_mod32; apply Z.mod_small; exact RXL]|].
            split; [split; [exact RH| apply rih_mod64_mod32]| exact I]. }
          cbv beta. intros r st2 ms2 PO. apply evt_done.
          eapply (rihOM_step F d c m P_IP_RET_RIH x8 x9 x18 x22 x23 x25 x26 x27 [] [rih_note_line g]);
            [ exact AOK | reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
            | exact SC1 | exact PR1
            | eapply munch_weaken; [| exact MU1]; unfold sub_fp, noteW_G_r2; cbn [outside]; intros; clear - ALO H; lia
            | exact WM1 | exact PO ]. }
      cbv beta. intros [] d1 st1 ms1 M1.
      (* ---- the extra buffer ---- *)
      eapply implMD_bind with (Q1 := rihOM F d c m P_IP_RIH_NAME x8 x9 x18 x22 x23 x25 x26 x27
                                       ([rih_note_line g] ++ rih_opt (DslBytes.s "  hdr_extra") (ib_extra b))).
      { unfold rihOM in M1.
        destruct M1 as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR1 & fc1 & m1
                        & -> & FRM01 & D1 & MC1 & SC1 & PR1 & MU1 & WM1).
        cbn [snd] in D1. subst d1.
        pose proof MC1 as (LA1 & LBL1 & _ & _ & _ & _ & _ & _ & _ & HP1 & LR1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI1 & _ & _).
        pose proof (LR_RIH _ _ _ _ _ _ _ LR1 HP1) as RC1. rewrite vnotes_d_t in RC1.
        destruct RC1 as (h1 & e1 & n1 & cp1 & em1 & nm1 & cm1 & pad1 & IH1 & RCASE1).
        rewrite IZ in RCASE1. cbv beta iota zeta in RCASE1.
        change (ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) with b in RCASE1.
        destruct RCASE1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BE1 & _ & _).
        pose proof (rih_ihdr_split _ _ _ _ _ _ _ _ _ _ IH1) as (_ & IE1 & _ & _ & IEM1 & _ & _).
        assert (OB1 : d_out_bytes (vnotes_d [rih_note_line g] d) + 239 < 2^63).
        { pose proof (vnotes_out_bytes [rih_note_line g] d ltac:(repeat constructor; lia)) as X. cbn [length Z.of_nat] in X. clear - X OBR. lia. }
        destruct (ib_extra b) as [le|] eqn:EB.
        - (* dsl_report(V, "  hdr_extra", 0, e, extra_n) *)
          try rewrite EB in BE1. destruct BE1 as (EP & EBY & EF & ECAP & ELEN & EHA & EHI). subst em1.
          apply implM_prefix'.
          eapply (oip_r2 _ (ac_sp F) e1 (zlength le) m1 FR1 fc1);
            [ clear - EP EHA AH; unfold zlength in *; lia | intros _; clear - ELEN; unfold zlength in *; lia | exact IE1 | exact IEM1 | | ].
          + intros EZ. exfalso. clear - EZ EP. lia.
          + intros _. apply evt_done.
            eapply P_vnote.implM_post_evt_sp.
            { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) (vnotes_d [rih_note_line g] d) st1 m1
                        (vnotes_vmc [rih_note_line g] c) (DslBytes.s "  hdr_extra") le P_IP_XTAG e1 0 []);
                [ exact AOK | exact MC1 | apply P_infO_lib.rw_cells_nil17; clear - CE ALO AL AH AAB AB47; lia | cbn; clear; lia | exact A16
                | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
                | vm_compute; reflexivity | cbn; clear; lia | clear; lia
                | exact EF | exact EBY | clear - EP; lia | clear - EP EHA AH; unfold zlength in *; lia
                | exact OB1 | exact FRM01 ]. }
            cbv beta. intros r st2 ms2 PO. apply evt_done.
            eapply (rihOM_step F d c m P_IP_RIH_NAME x8 x9 x18 x22 x23 x25 x26 x27 [rih_note_line g]);
              [ exact AOK | reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
              | exact SC1 | exact PR1 | exact MU1 | exact WM1 | exact PO ].
        - (* no extra buffer *)
          try rewrite EB in BE1. cbn [rih_buf_r2] in BE1. subst e1. apply implMD_ret.
          eapply (oip_r2 _ (ac_sp F) 0 em1 m1 FR1 fc1);
            [ clear; lia | intros X; exfalso; apply X; reflexivity | exact IE1 | exact IEM1 | | ].
          + intros _. apply evt_done. unfold rihOM.
            exists ra, t0, t1, t2, a0, a1, a2, (Z_to_bv 64 0), a4, a5, a6, a7, t3, t4, t5, t6, FR1, fc1, m1.
            cbn [rih_opt]. rewrite app_nil_r.
            split; [reflexivity|]. split; [exact FRM01|]. split; [reflexivity|]. split; [exact MC1|].
            split; [exact SC1|]. split; [exact PR1|]. split; [exact MU1| exact WM1].
          + intros NZ. exfalso. apply NZ. reflexivity. }
      cbv beta. intros [] d2 st2 ms2 M2.
      (* ---- the name buffer ---- *)
      eapply implMD_bind with (Q1 := rihOM F d c m P_IP_RIH_COMM x8 x9 x18 x22 x23 x25 x26 x27
                                       ([rih_note_line g] ++ rih_opt (DslBytes.s "  hdr_extra") (ib_extra b)
                                        ++ rih_opt (DslBytes.s "  hdr_name") (ib_name b))).
      { unfold rihOM in M2.
        destruct M2 as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2
                        & -> & FRM02 & D2 & MC2 & SC2 & PR2 & MU2 & WM2).
        cbn [snd] in D2. subst d2.
        set (LE := [rih_note_line g] ++ rih_opt (DslBytes.s "  hdr_extra") (ib_extra b)) in *.
        pose proof MC2 as (LA2 & LBL2 & _ & _ & _ & _ & _ & _ & _ & HP2 & LR2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & _ & _).
        pose proof (LR_RIH _ _ _ _ _ _ _ LR2 HP2) as RC2. rewrite vnotes_d_t in RC2.
        destruct RC2 as (h2 & e2 & n2 & cp2 & em2 & nm2 & cm2 & pad2 & IH2 & RCASE2).
        rewrite IZ in RCASE2. cbv beta iota zeta in RCASE2.
        change (ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) with b in RCASE2.
        destruct RCASE2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BN2 & _).
        pose proof (rih_ihdr_split _ _ _ _ _ _ _ _ _ _ IH2) as (_ & _ & IN2 & _ & _ & INM2 & _).
        assert (OB2 : d_out_bytes (vnotes_d LE d) + 239 < 2^63).
        { destruct (rih_opt_ok (DslBytes.s "  hdr_extra") (ib_extra b)) as [OF OL].
          pose proof (vnotes_out_bytes LE d ltac:(unfold LE; apply Forall_app; split; [repeat constructor; lia| exact OF])) as X.
          assert (LL : (length LE <= 2)%nat) by (unfold LE; rewrite length_app; cbn [length]; clear - OL; lia).
          clear - X LL OBR. lia. }
        destruct (ib_name b) as [ln|] eqn:EN.
        - (* dsl_report(V, "  hdr_name", 0, n, name_n) *)
          try rewrite EN in BN2. destruct BN2 as (NP & NBY & NF & NCAP & NLEN & NHA & NHI). subst nm2.
          apply implM_prefix'.
          eapply (oip_r3 _ (ac_sp F) n2 (zlength ln) m2 FR2 fc2);
            [ clear - NP NHA AH; unfold zlength in *; lia | intros _; clear - NLEN; unfold zlength in *; lia | exact IN2 | exact INM2 | | ].
          + intros EZ. exfalso. clear - EZ NP. lia.
          + intros _. apply evt_done.
            eapply P_vnote.implM_post_evt_sp.
            { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) (vnotes_d LE d) st2 m2
                        (vnotes_vmc LE c) (DslBytes.s "  hdr_name") ln P_IP_NTAG n2 0 []);
                [ exact AOK | exact MC2 | apply P_infO_lib.rw_cells_nil17; clear - CE ALO AL AH AAB AB47; lia | cbn; clear; lia | exact A16
                | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
                | vm_compute; reflexivity | cbn; clear; lia | clear; lia
                | exact NF | exact NBY | clear - NP; lia | clear - NP NHA AH; unfold zlength in *; lia
                | exact OB2 | exact FRM02 ]. }
            cbv beta. intros r st3 ms3 PO. apply evt_done.
            eapply (rihOM_step F d c m P_IP_RIH_COMM x8 x9 x18 x22 x23 x25 x26 x27 LE);
              [ exact AOK | unfold LE; rewrite <- app_assoc; reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
              | exact SC2 | exact PR2 | exact MU2 | exact WM2 | exact PO ].
        - (* no name buffer *)
          try rewrite EN in BN2. cbn [rih_buf_r2] in BN2. subst n2. apply implMD_ret.
          eapply (oip_r3 _ (ac_sp F) 0 nm2 m2 FR2 fc2);
            [ clear; lia | intros X; exfalso; apply X; reflexivity | exact IN2 | exact INM2 | | ].
          + intros _. apply evt_done. unfold rihOM.
            exists ra, t0, t1, t2, a0, a1, a2, (Z_to_bv 64 0), a4, a5, a6, a7, t3, t4, t5, t6, FR2, fc2, m2.
            cbn [rih_opt]. rewrite app_nil_r. fold LE.
            split; [reflexivity|]. split; [exact FRM02|]. split; [reflexivity|]. split; [exact MC2|].
            split; [exact SC2|]. split; [exact PR2|]. split; [exact MU2| exact WM2].
          + intros NZ. exfalso. apply NZ. reflexivity. }
      cbv beta. intros [] d3 st3 ms3 M3.
      (* ---- the comment buffer, then keep's call site ---- *)
      unfold rihOM in M3.
      destruct M3 as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3
                      & -> & FRM03 & D3 & MC3 & SC3 & PR3 & MU3 & WM3).
      cbn [snd] in D3. subst d3.
      set (LN := [rih_note_line g] ++ rih_opt (DslBytes.s "  hdr_extra") (ib_extra b) ++ rih_opt (DslBytes.s "  hdr_name") (ib_name b)) in *.
      pose proof MC3 as (LA3 & LBL3 & _ & _ & _ & _ & _ & _ & _ & HP3 & LR3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI3 & _ & _).
      pose proof (LR_RIH _ _ _ _ _ _ _ LR3 HP3) as RC3. rewrite vnotes_d_t in RC3.
      destruct RC3 as (h3 & e3 & n3 & cp3 & em3 & nm3 & cm3 & pad3 & IH3 & RCASE3).
      rewrite IZ in RCASE3. cbv beta iota zeta in RCASE3.
      change (ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) with b in RCASE3.
      destruct RCASE3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BC3).
      pose proof (rih_ihdr_split _ _ _ _ _ _ _ _ _ _ IH3) as (_ & _ & _ & IC3 & _ & _ & ICM3).
      assert (OB3 : d_out_bytes (vnotes_d LN d) + 239 < 2^63).
      { destruct (rih_opt_ok (DslBytes.s "  hdr_extra") (ib_extra b)) as [OF1 OL1].
        destruct (rih_opt_ok (DslBytes.s "  hdr_name") (ib_name b)) as [OF2 OL2].
        pose proof (vnotes_out_bytes LN d ltac:(unfold LN; apply Forall_app; split; [repeat constructor; lia| apply Forall_app; split; assumption]))
          as X.
        assert (LL : (length LN <= 3)%nat) by (unfold LN; rewrite !length_app; cbn [length]; clear - OL1 OL2; lia).
        clear - X LL OBR. lia. }
      destruct (ib_comm b) as [lc|] eqn:EC.
      + (* dsl_report(V, "  hdr_comm", 0, c, comm_n), back at keep's call *)
        try rewrite EC in BC3. destruct BC3 as (CP & CBY & CF & CCAP & CLEN & CHA & CHI). subst cm3.
        apply implM_prefix'.
        eapply (oip_r4 _ (ac_sp F) cp3 (zlength lc) m3 FR3 fc3);
          [ clear - CP CHA AH; unfold zlength in *; lia | intros _; clear - CLEN; unfold zlength in *; lia | exact IC3 | exact ICM3 | | ].
        * intros EZ. exfalso. clear - EZ CP. lia.
        * intros _. apply evt_done.
          eapply P_vnote.implM_post_evt_sp.
          { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) (vnotes_d LN d) st3 m3
                      (vnotes_vmc LN c) (DslBytes.s "  hdr_comm") lc P_IP_CTAG cp3 0 []);
              [ exact AOK | exact MC3 | apply P_infO_lib.rw_cells_nil17; clear - CE ALO AL AH AAB AB47; lia | cbn; clear; lia | exact A16
              | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
              | vm_compute; reflexivity | cbn; clear; lia | clear; lia
              | exact CF | exact CBY | clear - CP; lia | clear - CP CHA AH; unfold zlength in *; lia
              | exact OB3 | exact FRM03 ]. }
          cbv beta. intros r st4 ms4 PO. apply evt_done.
          assert (LSE : rih_lines (d_t d) = LN ++ [firstn 239 (report_line (DslBytes.s "  hdr_comm") 0 lc)]).
          { unfold rih_lines. rewrite IZ. cbv beta iota zeta. change (ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) with b.
            change (hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) with g. rewrite EC. unfold LN. cbn [rih_opt].
            rewrite <- !app_assoc. reflexivity. }
          rewrite LSE.
          eapply (rihOM_step F d c m P_IP_KEEP x8 x9 x18 x22 x23 x25 x26 x27 LN);
            [ exact AOK | reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
            | exact SC3 | exact PR3 | exact MU3 | exact WM3 | exact PO ].
      + (* no comment buffer: keep's call *)
        try rewrite EC in BC3. cbn [rih_buf_r2] in BC3. subst cp3. apply implMD_ret.
        eapply (oip_r4 _ (ac_sp F) 0 cm3 m3 FR3 fc3);
          [ clear; lia | intros X; exfalso; apply X; reflexivity | exact IC3 | exact ICM3 | | ].
        * intros _. apply evt_done.
          assert (LSE : rih_lines (d_t d) = LN).
          { unfold rih_lines. rewrite IZ. cbv beta iota zeta. change (ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) with b.
            change (hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) with g. rewrite EC. unfold LN. cbn [rih_opt].
            rewrite !app_nil_r. reflexivity. }
          rewrite LSE. unfold rihOM.
          exists ra, t0, t1, t2, a0, a1, a2, (Z_to_bv 64 0), a4, a5, a6, a7, t3, t4, t5, t6, FR3, fc3, m3.
          split; [reflexivity|]. split; [exact FRM03|]. split; [reflexivity|]. split; [exact MC3|].
          split; [exact SC3|]. split; [exact PR3|]. split; [exact MU3| exact WM3].
        * intros NZ. exfalso. apply NZ. reflexivity.
  Qed.

  (** from note_msg's return (target_run+0x2250) to the accounting tail +0x3acc: report_ihdr, keep(V, K_RAW, sc_out,
      produced), the stream's cursors cleared, acct (      split out of infpush_core so each Qed stays under the gate) *)
  Lemma ip_tail_msg : forall F (d d11 : DS) (st11 : PState) (m m2 m11 : mem) (c11 : vmc)
      (out : list Z) (rcv : Z) (zs : zstrm) (ist : inflate_state) (slot : N) (hnv pv A2 : Z) (scr : list byte)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (FR11 : bvmap 5 word) (fc11 : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    presP F (winArmP F) m m2 -> pscratch F m2 -> presP F (winVP F) m2 m11 -> rw_cells psegs m11 (ac_sp F) [CB 80 scr] ->
    MINVC F d11 st11 m11 c11 -> frm0 fc11 ->
    dinv d11 -> mf 7 d d11 -> d_out_bytes d11 + 4 * 239 < 2^63 -> d_pc d11 <= d_fe d11 ->
    (slot < 16)%N -> nthN slot (d_h d11) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf zs ist); h_n := hnv |} ->
    nthN slot (pws c11) 0 = pv -> 0 < pv -> pv + 112 <= ATOP -> -2^31 <= rcv < 2^31 ->
    rw_cells psegs m11 (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))] -> rblock_range A2 16400 ->
    bytes_at psegs m11 (A2 + 16) (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> 0 <= zlength out <= 16384 ->
    implM psegs (bindD (ZArmsGen.report_ihdr ps_so set_so_ps (DslBytes.s "hdr"))
                   (fun _ => bindD (keepD raw_malloc raw_free K_RAW out)
                               (fun _ => retD (if (rcv =? Z_OK) || (rcv =? Z_STREAM_END) then DSL_OK else DSL_LIBERR))) d11) st11
      (fun r st' ms' => implM psegs (accountD (Z.of_N 20) (fst r) (snd r)) st'
                          (arm_postP librep hp F 20 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 rcv)
               x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (zlength out)) x19 x20 x21 (Z_to_bv 64 (pk_cfg_len (ac_k F)))
               (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (Z.of_N 20))
               (Z_to_bv 64 (ac_cfg F)) x28 x29 x30 x31) FR11 (Z_to_bv 64 P_IP_RET_MSG) fc11 None m11 (seg_rom psegs)).
  Proof.
    intros F d d11 st11 m m2 m11 c11 out rcv zs ist slot hnv pv A2 scr x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21
           x28 x29 x30 x31 FR11 fc11 AOK NOK NLE NSK PR02 PSC2 PR2_11 SB011 MC11 FRM11 DI11 MF011 OB11 PC11 SLT NTH11 PWSL11
           PV0' PVA RCR SOm11 RBA OUT11 OUTB OLZ.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct RBA as (X1 & X2 & X3 & X4 & X5).
    set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf zs ist); h_n := hnv |}) in *.
    pose proof (rw_cells_split_CB psegs m11 (ac_sp F) [] 80 scr [] [16; 64]%nat SB011 ltac:(reflexivity)) as SBs11.
    cbn [mk_CB_cells app] in SBs11.
    lazymatch type of SBs11 with rw_cells _ _ _ (CB 16 ?a :: CB 64 ?b :: _) => set (sc16 := a) in SBs11; set (sc64 := b) in SBs11 end.
    pose proof (rw_cells_cb_words m11 (ac_sp F) [] 2 sc16 [CB 64 sc64] SBs11) as SW11.
    cbn [zcells zjunks app map firstn skipn] in SW11. clear SBs11.
    (* the lines report_ihdr will print (at most four of at most 239 bytes: the ihdr record at m11, LR_RIH) *)
    pose proof MC11 as (LA11 & LBL11 & errv11 & V11 & REL11 & WF11 & BAND11 & CH11 & SCR11 & HP11 & LR11 & _).
    destruct (rih_lines_ok _ _ (LR_RIH _ _ _ _ _ _ _ LR11 HP11)) as (RLL & RLN).
    (* ==== +0x2250 .. +0x2308: report_ihdr, inlined ==== *)
    eapply implMD_bind.
    { eapply (rih_siteO_IP F d11 st11 m11 c11); [exact AOK| exact MC11| exact SW11| exact OB11| exact FRM11]. }
    cbv beta. intros [] d12 st12 ms12 PO12.
    destruct PO12 as (ra12 & w12a & w12b & w12c & w12d & w12e & w12f & w12g & w12h & w12i & w12j & w12k & w12l & w12m & w12n & w12o
                      & FR12 & fc12 & m12 & -> & FRM12 & Ed12 & MC12 & (scr12 & SB12) & PR1112 & MU1112 & WM1112).
    cbn [snd] in Ed12, MC12. unfold wz in *.
    set (ls := rih_lines (d_t d11)) in *.
    assert (DI12 : dinv d12) by (rewrite Ed12; apply vnotes_d_dinv; [exact RLL| clear - OB11 RLN; lia| exact DI11]).
    assert (MF1112 : mf 4 d11 d12) by (rewrite Ed12; eapply mf_mono; [apply vnotes_d_mf; [exact RLL| exact PC11]| clear - RLN; lia]).
    assert (PC12 : d_pc d12 <= d_fe d12) by exact (mf_pcfe _ _ _ MF1112).
    assert (NTH12 : nthN slot (d_h d12) h_empty = e1) by (rewrite Ed12, vnotes_d_h; exact NTH11).
    set (c12 := vnotes_vmc ls c11) in *.
    assert (PWSL12 : nthN slot (pws c12) 0 = pv) by (unfold c12; rewrite vnotes_vmc_pws; exact PWSL11).
    pose proof MC12 as (LA12 & LBL12 & errv12 & V12 & REL12 & WF12 & BAND12 & CH12 & SCR12 & HP12 & LR12 & AEF12 & SO12 & PAY12 & CFG12
                        & IB112 & IB212 & IB312 & ERR12 & UP12 & UR12 & MEMI12 & ST12 & AUX12).
    (* sc_out's statics cell and the output bytes at m12 (the lines wrote below SPF+16, V's output cells, stdout) *)
    assert (SOm12 : rw_cells psegs m12 (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOm11| exact MU1112| exact WM1112|]. unfold noteW_G_r2, PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL AH AAB AB47. lia. }
    assert (OUT12 : bytes_at psegs m12 (A2 + 16) (to_bytes (out))).
    { eapply bytes_at_transport; [exact OUT11| exact MU1112|]. unfold noteW_G_r2. unfold to_bytes. rewrite length_map. cbn.
      clear - X1 X2 X3 X4 X5 AH OLZ CE ALO AL AAB AB47. unfold zlength, P_V_OFF in *. lia. }
    (* sc_out's block at m12 (scratch_ok): the same address as at m2 *)
    pose proof SCR12 as (T112 & T212 & T312 & T412 & LA012 & p112 & p212 & p312 & p412 & A112 & A212 & A312 & A412 & j112 & j212 & j312
                         & ELA12 & SCC12 & J112 & J212 & J312).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC12) as [SCI12 SCr12]. cbn [cells_size csize Nat.add] in SCr12. change (Z.of_nat 8) with 8 in SCr12.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCr12) as [SCO12 _]. clear SCr12.
    assert (IN212 : In (p212, A212, 16400) (ac_lb F ++ LA12 ++ LBL12))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA12; apply in_or_app; right; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP12 IN212) as (O112 & O212 & O312 & O412 & O512).
    cbn in O112, O212, O312, O412, O512.
    assert (A2E12 : A212 = A2).
    { pose proof (P_infO_lib.rw_cells_C8_eqO _ _ _ _ SOm12 SCO12) as EA. apply (f_equal bv_unsigned) in EA.
      rewrite !unsigned_lit in EA by (clear - X1 X4 O112 O412 AH; lia). clear - EA. lia. }
    subst A212. clear SCI12 SCO12.
    (* ==== +0x2308: keep(V, K_RAW, sc_out, produced) (keep may evict the pushing stream: K_INF keep site) ==== *)
    apply implM_prefix'.
    eapply (oip_s8 _ (ac_sp F) (A2 + 16) m12 FR12 fc12); [clear - X1 X4 AH; lia| exact SOm12|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (keep_cur_infO_stmt_r2 F d12 st12 m12 c12 LA12 LBL12 errv12 K_RAW (out) (A2 + 16) (p212, A2, 16400)
                slot (zs) ist hnv pv);
        first [ exact AOK | exact V12 | exact REL12 | exact WF12 | exact BAND12 | exact CH12 | exact SCR12 | exact HP12 | exact LR12
              | exact AEF12 | exact SO12 | exact PAY12 | exact CFG12 | exact IB112 | exact IB212 | exact IB312 | exact ERR12 | exact UP12
              | exact UR12 | exact MEMI12 | exact AUX12 | exact ST12 | exact DI12 | exact PC12 | exact OUTB | exact OUT12 | exact IN212
              | exact FRM12 | exact SLT | exact NTH12 | exact PWSL12 | idtac ].
      - left; reflexivity.
      - clear - OLZ; lia.
      - cbn [blk_addr blk_size fst snd]; clear; lia.
      - cbn [blk_addr blk_size fst snd]; clear - OLZ; lia.
      - unfold P_IP_RET_KEEP; vm_compute; reflexivity. }
    cbv beta. intros [] d13 st13 ms13 PO13.
    destruct PO13 as (ra13 & w13a & w13b & w13c & w13d & w13e & w13f & w13g & w13h & w13i & w13j & w13k & w13l & w13m & w13n & w13o
                      & FR13 & fc13 & m13 & c13 & -> & FRM13 & MC13 & PR1213 & DI13 & MF1213 & WBK13 & (ni13 & ai13 & no13 & ao13 & CUR13) & CLR13).
    cbn [snd] in MC13, DI13, MF1213, CLR13.
    rewrite (ret_pc_even P_IP_RET_KEEP) by (unfold P_IP_RET_KEEP; cbn; lia).
    unfold wz in *.
    (* ==== +0x231c: the stream's four cursors cleared ; s11 ; j +0x3acc ==== *)
    apply implMD_ret.
    pose proof MC13 as (LA13 & LBL13 & errv13 & V13 & REL13 & WF13 & BAND13 & CH13 & SCR13 & HP13 & LR13 & AEF13 & SO13 & PAY13 & CFG13
                        & IB113 & IB213 & IB313 & ERR13 & UP13 & UR13 & MEMI13 & ST13 & AUX13).
    unfold zs_curwR in CUR13. rewrite Z.add_0_r in CUR13. destruct CUR13 as (CNI13 & CAI13 & CNO13 & CAO13).
    eapply (oip_s9 _ (ac_sp F) pv (rcv) _ _ _ _ m13 FR13 fc13);
      [clear - PV0'; lia| clear - PVA AH; lia| clear - RCR; lia| exact MEMI13| exact CNI13| exact CAI13| exact CNO13| exact CAO13|].
    intros m14 z10 MU1314 WM1314 MI14 ZNI ZAI ZNO ZAO. apply evt_done.
    assert (MU1314' : munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)] m13 m14).
    { eapply munch_weaken; [| exact MU1314]. intros x Hx. cbn [outside] in *. destruct Hx as (H1 & H2 & H3 & H4 & _).
      split; [clear - H1 H2; lia| split; [clear - H3 H4; lia| exact I]]. }
    assert (Z14 : zs_curwR m14 pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)).
    { unfold zs_curwR. rewrite Z.add_0_r. split; [exact ZNI|]. split; [exact ZAI|]. split; [exact ZNO| exact ZAO]. }
    destruct (CLR13 m14 MU1314' WM1314 MI14 Z14) as (MC14 & PR1214).
    (* ---- the window from the entry (winArmP) and the four pscratch bands at m14 ---- *)
    assert (VA : forall a, winVP F a -> winArmP F a)
      by (intros a X; clear - X; unfold winVP, winArmP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia).
    assert (WA : forall a, WRI F a -> winArmP F a)
      by (intros a [X|X]; clear - X; unfold winVP, winArmP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia).
    assert (VW : forall a, winVP F a -> WRI F a) by (intros a X; left; exact X).
    assert (PRA14 : presP F (winArmP F) m m14).
    { eapply P_fr_lib.presP_trans; [exact PR02|]. eapply P_fr_lib.presP_trans; [exact (presP_weakenO _ _ _ _ _ VA PR2_11)|].
      eapply P_fr_lib.presP_trans; [exact (presP_weakenO _ _ _ _ _ WA PR1112)| exact (presP_weakenO _ _ _ _ _ VA PR1214)]. }
    assert (PRW : presP F (WRI F) m2 m14).
    { eapply P_fr_lib.presP_trans; [exact (presP_weakenO _ _ _ _ _ VW PR2_11)|].
      eapply P_fr_lib.presP_trans; [exact PR1112| exact (presP_weakenO _ _ _ _ _ VW PR1214)]. }
    assert (PSC14 : pscratch F m14).
    { pose proof PSC2 as (_ & (hnb & HNB2) & (hlb & HLB2) & (locb & LOC2)).
      unfold pscratch. split; [| split; [| split]].
      - exists scr12. eapply (rw_cells_presP_keepO F (winVP F) m12 m14);
          [exact SB12| exact PR1214| clear; lia| cbn; clear - CE ALO AL AH AAB AB47; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia.
      - exists hnb. eapply (rw_cells_presP_keepO F (WRI F) m2 m14);
          [exact HNB2| exact PRW| unfold P_HN_OFF; clear; lia| unfold P_HN_OFF; cbn; clear - CE ALO AL AH AAB AB47; lia|].
        intros a Ha [X|X]; unfold winVP, P_V_OFF, P_HN_OFF in *; cbn in Ha; clear - Ha X; lia.
      - exists hlb. eapply (rw_cells_presP_keepO F (WRI F) m2 m14);
          [exact HLB2| exact PRW| unfold P_S_OFF; clear; lia| unfold P_S_OFF; cbn; clear - CE ALO AL AH AAB AB47; lia|].
        intros a Ha [X|X]; unfold winVP, P_V_OFF, P_S_OFF in *; cbn in Ha; clear - Ha X; lia.
      - exists locb. eapply (rw_cells_presP_keepO F (WRI F) m2 m14);
          [exact LOC2| exact PRW| unfold P_LOCALS_OFF; clear; lia| unfold P_LOCALS_OFF; cbn; clear - CE ALO AL AH AAB AB47; lia|].
        intros a Ha [X|X]; unfold winVP, P_V_OFF, P_LOCALS_OFF in *; cbn in Ha; clear - Ha X; lia. }
    assert (MF013 : mf (7 + 4 + 0) d d13).
    { eapply mf_trans; [eapply mf_trans; [exact MF011| exact MF1112| lia| lia]| exact MF1213| lia| lia]. }
    assert (AF13 : arm_frame d d13) by (eapply mf_arm_frame; [exact MF013| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    (* ==== +0x3acc: the accounting tail (s3 = 20, s11 = rc is Z_OK / Z_STREAM_END ? 0 : 1) ==== *)
    cbn [fst snd].
    set (rcf := if (rcv =? 0) || (rcv =? 1) then 0 else 1) in *.
    assert (RCF : 0 <= rcf <= 2) by (unfold rcf; destruct ((rcv =? 0) || (rcv =? 1)); lia).
    replace (if (rcv =? Z_OK) || (rcv =? Z_STREAM_END) then DSL_OK else DSL_LIBERR) with rcf
      by (unfold rcf, Z_OK, Z_STREAM_END, DSL_OK, DSL_LIBERR; reflexivity).
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    pose proof (acct_post_generic_r2 LR_FRAME LR_VM) as AP. unfold acct_goal, arm_regsP, wz in AP.
    eapply (AP F 20%N d d13 m m14 st13 c13 rcf).
    unfold acct_pre.
    refine (conj AOK (conj NOK (conj NLE (conj NSK (conj RCF (conj _ (conj MC14 (conj PSC14 (conj PRA14 (conj DI13 (conj AF13 FRM13))))))))))).
    lia.
  Qed.

  (** from the push line's return (target_run+0x2208) on: report(V, "inf_push", rc, sc_out, produced), the counters line,
      note_msg, then ip_tail_msg (      split out of infpush_core so each Qed stays under the gate) *)
  Lemma ip_mid_note : forall F (d d8 : DS) (st8 : PState) (m m2 m8 : mem) (c8 : vmc)
      (out : list Z) (rcv : Z) (zs : zstrm) (ist : inflate_state) (slot : N) (hnv pv A2 : Z) (scr : list byte)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (FR8 : bvmap 5 word) (fc8 : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    d_pc d <= d_fe d -> d_out_bytes d + 239 * 64 < 2 ^ 62 ->
    presP F (winArmP F) m m2 -> pscratch F m2 -> rw_cells psegs m2 (ac_sp F) [CB 80 scr] -> presP F (winVP F) m2 m8 ->
    MINVC F d8 st8 m8 c8 -> frm0 fc8 ->
    dinv d8 -> mf 4 d d8 -> d_out_bytes d8 + 239 < 2^63 -> d_pc d8 <= d_fe d8 ->
    (slot < 16)%N -> nthN slot (d_h d8) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf zs ist); h_n := hnv |} ->
    nthN slot (pws c8) 0 = pv -> 0 < pv -> pv + 112 <= ATOP -> -2^31 <= rcv < 2^31 ->
    rw_cells psegs m8 (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))] -> rblock_range A2 16400 ->
    bytes_at psegs m8 (A2 + 16) (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> 0 <= zlength out <= 16384 ->
    implM psegs (bindD (zreport ps_so set_so_ps (DslBytes.s "inf_push") rcv out)
                  (fun _ => bindD (ZArmsGen.note_counters ps_so set_so_ps zs)
                  (fun _ => bindD (ZArmsGen.note_msg ps_so set_so_ps zs)
                  (fun _ => bindD (ZArmsGen.report_ihdr ps_so set_so_ps (DslBytes.s "hdr"))
                  (fun _ => bindD (keepD raw_malloc raw_free K_RAW out)
                  (fun _ => retD (if (rcv =? Z_OK) || (rcv =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)))))) d8) st8
      (fun r st' ms' => implM psegs (accountD (Z.of_N 20) (fst r) (snd r)) st'
                          (arm_postP librep hp F 20 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 rcv)
               x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (zlength out)) x19 x20 x21 (Z_to_bv 64 (pk_cfg_len (ac_k F)))
               (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (Z.of_N 20))
               (Z_to_bv 64 (ac_cfg F)) x28 x29 x30 x31) FR8 (Z_to_bv 64 P_IP_RET_NOTE) fc8 None m8 (seg_rom psegs)).
  Proof.
    intros F d d8 st8 m m2 m8 c8 out rcv zs ist slot hnv pv A2 scr x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21
           x28 x29 x30 x31 FR8 fc8 AOK NOK NLE NSK RM1 RM3 PR02 PSC2 SB02 PR2_8 MC8 FRM8 DI8 MF08 OB8 PC8 SLT NTH8 PWSL8
           PV0' PVA RCR SOm8 RBA OUT8 OUTB OLZ.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct RBA as (X1 & X2 & X3 & X4 & X5).
    set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf zs ist); h_n := hnv |}) in *.
    apply implM_prefix'.
    eapply (oip_s5 _ (ac_sp F) (A2 + 16) m8 FR8 fc8); [clear - X1 X4 AH; lia| exact SOm8|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d8 st8 m8 _ (DslBytes.s "inf_push") (out)
                P_IP_RFMT (A2 + 16) (rcv) []);
        [ exact AOK | exact MC8 | apply P_infO_lib.rw_cells_nil17; clear - CE ALO AL AH AAB AB47; lia | cbn; clear; lia | exact A16
        | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
        | vm_compute; reflexivity | cbn; lia | clear - RCR; lia | exact OUTB | exact OUT8 | clear - X1; lia
        | clear - X1 X4 AH OLZ; lia | clear - OB8; lia | exact FRM8 ]. }
    cbv beta. intros [] d9 st9 ms9 PO9.
    destruct PO9 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9 & FRc9 & PR89 & MU89 & WM89).
    cbn [snd] in Ed9. cbn [snd] in MC9.
    rewrite (ret_pc_even P_IP_RET_REPORT) by (unfold P_IP_RET_REPORT; cbn; lia).
    unfold wz in *.
    (* the D-state after the report *)
    match type of Ed9 with d9 = PA_model.vnote_d true ?L9 d8 => set (l9 := L9) in * end.
    assert (LL9 : zlength l9 <= 239) by (subst l9; apply zlength_firstn239).
    assert (DI9 : dinv d9) by (rewrite Ed9; apply vnote_d_dinv; [exact LL9| exact OB8| exact DI8]).
    assert (MF09 : mf (3 + 1 + 1) d d9) by (rewrite Ed9; eapply mf_trans; [exact MF08| apply vnote_d_mf; [exact LL9| exact PC8]| lia| lia]).
    assert (OB9 : d_out_bytes d9 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF09) as OBX; clear - OBX RM3; lia).
    assert (PC9 : d_pc d9 <= d_fe d9) by (pose proof (mf_pc _ _ _ MF09) as Q1; pose proof (mf_fe _ _ _ MF09) as Q2; clear - Q1 Q2 RM1; lia).
    assert (NTH9 : nthN slot (d_h d9) h_empty = e1) by (rewrite Ed9, vnote_d_h; exact NTH8).
    match type of MC9 with MemInvPc _ _ _ _ _ _ ?cc => set (c9 := cc) in * end.
    assert (PWSL9 : nthN slot (pws c9) 0 = pv) by (exact PWSL8).
    (* ==== +0x2224: the counters line (total_in, total_out, adler, data_type of the stream) ==== *)
    destruct (LibRepCur_inf_cnt_r2 F d9 st9 m9 c9 slot (zs) ist AOK MC9 SLT ltac:(rewrite NTH9; reflexivity))
      as (TI9 & TO9 & DT9 & AD9 & TIR & TOR & ADR & DTR).
    rewrite PWSL9 in TI9, TO9, DT9, AD9.
    apply implM_prefix'.
    eapply (oip_s6 _ (ac_sp F) pv (zs_data_type (zs)) (Z_to_bv 64 (zs_total_in (zs)))
              (Z_to_bv 64 (zs_total_out (zs))) (Z_to_bv 64 (zs_adler (zs))) m9 FR9 fc9);
      [clear - PV0'; lia| clear - PVA AH; lia| exact DTR| exact TI9| exact TO9| exact DT9| exact AD9| ].
    apply evt_done.
    unfold ZArmsGen.note_counters.
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d9 st9 m9 c9 ZF_tin _
                [PA_lu (zs_total_in (zs)); PA_lu (zs_total_out (zs)); PA_lu (zs_adler (zs));
                 PA_i (zs_data_type (zs))] P_IP_CFMT [] []);
        [ exact AOK | exact MC9 | apply P_infO_lib.rw_cells_nil17; clear - CE ALO AL AH AAB AB47; lia | cbn; clear; lia | exact A16
        | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
        | cbn [u64s map app]; apply bytes_at_nil; clear - CE ALO AL AH AAB AB47; lia
        | vm_compute; reflexivity
        | cbn [args_static_r2 arg_static_r2 app]
        | apply zline_tin; clear - TIR TOR ADR DTR; lia
        | vm_compute; reflexivity
        | exact (nc_line_len (zs))
        | exact (nc_line_bytes (zs))
        | unfold zlength; cbn [length Z.of_nat]; clear; lia
        | exact OB9
        | exact FRM9 ].
      split; [split; [clear - TIR; lia| rewrite unsigned_lit by (clear - TIR; lia); reflexivity]|].
      split; [split; [clear - TOR; lia| rewrite unsigned_lit by (clear - TOR; lia); reflexivity]|].
      split; [split; [clear - ADR; lia| rewrite unsigned_lit by (clear - ADR; lia); reflexivity]|].
      split; [split; [clear - DTR; lia| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32_sO]| exact I]. }
    cbv beta. intros [] d10 st10 ms10 PO10.
    destruct PO10 as (o0''' & o1''' & o2''' & q0''' & q1''' & q2''' & q3''' & q4''' & q5''' & q6''' & q7''' & o3''' & o4''' & o5''' & o6'''
                      & FR10 & fc10 & m10 & -> & FRM10 & Ed10 & MC10 & FRc10 & PR910 & MU910 & WM910).
    cbn [snd] in Ed10. cbn [snd] in MC10.
    rewrite (ret_pc_even P_IP_RET_CNT) by (unfold P_IP_RET_CNT; cbn; lia).
    unfold wz in *.
    (* the D-state after the counters line *)
    match type of Ed10 with d10 = PA_model.vnote_d true ?L d9 => set (l10 := L) in * end.
    assert (LL10 : zlength l10 <= 239) by (subst l10; exact (proj2 (nc_line_len (zs)))).
    assert (DI10 : dinv d10) by (rewrite Ed10; apply vnote_d_dinv; [exact LL10| exact OB9| exact DI9]).
    assert (MF010 : mf (3 + 1 + 1 + 1) d d10) by (rewrite Ed10; eapply mf_trans; [exact MF09| apply vnote_d_mf; [exact LL10| exact PC9]| lia| lia]).
    assert (OB10 : d_out_bytes d10 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF010) as OBX; clear - OBX RM3; lia).
    assert (PC10 : d_pc d10 <= d_fe d10)
      by (pose proof (mf_pc _ _ _ MF010) as Q1; pose proof (mf_fe _ _ _ MF010) as Q2; clear - Q1 Q2 RM1; lia).
    assert (NTH10 : nthN slot (d_h d10) h_empty = e1) by (rewrite Ed10, vnote_d_h; exact NTH9).
    match type of MC10 with MemInvPc _ _ _ _ _ _ ?cc => set (c10 := cc) in * end.
    assert (PWSL10 : nthN slot (pws c10) 0 = pv) by (exact PWSL8).
    pose proof MC10 as (LA10 & LBL10 & errv10 & V10 & REL10 & WF10 & BAND10 & CH10 & SCR10 & HP10 & LR10 & AEF10 & SO10 & PAY10 & CFG10
                        & IB110 & IB210 & IB310 & ERR10 & UP10 & UR10 & MEMI10 & ST10 & AUX10).
    destruct (LR_INF_MSG m10 d10 (pws c10) LA10 LBL10 slot (zs) ist hnv st10 (ac_lb F) LR10 HP10 SLT NTH10)
      as (ma & ZM & MSG10 & PV8).
    rewrite PWSL10 in MSG10, PV8.
    (* ==== +0x2244: note_msg(V, s) ==== *)
    apply implM_prefix'.
    eapply (oip_s7 _ (ac_sp F) m10 FR10 fc10).
    apply evt_done.
    eapply implMD_bind.
    { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F d10 st10 m10 c10 (zs) pv ma);
        [ exact AOK | exact MC10 | exact ZM | exact MSG10 | exact PV8 | clear - PV0'; lia | clear - PVA CE; lia | exact OB10 | exact FRM10 ]. }
    cbv beta. intros [] d11 st11 ms11 PO11.
    destruct PO11 as (g0 & g1 & g2 & gh0 & gh1 & gh2 & gh3 & gh4 & gh5 & gh6 & gh7 & g3 & g4 & g5 & g6
                      & FR11 & fc11 & m11 & -> & FRM11 & Ed11 & MC11 & FRc11 & PR1011 & MU1011 & WM1011).
    cbn [snd] in Ed11. cbn [snd] in MC11.
    rewrite (ret_pc_even P_IP_RET_MSG) by (unfold P_IP_RET_MSG; cbn; lia).
    unfold wz in *.
    (* the D-state after note_msg *)
    assert (LL11 : zlength (nm_lineP_r2 (zs)) <= 239) by exact (nm_lineO_len (zs)).
    assert (DI11 : dinv d11) by (rewrite Ed11; apply vnote_d_dinv; [exact LL11| exact OB10| exact DI10]).
    assert (MF011 : mf (3 + 1 + 1 + 1 + 1) d d11)
      by (rewrite Ed11; eapply mf_trans; [exact MF010| apply vnote_d_mf; [exact LL11| exact PC10]| lia| lia]).
    assert (OB11 : d_out_bytes d11 + 4 * 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF011) as OBX; clear - OBX RM3; lia).
    assert (PC11 : d_pc d11 <= d_fe d11)
      by (pose proof (mf_pc _ _ _ MF011) as Q1; pose proof (mf_fe _ _ _ MF011) as Q2; clear - Q1 Q2 RM1; lia).
    assert (NTH11 : nthN slot (d_h d11) h_empty = e1) by (rewrite Ed11, vnote_d_h; exact NTH10).
    match type of MC11 with MemInvPc _ _ _ _ _ _ ?cc => set (c11 := cc) in * end.
    assert (PWSL11 : nthN slot (pws c11) 0 = pv) by (exact PWSL8).
    (* ---- the window from m2 to m11: winVP (PR2_8, then the three lines) ---- *)
    assert (PR2_11 : presP F (winVP F) m2 m11).
    { eapply P_fr_lib.presP_trans; [exact PR2_8|].
      eapply P_fr_lib.presP_trans; [exact PR89|]. eapply P_fr_lib.presP_trans; [exact PR910| exact PR1011]. }
    (* the scratch band [SPF, SPF+80) at m11, as report_ihdr's two outgoing words and the rest *)
    assert (SB011 : rw_cells psegs m11 (ac_sp F) [CB 80 scr]).
    { eapply (rw_cells_presP_keepO F (winVP F) m2 m11);
        [exact SB02| exact PR2_11| clear; lia| cbn; clear - CE ALO AL AH AAB AB47; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
    (* sc_out's statics cell, the output bytes (to m11) and the produced count *)
    assert (SOm9 : rw_cells psegs m9 (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOm8| exact MU89| exact WM89|]. unfold noteW_G_r2, PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL AH AAB AB47. lia. }
    assert (SOm10 : rw_cells psegs m10 (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOm9| exact MU910| exact WM910|]. unfold noteW_G_r2, PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL AH AAB AB47. lia. }
    assert (SOm11 : rw_cells psegs m11 (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOm10| exact MU1011| exact WM1011|]. unfold noteW_G_r2, PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL AH AAB AB47. lia. }
    assert (OUT9 : bytes_at psegs m9 (A2 + 16) (to_bytes (out))).
    { eapply bytes_at_transport; [exact OUT8| exact MU89|]. unfold noteW_G_r2. unfold to_bytes. rewrite length_map. cbn.
      clear - X1 X2 X3 X4 X5 AH OLZ CE ALO AL AAB AB47. unfold zlength, P_V_OFF in *. lia. }
    assert (OUT10 : bytes_at psegs m10 (A2 + 16) (to_bytes (out))).
    { eapply bytes_at_transport; [exact OUT9| exact MU910|]. unfold noteW_G_r2. unfold to_bytes. rewrite length_map. cbn.
      clear - X1 X2 X3 X4 X5 AH OLZ CE ALO AL AAB AB47. unfold zlength, P_V_OFF in *. lia. }
    assert (OUT11 : bytes_at psegs m11 (A2 + 16) (to_bytes (out))).
    { eapply bytes_at_transport; [exact OUT10| exact MU1011|]. unfold noteW_G_r2. unfold to_bytes. rewrite length_map. cbn.
      clear - X1 X2 X3 X4 X5 AH OLZ CE ALO AL AAB AB47. unfold zlength, P_V_OFF in *. lia. }
    (* ==== +0x2250 .. +0x3acc: report_ihdr, keep, the clears, acct (ip_tail_msg) ==== *)
    exact (ip_tail_msg F d d11 st11 m m2 m11 c11 (out) (rcv) (zs) ist slot hnv pv A2 scr
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR11 fc11 AOK NOK NLE NSK PR02 PSC2 PR2_11 SB011 MC11 FRM11 DI11 MF011 OB11 PC11
             SLT NTH11 PWSL11 PV0' PVA RCR SOm11 (conj X1 (conj X2 (conj X3 (conj X4 X5)))) OUT11 OUTB OLZ).
  Qed.

  Theorem infpush_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 20%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct PSCR as ((scr & SB0) & (hn8 & SBH) & (hl & SB1) & (loc & SB2)).
    unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBH, SB1, SB2.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 20%N d) with (zstepD 20%N d).
    rewrite Z20. unfold ZArmsGen.op_inf_push.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- P_IP_ENTRY_arm. unfold wz in *.
    (* the S band at m: hn at [SPF+280, SPF+288) | [SPF+288, SPF+520) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (hn0 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 hn0 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w280 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [N0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SH2 by lia.
    clear SBw.
    (* ==== +0xbbc: hn := 0 ; want_inf(V, &hn) ==== *)
    apply implM_prefix'. eapply (oip_s0 _ (ac_sp F) (Z_to_bv 64 w280) m FR fc); [lia| lia| exact MEMI| exact N0|].
    intros m1 N1 MU1 WM1 MI1. apply evt_done.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    (* re-package the invariant at m1 (the store hit only hn) *)
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (SH21 : rw_cells psegs m1 (ac_sp F + 288) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    clear V REL CH SCR HP LR AEF SO PAY CFG ERR UP UR MEMI ST AUX BAND V1 ST1 BAND1 SH2.
    pose proof MC1 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1' & IB2' & IB3' & ERR & UP & UR & MEMI & ST & AUX).
    (* ==== w <- want_inf (hn = SPF + 280) ==== *)
    eapply implMD_bind.
    { pose proof want_inf_site_stmtO_r2 as WIs. unfold want_inf_site_stmtO_r2_stmt, P_V_OFF, P_WIHN_OFF in WIs.
      eapply (WIs F d st m1 c LA1 LBL1 errv1 (ac_sp F + 280));
        first [ exact AOK| exact V| exact REL| exact WF1| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
              | exact IB1'| exact IB2'| exact IB3'| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI
              | (unfold ZI_TICKS_P; lia)| lia| (right; split; [reflexivity| eexists; exact N1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_IP_RET_WI) by (unfold P_IP_RET_WI; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    (* the S band's other piece, and the three other scratch bands, at m2 (want_inf wrote only hn and V) *)
    assert (SH22 : rw_cells psegs m2 (ac_sp F + 288) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (hnWinO F (ac_sp F + 280)) m1 m2); [exact SH21| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia]. }
    assert (SB01 : rw_cells psegs m1 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact SB0| exact MU1| exact WM1| cbn; lia]).
    assert (SBH1 : rw_cells psegs m1 (ac_sp F + 264) [CB 8 hn8]) by (eapply rw_cells_transport; [exact SBH| exact MU1| exact WM1| cbn; lia]).
    assert (SB21 : rw_cells psegs m1 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB2| exact MU1| exact WM1| cbn; lia]).
    assert (SB02 : rw_cells psegs m2 (ac_sp F) [CB 80 scr]).
    { eapply (rw_cells_presP_keepO F (hnWinO F (ac_sp F + 280)) m1 m2); [exact SB01| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia]. }
    assert (SBH2 : rw_cells psegs m2 (ac_sp F + 264) [CB 8 hn8]).
    { eapply (rw_cells_presP_keepO F (hnWinO F (ac_sp F + 280)) m1 m2); [exact SBH1| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia]. }
    assert (SB22 : rw_cells psegs m2 (ac_sp F + 1168) [CB 56 loc]).
    { eapply (rw_cells_presP_keepO F (hnWinO F (ac_sp F + 280)) m1 m2); [exact SB21| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia]. }
    assert (PSC2 : pscratch F m2).
    { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact SB02|]. split; [exists hn8; exact SBH2|].
      split; [| exists loc; exact SB22].
      eapply (sband_merge m2 (ac_sp F + 280) w' h2); [exact N2| replace (ac_sp F + 280 + 8) with (ac_sp F + 288) by lia; exact SH22]. }
    (* the window from the entry: winArmP *)
    assert (PR01 : presP F (winArmP F) m m1).
    { pose proof MI as (LA0 & LBL0 & errv0 & _ & _ & _ & _ & _ & _ & HP0 & _).
      eapply (presP_armW F st LA0 LBL0 m m1 _); [exact HP0| exact AOK| exact MU1| exact WM1|].
      apply Forall_cons; [right; cbn; lia| apply Forall_nil]. }
    assert (PR12 : presP F (winArmP F) m1 m2).
    { eapply presP_weakenO; [| exact PR2]. intros a [X|[_ X]];
        unfold winArmP, winVP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia. }
    assert (PR02 : presP F (winArmP F) m m2) by (eapply P_fr_lib.presP_trans; [exact PR01| exact PR12]).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    (* the statics cells sc_in / sc_out (scratch_ok) *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI8 SCr]. cbn [cells_size csize Nat.add] in SCr. change (Z.of_nat 8) with 8 in SCr.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCr) as [SO8 _]. clear SCr.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2L) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
    (* ==== +0xbcc: s11 := 2 ; the three NULL tests ; stage_bytes(V, 8192, K_ZBUF) ==== *)
    apply implM_prefix'.
    eapply (oip_s1 _ (ac_sp F) pv (A1 + 16) (A2 + 16) m2 FR2 fc2);
      [ lia | lia | exact PVR | clear - Y1 Y4 AH; lia | clear - X1 X4 AH; lia | exact MEMI2 | exact SI8 | exact SO8 | | | | ].
    - (* ===== want_inf gave NULL: SKIP (s11 = 2, the accounting tail) ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      pose proof (acct_post_generic_r2 LR_FRAME LR_VM) as AP. unfold acct_goal, arm_regsP, wz in AP.
      eapply (AP F 20%N d d2 m m2 st2 c2 DSL_SKIP).
      unfold acct_pre. unfold DSL_SKIP.
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC2 (conj PSC2 (conj PR02 (conj DI2 (conj AF2 FRM2)))))))))));
        lia.
    - (* sc_in = NULL: impossible (it points into the arena) *)
      intros _ SZ. exfalso. clear - SZ Y1. lia.
    - (* sc_out = NULL: impossible *)
      intros _ _ SZ. exfalso. clear - SZ X1. lia.
    - (* ===== the stream at pv: stage, the reads, the cursors, inflate, the lines, report_ihdr, keep, the clears ===== *)
      intros PNZ _ _.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'.
      apply evt_done. cbn beta iota zeta.
      rewrite T1, T2. cbn [negb andb].
      (* ==== inb <- stage SC_IN K_ZBUF (      's stage site, sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (stage_siteP_stmt_r2 F d2 st2 m2 c2 (ac_sp F) (A1 + 16) 0%nat K_ZBUF FR2 fc2);
          [ exact AOK | exact MC2 | exact DI2 | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SI8
          | clear - Y1 Y4 AH; lia | right; reflexivity | unfold STAGE_DEPTHP; clear - ALO; lia | lia
          | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3
                       & EH3 & EA3 & K23 & MF23 & DI3 & ILEN & IBY & DICTB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even P_IP_RET_STAGE) by (unfold P_IP_RET_STAGE; cbn; lia).
      unfold wz in *.
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 8192) by (subst nst; pose proof (zlength_nonneg' inb); lia).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      assert (SIm3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SI8| exact MU3| exact WM3|]. unfold P_V_OFF, STAGE_DEPTHP, PDSL_STATICS. cbn. clear - Y1 Y2 Y3 Y4 Y5 CE ALO AL AH. lia. }
      assert (SOm3 : rw_cells psegs m3 (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SO8| exact MU3| exact WM3|]. unfold P_V_OFF, STAGE_DEPTHP, PDSL_STATICS. cbn.
        clear - Y1 Y2 Y3 Y4 Y5 X1 X2 X3 X4 X5 CE ALO AL AH. lia. }
      assert (N3 : rw_cells psegs m3 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
      { eapply rw_cells_transport; [exact N2| exact MU3| exact WM3|]. unfold P_V_OFF, STAGE_DEPTHP. cbn. clear - Y1 Y4 CE ALO AL AH. lia. }
      (* ==== the model: oc <- dsl_bounded Lz SC_OUT ; fl <- dsl_choice 5 ==== *)
      eapply (implMD_run_bind _ (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
      eapply (implMD_run_bind _ (choiceD 5)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      set (ocN := fst (boundedD SC_OUT d3)) in *. set (d4 := snd (boundedD SC_OUT d3)) in *.
      unfold choiceD. destruct (u8D d4) as [b d5] eqn:EU5. cbn [fst snd N.eqb].
      set (P := to_bytes (d_prog d3)) in *.
      (* 11-15 PA_a26.boundedD_prstep and PA_a26.bounded_sim (r2: D17b/DP/Tr2/Sp/PA_a26.v l.195 / l.67), bounded_val and
         cap_clamp at cap = SC_OUT = 16384 (16384 <= DSL_BUF_MAX, so the clamp is 16384 and the modulus 16385) *)
      assert (PS4 : prstep d3 d4) by exact (PA_a26.boundedD_prstep SC_OUT d3).
      assert (BBX : Z.of_N ocN = u16_val c3 P mod 16385 /\ vm_rel hp (ac_pay F) (ac_cfg F) d4 (set_pc c3 (u16_pc c3 P))
                    /\ vm_wf d4 /\ dkeep d3 d4).
      { pose proof (PA_a26.bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT d3 c3 REL3 WF3) as BS.
        unfold PA_a26.bounded_val, PA_a26.cap_clamp, PA_a26.DSL_BUF_MAX in BS. exact BS. }
      destruct BBX as (OCE & REL4 & WF4 & K34).
      pose proof (u8D_prstep d4) as PS5. rewrite EU5 in PS5. cbn [snd] in PS5.
      pose proof (prstep_mf _ _ PS4 PC3) as MF34.
      assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (mf_pc _ _ _ MF34); pose proof (mf_fe _ _ _ MF34); lia).
      pose proof (prstep_mf _ _ PS5 PC4) as MF45.
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF45); pose proof (mf_fe _ _ _ MF45); lia).
      pose proof (prstep_dinv _ _ PS4 PC3 DI3) as DI4. pose proof (prstep_dinv _ _ PS5 PC4 DI4) as DI5.
      pose proof (u8_pre_ofA hp F d3 st2 m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & _ & PTOP3).
      pose proof REL3 as (G1 & G2 & G3 & G4 & G5 & Grest).
      assert (PB3 : u8ro psegs m3 (mv_prog c3) P) by (rewrite G1; unfold u8ro; subst P; exact PAY3).
      set (c4 := set_pc c3 (u16_pc c3 P)) in *.
      pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (UB5 & REL5 & WF5 & K45).
      rewrite EU5 in UB5, REL5, WF5, K45. cbn [fst snd] in UB5, REL5, WF5, K45.
      pose proof K34 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
      pose proof K45 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
      rewrite E4P in UB5. fold P in UB5.
      set (c5 := set_pc c4 (u8_pc c4)) in *.
      assert (OCR : 0 <= Z.of_N ocN <= 16384) by (rewrite OCE; pose proof (Z.mod_pos_bound (u16_val c3 P) 16385 ltac:(lia)); lia).
      pose proof (u8_val_range c4 P) as BR. rewrite <- UB5 in BR.
      (* ==== +0xc10: s3 := n ; the inline u16 and choice reads ; the clamp ; a1 = 4 * fl, a2 = sc_in ==== *)
      apply implM_prefix'.
      eapply (oip_s2 _ (ac_sp F) (A1 + 16) c3 P m3 FR2 fc2);
        [ lia | lia | clear - Y1 Y4 AH; lia | exact V3 | exact PB3 | exact MEMI3 | exact PRE3
        | rewrite G1, G2; clear - PTOP3 CE ALO AL; unfold zlength in *; lia | exact SIm3 | ].
      intros m5 y10 y13 y14 V5 PB5 MI5 MU35 WM35.
      change (set_pc (set_pc c3 (u16_pc c3 P)) (u8_pc (set_pc c3 (u16_pc c3 P)))) with c5 in V5.
      change (set_pc c3 (u16_pc c3 P)) with c4.
      rewrite <- UB5, <- OCE.
      (* ---- the relation at m5 (only V's pc cell changed) ---- *)
      assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU35| exact WM35| cbn; lia]).
      assert (EHV5 : mv_h c5 = mv_h c3 /\ mv_arena c5 = mv_arena c3 /\ pws c5 = pws c3) by (subst c5 c4; unfold pws; vmcbn; repeat split; reflexivity).
      destruct EHV5 as (EHV5 & EAR5 & PWS5).
      assert (BAND5 : PCONSTS_any F m5).
      { eapply pconsts_transport; [exact BAND3| exact MU35| exact WM35| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]. }
      assert (V5' : VAT psegs m5 (ac_sp F + P_V_OFF) c5) by (unfold P_V_OFF; exact V5).
      assert (MC5 : MINVC F d5 st2 m5 c5).
      { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d3 d5 st2 m3 m5 _ c3 c5 LA3 LBL3 errv3);
          try first [exact V3| exact REL3| exact WF3| exact CH3| exact SCR3| exact HP3| exact LR3| exact AEF3| exact SO3| exact PAY3| exact CFG3| exact IB13| exact IB23| exact IB33
                    | exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK| exact BAND5| exact MU35| exact WM35| exact MI5| exact ST5| exact V5'| exact REL5| exact WF5
                    | exact EAR5| exact EHV5| congruence].
        all: try (eapply arena_chain_blocks_of; exact CH3).
        all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
        all: unfold zlength in *; lia. }
      assert (SIm5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SIm3| exact MU35| exact WM35|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
      assert (SOm5 : rw_cells psegs m5 (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SOm3| exact MU35| exact WM35|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
      assert (N5 : rw_cells psegs m5 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact N3| exact MU35| exact WM35| cbn; lia]).
      assert (INB5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact DICTB3| exact MU35|]. unfold to_bytes. rewrite length_map. cbn. clear - Y1 Y4 CE ALO AL AH NR. unfold zlength in *. lia. }
      (* ---- the stream at m5: its block, apart from the image and from sc_in's / sc_out's blocks ---- *)
      pose proof MC5 as (LA5 & LBL5 & errv5 & V5'' & REL5' & WF5' & BAND5' & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5' & AUX5).
      assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite E5H, E4H; exact NTH3).
      assert (PWSL5 : nthN slot (pws c5) 0 = pv) by (rewrite PWS5; exact PWSL3).
      destruct (LR_ZSTRM m5 d5 (pws c5) LA5 LBL5 slot (ZO_inf z ist) LR5 SLT ltac:(rewrite NTH5; reflexivity) eq_refl) as (sp_ & sA & st_ & INs & SA1 & SA2).
      rewrite PWSL5 in SA1, SA2.
      assert (INsLA : In (sp_, sA, st_) LA5) by exact (P_fr_lib.in_lib_arena _ _ INs).
      assert (INsL : In (sp_, sA, st_) (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; exact INsLA).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 INsL) as (S1 & S2 & S3 & S4 & S5). cbn in S1, S2, S3, S4, S5.
      (* sc_in's and sc_out's blocks at m5 (scratch_ok): the same addresses as at m2 *)
      pose proof SCR5 as (T15 & T25 & T35 & T45 & LA05 & p15 & p25 & p35 & p45 & A15 & A25 & A35 & A45 & j15 & j25 & j35 & ELA5 & SCC5 & J15 & J25 & J35).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC5) as [SCI5 SCr5]. cbn [cells_size csize Nat.add] in SCr5. change (Z.of_nat 8) with 8 in SCr5.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCr5) as [SCO5 _]. clear SCr5.
      assert (IN15 : In (p15, A15, 8208) (ac_lb F ++ LA5 ++ LBL5))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA5; apply in_or_app; right; right; right; right; left; reflexivity).
      assert (IN25 : In (p25, A25, 16400) (ac_lb F ++ LA5 ++ LBL5))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA5; apply in_or_app; right; right; right; left; reflexivity).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 IN15) as (I1 & I2 & I3 & I4 & I5). cbn in I1, I2, I3, I4, I5.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 IN25) as (O1 & O2 & O3 & O4 & O5). cbn in O1, O2, O3, O4, O5.
      assert (A1E : A15 = A1).
      { pose proof (P_infO_lib.rw_cells_C8_eqO _ _ _ _ SIm5 SCI5) as EA. apply (f_equal bv_unsigned) in EA.
        rewrite !unsigned_lit in EA by (clear - Y1 Y4 I1 I4 AH; lia). clear - EA. lia. }
      assert (A2E : A25 = A2).
      { pose proof (P_infO_lib.rw_cells_C8_eqO _ _ _ _ SOm5 SCO5) as EA. apply (f_equal bv_unsigned) in EA.
        rewrite !unsigned_lit in EA by (clear - X1 X4 O1 O4 AH; lia). clear - EA. lia. }
      subst A15 A25. clear SCI5 SCO5.
      (* the stream's block is a lib_arena block: apart from sc_in's and sc_out's *)
      pose proof INs as INs'. rewrite ELA5, lib_arena_split in INs'.
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND5.
      assert (E5L : ac_lb F ++ LA5 ++ LBL5
                    = (ac_lb F ++ LA05 ++ [(p45, A45, 32784)]) ++ ([(p35, A35, 32784); (p25, A2, 16400); (p15, A1, 8208)] ++ LBL5))
        by (rewrite ELA5; rewrite <- !app_assoc; reflexivity).
      assert (NDs1 : blk_id (sp_, sA, st_) <> blk_id (p15, A1, 8208)).
      { rewrite E5L in ND5. eapply nodup_app_disj; [exact ND5| apply in_or_app; right; exact INs'| apply in_or_app; left; right; right; left; reflexivity]. }
      assert (NDs2 : blk_id (sp_, sA, st_) <> blk_id (p25, A2, 16400)).
      { rewrite E5L in ND5. eapply nodup_app_disj; [exact ND5| apply in_or_app; right; exact INs'| apply in_or_app; left; right; left; reflexivity]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP5 INsL IN15 NDs1) as SAP1. cbn in SAP1.
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP5 INsL IN25 NDs2) as SAP2. cbn in SAP2.
      (* ---- the stream's four cursor cells at m5 ---- *)
      destruct (LibRepCur_inf4_cells_r2 F d5 st2 m5 c5 slot z ist AOK MC5 SLT ltac:(rewrite NTH5; reflexivity)) as (PV0' & PVA & ni & ai & no & ao & CUR5).
      rewrite PWSL5 in PV0', PVA, CUR5. destruct CUR5 as (CNI & CAI & CNO & CAO). rewrite Z.add_0_r in CNI.
      (* ==== +0x2198: the four cursors ; flushes[b mod 5] ; inflate(s, flush) (still inside oip_s2's evt) ==== *)
      eapply (oip_s3 _ (ac_sp F) pv (A1 + 16) (A2 + 16) nst (Z.of_N ocN) (b mod 5) ni ai no ao m5 FR2 fc2);
        [ lia | clear - SA1 SA2 S1 S2 S3 S4 S5 AL AH; lia | clear - SA1 SA2 S4 AH; lia | clear - Y1 Y4 AH; lia | clear - X1 X4 AH; lia
        | lia | lia | apply Z.mod_pos_bound; lia | exact MEMI5 | exact SOm5 | exact CNI | exact CAI | exact CNO | exact CAO | ].
      intros m6 y12 MU56 WM56 MI6 NI6 AI6 NO6 AO6. apply evt_done.
      assert (CIV : cur_ivlsR pv = [(pv, pv + 12); (pv + 24, pv + 36)]).
      { assert (E1 : pv + 8 + 4 = pv + 12) by lia. assert (E2 : pv + 32 + 4 = pv + 36) by lia.
        unfold cur_ivlsR. rewrite Z.add_0_r, E1, E2. reflexivity. }
      assert (MC6 : MINVC F d5 st2 m6 c5).
      { eapply (LibRepCur_inf4_frame_r2 F d5 st2 m5 m6 c5 slot z ist (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 nst) (Z_to_bv 64 (A2 + 16))
                  (Z_to_bv 64 (Z.of_N ocN)) AOK MC5 SLT);
          [rewrite NTH5; reflexivity| rewrite PWSL5, CIV; exact MU56| exact WM56| exact MI6|].
        rewrite PWSL5. unfold zs_curwR. rewrite Z.add_0_r. split; [exact NI6|]. split; [exact AI6|]. split; [exact NO6| exact AO6]. }
      assert (PR56 : presP F (fun _ => False) m5 m6).
      { eapply (presP_heapW F st2 (LA5 ++ LBL5) m5 m6 _ (sp_, sA, st_) [(pv, pv + 12); (pv + 24, pv + 36)]);
          [exact HP5| exact AOK| apply in_or_app; left; exact INsLA| | exact MU56| exact WM56].
        apply Forall_cons; [cbn; lia| apply Forall_cons; [cbn; lia| apply Forall_nil]]. }
      assert (SIm6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SIm5| exact MU56| exact WM56|]. unfold PDSL_STATICS. cbn. clear - SA1 SA2 S1 S4 S5 AL AH. lia. }
      assert (SOm6 : rw_cells psegs m6 (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SOm5| exact MU56| exact WM56|]. unfold PDSL_STATICS. cbn. clear - SA1 SA2 S1 S4 S5 AL AH. lia. }
      assert (N6 : rw_cells psegs m6 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
      { eapply rw_cells_transport; [exact N5| exact MU56| exact WM56|]. cbn. clear - SA1 SA2 S1 S4 S5 CE ALO AL AH. lia. }
      assert (INB6 : bytes_at psegs m6 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact INB5| exact MU56|]. unfold to_bytes. rewrite length_map. cbn.
        clear - SAP1 SA1 SA2 NR. unfold zlength in *. lia. }
      (* ==== the model: hd <- hd_get (is_head ist) ; the hooked inflate (the shared call site inflate_siteP_r2) ==== *)
      apply implMD_hd_get20. cbv beta.
      pose proof (ip_flush_range b) as FLR. rewrite (ip_flush_model b BR) in FLR |- *.
      eapply implMD_bind.
      { pose proof (inflate_siteP_r2 F d5 st2 m6 c5 slot hnv z ist (A1 + 16) (A2 + 16) (Z.of_N ocN)
                      (ZArmsGen.inf_flushes (Z.to_N b mod 5)) inb) as ZI.
        rewrite PWSL5 in ZI.
        eapply ZI; clear ZI;
          [ exact AOK | exact MC6 | exact DI5 | exact SLT | exact NTH5 | exact SIm6 | exact INB6 | exact IBY
          | change (zlength inb) with nst; clear - NR; lia
          | replace (PDSL_STATICS + 16) with (PDSL_STATICS + 8 + 8) by lia; exact SOm6 | clear - X1 X4 AH; lia | clear - OCR; lia
          | rewrite Z.add_0_r; exact NI6 | exact AI6 | exact NO6 | exact AO6
          | unfold Z_NO_FLUSH, Z_TREES; clear - FLR; lia
          | unfold ZIF_TICKS_r2; rewrite E5N, E4N, J3N; pose proof (mf_alloc_n _ _ _ MF2) as ALC; clear - ALC RM2; lia
          | unfold P_IP_RET_INF; vm_compute; reflexivity
          | exact FRM2 ]. }
      cbv beta. intros [[ist' zr] hd'] d' st' ms7 PO7. cbv beta iota in PO7.
      destruct PO7 as (u0 & u1 & u2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & u3 & u4 & u5 & u6 & FR7 & fc7 & m7 & nb & junk7 & -> & FRM7 & RCR
                       & ED' & AN7 & NBI & NBD & MC7 & PR67 & SOC7 &
                       CONS & OUTL & OUTB & NI7 & AI7 & NO7 & AO7 & OUTC).
      rewrite (ret_pc_even P_IP_RET_INF) by (unfold P_IP_RET_INF; cbn; lia).
      unfold wz in *.
      cbv beta iota zeta.
      (* ==== the model: hd_put_sync, then the slot re-filed (hstore) ==== *)
      apply implMD_hd_put_sync20.
      remember (d_alloc_n d') as n7 eqn:EN7 in AN7, ED'. subst d'.
      unfold ZIF_TICKS_r2 in AN7. cbv zeta in MC7.
      set (d7h := sd_alloc_n (sd_blocks d5 (nb ++ d_blocks d5)) n7) in *.
      set (d7s := hd_put_sync_d_r2 (is_head ist) hd' d7h) in *.
      pose proof (mf_alloc_n _ _ _ MF2) as AL2.
      assert (DI7h : dinv d7h).
      { subst d7h. apply dinv_hookS; [exact DI5| | rewrite E5N, E4N, J3N in AN7 |- *; clear - AN7 AL2 RM2; lia].
        eapply ids_ok_grant20;
          [exact (di_ids _ DI5)| clear - AN7; lia
          | intros bb Hbb; pose proof (NBI bb Hbb) as NB1; cbn [d_alloc_n sd_alloc_n sd_blocks] in NB1; clear - NB1; lia| exact NBD]. }
      assert (MF57h : mf 2 d5 d7h) by (subst d7h; apply mf_hookS; [lia| exact PC5| lia]).
      assert (DI7s : dinv d7s) by (subst d7s; unfold hd_put_sync_d_r2; destruct (is_head ist =? 0); [exact DI7h| apply dinv_sd_t20; exact DI7h]).
      assert (MF57s : mf 2 d5 d7s).
      { subst d7s. unfold hd_put_sync_d_r2. destruct (is_head ist =? 0); [exact MF57h|].
        eapply mf_mono; [eapply mf_trans; [exact MF57h| eapply mf_sd_t20; exact MF57h| lia| lia]| lia]. }
      unfold ZArmsGen.hstore. apply implMD_modify_bind. cbv beta.
      set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
      set (d7 := sd_h d7s (set_nthN slot (d_h d7s) e1)) in *.
      assert (DI7 : dinv d7) by (subst d7 e1; apply hstore_dinv; [exact DI7s| reflexivity| unfold K_INF; lia| exact HNR]).
      assert (MF03 : mf 1 d d3) by (eapply mf_mono; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| lia]).
      assert (MF05 : mf 1 d d5) by (eapply mf_mono; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]| lia]).
      assert (MF07s : mf 3 d d7s) by (eapply mf_mono; [eapply mf_trans; [exact MF05| exact MF57s| lia| lia]| lia]).
      assert (MF07 : mf 3 d d7) by (eapply mf_mono; [eapply mf_trans; [exact MF07s| subst d7; eapply hstore_mf0; exact MF07s| lia| lia]| lia]).
      assert (PC7 : d_pc d7 <= d_fe d7)
        by (pose proof (mf_pc _ _ _ MF07) as Q1; pose proof (mf_fe _ _ _ MF07) as Q2; clear - Q1 Q2 RM1; lia).
      (* ==== +0x21c8: s1 := rc ; produced ; the push line's arguments ; dsl_note(V, fmt, wb, flush, in, cap, rc, left) ==== *)
      assert (N7 : rw_cells psegs m7 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m6 m7); [exact N6| exact PR67| clear; lia| cbn; clear - AAB AB47; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
      set (oc := Z.of_N ocN) in *.
      set (outl := zlength (zr_output zr)) in *.
      set (flv := ZArmsGen.inf_flushes (Z.to_N b mod 5)) in *.
      assert (OLR : 0 <= outl <= oc) by (subst outl; pose proof (zlength_nonneg' (zr_output zr)); lia).
      apply implM_prefix'.
      eapply (oip_s4 _ (ac_sp F) pv hnv nst oc (nst - zr_consumed zr) (oc - outl) flv (Z_to_bv 64 (zr_rc zr)) m7 FR7 fc7);
        [ clear - CE ALO AL AH; lia | clear - AAB AB47; lia | clear - PV0'; lia | clear - PVA AH; lia | clear - OLR; lia
        | clear - OCR; lia | clear - CONS NR; lia | clear - NR; lia
        | clear - FLR; lia | exact N7 | exact AI7 | exact AO7 | ].
      apply evt_done.
      set (left := nst - zr_consumed zr) in *.
      replace (oc - (oc - outl)) with outl by lia.
      assert (OB7 : d_out_bytes d7 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF07) as OBX; clear - OBX RM3; lia).
      assert (WBR : -64 <= DslZlib.WB_OF hnv < 192).
      { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)). lia. }
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st' m7 c5 ZF_inf_push_wb _
                  [PA_i (DslZlib.WB_OF hnv); PA_i flv; PA_lu nst; PA_lu oc; PA_i (zr_rc zr); PA_lu left] P_IP_FMT [] []);
          [ exact AOK | exact MC7 | apply P_infO_lib.rw_cells_nil17; clear - CE ALO AL AH AAB AB47; lia | cbn; clear; lia | exact A16
          | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
          | cbn [u64s map app]; apply bytes_at_nil; clear - CE ALO AL AH AAB AB47; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]
          | unfold nl; apply zline_inf_push; clear - WBR FLR NR OCR RCR CONS; lia
          | vm_compute; reflexivity
          | exact (ipush_line_len (DslZlib.WB_OF hnv) flv nst oc (zr_rc zr) left)
          | exact (ipush_line_bytes (DslZlib.WB_OF hnv) flv nst oc (zr_rc zr) left)
          | unfold zlength; cbn [length Z.of_nat]; clear; lia
          | clear - OB7; lia
          | exact FRM7 ].
        split; [split; [clear - WBR; lia| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32_sO]|].
        split; [split; [clear - FLR; lia| rewrite unsigned_lit by (clear - FLR; lia); reflexivity]|].
        split; [split; [clear - NR; lia| rewrite unsigned_lit by (clear - NR; lia); reflexivity]|].
        split; [split; [clear - OCR; lia| rewrite unsigned_lit by (clear - OCR; lia); reflexivity]|].
        split; [split; [clear - RCR; lia| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32_sO]|].
        split; [split; [clear - CONS NR; lia| rewrite unsigned_lit by (clear - CONS NR; lia); reflexivity]| exact I]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR78 & MU78 & WM78).
      cbn [snd] in Ed8. cbn [snd] in MC8.
      rewrite (ret_pc_even P_IP_RET_NOTE) by (unfold P_IP_RET_NOTE; cbn; lia).
      unfold wz in *.
      pose proof (ipush_line_len (DslZlib.WB_OF hnv) flv nst oc (zr_rc zr) left) as LL1.
      assert (DI8 : dinv d8) by (rewrite Ed8; apply vnote_d_dinv; [exact (proj2 LL1)| clear - OB7; lia| exact DI7]).
      assert (MF08 : mf (3 + 1) d d8) by (rewrite Ed8; eapply mf_trans; [exact MF07| apply vnote_d_mf; [exact (proj2 LL1)| exact PC7]| lia| lia]).
      assert (OB8 : d_out_bytes d8 + 239 < 2^63).
      { rewrite Ed8, vnote_d_ob.
        match goal with |- context [zlength ?L] => assert (LLm : zlength L <= 239) by exact (proj2 LL1) end.
        clear - OB7 LLm; lia. }
      assert (PC8 : d_pc d8 <= d_fe d8) by (pose proof (mf_pc _ _ _ MF08) as Q1; pose proof (mf_fe _ _ _ MF08) as Q2; clear - Q1 Q2 RM1; lia).
      (* the output bytes in sc_out at m8 (the note wrote below SPF, V's output cells and the stdout FILE / buffer) *)
      assert (OUT8 : bytes_at psegs m8 (A2 + 16) (to_bytes (zr_output zr))).
      { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) OUTC) as [OC7 _].
        pose proof (rw_cells_CB_bytes20 _ _ _ _ OC7) as OB7'.
        eapply bytes_at_transport; [exact OB7'| exact MU78|].
        unfold noteW_G_r2. unfold to_bytes. rewrite length_map. cbn.
        clear - X1 X2 X3 X4 X5 AH OLR OCR CE ALO AL AAB AB47. unfold zlength, P_V_OFF in *. lia. }
      (* ==== +0x2208: report(V, "inf_push", rc, sc_out, produced) ==== *)
      assert (SOm8 : rw_cells psegs m8 (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))]).
      { (* inflate_siteP_r2 rev 2 (3ab062ff)'s SOC7 conjunct, carried over the push note's munch *)
        replace (PDSL_STATICS + 8 + 8) with (PDSL_STATICS + 16) by lia.
        eapply rw_cells_transport; [exact SOC7| exact MU78| exact WM78|]. unfold noteW_G_r2, PDSL_STATICS, P_V_OFF. cbn.
        clear - CE ALO AL AH AAB AB47. lia. }
      assert (NTH7 : nthN slot (d_h d7) h_empty = e1).
      { subst d7. cbn [d_h sd_h]. apply nthN_set_nthN_eq. rewrite (vw_h_len _ (di_wf _ DI7s)). lia. }
      assert (NTH8 : nthN slot (d_h d8) h_empty = e1) by (rewrite Ed8, vnote_d_h; exact NTH7).
      match type of MC8 with MemInvPc _ _ _ _ _ _ ?cc => set (c8 := cc) in * end.
      assert (PWSL8 : nthN slot (pws c8) 0 = pv) by (exact PWSL5).
      assert (PR35 : presP F (winVP F) m3 m5).
      { eapply (presP_munch_in F _ (LA3 ++ LBL3) m3 m5 _ (winVP F)); [exact HP3| exact AOK| exact MU35| exact WM35|].
        apply Forall_cons; [cbn [fst snd]; split; [clear; lia| intros a Ha; unfold winVP, P_V_OFF; clear - Ha; lia]| apply Forall_nil]. }
      assert (PR2_8 : presP F (winVP F) m2 m8).
      { eapply P_fr_lib.presP_trans; [exact PR23|]. eapply P_fr_lib.presP_trans; [exact PR35|].
        eapply P_fr_lib.presP_trans; [eapply presP_weakenO; [| exact PR56]; intros a []|].
        eapply P_fr_lib.presP_trans; [exact PR67| exact PR78]. }
      assert (OLZ : 0 <= zlength (zr_output zr) <= 16384) by (change (zlength (zr_output zr)) with outl; clear - OLR OCR; lia).
      (* ==== +0x2208 .. +0x3acc: the report, the counters line, note_msg, then ip_tail_msg (ip_mid_note) ==== *)
      exact (ip_mid_note F d d8 st8 m m2 m8 c8 (zr_output zr) (zr_rc zr) (zr_strm zr) ist' slot hnv pv A2 scr
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR8 fc8 AOK NOK NLE NSK RM1 RM3 PR02 PSC2 SB02 PR2_8 MC8 FRM8 DI8 MF08 OB8 PC8
               SLT NTH8 PWSL8 PV0' PVA RCR SOm8 (conj X1 (conj X2 (conj X3 (conj X4 X5)))) OUT8 OUTB OLZ).
  Qed.
End Arm20Core.
