(*           (               ),             helpers of the r2 UBSan ARM 24 proof (api r2         , UBSAN pin            ,
   lps         ), over the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP} and the built / published DU Tr2/Sp library
   (P_aflag, PA_fr_lib, PA_lib, PA_model: u8_sim, flag_sim, dkeep, prstep, u8_pre_ofA, implMD_run_bind come from there).
   (1)            restatements, each under its 11-15 name, each a pure lemma with no built r2 UBSan twin yet (switch to the
       twin when it builds): implMD_bind_cps (11-15                           =                    ), flag1_zero
       (P_queryO_head.v:74), land1_01 (P_ibackO_head.v:80, ib_land1_01), (rw_cells_presP_keepO / presP_weakenO: DU Tr2/Sp/PA_hnO, built).
   (2) arm 24's own footprint lemmas,                                                   to the r2 UBSan frame: the z_stream
       at SPF + 264 (112 bytes, in the        band), the ib_ctx at SPF + 1152 (48 bytes, in the locals band), V at SPF + 504;
       presP_W24_munch also admits intervals of the stack below SPF (dsl_flag's and stage_bytes' frames: UBSan calls them).
   Every proof ends in Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD SpinePure DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag PA_fr_lib PA_lib PA_model PA_hnO.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** (1)     restatements                                              *)
(* ===================================================================== *)
Section MD.
  Context {rc : runConstT}.

  (** 11-15 P_arm_lib.v:76: a D-bind in continuation-passing form *)
  Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
  Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
End MD.

(** 11-15 P_queryO_head.v:74: the flag with an empty reservoir = bit 0 of the next byte *)
Lemma flag1_zero : forall v P, mv_nbits v = 0 ->
  flag_val v P = Z.land (u8_val v P) 1 /\ flag_vmc v P = set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7.
Proof.
  intros v P N0. rewrite (u8_val_obyte v P), (u8_pc_obyte v P).
  unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite N0. cbn [Z.eqb]. split; reflexivity.
Qed.

(** the flag's bit (11-15 P_ibackO_head.v:80, ib_land1_01) *)
Lemma land1_01 : forall b, 0 <= b -> Z.land b 1 = 0 \/ Z.land b 1 = 1.
Proof.
  intros b Hb.
  assert (E : Z.land b 1 = b mod 2) by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; reflexivity).
  rewrite E. pose proof (Z.mod_pos_bound b 2 ltac:(lia)) as R. lia.
Qed.


(* ===================================================================== *)
(** ** (2) arm 24's own footprint (11-15 P_ibackO_cl.v:41-110, r2 UBSan frame) *)
(* ===================================================================== *)
(** the two bands of target_run's frame arm 24's library calls write: the z_stream and the ib_ctx *)
Definition ibS (F : actxP) (a : Z) : Prop := (ac_sp F + 264 <= a < ac_sp F + 376) \/ (ac_sp F + 1152 <= a < ac_sp F + 1200).
(** what the arm writes above SPF: V and the two bands *)
Definition W24 (F : actxP) (a : Z) : Prop := winVP F a \/ ibS F a.

(** three adjacent chunks as one junk band (P_ibackO_cl.v:50) *)
Lemma band_of3 : forall (m : mem) (A A2 A3 : Z) (c1 c2 c3 : list cell) (n : nat),
  rw_cells psegs m A c1 -> rw_cells psegs m A2 c2 -> rw_cells psegs m A3 c3 ->
  A2 = A + Z.of_nat (cells_size c1) -> A3 = A2 + Z.of_nat (cells_size c2) -> n = cells_size (c1 ++ c2 ++ c3) ->
  exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m A A2 A3 c1 c2 c3 n H1 H2 H3 -> -> ->.
  assert (X : rw_cells psegs m A ([] ++ (c1 ++ c2 ++ c3) ++ [])).
  { cbn [app]. rewrite app_nil_r. apply (proj2 (rw_cells_app psegs m A c1 (c2 ++ c3))). split; [exact H1|].
    apply (proj2 (rw_cells_app psegs m _ c2 c3)). split; [exact H2| exact H3]. }
  pose proof (rw_cells_merge psegs m A [] (c1 ++ c2 ++ c3) [] X) as Y. cbn [app] in Y. eexists. exact Y.
Qed.
Lemma band_of2 : forall (m : mem) (A A2 : Z) (c1 c2 : list cell) (n : nat),
  rw_cells psegs m A c1 -> rw_cells psegs m A2 c2 ->
  A2 = A + Z.of_nat (cells_size c1) -> n = cells_size (c1 ++ c2) ->
  exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m A A2 c1 c2 n H1 H2 -> ->.
  assert (X : rw_cells psegs m A ([] ++ (c1 ++ c2) ++ [])).
  { cbn [app]. rewrite app_nil_r. apply (proj2 (rw_cells_app psegs m A c1 c2)). split; [exact H1| exact H2]. }
  pose proof (rw_cells_merge psegs m A [] (c1 ++ c2) [] X) as Y. cbn [app] in Y. eexists. exact Y.
Qed.

Section W24.
  Context {rc : runConstT}.

  Lemma W24_arm : forall F a, W24 F a -> winArmP F a.
  Proof. intros F a H. unfold W24, winVP, ibS, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. right. right. right. lia. Qed.
  Lemma winVP_W24 : forall F a, winVP F a -> W24 F a.
  Proof. intros F a H. left. exact H. Qed.

  (** a fragment writing inside V, the two bands, or the stack below SPF keeps what [presP F (W24 F)] protects
      (P_ibackO_cl.v:81, with the stack disjunct for the UBSan callees' frames) *)
  Lemma presP_W24_munch : forall F st LA LBL m m' W,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_sp F + 504 <= fst iv /\ snd iv <= ac_sp F + 1152) \/ (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 376)
                              \/ (ac_sp F + 1152 <= fst iv /\ snd iv <= ac_sp F + 1200) \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F)) W ->
    presP F (W24 F) m m'.
  Proof.
    intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + 504 <= x < ac_sp F + 1152) /\ ~ (ac_sp F + 264 <= x < ac_sp F + 376)
                                             /\ ~ (ac_sp F + 1152 <= x < ac_sp F + 1200))) -> outside W x).
    { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. lia. }
    unfold pclient, W24, winVP, ibS, plib_w, GLOBALS_TOP, P_V_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT. lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT. lia.
    - unfold ralloc_static in NU. apply OUT. lia.
  Qed.

  (** band B's word 9 (SPF + 152 + 72 = SPF + 224) is the FNV basis: the word arm 24's exits reload s3 from *)
  Lemma pconsts_basis : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)].
  Proof.
    intros F m (af & rp & _ & _ & HB). unfold const_cellsB, P_BANDB_OFF in HB.
    apply (proj1 (rw_cells_app psegs m _ [C8 _; C8 _; C8 _; C8 _; C8 _; C8 _; C8 _; C8 _; C8 _] _)) in HB. destruct HB as [_ HB].
    apply (proj1 (rw_cells_app psegs m _ [C8 _] _)) in HB. destruct HB as [HB _].
    cbn [cells_size csize Nat.add Z.of_nat] in HB. replace (ac_sp F + 224) with (ac_sp F + 152 + 72) by lia. exact HB.
  Qed.

  (** the three constant bands ride across a [presP F (W24 F)] (P_ibackO_cl.v:104; UBSan bands C, A, B) *)
  Lemma pconsts_W24 : forall F m m', pactx_ok F -> PCONSTS_any F m -> presP F (W24 F) m m' -> PCONSTS_any F m'.
  Proof.
    intros F m m' AOK (af & rp & PC1 & PC2 & PC3) PR. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
    exists af, rp. unfold PCONSTS. split; [| split].
    - eapply (rw_cells_presP_keepO F (W24 F) m m'); [exact PC1| exact PR| unfold P_BANDC_OFF; lia| cbn; unfold P_BANDC_OFF; lia|].
      intros a Ha X. cbn in Ha. unfold W24, winVP, ibS, P_V_OFF, P_BANDC_OFF in *. lia.
    - eapply (rw_cells_presP_keepO F (W24 F) m m'); [exact PC2| exact PR| unfold P_BAND_OFF; lia| cbn; unfold P_BAND_OFF; lia|].
      intros a Ha X. cbn in Ha. unfold W24, winVP, ibS, P_V_OFF, P_BAND_OFF in *. lia.
    - eapply (rw_cells_presP_keepO F (W24 F) m m'); [exact PC3| exact PR| unfold P_BANDB_OFF; lia| rewrite const_cellsB_size; unfold P_BANDB_OFF; lia|].
      intros a Ha X. rewrite const_cellsB_size in Ha. unfold W24, winVP, ibS, P_V_OFF, P_BANDB_OFF in *. lia.
  Qed.
End W24.

(* ===================================================================== *)
(** ** (3) arm 24's own helpers, ported from          's                 l.58-184 (= 11-15 P_ibackO_aux.v l.51-206 and
       P_fr_note.v l.94-99,    ); udecZ_length / sdecZ_length are DU PA_model's *)
(* ===================================================================== *)
Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length. reflexivity. Qed.

(** the three lines (11-15 P_ibackO_aux.v l.51-99) *)
Definition ib_init_line (wb rc : Z) : list Z := s"inf_back init wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ nl.
Definition ib_wb_line (wb inn pre rc rce : Z) : list Z :=
  s"inf_back wb=" ++ sdecZ wb ++ s" in=" ++ udecZ inn ++ s" pre=" ++ sdecZ pre ++ s" rc=" ++ sdecZ rc ++ s" end=" ++ sdecZ rce ++ nl.
Definition ib_outn_line (outn calls stopped h : Z) : list Z :=
  s"  outn=" ++ udecZ outn ++ s" calls=" ++ udecZ calls ++ s" stopped=" ++ sdecZ stopped ++ s" h=" ++ hex16 h ++ nl.

Lemma ib_init_line_len : forall wb rc, 1 <= zlength (ib_init_line wb rc) <= 239.
Proof.
  intros wb rc. unfold ib_init_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (sdecZ_length rc) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_init_line_bytes : forall wb rc, Forall (fun ch => 0 <= ch < 256) (ib_init_line wb rc).
Proof.
  intros wb rc. unfold ib_init_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma ib_wb_line_len : forall wb inn pre rc rce, 1 <= zlength (ib_wb_line wb inn pre rc rce) <= 239.
Proof.
  intros wb inn pre rc rce. unfold ib_wb_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (udecZ_length inn) as L2. pose proof (sdecZ_length pre) as L3.
  pose proof (sdecZ_length rc) as L4. pose proof (sdecZ_length rce) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ inn). generalize dependent (sdecZ pre).
  generalize dependent (sdecZ rc). generalize dependent (sdecZ rce). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_wb_line_bytes : forall wb inn pre rc rce, Forall (fun ch => 0 <= ch < 256) (ib_wb_line wb inn pre rc rce).
Proof.
  intros. unfold ib_wb_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma ib_outn_line_len : forall outn calls stopped h, 1 <= zlength (ib_outn_line outn calls stopped h) <= 239.
Proof.
  intros outn calls stopped h. unfold ib_outn_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length outn) as L1. pose proof (udecZ_length calls) as L2. pose proof (sdecZ_length stopped) as L3.
  pose proof (hex16_length h) as L4. cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ outn). generalize dependent (udecZ calls). generalize dependent (sdecZ stopped).
  generalize dependent (hex16 h). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_outn_line_bytes : forall outn calls stopped h, Forall (fun ch => 0 <= ch < 256) (ib_outn_line outn calls stopped h).
Proof.
  intros. unfold ib_outn_line, nl.
  repeat first [apply bytes_ok_hex16| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

Lemma mod64_mod32_24P : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** a note's argument slots: PA_i from its range, PA_lu from its range *)
Ltac li24P H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_24P].
Ltac lu24P H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].

(** the hooked D-state (11-15 P_ibackO_aux.v l.111-135) *)
Lemma dinv_hook24P : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
Lemma dinv_t24P : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof.
  intros d t [W L A H0 HB HI]. constructor; cbn; try assumption.
  destruct W; constructor; cbn; assumption.
Qed.
Lemma dinv_hookw24P : forall (d : DS) t bl n, dinv d -> ids_ok (d_blocks d) n -> d_alloc_n d <= n < 2^31 ->
  dinv (sd_blocks (sd_t (sd_alloc_n (sd_blocks d bl) n) t) (d_blocks d)).
Proof.
  intros d t bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.

(** list and cell facts (11-15 P_ibackO_aux.v l.138-206) *)
Lemma lib_arena_winP : forall (LA0 : list block) b4 b3 b2 b1, In b4 (lib_arena (LA0 ++ [b4; b3; b2; b1])).
Proof.
  intros. unfold lib_arena. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia. rewrite firstn_app_2.
  apply in_or_app. right. cbn. left. reflexivity.
Qed.
Lemma rw_cells_4C8P : forall m A w1 w2 w3 w4, rw_cells psegs m A [C8 w1; C8 w2; C8 w3; C8 w4] ->
  rw_cells psegs m A [C8 w1] /\ rw_cells psegs m (A + 24) [C8 w4].
Proof.
  intros m A w1 w2 w3 w4 H. pose proof (proj1 (rw_cells_app psegs m A [C8 w1] [C8 w2; C8 w3; C8 w4]) H) as [H1 H2].
  split; [exact H1|]. pose proof (proj1 (rw_cells_app psegs m _ [C8 w2; C8 w3] [C8 w4]) H2) as [_ H3].
  cbn [cells_size csize Nat.add Z.of_nat] in H3. replace (A + 24) with (A + 8 + 16) by lia. exact H3.
Qed.
Lemma munch_ptP : forall W m m' a, munch W m m' -> 0 <= a < 2^64 -> outside W a -> m' (wa a) = m (wa a).
Proof. intros W m m' a MU Ha Hout. apply MU. rewrite wa_unsigned by lia. exact Hout. Qed.
Lemma rpres_dropP : forall LB SP (X D : Z -> Prop) m m',
  rpres LB SP (fun a => X a \/ D a) m m' -> (forall a, D a -> rclient_addr LB SP a -> X a) -> rpres LB SP X m m'.
Proof.
  intros LB SP X D m m' PR HD a Ha HC NX. apply PR; [exact Ha| exact HC|].
  intros [Xa|Da]; [exact (NX Xa)| exact (NX (HD a Da HC))].
Qed.
Lemma scratch_ok_flagsP : forall m (d d' : DS) LA, scratch_ok m d LA ->
  zt_in_ok (d_t d') = zt_in_ok (d_t d) -> zt_out_ok (d_t d') = zt_out_ok (d_t d) ->
  zt_dict_ok (d_t d') = zt_dict_ok (d_t d) -> zt_win_ok (d_t d') = zt_win_ok (d_t d) -> scratch_ok m d' LA.
Proof.
  intros m d d' LA (T1 & T2 & T3 & T4 & R) F1 F2 F3 F4. unfold scratch_ok. rewrite F1, F2, F3, F4. tauto.
Qed.

(* ===================================================================== *)
(** ** lb_remove (11-15 A_shrinkP.v l.32-53,    ; as          's P_A24_aux; its stdpp import, here at the end only) *)
(* ===================================================================== *)
From stdpp Require Import list.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require KEv.
Lemma bptr_eqb_trueS : forall p q : bptr, bptr_eqb p q = true -> p = q.
Proof.
  intros [c1 z1] [c2 z2] E. unfold bptr_eqb in E. cbn in E. apply andb_prop in E. destruct E as [E1 E2].
  apply KEv.aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
Qed.
Lemma bptr_eqb_reflS : forall p, bptr_eqb p p = true.
Proof. intros [[r o] z]. unfold bptr_eqb, Spec.Malloc.aptr_eqb. cbn. rewrite N.eqb_refl, !Z.eqb_refl. reflexivity. Qed.
Lemma lb_remove_hitS : forall b LB, lb_remove (blk_id b) (b :: LB) = lb_remove (blk_id b) LB.
Proof.
  intros b LB. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N]; [| reflexivity].
  exfalso. rewrite bptr_eqb_reflS in Y. exact Y.
Qed.
Lemma lb_remove_missS : forall b p LB, blk_id b <> p -> lb_remove p (b :: LB) = b :: lb_remove p LB.
Proof.
  intros b p LB NE. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N]; [reflexivity|].
  exfalso. apply N. destruct (bptr_eqb (blk_id b) p) eqn:E; [apply bptr_eqb_trueS in E; contradiction| exact I].
Qed.
Lemma lb_remove_notinS : forall p LB, ~ In p (map blk_id LB) -> lb_remove p LB = LB.
Proof.
  intros p LB. induction LB as [|b LB IH]; intros H; [reflexivity|].
  cbn [map In] in H. rewrite lb_remove_missS by (intros E; apply H; left; exact E). f_equal. apply IH. intros H'. apply H. right. exact H'.
Qed.
