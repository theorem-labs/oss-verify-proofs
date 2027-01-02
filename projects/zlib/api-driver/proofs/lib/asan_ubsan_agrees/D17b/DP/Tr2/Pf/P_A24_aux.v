(*           (               ),             arm 24's own helper lemmas on r2 (api r2          PLAIN, lps         ), the
   image-free and frame-only parts of the 11-15 D17b/DP/Sp/P_ibackO_aux.v (l.51-206) and P_ibackO_cl.v (l.41-110), carried to
   the r2 frame (D17b/DP/Tr2/PSpFrame: V at SPF+520, the        band [SPF+280, +520), the locals [SPF+1168, +1224), saves at
   SPF+1224, frame 1328). Arm 24's r2 bands (from the walk, src/P_A24_walk.v): the z_stream at SPF+280 (112 bytes) and the
   ib_ctx at SPF+1168 (48 bytes) (11-15: SPF+296 and SPF+1184).
   RULING     restatements, same names, sources in the comments: udigits_aux_length .. hex16_length (11-15 P_fr_note.v
   l.82-99), presP_weakenO and rw_cells_presP_keepO (11-15 PA_hnO.v l.42, l.67). Switch to       's Tr2/Sp twins when built.
   r2 change in pconsts_W24: Tr2/PSpFrame.PCONSTS is two cell runs (band A at SPF+80, 184 bytes; the prime at SPF+272).
   The parts that need A_closeXP (      ) or ZiBackStmtDP (      ) and ArmKitP.mf (      L0) are in src/P_A24_cl.v.
   Every proof is closed with Qed; no assumed statements. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec SpinePure DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** renderer lengths (11-15 P_fr_note.v l.82-99,    )                  *)
(* ===================================================================== *)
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
Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length. reflexivity. Qed.

(* ===================================================================== *)
(** ** the three lines (11-15 P_ibackO_aux.v l.51-99)                     *)
(* ===================================================================== *)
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

(* ===================================================================== *)
(** ** the hooked D-state (11-15 P_ibackO_aux.v l.111-135)               *)
(* ===================================================================== *)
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

(* ===================================================================== *)
(** ** list and cell facts (11-15 P_ibackO_aux.v l.138-206)              *)
(* ===================================================================== *)
(** sc_win (the fourth block from the end) is in the library's arena part *)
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

(** a silent fragment's footprint, pointwise *)
Lemma munch_ptP : forall W m m' a, munch W m m' -> 0 <= a < 2^64 -> outside W a -> m' (wa a) = m (wa a).
Proof. intros W m m' a MU Ha Hout. apply MU. rewrite wa_unsigned by lia. exact Hout. Qed.

(** a footprint piece no client address meets drops out *)
Lemma rpres_dropP : forall LB SP (X D : Z -> Prop) m m',
  rpres LB SP (fun a => X a \/ D a) m m' -> (forall a, D a -> rclient_addr LB SP a -> X a) -> rpres LB SP X m m'.
Proof.
  intros LB SP X D m m' PR HD a Ha HC NX. apply PR; [exact Ha| exact HC|].
  intros [Xa|Da]; [exact (NX Xa)| exact (NX (HD a Da HC))].
Qed.

(** scratch_ok reads the table only through its four flags *)
Lemma scratch_ok_flagsP : forall m (d d' : DS) LA, scratch_ok m d LA ->
  zt_in_ok (d_t d') = zt_in_ok (d_t d) -> zt_out_ok (d_t d') = zt_out_ok (d_t d) ->
  zt_dict_ok (d_t d') = zt_dict_ok (d_t d) -> zt_win_ok (d_t d') = zt_win_ok (d_t d) -> scratch_ok m d' LA.
Proof.
  intros m d d' LA (T1 & T2 & T3 & T4 & R) F1 F2 F3 F4. unfold scratch_ok. rewrite F1, F2, F3, F4. tauto.
Qed.

(* ===================================================================== *)
(** ** arm 24's bands and window on r2 (11-15 P_ibackO_cl.v l.41-110)     *)
(* ===================================================================== *)
(** the two bands of target_run's frame arm 24's library calls write: the z_stream and the ib_ctx (r2 offsets) *)
Definition ibS (F : actxP) (a : Z) : Prop := (ac_sp F + 280 <= a < ac_sp F + 392) \/ (ac_sp F + 1168 <= a < ac_sp F + 1216).
(** what the arm writes above SPF: V and the two bands *)
Definition W24 (F : actxP) (a : Z) : Prop := winVP F a \/ ibS F a.

(** three adjacent chunks as one junk band *)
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

  (** a [presP] window may grow (11-15 PA_hnO.v l.42,    ) *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
  Qed.

  (** cells at/above SPF outside the window ride across a [presP] (11-15 PA_hnO.v l.67,    ) *)
  Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
  Qed.

  Lemma W24_arm : forall F a, W24 F a -> winArmP F a.
  Proof. intros F a H. unfold W24, winVP, ibS, winArmP, P_V_OFF, P_HN_OFF, P_S_OFF, P_SAVES_OFF in *. right. right. lia. Qed.
  Lemma winVP_W24 : forall F a, winVP F a -> W24 F a.
  Proof. intros F a H. left. exact H. Qed.

  (** a silent fragment inside V or the two bands keeps what [presP F (W24 F)] protects *)
  Lemma presP_W24_munch : forall F st LA LBL m m' W,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_sp F + 520 <= fst iv /\ snd iv <= ac_sp F + 1168) \/ (ac_sp F + 280 <= fst iv /\ snd iv <= ac_sp F + 392)
                              \/ (ac_sp F + 1168 <= fst iv /\ snd iv <= ac_sp F + 1216)) W ->
    presP F (W24 F) m m'.
  Proof.
    intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + 520 <= x < ac_sp F + 1168) /\ ~ (ac_sp F + 280 <= x < ac_sp F + 392)
                                             /\ ~ (ac_sp F + 1168 <= x < ac_sp F + 1216))) -> outside W x).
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

  (** the constant band (band A and the prime cell on r2) rides across a [presP F (W24 F)] *)
  Lemma pconsts_W24 : forall F m m', pactx_ok F -> PCONSTS_any F m -> presP F (W24 F) m m' -> PCONSTS_any F m'.
  Proof.
    intros F m m' AOK (af & rp & PCA & PCB) PR. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
    exists af, rp. unfold PCONSTS. split.
    - eapply (rw_cells_presP_keepO F (W24 F) m m'); [exact PCA| exact PR| unfold P_BAND_OFF; lia| rewrite const_cells_size; unfold P_BAND_OFF; lia|].
      intros a Ha X. rewrite const_cells_size in Ha. unfold W24, winVP, ibS, P_V_OFF, P_BAND_OFF in X, Ha. lia.
    - eapply (rw_cells_presP_keepO F (W24 F) m m'); [exact PCB| exact PR| unfold P_PRIME_OFF; lia| cbn; unfold P_PRIME_OFF; lia|].
      intros a Ha X. cbn in Ha. unfold W24, winVP, ibS, P_V_OFF, P_PRIME_OFF in X, Ha. lia.
  Qed.

  (** pscratch after an arm-24 segment (11-15 P_ibackO.v l.408-419 and l.805-816, one lemma for both r2 uses): the
      scratch, hn, the line band's tail [SPF+392, +520) and the locals' tail [SPF+1216, +1224) ride across presP (W24 F);
      the z_stream band (112 bytes at SPF+280) and the ctx band (48 bytes at SPF+1168) are given at m' *)
  Lemma pscratch24 : forall F m m' (scr hn h2 l1 : list byte) (zs cs : list cell),
    pactx_ok F -> presP F (W24 F) m m' ->
    rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + 264) [CB 8 hn] ->
    rw_cells psegs m (ac_sp F + 392) [CB 128 h2] -> rw_cells psegs m (ac_sp F + 1216) [CB 8 l1] ->
    rw_cells psegs m' (ac_sp F + 280) zs -> cells_size zs = 112%nat ->
    rw_cells psegs m' (ac_sp F + 1168) cs -> cells_size cs = 48%nat ->
    pscratch F m'.
  Proof.
    intros F m m' scr hn h2 l1 zs cs AOK PR SB0 SBH H2m L1m ZS ZSZ CS CSZ.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (KEEP : forall A cs0, rw_cells psegs m A cs0 -> ac_sp F <= A -> A + Z.of_nat (cells_size cs0) <= ac_sp F + 1328 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs0) -> ~ W24 F a) -> rw_cells psegs m' A cs0).
    { intros A cs0 RW H1 H2 H3. eapply (rw_cells_presP_keepO F (W24 F) m m'); [exact RW| exact PR| exact H1| lia| exact H3]. }
    unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [| split; [| split]].
    - exists scr. apply KEEP; [exact SB0| lia| cbn; lia|]. intros a Ha X. unfold W24, winVP, ibS, P_V_OFF in X. cbn in Ha. lia.
    - exists hn. apply KEEP; [exact SBH| lia| cbn; lia|]. intros a Ha X. unfold W24, winVP, ibS, P_V_OFF in X. cbn in Ha. lia.
    - eapply (band_of2 m' (ac_sp F + 280) (ac_sp F + 392) zs [CB 128 h2] 240);
        [ exact ZS
        | apply KEEP; [exact H2m| lia| cbn; lia|]; intros a Ha X; unfold W24, winVP, ibS, P_V_OFF in X; cbn in Ha; lia
        | rewrite ZSZ; cbn; lia | rewrite cells_size_app, ZSZ; reflexivity ].
    - eapply (band_of2 m' (ac_sp F + 1168) (ac_sp F + 1216) cs [CB 8 l1] 56);
        [ exact CS
        | apply KEEP; [exact L1m| lia| cbn; lia|]; intros a Ha X; unfold W24, winVP, ibS, P_V_OFF in X; cbn in Ha; lia
        | rewrite CSZ; cbn; lia | rewrite cells_size_app, CSZ; reflexivity ].
  Qed.
End W24.

(** the     cells across an arm-24 frame munch and a library call that misses the image (11-15 P_ibackO.v l.617-630) *)
Lemma aef_cells_back24 : forall (d : DS) (m5 m6 m7 : mem) (SP : Z) (LB : list block) (SP' : Z) (X : Z -> Prop),
  aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d ->
  munch [(SP + 280, SP + 392); (SP + 1168, SP + 1216)] m5 m6 -> wmono psegs m5 m6 -> AddrP.img_hi <= SP ->
  rpres LB SP' X m6 m7 -> (forall a, AddrP.img_lo <= a < AddrP.img_hi -> ~ X a) ->
  aef_cells psegs PAEF_BLOCK PAEF_EXT m7 d.
Proof.
  intros d m5 m6 m7 SP LB SP' X AEF5 MU56 WM56 SPH PR67 NZIMG.
  destruct AEF5 as (AR & NC & EL & (rest & RL & EXT)). unfold aef_cells.
  assert (T : forall A cs, rw_cells psegs m5 A cs -> AddrP.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrP.img_hi ->
                (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
                (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
                rw_cells psegs m7 A cs).
  { intros A cs RW H1 H2 H3 H4 H5 H6. pose proof (rw_cells_transport psegs _ _ _ _ _ RW MU56 WM56 ltac:(cbn; clear - H1 H2 SPH; lia)) as RW6.
    eapply rpres_rw_cells; [exact PR67| exact RW6| right; left; repeat split; assumption|].
    intros a Ha. apply NZIMG. clear - Ha H1 H2; lia. }
  split; [apply T; [exact AR| ..]; unfold PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia|].
  split; [apply T; [exact NC| ..]; unfold PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia|].
  split; [apply T; [exact EL| ..]; unfold PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia|].
  exists rest. split; [exact RL|]. apply T; [exact EXT| ..].
  all: cbn [cells_size csize]; rewrite ?Nat.add_0_r; change (Z.of_nat 4096) with 4096.
  all: unfold PAEF_EXT, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
Qed.

(* ===================================================================== *)
(** ** lb_remove (11-15 A_shrinkP.v l.32-53,    ; its stdpp import, here at the end only) *)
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
