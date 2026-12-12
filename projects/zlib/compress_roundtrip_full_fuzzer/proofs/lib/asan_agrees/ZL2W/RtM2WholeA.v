(** * ZL2W.RtM2WholeA — DRAFT (g-residue,           ;       's ASan composition): the whole-file pass on the
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* v6 (           , group A10b): ported to the v6 walks UA_rt_entry_plan          / UA_rt_entry_mem          over
   RtM3DefsA v6 (           's          + ri_preA's appended S1 slot fact): the 1568-byte frame, its 196 shadow
   bytes, the plan at FR + 1072, the v6 registers, dw / dwb / W8 storing s4 at S1 and FR at S1 + 40 (ws_local) *)
      round-trip ASan image (RtImageA), RtM3DefsA's [m2_whole_stmtA]: from LLVMFuzzerTestOneInput's mode dispatch in
      whole-file mode, RtMProg's [moneshot] under implM, to run_init's call ([ri_preA]).

    Both arms of the plan part reach the dispatch ([plan_postA]): the frame FR on the stack (FK = 0) or a handed-out
    fake frame (FK = FR).  The pass is cut at the walks of UA_rt_entry_plan (Dw / Dwb, from the dispatch) and
    UA_rt_entry_mem (W1-W8, between the callees).  The frame's shadow bytes the pass writes are the run's 40
    (Dwb / W8) and destLen's, dlen's and slen's, all inside the frame's shadow: LA6 keeps env and gives the frame
    step; on the fake arm LF2 (client memory up to FR + 1560) and LA5 keep them off the input.

    [m2_wholeA] proves RtM3DefsA's [m2_whole_stmtA] (d4) from its two branches: the large-input one ([m2wa_big]: Dwb
    straight to run_init's call) and the one-shot one ([m2wa_small]: Dw, then W1-W8 around compressBound, malloc,
    compress2, malloc, uncompress2, memcmp, free, free).  Section hypotheses: env_laws, client_laws, r5's M2 client
    lemmas (L_cmono, L_cown), LA1b, LA2, LA3, LA4, LA5, LA6, LF1-LF3, the six callee contracts (RtM2DefsA), and
    LA7 (RtM2ShA r7, [law_sha_own_apart]: the shadow byte of a client byte is no owned byte; the harness's
    frame-shadow writes in W2 / W4 / W8 must miss the blocks compress2 and uncompress2 read).
    r7: over RtM2DefsA r7 (compressBound's 2^30 bound, compress2's source clause and block post, uncompress2's four
    facts, threaded from the malloc and compress2 posts). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2KitA RtM2KitA2 RtM2KitA3 UA_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtKitA2 U_rt_entry_plan UA_run_end
  UA_rt_piece UA_rt_settings_decode UA_rt_entry_plan RtM2Defs RtM2MemDefs RtM2ShA RtM2DefsA
  RtM2MemDefsA RtM2FsA RtM3DefsA UA_rt_plan_chainA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.ZL2W.U_rt_plan_chain plain_halts.ZL2W.U_cells_conv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** 1. Cells *)

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_on := idtac.
Local Ltac sp_lib :=
  first [ zify_prune; (first [ zify_noeuclid; Z.euclidean_division_equations_cleanup; (xlia zchecker) | Zify.zify; (xlia zchecker) ]) | Zify.zify; (xlia zchecker) ].
Local Ltac Lia.lia ::=
  first [ solve [ sp_on; sp_c1; sp_lib ]
        | solve [ sp_on; sp_c2; sp_lib ]
        | sp_lib ].
Lemma wa_sh_split : forall (m : mem) A (l : list byte), (44 <= length l)%nat ->
  rw_cells psegs m A (map C1 l) ->
  rw_cells psegs m A (map C1 (firstn 4 l)) /\ rw_cells psegs m (A + 4) [CB 40 (firstn 40 (skipn 4 l))]
  /\ rw_cells psegs m (A + 44) (map C1 (skipn 44 l)).
Proof.
  intros m A l HL H.
  rewrite <- (firstn_skipn 4 l) in H. rewrite map_app in H. apply rwc_app in H. destruct H as [H1 H].
  rewrite lfa_c1_size, length_firstn in H. replace (Init.Nat.min 4 (length l)) with 4%nat in H by lia.
  rewrite <- (firstn_skipn 40 (skipn 4 l)) in H. rewrite map_app in H. apply rwc_app in H. destruct H as [H2 H3].
  rewrite lfa_c1_size, length_firstn, length_skipn in H3.
  replace (Init.Nat.min 40 (length l - 4)) with 40%nat in H3 by lia. rewrite skipn_skipn in H3.
  replace (40 + 4)%nat with 44%nat in H3 by lia.
  split; [exact H1|]. split.
  - apply lfa_c1_to_cb in H2. rewrite length_firstn, length_skipn in H2.
    replace (Init.Nat.min 40 (length l - 4)) with 40%nat in H2 by lia. eapply rwc_eq; [exact H2| reflexivity].
  - eapply rwc_eq; [exact H3| lia].
Qed.

Lemma wa_sh_join : forall (m : mem) A (l1 l2 l3 : list byte), length l1 = 4%nat -> length l2 = 40%nat ->
  rw_cells psegs m A (map C1 l1) -> rw_cells psegs m (A + 4) (map C1 l2) -> rw_cells psegs m (A + 44) (map C1 l3) ->
  rw_cells psegs m A (map C1 (l1 ++ l2 ++ l3)).
Proof.
  intros m A l1 l2 l3 L1 L2 H1 H2 H3. rewrite !map_app.
  eapply rwc_join; [exact H1| | rewrite lfa_c1_size, L1; reflexivity].
  eapply rwc_join; [exact H2| | rewrite lfa_c1_size, L2; reflexivity].
  eapply rwc_eq; [exact H3| lia].
Qed.

Lemma wa_sh_in_len : length m3a_sh_in = 196%nat. Proof. reflexivity. Qed.

(** ri_preA's shadow (d4): the first 195 bytes, and the last one apart *)
Lemma wa_run_split : forall (m : mem) A, rw_cells psegs m A m3a_sh_run ->
  rw_cells psegs m A (firstn 195 m3a_sh_run) /\ rw_cells psegs m (A + 195) (skipn 195 m3a_sh_run).
Proof.
  intros m A H. rewrite <- (firstn_skipn 195 m3a_sh_run) in H. apply rwc_app in H. destruct H as [H1 H2].
  split; [exact H1|]. eapply rwc_eq; [exact H2|].
  assert (E : Z.of_nat (cells_size (firstn 195 m3a_sh_run)) = 195) by (vm_compute; reflexivity). lia.
Qed.

(** the words at S1 + 56 the dispatch reads: the plan and frame pointers, the cursor *)
Lemma wa_top56 : forall (m : mem) S1 pad jA (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) jg sv,
  rw_cells psegs m S1 (m3a_top_end pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv) ->
  ro_cells psegs m (S1 + 56) [C8 l56; C8 l64; C8 l72; C8 l80].
Proof.
  intros m S1 pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv H. unfold m3a_top_end in H.
  change (CB 8 jA :: C8 l8 :: C8 l16 :: C8 l24 :: C8 l32 :: C8 l40 :: C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80
            :: CB (Z.to_nat pad) jg :: sv)
    with ([CB 8 jA; C8 l8; C8 l16; C8 l24; C8 l32; C8 l40; C8 l48] ++ [C8 l56; C8 l64; C8 l72; C8 l80]
            ++ (CB (Z.to_nat pad) jg :: sv)) in H.
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [[H _] _].
  eapply roc_eq; [exact H| cbn [cells_size csize]; lia].
Qed.

(** v6: the top's cells one by one: the slot at S1 (dw / dwb store s4 there), the locals at S1 + 32 / S1 + 40 (W2 /
    W4 read them, W8 / dwb store FR at S1 + 40), the rest; and back *)
Lemma wa_top_split : forall (m : mem) S1 pad jA (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) jg sv,
  rw_cells psegs m S1 (m3a_top_end pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv) ->
  rw_cells psegs m S1 [CB 8 jA] /\ rw_cells psegs m (S1 + 8) [C8 l8; C8 l16; C8 l24]
  /\ rw_cells psegs m (S1 + 32) [C8 l32] /\ rw_cells psegs m (S1 + 40) [C8 l40]
  /\ rw_cells psegs m (S1 + 48) (C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80 :: CB (Z.to_nat pad) jg :: sv).
Proof.
  intros m S1 pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv H. unfold m3a_top_end in H.
  change (CB 8 jA :: C8 l8 :: C8 l16 :: C8 l24 :: C8 l32 :: C8 l40 :: C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80
            :: CB (Z.to_nat pad) jg :: sv)
    with ([CB 8 jA] ++ [C8 l8; C8 l16; C8 l24] ++ [C8 l32] ++ [C8 l40]
            ++ (C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80 :: CB (Z.to_nat pad) jg :: sv)) in H.
  apply rwc_app in H. destruct H as [H0 H]. apply rwc_app in H. destruct H as [H8 H].
  apply rwc_app in H. destruct H as [H32 H]. apply rwc_app in H. destruct H as [H40 H].
  split; [exact H0|]. split; [eapply rwc_eq; [exact H8| cbn [cells_size csize]; lia]|].
  split; [eapply rwc_eq; [exact H32| cbn [cells_size csize]; lia]|].
  split; [eapply rwc_eq; [exact H40| cbn [cells_size csize]; lia]|].
  eapply rwc_eq; [exact H| cbn [cells_size csize]; lia].
Qed.

Lemma wa_top_join : forall (m : mem) S1 pad jA (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) jg sv,
  rw_cells psegs m S1 [CB 8 jA] -> rw_cells psegs m (S1 + 8) [C8 l8; C8 l16; C8 l24]
  -> rw_cells psegs m (S1 + 32) [C8 l32] -> rw_cells psegs m (S1 + 40) [C8 l40]
  -> rw_cells psegs m (S1 + 48) (C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80 :: CB (Z.to_nat pad) jg :: sv) ->
  rw_cells psegs m S1 (m3a_top_end pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv).
Proof.
  intros m S1 pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv H0 H8 H32 H40 H. unfold m3a_top_end.
  change (CB 8 jA :: C8 l8 :: C8 l16 :: C8 l24 :: C8 l32 :: C8 l40 :: C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80
            :: CB (Z.to_nat pad) jg :: sv)
    with ([CB 8 jA] ++ ([C8 l8; C8 l16; C8 l24] ++ ([C8 l32] ++ ([C8 l40]
            ++ (C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80 :: CB (Z.to_nat pad) jg :: sv))))).
  eapply rwc_join; [exact H0| | cbn [cells_size csize]; reflexivity].
  eapply rwc_join; [eapply rwc_eq; [exact H8| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_join; [eapply rwc_eq; [exact H32| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_join; [eapply rwc_eq; [exact H40| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_eq; [exact H| lia].
Qed.

(** v6: the dispatch's four words at S1 + 56, read from the top's tail at S1 + 48 *)
Lemma wa_t48_56 : forall (m : mem) S1 (l48 l56 l64 l72 l80 : word) pad jg sv,
  rw_cells psegs m (S1 + 48) (C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80 :: CB pad jg :: sv) ->
  ro_cells psegs m (S1 + 56) [C8 l56; C8 l64; C8 l72; C8 l80].
Proof.
  intros m S1 l48 l56 l64 l72 l80 pad jg sv H.
  change (C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80 :: CB pad jg :: sv)
    with ([C8 l48] ++ [C8 l56; C8 l64; C8 l72; C8 l80] ++ (CB pad jg :: sv)) in H.
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [[H _] _].
  eapply roc_eq; [exact H| cbn [cells_size csize]; lia].
Qed.

(** a C8 cell is the 8-byte block of its little-endian bytes *)
Lemma wa_c8_cb : forall (m : mem) A (w : word), rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (le8 w)].
Proof.
  intros m A w [[Hwf Hb] Hw]. split; [split|].
  - cbn -[le8]. split; [apply length_le8| exact I].
  - cbn -[le8] in Hb |- *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma wa_top_size : forall pad jA (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) jg sv, 0 <= pad ->
  Z.of_nat (cells_size (m3a_top_end pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv))
  = 88 + pad + Z.of_nat (cells_size sv).
Proof. intros. unfold m3a_top_end. cbn [cells_size csize]. lia. Qed.

(** the plan's cells across a write apart from them *)
Lemma wa_plan_xport : forall (m m' : mem) A B F pl, munch [(A, B)] m m' -> wmono psegs m m' ->
  (B <= F \/ F + 432 <= A) -> plan_cellsA m F pl -> plan_cellsA m' F pl.
Proof.
  intros m m' A B F pl MU WM HD (P1 & P2 & P3 & P4 & P5).
  split; [|split; [|split; [|split]]].
  - eapply rw_cells_transport; [exact P1| exact MU| exact WM|].
    cbn [U_rt_settings_decode.settings_cells cells_size csize]. cbn [disjoint_from]. split; [lia| exact I].
  - eapply rw_cells_transport; [exact P2| exact MU| exact WM|]. cbn [cells_size csize disjoint_from]. split; [lia| exact I].
  - eapply rw_cells_transport; [exact P3| exact MU| exact WM|]. cbn [cells_size csize disjoint_from]. split; [lia| exact I].
  - intros k Hk. eapply rw_cells_transport; [exact (P4 k Hk)| exact MU| exact WM|].
    unfold U_rt_plan_chain.step_cells. cbn [cells_size csize disjoint_from]. split; [lia| exact I].
  - intros k Hk. eapply rw_cells_transport; [exact (P5 k Hk)| exact MU| exact WM|].
    unfold U_rt_plan_chain.step_cells. cbn [cells_size csize disjoint_from]. split; [lia| exact I].
Qed.

(** an 8-aligned frame's granules: a byte outside the frame has its shadow outside the frame's shadow *)
Lemma wa_sh_out : forall FR x, FR mod 8 = 0 -> (x < FR \/ FR + 1568 <= x) ->
  shad x + 1 <= shad FR \/ shad FR + 196 <= shad x.
Proof. intros FR x H1 H2. unfold shad. Z.div_mod_to_equations. lia. Qed.

(** the one-shot branch's cell and interval kit *)
Lemma ws_out_iv : forall (X : list (Z * Z)) l h x, Forall (fun iv => l <= fst iv /\ snd iv <= h) X ->
  x < l \/ h <= x -> outside X x.
Proof.
  induction X as [|[a b] X IH]; intros l h x HF Hx; cbn [outside]; [exact I|].
  inversion HF as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [lia| exact (IH l h x H2 Hx)].
Qed.

Lemma ws_dj : forall (X : list (Z * Z)) l h a n, Forall (fun iv => l <= fst iv /\ snd iv <= h) X ->
  a + n <= l \/ h <= a -> disjoint_from X a n.
Proof.
  induction X as [|[u v] X IH]; intros l h a n HF H; cbn [disjoint_from]; [exact I|].
  inversion HF as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [lia| exact (IH l h a n H2 H)].
Qed.

Lemma ws_dj_app : forall (X Y : list (Z * Z)) a n, disjoint_from X a n -> disjoint_from Y a n ->
  disjoint_from (X ++ Y) a n.
Proof.
  induction X as [|[u v] X IH]; intros Y a n H1 H2; cbn [app disjoint_from] in *; [exact H2|].
  destruct H1 as [H1a H1b]. split; [exact H1a| exact (IH Y a n H1b H2)].
Qed.

Lemma ws_rwc_rw : forall (m : mem) A cs, rw_cells psegs m A cs ->
  forall a, A <= a < A + Z.of_nat (cells_size cs) -> wview psegs m (wa a) <> None /\ exists b, mrd psegs m (wa a) = Some b.
Proof.
  intros m A cs [[Hwf (Ha & Hl & Hb)] (Ha' & Hl' & Hw)] a Hrange.
  rewrite cells_bytes_length in Hl, Hb by exact Hwf.
  split.
  - replace a with (A + (a - A)) by lia. apply Hw. lia.
  - specialize (Hb (Z.to_nat (a - A)) ltac:(lia)).
    replace (A + Z.of_nat (Z.to_nat (a - A))) with a in Hb by lia.
    destruct (nth_error (cells_bytes cs) (Z.to_nat (a - A))) as [b|] eqn:E.
    + exists b. exact Hb.
    + exfalso. apply nth_error_None in E. rewrite cells_bytes_length in E by exact Hwf. lia.
Qed.

Lemma ws_rwc_w8 : forall (m : mem) A n bs k, rw_cells psegs m A [CB n bs] -> (k + 8 <= n)%nat ->
  exists w : word, rw_cells psegs m (A + Z.of_nat k) [C8 w].
Proof.
  intros m A n bs k H Hk. pose proof (rwc_cut m A n bs k 8 H Hk) as E.
  eexists. exact (U_cells_conv.cc_cb8 psegs m _ [] [] _ E).
Qed.

Lemma ws_lfs : forall k n, (k + n <= 196)%nat -> length (firstn n (skipn k m3a_sh_in)) = n.
Proof. intros k n H. rewrite length_firstn, length_skipn, wa_sh_in_len. lia. Qed.

(** a piece of the frame's 196 shadow bytes as m3a_sh_in has them *)
Lemma ws_sh_cut : forall (m : mem) A k n, rw_cells psegs m A m3a_sh_cells -> (k + n <= 196)%nat ->
  rw_cells psegs m (A + Z.of_nat k) [CB n (firstn n (skipn k m3a_sh_in))].
Proof.
  intros m A k n H Hkn. unfold m3a_sh_cells in H. apply lfa_c1_to_cb in H. rewrite wa_sh_in_len in H.
  exact (rwc_cut m A 196 m3a_sh_in k n H Hkn).
Qed.

Lemma ws_c1_join : forall (m : mem) A B l1 l2, rw_cells psegs m A (map C1 l1) -> B = A + Z.of_nat (length l1) ->
  rw_cells psegs m B (map C1 l2) -> rw_cells psegs m A (map C1 (l1 ++ l2)).
Proof.
  intros m A B l1 l2 H1 E H2. rewrite map_app. eapply rwc_join; [exact H1| exact H2| rewrite lfa_c1_size; exact E].
Qed.

Lemma ws_cb_c1 : forall (m : mem) A n bs, rw_cells psegs m A [CB n bs] -> rw_cells psegs m A (map C1 bs).
Proof. intros m A n bs H. exact (proj2 (lfa_cb_to_c1 _ _ _ _ _ H)). Qed.

(** ri_preA's 195 shadow bytes after the one-shot pass: m3a_sh_in with the run's 40 cleared and destLen's, dlen's
    and slen's bytes (52, 56, 60) poisoned again *)
Lemma ws_run_eq : firstn 195 m3a_sh_run =
  map C1 (firstn 4 (skipn 0 m3a_sh_in) ++ repeat (Z_to_bv 8 0) 40 ++ firstn 8 (skipn 44 m3a_sh_in)
          ++ [nth 52 m3a_sh_in z8] ++ firstn 3 (skipn 53 m3a_sh_in) ++ [nth 56 m3a_sh_in z8]
          ++ firstn 3 (skipn 57 m3a_sh_in) ++ [nth 60 m3a_sh_in z8] ++ firstn 134 (skipn 61 m3a_sh_in)).
Proof. vm_compute. reflexivity. Qed.

Lemma ws_run_last : skipn 195 m3a_sh_run = map C1 (firstn 1 (skipn 195 m3a_sh_in)).
Proof. vm_compute. reflexivity. Qed.

Lemma ws_cons : forall (m : mem) A B c cs, rw_cells psegs m A [c] -> B = A + Z.of_nat (csize c) ->
  rw_cells psegs m B cs -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A B c cs H1 E H2. change (c :: cs) with ([c] ++ cs).
  eapply rwc_join; [exact H1| exact H2| cbn [cells_size]; lia].
Qed.

Lemma ws_b248 : forall k, (k = 52 \/ k = 56 \/ k = 60)%nat -> Z_to_bv 8 (-8) = nth k m3a_sh_in z8.
Proof. intros k [->|[->| ->]]; apply bv_eq; vm_compute; reflexivity. Qed.

Lemma ws_z8_self : forall b : byte, Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros b. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma ws_zbytes_map : forall l : list byte, zbytes (map (fun b => bv_unsigned b) l) = l.
Proof. intros l. unfold zbytes. rewrite map_map. erewrite map_ext; [apply map_id| intros b; apply ws_z8_self]. Qed.

Lemma ws_cells_bytes_c1 : forall l : list byte, cells_bytes (map C1 l) = l.
Proof. induction l as [|b l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma ws_bytes_of_roc : forall (m : mem) A (l : list byte), ro_cells psegs m A (map C1 l) -> bytes_at psegs m A l.
Proof. intros m A l [_ H]. rewrite ws_cells_bytes_c1 in H. exact H. Qed.

Lemma ws_bytes_rng : forall l : list byte, Forall (fun x => 0 <= x < 256) (map (fun b => bv_unsigned b) l).
Proof.
  intros l. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as H. unfold bv_modulus in H. change (2 ^ Z.of_N 8) with 256 in H. exact H.
Qed.

Lemma ws_nb2z : forall n, 0 <= n -> n + Z.b2z (n =? 0) = (if n =? 0 then 1 else n).
Proof. intros n Hn. destruct (Z.eqb_spec n 0) as [->|NE]; cbn; lia. Qed.

Lemma ws_dj_sub : forall (X : list (Z * Z)) A n A' n', disjoint_from X A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  disjoint_from X A' n'.
Proof.
  induction X as [|[l h] X IH]; intros A n A' n' D H1 H2 H3; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| exact (IH A n A' n' D2 H1 H2 H3)].
Qed.

(** v6: the plan's cells across a write of several intervals apart from them *)
Lemma wa_plan_xportW : forall (m m' : mem) W F pl, munch W m m' -> wmono psegs m m' ->
  disjoint_from W F 432 -> plan_cellsA m F pl -> plan_cellsA m' F pl.
Proof.
  intros m m' W F pl MU WM HD (P1 & P2 & P3 & P4 & P5).
  split; [|split; [|split; [|split]]].
  - eapply rw_cells_transport; [exact P1| exact MU| exact WM|].
    cbn [U_rt_settings_decode.settings_cells cells_size csize]. eapply ws_dj_sub; [exact HD| lia| lia| lia].
  - eapply rw_cells_transport; [exact P2| exact MU| exact WM|]. cbn [cells_size csize].
    eapply ws_dj_sub; [exact HD| lia| lia| lia].
  - eapply rw_cells_transport; [exact P3| exact MU| exact WM|]. cbn [cells_size csize].
    eapply ws_dj_sub; [exact HD| lia| lia| lia].
  - intros k Hk. eapply rw_cells_transport; [exact (P4 k Hk)| exact MU| exact WM|].
    unfold U_rt_plan_chain.step_cells. cbn [cells_size csize]. eapply ws_dj_sub; [exact HD| lia| lia| lia].
  - intros k Hk. eapply rw_cells_transport; [exact (P5 k Hk)| exact MU| exact WM|].
    unfold U_rt_plan_chain.step_cells. cbn [cells_size csize]. eapply ws_dj_sub; [exact HD| lia| lia| lia].
Qed.

(** v6: W2 reads the local at S1 + 32, W4 the one at S1 + 40 *)
Lemma ws_top32 : forall (m : mem) S1 pad jA (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) jg sv,
  rw_cells psegs m S1 (m3a_top_end pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv) ->
  ro_cells psegs m (S1 + 32) [C8 l32].
Proof.
  intros m S1 pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv H.
  destruct (wa_top_split m S1 pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv H) as (_ & _ & H32 & _).
  destruct H32 as [H32 _]. exact H32.
Qed.

Lemma ws_top40 : forall (m : mem) S1 pad jA (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) jg sv,
  rw_cells psegs m S1 (m3a_top_end pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv) ->
  ro_cells psegs m (S1 + 40) [C8 l40].
Proof.
  intros m S1 pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv H.
  destruct (wa_top_split m S1 pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv H) as (_ & _ & _ & H40 & _).
  destruct H40 as [H40 _]. exact H40.
Qed.

Lemma ws_ao_ro : forall W (K : Z -> Prop) (m m' : mem) B cs, agree_outK W K m m' -> ro_cells psegs m B cs ->
  (forall x, B <= x < B + Z.of_nat (cells_size cs) -> K x) ->
  disjoint_from W B (Z.of_nat (cells_size cs)) -> ro_cells psegs m' B cs.
Proof.
  intros W K m m' B cs AO H HK D. apply (pca_ro_agree m m' B cs); [| exact H].
  intros i Hi. destruct H as [Hwf (Ha & Hl & _)]. pose proof (cells_bytes_length cs Hwf) as L.
  apply AO; rewrite wa_unsigned by lia; [apply HK; lia| eapply disjoint_outside; [exact D| lia]].
Qed.

(** a zero shadow byte written as a one-byte block *)
Lemma ws_zsh1 : forall (m : mem) A, rw_cells psegs m (shad A) [CB 1 [Z_to_bv 8 0]] -> zshR psegs m A 1.
Proof. intros m A [[_ H] _]. unfold zshR. cbn [cells_bytes cbytes app] in H. exact H. Qed.

(** ** 2. The pass *)

Section WholeA.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
(** r12: the slot's runtime cells and the slot held (RtM2FsA); LF8 / LF9 carry and place them *)
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Hypothesis LF8 : law_ffheld_frame env frame ffcells ffheld.
Hypothesis LF9 : law_ffcells_apart env client ffr ffcells.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSA : law_sha_apart env client.
Hypothesis LSOWN : law_sha_own env frame ffr.
Hypothesis LFP : law_ff_place env ffr.
Hypothesis LFC : law_ff_client client ffr.

Lemma moneshot_bigA : forall pl data, RT_INPUT_CAP < rlen data -> moneshot e z pl data = e_ret e tt.
Proof using Type. intros pl data H. unfold moneshot. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.

(** the shadow of every address below sp lies below lo (UA_rt_plan_chainA's pca_shl_env, restated) *)
Lemma wa_shl_env : forall c s m (sp tp : word) lo, env c s m [] sp tp lo -> 0 <= lo < bv_unsigned sp ->
  forall x, 0 <= x < bv_unsigned sp -> shad x < lo.
Proof using LAWS LSP L_cown.
  intros c s m sp tp lo E HL x Hx.
  pose proof LAWS as (L_mi & _ & _ & _ & _ & L_push & _).
  pose proof (bv_unsigned_in_range 64 sp) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
  assert (EL : env c s m [] (wz lo) tp lo).
  { eapply L_push; [exact E| rewrite UL; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E]. }
  assert (CL : client c s (wz lo) lo (bv_unsigned sp - lo)) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
  destruct (Z_lt_ge_dec x lo) as [Hl|Hl].
  - pose proof (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) lo EL CL ltac:(lia)) as H.
    pose proof (pca_shad_mono x lo ltac:(lia)). lia.
  - exact (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) x EL CL ltac:(lia)).
Qed.

(** The large-input branch: the dispatch clears the run's 40 shadow bytes and goes straight to run_init; the model's
    moneshot returns. *)
Lemma m2wa_big : forall {Bt : Type} (K : @M St Bt) (Q : Bt -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (pl : rt_plan) (rest : list byte)
    (sv : list cell) (s : St) (ms : machine_state),
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 < 2 ^ 62 -> 0 <= lo -> lo + 4320 <= bv_unsigned sp0 ->
  plan_postA env frame client ffr ffrel ffcells ffheld c s00 m00 sp0 gp tp lo bs sv pl rest s ms ->
  p_file pl = false -> RT_INPUT_CAP < rlen (map (fun b => bv_unsigned b) rest) ->
  (forall s' ms' P N, ri_preA env frame client ffr ffrel ffcells ffheld c s00 m00 sp0 gp tp lo pl P N rest sv s' ms' ->
     implM psegs K s' Q ms') ->
  implM psegs (e_bind e (moneshot e z pl (map (fun b => bv_unsigned b) rest)) (fun _ => K)) s Q ms.
Proof using LAWS LF8 LF9 LFP LSA LSOWN LSP L_cmono L_cown MON.
  intros Bt K Q c s00 m00 sp0 gp tp lo bs pl rest sv s ms E00 SPB LO0 LOSP PP PF BIG KH.
  destruct MON as (EB & ER & _ & _).
  rewrite moneshot_bigA by exact BIG. rewrite EB, ER.
  destruct PP as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s7 & s8 & s9 & t3 & t4 & t5 & t6 &
                  Fr & fc & m & S1 & FR & FK & P & N & jA & jg & jf & jt & PP).
  cbv zeta in PP.
  destruct PP as (-> & FRM & EPD & ES1 & LOS & GEO & ARM & TOP & HDR & PLC & TL & SH & DAT & LEN & HP & HN & HPN & AC
                  & CLI & E & FRA & ZF & STK & MI & HLD).
  set (SP := if FK =? 0 then FR else S1) in *.
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (lfa_land32 (bv_unsigned sp0 - 192)) as PB. rewrite <- ES1 in PB.
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  rewrite LD in BIG. unfold RT_INPUT_CAP in BIG.
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (G7 (shad FR, 196) (FR, 1568) (or_introl eq_refl) (or_introl eq_refl)) as D1. cbn [fst snd] in D1.
  pose proof (wa_shl_env c s m sp0 tp lo E ltac:(lia)) as SHL.
  (* the frame below lo or the stack, its shadow below lo, by arm *)
  assert (FRL : shad FR + 196 <= lo /\ (FK = 0 -> FR = S1 - 1568) /\ (FK <> 0 -> FR + 1568 <= lo)).
  { destruct ARM as [(-> & EFR & _)|(EFK & FR0 & FFR & AA & AD)].
    - split; [pose proof (SHL (FR + 1567) ltac:(lia)) as H; replace (FR + 1567) with (FR + 8 * 195 + 7) in H by lia;
              assert (E7 : shad (FR + 8 * 195 + 7) = shad FR + 195) by (unfold shad; Z.div_mod_to_equations; lia); lia|].
      split; [intros _; exact EFR| intros H; lia].
    - destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (L1 & L2 & L3). unfold rta_ff_size, rta_ff_sh in *.
      split; [lia|]. split; [lia| intros _; lia]. }
  destruct FRL as (SHFL & EREAL & FFAKE).
  assert (SPL : lo <= SP <= bv_unsigned sp0 /\ (SP = FR \/ (SP = S1 /\ FR + 1568 <= lo))).
  { unfold SP. destruct (Z.eqb_spec FK 0) as [K0|K0]; [specialize (EREAL K0); lia| specialize (FFAKE K0); lia]. }
  assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
  (* the dispatch's reads: the words at S1 + 56, the file_mode cell, the run's 40 shadow bytes *)
  pose proof (wa_top56 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ TOP) as R56.
  pose proof PLC as (PSET & PFM & PNI & PD & PI). rewrite PF in PFM. cbn [Z.b2z] in PFM.
  change [C4 (wz 0); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz 0)] ++ [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  apply rwc_app in PFM. destruct PFM as [[PFM0 _] _].
  unfold m3a_sh_cells in SH.
  destruct (wa_sh_split m (shad FR) m3a_sh_in ltac:(rewrite wa_sh_in_len; lia) SH) as (SHa & SHb & SHc).
  pose proof lfa_dwb_proof as DWB. unfold lfa_dwb_stmt in DWB.
  (* v6: dwb stores s4 (= FK) at S1 and FR at S1 + 40 *)
  assert (SB : bv_unsigned sp0 - 223 <= S1 <= bv_unsigned sp0 - 192) by (Z.div_mod_to_equations; lia).
  destruct (wa_top_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ TOP) as (T0b & T8 & T32 & T40 & T48).
  pose proof (U_cells_conv.cc_cb8 psegs m S1 [] [] jA T0b) as T0. cbn [app] in T0.
  apply implM_evt with (P := fun ms' => ri_preA env frame client ffr ffrel ffcells ffheld c s00 m00 sp0 gp tp lo pl P N rest sv s ms');
    [| intros ms' H; exact (KH s ms' P N H)].
  eapply evt_mono.
  { apply (DWB ra (wz SP) gp tp t0 t1 t2 sp0 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz FK) s7 s8 s9 t3 t4 t5 t6
             (le_bytes_to_word jA) (wz (FR + 480)) (wz FR) (firstn 40 (skipn 4 m3a_sh_in)) S1 FR P N Fr fc m);
      first [exact GEO| exact T0| exact T40| exact R56| exact SHb| exact MI| (eapply roc_eq; [exact PFM0| lia])| lia]. }
  intros ms' (m' & -> & C0' & C40' & SH40 & MU & WM & MI').
  (* the write split: the locals at S1 / S1 + 40 (the harness's own stack, L_own), then the run's shadow (LA6) *)
  destruct (pca_munch_split [(S1, S1 + 8); (S1 + 40, S1 + 48)] [(shad FR + 4, shad FR + 44)] m m' MU WM MI MI')
    as (m1 & MUa & MUb & WMa & WMb & MI1).
  assert (MUa' : munch ((lo, bv_unsigned sp0) :: fp_of addr []) m m1).
  { eapply munch_weaken; [| exact MUa]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
Local Ltac sp_on ::= fail.
    split; [lia| split; [lia| exact I]]. }
Local Ltac sp_on ::= idtac.
  destruct (L_own c s m m1 [] sp0 tp lo E MUa' WMa MI1) as [E1 F1].
  (* env and frame across the shadow write: LA6 (the stack frame's own shadow, or the handed-out frame's) *)
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  assert (OWN : (lo <= FR /\ FR + 1568 <= bv_unsigned sp0) \/ (ffr c s FR /\ 1568 = rta_ff_size)).
  { destruct ARM as [(-> & EFR & _)|(EFK & FR0 & FFR & AA & AD)]; [left; lia| right; split; [exact FFR| reflexivity]]. }
  destruct (LSOWN c s m1 m' [] sp0 tp lo FR 1568 [(shad FR + 4, shad FR + 44)] E1 ltac:(lia) OWN MUb
              ltac:(rewrite SOF; sfp) WMb MI') as [E' Fx0].
  assert (Fx : frame c s s m m' sp0 [(shad FR + 4, shad FR + 44)]).
  { eapply L_ftr; [| exact Fx0]. eapply L_fmono; [exact F1| lia| intros x _; exact I]. }
  (* the input apart from the write: its bytes (LA5 at the frame's client memory), its shadow (the granules) *)
  assert (DSH : N = 0 \/ P + N <= shad FR + 4 \/ shad FR + 44 <= P).
  { destruct ARM as [(-> & EFR & _)|(EFK & FR0 & FFR & AA & AD)]; [| lia].
    destruct (Z.eq_dec N 0) as [N0|N0]; [left; exact N0| right].
    assert (UFR : bv_unsigned (wz FR) = FR) by (apply unsigned_lit; lia).
    assert (EFRe : env c s m [] (wz FR) tp lo)
      by (eapply L_push; [exact E| rewrite UFR; lia| apply munch_refl| apply wmono_refl| exact MI]).
    assert (CA : client c s (wz FR) FR 1568) by (eapply L_cown; [exact E| rewrite UFR; lia| lia]).
    assert (CB : client c s (wz FR) P N) by (eapply L_cmono; [exact CLI| rewrite UFR; lia]).
    destruct (sha_apart_iv env client c s m [] (wz FR) tp lo FR 1568 P N LSA EFRe CA CB ltac:(lia) ltac:(lia)) as [H|H];
      [| lia].
    replace (FR + 1568 - 1) with (FR + 8 * 195 + 7) in H by lia.
    assert (E7 : shad (FR + 8 * 195 + 7) = shad FR + 195) by (unfold shad; Z.div_mod_to_equations; lia). lia. }
  assert (DIN : P + N <= FR \/ FR + 1568 <= P).
  { destruct ARM as [(-> & EFR & _)|(EFK & FR0 & FFR & AA & AD)]; lia. }
  assert (FR8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof GEO as (G1' & G2' & G3' & G4' & G5' & G6' & G7').
  unfold ri_preA.
  exists t0, t1, t2, a2, a3, a4, a5, a6, a7, s2, s8, (wz (FR + 448)), t3, t4, t5, t6,
    Fr, fc, m', S1, FR, FK, (le8 (wz FK)), jg, jf, jt.
  cbv zeta. change (if FK =? 0 then FR else S1) with SP.
  split; [reflexivity|].
  split; [exact FRM|]. split; [exact ES1|]. split; [exact LOS|]. split; [exact GEO|]. split; [exact ARM|].
  split.
  { apply wa_top_join.
    - exact (wa_c8_cb m' S1 (wz FK) C0').
    - eapply rw_cells_transport; [exact T8| exact MU| exact WM|]. cbn [cells_size csize]. dj.
    - eapply rw_cells_transport; [exact T32| exact MU| exact WM|]. cbn [cells_size csize]. dj.
    - exact C40'.
    - eapply rw_cells_transport; [exact T48| exact MU| exact WM|]. cbn [cells_size csize].
      dj. }
  split.
Local Ltac sp_on ::= fail.
  { eapply rw_cells_transport; [exact HDR| exact MU| exact WM|]. cbn [app cells_size csize]. dj. }
  split; [exact (wa_plan_xportW m m' _ (FR + 1072) pl MU WM ltac:(dj) PLC)|].
  split; [eapply rw_cells_transport; [exact TL| exact MU| exact WM|]; cbn [cells_size csize]; dj|].
Local Ltac sp_on ::= idtac.
  assert (SHR : rw_cells psegs m' (shad FR) m3a_sh_run).
  { unfold m3a_sh_run. apply wa_sh_join.
    - rewrite length_firstn, wa_sh_in_len. reflexivity.
    - apply repeat_length.
    - eapply rw_cells_transport; [exact SHa| exact MU| exact WM|]. rewrite lfa_c1_size, length_firstn, wa_sh_in_len. dj.
    - destruct (lfa_cb_to_c1 _ _ _ _ _ SH40) as [_ H]. exact H.
    - eapply rw_cells_transport; [exact SHc| exact MU| exact WM|]. rewrite lfa_c1_size, length_skipn, wa_sh_in_len. dj. }
  destruct (wa_run_split m' (shad FR) SHR) as [SHR1 SHR2].
  split; [exact SHR1|]. split; [intros _; exact SHR2|].
  split.
  { destruct DSH as [N0|DSH'].
    - subst N. destruct rest; [apply pca_roc_nil; lia| cbn in LEN; lia].
Local Ltac sp_on ::= fail.
    - eapply ro_cells_transport; [exact DAT| exact MU|]. rewrite pca_cs_c1. dj. }
Local Ltac sp_on ::= idtac.
  split; [exact LEN|]. split; [apply Z.lt_le_incl; exact HP|]. split; [exact HN|]. split; [exact HPN|].
  split.
  { eapply acc_munch; [exact MU| | exact AC]. intros i Hi.
    pose proof (SHL (P + i) ltac:(lia)) as SHi.
    destruct (wa_sh_out FR (P + i) FR8 ltac:(lia)) as [H|H]; dj. }
  split; [exact CLI|]. split; [exact E'|].
  split.
  { eapply L_ftr; [exact FRA|]. eapply L_fmono; [exact Fx| lia|]. intros x Hx.
    (* r12: the footprint's cells part is not needed *)
    destruct (outside_app_fs_inv _ _ _ Hx) as [Hx1 _]. rewrite SOF in Hx1.
    cbn [outside] in *. split; [lia| exact I]. }
  split.
  { intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
    pose proof (SHL a ltac:(lia)) as SHa'.
Local Ltac sp_on ::= fail.
    destruct SPL as (_ & [ESP|(ESP & FFL)]); rewrite ESP in Ha2;
      [pose proof (pca_shad_lt a FR ltac:(lia)) | pose proof (wa_sh_out FR a FR8 ltac:(lia))]; dj. }
Local Ltac sp_on ::= idtac.
  split; [exact (pca_stk_wmono m m' lo SP STK WM)|].
  split; [exact MI'|].
  split.
  { (* r12: the slot stays held across the writes (LF8; LF9 places the cells apart from the frame's shadow) *)
    destruct ARM as [(K0 & _ & _)|(EFK & FR0 & FFR & _)]; [left; exact K0|].
    destruct HLD as [K0|H]; [left; exact K0| right].
    eapply (ffheld_carry env frame client ffr ffcells ffheld LF8 LF9); [exact E| exact E'| exact FFR| exact H| exact Fx|].
    intros x Hx. unfold rta_ff_size, rta_ff_sh in Hx. cbn [outside] in Hx |- *. split; [lia| exact I]. }
  (* v6 (appended): the local at S1 holds FK *)
  destruct C0' as [C0r _]. exact C0r.
Qed.

(** ** 3. The one-shot branch (at most 2^28 bytes): compressBound, malloc, compress2, malloc, uncompress2, memcmp,
    free, free, between UA_rt_entry_plan's Dw and UA_rt_entry_mem's W1-W8.  The harness's facts between the steps
    ([hbA]: env at sp0, the call's frame, the free stack's zero shadow, the input's client-ness and addressability,
    the arm) pass each call by the laws ([ws_call]) and each harness write by LA6 and the own / client write laws
    ([ws_write]); its cells pass by agreement on the kept region [wkept] (above the callees' sp, the frame's client
    bytes, the frame's shadow but its last byte, the input). *)

Hypothesis CLAWS : client_laws env frame client.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSFREE : law_sha_free env frame.
Hypothesis LSO : law_sha_owned addr env.
Hypothesis LFF : law_ff_frame frame ffr.
Hypothesis LA7 : law_sha_own_apart addr env client.
Hypothesis BOUND : rta_bound_spec z addr env frame cstk.
Hypothesis MALLOC : rta_malloc_spec e addr env frame cstk.
Hypothesis FREE : rta_free_spec e addr env frame cstk.
Hypothesis COMPRESS2 : rta_compress2_spec z addr env frame client cstk.
Hypothesis UNCOMPRESS2 : rta_uncompress2_spec z addr env frame client cstk.
Hypothesis MEMCMP : rta_memcmp_spec addr env frame cstk.

Lemma ws_bind' : forall {A B} (m : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs m s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (mbind m f) s Q ms.
Proof using Type. intros A B m f s Q ms H. eapply implM_bind; [exact H| intros a s' ms' H'; exact H']. Qed.

Lemma ws_tt : forall {B} (c : @M St B) s Q ms,
  implM psegs (mbind (mret tt) (fun _ => c)) s Q ms -> implM psegs c s Q ms.
Proof using Type. intros B c s Q ms H. exact H. Qed.

Lemma ws_ebind : forall {A B} (m : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs m s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (e_bind e m f) s Q ms.
Proof using MON. intros A B m f s Q ms H. destruct MON as (EB & _). rewrite (EB _ _ m f). apply ws_bind'. exact H. Qed.

Lemma ws_eret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (e_ret e a) s Q ms.
Proof using MON. intros A a s Q ms H. destruct MON as (_ & ER & _). rewrite ER. apply implM_ret. exact H. Qed.

Lemma ws_eabort : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_abort e) s Q ms.
Proof using MON. intros A s Q ms. destruct MON as (_ & _ & _ & EA). rewrite EA. apply implM_unr. Qed.

Lemma ws_mchk : forall {B} r (k : @M St B) s Q ms,
  (r = 0 -> implM psegs k s Q ms) -> implM psegs (e_bind e (mchk e r RZ_OK RZ_OK RZ_OK) (fun _ => k)) s Q ms.
Proof using MON.
  intros B r k s Q ms H. apply ws_ebind. unfold mchk, RZ_OK.
  destruct (Z.eqb_spec r 0) as [->|NE]; cbn [orb].
  - apply ws_eret. apply evt_done. apply H. reflexivity.
  - apply ws_eabort.
Qed.

Lemma ws_xmalloc : forall {B} n (k : ptr -> @M St B) s Q ms,
  implM psegs (e_malloc e (if n =? 0 then 1 else n)) s
    (fun r s' ms' => match r with Some q => implM psegs (k q) s' Q ms' | None => True end) ms ->
  implM psegs (e_bind e (xmalloc e n) k) s Q ms.
Proof using MON.
  intros B n k s Q ms H. apply ws_ebind. unfold xmalloc. apply ws_ebind.
  eapply implM_mono; [exact H|]. intros [q|] s' ms' H'.
  - apply ws_eret. apply evt_done. exact H'.
  - apply ws_eabort.
Qed.

Section SmallA.
Variables (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo S1 FR FK P N : Z) (pl : rt_plan)
  (rest : list byte) (sv : list cell).
Hypothesis HE0 : env c s00 m00 [] sp0 tp lo.
Hypothesis HSPB : bv_unsigned sp0 < 2 ^ 62.
Hypothesis HLO0 : 0 <= lo.
Hypothesis HLOSP : lo + 4320 <= bv_unsigned sp0.
Hypothesis HCS : forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1792.
Hypothesis HS1 : S1 = Z.land (bv_unsigned sp0 - 192) (-32).
Hypothesis HLOS : lo <= S1 - 4096.
Hypothesis HGEO : m3a_geo S1 FR.
(* r12 (G7): the fake frame and its shadow apart, either order *)
Hypothesis HFK : (FK = 0 /\ FR = S1 - 1568)
  \/ (FK = FR /\ 0 < FR /\ FR + 1568 <= lo /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)).
Hypothesis HSHF : shad FR + 196 <= lo.
Hypothesis HSHL : forall x, 0 <= x < bv_unsigned sp0 -> shad x < lo.
Hypothesis HP : 0 <= P.
Hypothesis HN : 0 <= N.
Hypothesis HPN : P + N + 8 <= lo.
Hypothesis HLEN : length rest = Z.to_nat N.
Hypothesis HDIN : P + N <= FR \/ FR + 1568 <= P.
(** r11: the real arm's release (plan_postA's real arm) *)
Hypothesis HREL : FK = 0 -> forall s1 m1, ffrel s1 m1.

Definition wsSP : Z := if FK =? 0 then FR else S1.

Lemma ws_geo : 0 <= bv_unsigned sp0 < 2 ^ 62 /\ bv_unsigned sp0 - 223 <= S1 <= bv_unsigned sp0 - 192
  /\ S1 mod 32 = 0 /\ FR mod 32 = 0 /\ 0 <= FR /\ FR + 1568 <= S1 /\ lo <= wsSP /\ wsSP <= S1 /\ wsSP mod 16 = 0
  /\ ((FK = 0 /\ wsSP = FR /\ lo <= FR)
      \/ (FK <> 0 /\ wsSP = S1 /\ FR + 1568 <= lo /\ 0 < FR /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)))
  /\ bv_unsigned (wz wsSP) = wsSP.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (pca_land32 (bv_unsigned sp0 - 192)) as L32. rewrite <- HS1 in L32.
  assert (S32 : S1 mod 32 = 0) by (rewrite L32; Z.div_mod_to_equations; lia).
  assert (SB : bv_unsigned sp0 - 223 <= S1 <= bv_unsigned sp0 - 192) by (rewrite L32; Z.div_mod_to_equations; lia).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  assert (S16 : S1 mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (F16 : FR mod 16 = 0) by (Z.div_mod_to_equations; lia).
  unfold wsSP. destruct (Z.eqb_spec FK 0) as [K0|K0].
  - destruct HFK as [(_ & EFR)|(EFK & FR0 & _)]; [| lia].
    assert (U : bv_unsigned (wz FR) = FR) by (apply unsigned_lit; lia).
    split; [lia|]. split; [lia|]. split; [exact S32|]. split; [exact G5|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [exact F16|]. split; [left; lia| exact U].
Local Ltac sp_on ::= fail.
  - destruct HFK as [(K1 & _)|(EFK & FR0 & FL & FS)]; [lia|].
Local Ltac sp_on ::= idtac.
    assert (U : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
    split; [lia|]. split; [lia|]. split; [exact S32|]. split; [exact G5|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [exact S16|].
    split; [right; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia| exact FS]| exact U].
Qed.

Definition wkept (x : Z) : Prop :=
  wsSP <= x \/ (FR <= x < FR + 1560) \/ (shad FR <= x < shad FR + 195) \/ (FK = 0 /\ x = shad FR + 195)
  \/ (P <= x < P + N).

Definition ws_arm (s : St) : Prop :=
  (FK = 0 /\ FR = S1 - 1568)
  \/ (FK = FR /\ 0 < FR /\ ffr c s FR /\ (P + N <= FR \/ FR + 1568 <= P) /\ (P + N <= shad FR \/ shad FR + 196 <= P)
      /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR)).

(* r12: the frame's footprint names the slot's cells on the fake arm; the slot held (appended) *)
Definition hbA (O : list (ptr * Z)) (s : St) (m : mem) : Prop :=
  env c s m O sp0 tp lo /\ frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR)
  /\ zfree m lo wsSP /\ client c s sp0 P N /\ acc psegs m P N /\ ws_arm s /\ (FK = 0 \/ ffheld c s m FR).

(** r12: a frame step inside the harness frame and its shadow lifts to hbA's footprint *)
Lemma ws_up : forall s s' (m m' : mem), frame c s s' m m' sp0 [sha_of FR 1568; (FR, FR + 1568)] ->
  frame c s s' m m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR).
Proof using HLEN LAWS.
  intros s s' m m' F. pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_fmono & _).
  eapply L_fmono; [exact F| lia|]. intros x Hx. exact (proj1 (outside_app_fs_inv _ _ _ Hx)).
Qed.

(** r12: the slot stays held across a step inside the harness frame and its shadow (LF8, LF9) *)
Lemma ws_held : forall O O' s s' m m' (sp sp' : word) X, env c s m O sp0 tp lo -> env c s' m' O' sp' tp lo ->
  ws_arm s -> (FK = 0 \/ ffheld c s m FR) -> frame c s s' m m' sp X ->
  (forall x, outside [(FR, FR + 1568); (shad FR, shad FR + 196)] x -> outside X x) ->
  FK = 0 \/ ffheld c s' m' FR.
Proof using LF8 LF9.
  intros O O' s s' m m' sp sp' X E E' ARM HLD F SUB.
  destruct ARM as [(K0 & _)|(EFK & FR0 & FFR & _)]; [left; exact K0|].
  destruct HLD as [K0|H]; [left; exact K0| right].
  eapply (ffheld_carry env frame client ffr ffcells ffheld LF8 LF9); [exact E| exact E'| exact FFR| exact H| exact F|].
  intros x Hx. apply SUB. unfold rta_ff_size, rta_ff_sh in Hx. exact Hx.
Qed.

Lemma ws_esp : forall O s m, hbA O s m -> env c s m O (wz wsSP) tp lo.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LAWS.
  intros O s m (E & _). pose proof ws_geo as (SPR & SB & _ & _ & _ & _ & GL & GU & _ & _ & USP).
  eapply call_env; [exact LAWS| exact E| rewrite USP; lia].
Qed.

(** the frame's bytes below its last 8 are client memory of a call at the callees' sp *)
Lemma ws_cl_at : forall O s m, hbA O s m -> forall A n, FR <= A -> A + n <= FR + 1560 -> 0 <= n ->
  client c s (wz wsSP) A n.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LFC L_cown.
  intros O s m (E & _ & _ & _ & _ & ARM & _) A n H1 H2 H3.
  pose proof ws_geo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)].
  - destruct ARMG as [(_ & ESP & _)|(K1 & _)]; [| lia].
    eapply L_cown; [exact E| rewrite USP; lia| lia].
  - exact (LFC c s (wz wsSP) FR A n FFR H1 ltac:(unfold rta_ff_size; lia) H3).
Qed.

(** a free-stack granule's shadow byte misses the frame's cells window [FR + 416, FR + 488) *)
Lemma ws_free_win : forall O s m, hbA O s m -> forall a, lo <= a -> a + 8 <= wsSP ->
  shad a < FR + 416 \/ FR + 488 <= shad a.
Proof using HFK HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB LAWS LFC LSA L_cown.
  intros O s m HB a Ha1 Ha2. pose proof HB as (E & _ & _ & _ & _ & ARM & _).
  pose proof ws_geo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
  - left. pose proof (HSHL a ltac:(lia)). lia.
  - destruct ARM as [(K0 & _)|(EFK & FR0' & FFR & _)]; [lia|].
    assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
    assert (EL : env c s m O (wz lo) tp lo) by (eapply call_env; [exact LAWS| exact E| rewrite UL; lia]).
    assert (CA : client c s (wz lo) a 8) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
    pose proof (LFC c s (wz lo) FR FR 1560 FFR ltac:(lia) ltac:(unfold rta_ff_size; lia) ltac:(lia)) as CW.
    destruct (Z_lt_le_dec (shad a) (FR + 416)) as [H|H]; [left; exact H|].
    destruct (Z_lt_le_dec (shad a) (FR + 488)) as [H'|H']; [| right; exact H'].
    exfalso. exact (LSA c s m O (wz lo) tp lo a 8 FR 1560 a EL CA CW ltac:(lia) ltac:(lia)).
Qed.

(** an input byte's shadow byte misses the frame's cells window (LA5) *)
Lemma ws_in_win : forall O s m, hbA O s m -> forall x, P <= x < P + N -> shad x < FR + 416 \/ FR + 488 <= shad x.
Proof using HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LAWS LFC LSA L_cmono L_cown.
  intros O s m HB x Hx. pose proof HB as (_ & _ & _ & CL & _).
  pose proof ws_geo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  pose proof (ws_esp O s m HB) as ES.
  assert (CI : client c s (wz wsSP) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  pose proof (ws_cl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  destruct (Z_lt_le_dec (shad x) (FR + 416)) as [H|H]; [left; exact H|].
  destruct (Z_lt_le_dec (shad x) (FR + 488)) as [H'|H']; [| right; exact H'].
  exfalso. exact (LSA c s m O (wz wsSP) tp lo P N FR 1560 x ES CI CW Hx ltac:(lia)).
Qed.

(** A callee call at the callees' sp whose client writes lie in the frame's cells window. *)
Lemma ws_call : forall O O' s s' m m' X,
  hbA O s m -> frame c s s' m m' (wz wsSP) X -> env c s' m' O' (wz wsSP) tp lo ->
  Forall (fun iv => FR + 416 <= fst iv /\ snd iv <= FR + 488) X ->
  (forall a, wsSP <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  hbA O' s' m' /\ agree_outK X wkept m m'.
Proof using CLAWS HE0 HFK HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB LAWS LF8 LF9 LFC LFF LSA LSF LSFREE L_cmono L_cown.
  intros O O' s s' m m' X HB F E' HX XRW.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof ws_geo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (ws_esp O s m HB) as ES.
  pose proof (ws_cl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  assert (CI : client c s (wz wsSP) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  assert (FX : frame c s s' m m' sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { eapply L_fmono; [exact F| rewrite USP; lia|]. intros x Hx. cbn [outside sha_of] in Hx.
    apply (ws_out_iv X (FR + 416) (FR + 488)); [exact HX| lia]. }
  split.
  - split; [|split; [|split; [|split; [|split]]]].
    + eapply ret_env; [exact LAWS| exact E'| exact HE0| rewrite USP; lia|].
      eapply stk_call; [exact LAWS| | exact F| rewrite USP; exact XRW].
      rewrite USP. pose proof (L_stk _ _ _ _ _ _ _ E) as ST.
      exact (proj2 (stk_split psegs m lo wsSP (bv_unsigned sp0) ST ltac:(lia))).
    + eapply L_ftr; [exact FRA| exact (ws_up _ _ _ _ FX)].
    + intros a Ha1 Ha2 Ha3.
      eapply LSFREE; [exact ES| exact F| exact Ha1| rewrite USP; exact Ha2| exact Ha3| | exact (ZF a Ha1 Ha2 Ha3)].
      apply (ws_out_iv X (FR + 416) (FR + 488)); [exact HX| exact (ws_free_win O s m HB a Ha1 Ha2)].
    + eapply L_cfr; [exact FX| exact CL].
    + apply (acc_keep m m' P N); [| exact AC]. intros x Hx.
      eapply LSF; [exact F| exact CI| exact Hx|].
      apply (ws_out_iv X (FR + 416) (FR + 488)); [exact HX| exact (ws_in_win O s m HB x Hx)].
    + split.
      * destruct ARM as [R|(EFK & FR0 & FFR & D1 & D2)]; [left; exact R|].
        right. split; [exact EFK|]. split; [exact FR0|].
        split; [exact (LFF c s s' m m' (wz wsSP) X FR F FFR)|]. split; [exact D1| exact D2].
      * (* r12: the slot stays held (the call's footprint lies in the frame's cells window) *)
        eapply (ws_held O O' s s' m m' (wz wsSP) (wz wsSP) X E E' ARM HLD F).
        intros x Hx. cbn [outside] in Hx. apply (ws_out_iv X (FR + 416) (FR + 488)); [exact HX| lia].
  - intros x HK HO. unfold wkept in HK.
    assert (XE : wa (bv_unsigned x) = x) by (unfold wa; apply Z_to_bv_bv_unsigned).
    destruct HK as [H|[H|[H|[H|H]]]].
    + eapply L_above; [exact F| rewrite USP; exact H| exact HO].
    + eapply L_ckeep; [exact F| exact CW| lia| exact HO].
    + set (y := FR + 8 * (bv_unsigned x - shad FR)).
      assert (SY : shad y = bv_unsigned x) by (unfold y; rewrite pca_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz wsSP) X FR 1560 y F CW ltac:(unfold y; lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + destruct H as [K0 Hx].
Local Ltac sp_on ::= fail.
      destruct ARMG as [(_ & ESP & LF)|(K1 & _)]; [| lia].
Local Ltac sp_on ::= idtac.
      assert (CF : client c s (wz wsSP) FR 1568) by (eapply L_cown; [exact E| rewrite USP; lia| lia]).
      assert (SY : shad (FR + 1560) = bv_unsigned x)
        by (replace (FR + 1560) with (FR + 8 * 195) by lia; rewrite pca_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz wsSP) X FR 1568 (FR + 1560) F CF ltac:(lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + eapply L_ckeep; [exact F| exact CI| lia| exact HO].
Qed.

(** A harness write: shadow bytes of its frame (LA6), then cells of the frame's window (own write on the real arm,
    client write on the fake arm). *)
Lemma ws_write : forall O s m m' Wsh Wc,
  hbA O s m -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 195) Wsh ->
  Forall (fun iv => FR + 416 <= fst iv /\ snd iv <= FR + 488) Wc ->
  hbA O s m' /\ agree_outK (Wsh ++ Wc) wkept m m'.
Proof using HDIN HFK HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB LAWS LF8 LF9 LFC LSA LSOWN L_cmono L_cown.
  intros O s m m' Wsh Wc HB MU WM MI' HS HC.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof ws_geo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof (L_mi _ _ _ _ _ _ _ E) as MI.
  destruct (pca_munch_split Wsh Wc m m' MU WM MI MI') as (m1 & MU1 & MU2 & WM1 & WM2 & MI1).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  assert (OWN : (lo <= FR /\ FR + 1568 <= bv_unsigned sp0) \/ (ffr c s FR /\ 1568 = rta_ff_size)).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)]; [left; lia| right; split; [exact FFR| reflexivity]]. }
  assert (SUB1 : sub_fp Wsh [sha_of FR 1568]).
  { rewrite SOF. intros x Hx. cbn [outside] in Hx. apply (ws_out_iv Wsh (shad FR) (shad FR + 195)); [exact HS| lia]. }
  destruct (LSOWN c s m m1 O sp0 tp lo FR 1568 Wsh E ltac:(lia) OWN MU1 SUB1 WM1 MI1) as [E1 F1].
  assert (F1' : frame c s s m m1 sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { eapply L_fmono; [exact F1| lia|]. intros x Hx. rewrite SOF in Hx. cbn [outside] in Hx.
    apply (ws_out_iv Wsh (shad FR) (shad FR + 195)); [exact HS| lia]. }
  assert (EF2 : env c s m' O sp0 tp lo /\ frame c s s m1 m' sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
    - assert (MU2' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m1 m').
      { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
        apply (ws_out_iv Wc (FR + 416) (FR + 488)); [exact HC| lia]. }
      destruct (L_own c s m1 m' O sp0 tp lo E1 MU2' WM2 MI') as [E2 F2].
      split; [exact E2|]. eapply L_fmono; [exact F2| lia| intros x _; exact I].
    - destruct ARM as [(K0 & _)|(EFK & FR0' & FFR & _)]; [lia|].
      pose proof (LFC c s sp0 FR (FR + 416) 72 FFR ltac:(lia) ltac:(unfold rta_ff_size; lia) ltac:(lia)) as CW.
      assert (MU2' : munch [(FR + 416, FR + 416 + 72)] m1 m').
      { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
        apply (ws_out_iv Wc (FR + 416) (FR + 488)); [exact HC| lia]. }
      destruct (L_cwr c s m1 m' O sp0 tp lo (FR + 416) 72 E1 CW MU2' WM2 MI') as [E2 F2].
      split; [exact E2|]. eapply L_fmono; [exact F2| lia|]. intros x Hx. cbn [outside sha_of] in Hx |- *. lia. }
  destruct EF2 as [E2 F2].
  assert (F12 : frame c s s m m' sp0 [sha_of FR 1568; (FR, FR + 1568)]) by (eapply L_ftr; [exact F1'| exact F2]).
  split.
  - split; [exact E2|]. split; [eapply L_ftr; [exact FRA| exact (ws_up _ _ _ _ F12)]|].
    split; [|split; [exact CL|split; [|split; [exact ARM|]]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
Local Ltac sp_on ::= fail.
        destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & _)];
          [pose proof (wa_sh_out FR a F8 ltac:(lia))| pose proof (wa_sh_out FR a F8 ltac:(lia))]; lia.
Local Ltac sp_on ::= idtac.
      * apply (ws_dj Wc (FR + 416) (FR + 488)); [exact HC|].
Local Ltac sp_on ::= fail.
        pose proof (ws_free_win O s m HB a Ha1 Ha2). lia.
Local Ltac sp_on ::= idtac.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi. apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        pose proof (wa_sh_out FR (P + i) F8 ltac:(lia)). lia.
      * apply (ws_dj Wc (FR + 416) (FR + 488)); [exact HC|].
        pose proof (ws_in_win O s m HB (P + i) ltac:(lia)). lia.
    + (* r12: the slot stays held (the writes lie in the frame and its shadow) *)
      eapply (ws_held O O s s m m' sp0 sp0 _ E E2 ARM HLD F12).
      intros x Hx. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
      split; [exact H2| split; [exact H1| exact I]].
  - apply ao_munchK. exact MU.
Qed.

(** v6: a harness write to its own locals at S1 (dw / dwb store s4 at S1, W8 / dwb store FR at S1 + 40): the
    harness's own stack (L_own, both arms: S1 lies on the real stack above the callees' sp) *)
Lemma ws_local : forall O s m m' Wl,
  hbA O s m -> munch Wl m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => S1 <= fst iv /\ snd iv <= S1 + 88) Wl ->
  hbA O s m' /\ agree_outK Wl wkept m m'.
Proof using HDIN HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSHL HSPB LAWS LF8 LF9.
  intros O s m m' Wl HB MU WM MI' HL.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof ws_geo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  assert (MU' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx.
    apply (ws_out_iv Wl S1 (S1 + 88)); [exact HL| lia]. }
  destruct (L_own c s m m' O sp0 tp lo E MU' WM MI') as [E2 F2].
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)).
  { assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
    unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia. }
  assert (F12 : frame c s s m m' sp0 [sha_of FR 1568; (FR, FR + 1568)])
    by (eapply L_fmono; [exact F2| lia| intros x _; exact I]).
  split.
  - split; [exact E2|]. split; [eapply L_ftr; [exact FRA| exact (ws_up _ _ _ _ F12)]|].
    split; [|split; [exact CL|split; [|split; [exact ARM|]]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply (ws_dj Wl S1 (S1 + 88)); [exact HL|]. pose proof (HSHL a ltac:(lia)). lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi.
      apply (ws_dj Wl S1 (S1 + 88)); [exact HL|]. pose proof (HSHL (P + i) ltac:(lia)). lia.
    + eapply (ws_held O O s s m m' sp0 sp0 _ E E2 ARM HLD F12).
      intros x Hx. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
      split; [exact H2| split; [exact H1| exact I]].
  - apply ao_munchK. exact MU.
Qed.

Lemma ws_ao_tr : forall W (m1 m2 m3 : mem), agree_outK W wkept m1 m2 -> agree_outK W wkept m2 m3 ->
  agree_outK W wkept m1 m3.
Proof using Type. intros W m1 m2 m3 H1 H2 x HK HO. rewrite (H2 x HK HO). exact (H1 x HK HO). Qed.

Lemma ws_ao_sub : forall W W' (m m' : mem), agree_outK W wkept m m' -> (forall x, outside W' x -> outside W x) ->
  agree_outK W' wkept m m'.
Proof using Type. intros W W' m m' H S x HK HO. exact (H x HK (S _ HO)). Qed.

Lemma ws_ao_refl : forall W (m : mem), agree_outK W wkept m m.
Proof using Type. intros W m x _ _. reflexivity. Qed.

Lemma ws_plan_ao : forall W (m m' : mem), agree_outK W wkept m m' -> disjoint_from W (FR + 1072) 432 ->
  plan_cellsA m (FR + 1072) pl -> plan_cellsA m' (FR + 1072) pl.
Proof using HLEN HLOS HN HPN.
  intros W m m' AO D (P1 & P2 & P3 & P4 & P5).
  assert (K : forall x, FR + 1072 <= x < FR + 1072 + 432 -> wkept x) by (intros x Hx; unfold wkept; lia).
  split; [|split; [|split; [|split]]].
  - eapply ao_carryK; [exact AO| exact P1| |];
      unfold U_rt_settings_decode.settings_cells; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - eapply ao_carryK; [exact AO| exact P2| |]; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - eapply ao_carryK; [exact AO| exact P3| |]; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - intros k Hk. eapply ao_carryK; [exact AO| exact (P4 k Hk)| |];
      unfold U_rt_plan_chain.step_cells; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - intros k Hk. eapply ao_carryK; [exact AO| exact (P5 k Hk)| |];
      unfold U_rt_plan_chain.step_cells; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
Qed.

(** the input misses the frame's first 195 shadow bytes (LA5 at the callees' sp; on the fake arm r6's (d) too) *)
Lemma ws_in_frsh : forall O s m, hbA O s m -> N = 0 \/ P + N <= shad FR \/ shad FR + 195 <= P.
Proof using HDIN HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LAWS LFC LSA L_cmono L_cown.
  intros O s m HB. pose proof HB as (_ & _ & _ & CL & _).
  pose proof ws_geo as (SPR & SB & _ & F32 & G0 & GS & GL & GU & _ & ARMG & USP).
  pose proof (ws_esp O s m HB) as ES.
  assert (CI : client c s (wz wsSP) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  pose proof (ws_cl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  destruct (Z.eq_dec N 0) as [N0|N0]; [left; exact N0| right].
  destruct (sha_apart_iv env client c s m O (wz wsSP) tp lo FR 1560 P N LSA ES CW CI ltac:(lia) ltac:(lia)) as [H|H];
    [right| left; exact H].
  replace (FR + 1560 - 1) with (FR + 8 * 194 + 7) in H by lia.
  assert (E7 : shad (FR + 8 * 194 + 7) = shad FR + 194) by (unfold shad; Z.div_mod_to_equations; lia). lia.
Qed.

(** the input's bytes across steps whose writes miss them *)
Lemma ws_dat_ao : forall W (m m' : mem), agree_outK W wkept m m' -> (N = 0 \/ disjoint_from W P N) ->
  ro_cells psegs m P (map C1 rest) -> ro_cells psegs m' P (map C1 rest).
Proof using HDIN HFK HLEN HLOS HLOSP HN HP HPN HSHF HSPB.
  intros W m m' AO [N0|D] H.
  - assert (R0 : rest = []) by (apply length_zero_iff_nil; lia). rewrite R0. cbn [map]. apply pca_roc_nil; lia.
  - eapply ws_ao_ro; [exact AO| exact H| |]; rewrite lfa_c1_size.
    + intros x Hx. unfold wkept. lia.
    + replace (Z.of_nat (length rest)) with N by lia. exact D.
Qed.

(** the writes' envelopes, by the point they are counted from: the dispatch until W4 ([WA]), until W8 ([WB]), and
    to run_init's call ([WE0]); compress2's return ([WE4]); W2's ([WE3]); W4's ([WE6]); uncompress2's ([WEsh]) *)
Definition WEsh : list (Z * Z) :=
  [(shad FR + 4, shad FR + 44); (shad FR + 52, shad FR + 53); (shad FR + 56, shad FR + 57); (shad FR + 60, shad FR + 61);
   (S1 + 40, S1 + 48)].
Definition WA : list (Z * Z) := [(S1, S1 + 8); (shad FR + 52, shad FR + 53); (FR + 416, FR + 424)].
Definition WB : list (Z * Z) :=
  [(S1, S1 + 8); (shad FR + 52, shad FR + 53); (shad FR + 56, shad FR + 57); (shad FR + 60, shad FR + 61);
   (FR + 416, FR + 424); (FR + 448, FR + 456); (FR + 480, FR + 488)].
Definition WE0 : list (Z * Z) :=
  WEsh ++ [(FR + 416, FR + 424); (FR + 448, FR + 456); (FR + 480, FR + 488); (S1, S1 + 8); (S1 + 40, S1 + 48)].
Definition WE3 : list (Z * Z) :=
  [(shad FR + 56, shad FR + 57); (shad FR + 60, shad FR + 61); (FR + 416, FR + 424); (FR + 448, FR + 456);
   (FR + 480, FR + 488)].
Definition WE4 : list (Z * Z) := WEsh ++ [(FR + 448, FR + 456); (FR + 480, FR + 488)].
Definition WE6 : list (Z * Z) := [(FR + 448, FR + 456); (FR + 480, FR + 488)].

Local Ltac wsub := let x := fresh "x" in let H := fresh "H" in
  intros x H; cbv delta [WEsh WA WB WE0 WE3 WE4 WE6] in H |- *; cbn [app outside] in H |- *;
  repeat split; try exact I; clear - H; lia.
Local Ltac wkk := let x := fresh "x" in let H := fresh "H" in
  intros x H; cbn [cells_size csize] in H; unfold wkept; lia.
Local Ltac wdj := cbv delta [WEsh WA WB WE0 WE3 WE4 WE6]; cbn [app disjoint_from cells_size csize];
  repeat split; try exact I; lia.
(** one more step of an agreement chain *)
Local Ltac aostep AO A := eapply ws_ao_tr; [exact AO| eapply ws_ao_sub; [exact A| wsub]].

(** The one-shot branch: from the mode dispatch in whole-file mode (at most 2^28 bytes), the model's moneshot to
    run_init's call. *)
Lemma m2wa_small : forall (s : St) (m : mem) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (jA jg jf jt : list byte),
  hbA [] s m -> frm0 fc ->
  rw_cells psegs m S1 (m3a_top_end (bv_unsigned sp0 - 192 - S1) jA (wz (FR + 688)) (wz (FR + 512)) (wz (FR + 528))
                         (wz (FR + 416)) (wz (FR + 480)) (wz (FR + 1072 + 48)) (wz (FR + 1072)) (wz FR) (wz P) (wz N)
                         jg sv) ->
  rw_cells psegs m FR ([C8 (wz 0x41b58ab3); C8 (wz m3a_desc); C8 (wz m3a_entry_pc)] ++ [CB 1048 jf]) ->
  plan_cellsA m (FR + 1072) pl ->
  rw_cells psegs m (FR + 1504) [CB 56 jt] ->
  rw_cells psegs m (shad FR) m3a_sh_cells ->
  ro_cells psegs m P (map C1 rest) ->
  p_file pl = false -> -1 <= s_level (p_set pl) <= 9 -> N <= RT_INPUT_CAP ->
  implM psegs (moneshot e z pl (map (fun b => bv_unsigned b) rest)) s
    (fun _ s' ms' => evt psegs (ri_preA env frame client ffr ffrel ffcells ffheld c s00 m00 sp0 gp tp lo pl P N rest sv s') ms')
    (MS (mkR ra (wz wsSP) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FK)
             (wz SHB) (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
        Fr (wz m3a_dispatch) fc None m (seg_rom psegs)).
Proof using BOUND CLAWS COMPRESS2 FREE HCS HDIN HE0 HFK HGEO HLEN HLO0 HLOS HLOSP HN HP HPN HREL HS1 HSHF HSHL HSPB LA7 LAWS LF8 LF9 LFC LFF LSA LSF LSFREE LSO LSOWN L_cmono L_cown MALLOC MEMCMP MON UNCOMPRESS2.
  intros s m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 Fr fc jA jg jf jt
    HB0 FRM TOP HDR PLC TL SH DAT PF LVR SMALL.
  pose proof ws_geo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as GEO. pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (LENZ : Z.of_nat (length rest) = N) by lia.
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  assert (LENV : lma_env FR (bv_unsigned (wz S1))).
  { rewrite US1. unfold lma_env.
    (* r12 (G7, condition 8): the frame and its shadow apart, by arm (lma_env reads the apart form only) *)
    assert (SFR : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
      by (destruct ARMG as [(_ & _ & LF)|(_ & _ & _ & _ & H)]; [left; lia| exact H]).
    destruct SFR as [SFR|SFR];
      (split; [lia|]; split; [lia|]; split; [exact G5|]; split; [lia|]; split; [lia|]; split; [lia|]; split; lia). }
  assert (S416 : shad (FR + 416) = shad FR + 52) by (replace (FR + 416) with (FR + 8 * 52) by lia; apply pca_shad_add8).
  assert (S448 : shad (FR + 448) = shad FR + 56) by (replace (FR + 448) with (FR + 8 * 56) by lia; apply pca_shad_add8).
  assert (S480 : shad (FR + 480) = shad FR + 60) by (replace (FR + 480) with (FR + 8 * 60) by lia; apply pca_shad_add8).
  (* the frame's header block, cut at destLen (FR + 416), dlen (FR + 448) and slen (FR + 480) *)
  apply rwc_app in HDR. destruct HDR as [HDR0 HJF].
  assert (JF : rw_cells psegs m (FR + 24) [CB 1048 jf]) by (eapply rwc_eq; [exact HJF| cbn; lia]).
  assert (JF1 : rw_cells psegs m (FR + 24) [CB 392 (firstn 392 (skipn 0 jf))])
    by (eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 0 392 JF ltac:(lia))| lia]).
  assert (JF2 : rw_cells psegs m (FR + 424) [CB 24 (firstn 24 (skipn 400 jf))])
    by (eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 400 24 JF ltac:(lia))| lia]).
  assert (JF3 : rw_cells psegs m (FR + 456) [CB 24 (firstn 24 (skipn 432 jf))])
    by (eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 432 24 JF ltac:(lia))| lia]).
  assert (JF4 : rw_cells psegs m (FR + 488) [CB 584 (firstn 584 (skipn 464 jf))])
    by (eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 464 584 JF ltac:(lia))| lia]).
  destruct (ws_rwc_w8 m (FR + 24) 1048 jf 392 JF ltac:(lia)) as [x416 X416].
  destruct (ws_rwc_w8 m (FR + 24) 1048 jf 424 JF ltac:(lia)) as [x448 X448].
  destruct (ws_rwc_w8 m (FR + 24) 1048 jf 456 JF ltac:(lia)) as [x480 X480].
  assert (X416' : rw_cells psegs m (FR + 416) [C8 x416]) by (eapply rwc_eq; [exact X416| lia]).
  assert (X448' : rw_cells psegs m (FR + 448) [C8 x448]) by (eapply rwc_eq; [exact X448| lia]).
  assert (X480' : rw_cells psegs m (FR + 480) [C8 x480]) by (eapply rwc_eq; [exact X480| lia]).
  clear X416 X448 X480 HJF JF.
  (* the frame's shadow, cut at the bytes the pass writes *)
  assert (SHk : forall k n, (k + n <= 196)%nat ->
            rw_cells psegs m (shad FR + Z.of_nat k) [CB n (firstn n (skipn k m3a_sh_in))])
    by (intros k n Hkn; exact (ws_sh_cut m (shad FR) k n SH Hkn)).
  (* the model: the cap test fails *)
  unfold moneshot. rewrite LD. rewrite (proj2 (Z.ltb_ge _ _) SMALL). cbv beta iota zeta.
  unfold RT_INPUT_CAP in SMALL.
  (* Dw: the dispatch to compressBound's call *)
  pose proof (wa_top56 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ TOP) as R56.
  pose proof PLC as (PSET & PFM & PNI & PD & PI). rewrite PF in PFM. cbn [Z.b2z] in PFM.
  change [C4 (wz 0); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz 0)] ++ [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  apply rwc_app in PFM. destruct PFM as [[PFM0 _] _].
  (* v6: the top's cells one by one (dw writes the slot at S1, W8 the local at S1 + 40) *)
  destruct (wa_top_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ TOP) as (T0b & T8 & T32 & T40 & T48).
  pose proof (U_cells_conv.cc_cb8 psegs m S1 [] [] jA T0b) as T0. cbn [app] in T0.
  assert (R32 : ro_cells psegs m (S1 + 32) [C8 (wz (FR + 416))]) by (destruct T32 as [T32r _]; exact T32r).
  assert (R40 : ro_cells psegs m (S1 + 40) [C8 (wz (FR + 480))]) by (destruct T40 as [T40r _]; exact T40r).
  pose proof (L_mi _ _ _ _ _ _ _ (proj1 HB0)) as MI0.
  pose proof lfa_dw_proof as DW. unfold lfa_dw_stmt in DW.
  eapply implM_evt.
  { apply (DW ra (wz wsSP) gp tp t0 t1 t2 sp0 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz FK) s7 s8 s9 t3 t4 t5 t6
             (le_bytes_to_word jA) (wz FR) S1 FR P N Fr fc m);
      first [exact GEO| exact T0| exact R56| exact MI0| (eapply roc_eq; [exact PFM0| lia])| lia]. }
  intros ms1 (m0 & -> & SL0 & MU0 & WM0 & MI0').
  destruct (ws_local [] s m m0 [(S1, S1 + 8)] HB0 MU0 WM0 MI0' ltac:(repeat constructor; cbn [fst snd]; lia))
    as [HB0' AO0].
  clear T0 T0b MU0 WM0 MI0'.
  (* compressBound: a leaf with no effect *)
  apply ws_tt. apply ws_bind'. eapply implM_mono.
  { apply (BOUND [] N ltac:(lia)); [| | | | ].
    - exact (ws_esp [] s m0 HB0').
    - reflexivity.
Local Ltac sp_on ::= fail.
    - pose proof (HCS RCBound). rewrite USP. lia.
Local Ltac sp_on ::= idtac.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & RB0 & RBR & RB30).
  destruct (ws_call [] [] s s1 m0 m1 [] HB0' FRAME1 ENV1 (Forall_nil _)
              ltac:(intros a Ha Hn; exfalso; apply Hn; exact I)) as [HB1 AO1].
  pose proof (ao_carryK _ _ _ _ _ _ AO1 SL0 ltac:(wkk) ltac:(wdj)) as SL1.
  set (B := zc_bound z N) in *. subst a0b.
  rewrite ret_pc_even by (unfold lfa_ret_cb; first [lia| reflexivity]).
  (* W1: on to malloc(B) *)
  pose proof lma_w1_proof as W1. unfold lma_w1_stmt in W1.
  eapply implM_evt.
  { apply (W1 (wz lfa_ret_cb) (wz wsSP) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b s2 (wz (shad FR))
             (wz FK) (wz SHB) (wz (FR + 32)) s8 (wz (FR + 448)) (wz FR) t3b t4b t5b t6b Fb fcb m1 N P B).
    lia. }
  intros ms3 ->.
  replace (B + Z.b2z (B =? 0)) with B by (rewrite (proj2 (Z.eqb_neq B 0)) by lia; cbn; lia).
  apply ws_xmalloc. rewrite (proj2 (Z.eqb_neq B 0)) by lia.
  eapply implM_mono.
  { apply (MALLOC [] B ltac:(unfold RT_MALLOC_MAX; lia)); [| | | | ].
    - exact (ws_esp [] s1 m1 HB1).
    - reflexivity.
Local Ltac sp_on ::= fail.
    - pose proof (HCS RCMalloc). rewrite USP. lia.
Local Ltac sp_on ::= idtac.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [p|] st2 ms4 POST; [| exact I].
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (RA0 & RAP & RAB & RWR & RBS & RDJ)).
  subst a0c.
  destruct (ws_call [] [(p, B)] s1 st2 m1 m2 [] HB1 FRAME2 ENV2 (Forall_nil _)
              ltac:(intros a Ha Hn; exfalso; apply Hn; exact I)) as [HB2 AO2].
  pose proof (ao_carryK _ _ _ _ _ _ AO2 SL1 ltac:(wkk) ltac:(wdj)) as SL2.
  assert (AM2e : agree_outK [(S1, S1 + 8)] wkept m m2).
  { eapply ws_ao_tr; [eapply ws_ao_tr; [exact AO0| eapply ws_ao_sub; [exact AO1| wsub]]|
                      eapply ws_ao_sub; [exact AO2| wsub]]. }
  assert (AM2 : agree_outK WA wkept m m2) by (eapply ws_ao_sub; [exact AM2e| wsub]).
  rewrite ret_pc_even by (unfold lma_ret_m1; first [lia| reflexivity]).
  (* W2: destLen := B (its shadow byte cleared), on to compress2 *)
  pose proof (ws_ao_ro _ _ _ _ _ _ AM2 R56 ltac:(wkk) ltac:(wdj)) as R56b.
  pose proof (ws_ao_ro _ _ _ _ _ _ AM2 R32 ltac:(wkk) ltac:(wdj)) as R32b.
  change [C8 (wz (FR + 1072)); C8 (wz FR); C8 (wz P); C8 (wz N)]
    with ([C8 (wz (FR + 1072))] ++ [C8 (wz FR); C8 (wz P); C8 (wz N)]) in R56b.
  apply roc_app in R56b. destruct R56b as [R56c _].
Local Ltac sp_on ::= fail.
  pose proof (ws_plan_ao WA m m2 AM2 ltac:(wdj) PLC) as PLC2.
Local Ltac sp_on ::= idtac.
  pose proof PLC2 as (PSET2 & _).
  unfold U_rt_settings_decode.settings_cells in PSET2.
  change [C4 (wz (s_level (p_set pl))); C4 (wz (s_strategy (p_set pl))); C4 (wz (s_format (p_set pl)));
          C4 (wz (s_window (p_set pl))); C4 (wz (s_wbits (p_set pl))); C4 (wz (s_mem (p_set pl)));
          C4 (wz (s_iwbits (p_set pl)))]
    with ([C4 (wz (s_level (p_set pl)))] ++ [C4 (wz (s_strategy (p_set pl))); C4 (wz (s_format (p_set pl)));
          C4 (wz (s_window (p_set pl))); C4 (wz (s_wbits (p_set pl))); C4 (wz (s_mem (p_set pl)));
          C4 (wz (s_iwbits (p_set pl)))]) in PSET2.
  apply rwc_app in PSET2. destruct PSET2 as [[LVC _] _].
  assert (SH52 : rw_cells psegs m2 (shad FR + 52) [CB 1 (firstn 1 (skipn 52 m3a_sh_in))]).
  { eapply ao_carryK; [exact AM2e| exact (SHk 52%nat 1%nat ltac:(lia))| wkk| wdj]. }
  assert (X416b : rw_cells psegs m2 (FR + 416) [C8 x416]) by (eapply ao_carryK; [exact AM2e| exact X416'| wkk| wdj]).
  pose proof (L_mi _ _ _ _ _ _ _ (proj1 HB2)) as MI2.
  pose proof lma_w2_proof as W2. unfold lma_w2_stmt in W2.
  eapply implM_evt.
  { apply (W2 (wz lma_ret_m1) (wz wsSP) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c (wz FK)
             (wz SHB) (wz (FR + 32)) s8 (wz (FR + 448)) (wz FR) t3c t4c t5c t6c x416 Fc fcc m2 N P B (addr p)
             (s_level (p_set pl)) FR (firstn 1 (skipn 52 m3a_sh_in)));
      first [exact LENV| (rewrite US1; exact R56c)| (rewrite US1; exact R32b)| exact LVC| exact SH52| exact X416b|
             exact MI2| lia]. }
  intros ms5 (m3 & -> & DL3 & SZ3 & MU3 & WM3 & MI3).
  destruct (ws_write [(p, B)] st2 m2 m3 [(shad FR + 52, shad FR + 53)] [(FR + 416, FR + 424)] HB2 MU3 WM3 MI3
              ltac:(repeat constructor; cbn [fst snd]; lia) ltac:(repeat constructor; cbn [fst snd]; lia))
    as [HB3 AO3].
  pose proof (ao_carryK _ _ _ _ _ _ AO3 SL2 ltac:(wkk) ltac:(wdj)) as SL3.
  assert (AM3 : agree_outK WA wkept m m3) by (aostep AM2 AO3).
  (* the destination block across W2: LA7 (destLen's shadow byte) and the client separation (destLen) *)
  pose proof (ws_esp _ _ _ HB2) as ES2.
  pose proof (ws_cl_at _ _ _ HB2 (FR + 416) 8 ltac:(lia) ltac:(lia) ltac:(lia)) as CL416.
  pose proof (LA7 c st2 m2 [(p, B)] (wz wsSP) tp lo (FR + 416) 8 (FR + 416) ES2 CL416 ltac:(lia)) as A7.
  pose proof (L_csep c st2 m2 [(p, B)] (wz wsSP) tp lo (FR + 416) 8 ES2 CL416) as CS2.
  cbn [fp_of map fst snd] in A7, CS2. apply Forall_inv in A7. apply Forall_inv in CS2. cbn [fst snd] in A7, CS2.
  assert (DWR3 : wr_at psegs m3 (addr p) B) by (eapply wr_at_transport; [exact RWR| exact WM3]).
  assert (DBS3 : exists bs : list byte, Z.of_nat (length bs) = B /\ bytes_at psegs m3 (addr p) bs).
  { destruct RBS as (dbs & DBL & DBS). exists dbs. split; [exact DBL|].
Local Ltac sp_on ::= fail.
    eapply bytes_at_transport; [exact DBS| exact MU3|]. rewrite DBL. cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
Local Ltac sp_on ::= idtac.
  clear A7 CS2.
  pose proof (ws_in_frsh _ _ _ HB0) as INSH.
  assert (DAT3 : ro_cells psegs m3 P (map C1 rest)).
Local Ltac sp_on ::= fail.
  { eapply ws_dat_ao; [exact AM3| | exact DAT]. destruct INSH as [N0|IS]; [left; exact N0| right; wdj]. }
  (* compress2 *)
Local Ltac sp_on ::= idtac.
  pose proof HB3 as (_ & _ & _ & CL3 & AC3 & _).
  apply ws_ebind. eapply implM_mono.
  { apply (COMPRESS2 [] [] p B (FR + 416) P (s_level (p_set pl)) (map (fun b => bv_unsigned b) rest)); [| | | | ].
    - exact (ws_esp _ _ _ HB3).
    - cbv beta. rewrite !length_map. rewrite LENZ.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [exact DL3|].
      split; [lia|].
      split; [replace (FR + 416) with (FR + 8 * 52) by lia; Z.div_mod_to_equations; lia|].
      split; [exact (ws_cl_at _ _ _ HB3 (FR + 416) 8 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT3|].
      split; [apply ws_bytes_rng|].
      split; [split; [eapply L_cmono; [exact CL3| rewrite USP; lia]| pose proof (HCS RCCompress2); rewrite USP; lia]|].
      split; [exact LVR|]. split; [lia|]. split; [lia|]. split; [reflexivity|].
      split; [exact DWR3|]. split; [exact DBS3|].
      split; [eapply (acc_of_zshR m3 (FR + 416) 1); [lia| lia| apply ws_zsh1; rewrite S416; exact SZ3| lia| lia]|].
      split; [exact AC3|].
      eapply acc_in_owned; [exact LSO| exact (proj1 HB3)| left; reflexivity| lia| lia].
    - pose proof (HCS RCCompress2). rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM2. }
  intros [cret cb] st3 ms6 POST.
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m4 & -> & FRM3 & ENV4 & FRAME4 & KEEP4 & (RC0 & RCOK & DWR4 & DBS4)).
  cbv beta iota. apply ws_mchk. intros HC. subst cret. subst a0d.
  destruct (RCOK eq_refl) as (CBB & CBF & CBL & DL4).
Local Ltac sp_on ::= fail.
  destruct (ws_call [(p, B)] [(p, B)] st2 st3 m3 m4 [(FR + 416, FR + 416 + 8)] HB3 FRAME4 ENV4
              ltac:(repeat constructor; cbn [fst snd]; lia)
              ltac:(intros a Ha Hn; cbn [outside] in Hn; apply (ws_rwc_rw m4 (FR + 416) _ DL4);
                    cbn [cells_size csize]; lia)) as [HB4 AO4].
Local Ltac sp_on ::= idtac.
  pose proof (ao_carryK _ _ _ _ _ _ AO4 SL3 ltac:(wkk) ltac:(wdj)) as SL4.
  assert (AM4 : agree_outK WA wkept m m4) by (aostep AM3 AO4).
  assert (AW3_4 : agree_outK WE3 wkept m3 m4) by (eapply ws_ao_sub; [exact AO4| wsub]).
  rewrite ret_pc_even by (unfold lma_ret_c2; first [lia| reflexivity]).
  (* W3: on to malloc(n ? n : 1) *)
  pose proof lma_w3_proof as W3. unfold lma_w3_stmt in W3.
  eapply implM_evt.
  { apply (W3 (wz lma_ret_c2) (wz wsSP) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d (wz B) (wz (shad FR))
             (wz (FR + 416)) (wz SHB) (wz (FR + 32)) (wz (addr p)) (wz (FR + 448)) (wz FR) t3d t4d t5d t6d Fd fcd m4 N P FR);
      first [exact LENV| lia]. }
  intros ms7 ->.
  rewrite (ws_nb2z N HN).
  apply ws_xmalloc.
  set (n' := if N =? 0 then 1 else N) in *.
Local Ltac sp_on ::= fail.
  assert (Hn' : 0 < n' < 2 ^ 32) by (unfold n'; destruct (Z.eqb_spec N 0); lia).
Local Ltac sp_on ::= idtac.
  eapply implM_mono.
  { apply (MALLOC [(p, B)] n' ltac:(unfold RT_MALLOC_MAX, n'; destruct (Z.eqb_spec N 0); lia)); [| | | | ].
    - exact (ws_esp _ _ _ HB4).
    - reflexivity.
    - pose proof (HCS RCMalloc). rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM3. }
  intros [q|] st4 ms8 POST; [| exact I].
  destruct POST as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m5 & -> & FRM4 & ENV5 & FRAME5 & KEEP5 & (RQ0 & RQP & RQB & RQW & RQS & RQD)).
  subst a0e.
  destruct (ws_call [(p, B)] [(q, n'); (p, B)] st3 st4 m4 m5 [] HB4 FRAME5 ENV5 (Forall_nil _)
              ltac:(intros a Ha Hn; exfalso; apply Hn; exact I)) as [HB5 AO5].
  pose proof (ao_carryK _ _ _ _ _ _ AO5 SL4 ltac:(wkk) ltac:(wdj)) as SL5.
  assert (AM5 : agree_outK WA wkept m m5) by (aostep AM4 AO5).
  assert (AW3_5 : agree_outK WE3 wkept m3 m5) by (aostep AW3_4 AO5).
  assert (AW4_5 : agree_outK WE4 wkept m4 m5) by (eapply ws_ao_sub; [exact AO5| wsub]).
  rewrite ret_pc_even by (unfold lma_ret_m2; first [lia| reflexivity]).
  (* W4: dlen := n, slen := the compressed length (their shadow bytes cleared), on to uncompress2 *)
  assert (SH56 : rw_cells psegs m5 (shad FR + 56) [CB 1 (firstn 1 (skipn 56 m3a_sh_in))]).
Local Ltac sp_on ::= fail.
  { eapply ao_carryK; [exact AM5| exact (SHk 56%nat 1%nat ltac:(lia))| wkk| wdj]. }
Local Ltac sp_on ::= idtac.
  assert (SH60 : rw_cells psegs m5 (shad FR + 60) [CB 1 (firstn 1 (skipn 60 m3a_sh_in))]).
Local Ltac sp_on ::= fail.
  { eapply ao_carryK; [exact AM5| exact (SHk 60%nat 1%nat ltac:(lia))| wkk| wdj]. }
  assert (X448b : rw_cells psegs m5 (FR + 448) [C8 x448]) by (eapply ao_carryK; [exact AM5| exact X448'| wkk| wdj]).
  assert (X480b : rw_cells psegs m5 (FR + 480) [C8 x480]) by (eapply ao_carryK; [exact AM5| exact X480'| wkk| wdj]).
  assert (DL5 : rw_cells psegs m5 (FR + 416) [C8 (wz (Z.of_nat (length cb)))])
    by (eapply ao_carryK; [exact AW4_5| exact DL4| wkk| wdj]).
Local Ltac sp_on ::= idtac.
  pose proof (L_mi _ _ _ _ _ _ _ (proj1 HB5)) as MI5.
  pose proof (ws_ao_ro _ _ _ _ _ _ AM5 R40 ltac:(wkk) ltac:(wdj)) as R40e.
  pose proof lma_w4_proof as W4. unfold lma_w4_stmt in W4.
  eapply implM_evt.
  { apply (W4 (wz lma_ret_m2) (wz wsSP) gp tp t0e t1e t2e sp0 (wz S1) a1e a2e a3e a4e a5e a6e a7e (wz B) (wz SHB)
             (wz (FR + 32)) (wz FR) t3e t4e t5e t6e x448 x480 Fe fce m5 N P (addr p) (addr q) (Z.of_nat (length cb)) FR
             (firstn 1 (skipn 56 m3a_sh_in)) (firstn 1 (skipn 60 m3a_sh_in)));
      first [exact LENV| (rewrite US1; exact R40e)| exact SH56| exact SH60| exact X448b| exact X480b| exact DL5|
             exact MI5| lia]. }
  intros ms9 (m6 & -> & DLa6 & DLb6 & DL6 & SZ56 & SZ60 & MU6 & WM6 & MI6).
  assert (MU6' : munch ([(shad FR + 56, shad FR + 57); (shad FR + 60, shad FR + 61)]
                        ++ [(FR + 448, FR + 456); (FR + 480, FR + 488)]) m5 m6).
  { eapply munch_weaken; [| exact MU6]. intros x Hx. cbn [app outside] in Hx |- *. repeat split; try exact I; lia. }
  destruct (ws_write [(q, n'); (p, B)] st4 m5 m6 _ _ HB5 MU6' WM6 MI6
              ltac:(repeat constructor; cbn [fst snd]; lia) ltac:(repeat constructor; cbn [fst snd]; lia))
    as [HB6 AO6].
  pose proof (ao_carryK _ _ _ _ _ _ AO6 SL5 ltac:(wkk) ltac:(wdj)) as SL6.
  assert (AMB6 : agree_outK WB wkept m m6).
  { eapply ws_ao_tr; [eapply ws_ao_sub; [exact AM5| wsub]| eapply ws_ao_sub; [exact AO6| wsub]]. }
  assert (AW3_6 : agree_outK WE3 wkept m3 m6) by (aostep AW3_5 AO6).
  assert (AW4_6 : agree_outK WE4 wkept m4 m6).
  { eapply ws_ao_tr; [exact AW4_5|]. eapply ws_ao_sub; [exact AO6|]. intros x H. unfold WE4, WEsh in H.
    cbn [app outside] in H |- *. repeat split; try exact I.
    all: lia. }
  (* the compressed block in its malloc'd block: kept by malloc, missed by W4 (LA7, client separation) *)
  pose proof (ws_esp _ _ _ HB5) as ES5.
  pose proof (ws_cl_at _ _ _ HB5 (FR + 448) 40 ltac:(lia) ltac:(lia) ltac:(lia)) as CL448.
  pose proof (LA7 c st4 m5 [(q, n'); (p, B)] (wz wsSP) tp lo (FR + 448) 40 (FR + 448) ES5 CL448 ltac:(lia)) as A7a.
  pose proof (LA7 c st4 m5 [(q, n'); (p, B)] (wz wsSP) tp lo (FR + 448) 40 (FR + 480) ES5 CL448 ltac:(lia)) as A7b.
  pose proof (L_csep c st4 m5 [(q, n'); (p, B)] (wz wsSP) tp lo (FR + 448) 40 ES5 CL448) as CS5.
  cbn [fp_of map fst snd] in A7a, A7b, CS5.
  pose proof (Forall_inv A7a) as A7aq. pose proof (Forall_inv A7b) as A7bq. pose proof (Forall_inv CS5) as CS5q.
  cbn [fst snd] in A7aq, A7bq, CS5q.
  apply Forall_inv_tail in A7a. apply Forall_inv in A7a. apply Forall_inv_tail in A7b. apply Forall_inv in A7b.
  apply Forall_inv_tail in CS5. apply Forall_inv in CS5. cbn [fst snd] in A7a, A7b, CS5.
  (* r7 (RtM2DefsA's four facts for uncompress2): both blocks writable and holding bytes at its call *)
  assert (QW6 : wr_at psegs m6 (addr q) n') by (eapply wr_at_transport; [exact RQW| exact WM6]).
  assert (QB6 : exists bs : list byte, Z.of_nat (length bs) = n' /\ bytes_at psegs m6 (addr q) bs).
  { destruct RQS as (qbs & QL & QB). exists qbs. split; [exact QL|].
    eapply bytes_at_transport; [exact QB| exact MU6|]. rewrite QL. cbn [disjoint_from].
    clear - A7aq A7bq CS5q S448 S480. repeat split; try exact I; lia. }
  assert (PW6 : wr_at psegs m6 (addr p) B).
  { eapply wr_at_transport; [| exact WM6].
    eapply (wr_at_keeps_rA _ m4 m5 (addr p) B (addr p) (addr p + B) KEEP5); [left; reflexivity| lia| lia| exact DWR4]. }
  assert (PB6 : exists bs : list byte, Z.of_nat (length bs) = B /\ bytes_at psegs m6 (addr p) bs).
  { destruct DBS4 as (pbs & PL4 & PB4). exists pbs. split; [exact PL4|].
    assert (PB5 : bytes_at psegs m5 (addr p) pbs).
    { eapply bytes_at_agree; [exact PB4|].
      eapply keeps_agree_iv; [exact KEEP5| left; reflexivity| cbn [fst snd]; lia| cbn [fst snd]; lia]. }
    eapply bytes_at_transport; [exact PB5| exact MU6|]. rewrite PL4. cbn [disjoint_from].
    clear - A7a A7b CS5 S448 S480. repeat split; try exact I; lia. }
  assert (CBB6 : bytes_at psegs m6 (addr p) (zbytes cb)).
  { assert (CBB5 : bytes_at psegs m5 (addr p) (zbytes cb)).
    { eapply bytes_at_agree; [exact CBB|]. eapply keeps_agree_iv; [exact KEEP5| left; reflexivity| cbn; lia|].
      cbn [fst snd]. unfold zbytes. rewrite length_map. lia. }
    eapply bytes_at_transport; [exact CBB5| exact MU6|]. unfold zbytes. rewrite length_map.
    cbn [disjoint_from]. clear - A7a A7b CS5 S448 S480 CBL. repeat split; try exact I; lia. }
  (* the apartness disjunctions are used up: drop them, so the later lia calls stay quick *)
  clear A7a A7b A7aq A7bq CS5 CS5q.
  (* uncompress2 *)
  pose proof HB6 as (_ & _ & _ & CL6 & AC6 & _).
  apply ws_ebind. eapply implM_mono.
  { apply (UNCOMPRESS2 [] [] [] q p n' B N (FR + 448) (FR + 480) cb); [| | | | ].
    - exact (ws_esp _ _ _ HB6).
    - cbv beta.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact DLa6|]. split; [exact DLb6|]. split; [lia|]. split; [lia|].
      split; [replace (FR + 448) with (FR + 8 * 56) by lia; Z.div_mod_to_equations; lia|].
      split; [replace (FR + 480) with (FR + 8 * 60) by lia; Z.div_mod_to_equations; lia|].
      split; [exact (ws_cl_at _ _ _ HB6 (FR + 448) 8 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [exact (ws_cl_at _ _ _ HB6 (FR + 480) 8 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [exact CBB6|]. split; [exact CBF|]. split; [lia|]. split; [lia|]. split; [reflexivity|].
      split; [eapply (acc_of_zshR m6 (FR + 448) 1); [lia| lia| apply ws_zsh1; rewrite S448; exact SZ56| lia| lia]|].
      split; [eapply (acc_of_zshR m6 (FR + 480) 1); [lia| lia| apply ws_zsh1; rewrite S480; exact SZ60| lia| lia]|].
      split; [eapply acc_in_owned; [exact LSO| exact (proj1 HB6)| left; reflexivity| lia| lia]|].
      split; [eapply acc_in_owned; [exact LSO| exact (proj1 HB6)| right; left; reflexivity| lia| lia]|].
      split; [lia|]. split; [lia|]. split; [split; [exact QW6| exact QB6]| split; [exact PW6| exact PB6]].
    - pose proof (HCS RCUncompress2). rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM4. }
  intros [[uret outb] slen] st5 ms10 POST.
  destruct POST as (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & Ff & fcf
                    & m7 & -> & FRM5 & ENV7 & FRAME7 & KEEP7 & (RU0 & RUOK)).
  cbv beta iota. apply ws_mchk. intros HU. subst uret. subst a0f.
  destruct (RUOK eq_refl) as (OB & OBF & OBL & DLa7 & DLb7).
  destruct ((rlen outb =? N) && (slen =? rlen cb)) eqn:CHK; cbn [negb]; [| apply ws_eabort].
  apply andb_prop in CHK. destruct CHK as [CK1 CK2]. apply Z.eqb_eq in CK1. apply Z.eqb_eq in CK2.
  unfold rlen in CK1, CK2.
Local Ltac sp_on ::= fail.
  destruct (ws_call [(q, n'); (p, B)] [(q, n'); (p, B)] st4 st5 m6 m7 [(FR + 448, FR + 448 + 8); (FR + 480, FR + 480 + 8)]
              HB6 FRAME7 ENV7 ltac:(repeat constructor; cbn [fst snd]; lia)
              ltac:(intros a Ha Hn; cbn [outside] in Hn;
                    destruct (Z_lt_le_dec a (FR + 456));
                    [apply (ws_rwc_rw m7 (FR + 448) _ DLa7)| apply (ws_rwc_rw m7 (FR + 480) _ DLb7)];
                    cbn [cells_size csize]; lia)) as [HB7 AO7].
Local Ltac sp_on ::= idtac.
  pose proof (ao_carryK _ _ _ _ _ _ AO7 SL6 ltac:(wkk) ltac:(wdj)) as SL7.
  assert (AMB7 : agree_outK WB wkept m m7) by (aostep AMB6 AO7).
  pose proof (ws_ao_ro _ _ _ _ _ _ AMB7 R40 ltac:(wkk) ltac:(wdj)) as R40g.
  assert (AW3_7 : agree_outK WE3 wkept m3 m7) by (aostep AW3_6 AO7).
  assert (AW4_7 : agree_outK WE4 wkept m4 m7) by (aostep AW4_6 AO7).
  assert (AW6_7 : agree_outK WE6 wkept m6 m7) by (eapply ws_ao_sub; [exact AO7| wsub]).
  rewrite ret_pc_even by (unfold lma_ret_u2; first [lia| reflexivity]).
  (* the lengths, as W5's checks read them *)
  assert (C448 : ro_cells psegs m7 (FR + 448) [C8 (wz N)]) by (rewrite <- CK1; exact (proj1 DLa7)).
  assert (C480 : ro_cells psegs m7 (FR + 480) [C8 (wz (Z.of_nat (length cb)))]) by (rewrite <- CK2; exact (proj1 DLb7)).
Local Ltac sp_on ::= fail.
  assert (C416 : ro_cells psegs m7 (FR + 416) [C8 (wz (Z.of_nat (length cb)))])
    by (exact (proj1 (ao_carryK _ _ _ _ _ _ AW4_7 DL4 ltac:(wkk) ltac:(wdj)))).
  (* the two frees and the walk to run_init's call, shared by both branches below *)
Local Ltac sp_on ::= idtac.
  assert (TAIL : forall (t0x t1x t2x a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x s7x : word) (Fx : bvmap 5 word)
            (fcx : bv 32) (mx : mem) (sx : St),
            s7x = wz N -> hbA [(q, n'); (p, B)] sx mx -> frm0 fcx ->
            agree_outK WB wkept m mx -> agree_outK WE3 wkept m3 mx -> agree_outK WE4 wkept m4 mx ->
            agree_outK WE6 wkept m6 mx -> agree_outK WEsh wkept m7 mx -> rw_cells psegs mx S1 [C8 (wz FK)] ->
            implM psegs (e_bind e (e_free e q) (fun _ => e_free e p)) sx
              (fun _ s' ms' => evt psegs (ri_preA env frame client ffr ffrel ffcells ffheld c s00 m00 sp0 gp tp lo pl P N rest sv s') ms')
              (MS (mkR (wz lma_ret_f1) (wz wsSP) gp tp t0x t1x t2x sp0 (wz S1) (wz (addr q)) a1x a2x a3x a4x a5x a6x a7x
                       (wz (addr q)) (wz (shad FR)) (wz (FR + 416)) (wz SHB) (wz (FR + 32)) s7x (wz (addr p)) (wz P)
                       (wz (FR + 448)) (wz FR) t3x t4x t5x t6x)
                  Fx (wz lma_free) fcx None mx (seg_rom psegs))).
  { intros until sx. intros HS7 HBx FRMx AMx AW3x AW4x AW6x AW7x C0x. subst s7x.
    apply ws_ebind. eapply implM_mono.
    { apply (FREE [] [(p, B)] q n'); [| | | | ].
      - exact (ws_esp _ _ _ HBx).
      - reflexivity.
      - pose proof (HCS RCFree). rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRMx. }
    intros [] sy msy POST.
    destruct POST as (t0y & t1y & t2y & a0y & a1y & a2y & a3y & a4y & a5y & a6y & a7y & t3y & t4y & t5y & t6y & Fy & fcy
                      & my & -> & FRMy & ENVy & FRAMEy & KEEPy & _).
    destruct (ws_call [(q, n'); (p, B)] [(p, B)] sx sy mx my [] HBx FRAMEy ENVy (Forall_nil _)
                ltac:(intros a Ha Hn; exfalso; apply Hn; exact I)) as [HBy AOy].
    pose proof (ao_carryK _ _ _ _ _ _ AOy C0x ltac:(wkk) ltac:(wdj)) as Cy.
    rewrite ret_pc_even by (unfold lma_ret_f1; first [lia| reflexivity]).
    pose proof lma_w7_proof as W7. unfold lma_w7_stmt in W7.
    eapply implM_evt.
    { apply (W7 (wz lma_ret_f1) (wz wsSP) gp tp t0y t1y t2y sp0 (wz S1) a0y a1y a2y a3y a4y a5y a6y a7y (wz (addr q))
               (wz (shad FR)) (wz (FR + 416)) (wz SHB) (wz (FR + 32)) (wz N) (wz P) (wz (FR + 448)) (wz FR)
               t3y t4y t5y t6y Fy fcy my (addr p)). }
    intros msz ->.
    eapply implM_mono.
    { apply (FREE [] [] p B); [| | | | ].
      - exact (ws_esp _ _ _ HBy).
      - reflexivity.
      - pose proof (HCS RCFree). rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRMy. }
    intros [] sz msz POST.
    destruct POST as (t0z & t1z & t2z & a0z & a1z & a2z & a3z & a4z & a5z & a6z & a7z & t3z & t4z & t5z & t6z & Fz & fcz
                      & mz & -> & FRMz & ENVz & FRAMEz & KEEPz & _).
    destruct (ws_call [(p, B)] [] sy sz my mz [] HBy FRAMEz ENVz (Forall_nil _)
                ltac:(intros a Ha Hn; exfalso; apply Hn; exact I)) as [HBz AOz].
    pose proof (ao_carryK _ _ _ _ _ _ AOz Cy ltac:(wkk) ltac:(wdj)) as Cz.
    assert (AMy : agree_outK WB wkept m my) by (aostep AMx AOy).
    assert (AMz : agree_outK WB wkept m mz) by (aostep AMy AOz).
    assert (AW3y : agree_outK WE3 wkept m3 my) by (aostep AW3x AOy).
    assert (AW3z : agree_outK WE3 wkept m3 mz) by (aostep AW3y AOz).
    assert (AW6y : agree_outK WE6 wkept m6 my) by (aostep AW6x AOy).
    assert (AW6z : agree_outK WE6 wkept m6 mz) by (aostep AW6y AOz).
    assert (AW4y : agree_outK WE4 wkept m4 my) by (aostep AW4x AOy).
    assert (AW4z : agree_outK WE4 wkept m4 mz) by (aostep AW4y AOz).
    assert (AW7y : agree_outK WEsh wkept m7 my) by (aostep AW7x AOy).
    assert (AW7z : agree_outK WEsh wkept m7 mz) by (aostep AW7y AOz).
    rewrite ret_pc_even by (unfold lma_ret_f2; first [lia| reflexivity]).
    (* W8: destLen's, dlen's and slen's shadow bytes poisoned again, the run's 40 cleared; on to run_init *)
    pose proof (ws_ao_ro _ _ _ _ _ _ AMz R56 ltac:(wkk) ltac:(wdj)) as R56z.
    pose proof (ao_carryK _ _ _ _ _ _ AMz T40 ltac:(wkk) ltac:(wdj)) as T40z.
    change [C8 (wz (FR + 1072)); C8 (wz FR); C8 (wz P); C8 (wz N)]
      with ([C8 (wz (FR + 1072))] ++ [C8 (wz FR); C8 (wz P); C8 (wz N)]) in R56z.
    apply roc_app in R56z. destruct R56z as [R56w _].
    assert (SH4z : rw_cells psegs mz (shad FR + 4) [CB 40 (firstn 40 (skipn 4 m3a_sh_in))]).
Local Ltac sp_on ::= fail.
    { eapply ao_carryK; [exact AMz| exact (SHk 4%nat 40%nat ltac:(lia))| wkk| wdj]. }
    assert (SZ52z : rw_cells psegs mz (shad FR + 52) [CB 1 [Z_to_bv 8 0]])
      by (eapply ao_carryK; [exact AW3z| exact SZ3| wkk| wdj]).
    assert (SZ56z : rw_cells psegs mz (shad FR + 56) [CB 1 [Z_to_bv 8 0]])
      by (eapply ao_carryK; [exact AW6z| exact SZ56| wkk| wdj]).
    assert (SZ60z : rw_cells psegs mz (shad FR + 60) [CB 1 [Z_to_bv 8 0]])
      by (eapply ao_carryK; [exact AW6z| exact SZ60| wkk| wdj]).
Local Ltac sp_on ::= idtac.
    pose proof (L_mi _ _ _ _ _ _ _ (proj1 HBz)) as MIz.
    pose proof lma_w8_proof as W8. unfold lma_w8_stmt in W8.
    eapply evt_mono.
    { apply (W8 (wz lma_ret_f2) (wz wsSP) gp tp t0z t1z t2z sp0 (wz S1) a0z a1z a2z a3z a4z a5z a6z a7z (wz (addr q))
               (wz (FR + 416)) (wz SHB) (wz N) (wz (addr p)) (wz P) (wz (FR + 448)) t3z t4z t5z t6z (wz FK) (wz (FR + 480))
               Fz fcz mz FR (firstn 40 (skipn 4 m3a_sh_in)) [Z_to_bv 8 0] [Z_to_bv 8 0] [Z_to_bv 8 0]);
        first [exact LENV| (rewrite US1; exact R56w)| (rewrite US1; destruct Cz as [Czr _]; exact Czr)|
               (rewrite US1; exact T40z)| exact SH4z| exact SZ52z| exact SZ56z| exact SZ60z| exact MIz]. }
    intros ms' (mf & -> & SZr & S52f & S56f & S60f & C40f & MU8 & WM8 & MI8).
    (* v6: the write, as the frame's shadow then the local at S1 + 40 *)
    assert (MU8' : munch ([(shad FR + 52, shad FR + 53); (shad FR + 56, shad FR + 57); (shad FR + 60, shad FR + 61);
                           (shad FR + 4, shad FR + 44)] ++ [(S1 + 40, S1 + 48)]) mz mf).
    { eapply munch_weaken; [| exact MU8]. rewrite US1. intros x Hx. cbn [app outside] in Hx |- *.
      repeat split; try exact I; lia. }
    destruct (pca_munch_split _ _ mz mf MU8' WM8 MIz MI8) as (mh & MUh1 & MUh2 & WMh1 & WMh2 & MIh).
    destruct (ws_write [] sz mz mh [(shad FR + 52, shad FR + 53); (shad FR + 56, shad FR + 57);
                                    (shad FR + 60, shad FR + 61); (shad FR + 4, shad FR + 44)] [] HBz
                ltac:(rewrite app_nil_r; exact MUh1) WMh1 MIh ltac:(repeat constructor; cbn [fst snd]; lia) (Forall_nil _))
      as [HBh AOh].
    destruct (ws_local [] sz mh mf [(S1 + 40, S1 + 48)] HBh MUh2 WMh2 MI8 ltac:(repeat constructor; cbn [fst snd]; lia))
      as [HBf AOf2].
    pose proof (ao_carryK _ _ _ _ _ _ AOh Cz ltac:(wkk) ltac:(wdj)) as Ch.
    pose proof (ao_carryK _ _ _ _ _ _ AOf2 Ch ltac:(wkk) ltac:(wdj)) as Cf.
    assert (AMf : agree_outK WE0 wkept m mf).
    { eapply ws_ao_tr; [eapply ws_ao_sub; [exact AMz| wsub]|].
      eapply ws_ao_tr; [eapply ws_ao_sub; [exact AOh| wsub]| eapply ws_ao_sub; [exact AOf2| wsub]]. }
    assert (AW4f : agree_outK WE4 wkept m4 mf).
    { eapply ws_ao_tr; [exact AW4z|].
      eapply ws_ao_tr; [eapply ws_ao_sub; [exact AOh| wsub]| eapply ws_ao_sub; [exact AOf2| wsub]]. }
    assert (AW7f : agree_outK WEsh wkept m7 mf).
    { eapply ws_ao_tr; [exact AW7z|].
      eapply ws_ao_tr; [eapply ws_ao_sub; [exact AOh| wsub]| eapply ws_ao_sub; [exact AOf2| wsub]]. }
    pose proof HBf as (Ef & FRAf & ZFf & CLf & ACf & ARMf & HLDf).
    (* the frame's header block at the call: the pieces kept since the dispatch, destLen from compress2, dlen and slen
       from uncompress2 *)
Local Ltac sp_on ::= fail.
    assert (HDR0f : rw_cells psegs mf FR [C8 (wz 0x41b58ab3); C8 (wz m3a_desc); C8 (wz m3a_entry_pc)])
      by (eapply ao_carryK; [exact AMf| exact HDR0| wkk| wdj]).
    assert (JF1f : rw_cells psegs mf (FR + 24) [CB 392 (firstn 392 (skipn 0 jf))])
      by (eapply ao_carryK; [exact AMf| exact JF1| wkk| wdj]).
    assert (JF2f : rw_cells psegs mf (FR + 424) [CB 24 (firstn 24 (skipn 400 jf))])
      by (eapply ao_carryK; [exact AMf| exact JF2| wkk| wdj]).
    assert (JF3f : rw_cells psegs mf (FR + 456) [CB 24 (firstn 24 (skipn 432 jf))])
      by (eapply ao_carryK; [exact AMf| exact JF3| wkk| wdj]).
    assert (JF4f : rw_cells psegs mf (FR + 488) [CB 584 (firstn 584 (skipn 464 jf))])
      by (eapply ao_carryK; [exact AMf| exact JF4| wkk| wdj]).
    assert (DL4f : rw_cells psegs mf (FR + 416) [C8 (wz (Z.of_nat (length cb)))])
      by (eapply ao_carryK; [exact AW4f| exact DL4| wkk| wdj]).
    assert (DLaf : rw_cells psegs mf (FR + 448) [C8 (wz (Z.of_nat (length outb)))])
      by (eapply ao_carryK; [exact AW7f| exact DLa7| wkk| wdj]).
    assert (DLbf : rw_cells psegs mf (FR + 480) [C8 (wz slen)])
      by (eapply ao_carryK; [exact AW7f| exact DLb7| wkk| wdj]).
Local Ltac sp_on ::= idtac.
    set (mid := [CB 392 (firstn 392 (skipn 0 jf)); C8 (wz (Z.of_nat (length cb))); CB 24 (firstn 24 (skipn 400 jf));
                 C8 (wz (Z.of_nat (length outb))); CB 24 (firstn 24 (skipn 432 jf)); C8 (wz slen);
                 CB 584 (firstn 584 (skipn 464 jf))]).
    assert (MID : rw_cells psegs mf (FR + 24) mid).
    { unfold mid.
      apply (ws_cons _ _ (FR + 416)); [exact JF1f| cbn [csize]; lia|].
      apply (ws_cons _ _ (FR + 424)); [exact DL4f| cbn [csize]; lia|].
      apply (ws_cons _ _ (FR + 448)); [exact JF2f| cbn [csize]; lia|].
      apply (ws_cons _ _ (FR + 456)); [exact DLaf| cbn [csize]; lia|].
      apply (ws_cons _ _ (FR + 480)); [exact JF3f| cbn [csize]; lia|].
      apply (ws_cons _ _ (FR + 488)); [exact DLbf| cbn [csize]; lia|].
      exact JF4f. }
    assert (HDRf : rw_cells psegs mf FR ([C8 (wz 0x41b58ab3); C8 (wz m3a_desc); C8 (wz m3a_entry_pc)]
                                         ++ [CB 1048 (cells_bytes mid)])).
    { apply (rw_cells_merge psegs mf FR [C8 (wz 0x41b58ab3); C8 (wz m3a_desc); C8 (wz m3a_entry_pc)] mid []).
      rewrite app_nil_r. eapply rwc_join; [exact HDR0f| exact MID| cbn [cells_size csize]; lia]. }
    (* the frame's 195 shadow bytes at the call *)
    assert (SH175 : rw_cells psegs mf (shad FR) (firstn 195 m3a_sh_run)).
    { rewrite ws_run_eq.
      assert (P0 : rw_cells psegs mf (shad FR) (map C1 (firstn 4 (skipn 0 m3a_sh_in)))).
Local Ltac sp_on ::= fail.
      { apply (ws_cb_c1 _ _ 4). eapply ao_carryK; [exact AMf| eapply rwc_eq; [exact (SHk 0%nat 4%nat ltac:(lia))| lia]|
                                                   wkk| wdj]. }
Local Ltac sp_on ::= idtac.
      assert (P44 : rw_cells psegs mf (shad FR + 44) (map C1 (firstn 8 (skipn 44 m3a_sh_in)))).
Local Ltac sp_on ::= fail.
      { apply (ws_cb_c1 _ _ 8). eapply ao_carryK; [exact AMf| exact (SHk 44%nat 8%nat ltac:(lia))| wkk| wdj]. }
Local Ltac sp_on ::= idtac.
      assert (P53 : rw_cells psegs mf (shad FR + 53) (map C1 (firstn 3 (skipn 53 m3a_sh_in)))).
Local Ltac sp_on ::= fail.
      { apply (ws_cb_c1 _ _ 3). eapply ao_carryK; [exact AMf| exact (SHk 53%nat 3%nat ltac:(lia))| wkk| wdj]. }
Local Ltac sp_on ::= idtac.
      assert (P57 : rw_cells psegs mf (shad FR + 57) (map C1 (firstn 3 (skipn 57 m3a_sh_in)))).
Local Ltac sp_on ::= fail.
      { apply (ws_cb_c1 _ _ 3). eapply ao_carryK; [exact AMf| exact (SHk 57%nat 3%nat ltac:(lia))| wkk| wdj]. }
Local Ltac sp_on ::= idtac.
      assert (P61 : rw_cells psegs mf (shad FR + 61) (map C1 (firstn 134 (skipn 61 m3a_sh_in)))).
Local Ltac sp_on ::= fail.
      { apply (ws_cb_c1 _ _ 134). eapply ao_carryK; [exact AMf| exact (SHk 61%nat 134%nat ltac:(lia))| wkk| wdj]. }
Local Ltac sp_on ::= idtac.
      pose proof (ws_cb_c1 _ _ _ _ SZr) as P4.
      pose proof (ws_cb_c1 _ _ _ _ S52f) as P52. rewrite (ws_b248 52%nat ltac:(lia)) in P52.
      pose proof (ws_cb_c1 _ _ _ _ S56f) as P56. rewrite (ws_b248 56%nat ltac:(lia)) in P56.
      pose proof (ws_cb_c1 _ _ _ _ S60f) as P60. rewrite (ws_b248 60%nat ltac:(lia)) in P60.
      apply (ws_c1_join _ _ (shad FR + 4)); [exact P0| rewrite ws_lfs by lia; lia|].
      apply (ws_c1_join _ _ (shad FR + 44)); [exact P4| rewrite repeat_length; lia|].
      apply (ws_c1_join _ _ (shad FR + 52)); [exact P44| rewrite ws_lfs by lia; lia|].
      apply (ws_c1_join _ _ (shad FR + 53)); [exact P52| cbn [length]; lia|].
      apply (ws_c1_join _ _ (shad FR + 56)); [exact P53| rewrite ws_lfs by lia; lia|].
      apply (ws_c1_join _ _ (shad FR + 57)); [exact P56| cbn [length]; lia|].
      apply (ws_c1_join _ _ (shad FR + 60)); [exact P57| rewrite ws_lfs by lia; lia|].
      apply (ws_c1_join _ _ (shad FR + 61)); [exact P60| cbn [length]; lia|].
      exact P61. }
    unfold ri_preA.
    exists t0z, t1z, t2z, a2z, a3z, a4z, a5z, a6z, a7z, (wz (addr q)), (wz (addr p)), (wz (FR + 448)),
      t3z, t4z, t5z, t6z, Fz, fcz, mf, S1, FR, FK, (le8 (wz FK)), jg, (cells_bytes mid), jt.
    cbv zeta. change (if FK =? 0 then FR else S1) with wsSP.
    split; [reflexivity|].
    split; [exact FRMz|]. split; [exact HS1|]. split; [exact HLOS|]. split; [exact HGEO|].
    split; [destruct ARMf as [(K0 & EFR)|R];
            [left; split; [exact K0| split; [exact EFR| exact (HREL K0)]]| right; exact R]|].
    split.
    { apply wa_top_join.
      - exact (wa_c8_cb mf S1 (wz FK) Cf).
      - eapply ao_carryK; [exact AMf| exact T8| wkk| wdj].
      - eapply ao_carryK; [exact AMf| exact T32| wkk| wdj].
      - rewrite US1 in C40f. exact C40f.
      - eapply ao_carryK; [exact AMf| exact T48| wkk| wdj]. }
    split; [exact HDRf|].
Local Ltac sp_on ::= fail.
    split; [exact (ws_plan_ao WE0 m mf AMf ltac:(wdj) PLC)|].
    split; [eapply ao_carryK; [exact AMf| exact TL| wkk| wdj]|].
Local Ltac sp_on ::= idtac.
    split; [exact SH175|].
    split.
    { intros K0. rewrite ws_run_last. apply (ws_cb_c1 _ _ 1).
Local Ltac sp_on ::= fail.
      eapply ao_carryK; [exact AMf| exact (SHk 195%nat 1%nat ltac:(lia))| wkk| wdj]. }
    split; [eapply ws_dat_ao; [exact AMf| | exact DAT]; destruct INSH as [N0|IS]; [left; exact N0| right; wdj]|].
Local Ltac sp_on ::= idtac.
    split; [exact HLEN|]. split; [exact HP|]. split; [exact HN|]. split; [exact HPN|].
    split; [exact ACf|]. split; [exact CLf|]. split; [exact Ef|]. split; [exact FRAf|]. split; [exact ZFf|].
    split; [exact (proj1 (stk_split psegs mf lo wsSP (bv_unsigned sp0) (L_stk _ _ _ _ _ _ _ Ef) ltac:(lia)))|].
    (* r12: the slot held, from the walk's invariant *)
    split; [exact (L_mi _ _ _ _ _ _ _ Ef)|]. split; [exact HLDf|]. destruct Cf as [Cfr _]. exact Cfr. }
  assert (AW7_7 : agree_outK WEsh wkept m7 m7) by apply ws_ao_refl.
  destruct (Z.eqb_spec N 0) as [HN0|HN0].
  - (* no data: nothing to compare (W5z) *)
    cbn [orb negb].
    rewrite HN0 in C448.
    pose proof lma_w5z_proof as W5Z. unfold lma_w5z_stmt in W5Z.
    replace (wz N) with (wz 0) by (rewrite HN0; reflexivity).
    eapply implM_evt.
    { apply (W5Z (wz lma_ret_u2) (wz wsSP) gp tp t0f t1f t2f sp0 (wz S1) a1f a2f a3f a4f a5f a6f a7f (wz (shad FR))
               (wz SHB) (wz (FR + 32)) (wz (addr p)) (wz FR) t3f t4f t5f t6f Ff fcf m7 P (addr q) (Z.of_nat (length cb)) FR);
        first [exact LENV| (rewrite US1; exact R40g)| exact C448| exact C480| exact C416| lia]. }
    intros ms11 ->.
    eapply (TAIL _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wz 0));
      [rewrite HN0; reflexivity| exact HB7| exact FRM5| exact AMB7| exact AW3_7| exact AW4_7| exact AW6_7| exact AW7_7|
       exact SL7].
  - (* compare the round trip with the data (W5c, memcmp, W6) *)
    cbn [orb].
    destruct (leqb outb (map (fun b => bv_unsigned b) rest)) eqn:LQ; cbn [negb]; [| apply ws_eabort].
    unfold leqb in LQ. destruct (list_eq_dec Z.eq_dec outb (map (fun b => bv_unsigned b) rest)) as [EQ|NE];
      [| discriminate].
    assert (DAT7 : ro_cells psegs m7 P (map C1 rest)).
Local Ltac sp_on ::= fail.
    { eapply ws_dat_ao; [exact AMB7| | exact DAT]. destruct INSH as [N0|IS]; [left; exact N0| right; wdj]. }
Local Ltac sp_on ::= idtac.
    pose proof lma_w5c_proof as W5C. unfold lma_w5c_stmt in W5C.
    eapply implM_evt.
    { apply (W5C (wz lma_ret_u2) (wz wsSP) gp tp t0f t1f t2f sp0 (wz S1) a1f a2f a3f a4f a5f a6f a7f (wz (shad FR))
               (wz SHB) (wz (FR + 32)) (wz (addr p)) (wz FR) t3f t4f t5f t6f Ff fcf m7 N P (addr q) (Z.of_nat (length cb)) FR);
        first [exact LENV| (rewrite US1; exact R40g)| exact C448| exact C480| exact C416| lia]. }
    intros ms11 ->.
    apply ws_tt. apply ws_bind'. eapply implM_mono.
    { apply (MEMCMP [(q, n'); (p, B)] (addr q) P outb (map (fun b => bv_unsigned b) rest)
               ltac:(rewrite length_map; lia)); [| | | | ].
      - exact (ws_esp _ _ _ HB7).
      - cbv beta. pose proof HB7 as (_ & _ & _ & _ & AC7 & _).
        split; [reflexivity|]. split; [reflexivity|]. split; [f_equal; lia|].
        split; [exact OB|].
        split; [rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT7|].
        split; [exact OBF|]. split; [apply ws_bytes_rng|].
        split; [eapply acc_in_owned; [exact LSO| exact (proj1 HB7)| left; reflexivity| lia| lia]|].
        rewrite length_map. replace (Z.of_nat (length rest)) with N by lia. exact AC7.
Local Ltac sp_on ::= fail.
      - pose proof (HCS RCMemcmp). rewrite USP. lia.
Local Ltac sp_on ::= idtac.
      - rewrite USP. exact G16.
      - exact FRM5. }
    intros [] st6 ms12 POST.
    destruct POST as (t0g & t1g & t2g & a0g & a1g & a2g & a3g & a4g & a5g & a6g & a7g & t3g & t4g & t5g & t6g & Fg & fcg
                      & m8 & -> & FRMg & ENVg & FRAMEg & KEEPg & RMg).
    assert (A0 : a0g = wz 0).
    { apply (proj2 RMg) in EQ. rewrite <- (Z_to_bv_bv_unsigned a0g), EQ. reflexivity. }
    subst a0g.
    destruct (ws_call [(q, n'); (p, B)] [(q, n'); (p, B)] st5 st6 m7 m8 [] HB7 FRAMEg ENVg (Forall_nil _)
                ltac:(intros a Ha Hn; exfalso; apply Hn; exact I)) as [HB8 AO8].
    pose proof (ao_carryK _ _ _ _ _ _ AO8 SL7 ltac:(wkk) ltac:(wdj)) as SL8.
    rewrite ret_pc_even by (unfold lma_ret_mc; first [lia| reflexivity]).
    pose proof lma_w6_proof as W6. unfold lma_w6_stmt in W6.
    eapply implM_evt.
    { apply (W6 (wz lma_ret_mc) (wz wsSP) gp tp t0g t1g t2g sp0 (wz S1) a1g a2g a3g a4g a5g a6g a7g (wz (shad FR))
               (wz (FR + 416)) (wz SHB) (wz (FR + 32)) (wz (addr p)) (wz (FR + 448)) (wz FR)
               t3g t4g t5g t6g Fg fcg m8 N P (addr q)). }
    intros ms13 ->.
    eapply (TAIL _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wz N)); [reflexivity| exact HB8| exact FRMg| | | | | | exact SL8].
    + aostep AMB7 AO8.
    + aostep AW3_7 AO8.
    + aostep AW4_7 AO8.
    + aostep AW6_7 AO8.
    + aostep AW7_7 AO8.
Qed.

End SmallA.

(** ** 4. The whole-file pass: RtM3DefsA's [m2_whole_stmtA] *)
Theorem m2_wholeA : m2_whole_stmtA e z env frame client cstk ffr ffrel ffcells ffheld.
Proof using BOUND CLAWS COMPRESS2 FREE LA7 LAWS LF8 LF9 LFC LFF LFP LSA LSF LSFREE LSO LSOWN LSP L_cmono L_cown MALLOC MEMCMP MON UNCOMPRESS2.
  unfold m2_whole_stmtA. intros Bt K Q c s00 m00 sp0 gp tp lo bs pl rest sv s ms E00 AL SPB LO0 LOSP CS PP POK PF KH.
  destruct (Z_le_gt_dec (rlen (map (fun b => bv_unsigned b) rest)) RT_INPUT_CAP) as [SM|BG];
    [| eapply m2wa_big; try eassumption; lia].
  pose proof PP as PP'.
  destruct PP' as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s7 & s8 & s9 & t3 & t4 & t5 & t6 &
                   Fr & fc & m & S1 & FR & FK & P & N & jA & jg & jf & jt & PPb).
  cbv zeta in PPb.
  destruct PPb as (-> & FRM & EPD & ES1 & LOS & GEO & ARM & TOP & HDR & PLC & TL & SH & DAT & LEN & HP & HN & HPN & AC
                   & CLI & E & FRA & ZF & STK & MI & HLD).
  (* r11: the real arm's release, then the walk's own two-conjunct arm *)
  assert (HREL : FK = 0 -> forall s1 m1, ffrel s1 m1)
    by (intros K0; destruct ARM as [(_ & _ & R)|(EFK & FR0 & _)]; [exact R| lia]).
  apply arm_drop in ARM.
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  rewrite LD in SM.
  (* d6: plan_postA gives 0 < P; SmallA takes 0 <= P *)
  assert (HP0 : 0 <= P) by lia.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (pca_land32 (bv_unsigned sp0 - 192)) as L32. rewrite <- ES1 in L32.
  assert (SB : bv_unsigned sp0 - 223 <= S1 <= bv_unsigned sp0 - 192) by (rewrite L32; Z.div_mod_to_equations; lia).
  pose proof (wa_shl_env c s m sp0 tp lo E ltac:(lia)) as SHL.
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  (* r12 (G7): LF1's third conjunct is the apart form *)
  assert (HFK : (FK = 0 /\ FR = S1 - 1568)
                \/ (FK = FR /\ 0 < FR /\ FR + 1568 <= lo /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR))).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)]; [left; split; assumption| right].
    destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (L1 & L2 & L3). unfold rta_ff_size, rta_ff_sh in *.
    split; [exact EFK|]. split; [exact FR0|]. split; [lia| exact L3]. }
  assert (HSHF : shad FR + 196 <= lo).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)].
    - pose proof (SHL (FR + 1567) ltac:(lia)) as H. replace (FR + 1567) with (FR + 8 * 195 + 7) in H by lia.
      assert (E7 : shad (FR + 8 * 195 + 7) = shad FR + 195) by (unfold shad; Z.div_mod_to_equations; lia). lia.
    - destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (L1 & L2 & L3). unfold rta_ff_size, rta_ff_sh in *. lia. }
  assert (HDIN : P + N <= FR \/ FR + 1568 <= P).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & AA & AD)]; lia. }
  assert (LVR : -1 <= s_level (p_set pl) <= 9).
  { destruct POK as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & (DL & _) & _)). exact DL. }
  apply ws_ebind. eapply implM_mono.
  { eapply (m2wa_small c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest sv); try eassumption.
    unfold hbA. split; [exact E|]. split; [exact FRA|]. split; [exact ZF|]. split; [exact CLI|].
    split; [exact AC|]. split; [exact ARM| exact HLD]. }
  intros [] s' ms' H. eapply implM_evt; [exact H| intros ms'' H'; exact (KH s' ms'' P N H')].
Qed.

End WholeA.
