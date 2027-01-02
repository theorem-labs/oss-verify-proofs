(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame ITree Nodes RzCPS Image ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState ZTaint.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface ZA_kit Zlib_iface Z_dimgA Z_trees_iface Zg_dinit_ifaceGA RetF L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW Require MWarm MWarmG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB RtCalleesB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzDeflCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_Zrd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzWA Require Import WA_DInit2m.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzWB Require Import WA_DInit2 WA_DInit2r WA_DInit2rt WA_DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzZrdB GzCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW Require DInit2c DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefDeflSafeI5b.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** A model step with no machine step and no event: its outcome, at the configuration as it is. *)
Lemma implMA_pick : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop) {A} (act : @M GSt A) (s : GSt) a s'
    (Q : A -> GSt -> config -> Prop) (c : config),
  tpath nstep (act s) (cfg_model c) [] (Ok (a, s')) (cfg_model c) -> Q a s' c ->
  implMA bsegs node nstep obsF act s Q c.
Proof.
  intros nstep A act s a s' Q c Hp HQ _ T c0 E HT. subst c0. apply HT.
  exists a, s', (cfg_model c). split; [exact Hp| split; [split; reflexivity| exact HQ]].
Qed.

(** The machine's junk bytes as the model's fresh picks (GzP/GzCall's lemmas, at this tier). *)
Lemma Z_to_bv8_unsignedA : forall (b : byte), Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma gz_bytes_unsignedA : forall bs : list byte, gz_bytes (map bv_unsigned bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. unfold gz_bytes in *. cbn [map]. rewrite IH, Z_to_bv8_unsignedA.
  reflexivity.
Qed.

Lemma unsigned_bytes_rangeA : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map bv_unsigned bs).
Proof.
  induction bs as [|b bs IH]; [constructor|]. cbn [map]. constructor; [|exact IH].
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma zlen_unsignedA : forall (bs : list byte) n, length bs = Z.to_nat n -> 0 <= n -> zlen (map bv_unsigned bs) = n.
Proof. intros bs n L H. unfold zlen. rewrite length_map, L. lia. Qed.

(** The version string's first byte, from the image, and its shadow, from ART (GzIB/IA_Bridge's [ib_vby] and its
    VACC step, at deflate's string). *)
Lemma dv_vby : forall m, mem_inv bsegs m -> ro_cells bsegs m GZDA_ZVERSION [C1 (Z_to_bv 8 49)].
Proof.
  intros m MI.
  pose proof (ro_cells_image bsegs m GZDA_ZVERSION [Z_to_bv 8 49] MI ltac:(vm_compute; reflexivity)
                ltac:(unfold GZDA_ZVERSION; lia) ltac:(unfold GZDA_ZVERSION; cbn [length Z.of_nat]; lia)) as H.
  destruct H as [_ B]. split; [cbn; split; [reflexivity| exact I]| exact B].
Qed.

Lemma dv_vacc : forall (RT : rt_sig) (AF : art_facts RT) (Σ : rts RT) m, ART RT Σ m -> acc bsegs m GZDA_ZVERSION 1.
Proof.
  intros RT AF Σ m HART. pose proof (af_acc_lits RT AF Σ m HART) as L. rewrite Forall_forall in L.
  pose proof (L (GZDA_ZVERSION, 4) ltac:(unfold ACC_LITS, GZDA_ZVERSION; cbn [In]; repeat (first [left; reflexivity | right])))
    as H.
  cbn [fst snd] in H.
  exact (acc_sub bsegs m GZDA_ZVERSION 4 GZDA_ZVERSION 1 H ltac:(lia) ltac:(lia)).
Qed.

(** genvA with one more owned block in front (gA_malloc_specA's env step, for deflateInit2_'s five blocks). *)
Lemma genvA_cons : forall (c : gclA) s s' m O sp tp lo (b : gptr) n,
  genvA c s m O sp tp lo -> gfd_ok s' ->
  owned_ok lo (gaddr b, gaddr b + n) ->
  Forall (fun pn => apart (chunk_iv pn) (gaddr b, gaddr b + n)) (clA_live c) ->
  Forall (fun fk => apart (frame_iv fk) (gaddr b, gaddr b + n)) (clA_frames c) ->
  ~ In (gaddr b, n) (map (fun pn => (gaddr (fst pn), snd pn)) O) ->
  ~ In (oslot (b, n)) (map oslot O) ->
  MWarmG.warm_gz (b :: map fst O) s' ->
  genvA c s' m ((b, n) :: O) sp tp lo.
Proof.
  intros c s s' m O sp tp lo b n (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & SN & PS)
    GF' OK AL AF NI NS W'.
  unfold genvA, fp_of. cbn [map fst snd].
  split; [exact ST|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI|].
  split; [exact GF'|].
  split; [constructor; [exact OK| exact OW]|].
  split.
  { rewrite Forall_forall in CL, AL |- *. intros pn Hin. destruct (CL _ Hin) as [C1 C2]. split; [exact C1|].
    constructor; [exact (AL _ Hin)| exact C2]. }
  split.
  { rewrite Forall_forall in CF, AF |- *. intros fk Hin. destruct (CF _ Hin) as [C1 C2]. split; [exact C1|].
    constructor; [exact (AF _ Hin)| exact C2]. }
  split; [exact ND|].
  split; [constructor; [exact NI| exact HD]|].
  split; [exact SH|].
  split; [exact W'|].
  split; [constructor; [exact NS| exact SN]|].
  exact PS.
Qed.

Lemma Forall_permD : forall {A} (P : A -> Prop) l l', Permutation l l' -> Forall P l -> Forall P l'.
Proof.
  intros A P l l' HP HF. rewrite Forall_forall in HF |- *. intros x Hx.
  exact (HF x (Permutation_in x (Permutation_sym HP) Hx)).
Qed.

(** The warm heap and genvA depend on the owned blocks as a set. *)
Lemma warm_gz_perm : forall (R R' : list gptr) s, Permutation R R' -> MWarmG.warm_gz R s -> MWarmG.warm_gz R' s.
Proof.
  unfold MWarmG.warm_gz, MWarm.warm. intros R R' s HP (H1 & H2 & H3).
  pose proof (Permutation_map (fun p : gptr => fst (fst p)) HP) as HPm.
  split; [exact H1|]. split; [exact (Forall_permD _ _ _ HPm H2)|].
  intros sc g base i Hsc Hg Ha. exact (Permutation_in _ HPm (H3 sc g base i Hsc Hg Ha)).
Qed.

Lemma genvA_perm : forall (c : gclA) s m O O' sp tp lo, Permutation O O' ->
  genvA c s m O sp tp lo -> genvA c s m O' sp tp lo.
Proof.
  intros c s m O O' sp tp lo HP (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & SN & PS).
  assert (HPf : Permutation (fp_of gaddr O) (fp_of gaddr O')) by (unfold fp_of; exact (Permutation_map _ HP)).
  unfold genvA.
  split; [exact ST|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI|].
  split; [exact GF|].
  split; [exact (Forall_permD _ _ _ HPf OW)|].
  split.
  { rewrite Forall_forall in CL |- *. intros pn Hin. destruct (CL _ Hin) as [C1 C2].
    exact (conj C1 (Forall_permD _ _ _ HPf C2)). }
  split.
  { rewrite Forall_forall in CF |- *. intros fk Hin. destruct (CF _ Hin) as [C1 C2].
    exact (conj C1 (Forall_permD _ _ _ HPf C2)). }
  split; [exact ND|].
  split; [exact (Permutation_NoDup (Permutation_map _ HP) HD)|].
  split; [exact SH|].
  split; [exact (warm_gz_perm _ _ _ (Permutation_map _ HP) W)|].
  split; [exact (Permutation_NoDup (Permutation_map _ HP) SN)|].
  exact PS.
Qed.

(** A proposition lia does not look into. *)
Definition hideP (P : Prop) : Prop := P.

(** Close an arithmetic goal (with one more fact [H], or none) from one of the ten pair facts of [d5_pair_apart],
    each tried alone. *)
Ltac pa_go PA H := unfold hideP in PA; destruct PA as (PQ1 & PQ2 & PQ3 & PQ4 & PQ5 & PQ6 & PQ7 & PQ8 & PQ9 & PQ10);
  first [clear - H PQ1; lia | clear - H PQ2; lia | clear - H PQ3; lia | clear - H PQ4; lia | clear - H PQ5; lia
        | clear - H PQ6; lia | clear - H PQ7; lia | clear - H PQ8; lia | clear - H PQ9; lia | clear - H PQ10; lia].
Ltac pa_go0 PA := unfold hideP in PA; destruct PA as (PQ1 & PQ2 & PQ3 & PQ4 & PQ5 & PQ6 & PQ7 & PQ8 & PQ9 & PQ10);
  first [clear - PQ1; lia | clear - PQ2; lia | clear - PQ3; lia | clear - PQ4; lia | clear - PQ5; lia
        | clear - PQ6; lia | clear - PQ7; lia | clear - PQ8; lia | clear - PQ9; lia | clear - PQ10; lia].

Section Home.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AF_LSH : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  p + n <= F_achk.SHADOW_LO \/ F_achk.SHADOW_HI <= p.
Hypothesis AF_LHI : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> SEGTOP_A <= p.

(** deflateInit2_ writes only the stream ([(S, S + 112)]) among the caller's bytes: what that keeps (GzDeflB's
    [w_client] / [kx_keep] at this write set). *)
Lemma outside_notinD : forall W a l h, outside W a -> In (l, h) W -> ~ (l <= a < h).
Proof.
  induction W as [|[l0 h0] W IH]; intros a l h Ho Hin; [destruct Hin|].
  cbn in Ho. destruct Hin as [E|Hin].
  - inversion E; subst. intros Hr. destruct Ho as [Hx _]. lia.
  - destruct Ho as [_ Ho]. exact (IH a l h Ho Hin).
Qed.

Lemma outside_introD : forall W a, (forall l h, In (l, h) W -> ~ (l <= a < h)) -> outside W a.
Proof.
  induction W as [|[l0 h0] W IH]; intros a H; cbn; [exact I|].
  split; [pose proof (H l0 h0 (or_introl eq_refl)); lia| apply IH; intros l h Hin; exact (H l h (or_intror Hin))].
Qed.

Lemma notout_inD : forall W a, ~ outside W a -> exists l h, In (l, h) W /\ l <= a < h.
Proof.
  induction W as [|[l0 h0] W IH]; intros a H; cbn in H; [exfalso; apply H; exact I|].
  destruct (Z_lt_le_dec a l0) as [A|A]; [| destruct (Z_lt_le_dec a h0) as [B|B]].
  - destruct (IH a) as (l & h & Hin & Hr); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l, h. split; [right; exact Hin| exact Hr].
  - exists l0, h0. split; [left; reflexivity| lia].
  - destruct (IH a) as (l & h & Hin & Hr); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l, h. split; [right; exact Hin| exact Hr].
Qed.

Lemma keep_S : forall (O : list (gptr * Z)) S a,
  owned_in gaddr O [(S, S + ZSTREAM_SIZE)] -> outside (fp_of gaddr O) a -> outside [(S, S + ZS_SIZEOF)] a.
Proof.
  intros O S a OWN Ho. unfold owned_in in OWN. rewrite Forall_forall in OWN.
  destruct (OWN (S, S + ZSTREAM_SIZE) (or_introl eq_refl)) as (lo' & hi' & Hin' & L1 & H1). cbn [fst snd] in L1, H1.
  apply outside_introD. intros l h Hin. destruct Hin as [E|[]]. inversion E; subst l h.
  intros Hr. apply (outside_notinD _ _ _ _ Ho Hin'). unfold ZS_SIZEOF, ZSTREAM_SIZE in *. lia.
Qed.

Lemma kx_keep_S : forall (Σ : rts RT) (m m' : mem) (O : list (gptr * Z)) sp S Kx,
  Forall (fun pn => In (gaddr (fst pn), snd pn) (rt_live RT Σ)) O -> mem_inv bsegs m -> mem_inv bsegs m' ->
  disj_all [(S, S + ZSTREAM_SIZE)] Kx -> kx_off gaddr O sp Kx -> wmono bsegs m m' ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m' ->
  keeps bsegs Kx m m'.
Proof.
  intros Σ m m' O sp S Kx HLV MI MI' DJ KX WM PRES x Hx.
  split; [| apply WM].
  destruct (notout_inD Kx (bv_unsigned x) Hx) as (l & h & Hin & Hr).
  unfold disj_all in DJ. rewrite Forall_forall in DJ. pose proof (DJ (l, h) Hin) as DJi. cbn [fst snd] in DJi.
  unfold kx_off in KX. rewrite Forall_forall in KX. pose proof (KX (l, h) Hin) as KXi. cbn [fst snd] in KXi.
  destruct (Z_lt_le_dec (bv_unsigned x) USTACK_TOP) as [Hu|Hu].
  2: { rewrite (mem_inv_none_above m' x MI' Hu), (mem_inv_none_above m x MI Hu). reflexivity. }
  assert (CL : aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned x)).
  { destruct KXi as [OWi|SPi]; [| left; lia].
    unfold owned_in in OWi. rewrite Forall_forall in OWi.
    destruct (OWi (l, h) (or_introl eq_refl)) as (lo' & hi' & Hin' & L1 & H1). cbn [fst snd] in L1, H1.
    unfold fp_of in Hin'. apply in_map_iff in Hin' as ([p n] & E & Hpn). cbn [fst snd] in E. inversion E; subst lo' hi'.
    clear E. rewrite Forall_forall in HLV. pose proof (HLV (p, n) Hpn) as L2. cbn [fst snd] in L2.
    right; right; left; exists (gaddr p), n; split; [exact L2| lia]. }
  apply PRES; [exact CL|].
  apply outside_introD. intros l' h' Hin'. destruct Hin' as [E|[]]. inversion E; subst l' h'.
  intros Hr'. cbn in DJi. destruct DJi as [DJ0 _]. unfold ZS_SIZEOF, ZSTREAM_SIZE in *. lia.
Qed.

Lemma d5_pair_apart : forall (Σ' : rts RT) (m' : mem) As Aw Ap Ah Ab L, ART RT Σ' m' ->
  rt_live RT Σ' = [(Ab, 65536); (Ah, 65536); (Ap, 65536); (Aw, 65536); (As, 5968)] ++ L ->
  hideP ((Ab + 65536 <= Ah \/ Ah + 65536 <= Ab) /\ (Ab + 65536 <= Ap \/ Ap + 65536 <= Ab)
  /\ (Ab + 65536 <= Aw \/ Aw + 65536 <= Ab) /\ (Ab + 65536 <= As \/ As + 5968 <= Ab)
  /\ (Ah + 65536 <= Ap \/ Ap + 65536 <= Ah) /\ (Ah + 65536 <= Aw \/ Aw + 65536 <= Ah)
  /\ (Ah + 65536 <= As \/ As + 5968 <= Ah) /\ (Ap + 65536 <= Aw \/ Aw + 65536 <= Ap) /\ (Ap + 65536 <= As \/ As + 5968 <= Ap)
  /\ (Aw + 65536 <= As \/ As + 5968 <= Aw)).
Proof.
  intros Σ' m' As Aw Ap Ah Ab L ART' LV. unfold hideP.
  assert (D : forall l1 p1 n1 l2 p2 n2, rt_live RT Σ' = l1 ++ (p1, n1) :: l2 -> In (p2, n2) l2 -> p1 + n1 <= p2 \/ p2 + n2 <= p1)
    by (intros l1 p1 n1 l2 p2 n2 E Hin; exact (af_live_disj RT AF Σ' m' p1 n1 p2 n2 l1 l2 ART' E (in_or_app _ _ _ (or_intror Hin)))).
  rewrite LV in D.
  split; [exact (D [] Ab 65536 _ Ah 65536 eq_refl ltac:(cbn [app In]; tauto))|].
  split; [exact (D [] Ab 65536 _ Ap 65536 eq_refl ltac:(cbn [app In]; tauto))|].
  split; [exact (D [] Ab 65536 _ Aw 65536 eq_refl ltac:(cbn [app In]; tauto))|].
  split; [exact (D [] Ab 65536 _ As 5968 eq_refl ltac:(cbn [app In]; tauto))|].
  split; [exact (D [(Ab, 65536)] Ah 65536 _ Ap 65536 eq_refl ltac:(cbn [app In]; tauto))|].
  split; [exact (D [(Ab, 65536)] Ah 65536 _ Aw 65536 eq_refl ltac:(cbn [app In]; tauto))|].
  split; [exact (D [(Ab, 65536)] Ah 65536 _ As 5968 eq_refl ltac:(cbn [app In]; tauto))|].
  split; [exact (D [(Ab, 65536); (Ah, 65536)] Ap 65536 _ Aw 65536 eq_refl ltac:(cbn [app In]; tauto))|].
  split; [exact (D [(Ab, 65536); (Ah, 65536)] Ap 65536 _ As 5968 eq_refl ltac:(cbn [app In]; tauto))|].
  exact (D [(Ab, 65536); (Ah, 65536); (Ap, 65536)] Aw 65536 _ As 5968 eq_refl ltac:(cbn [app In]; tauto)).
Qed.

Lemma d5_suffix_apart : forall (Σ' : rts RT) (m' : mem) As Aw Ap Ah Ab L, ART RT Σ' m' ->
  rt_live RT Σ' = [(Ab, 65536); (Ah, 65536); (Ap, 65536); (Aw, 65536); (As, 5968)] ++ L ->
  forall p n, In (p, n) [(Ab, 65536); (Ah, 65536); (Ap, 65536); (Aw, 65536); (As, 5968)] ->
  forall p2 n2, In (p2, n2) L -> p + n <= p2 \/ p2 + n2 <= p.
Proof.
  intros Σ' m' As Aw Ap Ah Ab L ART' LV p n Hpn p2 n2 Hin.
  assert (D : forall l1 p1 n1 l2, rt_live RT Σ' = l1 ++ (p1, n1) :: l2 -> In (p2, n2) l2 -> p1 + n1 <= p2 \/ p2 + n2 <= p1)
    by (intros l1 p1 n1 l2 E H; exact (af_live_disj RT AF Σ' m' p1 n1 p2 n2 l1 l2 ART' E (in_or_app _ _ _ (or_intror H)))).
  rewrite LV in D. cbn [In] in Hpn.
  destruct Hpn as [E|[E|[E|[E|[E|[]]]]]]; inversion E; subst p n; clear E.
  - exact (D [] Ab 65536 ([(Ah, 65536); (Ap, 65536); (Aw, 65536); (As, 5968)] ++ L) eq_refl
             (in_or_app _ _ _ (or_intror Hin))).
  - exact (D [(Ab, 65536)] Ah 65536 ([(Ap, 65536); (Aw, 65536); (As, 5968)] ++ L) eq_refl
             (in_or_app _ _ _ (or_intror Hin))).
  - exact (D [(Ab, 65536); (Ah, 65536)] Ap 65536 ([(Aw, 65536); (As, 5968)] ++ L) eq_refl
             (in_or_app _ _ _ (or_intror Hin))).
  - exact (D [(Ab, 65536); (Ah, 65536); (Ap, 65536)] Aw 65536 ([(As, 5968)] ++ L) eq_refl
             (in_or_app _ _ _ (or_intror Hin))).
  - exact (D [(Ab, 65536); (Ah, 65536); (Ap, 65536); (Aw, 65536)] As 5968 L eq_refl Hin).
Qed.

Lemma strm_okG_of_home : forall (Σ : rts RT) (m : mem) S q n,
  ART RT Σ m -> In (q, n) (rt_live RT Σ) -> q <= S -> S + ZSTREAM_SIZE <= q + n -> q mod 8 = 0 -> n mod 8 = 0 ->
  S mod 8 = 0 -> strm_okG RT Σ m S.   (* 8, as dinit2_cspecA now states it *)
Proof.
  intros Σ m S q n ART0 INq L1 L2 Q8 N8 S16. unfold ZSTREAM_SIZE in L2.
  pose proof (AF_LHI Σ m q n ART0 INq) as HI.
  pose proof (AF_LSH Σ m q n ART0 INq) as SH.
  destruct (af_acc_live RT AF Σ m q n ART0 INq) as [_ ACC].
  unfold strm_okG. split; [lia|]. split; [unfold ZA_SEGTOP, SEGTOP_A in *; lia|].
  split; [rewrite shad_0, shad_top; unfold F_achk.SHADOW_LO, F_achk.SHADOW_HI in SH; lia|].
  split; [right; exists q, n; split; [exact INq|]; split; [intros []|]; repeat split; lia|].
  unfold ZS_SIZEOF. exact (acc_sub bsegs m q n S 112 ACC L1 L2).
Qed.
End Home.

(** the model's deflateInit2 state, GzW/DInstance's [gd_init2_of] (DInit2c's
    [dinitG2_of] over [DInstance.cs0] and the state block's bytes after the memset, [DInstance.zero_past8]), is G's
    ([WA_DInit2m.dinitG2_of] over [dinit_cs]) at G's junk [jks]: deflateInit2_proofGZ's post states
    [jks = firstn 8 jks ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960)].  dFg keeps only cs_input .. cs_avail_out of the
    stream, which dinit_cs and cs0 share (their cs_msg differs, MSG_NULL against 0, and dFg overwrites it). *)
Lemma dinit_cs_kept : cs_input dinit_cs = cs_input DInstance.cs0 /\ cs_next_in dinit_cs = cs_next_in DInstance.cs0
  /\ cs_avail_in dinit_cs = cs_avail_in DInstance.cs0 /\ cs_out_rev dinit_cs = cs_out_rev DInstance.cs0
  /\ cs_avail_out dinit_cs = cs_avail_out DInstance.cs0.
Proof. repeat split; reflexivity. Qed.

Lemma dinit2_forms : forall jks jkw jkp jkh jkb lv st,
  DInit2c.dinitG2_of (DInit2c.G5 jks jkw jkp jkh jkb) DInstance.cs0 lv st = dinitG2_of (G5 jks jkw jkp jkh jkb) lv st.
Proof.
  intros. change (DInit2c.G5 jks jkw jkp jkh jkb) with (G5 jks jkw jkp jkh jkb).
  unfold DInit2c.dinitG2_of, dinitG2_of, RefDeflSafeI5b.dFg.
  destruct dinit_cs_kept as (K1 & K2 & K3 & K4 & K5).
  unfold cset_adler, cset_data_type, cset_msg, cset_total_out, cset_total_in.
  cbn [cs_input cs_next_in cs_avail_in cs_out_rev cs_avail_out].
  rewrite K1, K2, K3, K4, K5. reflexivity.
Qed.

Lemma zp8_bytes : forall jks : list byte,
  jks = firstn 8 jks ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960) ->
  gz_bytes (DInstance.zero_past8 (map bv_unsigned jks)) = jks.
Proof.
  intros jks HZ. transitivity (firstn 8 jks ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960)); [| symmetry; exact HZ].
  unfold DInstance.zero_past8, gz_bytes. rewrite map_app, map_repeat, firstn_map.
  change (map (Z_to_bv 8) (map bv_unsigned (firstn 8 jks))) with (gz_bytes (map bv_unsigned (firstn 8 jks))).
  rewrite gz_bytes_unsignedA. reflexivity.
Qed.

Section Model.
Context {CE : Ceiling} {DS : Type}.
Variable mk : deflate_state -> gptr -> gptr -> gptr -> gptr -> gptr -> DS.

Definition gd_init2_ofA (level strategy : Z) : @M GSt (DS + Z) :=
  let lv := if level =? Z_DEFAULT_COMPRESSION then 6 else level in
  if (lv <? 0) || (9 <? lv) || (strategy <? 0) || (Z_FIXED <? strategy) then mret (inr Z_STREAM_ERROR)
  else
    mbind (g_malloc 5968) (fun r0 =>
    match r0 with
    | None => mret (inr Z_MEM_ERROR)
    | Some p0 =>
        mbind (g_fresh p0 5968) (fun j0 =>
        mbind (g_malloc 65536) (fun rw => mbind (match rw with Some p => g_fresh p 65536 | None => mret [] end) (fun jw =>
        mbind (g_malloc 65536) (fun rp => mbind (match rp with Some p => g_fresh p 65536 | None => mret [] end) (fun jp =>
        mbind (g_malloc 65536) (fun rh => mbind (match rh with Some p => g_fresh p 65536 | None => mret [] end) (fun jh =>
        mbind (g_malloc 65536) (fun rb => mbind (match rb with Some p => g_fresh p 65536 | None => mret [] end) (fun jb =>
        match rw, rp, rh, rb with
        | Some pw, Some pp, Some ph, Some pb =>
            mret (inl (mk (DInit2c.dinitG2_of (DInit2c.G5 (gz_bytes (DInstance.zero_past8 j0)) (gz_bytes jw) (gz_bytes jp) (gz_bytes jh) (gz_bytes jb))
                                            DInstance.cs0 lv strategy)
                          p0 pw pp ph pb))
        | _, _, _, _ =>
            mbind (match rb with Some p => g_free (Some p) | None => mret tt end) (fun _ =>
            mbind (match rh with Some p => g_free (Some p) | None => mret tt end) (fun _ =>
            mbind (match rp with Some p => g_free (Some p) | None => mret tt end) (fun _ =>
            mbind (match rw with Some p => g_free (Some p) | None => mret tt end) (fun _ =>
            mbind (g_free (Some p0)) (fun _ => mret (inr Z_MEM_ERROR))))))
        end)))))))))
    end).
End Model.

(** The initial state's stream and status, by lazy reduction (an abstract junk oracle: [vm_compute] would build the
    blocks' arrays). *)
Lemma dinit_status : forall G lv st, ds_status (dinitG2_of G lv st) <> FINISH_STATE.
Proof. intros G lv st HF. lazy in HF. discriminate HF. Qed.

Lemma dinit_tin : forall G lv st, cs_total_in (ds_strm (dinitG2_of G lv st)) = 0.
Proof. intros. reflexivity. Qed.

Lemma dinit_tout : forall G lv st, cs_total_out (ds_strm (dinitG2_of G lv st)) = 0.
Proof. intros. reflexivity. Qed.

Lemma dinit_fields : forall G lv st, cs_msg (ds_strm (dinitG2_of G lv st)) = zs_msg zsG2
  /\ cs_data_type (ds_strm (dinitG2_of G lv st)) = zs_data_type zsG2 /\ cs_adler (ds_strm (dinitG2_of G lv st)) = zs_adler zsG2.
Proof. intros. repeat split; reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The bridge                                                                *)
(* ------------------------------------------------------------------------- *)

Section Bridge.
Context {CE : Ceiling}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis MAL : malloc_contract RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis TRINIT : tr_init_cpsA RT.
Hypothesis AF_LSH : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  p + n <= F_achk.SHADOW_LO \/ F_achk.SHADOW_HI <= p.
Hypothesis AF_LHI : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> SEGTOP_A <= p.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
(** WalkB's node law ([GzA.NodeObs.nstepF_obs] for gzio's file nodes). *)
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {DS IS : Type}.
Variable gops : gz_ops (@M GSt) gptr DS IS.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable mk : deflate_state -> gptr -> gptr -> gptr -> gptr -> gptr -> DS.
Hypothesis MK : forall x a b c e f, dx (mk x a b c e f) = x /\ ds (mk x a b c e f) = a /\ dw (mk x a b c e f) = b
  /\ dp (mk x a b c e f) = c /\ dh (mk x a b c e f) = e /\ db (mk x a b c e f) = f.
Hypothesis GINIT : forall level strategy, gd_init2 gops level strategy = gd_init2_ofA mk level strategy.
Variable dinv : deflate_state -> Prop.
(** gzio's state invariant at deflateInit2_'s state (plain GzDA/Br_qz's [dinvq_init], for any initial stream;
    its files are not on the ASan stage yet). *)
Hypothesis DINV_INIT : forall G lv st, 0 <= lv <= 9 -> 0 <= st <= 4 -> dinv (dinitG2_of G lv st).
Local Notation zrdI := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation dblocksI := (dblocksA ds dw dp dh db).
Definition d_tinI (d : DS) : Z := cs_total_in (ds_strm (dx d)).
Definition d_toutI (d : DS) : Z := cs_total_out (ds_strm (dx d)).
Variables (cpc_of cstack_of : gz_callee -> Z) (cfk_of : gz_callee -> nat).
Hypothesis CPC : cpc_of CDeflateInit2_ = ZA_DEFLATE_INIT2.
Hypothesis STK : ZA_STACK <= cstack_of CDeflateInit2_.
Hypothesis FK : (ZA_FRAMES <= cfk_of CDeflateInit2_)%nat.
Variable phi : DS -> Z.
Variables (CRD PHI0 : Z).
Hypothesis CRD_GE : ZA_DINITG_COST <= CRD.
Hypothesis PHI_INIT : forall G lv st a b c e f, phi (mk (dinitG2_of G lv st) a b c e f) <= PHI0.
(** ENV_LIB (a): the runtime library's cells at a gz call. *)
Hypothesis ENV_LIB : forall c s m O sp tp lo, genvA c s m O sp tp lo -> LIB_A m.

Theorem gA_dinit2_cspecA : dinit2_cspecA gops gaddr zrdI d_tinI d_toutI dblocksI genvA gframeA clA_live clA_frames
  RT nstep cpc_of cstack_of cfk_of phi CRD PHI0.
Proof.
  unfold dinit2_cspecA, call_contract_A.
  intros O S ni ai ti no ao to level strategy p1 p2 jmsg jstate jrest Kx Hlv Hst HS0 HS16 DJ OWN HOME HLO.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf
    HE PRE BS Hlo Hal HF0 FDO MST ART0 CALL HCEIL HFRM HCR HLV HA.
  rewrite GINIT. rewrite CPC in HA.
  destruct PRE as (ZS & E0 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & HKX).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof HE as (Henv & HTP & HLV0 & HCL & HCF & HBD).
  pose proof (gA_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  destruct HOME as (q & n & Hq & Q1 & Q2 & Q8 & N8).
  assert (INq : In (gaddr q, n) (rt_live RT Σ)) by (rewrite Forall_forall in HLV0; exact (HLV0 (q, n) Hq)).
  pose proof (strm_okG_of_home RT AF AF_LSH AF_LHI Σ m S (gaddr q) n ART0 INq Q1 Q2 Q8 N8 HS16) as SOK.
  assert (ZE : za_envG RT Σ m sp lo).
  { apply (za_env_of_call RT Σ m sp lo ART0 MI CALL); [lia| exact HCEIL| lia]. }
  pose proof (dv_vby m MI) as VBY. pose proof (dv_vacc RT AF Σ m ART0) as VACC.
  pose proof SOK as (S8 & SSEG & _ & SHOME & SACC).
  pose proof ZE as (_ & _ & STK0 & LOW & LOR & SPT & _).
  assert (HV : 0 < GZDA_ZVERSION /\ GZDA_ZVERSION + 8 <= ZA_SEGTOP /\ GZDA_ZVERSION mod 8 = 0)
    by (unfold GZDA_ZVERSION, ZA_SEGTOP; repeat split; reflexivity || lia).
  destruct HV as (HV0 & HV1 & HV8).
  unfold gd_init2_ofA. cbv zeta.
  set (lv' := if level =? Z_DEFAULT_COMPRESSION then 6 else level).
  destruct ((lv' <? 0) || (9 <? lv') || (strategy <? 0) || (Z_FIXED <? strategy)) eqn:BAD.
  - (* a bad level or strategy: deflateInit2_ returns Z_STREAM_ERROR, nothing allocated *)
    assert (BADP : dinit2_bad level strategy).
    { unfold dinit2_bad, lv', Z_FIXED, Z_DEFAULT_COMPRESSION in *. intros (Hs & Hl).
      destruct (Z.eqb_spec level (-1)) as [EL|EL]; rewrite !orb_true_iff, !Z.ltb_lt in BAD; lia. }
    eapply implMA_ret_cps with (P' := ASTA RT Σ (pin PMc (cfg_model cf)) (fun ms => exists m',
        ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_STREAM_ERROR) fc m' ms
        /\ rt_after RT Σ (bv_unsigned sp) lo m m'
        /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
        /\ rw_cells bsegs m' S (zs_pub ni ai ti no ao to p1 p2) /\ (exists j, rw_cells bsegs m' (S + 48) [CB 64 j]))).
    + eapply cps_conseq; [| intros c0 E; subst c0; exact HAp| intros c' H; exact H].
      apply (deflateInit2_rejGZ RT AF level strategy Hlv Hst BADP GZDA_ZVERSION HV0 HV1 HV8 Σ (pin PMc (cfg_model cf))
               ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               S ni ai ti no ao to p1 p2 jmsg jstate jrest lo).
      all: first [exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST) | assumption
                 | (unfold ZS_SIZEOF, ZSTREAM_SIZE in *; assumption) | (unfold ZA_STACK in LOR; lia) | idtac].
    + intros c' HP'.
      split; [exact (proj2 (asta_unpin RT Σ PMc (cfg_model cf) _ c' HP'))|].
      exists Σ. split.
      * eapply asta_true. eapply asta_mono; [exact HP'|].
        intros ms (m' & HR & (ART' & MI' & WM & ST') & PRES & ZH & ZP).
        destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & ->).
        assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                         aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                         outside (fp_of gaddr O) (bv_unsigned a) -> m' a = m a)
          by (intros a H1 _ Ho; exact (PRES a H1 (keep_S O S _ OWN Ho))).
        destruct (gA_law_A_keep RT Σ Σ c s m O sp tp lo s m m' O sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
          as [Henv' Hfr'].
        split; [| exact (conj ART' (conj MI' ST'))].
        unfold gz_post. exists u0, u1, u2, (wint Z_STREAM_ERROR), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc, m'.
        split; [reflexivity|]. split; [exact HF0|].
        split; [exact (conj Henv' (conj HTP (conj HLV0 (conj HCL (conj HCF HBD)))))|].
        split; [exact Hfr'|].
        split; [exact (kx_keep_S RT Σ m m' O sp S Kx HLV0 MI MI' DJ HKX WM PRES)|].
        cbv beta iota. split; [reflexivity|]. split; [unfold Z_STREAM_ERROR, Z_OK; lia|].
        split; [unfold in_int, Z_STREAM_ERROR; lia|]. split; [exact ZH| exact ZP].
      * assert (0 <= ZA_DINITG_COST) by (unfold ZA_DINITG_COST, mcost; cbn; lia).
        split; [reflexivity|]. split; [lia|]. split; [reflexivity|].
        split; [reflexivity|]. split; [lia|]. exact (live_keep_refl _ _ _).
  - (* the success arm: WA_DInit2c's whole cps, then the model's picks at its return *)
    assert (GOOD : 0 <= strategy <= 4 /\ -1 <= level <= 9 /\ 0 <= lv' <= 9).
    { unfold lv', Z_FIXED, Z_DEFAULT_COMPRESSION in *. rewrite !orb_false_iff, !Z.ltb_ge in BAD.
      destruct (Z.eqb_spec level (-1)) as [EL|EL]; lia. }
    destruct GOOD as (Hs4 & Hl9 & Hlv9).
    assert (E5' : a5 = Z_to_bv 64 strategy) by (rewrite E5; exact (KitB.gzw_wz strategy)).
    pose proof Henv as (_ & _ & _ & _ & _ & GF & OW & CL & CF & ND & HD & SH & W & SN & PS).
    eapply implMA_rt with (P := eq cf) (PMc := PMc) (mo0 := cfg_model cf).
    all: try reflexivity. all: try (split; reflexivity). all: try exact Hnobs.
    eapply cps_conseq; [| intros c0 E; subst c0; exact HAp| ].
    { apply (deflateInit2_proofGZ RT AF AXF MAL MSET TRINIT level strategy ltac:(lia) Hs4 GZDA_ZVERSION HV0 HV1 HV8
               Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F (Fcsr0.mkFc fc HF0) m S ni ai ti no ao to p1 p2 jmsg jstate jrest lo).
      all: first [exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST) | assumption
                 | (unfold ZS_SIZEOF, ZSTREAM_SIZE in *; assumption) | exact (ENV_LIB _ _ _ _ _ _ _ Henv) | lia | idtac]. }
    intros c' (Σ' & As & Aw & Ap & Ah & Ab & jks & jkw & jkp & jkh & jkb & HP' & LIVE' & FR' & SP0' & VSH' & CR' &
               LKs & LKw & LKp & LKh & LKb & As16 & Aw16 & Ap16 & Ah16 & Ab16 & JZs).
    exists Σ'. eexists. split; [exact HP'|].
    (* the model's five mallocs pick the machine's blocks; their fresh bytes are the machine's junk *)
    assert (HLR0 : Z.of_nat (length (map fst O)) < MWarm.WARM_L) by (rewrite length_map; unfold MWarm.WARM_L; lia).
    destruct (MWarmG.warm_g_malloc (map fst O) s 5968 W ltac:(unfold MWarm.WARM_N; lia) HLR0) as (cs0 & sl0 & EM0 & W0 & FS0).
    set (b0 := ((sl0, fresh_off cs0 sl0 5968), As)). set (q1 := set_p (set_m cs0 (gs_p s)) s).
    apply (implMA_bindK nstep Hnobs). apply (implMA_pick nstep _ s (Some b0) q1).
    { rewrite EM0. unfold pick_z, mbind, mpick, mret, ebind. cbn [bind tpath]. exists [As]. cbn. repeat split. }
    cbv beta iota.
    apply (implMA_bindK nstep Hnobs).
    apply (g_fresh_implMA nstep b0 5968 q1 _ c' (map bv_unsigned jks) (zlen_unsignedA jks 5968 LKs ltac:(lia))
             (unsigned_bytes_rangeA jks)).
    cbv beta.
    assert (HLR1 : Z.of_nat (length (b0 :: map fst O)) < MWarm.WARM_L)
      by (cbn [length]; rewrite length_map; unfold MWarm.WARM_L; lia).
    destruct (MWarmG.warm_g_malloc (b0 :: map fst O) q1 65536 (W0 As) ltac:(unfold MWarm.WARM_N; lia) HLR1)
      as (cs1 & sl1 & EM1 & W1 & FS1).
    set (b1 := ((sl1, fresh_off cs1 sl1 65536), Aw)). set (q2 := set_p (set_m cs1 (gs_p q1)) q1).
    apply (implMA_bindK nstep Hnobs). apply (implMA_pick nstep _ q1 (Some b1) q2).
    { rewrite EM1. unfold pick_z, mbind, mpick, mret, ebind. cbn [bind tpath]. exists [Aw]. cbn. repeat split. }
    cbv beta iota.
    apply (implMA_bindK nstep Hnobs).
    apply (g_fresh_implMA nstep b1 65536 q2 _ c' (map bv_unsigned jkw) (zlen_unsignedA jkw 65536 LKw ltac:(lia))
             (unsigned_bytes_rangeA jkw)).
    cbv beta.
    assert (HLR2 : Z.of_nat (length (b1 :: b0 :: map fst O)) < MWarm.WARM_L)
      by (cbn [length]; rewrite length_map; unfold MWarm.WARM_L; lia).
    destruct (MWarmG.warm_g_malloc (b1 :: b0 :: map fst O) q2 65536 (W1 Aw) ltac:(unfold MWarm.WARM_N; lia) HLR2)
      as (cs2 & sl2 & EM2 & W2 & FS2).
    set (b2 := ((sl2, fresh_off cs2 sl2 65536), Ap)). set (q3 := set_p (set_m cs2 (gs_p q2)) q2).
    apply (implMA_bindK nstep Hnobs). apply (implMA_pick nstep _ q2 (Some b2) q3).
    { rewrite EM2. unfold pick_z, mbind, mpick, mret, ebind. cbn [bind tpath]. exists [Ap]. cbn. repeat split. }
    cbv beta iota.
    apply (implMA_bindK nstep Hnobs).
    apply (g_fresh_implMA nstep b2 65536 q3 _ c' (map bv_unsigned jkp) (zlen_unsignedA jkp 65536 LKp ltac:(lia))
             (unsigned_bytes_rangeA jkp)).
    cbv beta.
    assert (HLR3 : Z.of_nat (length (b2 :: b1 :: b0 :: map fst O)) < MWarm.WARM_L)
      by (cbn [length]; rewrite length_map; unfold MWarm.WARM_L; lia).
    destruct (MWarmG.warm_g_malloc (b2 :: b1 :: b0 :: map fst O) q3 65536 (W2 Ap) ltac:(unfold MWarm.WARM_N; lia) HLR3)
      as (cs3 & sl3 & EM3 & W3 & FS3).
    set (b3 := ((sl3, fresh_off cs3 sl3 65536), Ah)). set (q4 := set_p (set_m cs3 (gs_p q3)) q3).
    apply (implMA_bindK nstep Hnobs). apply (implMA_pick nstep _ q3 (Some b3) q4).
    { rewrite EM3. unfold pick_z, mbind, mpick, mret, ebind. cbn [bind tpath]. exists [Ah]. cbn. repeat split. }
    cbv beta iota.
    apply (implMA_bindK nstep Hnobs).
    apply (g_fresh_implMA nstep b3 65536 q4 _ c' (map bv_unsigned jkh) (zlen_unsignedA jkh 65536 LKh ltac:(lia))
             (unsigned_bytes_rangeA jkh)).
    cbv beta.
    assert (HLR4 : Z.of_nat (length (b3 :: b2 :: b1 :: b0 :: map fst O)) < MWarm.WARM_L)
      by (cbn [length]; rewrite length_map; unfold MWarm.WARM_L; lia).
    destruct (MWarmG.warm_g_malloc (b3 :: b2 :: b1 :: b0 :: map fst O) q4 65536 (W3 Ah) ltac:(unfold MWarm.WARM_N; lia) HLR4)
      as (cs4 & sl4 & EM4 & W4 & FS4).
    set (b4 := ((sl4, fresh_off cs4 sl4 65536), Ab)). set (q5 := set_p (set_m cs4 (gs_p q4)) q4).
    apply (implMA_bindK nstep Hnobs). apply (implMA_pick nstep _ q4 (Some b4) q5).
    { rewrite EM4. unfold pick_z, mbind, mpick, mret, ebind. cbn [bind tpath]. exists [Ab]. cbn. repeat split. }
    cbv beta iota.
    apply (implMA_bindK nstep Hnobs).
    apply (g_fresh_implMA nstep b4 65536 q5 _ c' (map bv_unsigned jkb) (zlen_unsignedA jkb 65536 LKb ltac:(lia))
             (unsigned_bytes_rangeA jkb)).
    cbv beta iota. rewrite !gz_bytes_unsignedA.
    (* the model's state block bytes after the memset are G's jks (its post's JZs), and the
       model's DInit2c form is G's WA_DInit2m form *)
    rewrite (zp8_bytes jks JZs), dinit2_forms.
    set (d := mk (dinitG2_of (G5 jks jkw jkp jkh jkb) lv' strategy) b0 b1 b2 b3 b4).
    apply (implMA_pick nstep _ q5 (inl d) q5); [cbn; repeat split|].
    (* the five chunks at the returned runtime state *)
    assert (DCH : d_chunks As Aw Ap Ah Ab = [(Ab, 65536); (Ah, 65536); (Ap, 65536); (Aw, 65536); (As, 5968)])
      by reflexivity.
    rewrite DCH in LIVE'.
    pose proof HP' as (_ & (m'' & _ & (ART'' & _) & _) & _).
    pose proof (d5_pair_apart RT AF Σ' m'' As Aw Ap Ah Ab _ ART'' LIVE') as PA.
    pose proof (d5_suffix_apart RT AF Σ' m'' As Aw Ap Ah Ab _ ART'' LIVE') as SUF.
    set (N5 := [(Ab, 65536); (Ah, 65536); (Ap, 65536); (Aw, 65536); (As, 5968)]) in *.
    assert (NEW : forall p k, In (p, k) N5 -> In (p, k) (rt_live RT Σ') /\ owned_ok lo (p, p + k) /\ 0 < k).
    { intros p k Hpk. assert (IN : In (p, k) (rt_live RT Σ')) by (rewrite LIVE'; apply in_or_app; left; exact Hpk).
      split; [exact IN|].
      destruct (af_live_range RT AF Σ' m'' p k ART'' IN) as (R0 & R1 & R2). rewrite SP0' in R1.
      pose proof (AF_LSH Σ' m'' p k ART'' IN) as SHk.
      assert (K16 : p mod 16 = 0 /\ 0 < k <= 65536).
      { unfold N5 in Hpk. cbn [In] in Hpk.
        destruct Hpk as [E|[E|[E|[E|[E|[]]]]]]; inversion E; subst; split; first [assumption | lia]. }
      unfold owned_ok. cbn [fst snd]. rewrite shad_0, shad_top. unfold F_achk.SHADOW_LO, F_achk.SHADOW_HI in SHk.
      split; [| lia]. repeat split; lia. }
    assert (OA : forall p k, In (p, k) N5 -> forall pn, In pn O -> gaddr (fst pn) + snd pn <= p \/ p + k <= gaddr (fst pn)).
    { intros p k Hpk pn Hin. rewrite Forall_forall in HLV0. pose proof (HLV0 pn Hin) as L2.
      pose proof (SUF p k Hpk _ _ L2). lia. }
    assert (ONI : forall p k, In (p, k) N5 -> ~ In (p, k) (map (fun pn => (gaddr (fst pn), snd pn)) O)).
    { intros p k Hpk Hin. apply in_map_iff in Hin as ([q' n'] & E' & Hq'). cbn [fst snd] in E'. injection E' as E1' E2'.
      pose proof (proj2 (proj2 (NEW p k Hpk))) as Hk. destruct (OA p k Hpk _ Hq') as [K|K]; cbn [fst snd] in K; lia. }
    assert (CLA : forall p k, In (p, k) N5 -> Forall (fun pn => apart (chunk_iv pn) (p, p + k)) (clA_live c)).
    { intros p k Hpk. apply Forall_forall. intros [pc nc] Hin. pose proof (SUF p k Hpk pc nc (HCL _ Hin)) as K.
      unfold apart, chunk_iv. cbn [fst snd]. lia. }
    assert (CFA : forall p k, In (p, k) N5 -> Forall (fun fk => apart (frame_iv fk) (p, p + k)) (clA_frames c)).
    { intros p k Hpk. apply Forall_forall. intros [f kk] Hin.
      assert (Hf' : In (f, kk) (rt_frames RT Σ')) by (rewrite FR'; exact (HCF _ Hin)).
      destruct (af_frames_range RT AF Σ' m'' f kk ART'' Hf') as (_ & _ & _ & FD).
      destruct (FD p k (proj1 (NEW p k Hpk))) as [K|K]; unfold apart, frame_iv; cbn [fst snd]; lia. }
    assert (GA0 : gaddr b0 = As) by reflexivity. assert (GA1 : gaddr b1 = Aw) by reflexivity.
    assert (GA2 : gaddr b2 = Ap) by reflexivity. assert (GA3 : gaddr b3 = Ah) by reflexivity.
    assert (GA4 : gaddr b4 = Ab) by reflexivity.
    (* explicit positions: tauto would case-split on every disjunction in this context *)
    assert (I0 : In (As, 5968) N5) by (unfold N5; right; right; right; right; left; reflexivity).
    assert (I1 : In (Aw, 65536) N5) by (unfold N5; right; right; right; left; reflexivity).
    assert (I2 : In (Ap, 65536) N5) by (unfold N5; right; right; left; reflexivity).
    assert (I3 : In (Ah, 65536) N5) by (unfold N5; right; left; reflexivity).
    assert (I4 : In (Ab, 65536) N5) by (unfold N5; left; reflexivity).
    destruct (MK (dinitG2_of (G5 jks jkw jkp jkh jkb) lv' strategy) b0 b1 b2 b3 b4) as (MX & M0 & M1 & M2 & M3 & M4).
    change (mk (dinitG2_of (G5 jks jkw jkp jkh jkb) lv' strategy) b0 b1 b2 b3 b4) with d in MX, M0, M1, M2, M3, M4.
    assert (DBL : dblocksI d = [(b0, 5968); (b1, 65536); (b2, 65536); (b3, 65536); (b4, 65536)])
      by (unfold dblocksA; rewrite M0, M1, M2, M3, M4; reflexivity).
    exists Σ'. split.
    + eapply asta_true. eapply asta_mono; [exact HP'|].
      intros ms (m' & HR & (ART' & MI' & WM & ST') & PRES & ZP & DREP).
      assert (LVZ : WA_DInit2a.lvz level = lv') by reflexivity. rewrite LVZ in DREP.
      destruct HR as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F' & fc' & ->).
      assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of gaddr O) (bv_unsigned a) -> m' a = m a)
        by (intros a H1 _ Ho; exact (PRES a H1 (keep_S O S _ OWN Ho))).
      destruct (gA_law_A_keep RT Σ Σ c s m O sp tp lo s m m' O sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
        as [Henv' Hfr'].
      (* genvA with the five blocks, one malloc at a time *)
      assert (G1 : genvA c q1 m' ((b0, 5968) :: O) sp tp lo).
      { apply (genvA_cons c s q1 m' O sp tp lo b0 5968 Henv' (gfd_ok_same s q1 eq_refl eq_refl GF)).
        - rewrite GA0. exact (proj1 (proj2 (NEW _ _ I0))).
        - rewrite GA0. exact (CLA _ _ I0).
        - rewrite GA0. exact (CFA _ _ I0).
        - rewrite GA0. exact (ONI _ _ I0).
        - rewrite map_map in FS0. exact FS0.
        - exact (W0 As). }
      assert (G2 : genvA c q2 m' ((b1, 65536) :: (b0, 5968) :: O) sp tp lo).
      { apply (genvA_cons c q1 q2 m' _ sp tp lo b1 65536 G1 (gfd_ok_same s q2 eq_refl eq_refl GF)).
        - rewrite GA1. exact (proj1 (proj2 (NEW _ _ I1))).
        - rewrite GA1. exact (CLA _ _ I1).
        - rewrite GA1. exact (CFA _ _ I1).
        - rewrite GA1. cbn [map fst snd]. rewrite GA0. intros [E|Hin]; [apply pair_equal_spec in E; first [lia | pa_go PA E]| exact (ONI _ _ I1 Hin)].
        - cbn [map] in FS1. rewrite map_map in FS1. exact FS1.
        - exact (W1 Aw). }
      assert (G3 : genvA c q3 m' ((b2, 65536) :: (b1, 65536) :: (b0, 5968) :: O) sp tp lo).
      { apply (genvA_cons c q2 q3 m' _ sp tp lo b2 65536 G2 (gfd_ok_same s q3 eq_refl eq_refl GF)).
        - rewrite GA2. exact (proj1 (proj2 (NEW _ _ I2))).
        - rewrite GA2. exact (CLA _ _ I2).
        - rewrite GA2. exact (CFA _ _ I2).
        - rewrite GA2. cbn [map fst snd]. rewrite GA0, GA1.
          intros [E|[E|Hin]].
          + apply pair_equal_spec in E. destruct E as [E _]. unfold hideP in PA.
            destruct PA as (_ & _ & _ & _ & _ & _ & _ & PQ8 & _ & _). clear - E PQ8. lia.
          + apply pair_equal_spec in E. lia.
          + exact (ONI _ _ I2 Hin).
        - cbn [map] in FS2. rewrite map_map in FS2. exact FS2.
        - exact (W2 Ap). }
      assert (G4 : genvA c q4 m' ((b3, 65536) :: (b2, 65536) :: (b1, 65536) :: (b0, 5968) :: O) sp tp lo).
      { apply (genvA_cons c q3 q4 m' _ sp tp lo b3 65536 G3 (gfd_ok_same s q4 eq_refl eq_refl GF)).
        - rewrite GA3. exact (proj1 (proj2 (NEW _ _ I3))).
        - rewrite GA3. exact (CLA _ _ I3).
        - rewrite GA3. exact (CFA _ _ I3).
        - rewrite GA3. cbn [map fst snd]. rewrite GA0, GA1, GA2.
          intros [E|[E|[E|Hin]]]; [apply pair_equal_spec in E; first [lia | pa_go PA E]| apply pair_equal_spec in E; first [lia | pa_go PA E]| apply pair_equal_spec in E; first [lia | pa_go PA E]
                                   | exact (ONI _ _ I3 Hin)].
        - cbn [map] in FS3. rewrite map_map in FS3. exact FS3.
        - exact (W3 Ah). }
      assert (G5' : genvA c q5 m' ((b4, 65536) :: (b3, 65536) :: (b2, 65536) :: (b1, 65536) :: (b0, 5968) :: O) sp tp lo).
      { apply (genvA_cons c q4 q5 m' _ sp tp lo b4 65536 G4 (gfd_ok_same s q5 eq_refl eq_refl GF)).
        - rewrite GA4. exact (proj1 (proj2 (NEW _ _ I4))).
        - rewrite GA4. exact (CLA _ _ I4).
        - rewrite GA4. exact (CFA _ _ I4).
        - rewrite GA4. cbn [map fst snd]. rewrite GA0, GA1, GA2, GA3.
          intros [E|[E|[E|[E|Hin]]]]; [apply pair_equal_spec in E; first [lia | pa_go PA E]| apply pair_equal_spec in E; first [lia | pa_go PA E]| apply pair_equal_spec in E; first [lia | pa_go PA E]
                                       | apply pair_equal_spec in E; first [lia | pa_go PA E]| exact (ONI _ _ I4 Hin)].
        - cbn [map] in FS4. rewrite map_map in FS4. exact FS4.
        - exact (W4 Ab). }
      assert (PR : Permutation [(b4, 65536); (b3, 65536); (b2, 65536); (b1, 65536); (b0, 5968)]
                               [(b0, 5968); (b1, 65536); (b2, 65536); (b3, 65536); (b4, 65536)])
        by (apply Permutation_sym; exact (Permutation_rev [(b0, 5968); (b1, 65536); (b2, 65536); (b3, 65536); (b4, 65536)])).
      assert (GENV : genvA c q5 m' (O ++ dblocksI d) sp tp lo).
      { rewrite DBL. exact (genvA_perm c q5 m' _ _ sp tp lo (Permutation_trans (Permutation_app_tail O PR)
                                                                (Permutation_app_comm _ O)) G5'). }
      split; [| exact (conj ART' (conj MI' ST'))].
      unfold gz_post. exists u0, u1, u2, (wint Z_OK), v1, v2, v3, v4, v5, v6, v7, u3, u4, u5, u6, F', (Fcsr0.fcv fc'), m'.
      split; [reflexivity|]. split; [exact (Fcsr0.fc_ok fc')|].
      split.
      { split; [exact GENV|]. split; [exact HTP|].
        split.
        { apply Forall_app. split.
          - rewrite Forall_forall in HLV0 |- *. intros pn Hin. rewrite LIVE'. apply in_or_app. right. exact (HLV0 pn Hin).
          - rewrite DBL. repeat apply Forall_cons; try apply Forall_nil.
            all: first [exact (proj1 (NEW _ _ I0)) | exact (proj1 (NEW _ _ I1)) | exact (proj1 (NEW _ _ I2))
                       | exact (proj1 (NEW _ _ I3)) | exact (proj1 (NEW _ _ I4))]. }
        split; [intros x Hx; rewrite LIVE'; apply in_or_app; right; exact (HCL x Hx)|].
        split; [rewrite FR'; exact HCF|].
        rewrite LIVE', DBL, !length_app. unfold N5. cbn [length]. lia. }
      split.
      { destruct Hfr' as (Fm & _ & _ & _). split; [exact Fm|]. split; [reflexivity|]. split; [reflexivity|].
        exact (ghost_keep_same s _ eq_refl eq_refl). }
      split; [exact (kx_keep_S RT Σ m m' O sp S Kx HLV0 MI MI' DJ HKX WM PRES)|].
      cbv beta iota.
      split; [reflexivity|].
      split; [unfold d_tinI; rewrite MX; apply dinit_tin|].
      split; [unfold d_toutI; rewrite MX; apply dinit_tout|].
      split; [exists p1, p2; exact ZP|].
      split.
      { unfold zrdA, zrdfA_of, zrdA_of. rewrite MX, M0, M1, M2, M3, M4, GA0, GA1, GA2, GA3, GA4. cbv zeta.
        destruct (dinit_fields (G5 jks jkw jkp jkh jkb) lv' strategy) as (F1 & F2 & F3). rewrite F1, F2, F3.
        split; [split; [exact (proj1 DREP)| split; [exact (proj2 DREP)| exact (DINV_INIT _ _ _ Hlv9 Hs4)]]|].
        intros _. apply dinit_status. }
      unfold fp_of. rewrite DBL. cbn [map fst snd ivs_disjoint]. rewrite GA0, GA1, GA2, GA3, GA4.
      split.
      { repeat split; repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; pa_go0 PA. }
      split.
      { assert (RNG : forall p k, In (p, k) N5 -> 0 < p /\ p + k < 2 ^ 63).
        { intros p k Hpk. destruct (NEW p k Hpk) as (_ & OK & _). unfold owned_ok in OK. cbn [fst snd] in OK.
          unfold ZA_STACK, USTACK_TOP in *. lia. }
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
        all: first [exact (RNG _ _ I0) | exact (RNG _ _ I1) | exact (RNG _ _ I2) | exact (RNG _ _ I3) | exact (RNG _ _ I4)]. }
      split.
      { assert (OAF : forall p k, In (p, k) N5 -> Forall (fun jv => p + k <= fst jv \/ snd jv <= p)
                                                      (map (fun pn => (gaddr (fst pn), gaddr (fst pn) + snd pn)) O)).
        { intros p k Hpk. apply Forall_forall. intros jv Hjv. apply in_map_iff in Hjv as (pn & <- & Hpn).
          cbn [fst snd]. destruct (OA p k Hpk pn Hpn); lia. }
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
        all: first [exact (OAF _ _ I0) | exact (OAF _ _ I1) | exact (OAF _ _ I2) | exact (OAF _ _ I3) | exact (OAF _ _ I4)]. }
      exact (PHI_INIT _ _ _ _ _ _ _ _).
    + split; [exact FR'|]. split; [lia|]. split; [exact SP0'|]. split; [exact VSH'|].
      split; [rewrite LIVE', length_app; unfold N5; cbn [length]; lia|].
      intros p0 k Hk Hin HF. split; [rewrite LIVE'; apply in_or_app; right; exact Hin|].
      apply Forall_app. split; [exact HF|].
      rewrite DBL. repeat apply Forall_cons; try apply Forall_nil; cbn [fst]; rewrite ?GA0, ?GA1, ?GA2, ?GA3, ?GA4;
        intros E; subst p0.
      all: first [ pose proof (SUF _ _ I0 _ _ Hin); lia | pose proof (SUF _ _ I1 _ _ Hin); lia
                 | pose proof (SUF _ _ I2 _ _ Hin); lia | pose proof (SUF _ _ I3 _ _ Hin); lia
                 | pose proof (SUF _ _ I4 _ _ Hin); lia ].
Qed.
End Bridge.
