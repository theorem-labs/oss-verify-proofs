(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B14 combined 1.4 edition (            ,           , DEV;                   ): NEW: a17's W5A/A/R_unwind_wild.v with the tree names (it holds no image literal) *)
(** * W5B.A.R_unwind_wild — DEV (            ,           ; ASan 1.4,                  option (a)): the unwinder's
      walk over an OPEN chain, and the trace it yields at the two wild malloc sites.

    R_unwind_chain.uw_open gives the known records of a chain and, after them, either a stop or a stack readable up
    to [rtop].  On a readable stack the unwinder (R_unwind_defs.uw_loop) reads stale records until a frame check
    fails, a word is below the page, or its depth runs out.  [uw_loop_stale] walks those records by strong induction
    on hi - f (each step's frame pointer is above the last); [uw_loop_open] puts the known part in front;
    [site_unwind_open] is site_unwind's open form.  RT_sitesW instantiates it at malloc's pc for the wide premise
    unwind_chw (a T_MAIN_P trace of at most 30 words). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.RT_bytes8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. One stale record: 16 readable bytes are some (fp, ra) pair *)

Lemma wz_unsigned : forall w : word, Z_to_bv 64 (bv_unsigned w) = w.
Proof. intros w. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma word_range : forall w : word, 0 <= bv_unsigned w < 2 ^ 64.
Proof. intros w. pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R. exact R. Qed.

Lemma rec_cells_of_cb : forall (m : mem) A bs, rw_cells asegs m A [CB 16 bs] ->
  rw_cells asegs m A [C8 (le_bytes_to_word (firstn 8 bs)); C8 (le_bytes_to_word (skipn 8 bs))].
Proof.
  intros m A bs [[W B] R]. cbn in W. destruct W as [W _].
  split; [split|].
  - cbn. repeat split.
  - cbn [cells_bytes cbytes] in *. rewrite app_nil_r in *.
    rewrite le8_of_bytes by (rewrite firstn_length; lia).
    rewrite le8_of_bytes by (rewrite skipn_length; lia).
    rewrite firstn_skipn. exact B.
  - exact R.
Qed.

Lemma rec_of_stk : forall (m : mem) f rtop, stk asegs m (f + -16) rtop -> f <= rtop ->
  exists fpv rav, 0 <= fpv < 2 ^ 64 /\ 0 <= rav < 2 ^ 64
    /\ rw_cells asegs m (f + -16) [C8 (Z_to_bv 64 fpv); C8 (Z_to_bv 64 rav)].
Proof.
  intros m f rtop SK Hf.
  destruct (stk_split asegs m (f + -16) f rtop SK ltac:(lia)) as [S1 _].
  destruct (stk_carve asegs m (f + -16) f 16 S1 ltac:(lia)) as [_ (junk & C)].
  replace (f - Z.of_nat 16) with (f + -16) in C by lia.
  apply rec_cells_of_cb in C.
  exists (bv_unsigned (le_bytes_to_word (firstn 8 junk))), (bv_unsigned (le_bytes_to_word (skipn 8 junk))).
  split; [apply word_range|]. split; [apply word_range|].
  rewrite !wz_unsigned. exact C.
Qed.

(** ** 2. uw_loop one step at a time *)

Lemma uw_loop_cons_d : forall pc page hi maxd x ch f acc, maxd <= Z.of_nat (length acc) ->
  uw_loop pc page hi maxd (x :: ch) f acc = Some acc.
Proof. intros pc page hi maxd [ra fp] ch f acc H. cbn [uw_loop]. rewrite (proj2 (Z.leb_le _ _) H). reflexivity. Qed.

Lemma uw_loop_cons_l : forall pc page hi maxd ra fp ch f acc, Z.of_nat (length acc) < maxd -> ra < page ->
  uw_loop pc page hi maxd ((ra, fp) :: ch) f acc = Some acc.
Proof.
  intros pc page hi maxd ra fp ch f acc H1 H2. cbn [uw_loop].
  rewrite (proj2 (Z.leb_gt _ _) H1), (proj2 (Z.ltb_lt _ _) H2). reflexivity.
Qed.

Lemma uw_loop_cons_t : forall pc page hi maxd ra fp ch f acc, Z.of_nat (length acc) < maxd -> page <= ra ->
  fr_ok f hi fp = true ->
  uw_loop pc page hi maxd ((ra, fp) :: ch) f acc = uw_loop pc page hi maxd ch fp (if ra =? pc then acc else acc ++ [ra]).
Proof.
  intros pc page hi maxd ra fp ch f acc H1 H2 H3. cbn [uw_loop].
  rewrite (proj2 (Z.leb_gt _ _) H1), (proj2 (Z.ltb_ge _ _) H2), H3. reflexivity.
Qed.

Lemma uw_loop_cons_f : forall pc page hi maxd ra fp ch f acc, Z.of_nat (length acc) < maxd -> page <= ra ->
  fr_ok f hi fp = false ->
  uw_loop pc page hi maxd ((ra, fp) :: ch) f acc = Some (if ra =? pc then acc else acc ++ [ra]).
Proof.
  intros pc page hi maxd ra fp ch f acc H1 H2 H3. cbn [uw_loop].
  rewrite (proj2 (Z.leb_gt _ _) H1), (proj2 (Z.ltb_ge _ _) H2), H3. reflexivity.
Qed.

Lemma if_neq_app : forall (r p : Z) (acc : list Z), r <> p -> (if r =? p then acc else acc ++ [r]) = acc ++ [r].
Proof. intros r p acc H. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma fr_ok_true : forall lo hi v, fr_ok lo hi v = true -> lo < v /\ v < hi /\ v mod 8 = 0.
Proof.
  intros lo hi v H. unfold fr_ok in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. apply Z.eqb_eq in H3. lia.
Qed.

(** ** 3. The stale walk *)

Lemma uw_loop_stale : forall pc page hi maxd W (m : mem) rtop f0 (n : nat) f acc,
  (Z.to_nat (hi - f) <= n)%nat -> f < hi -> hi <= rtop -> rtop <= 2 ^ 63 -> 16 <= f -> f0 <= f + -16 ->
  stk asegs m (f + -16) rtop ->
  (forall a, f0 <= a -> a + 16 <= rtop -> disjoint_from W a 16) ->
  Z.of_nat (length acc) <= maxd ->
  exists ch ws, chain_cells W m f ch /\ uw_loop pc page hi maxd ch f acc = Some (acc ++ ws)
    /\ Forall (fun w => page <= w < 2 ^ 64 /\ w <> pc) ws /\ Z.of_nat (length (acc ++ ws)) <= maxd.
Proof.
  intros pc page hi maxd W m rtop f0 n. induction n as [|n IH]; intros f acc Hn Hlt Hhi Hr H16 Hf0 SK HW HL; [lia|].
  destruct (rec_of_stk m f rtop SK ltac:(lia)) as (fpv & rav & Rf & Rr & C).
  assert (CC1 : chain_cells W m f [(rav, fpv)]).
  { cbn [chain_cells]. split; [exact C|]. split; [lia|]. split; [apply HW; lia | exact I]. }
  destruct (Z.leb_spec maxd (Z.of_nat (length acc))) as [Hd|Hd].
  { exists [(rav, fpv)], []. rewrite !app_nil_r. split; [exact CC1|]. split; [apply uw_loop_cons_d; exact Hd|].
    split; [constructor | exact HL]. }
  destruct (Z.ltb_spec rav page) as [Hp|Hp].
  { exists [(rav, fpv)], []. rewrite !app_nil_r. split; [exact CC1|]. split; [apply uw_loop_cons_l; lia|].
    split; [constructor | exact HL]. }
  assert (EA : exists ws0, (if rav =? pc then acc else acc ++ [rav]) = acc ++ ws0
                /\ Forall (fun w => page <= w < 2 ^ 64 /\ w <> pc) ws0 /\ (length ws0 <= 1)%nat).
  { destruct (Z.eqb_spec rav pc) as [E|E].
    - exists []. rewrite app_nil_r. split; [reflexivity|]. split; [constructor | cbn; lia].
    - exists [rav]. split; [reflexivity|]. split; [constructor; [split; [lia | exact E] | constructor] | cbn; lia]. }
  destruct EA as (ws0 & EA & FA & LA).
  destruct (fr_ok f hi fpv) eqn:FR.
  - destruct (fr_ok_true f hi fpv FR) as (FR1 & FR2 & FR3).
    destruct (stk_split asegs m (f + -16) (fpv + -16) rtop SK ltac:(lia)) as [_ S2].
    destruct (IH fpv (acc ++ ws0) ltac:(lia) FR2 Hhi Hr ltac:(lia) ltac:(lia) S2 HW) as (ch & ws & CC & EL & FW & LW).
    { rewrite length_app. lia. }
    exists ((rav, fpv) :: ch), (ws0 ++ ws). split.
    + cbn [chain_cells]. split; [exact C|]. split; [lia|]. split; [apply HW; lia | exact CC].
    + rewrite (uw_loop_cons_t pc page hi maxd rav fpv ch f acc Hd Hp FR), EA, EL, <- app_assoc.
      split; [reflexivity|]. split; [apply Forall_app; split; assumption|]. rewrite app_assoc. exact LW.
  - exists [(rav, fpv)], ws0. split; [exact CC1|].
    rewrite (uw_loop_cons_f pc page hi maxd rav fpv [] f acc Hd Hp FR), EA.
    split; [reflexivity|]. split; [exact FA|]. rewrite length_app. lia.
Qed.

(** ** 4. The known part in front of the open end *)

Lemma uw_loop_open : forall pc page hi maxd W TOPB rtop (m : mem) ras r0 f fp acc,
  uw_open TOPB rtop m f fp ras ->
  hi <= rtop -> rtop <= 2 ^ 63 -> TOPB <= 2 ^ 63 -> 0 <= f ->
  Forall (fun r => page <= r /\ r <> pc) (r0 :: ras) -> Forall (fun r => 0 <= r < 2 ^ 64) ras ->
  (forall a, f <= a -> a + 16 <= TOPB -> disjoint_from W a 16) ->
  (forall a, f <= a -> a + 16 <= rtop -> disjoint_from W a 16) ->
  Z.of_nat (length acc) <= maxd ->
  exists ch ws, chain_cells W m fp ch
    /\ uw_loop pc page hi maxd ((r0, fp) :: ch) f acc = Some (acc ++ ws)
    /\ ((exists k, (k <= length (r0 :: ras))%nat /\ ws = firstn k (r0 :: ras))
        \/ (exists ws', ws = (r0 :: ras) ++ ws' /\ Forall (fun w => page <= w < 2 ^ 64 /\ w <> pc) ws'))
    /\ Z.of_nat (length (acc ++ ws)) <= maxd.
Proof.
  intros pc page hi maxd W TOPB rtop m ras. induction ras as [|r ras IH];
    intros r0 f fp acc UO Hhi Hr HT Hf FK FR HWT HWR HL;
    apply Forall_cons_iff in FK as [(Hp0 & Hn0) FK].
  - cbn [uw_open] in UO.
    destruct (Z.leb_spec maxd (Z.of_nat (length acc))) as [Hd|Hd].
    { exists [], []. rewrite !app_nil_r. split; [exact I|]. split; [apply uw_loop_cons_d; exact Hd|].
      split; [left; exists 0%nat; split; [cbn; lia | reflexivity] | exact HL]. }
    destruct (fr_ok f hi fp) eqn:FO.
    + destruct UO as [STOP | (H16 & SK)].
      { rewrite (fp_stop_fr_ok f hi fp ltac:(lia) STOP) in FO. discriminate. }
      destruct (fr_ok_true f hi fp FO) as (FO1 & FO2 & FO3).
      destruct (uw_loop_stale pc page hi maxd W m rtop f (Z.to_nat (hi - fp)) fp (acc ++ [r0]) ltac:(lia) FO2 Hhi Hr
                  ltac:(lia) ltac:(lia) SK HWR) as (ch & ws & CC & EL & FW & LW).
      { rewrite length_app. cbn [length]. lia. }
      exists ch, ([r0] ++ ws). split; [exact CC|].
      rewrite (uw_loop_cons_t pc page hi maxd r0 fp ch f acc Hd Hp0 FO), (if_neq_app r0 pc acc Hn0), EL, <- app_assoc.
      split; [reflexivity|]. split.
      * right. exists ws. split; [reflexivity | exact FW].
      * rewrite app_assoc. exact LW.
    + exists [], [r0]. split; [exact I|].
      rewrite (uw_loop_cons_f pc page hi maxd r0 fp [] f acc Hd Hp0 FO), (if_neq_app r0 pc acc Hn0).
      split; [reflexivity|]. split; [left; exists 1%nat; split; [cbn; lia | reflexivity]|].
      rewrite length_app. cbn [length]. lia.
  - cbn [uw_open] in UO. destruct UO as (H1 & H2 & H3 & fp' & Hfp' & C & UO).
    pose proof FR as FR0. apply Forall_cons_iff in FR as [Hr0 FR].
    destruct (Z.leb_spec maxd (Z.of_nat (length acc))) as [Hd|Hd].
    { exists [], []. rewrite !app_nil_r. split; [exact I|]. split; [apply uw_loop_cons_d; exact Hd|].
      split; [left; exists 0%nat; split; [cbn; lia | reflexivity] | exact HL]. }
    destruct (fr_ok f hi fp) eqn:FO.
    + destruct (IH r fp fp' (acc ++ [r0]) UO Hhi Hr HT ltac:(lia) FK FR) as (ch & ws & CC & EL & DJ & LW).
      { intros a Ha1 Ha2. apply HWT; lia. }
      { intros a Ha1 Ha2. apply HWR; lia. }
      { rewrite length_app. cbn [length]. lia. }
      exists ((r, fp') :: ch), ([r0] ++ ws). split.
      * cbn [chain_cells]. split; [exact C|]. split; [lia|]. split; [apply HWT; lia | exact CC].
      * rewrite (uw_loop_cons_t pc page hi maxd r0 fp ((r, fp') :: ch) f acc Hd Hp0 FO), (if_neq_app r0 pc acc Hn0), EL,
          <- app_assoc.
        split; [reflexivity|]. split.
        -- destruct DJ as [(k & Hk & E) | (ws' & E & FW)].
           ++ left. exists (S k). split; [cbn [length] in *; lia | rewrite E; reflexivity].
           ++ right. exists ws'. split; [rewrite E; reflexivity | exact FW].
        -- rewrite app_assoc. exact LW.
    + exists [], [r0]. split; [exact I|].
      rewrite (uw_loop_cons_f pc page hi maxd r0 fp [] f acc Hd Hp0 FO), (if_neq_app r0 pc acc Hn0).
      split; [reflexivity|]. split; [left; exists 1%nat; split; [cbn; lia | reflexivity]|].
      rewrite length_app. cbn [length]. lia.
Qed.

(** ** 5. site_unwind's open form *)

Theorem site_unwind_open : forall TOPB W (m : mem) pcs sites kmax pc bot top maxd sp ra s0 ras rtop,
  sites_okb 4096 pcs kmax sites = true -> In pc pcs -> In (ra :: ras) sites ->
  TOPB <= 2 ^ 63 -> top - 16 <= rtop -> rtop <= 2 ^ 63 -> 0 <= sp -> 1 <= maxd ->
  uw_open TOPB rtop m sp s0 ras ->
  (forall a, sp <= a -> a + 16 <= TOPB -> disjoint_from W a 16) ->
  (forall a, sp <= a -> a + 16 <= rtop -> disjoint_from W a 16) ->
  exists ch tr, chain_cells W m s0 ch
    /\ unwind_trace pc 4096 bot top maxd sp ((ra, s0) :: ch) = Some tr
    /\ ((exists k, (k <= length (ra :: ras))%nat /\ tr = pc :: firstn k (ra :: ras))
        \/ (exists ws, tr = pc :: (ra :: ras) ++ ws /\ Forall (fun w => 4096 <= w < 2 ^ 64 /\ w <> pc) ws))
    /\ (1 <= length tr)%nat /\ Z.of_nat (length tr) <= maxd.
Proof.
  intros TOPB W m pcs sites kmax pc bot top maxd sp ra s0 ras rtop OKB Hpc Hs HT Htop Hr Hsp Hmax UO HWT HWR.
  destruct (sites_okb_spec 4096 pcs kmax sites (ra :: ras) pc OKB Hs Hpc) as (HLk & HF & HR).
  apply Forall_cons_iff in HR as [_ HR].
  unfold unwind_trace.
  destruct (top / 4096 =? 0).
  { exists [], [pc]. split; [exact I|]. split; [reflexivity|]. split; [left; exists 0%nat; split; [lia | reflexivity]|].
    cbn [length]. lia. }
  destruct (fr_ok bot (top - 16) sp).
  2: { exists [], [pc]. split; [exact I|]. split; [reflexivity|]. split; [left; exists 0%nat; split; [lia | reflexivity]|].
       cbn [length]. lia. }
  destruct (uw_loop_open pc 4096 (top - 16) maxd W TOPB rtop m ras ra sp s0 [pc] UO Htop Hr HT Hsp HF HR HWT HWR)
    as (ch & ws & CC & EL & DJ & LW).
  { cbn [length]. lia. }
  exists ch, (pc :: ws). split; [exact CC|]. split; [exact EL|]. split.
  - destruct DJ as [(k & Hk & E) | (ws' & E & FW)].
    + left. exists k. split; [exact Hk | rewrite E; reflexivity].
    + right. exists ws'. split; [rewrite E; reflexivity | exact FW].
  - cbn [length app] in LW |- *. lia.
Qed.

(** ** 6. An open chain survives writes that miss its records and the readable stack above it
    (for the inflate texts that carry the window chain from inflate's entry to its malloc call) *)

Lemma uw_open_transport : forall TOPB rtop W (m m' : mem) ras f fp,
  uw_open TOPB rtop m f fp ras -> munch W m m' -> wmono asegs m m' ->
  (forall a, f <= a -> a + 16 <= TOPB -> disjoint_from W a 16) ->
  (forall a, f <= a -> disjoint_from W a (rtop - a)) ->
  uw_open TOPB rtop m' f fp ras.
Proof.
  intros TOPB rtop W m m' ras. induction ras as [|r ras IH]; intros f fp UO MU WM HWT HWR; cbn [uw_open] in UO |- *.
  - destruct UO as [STOP | (H16 & SK)]; [left; exact STOP|]. right. split; [exact H16|].
    apply (stk_transport_disjoint asegs W m m' (fp + -16) rtop SK MU WM). apply HWR. lia.
  - destruct UO as (H1 & H2 & H3 & fp' & Hfp' & C & UO).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. exists fp'. split; [exact Hfp'|]. split.
    + apply (rw_cells_transport asegs W m m' _ _ C MU WM). cbn [cells_size csize Nat.add]. apply HWT; lia.
    + apply (IH fp fp' UO MU WM); intros a Ha; [apply HWT | apply HWR]; lia.
Qed.
