(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the reserved-ledger fact artm_res). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_facts0.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 138 of its 184 lines of code are new or changed and 224 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_facts0.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require BackingAlgebra.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_depot_defs R_fs_defs R_glue_defs R_m2s R_poison RT_state RT_rep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma rta_client_consts : forall Σ m, ART_A Σ m -> client_consts m.
Proof.
intros Σ m H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ART_consts Σ m H)))))))).
Qed.

Lemma rta_with_fds : forall Σ mo fds, ARTM_A Σ mo -> ARTM_A Σ (with_fds fds mo).
Proof.
intros Σ mo fds H. exact H.
Qed.

Lemma rta_mat_stable : forall Σ, mat_stable (ARTM_A Σ).
Proof.
intros Σ mo mo' Hs Hp. unfold same_but_materialized in Hs. rewrite Hs. exact Hp.
Qed.

Lemma rta_sp0 : forall Σ m, ART_A Σ m -> sp_window_lo <= rtA_sp0 Σ <= sp_window_hi /\ rtA_sp0 Σ mod 16 = 0.
Proof.
intros Σ m H. pose proof (ART_wf Σ m H) as HW. destruct HW as (HL & _). unfold layout_ok in HL.
destruct HL as (H1 & H2 & _). unfold rtA_sp0. split; assumption.
Qed.

Lemma rta_sp0_range : forall Σ m, ART_A Σ m -> SEGTOP_A + STACK_WIN <= rtA_sp0 Σ <= USTACK_TOP.
Proof.
intros Σ m H. destruct (rta_sp0 Σ m H) as [[H1 H2] _].
unfold sp_window_lo, sp_window_hi, SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
Qed.

Lemma rta_sp0_win : forall Σ m, ART_A Σ m -> 0x7fff80000000 <= rtA_sp0 Σ.
Proof.
intros Σ m H. destruct (rta_sp0 Σ m H) as [[H1 H2] _]. unfold sp_window_lo in *. lia.
Qed.

Lemma ClassSize_pos : forall c, 1 <= c <= 31 -> 0 < ClassSize c.
Proof.
intros c Hc. pose proof (ClassSize_range c Hc) as H. lia.
Qed.

Lemma rz_size_big : forall n, 64512 < n -> rz_size n = 2048.
Proof.
intros n Hn. unfold rz_size. rewrite rz_log_big by lia. reflexivity.
Qed.

Lemma smsz_room : forall n, 64512 < n -> 4096 + 2048 + n <= smsz n.
Proof.
intros n Hn. unfold smsz, pg_up, needed. rewrite rz_size_big by lia.
pose proof (rounded_ge n ltac:(lia)) as R. lia.
Qed.

Lemma rta_live_range : forall Σ m p n, ART_A Σ m -> In (p, n) (live Σ) ->
  0 < p /\ p + n <= rtA_sp0 Σ - STACK_WIN /\ (p + n <= 0x10000 \/ SEGTOP_A <= p).
Proof.
intros Σ m p n HA Hin.
unfold ART_A in HA. destruct HA as [Hwf _].
unfold rt_wf in Hwf. destruct Hwf as (Hlay & Hregs & Hlive & Hsec & _).
unfold layout_ok in Hlay.
destruct Hlay as ((Hs1 & Hs2) & Hm & (Ht1 & Ht2) & Htm & Hg & Hsm & (Hb1 & Hb2) & _).
unfold grant_ok, l_ACEIL in Hg.
destruct Hg as (Hp0 & Hpm & Hpe & Hpl & Hps).
destruct Hlive as (_ & _ & Hl & _).
destruct Hregs as (Hrw & _).
destruct Hsec as (_ & _ & _ & Hsf & _).
destruct (Hl p n Hin) as [(c & i & Hc & Hnth & Hpe') | (s & Hs & Hq & Hsn & Hpe')].
- pose proof (Hrw c Hc) as Hr.
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HJ & HK).
  pose proof (ClassSize_pos c Hc) as Hcs.
  assert (Hi : (i < length (r_st (pr Σ c)))%nat) by (apply nth_error_Some; rewrite Hnth; discriminate).
  assert (HIn : In (CkAlloc n) (r_st (pr Σ c))) by (eapply nth_error_In; eauto).
  rewrite Forall_forall in HJ. pose proof (HJ _ HIn) as (Hn1 & Hn2 & _).
  assert (Hiz : Z.of_nat i + 1 <= Z.of_nat (length (r_st (pr Σ c)))) by lia.
  assert (Hmul : (Z.of_nat i + 1) * ClassSize c <= Z.of_nat (length (r_st (pr Σ c))) * ClassSize c) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Hrz : 0 <= rz_size n) by (unfold rz_size; pose proof (Z.pow_nonneg 2 (rz_log n) ltac:(lia)) as Hpw; lia).
  assert (Hmul2 : 0 <= Z.of_nat i * ClassSize c) by (pose proof (Nat2Z.is_nonneg i); nia).
  unfold p_ubeg, p_abeg in Hpe'.
  unfold rtA_sp0. unfold SEGTOP_A, STACK_WIN, sp_window_lo, sp_window_hi in *.
  assert (Hc32 : c * 2 ^ 32 <= 31 * 2 ^ 32) by nia.
  assert (Hc0 : 0 <= c * 2 ^ 32) by nia.
  assert (Hmul3 : (Z.of_nat i + 1) * ClassSize c = Z.of_nat i * ClassSize c + ClassSize c) by ring.
  subst p. split; [|split].
  + lia.
  + lia.
  + right. lia.
- rewrite Forall_forall in Hsf. pose proof (Hsf s Hs) as ((Hn1 & Hn2) & Hgs & _).
  unfold grant_ok, l_ACEIL in Hgs.
  destruct Hgs as (Hb0 & _ & Hbe & _ & Hbs).
  pose proof (smsz_room (s_n s) ltac:(lia)) as Hroom.
  unfold s_ubeg in Hpe'. unfold rtA_sp0.
  unfold SEGTOP_A, STACK_WIN, sp_window_lo, sp_window_hi in *.
  subst n. subst p. split; [|split].
  + lia.
  + lia.
  + right. destruct Hbs; lia.
Qed.

Lemma ro_of_rw : forall (m : mem) a cs, rw_cells bsegs m a cs -> ro_cells bsegs m a cs.
Proof.
intros m a cs [H _]. exact H.
Qed.

Lemma ro_head : forall (m : mem) a c cs, ro_cells bsegs m a (c :: cs) -> ro_cells bsegs m a [c].
Proof.
intros m a c cs [[Hw1 Hw2] Hb]. split; [split; [exact Hw1 | exact I]|].
cbn [cells_bytes] in *. rewrite app_nil_r.
apply bytes_at_app in Hb as [Hb _]. exact Hb.
Qed.

Lemma rta_frame_in : forall Σ m f k, ART_A Σ m -> In (f, k) (frames Σ) ->
  (k = 0%nat \/ k = 2%nat \/ k = 1%nat) /\ l_FSB (lay Σ) + 0x9000 <= f /\ f + fs_size k <= l_FSB (lay Σ) + 0xb09000.
Proof.
intros Σ m f k H Hin. pose proof (ART_wf Σ m H) as HW. destruct HW as (_ & _ & _ & _ & _ & HF & _).
unfold fs_wf in HF. destruct HF as (_ & _ & _ & HFr & _).
pose proof (proj1 (Forall_forall _ _) HFr (f, k) Hin) as (Hk & p & Hp & Hf & _). cbn [fst snd] in *.
split; [exact Hk|]. subst f.
assert (C0 : NF 0 = 16384 /\ fsz 0 = 64 /\ fs_size 0 = 64) by (split; [|split]; reflexivity).
assert (C1 : NF 1 = 8192 /\ fsz 1 = 128 /\ fs_size 1 = 128) by (split; [|split]; reflexivity).
assert (C2 : NF 2 = 4096 /\ fsz 2 = 256 /\ fs_size 2 = 256) by (split; [|split]; reflexivity).
unfold frame_addr.
destruct Hk as [Hk|[Hk|Hk]]; subst k.
- change (Z.of_nat 0) with 0 in *. destruct C0 as (N & F & S0). rewrite N in Hp. rewrite F, S0. lia.
- change (Z.of_nat 2) with 2 in *. destruct C2 as (N & F & S0). rewrite N in Hp. rewrite F, S0. lia.
- change (Z.of_nat 1) with 1 in *. destruct C1 as (N & F & S0). rewrite N in Hp. rewrite F, S0. lia.
Qed.

Lemma rta_live_shreg : forall Σ m p n, ART_A Σ m -> In (p, n) (live Σ) ->
  p + n <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= p.
Proof.
intros Σ m p n HA Hin.
unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi.
unfold ART_A in HA. destruct HA as [Hwf _].
unfold rt_wf in Hwf. destruct Hwf as (Hlay & Hregs & Hlive & Hsec & _).
unfold layout_ok in Hlay.
destruct Hlay as ((Hs1 & Hs2) & Hm & (Ht1 & Ht2) & Htm & Hg & Hsm & (Hb1 & Hb2) & _).
unfold grant_ok, l_ACEIL in Hg.
destruct Hg as (Hp0 & Hpm & Hpe & Hpl & Hps). unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in Hpl.
destruct Hlive as (_ & _ & Hl & _).
destruct Hregs as (Hrw & _).
destruct Hsec as (_ & _ & _ & Hsf & _).
destruct (Hl p n Hin) as [(c & i & Hc & Hnth & Hpe') | (s & Hs & Hq & Hsn & Hpe')].
- pose proof (Hrw c Hc) as Hr.
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HJ & HK).
  pose proof (ClassSize_pos c Hc) as Hcs.
  assert (Hi : (i < length (r_st (pr Σ c)))%nat) by (apply nth_error_Some; rewrite Hnth; discriminate).
  assert (HIn : In (CkAlloc n) (r_st (pr Σ c))) by (eapply nth_error_In; eauto).
  rewrite Forall_forall in HJ. pose proof (HJ _ HIn) as (Hn1 & Hn2 & _).
  assert (Hiz : Z.of_nat i + 1 <= Z.of_nat (length (r_st (pr Σ c)))) by lia.
  assert (Hmul : (Z.of_nat i + 1) * ClassSize c <= Z.of_nat (length (r_st (pr Σ c))) * ClassSize c) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Hrz : 0 <= rz_size n) by (unfold rz_size; pose proof (Z.pow_nonneg 2 (rz_log n) ltac:(lia)) as Hpw; lia).
  assert (Hmul2 : 0 <= Z.of_nat i * ClassSize c) by (pose proof (Nat2Z.is_nonneg i); nia).
  unfold p_ubeg, p_abeg in Hpe'.
  unfold rtA_sp0. unfold SEGTOP_A, STACK_WIN, sp_window_lo, sp_window_hi in *.
  assert (Hc32 : c * 2 ^ 32 <= 31 * 2 ^ 32) by nia.
  assert (Hc0 : 0 <= c * 2 ^ 32) by nia.
  assert (Hmul3 : (Z.of_nat i + 1) * ClassSize c = Z.of_nat i * ClassSize c + ClassSize c) by ring.
  subst p. destruct Hpl; [left|right]; lia.
- rewrite Forall_forall in Hsf. pose proof (Hsf s Hs) as ((Hn1 & Hn2) & Hgs & _).
  unfold grant_ok, l_ACEIL in Hgs.
  destruct Hgs as (Hb0 & _ & Hbe & Hpl2 & Hbs). unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in Hpl2.
  pose proof (smsz_room (s_n s) ltac:(lia)) as Hroom.
  unfold s_ubeg in Hpe'. unfold rtA_sp0.
  unfold SEGTOP_A, STACK_WIN, sp_window_lo, sp_window_hi in *.
  subst n. subst p. destruct Hpl2; [left|right]; lia.
Qed.

Lemma rta_fsb_range : forall Σ m, ART_A Σ m -> 0 < l_FSB (lay Σ) /\ l_FSB (lay Σ) + 0xb09000 <= rtA_sp0 Σ - STACK_WIN.
Proof.
intros Σ m HA.
unfold ART_A in HA. destruct HA as [Hwf _].
unfold rt_wf in Hwf. destruct Hwf as (Hlay & _).
unfold layout_ok in Hlay.
destruct Hlay as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HgF & _).
unfold grant_ok, l_ACEIL in HgF. unfold rtA_sp0.
destruct HgF as (H0 & _ & H1 & _). split; lia.
Qed.

Lemma rta_live_fshadow_aux : forall Σ m p n f k, ART_A Σ m -> In (p, n) (live Σ) -> In (f, k) (frames Σ) ->
  p + n <= shad f \/ shad (f + fs_size k) <= p.
Proof.
intros Σ m p n f k HA Hl Hf.
pose proof (rta_live_shreg Σ m p n HA Hl) as H1.
pose proof (rta_frame_in Σ m f k HA Hf) as (_ & H2 & H3).
pose proof (rta_fsb_range Σ m HA) as (H4 & H5).
pose proof (rta_sp0_range Σ m HA) as H6.
unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in H1.
unfold shad, SHB. unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *.
destruct H1; [left; lia|right; destruct H6 as [H6a H6b]; assert (Hd : (f + fs_size k) / 8 <= 17592186044416) by (apply Z.div_le_upper_bound; lia); lia].
Qed.

Lemma rta_live_fshadow : forall Σ m p n f k, ART_A Σ m -> In (p, n) (live Σ) -> In (f, k) (frames Σ) ->
  p + n <= shad f \/ shad (f + fs_size k) <= p.
Proof.
intros Σ m p n f k HA Hl Hf. exact (rta_live_fshadow_aux Σ m p n f k HA Hl Hf).
Qed.
