(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2ShA — r5 (g-residue,           ;       's ASan composition,           s1), for           's
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      freeze.  r5 (         ,                  ; the second amendment of        ): LA1 loses its free-stack conjunct
      (false at the real arm's poisoned frame with law_pop), which becomes [zfree] and the per-step LA1b
      [law_sha_free].  r3 (      ;            YES        /       ): LA2 keeps a client byte's shadow only outside the call's
      footprint (the fake-frame releases write the caller's frame shadow); LA5 [law_sha_apart] (a client byte's
      shadow byte is no client byte) discharges that premise for every footprint made of client memory
      ([sha_keep]), on both arms of the fake-stack call.  r2 (      ): LA4 is per byte (shad x < lo for every client byte x), with the aligned-block corollary
      [sha_place_al]; LA1 keeps its free-stack conjunct (deflate_step's *moved slots need it).  r1: LA2 keeps the shadow of EVERY client byte, written or not (ASan's callees change shadow only
      for their own frames and for chunks they free or allocate, none of it client memory); so no harness
      contract's post restates the run's shadow.  Definitions only: the shadow layer the M2 / M3 composition on the round-trip ASan image (RtImageA)
      carries and the four laws of [env] / [frame] / [client] it takes as Section hypotheses (beside
      [GzEnvLaws.env_laws]).

    The composition stays generic in env / frame / client, as the plain one is; only the instance binds them (to the
    world where this image's callees are proved: gzio's ASan world, A/RT_iface, by relocation; g-residue       ).
    - [sha_consts]: the image's ASan constants, which every ASan walk of the harness reads: the shadow offset
      through the GOT ([UA_run_end.rta_shadow_cells]) and the use-after-return flag through the GOT, which reads 1
      (the entry's walk takes both arms of the fake-stack call).
    - [sha_run m A k]: k zero shadow granules from the 8-aligned A.
    - [rsha]: the run's 40 and the plan's 54 granules, which the composition carries beside rcore from the
      entry's frame setup to its release; each call keeps them by [law_sha_frame] (both blocks are client memory
      of every callee: the entry's frame, real or fake).
    - The laws (instance obligations, never top premises; the layout facts are the ASan runtime's start-up state,
      as gzio's A/RT_init_mem and RT_iface.client_consts prove them):
      (LA1) [law_sha_env]: env holds the constants and the GOT's shadow-offset cell lies below lo (r5: the
            free-stack conjunct moved to LA1b and to the deflate_step contracts' pres);
      (LA1b, r5) [law_sha_free]: a step taken with env at its sp keeps zero any zero shadow granule of the free
            stack [lo, sp) outside its footprint;
      (LA2) [law_sha_frame]: a call keeps the shadow byte of every client byte outside its footprint (r3);
      (LA3) [law_sha_owned]: every owned block is addressable (ASan's allocator unpoisons a live chunk's bytes);
      (LA4) [law_sha_place]: the shadow byte of every client byte lies below lo;
      (LA5) [law_sha_apart]: the shadow byte of a client byte is no client byte (r3). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.UA_run_end.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

(** the GOT cell of the runtime's use-after-return flag (UA_rt_entry_plan.lfa_flag_got, restated so this layer
    does not wait on the entry walks' build) *)
Definition rta_flag_got : Z := 0xbe688.

(** the image's ASan constants: the shadow offset through the GOT, and the use-after-return flag (1) *)
(** r6: the image tables the plan part reads behind ASan's check: UA_rt_settings_decode's rta_strategy_table,
    UA_rt_entry_plan's lfa_dtab / lfa_itab (restated here, so this layer does not wait on the entry walks' build).
    ASan's start-up leaves an instrumented global's own bytes addressable, and nothing writes their shadow. *)
Definition rta_strategy_tbl : Z := 0x21080.
Definition rta_dflush_tbl : Z := symaddr (RtSymsA.s_rt_deflate_flush_f + 0x0).  (* v6: = lfa_dtab (the relayed literal was 8 bytes low) *)
Definition rta_iflush_tbl : Z := 0x21020.
Definition sha_tables (m : mem) : Prop :=
  acc psegs m rta_strategy_tbl 20 /\ acc psegs m rta_dflush_tbl 20 /\ acc psegs m rta_iflush_tbl 20.

(** r6 (         ,           's form): the image's bounds, its first segment's base and its last segment's end
    (rta_psegs: r-- from        , r-x, rw-, rw- to         ) *)
Definition rta_img_lo : Z := 0x10000.
Definition rta_img_hi : Z := 0x5fc000.

(** r6: the flag is a global of the runtime, inside the image (segment 1 reads it after carving its frame, so it
    must lie apart from the free stack; with law_lo_img, the image lies below lo) *)
Definition sha_consts (m : mem) : Prop :=
  UA_run_end.rta_shadow_cells m
  /\ (exists FA : Z, ro_cells psegs m rta_flag_got [C8 (wz FA)] /\ ro_cells psegs m FA [C4 (wz 1)]
                     /\ rta_img_lo <= FA /\ FA + 4 <= rta_img_hi)
  /\ sha_tables m.

(** [k] zero shadow granules from the 8-aligned [A] *)
Definition sha_run (m : mem) (A : Z) (k : nat) : Prop := A mod 8 = 0 /\ zshR psegs m A k.

(** the run's and the plan's shadow (the composition's invariant beside rcore) *)
Definition rsha (m : mem) (R PL : Z) : Prop := sha_run m R 40 /\ sha_run m PL 54.

Section Laws.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

(** (LA1) env holds the constants; the shadow-offset cell lies below lo.  r5 (g-residue       ,    /           
    YES        /       ): the free-stack conjunct is GONE.  Stated per env, at every sp, it is false at a reachable
    state: law_pop takes env at the real arm's frame pointer FR (a callee's pre) up to sp0, over the harness's live,
    poisoned frame (      ZzLA1PopProbe.la1_pop_clash).  The free stack's zero shadow is now a per-step law (LA1b,
    [law_sha_free]) and a call-site premise of the two deflate_step contracts, the only readers. *)
Definition law_sha_env : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo ->
  sha_consts m /\ rta_shadow_dyn + 8 <= lo.

(** r5: the free stack below [sp] has zero shadow, granule by granule (M3's entry premise, the driver's to give) *)
Definition zfree (m : mem) (lo sp : Z) : Prop :=
  forall a, lo <= a -> a + 8 <= sp -> a mod 8 = 0 -> zshR psegs m a 1.

(** (LA1b, r5) a step taken with env at its sp keeps zero any zero shadow granule of the free stack [lo, sp) that
    lies outside its footprint (ASan's instrumented frames unpoison at their exits; the harness's own shadow writes
    are in their footprint, LA6).  The env premise is load-bearing: memory holds bytes only below UTOP
    (Lib.Mem.mem_inv), so no instance keeps the shadow of granules above it for a frame at an arbitrary sp
    (found by the r5 instance, RtEnvA5). *)
Definition law_sha_free : Prop :=
  forall c s s' m m' O sp tp lo X a,
  env c s m O sp tp lo -> frame c s s' m m' sp X -> lo <= a -> a + 8 <= bv_unsigned sp -> a mod 8 = 0 ->
  outside X (shad a) -> zshR psegs m a 1 -> zshR psegs m' a 1.

(** (LA2) a call keeps the shadow byte of every client byte outside its footprint (r3: the fake-frame releases
    write the shadow of the caller's own frame, and that shadow is their footprint; gzio's GzEnvA.gframeA form) *)
Definition law_sha_frame : Prop :=
  forall c s s' m m' sp X a n x,
  frame c s s' m m' sp X -> client c s sp a n -> a <= x < a + n -> outside X (shad x) ->
  m' (wa (shad x)) = m (wa (shad x)).

(** (LA5, r3) the shadow byte of a client byte is no client byte (on the fake arm the run and its footprints lie
    below lo with the shadow, so lo does not separate them) *)
Definition law_sha_apart : Prop :=
  forall c s m O sp tp lo a n b k x, env c s m O sp tp lo -> client c s sp a n -> client c s sp b k ->
  a <= x < a + n -> b <= shad x < b + k -> False.

(** a footprint made of client memory *)
Definition xin_client (c : Cl) (s : St) (sp : word) (X : list (Z * Z)) : Prop :=
  Forall (fun iv => exists b k, client c s sp b k /\ b <= fst iv /\ snd iv <= b + k) X.

Lemma xin0 : forall c s sp, xin_client c s sp [].
Proof using client. intros. constructor. Qed.

Lemma xin1 : forall c s sp b k l h, client c s sp b k -> b <= l -> h <= b + k -> xin_client c s sp [(l, h)].
Proof using client. intros c s sp b k l h CL H1 H2. constructor; [exists b, k; cbn [fst snd]; split; [exact CL| split; assumption]| constructor]. Qed.

Lemma xin2 : forall c s sp b k l h b2 k2 l2 h2, client c s sp b k -> b <= l -> h <= b + k ->
  client c s sp b2 k2 -> b2 <= l2 -> h2 <= b2 + k2 -> xin_client c s sp [(l, h); (l2, h2)].
Proof using client.
  intros c s sp b k l h b2 k2 l2 h2 C1 H1 H2 C2 H3 H4. constructor; [exists b, k; cbn [fst snd]; split; [exact C1| split; assumption]|].
  constructor; [exists b2, k2; cbn [fst snd]; split; [exact C2| split; assumption]| constructor].
Qed.

(** where a client block lies (GzEnvLaws.law_client_stack, r3): below lo or above sp; folded, so that lia does not
    split it in every goal *)
Definition rlp (a n lo sp : Z) : Prop := a + n <= lo \/ sp <= a.

Lemma rlp_of : forall c s m O sp tp lo a n, law_client_stack env client -> env c s m O sp tp lo ->
  client c s sp a n -> rlp a n lo (bv_unsigned sp).
Proof. intros c s m O sp tp lo a n LCS E CL. exact (LCS c s m O sp tp lo a n E CL). Qed.

(** LA5 over blocks: the shadow of a client block is apart from every client block *)
Lemma sha_apart_iv : forall c s m O sp tp lo a n b k, law_sha_apart -> env c s m O sp tp lo ->
  client c s sp a n -> client c s sp b k -> 0 < n -> 0 < k -> shad (a + n - 1) < b \/ b + k <= shad a.
Proof.
  intros c s m O sp tp lo a n b k LSA E CA CB N0 K0.
  destruct (Z.lt_ge_cases (shad (a + n - 1)) b) as [H1|H1]; [left; exact H1|].
  destruct (Z.le_gt_cases (b + k) (shad a)) as [H2|H2]; [right; exact H2|]. exfalso.
  destruct (Z.le_gt_cases b (shad a)) as [H3|H3].
  - exact (LSA c s m O sp tp lo a n b k a E CA CB ltac:(lia) ltac:(lia)).
  - set (x := 8 * (b - SHB)).
    assert (SX : shad x = b) by (unfold x, shad; rewrite Z.mul_comm, Z.div_mul by lia; lia).
    assert (XL : a <= x < a + n).
    { unfold x. unfold shad in H1, H3. Z.div_mod_to_equations. lia. }
    exact (LSA c s m O sp tp lo a n b k x E CA CB XL ltac:(rewrite SX; lia)).
Qed.

(** ... for one byte, and for an 8-aligned block of whole granules *)
Lemma sha_apart_1 : forall c s m O sp tp lo a b k, law_sha_apart -> env c s m O sp tp lo ->
  client c s sp a 1 -> client c s sp b k -> 0 < k -> shad a + 1 <= b \/ b + k <= shad a.
Proof.
  intros c s m O sp tp lo a b k LSA E CA CB K0.
  destruct (sha_apart_iv c s m O sp tp lo a 1 b k LSA E CA CB ltac:(lia) K0) as [H|H]; [left| right; exact H].
  replace (a + 1 - 1) with a in H by lia. lia.
Qed.

Lemma sha_apart_8 : forall c s m O sp tp lo a n b k, law_sha_apart -> env c s m O sp tp lo ->
  client c s sp a n -> a mod 8 = 0 -> 0 < n -> n mod 8 = 0 -> client c s sp b k -> 0 < k ->
  shad a + n / 8 <= b \/ b + k <= shad a.
Proof.
  intros c s m O sp tp lo a n b k LSA E CA A8 N0 N8 CB K0.
  destruct (sha_apart_iv c s m O sp tp lo a n b k LSA E CA CB N0 K0) as [H|H]; [left| right; exact H].
  clear - H A8 N0 N8. unfold shad in *. Z.div_mod_to_equations. lia.
Qed.

(** LA2 + LA5: a call whose footprint is client memory keeps the shadow of every client byte *)
Lemma sha_keep : forall c s s' m m' sp X O tp lo a n,
  law_sha_frame -> law_sha_apart -> env c s m O sp tp lo -> frame c s s' m m' sp X -> xin_client c s sp X ->
  client c s sp a n -> forall x, a <= x < a + n -> m' (wa (shad x)) = m (wa (shad x)).
Proof.
  intros c s s' m m' sp X O tp lo a n LSF LSA E F XC CL x Hx.
  apply (LSF c s s' m m' sp X a n x F CL Hx). clear F. induction XC as [|[l h] X' [b [k [CB [H1 H2]]]] _ IH].
  - exact I.
  - cbn [outside]. cbn [fst snd] in H1, H2. split; [| exact IH].
    intros Hin. exact (LSA c s m O sp tp lo a n b k x E CL CB Hx ltac:(lia)).
Qed.

(** (LA3) every owned block is addressable *)
Definition law_sha_owned : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo ->
  Forall (fun pn => acc psegs m (addr (fst pn)) (snd pn)) O.

(** (LA4) the shadow byte of every client byte lies below lo (r2: per byte, so an unaligned block's last shadow
    byte is covered; r1's "below every client block" half dropped: it is false for a client chunk below the shadow
    region, and lo <= sp gives what the re-proofs used it for) *)
Definition law_sha_place : Prop :=
  forall c s m O sp tp lo a n x, env c s m O sp tp lo -> client c s sp a n -> a <= x < a + n -> shad x < lo.

(** (LA7, r7: g-residue       , the one-shot pass of RtM2WholeA) the shadow byte of a client byte is no owned
    byte: the harness's writes of its frame's shadow (W2 / W4 / W8) miss the blocks compress2 and uncompress2 read.
    The companion of law_client_sep (client bytes apart from owned blocks) and LA5 (the shadow byte of a client
    byte is no client byte).  At RtEnvA5 client memory lies below UTOP and every owned block apart from the shadow
    region. *)
Definition law_sha_own_apart : Prop :=
  forall c s m O sp tp lo a n x, env c s m O sp tp lo -> client c s sp a n -> a <= x < a + n ->
  Forall (fun iv => shad x < fst iv \/ snd iv <= shad x) (fp_of addr O).

(** LA4 at an 8-aligned block: its (n + 7) / 8 granules lie below lo *)
Lemma sha_place_al : forall c s m O sp tp lo a n, law_sha_place -> env c s m O sp tp lo -> client c s sp a n ->
  a mod 8 = 0 -> 0 < n -> shad a + (n + 7) / 8 <= lo.
Proof.
  intros c s m O sp tp lo a n LSP E CL A8 N0.
  pose proof (LSP c s m O sp tp lo a n (a + n - 1) E CL ltac:(lia)) as H. unfold shad in *.
  Z.div_mod_to_equations. lia.
Qed.

End Laws.
