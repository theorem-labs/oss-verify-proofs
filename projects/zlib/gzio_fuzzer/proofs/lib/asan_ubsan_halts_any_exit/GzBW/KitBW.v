(* SPDX-License-Identifier: MIT *)
(** * GzBW.KitBW — the caller buffers [Bs] across a frame push

    A walk that passes its own caller buffers on to a callee ([call_contract_A]'s [Bs], kit ) must
    show them accessible at the callee's entry, after its own frame stores.  Their shadow bytes lie below
    [0x10007fff8000] ([rng_top]: every [rng_class] range ends at or below [USTACK_TOP]); a frame lies in the stack
    window, above [0x7fff80000000 - STACK_WIN] ([af_sp0_win]); so the frame stores keep them ([bs_push]).
    Also the stream relations' frame form from the instance's keep laws ([zrd_frame_of_keep], [zri_frame_of_keep]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Mem Frame ImageA ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB ArtKeep.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section KitAW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** Every [rng_class] range is positive and ends at or below [USTACK_TOP]. *)
Lemma rng_top : forall Σ (m : mem) B n, ART RT Σ m -> rng_class RT Σ B n -> 0 < B /\ B + n <= USTACK_TOP.
Proof.
  intros Σ m B n HART [(p & k & Hin & H1 & H2) | [(f & k & Hin & H1 & H2) | [(H1 & H2) | (H1 & H2)]]];
    pose proof (af_sp0_range RT AF Σ m HART) as S0; unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  - pose proof (af_live_range RT AF Σ m p k HART Hin) as (P0 & P1 & _). unfold STACK_WIN in P1. lia.
  - pose proof (af_frames_range RT AF Σ m f k HART Hin) as (P0 & P1 & _). unfold STACK_WIN in P1. lia.
  - lia.
  - lia.
Qed.

(** A store in the stack window keeps an accessible range's shadow bytes. *)
Lemma acc_push : forall Σ (m m' : mem) B n L H, ART RT Σ m -> acc bsegs m B n -> munch [(L, H)] m m' ->
  0 <= B -> B + n <= USTACK_TOP -> rt_sp0 RT Σ - STACK_WIN <= L -> acc bsegs m' B n.
Proof.
  intros Σ m m' B n L H HART Hacc MU HB Hn HL i Hi. destruct (Hacc i Hi) as (b & Hb & Hok). exists b.
  split; [| exact Hok].
  eapply bytes_at_transport; [exact Hb| exact MU|]. cbn [disjoint_from length Z.of_nat]. split; [| exact I]. left.
  pose proof (af_sp0_win RT AF Σ m HART) as W.
  assert (D : (B + i) / 8 <= USTACK_TOP / 8) by (apply Z.div_le_mono; lia).
  unfold shad, SHB, USTACK_TOP, STACK_WIN in *. lia.
Qed.

(** A walk's caller buffers, from its entry to a callee's after its frame stores. *)
Lemma bs_push : forall Σ (m m' : mem) L H (Bs : list (Z * Z)), ART RT Σ m -> munch [(L, H)] m m' ->
  rt_sp0 RT Σ - STACK_WIN <= L ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) Bs ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m' B n /\ rng_class RT Σ B n) Bs.
Proof.
  intros Σ m m' L H Bs HART MU HL HB. refine (Forall_impl _ _ HB). intros [B n] Hb Hn.
  destruct (Hb Hn) as [Hacc Hrng]. split; [| exact Hrng].
  destruct (rng_top Σ m B n HART Hrng) as [H0 Htop].
  exact (acc_push Σ m m' B n L H HART Hacc MU ltac:(lia) Htop HL).
Qed.

(** A caller buffer at or above a frame's sp is on the stack ([rng_class]'s stack branch: the heap, the fake frames
    and the static ranges all lie below the stack window), so after any call that keeps [rt_sp0] and [rt_vsh] it is
    still accessible ([ArtKeep.art_acc_stack_keep]: below the ceiling by [af_acc_stack], above it the client's VLA
    shadow is the same) and of the same class. *)
Lemma bs_stack_after : forall Σ Σ' (m m' : mem) (sp : Z) (Bs : list (Z * Z)), ART RT Σ m -> ART RT Σ' m' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ -> rt_sp0 RT Σ - STACK_WIN <= sp ->
  Forall (fun '(B, _) => sp <= B) Bs ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) Bs ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m' B n /\ rng_class RT Σ' B n) Bs.
Proof.
  intros Σ Σ' m m' sp Bs HART HART' Esp0 Evsh Hsp Hab HB.
  pose proof (af_sp0_range RT AF Σ m HART) as S0.
  rewrite Forall_forall in Hab, HB |- *. intros [B n] Hin Hn.
  specialize (Hab (B, n) Hin). specialize (HB (B, n) Hin). cbv beta iota in Hab, HB.
  destruct (HB Hn) as [Hacc Hrng].
  assert (Hst : rt_sp0 RT Σ - STACK_WIN + 64 <= B /\ B + n <= USTACK_TOP - 10).
  { destruct Hrng as [(p & k & Hp & H1 & H2) | [(f & k & Hf & H1 & H2) | [Hs | (H1 & H2)]]].
    - pose proof (af_live_range RT AF Σ m p k HART Hp) as (_ & P1 & _). lia.
    - pose proof (af_frames_range RT AF Σ m f k HART Hf) as (_ & P1 & _). lia.
    - exact Hs.
    - unfold SEGTOP_A, STACK_WIN in *. lia. }
  split.
  - apply (art_acc_stack_keep RT AF Σ Σ' m m' B n HART HART' Evsh Esp0); [lia| lia| exact Hacc].
  - right. right. left. rewrite Esp0. exact Hst.
Qed.

(** The same for a prefix of one such buffer (gzputs hands gz_write its string without the NUL). *)
Lemma bs_stack_sub : forall Σ Σ' (m m' : mem) (sp B n n' : Z), ART RT Σ m -> ART RT Σ' m' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ -> rt_sp0 RT Σ - STACK_WIN <= sp -> sp <= B -> 0 < n ->
  0 <= n' <= n -> acc bsegs m B n -> rng_class RT Σ B n -> acc bsegs m' B n' /\ rng_class RT Σ' B n'.
Proof.
  intros Σ Σ' m m' sp B n n' HART HART' Esp0 Evsh Hsp HB Hn Hn' Hacc Hrng.
  pose proof (af_sp0_range RT AF Σ m HART) as S0.
  assert (Hst : rt_sp0 RT Σ - STACK_WIN + 64 <= B /\ B + n <= USTACK_TOP - 10).
  { destruct Hrng as [(p & k & Hp & H1 & H2) | [(f & k & Hf & H1 & H2) | [Hs | (H1 & H2)]]].
    - pose proof (af_live_range RT AF Σ m p k HART Hp) as (_ & P1 & _). lia.
    - pose proof (af_frames_range RT AF Σ m f k HART Hf) as (_ & P1 & _). lia.
    - exact Hs.
    - unfold SEGTOP_A, STACK_WIN in *. lia. }
  split.
  - pose proof (art_acc_stack_keep RT AF Σ Σ' m m' B n HART HART' Evsh Esp0 ltac:(lia) ltac:(lia) Hacc) as Hacc'.
    intros i Hi. apply Hacc'. lia.
  - right. right. left. rewrite Esp0. lia.
Qed.

(** Stores inside a live chunk and in the stack from [f] up keep [ART] (GzBS/GzWalkAS's [art_live_store], with a frame). *)
Lemma art_live_frame_store : forall Σ (m m' : mem) p n a b f h, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p <= a ->
  b <= p + n -> rt_sp0 RT Σ - STACK_WIN <= f -> h <= USTACK_TOP -> munch [(a, b); (f, h)] m m' -> wmono bsegs m m' ->
  ART RT Σ m'.
Proof.
  intros Σ m m' p n a b f h H Hin Ha Hb Hf Hh MU WM.
  apply (af_frame RT AF Σ m m' f H Hf); [| exact WM].
  intros x Hx. apply MU. cbn [outside]. split; [| split; [| exact I]].
  - intros Hab. apply Hx. right; right; left. exists p, n. split; [exact Hin| lia].
  - intros Hab. apply Hx. left. lia.
Qed.

End KitAW.

(** A pure callee ([mret] of its result, a [call_contract_A] whose act is [mret a]): the walk goes on from its post
    at that result and the same model state. *)
Section PureA.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St : Type}.

Lemma implMA_pure_seq : forall {A B : Type} (a : A) (s : St) (Q0 : A -> St -> config -> Prop) (act : @M St B)
    (Q : B -> St -> config -> Prop) c,
  implMA bsegs node nstep obsF (mret a) s Q0 c ->
  (forall c', Q0 a s c' -> implMA bsegs node nstep obsF act s Q c') ->
  implMA bsegs node nstep obsF act s Q c.
Proof.
  intros A B a s Q0 act Q c H Hk.
  assert (Hu : unr_free node nstep (mret a s) (cfg_model c) /\ prog_free node nstep (mret a s) (cfg_model c)).
  { split; [intros tr mo' Hp; cbn in Hp; decompose [and] Hp; discriminate| exact I]. }
  specialize (H Hu).
  eapply implMA_cps with (P' := fun c' => Q0 a s c' /\ obsF (cfg_model c) (cfg_model c')).
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs | idtac ].
  - eapply cps_conseq; [exact H | intros c0 E; exact E |].
    intros c' (a' & s' & mo1 & Hp & Ho & Hq). cbn in Hp. decompose [and] Hp.
    repeat match goal with E : Exc.Ok _ = Exc.Ok _ |- _ => inversion E; clear E end.
    subst. split; [exact Hq| exact Ho].
  - intros c' (Hq & Ho). split; [exact Ho| exact (Hk c' Hq)].
Qed.

End PureA.

(** A [call_contract_A] with a weaker result (GzContracts' [call_contract_mono]). *)
Section CCMono.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.


End CCMono.

(** The stream relations' frame form (GzBS/GzWalkAS's [head_storeA] takes it), from the instance's keep laws. *)
Section ZFrame.
Context {ptr DS IS : Type}.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).

Lemma zrd_frame_of_keep : zrd_keep_law bsegs addr zrd dblocks ->
  forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Proof.
  intros Hk b W m m' S d H MU WM D1 D2. apply (Hk b m m' S d H).
  apply (disj_all_keeps bsegs W _ m m' MU WM). unfold disj_all. constructor; [| exact D2].
  cbn [fst snd]. replace (S + ZSTREAM_SIZE - (S + ZSTREAM_PUB)) with (ZSTREAM_SIZE - ZSTREAM_PUB) by lia. exact D1.
Qed.

Lemma zri_frame_of_keep : zri_keep_law bsegs addr zri iblocks ->
  forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Proof.
  intros Hk W m m' S i H MU WM D1 D2. apply (Hk m m' S i H).
  apply (disj_all_keeps bsegs W _ m m' MU WM). unfold disj_all. constructor; [| exact D2].
  cbn [fst snd]. replace (S + ZSTREAM_SIZE - (S + ZSTREAM_PUB)) with (ZSTREAM_SIZE - ZSTREAM_PUB) by lia. exact D1.
Qed.

End ZFrame.

(** A writing handle with the API invariant is [api_ok] again from what an internal call gives back
    ([api_of_w] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzFlush.v). *)
Lemma api_of_wA : forall {ptr DS IS : Type} (g : gzst ptr DS IS),
  g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> src_ok g -> room_ok g ->
  (s_ain (g_strm g) <> 0 -> in_off g = 0) -> src_in g -> size_want g -> api_ok (Some g).
Proof.
  intros ptr DS IS g Hm Hfr Hmsg Hout Hsrc Hroom Hflat Hsi Hsw g' E. injection E as <-.
  split; [exact Hsrc|]. split.
  - intros _. split; [exact Hfr|]. split; [exact Hroom|]. split; [exact Hsi|].
    split; [exact Hmsg|]. split; [exact Hout| split; [exact Hflat | exact Hsw]].
  - intros Hr. exfalso. rewrite Hm in Hr. unfold GZ_WRITE, GZ_READ in Hr. discriminate.
Qed.

(** The fields' C ranges survive clearing [seek].  1.4: gz_ok holds the ghost
    seek to [skip <> 0] (set_skip14), so 1.3.1's text (any handle) is false; a handle whose skip is 0 keeps it, and
    clearing the skip itself ([gz_ok_skip0A], 1.4's gz_zero) keeps gz_ok. *)
Lemma gz_ok_seek0A : forall {ptr DS IS : Type} (g : gzst ptr DS IS), gz_ok g -> g_skip g = 0 -> gz_ok (set_seek 0 g).
Proof.
  intros ptr DS IS g H Hs. unfold gz_ok in *. destruct g; cbn in *. subst. cbn in *. unfold in_int in *. intuition lia.
Qed.

Lemma gz_ok_skip0A : forall {ptr DS IS : Type} (g : gzst ptr DS IS), gz_ok g -> gz_ok (set_skip14 0 g).
Proof. intros ptr DS IS g H. unfold gz_ok, set_skip14 in *. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

(** What a wrapper keeps of the entry handle [g0] in a handle [g'] ([w_ok] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzFlush.v): the API invariant,
    the mode (writing), the fd, no more position used, and [x.pos] not lowered. *)
Definition w_okA {ptr DS IS : Type} (g0 g' : gzst ptr DS IS) : Prop :=
  api_ok (Some g') /\ g_mode g' = g_mode g0 /\ g_mode g0 = GZ_WRITE /\ g_fd g' = g_fd g0 /\ gz_used g' <= gz_used g0
  /\ x_pos (g_x g0) <= x_pos (g_x g').

(** What an internal call gives back keeps [w_okA] ([w_ok_back] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzFlush.v). *)
Lemma w_ok_backA : forall {ptr DS IS : Type} (g0 g g' : gzst ptr DS IS),
  w_okA g0 g -> fresh_ok g' -> msg_ok g' -> out_ok g' -> w_back g g' -> gz_used g' <= gz_used g0 ->
  x_pos (g_x g) <= x_pos (g_x g') ->
  ((s_ain (g_strm g) <> 0 -> in_off g = 0) -> s_ain (g_strm g') <> 0 -> in_off g' = 0) -> w_okA g0 g'.
Proof.
  intros ptr DS IS g0 g g' (Hapi & Emd & Hmw & Efd & Hu & Hx) Hfr Hmsg Hout (Emd' & Efd' & Hsr & Hsi & Hsw) Hu' Hx' Hfb.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa (eq_trans Emd Hmw)) as (_ & Hroom & Hsrc0 & _ & _ & Hflat & Hsz0).
  destruct (Hsr Hsrc Hroom) as [Hsrc' Hroom'].
  split; [apply api_of_wA; [rewrite Emd', Emd; exact Hmw | exact Hfr | exact Hmsg | exact Hout | exact Hsrc'
                          | exact Hroom' | exact (Hfb Hflat) | exact (Hsi Hsrc0) | exact (Hsw Hsz0)]|].
  split; [rewrite Emd'; exact Emd|]. split; [exact Hmw|]. split; [rewrite Efd'; exact Efd|]. split; lia.
Qed.

(** A model [ret] bound to a continuation is the continuation's run (mbind on mret computes). *)
Lemma implMA_mret_bind : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop)
    (obs : Model -> Model -> Prop) {St A B : Type} (a : A) (k : A -> @M St B) (s : St)
    (Q : B -> St -> config -> Prop) (c : config),
  implMA bsegs node nstep obs (k a) s Q c -> implMA bsegs node nstep obs (mbind (mret a) k) s Q c.
Proof. intros nstep obs St A B a k s Q c H. exact H. Qed.

(** sext.w of a register holding a C int's word ([addiw] reads it as [v mod 2^64]; [sextw_c2w] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzPuts.v). *)
Lemma swrap32_mod64 : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> bv_swrap 32 (v mod 18446744073709551616 + 0) = v.
Proof.
  intros v Hv. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  change 18446744073709551616 with (2 ^ 64). rewrite (Z.mod_eq v (2 ^ 64)) by lia.
  replace (v - 2 ^ 64 * (v / 2 ^ 64) + 2 ^ 31) with ((v + 2 ^ 31) + (- (2 ^ 32 * (v / 2 ^ 64))) * 2 ^ 32) by lia.
  rewrite Z_mod_plus_full. rewrite (Z.mod_small (v + 2 ^ 31)) by lia. lia.
Qed.

(** [w_okA] of the entry handle is a step of no bytes. *)
Lemma w_ok_stepA : forall {ptr DS IS : Type} (g0 g' : gzst ptr DS IS), w_okA g0 g' -> gz_step (Some g0) (Some g') 0.
Proof.
  intros ptr DS IS g0 g' (_ & Emd & _ & Efd & Hu & Hx). split; [intros E; discriminate|].
  intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-. split; [exact Emd|]. split; [exact Efd|]. lia.
Qed.
