(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require MWarm MWarmG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require D_libiface D_clx L_libA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* Definitions                                                               *)
(* ------------------------------------------------------------------------- *)

(** The caller's own memory besides its stack and statics: its live heap chunks and its fake frames. *)
Record gclA := mkGClA { clA_live : list (Z * Z); clA_frames : list (Z * nat) }.

Definition apart (a b : Z * Z) : Prop := snd a <= fst b \/ snd b <= fst a.
Definition chunk_iv (pn : Z * Z) : Z * Z := (fst pn, fst pn + snd pn).
Definition frame_iv (fk : Z * nat) : Z * Z := (fst fk, fst fk + fs_size (snd fk)).

(** An owned block: positive, nonempty, 16-aligned (ASan's malloc), below the stack's low bound, outside the image
    ([RT_iface.af_live_range] at the call that made it), outside the shadow ([GzB/ArtIsn.rta_live_shadow]), and at
    most WARM_N = 65536 bytes (malloc_specA's range: the interceptors' length bounds hold on owned blocks). *)
Definition owned_ok (lo : Z) (iv : Z * Z) : Prop :=
  0 < fst iv /\ fst iv mod 16 = 0 /\ snd iv <= lo /\ (snd iv <= 0x10000 \/ SEGTOP_A <= fst iv) /\ fst iv < snd iv
  /\ (snd iv <= shad 0 \/ shad USTACK_TOP <= fst iv) /\ snd iv - fst iv <= 65536.

(** Outside the image: below its first 64 KiB or at or above its top (the caller's chunks and frames, by
    [RT_iface.af_live_range] / [af_frames_range] where they were made). *)
Definition img_out (iv : Z * Z) : Prop := snd iv <= 0x10000 \/ SEGTOP_A <= fst iv.

(** An owned block's mallocng slot in the model heap. *)
Definition oslot (pn : gptr * Z) := fst (fst (fst pn)).

Definition genvA (c : gclA) (s : GSt) (m : mem) (O : list (gptr * Z)) (sp tp : word) (lo : Z) : Prop :=
  stk bsegs m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp /\ SEGTOP_A <= lo /\ bv_unsigned sp <= USTACK_TOP
  /\ mem_inv bsegs m /\ gfd_ok s
  /\ Forall (owned_ok lo) (fp_of gaddr O)
  /\ Forall (fun pn => snd (chunk_iv pn) <= lo /\ Forall (apart (chunk_iv pn)) (fp_of gaddr O)) (clA_live c)
  /\ Forall (fun fk => snd (frame_iv fk) <= lo /\ Forall (apart (frame_iv fk)) (fp_of gaddr O)) (clA_frames c)
  /\ List.NoDup (clA_live c)
  /\ List.NoDup (map (fun pn => (gaddr (fst pn), snd pn)) O)
  /\ shad USTACK_TOP <= lo
  /\ MWarmG.warm_gz (map fst O) s
  /\ List.NoDup (map oslot O)
  /\ Forall (fun pn => 0 < snd pn) (clA_live c)
  /\ Forall (fun pn => img_out (chunk_iv pn)) (clA_live c)
  /\ Forall (fun fk => img_out (frame_iv fk)) (clA_frames c)
  /\ L_libA.LIB_A m.

Definition keptA (c : gclA) (sp a : Z) : Prop :=
  sp <= a \/ client_static a \/ in_live (clA_live c) a \/ in_fframe (clA_frames c) a
  \/ (exists f k, In (f, k) (clA_frames c) /\ 0 <= f /\ shad f <= a < shad (f + fs_size k)).

Definition gframeA (c : gclA) (s s' : GSt) (m m' : mem) (sp : word) (X : list (Z * Z)) : Prop :=
  (forall a, 0 <= a < 2 ^ 64 -> keptA c (bv_unsigned sp) a -> outside X a ->
     m' (wa a) = m (wa a) /\ (wview bsegs m (wa a) <> None -> wview bsegs m' (wa a) <> None))
  /\ ps_so (gs_p s') = ps_so (gs_p s) /\ ps_fa (gs_p s') = ps_fa (gs_p s)
  /\ ghost_keep s s'.

(** The caller's own memory a call may be handed: its stack above [sp], a client static, one of its chunks or
    one of its fake frames (below the frame's last 8 bytes, as [RT_iface.in_fframe]). *)
Definition gclientA (c : gclA) (s : GSt) (sp : word) (A n : Z) : Prop :=
  (bv_unsigned sp <= A /\ A + n <= USTACK_TOP)
  \/ (exists lo hi, In (lo, hi) CLIENT_STATIC /\ lo <= A /\ A + n <= hi
                    /\ (forall x, A <= x < A + n -> ~ in_ranges RT_STATIC x)
                    /\ (forall x, A <= x < A + n -> ~ in_ranges D_libiface.LIB_FP x))
  \/ (exists p k, In (p, k) (clA_live c) /\ p <= A /\ A + n <= p + k)
  \/ (exists f k, In (f, k) (clA_frames c) /\ f <= A /\ A + n <= f + fs_size k - 8).

(* ------------------------------------------------------------------------- *)
(* Facts about the definitions                                               *)
(* ------------------------------------------------------------------------- *)

Lemma wa_unsigned_idA : forall w : word, wa (bv_unsigned w) = w.
Proof. intros w. unfold wa. apply Z_to_bv_bv_unsigned. Qed.

Lemma outside_of_forallA : forall W a, (forall iv, In iv W -> ~ (fst iv <= a < snd iv)) -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; [exact I|]. cbn. split.
  - exact (H (l, h) (or_introl eq_refl)).
  - apply IH. intros iv Hiv. apply H. right. exact Hiv.
Qed.

Lemma stk_wmono_A : forall (m m' : mem) lo hi, stk bsegs m lo hi -> wmono bsegs m m' -> stk bsegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [Hw _]. pose proof (W _ Hw) as Hw'. split; [exact Hw' | exact (wview_mrd_A m' _ Hw')].
Qed.

Lemma fs_size_pos : forall k, 64 <= fs_size k.
Proof.
  intros k. unfold fs_size. rewrite Z.shiftl_mul_pow2 by lia.
  assert (0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia). lia.
Qed.

(** The client statics lie inside the image, above its first 64 KiB. *)
Lemma cstatic_range : forall lo hi, In (lo, hi) CLIENT_STATIC -> 0xc86e0 <= lo /\ hi <= 0x6265f8.
Proof.
  intros lo hi H. unfold CLIENT_STATIC in H. cbn [In] in H.
  destruct H as [E|[E|[E|[E|[]]]]]; injection E as <- <-; lia.
Qed.

Lemma client_static_range : forall a, client_static a -> 0xc86e0 <= a < 0x6265f8.
Proof.
  intros a ((lo & hi & Hin & Ha) & _). destruct (cstatic_range lo hi Hin). lia.
Qed.

(** An owned block and a byte of another region. *)
Lemma owned_apart_static : forall lo iv a, owned_ok lo iv -> 0xc86e0 <= a < 0x6265f8 -> ~ (fst iv <= a < snd iv).
Proof. intros lo iv a (_ & _ & _ & H & _) Ha. unfold SEGTOP_A in H. lia. Qed.

Lemma apart_not_in : forall iv1 iv2 a, apart iv1 iv2 -> fst iv1 <= a < snd iv1 -> ~ (fst iv2 <= a < snd iv2).
Proof. intros iv1 iv2 a H Ha. unfold apart in H. lia. Qed.

(** The lib's cells are client statics, inside the image. *)
Lemma lib_staticA : forall x, in_ranges D_libiface.LIB_FP x -> client_static x.
Proof. intros x Hx. exact (proj1 (D_clx.LIB_img x Hx)). Qed.

Lemma lib_rangeA : forall x, in_ranges D_libiface.LIB_FP x -> 0x10000 <= x < SEGTOP_A.
Proof. intros x Hx. pose proof (client_static_range x (lib_staticA x Hx)). unfold SEGTOP_A. lia. Qed.


(** [LIB_A] across a write that misses the lib's cells. *)
Lemma lib_munchA : forall (m m' : mem) W, L_libA.LIB_A m -> munch W m m' ->
  (forall x, in_ranges D_libiface.LIB_FP x -> outside W x) -> L_libA.LIB_A m'.
Proof. intros m m' W LB MU HW. apply (L_libA.LIB_A_loc m m' LB). intros a Ha. apply MU. apply HW. exact Ha. Qed.

Lemma shad_mono : forall x y, x <= y -> shad x <= shad y.
Proof. intros x y H. unfold shad. pose proof (Z.div_le_mono x y 8 ltac:(lia) H). lia. Qed.

(** A client frame's shadow lies in the shadow of the user range, below [lo]. *)
Lemma frame_shadow_range : forall c s m O sp tp lo f k a, genvA c s m O sp tp lo -> In (f, k) (clA_frames c) ->
  0 <= f -> shad f <= a < shad (f + fs_size k) -> shad 0 <= a /\ a < shad USTACK_TOP /\ a < lo.
Proof.
  intros c s m O sp tp lo f k a (_ & LOSP & _ & SPU & _ & _ & _ & _ & CF & _ & _ & SH & _) Hin Hf Ha.
  rewrite Forall_forall in CF. destruct (CF (f, k) Hin) as [E _]. cbn in E.
  pose proof (shad_mono 0 f Hf). pose proof (shad_mono (f + fs_size k) USTACK_TOP ltac:(lia)). lia.
Qed.

(** A kept byte below [sp] lies below [lo]. *)
Lemma keptA_below : forall c s m O sp tp lo a, genvA c s m O sp tp lo -> keptA c (bv_unsigned sp) a ->
  a < bv_unsigned sp -> a < lo.
Proof.
  intros c s m O sp tp lo a Henv Hk Hlt. pose proof Henv as (_ & _ & LOI & _ & _ & _ & _ & CL & CF & _).
  destruct Hk as [H|[H|[H|[H|H]]]]; [lia| | | |].
  - pose proof (client_static_range a H). unfold SEGTOP_A in LOI. lia.
  - destruct H as (p & n & Hin & Ha). rewrite Forall_forall in CL. destruct (CL (p, n) Hin) as [E _].
    cbn in E. lia.
  - destruct H as (f & k & Hin & Ha). rewrite Forall_forall in CF. destruct (CF (f, k) Hin) as [E _].
    cbn in E. lia.
  - destruct H as (f & k & Hin & Hf & Ha). exact (proj2 (proj2 (frame_shadow_range c s m O sp tp lo f k a Henv Hin Hf Ha))).
Qed.

(** A kept byte is outside every owned block. *)
Lemma keptA_owned : forall c s m O sp tp lo a, genvA c s m O sp tp lo -> keptA c (bv_unsigned sp) a ->
  outside (fp_of gaddr O) a.
Proof.
  intros c s m O sp tp lo a E Hk. pose proof E as (_ & LOSP & _ & _ & _ & _ & OW & CL & CF & _).
  apply outside_of_forallA. intros iv Hiv. rewrite Forall_forall in OW. pose proof (OW iv Hiv) as Hw.
  destruct Hk as [H|[H|[H|[H|H]]]].
  - destruct Hw as (_ & _ & H3 & _). lia.
  - exact (owned_apart_static lo iv a Hw (client_static_range a H)).
  - destruct H as (p & n & Hin & Ha). rewrite Forall_forall in CL. destruct (CL (p, n) Hin) as [_ Ap].
    rewrite Forall_forall in Ap. exact (apart_not_in (chunk_iv (p, n)) iv a (Ap iv Hiv) Ha).
  - destruct H as (f & k & Hin & Ha). rewrite Forall_forall in CF. destruct (CF (f, k) Hin) as [_ Ap].
    rewrite Forall_forall in Ap. apply (apart_not_in (frame_iv (f, k)) iv a (Ap iv Hiv)). cbn.
    pose proof (fs_size_pos k). lia.
  - destruct H as (f & k & Hin & Hf & Ha).
    destruct (frame_shadow_range c s m O sp tp lo f k a E Hin Hf Ha) as (A0 & A1 & _).
    destruct Hw as (_ & _ & _ & _ & _ & [W|W] & _); lia.
Qed.

(** The client's memory is kept memory. *)
Lemma gclientA_kept : forall c s sp E n x, gclientA c s sp E n -> E <= x < E + n -> keptA c (bv_unsigned sp) x.
Proof.
  intros c s sp E n x [[H1 H2]|[(lo & hi & Hin & H1 & H2 & H3 & _)|[(p & k & Hin & H1 & H2)|(f & k & Hin & H1 & H2)]]] Hx.
  - left. lia.
  - right; left. split; [exists lo, hi; split; [exact Hin | lia] | exact (H3 x Hx)].
  - right; right; left. exists p, k. split; [exact Hin | lia].
  - right; right; right; left. exists f, k. split; [exact Hin | lia].
Qed.

(** [LIB_A] across a call's frame: the lib's cells are client statics, so kept. *)
Lemma lib_frameA : forall c s s' (m m' : mem) sp X, L_libA.LIB_A m -> gframeA c s s' m m' sp X ->
  (forall x, in_ranges D_libiface.LIB_FP x -> outside X x) -> L_libA.LIB_A m'.
Proof.
  intros c s s' m m' sp X LB (F & _) HX. apply (L_libA.LIB_A_loc m m' LB). intros a Ha.
  pose proof (bv_unsigned_in_range 64 a) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned a) ltac:(lia) (or_intror (or_introl (lib_staticA _ Ha))) (HX _ Ha)) as [E _].
  rewrite wa_unsigned_idA in E. exact E.
Qed.

(** [genvA] at a new memory: the free stack, the memory invariant and the lib's cells there. *)
Lemma genvA_mem : forall c s (m m' : mem) O sp tp lo, genvA c s m O sp tp lo -> stk bsegs m' lo (bv_unsigned sp) ->
  mem_inv bsegs m' -> L_libA.LIB_A m' -> genvA c s m' O sp tp lo.
Proof.
  intros c s m m' O sp tp lo (_ & LOSP & LOI & SPU & _ & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & _)
    ST' MI' LB'.
  split; [exact ST'|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI'|].
  split; [exact GF|]. split; [exact OW|]. split; [exact CL|]. split; [exact CF|]. split; [exact ND|].
  split; [exact HD|]. split; [exact SH|]. split; [exact W|]. split; [exact N|]. split; [exact PS|].
  split; [exact CO|]. split; [exact FO | exact LB'].
Qed.

(** [genvA] at a new memory that changed only in [W], where [W] misses the lib's cells. *)
Lemma genvA_munch : forall c s (m m' : mem) O sp tp lo W, genvA c s m O sp tp lo -> munch W m m' ->
  (forall x, in_ranges D_libiface.LIB_FP x -> outside W x) -> stk bsegs m' lo (bv_unsigned sp) ->
  mem_inv bsegs m' -> genvA c s m' O sp tp lo.
Proof.
  intros c s m m' O sp tp lo W E MU HW ST' MI'.
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LB).
  exact (genvA_mem c s m m' O sp tp lo E ST' MI' (lib_munchA m m' W LB MU HW)).
Qed.

(** The lib's cells are not musl's errno cell. *)
Lemma lib_errno_out : forall x, in_ranges D_libiface.LIB_FP x -> outside ERRNO_IV x.
Proof.
  intros x (lo & hi & Hin & Hx). unfold D_libiface.LIB_FP in Hin. unfold ERRNO_IV, TP_A. cbn [outside].
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-; split; [lia | exact I]|]). destruct Hin.
Qed.

(** The lib's cells at an env (ENV_LIB). *)
Lemma gA_lib : forall c s m O sp tp lo, genvA c s m O sp tp lo -> L_libA.LIB_A m.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LB). exact LB. Qed.

(** The caller's chunks and frames lie outside the image. *)


(** No client memory a call may be handed holds a lib cell. *)
Lemma gclientA_lib : forall c s m O sp tp lo E n x, genvA c s m O sp tp lo -> gclientA c s sp E n ->
  in_ranges D_libiface.LIB_FP x -> ~ (E <= x < E + n).
Proof.
  intros c s m O sp tp lo E n x Henv Hc Hx. pose proof (lib_rangeA x Hx) as R.
  pose proof Henv as (_ & LOSP & LOI & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CO & FO & _).
  destruct Hc as [[H1 H2]|[(lo' & hi & Hin & H1 & H2 & _ & H4)|[(p & k & Hin & H1 & H2)|(f & k & Hin & H1 & H2)]]].
  - lia.
  - intros Hx'. exact (H4 x Hx' Hx).
  - rewrite Forall_forall in CO. pose proof (CO (p, k) Hin) as Hi. unfold img_out, chunk_iv in Hi. cbn in Hi. lia.
  - rewrite Forall_forall in FO. pose proof (FO (f, k) Hin) as Hi. unfold img_out, frame_iv in Hi. cbn in Hi. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Frame laws                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma gA_frame_refl : law_frame_refl gframeA.
Proof.
  intros c s m sp X. split; [intros a _ _ _; split; [reflexivity | exact (fun H => H)]|].
  split; [reflexivity|]. split; [reflexivity | apply ghost_keep_refl].
Qed.

Lemma gA_frame_trans : law_frame_trans gframeA.
Proof.
  intros c s1 s2 s3 m1 m2 m3 sp X (F1 & S1 & A1 & G1) (F2 & S2 & A2 & G2).
  split; [| split; [congruence | split; [congruence | eapply ghost_keep_trans; eassumption]]].
  intros a Ha Hk Ho. destruct (F1 a Ha Hk Ho) as [E1 W1]. destruct (F2 a Ha Hk Ho) as [E2 W2].
  split; [congruence | auto].
Qed.

Lemma gA_frame_mono : law_frame_mono gframeA.
Proof.
  intros c s s' m m' sp sp' X X' (F & S & A & G) Hsp HX.
  split; [| exact (conj S (conj A G))].
  intros a Ha Hk Ho. apply F; [exact Ha | | apply HX; exact Ho].
  destruct Hk as [H|H]; [left; lia | right; exact H].
Qed.

Lemma gA_frame_above : law_frame_above gframeA.
Proof.
  intros c s s' m m' sp X x (F & _) Hsp Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned x) ltac:(lia) ltac:(left; exact Hsp) Ho) as [E _].
  rewrite wa_unsigned_idA in E. exact E.
Qed.

(** [law_frame_local]: writes in the free stack from [lo'] at or above an env's [lo] keep the caller's bytes. *)
Lemma gA_frame_local : law_frame_local bsegs genvA gframeA.
Proof.
  intros c s m m' sp X lo' MU WM (O & tp & lo & E & Hlo).
  split; [| split; [reflexivity | split; [reflexivity | apply ghost_keep_refl]]].
  intros a Ha Hk Ho. split.
  - apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    intros [H1 H2]. pose proof (keptA_below c s m O sp tp lo a E Hk H2). lia.
  - apply WM.
Qed.

Lemma gA_rd_frame : law_rd_frame gframeA rd_eof.
Proof. intros c s s' m m' sp X fd (_ & _ & _ & G & _) H. exact (G fd H). Qed.

Lemma gA_wr_frame : law_wr_frame gframeA wr_ok.
Proof. intros c s s' m m' sp X fd (_ & _ & _ & _ & G) H. exact (G fd H). Qed.

(* ------------------------------------------------------------------------- *)
(* Client laws                                                               *)
(* ------------------------------------------------------------------------- *)

Lemma gA_client_frame : law_client_frame gframeA gclientA.
Proof. intros c s s' m m' sp X E n _ H. exact H. Qed.

Lemma gA_client_keep : law_client_keep gframeA gclientA.
Proof.
  intros c s s' m m' sp X E n x (F & _) Hc Hx Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned x) ltac:(lia) (gclientA_kept c s sp E n _ Hc Hx) Ho) as [Ex _].
  rewrite wa_unsigned_idA in Ex. exact Ex.
Qed.

Lemma gA_client_stack : law_client_stack genvA gclientA.
Proof.
  intros c s m O sp tp lo E n Henv Hc. pose proof Henv as (_ & _ & LOI & _ & _ & _ & _ & CL & CF & _).
  destruct Hc as [[H1 H2]|[(lo' & hi & Hin & H1 & H2 & _)|[(p & k & Hin & H1 & H2)|(f & k & Hin & H1 & H2)]]].
  - right. exact H1.
  - left. destruct (cstatic_range lo' hi Hin). unfold SEGTOP_A in LOI. lia.
  - left. rewrite Forall_forall in CL. destruct (CL (p, k) Hin) as [Ek _]. cbn in Ek. lia.
  - left. rewrite Forall_forall in CF. destruct (CF (f, k) Hin) as [Ek _]. cbn in Ek. lia.
Qed.

Lemma gA_client_laws : client_laws genvA gframeA gclientA.
Proof. split; [exact gA_client_frame | split; [exact gA_client_keep | exact gA_client_stack]]. Qed.

Lemma gA_client_sp : law_client_sp gclientA.
Proof.
  intros c s sp sp' E n H Hsp.
  destruct H as [[H1 H2]|H]; [left; split; lia | right; exact H].
Qed.

(* ------------------------------------------------------------------------- *)
(* Env laws                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma gA_mem_inv : law_mem_inv bsegs genvA.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & MI & _). exact MI. Qed.

Lemma gA_stk : law_stk bsegs genvA.
Proof. intros c s m O sp tp lo (ST & _). exact ST. Qed.

Lemma gA_heap_below : law_heap_below gaddr genvA.
Proof.
  intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & OW & _).
  eapply Forall_impl; [| exact OW]. intros iv (_ & _ & H & _). exact H.
Qed.

Lemma gA_stack_sep : law_stack_sep gaddr genvA.
Proof.
  intros c s m O sp tp lo E. eapply Forall_impl; [| exact (gA_heap_below c s m O sp tp lo E)].
  intros iv H. left. exact H.
Qed.

Lemma hnd_perm : forall (O O' : list (gptr * Z)), Permutation O O' ->
  List.NoDup (map (fun pn => (gaddr (fst pn), snd pn)) O) -> List.NoDup (map (fun pn => (gaddr (fst pn), snd pn)) O').
Proof. intros O O' P H. exact (Permutation_NoDup (Permutation_map _ P) H). Qed.

(** [warm] reads its slot list only through membership. *)
Lemma warm_perm : forall R R' cs, Permutation R R' -> MWarm.warm R cs -> MWarm.warm R' cs.
Proof.
  intros R R' cs P (W1 & W2 & W3). split; [exact W1|]. split.
  - rewrite Forall_forall in W2 |- *. intros x Hx. apply W2. exact (Permutation_in _ (Permutation_sym P) Hx).
  - intros sc g base i Hsc Hg Ha. exact (Permutation_in _ P (W3 sc g base i Hsc Hg Ha)).
Qed.

Lemma heap_perm : forall (O O' : list (gptr * Z)) (s : GSt), Permutation O O' ->
  MWarmG.warm_gz (map fst O) s /\ List.NoDup (map oslot O) ->
  MWarmG.warm_gz (map fst O') s /\ List.NoDup (map oslot O').
Proof.
  intros O O' s P (W & N). split.
  - unfold MWarmG.warm_gz in *. exact (warm_perm _ _ _ (Permutation_map _ (Permutation_map _ P)) W).
  - exact (Permutation_NoDup (Permutation_map _ P) N).
Qed.

Lemma gA_perm : law_perm genvA.
Proof.
  intros c s m O O' sp tp lo P (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS).
  assert (PF : Permutation (fp_of gaddr O) (fp_of gaddr O')) by (unfold fp_of; apply Permutation_map; exact P).
  split; [exact ST|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI|].
  split; [exact GF|]. split; [exact (Permutation_Forall PF OW)|].
  split; [| split; [| split; [exact ND | split; [exact (hnd_perm O O' P HD) |
                                             split; [exact SH|];
                                             destruct (heap_perm O O' s P (conj W N)) as [W' N'];
                                             exact (conj W' (conj N' PS))]]]].
  - eapply Forall_impl; [| exact CL]. intros pn (H1 & H2). split; [exact H1 | exact (Permutation_Forall PF H2)].
  - eapply Forall_impl; [| exact CF]. intros fk (H1 & H2). split; [exact H1 | exact (Permutation_Forall PF H2)].
Qed.

Lemma gA_own_write : law_own_write bsegs gaddr genvA gframeA.
Proof.
  intros c s m m' O sp tp lo E MU WM MI'.
  pose proof E as (ST & _).
  assert (FR : gframeA c s s m m' sp []).
  { split; [| split; [reflexivity | split; [reflexivity | apply ghost_keep_refl]]].
    intros a Ha Hk _. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split.
    + intros [H1 H2]. pose proof (keptA_below c s m O sp tp lo a E Hk H2). lia.
    + exact (keptA_owned c s m O sp tp lo a E Hk). }
  split; [| exact FR].
  exact (genvA_mem c s m m' O sp tp lo E (stk_wmono_A _ _ _ _ ST WM) MI'
           (lib_frameA c s s m m' sp [] (gA_lib c s m O sp tp lo E) FR (fun _ _ => I))).
Qed.

Lemma gA_push : law_push bsegs gaddr genvA.
Proof.
  intros c s m m' O sp sp' tp lo E Hsp MU WM MI'.
  pose proof E as (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & LB).
  destruct (stk_split bsegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
  assert (LB' : L_libA.LIB_A m').
  { apply (lib_munchA m m' _ LB MU). intros x Hx. pose proof (lib_rangeA x Hx) as R. cbn [outside fst snd]. split.
    - lia.
    - apply outside_of_forallA. intros iv Hiv. rewrite Forall_forall in OW. destruct (OW iv Hiv) as (_ & _ & _ & H & _).
      lia. }
  split; [exact (stk_wmono_A _ _ _ _ ST1 WM)|]. split; [lia|]. split; [exact LOI|]. split; [lia|].
  split; [exact MI'|]. split; [exact GF|]. split; [exact OW|]. split; [exact CL|]. split; [exact CF|].
  split; [exact ND|]. split; [exact HD|]. split; [exact SH|]. split; [exact W|]. split; [exact N|].
  split; [exact PS|]. split; [exact CO|]. split; [exact FO | exact LB'].
Qed.

Lemma gA_pop : law_pop bsegs genvA.
Proof.
  intros c s m O sp sp' tp lo s0 m0 O0 (ST & LOSP & LOI & SPU & REST) (_ & _ & _ & SPU0 & _) Hsp STK.
  split; [exact (stk_merge bsegs m lo (bv_unsigned sp') (bv_unsigned sp) ST STK ltac:(lia))|].
  split; [lia|]. split; [exact LOI|]. split; [exact SPU0 | exact REST].
Qed.

Lemma gA_client_sep : law_client_sep gaddr genvA gclientA.
Proof.
  intros c s m O sp tp lo E n Henv Hc. pose proof Henv as (_ & LOSP & _ & _ & _ & _ & OW & CL & CF & _).
  apply Forall_forall. intros iv Hiv. rewrite Forall_forall in OW. pose proof (OW iv Hiv) as (_ & _ & K3 & K4 & _).
  destruct Hc as [[H1 H2]|[(lo' & hi & Hin & H1 & H2 & _)|[(p & k & Hin & H1 & H2)|(f & k & Hin & H1 & H2)]]].
  - right. lia.
  - destruct (cstatic_range lo' hi Hin). unfold SEGTOP_A in K4. lia.
  - rewrite Forall_forall in CL. destruct (CL (p, k) Hin) as [_ Ap]. rewrite Forall_forall in Ap.
    pose proof (Ap iv Hiv) as A. unfold apart, chunk_iv in A. cbn in A. lia.
  - rewrite Forall_forall in CF. destruct (CF (f, k) Hin) as [_ Ap]. rewrite Forall_forall in Ap.
    pose proof (Ap iv Hiv) as A. unfold apart, frame_iv in A. cbn in A. pose proof (fs_size_pos k). lia.
Qed.

Lemma gA_client_write : law_client_write bsegs genvA gframeA gclientA.
Proof.
  intros c s m m' O sp tp lo E n Henv Hc MU WM MI'.
  pose proof Henv as (ST & _).
  split.
  - apply (genvA_munch c s m m' O sp tp lo _ Henv MU); [| exact (stk_wmono_A _ _ _ _ ST WM) | exact MI'].
    intros x Hx. cbn [outside fst snd]. split; [exact (gclientA_lib c s m O sp tp lo E n x Henv Hc Hx) | exact I].
  - split; [| split; [reflexivity | split; [reflexivity | apply ghost_keep_refl]]].
    intros a Ha Hk Ho. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. exact Ho.
Qed.

(** [GzEnvLaws.env_laws], all of it. *)
Lemma gA_env_laws : env_laws bsegs gaddr genvA gframeA gclientA.
Proof.
  exact (conj gA_mem_inv (conj gA_stk (conj gA_stack_sep (conj gA_perm (conj gA_own_write (conj gA_push
           (conj gA_pop (conj gA_frame_local (conj gA_frame_refl (conj gA_frame_trans (conj gA_frame_mono
           (conj gA_frame_above (conj gA_client_sep gA_client_write))))))))))))).
Qed.

(* ------------------------------------------------------------------------- *)
(* The instance's other laws                                                 *)
(* ------------------------------------------------------------------------- *)

(** AL8 of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v: the owned blocks are 8-aligned. *)
Lemma gA_owned_align8 : forall c s m O sp tp lo, genvA c s m O sp tp lo ->
  Forall (fun iv => fst iv mod 8 = 0) (fp_of gaddr O).
Proof.
  intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & OW & _).
  eapply Forall_impl; [| exact OW]. intros iv (_ & H & _). Z.div_mod_to_equations. lia.
Qed.

Lemma gA_owned_align : law_owned_align gaddr genvA.
Proof.
  intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & OW & _).
  eapply Forall_impl; [| exact OW]. intros iv (_ & H & _). exact H.
Qed.


Lemma gA_lo_img : law_lo_img genvA SEGTOP_A.
Proof. intros c s m O sp tp lo (_ & _ & LOI & _). exact LOI. Qed.

Lemma gA_sp_bound : law_sp_bound genvA.
Proof. intros c s m O sp tp lo (_ & _ & _ & SPU & _). unfold USTACK_TOP in SPU. lia. Qed.

(** The ghost's fd facts, as the harness takes them. *)
Lemma gA_rd_env : forall c s m O sp tp lo fd, genvA c s m O sp tp lo -> rd_eof s fd.
Proof. intros c s m O sp tp lo fd (_ & _ & _ & _ & _ & (R & _) & _). exact (R fd). Qed.

Lemma gA_wr_env : forall c s m O sp tp lo fd, genvA c s m O sp tp lo -> wr_ok s fd.
Proof. intros c s m O sp tp lo fd (_ & _ & _ & _ & _ & (_ & W) & _). exact (W fd). Qed.

(* ------------------------------------------------------------------------- *)
(* The client's chunks and frames                                            *)
(* ------------------------------------------------------------------------- *)

(** No owned block is one of the client's chunks (a free of an owned block keeps the client's chunks live). *)
Lemma gA_cl_owned : forall c s m O sp tp lo, genvA c s m O sp tp lo ->
  Forall (fun pn => ~ In (gaddr (fst pn), snd pn) (clA_live c)) O.
Proof.
  intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & OW & CL & _).
  apply Forall_forall. intros [p n] Hin Hc. cbn [fst snd] in Hc.
  rewrite Forall_forall in CL. destruct (CL _ Hc) as [_ Ap]. rewrite Forall_forall in Ap.
  assert (Hiv : In (gaddr p, gaddr p + n) (fp_of gaddr O))
    by (unfold fp_of; apply in_map_iff; exists (p, n); split; [reflexivity | exact Hin]).
  pose proof (Ap _ Hiv) as A. rewrite Forall_forall in OW. pose proof (OW _ Hiv) as (_ & _ & _ & _ & Hn & _).
  unfold apart, chunk_iv in A. cbn in A, Hn. lia.
Qed.

Lemma gA_cl_push : forall c s m O sp tp lo f k, genvA c s m O sp tp lo -> f + fs_size k <= lo ->
  Forall (apart (f, f + fs_size k)) (fp_of gaddr O) -> img_out (f, f + fs_size k) ->
  genvA (mkGClA (clA_live c) ((f, k) :: clA_frames c)) s m O sp tp lo.
Proof.
  intros c s m O sp tp lo f k (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & LB)
    Hf Ha Hi.
  split; [exact ST|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI|].
  split; [exact GF|]. split; [exact OW|]. split; [exact CL|].
  split; [constructor; [split; [exact Hf | exact Ha] | exact CF]|].
  split; [exact ND|]. split; [exact HD|]. split; [exact SH|]. split; [exact W|]. split; [exact N|].
  split; [exact PS|]. split; [exact CO|]. split; [constructor; [exact Hi | exact FO] | exact LB].
Qed.

Lemma gA_cl_nodup : forall c s m O sp tp lo, genvA c s m O sp tp lo -> List.NoDup (clA_live c).
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & _ & ND & _). exact ND. Qed.

Lemma gA_owned_nodup : forall c s m O sp tp lo, genvA c s m O sp tp lo ->
  List.NoDup (map (fun pn => (gaddr (fst pn), snd pn)) O).
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HD & _). exact HD. Qed.

Lemma gA_heap : forall c s m O sp tp lo, genvA c s m O sp tp lo ->
  MWarmG.warm_gz (map fst O) s /\ List.NoDup (map oslot O).
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & N & _). exact (conj W N). Qed.

(** The caller's chunks are nonempty. *)
Lemma gA_cl_pos : forall c s m O sp tp lo, genvA c s m O sp tp lo -> Forall (fun pn => 0 < snd pn) (clA_live c).
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P & _). exact P. Qed.

(** [genvA] reads the state only through its fd facts and its model heap. *)
Lemma genvA_state : forall c s s' m O sp tp lo, genvA c s m O sp tp lo -> gfd_ok s' ->
  ps_m (gs_p s') = ps_m (gs_p s) -> genvA c s' m O sp tp lo.
Proof.
  intros c s s' m O sp tp lo (ST & LOSP & LOI & SPU & MI & _ & OW & CL & CF & ND & HD & SH & W & N) GF' Em.
  split; [exact ST|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI|].
  split; [exact GF'|]. split; [exact OW|]. split; [exact CL|]. split; [exact CF|]. split; [exact ND|].
  split; [exact HD|]. split; [exact SH|]. split; [| exact N].
  unfold MWarmG.warm_gz in *. rewrite Em. exact W.
Qed.

Lemma genvA_state_p : forall c s s' m O sp tp lo, genvA c s m O sp tp lo -> gfd_ok s' -> gs_p s' = gs_p s ->
  genvA c s' m O sp tp lo.
Proof. intros c s s' m O sp tp lo E GF' Ep. exact (genvA_state c s s' m O sp tp lo E GF' (f_equal ps_m Ep)). Qed.

(** HWALK's L_csub (GzAH/HarnessCaseZ, HarnessCaseZE): a sub-range of a client range is a client range. *)
Lemma gA_client_sub : forall c s sp a n a' n',
  gclientA c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> gclientA c s sp a' n'.
Proof.
  intros c s sp a n a' n' Hc H1 H2 H3.
  destruct Hc as [[S1 S2]|[(lo & hi & Hin & L1 & L2 & L3 & L4)|[(p & k & Hin & K1 & K2)|(f & k & Hin & K1 & K2)]]].
  - left. split; lia.
  - right; left. exists lo, hi. split; [exact Hin|]. split; [lia|]. split; [lia|].
    split; intros x Hx; [apply L3 | apply L4]; lia.
  - right; right; left. exists p, k. split; [exact Hin | lia].
  - right; right; right. exists f, k. split; [exact Hin | lia].
Qed.

(** The caller's memory lies below the user stack top. *)
Lemma gclientA_below_top : forall c s m O sp tp lo E n x, genvA c s m O sp tp lo -> gclientA c s sp E n ->
  E <= x < E + n -> x < USTACK_TOP.
Proof.
  intros c s m O sp tp lo E n x Henv Hc Hx. pose proof Henv as (_ & LOSP & _ & SPU & _ & _ & _ & CL & CF & _).
  destruct Hc as [[H1 H2]|[(lo' & hi & Hin & H1 & H2 & _)|[(p & k & Hin & H1 & H2)|(f & k & Hin & H1 & H2)]]].
  - lia.
  - destruct (cstatic_range lo' hi Hin). unfold USTACK_TOP. lia.
  - rewrite Forall_forall in CL. destruct (CL (p, k) Hin) as [Ek _]. cbn in Ek. lia.
  - rewrite Forall_forall in CF. destruct (CF (f, k) Hin) as [Ek _]. cbn in Ek. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)

(** [cl_push] at the instance: the client with one more fake frame. *)
Definition cl_pushA (c : gclA) (fk : Z * nat) : gclA := mkGClA (clA_live c) (fk :: clA_frames c).

Lemma cl_pushA_live : forall c fk, clA_live (cl_pushA c fk) = clA_live c.
Proof. reflexivity. Qed.

Lemma cl_pushA_frames : forall c fk, clA_frames (cl_pushA c fk) = fk :: clA_frames c.
Proof. reflexivity. Qed.

(** env in: a frame below [lo], apart from every owned block and outside the image joins the client. *)
Lemma gA_push_env_in : forall c s m O sp tp lo fk, genvA c s m O sp tp lo -> fst fk + fs_size (snd fk) <= lo ->
  Forall (apart (fst fk, fst fk + fs_size (snd fk))) (fp_of gaddr O) ->
  img_out (fst fk, fst fk + fs_size (snd fk)) -> genvA (cl_pushA c fk) s m O sp tp lo.
Proof. intros c s m O sp tp lo [f k] E H1 H2 H3. exact (gA_cl_push c s m O sp tp lo f k E H1 H2 H3). Qed.

(** env out *)
Lemma gA_push_env_out : forall c s m O sp tp lo fk, genvA (cl_pushA c fk) s m O sp tp lo -> genvA c s m O sp tp lo.
Proof.
  intros c s m O sp tp lo fk (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & LB).
  split; [exact ST|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI|].
  split; [exact GF|]. split; [exact OW|]. split; [exact CL|]. split; [exact (List.Forall_inv_tail CF)|].
  split; [exact ND|]. split; [exact HD|]. split; [exact SH|]. split; [exact W|]. split; [exact N|].
  split; [exact PS|]. split; [exact CO|]. split; [exact (List.Forall_inv_tail FO) | exact LB].
Qed.

(** frame out: the pushed client keeps more, so it keeps what the client keeps. *)
Lemma gA_push_frame_out : forall c s s' m m' sp X fk,
  gframeA (cl_pushA c fk) s s' m m' sp X -> gframeA c s s' m m' sp X.
Proof.
  intros c s s' m m' sp X fk (F & S & A & G). split; [| exact (conj S (conj A G))].
  intros a Ha Hk Ho. apply F; [exact Ha | | exact Ho].
  destruct Hk as [H|[H|[H|[H|H]]]].
  - left. exact H.
  - right; left. exact H.
  - right; right; left. exact H.
  - right; right; right; left. destruct H as (f & k & Hin & Hr). exists f, k. split; [right; exact Hin | exact Hr].
  - right; right; right; right. destruct H as (f & k & Hin & Hr). exists f, k. split; [right; exact Hin | exact Hr].
Qed.

(** client in *)
Lemma gA_push_client_in : forall c s sp E n fk, gclientA c s sp E n -> gclientA (cl_pushA c fk) s sp E n.
Proof.
  intros c s sp E n fk [H|[H|[H|(f & k & Hin & H1 & H2)]]].
  - left. exact H.
  - right; left. exact H.
  - right; right; left. exact H.
  - right; right; right. exists f, k. split; [right; exact Hin | split; assumption].
Qed.

(** own frame: the pushed frame, below its last 8 bytes, is client memory. *)
Lemma gA_push_client_own : forall c s sp f k, gclientA (cl_pushA c (f, k)) s sp f (fs_size k - 8).
Proof. intros c s sp f k. right; right; right. exists f, k. split; [left; reflexivity | lia]. Qed.

Lemma gA_frame_shadow : forall c s s' m m' sp X f k (x : word), gframeA c s s' m m' sp X ->
  In (f, k) (clA_frames c) -> 0 <= f -> shad f <= bv_unsigned x < shad (f + fs_size k) ->
  outside X (bv_unsigned x) -> m' x = m x.
Proof.
  intros c s s' m m' sp X f k x (F & _) Hin Hf Hx Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  assert (Hk : keptA c (bv_unsigned sp) (bv_unsigned x))
    by (right; right; right; right; exists f, k; split; [exact Hin | split; [exact Hf | exact Hx]]).
  destruct (F (bv_unsigned x) ltac:(lia) Hk Ho) as [E _].
  rewrite wa_unsigned_idA in E. exact E.
Qed.

(* ------------------------------------------------------------------------- *)
(* law_A_keep                                                                *)
(* ------------------------------------------------------------------------- *)

Section KeepA.
Variable RT : rt_sig.

(** A kept byte below the user stack top is client memory at any state where the client's chunks and frames are
    live. *)
Lemma keptA_aclient : forall (Σ : rts RT) c sp a,
  incl (clA_live c) (rt_live RT Σ) -> incl (clA_frames c) (rt_frames RT Σ) ->
  keptA c sp a -> a < USTACK_TOP -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp a.
Proof.
  intros Σ c sp a HL HF [H|[H|[H|[H|H]]]] Hu.
  - left. lia.
  - right; left. exact H.
  - right; right; left. destruct H as (p & n & Hin & Ha). exists p, n. split; [apply HL; exact Hin | exact Ha].
  - right; right; right; left. destruct H as (f & k & Hin & Ha). exists f, k. split; [apply HF; exact Hin | exact Ha].
  - right; right; right; right. destruct H as (f & k & Hin & _ & Ha). exists f, k. split; [apply HF; exact Hin | exact Ha].
Qed.

(** Above the user stack top nothing is mapped. *)
Lemma mem_inv_none_above : forall (m : mem) (a : word), mem_inv bsegs m -> USTACK_TOP <= bv_unsigned a -> m a = None.
Proof.
  intros m a MI Ha. destruct (m a) as [b|] eqn:E; [|reflexivity].
  pose proof (mem_inv_ov_below bsegs m a b MI E). unfold USTACK_TOP, UTOP in *. lia.
Qed.

(** LAWK of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v: [GzContractsB.law_A_keep] at this instance, with the kit (c) client projections
    ([cl_live := clA_live], [cl_frames := clA_frames]). *)
Lemma gA_law_A_keep : law_A_keep gaddr genvA gframeA clA_live clA_frames RT.
Proof.
  intros Σ0 Σc c s0 m0 O0 sp0 tp lo s m m' O sp (E0 & _ & _ & HL0 & HF0 & _) _ _ (E & _ & _ & HLc & HFc & _) _ KEEP WM MI' ST'.
  pose proof E as (ST & LOSP & LOI & SPU & MI & _).
  assert (FR : gframeA c s s m m' sp []).
  { split; [| split; [reflexivity | split; [reflexivity | apply ghost_keep_refl]]].
    intros a Ha Hk _. split; [| apply WM].
    destruct (Z_lt_le_dec a USTACK_TOP) as [Hu|Hu].
    + apply KEEP; rewrite wa_unsigned by lia.
      * exact (keptA_aclient Σ0 c _ a HL0 HF0 Hk Hu).
      * exact (keptA_aclient Σc c _ a HLc HFc Hk Hu).
      * exact (keptA_owned c s m O sp tp lo a E Hk).
    + rewrite (mem_inv_none_above m' (wa a) MI'), (mem_inv_none_above m (wa a) MI); [reflexivity | |];
        rewrite wa_unsigned by lia; exact Hu. }
  split; [| exact FR].
  exact (genvA_mem c s m m' O sp tp lo E ST' MI' (lib_frameA c s s m m' sp [] (gA_lib c s m O sp tp lo E) FR (fun _ _ => I))).
Qed.

Lemma gA_law_A_client : law_A_client gaddr genvA gclientA clA_live clA_frames RT.
Proof.
  intros Σ c s m O sp tp lo E n x (Env & _ & _ & HL & HF & _) Hc Hx.
  exact (keptA_aclient Σ c _ x HL HF (gclientA_kept c s sp E n x Hc Hx)
           (gclientA_below_top c s m O sp tp lo E n x Env Hc Hx)).
Qed.

End KeepA.

(** LAWCL of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v: [GzContractsB.law_A_cl] at this instance (kit (e1)), [gA_cl_nodup]. *)
Lemma gA_law_A_cl : law_A_cl genvA clA_live.
Proof. exact gA_cl_nodup. Qed.
