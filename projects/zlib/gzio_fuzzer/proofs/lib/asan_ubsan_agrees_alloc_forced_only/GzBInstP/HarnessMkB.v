(* SPDX-License-Identifier: MIT *)
                                                  
(** * GzBInstP.HarnessMkB — the harness's sealed mkstemp at the ASan instance (the musl bridges)

    GzAH/HarnessPreP's [mkstemp_stmtA] (__wrap_mkstemp on the template in the harness's fake frame) at the ASan
    instance (GzBInst/GzEnvB's genvA and gframeA, GzBInst/GzObsB's gnstepA, GzInst/GzSt's gzops), from the strlen,
    memset and strrchr interceptor contracts and lps's openat:
    - [mk_seal]: seal_open's frame, strlen(t), the six 'X's, memset(t + 5, '0', 6), strrchr(t, '/'), and the tail
      call of open (GzBH/MuslSealB's stretches between the interceptor calls);
    - [mk_walk]: musl's open to its openat trap (MuslSealB's openC_walkA), in both configurations;
    - [mk_trap]: [mk_walk], then the forced-only trap, trap_openF of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAH/MuslBridgeA.v, taken as the hypothesis [TRAPF]
      so that this file builds in the equivalence stage too (projects/zlib/gzio_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/GzBInstP/HarnessMkFO.v discharges it);
    - [gA_mkstemp_stmtA]: the model's open (g_sys_open's node, its answer, the ghost's new fd) over the two, then open's
      return (MuslSealB's openC_walkB_ok / _err) to the statement's post. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require D_iface C3_MuslStr D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB IcptGz I_strrchrL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessProP HarnessTplP HarnessPreP.
(* ImplMANode is image-free: it stays at its A home (one-home rule); this is the one line to change if it moves *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAH Require Import ImplMANode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import MuslSealB TrapK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzObsB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* Memory facts                                                              *)
(* ------------------------------------------------------------------------- *)

(** Client memory at a stack pointer is client memory at a lower one. *)
Lemma aclient_sp_le : forall live frames sp sp' a, sp' <= sp -> aclient live frames sp a -> aclient live frames sp' a.
Proof. intros live frames sp sp' a H [H1|H1]; [left; lia | right; exact H1]. Qed.

(** An address's shadow, once the address is fixed. *)
Lemma acc_keep_shad : forall (m m' : mem) a n, acc bsegs m a n ->
  (forall i, 0 <= i < n -> m' (wa (shad (a + i))) = m (wa (shad (a + i)))) -> acc bsegs m' a n.
Proof.
  intros m m' a n H E i Hi. destruct (H i Hi) as (b & Hb & Hok). exists b. split; [| exact Hok].
  apply (bytes_at_agree bsegs m m' _ _ Hb). intros x Hx. cbn [length] in Hx.
  assert (Ex : x = wa (shad (a + i))).
  { rewrite <- (wa_unsigned_idA x). f_equal. lia. }
  subst x. exact (E i Hi).
Qed.

(** A writable run of bytes as one cell. *)
Lemma rw_CB_of : forall (m : mem) a bs, bytes_at bsegs m a bs -> wr_at bsegs m a (Z.of_nat (length bs)) ->
  rw_cells bsegs m a [CB (length bs) bs].
Proof.
  intros m a bs B W. split; [split; [split; [reflexivity | exact I] |] |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
Qed.

(** Three pieces of a byte run. *)
Lemma bytes_at_mid : forall (m : mem) a l1 l2 l3, bytes_at bsegs m a (l1 ++ l2 ++ l3) ->
  bytes_at bsegs m a l1 /\ bytes_at bsegs m (a + Z.of_nat (length l1)) l2
  /\ bytes_at bsegs m (a + Z.of_nat (length l1) + Z.of_nat (length l2)) l3.
Proof.
  intros m a l1 l2 l3 H. apply bytes_at_app in H as [H1 H23]. apply bytes_at_app in H23 as [H2 H3].
  exact (conj H1 (conj H2 H3)).
Qed.

Lemma bytes_at_join3 : forall (m : mem) a l1 l2 l3, bytes_at bsegs m a l1 ->
  bytes_at bsegs m (a + Z.of_nat (length l1)) l2 ->
  bytes_at bsegs m (a + Z.of_nat (length l1) + Z.of_nat (length l2)) l3 -> bytes_at bsegs m a (l1 ++ l2 ++ l3).
Proof.
  intros m a l1 l2 l3 H1 H2 H3. apply bytes_at_app. split; [exact H1|]. apply bytes_at_app. split; [exact H2 | exact H3].
Qed.

(** The template's pieces: "gzio.", the six 'X's that become "000000", the NUL. *)
Definition TPL_PRE : list Z := [103; 122; 105; 111; 46].
Definition SEAL6 : list Z := [48; 48; 48; 48; 48; 48].

Lemma tpl0_pieces : gz_bytes HW_TPL0 = gz_bytes TPL_PRE ++ XS6 ++ [Z_to_bv 8 0].
Proof. reflexivity. Qed.

Lemma name0_pieces : gz_bytes (GZIO_NAME ++ [0]) = gz_bytes TPL_PRE ++ gz_bytes SEAL6 ++ [Z_to_bv 8 0].
Proof. reflexivity. Qed.

(** The seal's bytes are memset's: six '0's. *)
Lemma seal6_repeat : gz_bytes SEAL6 = repeat (Z_to_bv 8 48) (Z.to_nat 6).
Proof. reflexivity. Qed.

(** A fake frame's size is a multiple of 64. *)
Lemma fs_size_mod64 : forall k, fs_size k mod 64 = 0.
Proof.
  intros k. unfold fs_size. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_comm. apply Z_mod_mult.
Qed.

(** errno's return word. *)
Lemma errno_ret_wz : forall e, errno_ret e = wz (- e).
Proof. intros e. unfold errno_ret. reflexivity. Qed.

Lemma pc_bdeec : (Z_to_bv 64 0xc272c + Z_to_bv 64 4)%bv = Z_to_bv 64 0xc2730.
Proof. apply lit_add_lit. Qed.

(** openat's answer, decoded (GzInst/GzBridgesF's, on the ASan side). *)
Lemma dec_open_g_Some' : forall fds ok rsp v, dec_open_g fds ok rsp = Some v ->
  dec_rz fd_ok rsp = Some v
  /\ (v < 0 \/ (v = bv_unsigned (alloc_fd fds) /\ ok = true /\ fd_lookup fds (alloc_fd fds) = None)).
Proof.
  intros fds ok rsp v H. unfold dec_open_g in H. destruct (dec_rz fd_ok rsp) as [v'|]; [|discriminate].
  destruct (v' <? 0) eqn:Hn; cbv iota in H.
  - injection H as <-. split; [reflexivity| left; apply Z.ltb_lt; exact Hn].
  - destruct ok; cbn [andb] in H; [|discriminate].
    destruct (Z.eqb_spec v' (bv_unsigned (alloc_fd fds))) as [Ev|_]; cbn [andb] in H; [|discriminate].
    destruct (fd_lookup fds (alloc_fd fds)); [discriminate|]. injection H as <-.
    split; [reflexivity| right; split; [exact Ev| split; reflexivity]].
Qed.

Lemma dec_rz_fd_cases : forall r v, dec_rz fd_ok (mkEffect r [] []) = Some v ->
  (exists e, v = - e /\ r = errno_ret e /\ 1 <= e <= 4095) \/ (v = bv_unsigned r /\ 3 <= v <= 4096).
Proof.
  intros r v H. unfold dec_rz in H. change (mkEffect r [] []) with (mkEffectU r [] [] [] [] []) in H.
  cbv beta iota in H. destruct (errno_of r) as [e|] eqn:E.
  - injection H as <-. left. exists e. destruct (errno_of_Some r e E) as [-> He].
    split; [reflexivity|]. split; [reflexivity | exact He].
  - destruct (fd_ok (bv_unsigned r)) eqn:Fo; [| discriminate]. injection H as <-. right. split; [reflexivity|].
    unfold fd_ok in Fo. apply andb_prop in Fo as [F1 F2]. apply Z.leb_le in F1. apply Z.leb_le in F2. lia.
Qed.

(** The instance's implMA steps (node relation gnstepA, observation obsF). *)
Lemma getA : forall {B} (k : GSt -> @M GSt B) s (Q : B -> GSt -> config -> Prop) c,
  implMA bsegs node gnstepA obsF (k s) s Q c -> implMA bsegs node gnstepA obsF (mbind mget k) s Q c.
Proof. intros B k s Q c H. exact H. Qed.

Lemma updA : forall (f : GSt -> GSt) s (Q : unit -> GSt -> config -> Prop) c,
  Q tt (f s) c -> implMA bsegs node gnstepA obsF (mupd f) s Q c.
Proof. intros f s Q c H. eapply implMA_upd. all: first [intros ?; split; reflexivity | exact H]. Qed.

Lemma unrA : forall {A} s (Q : A -> GSt -> config -> Prop) c, implMA bsegs node gnstepA obsF munr s Q c.
Proof. intros A s Q c. apply implMA_unr. Qed.

Lemma retF : forall {A} (a : A) (s : GSt) (Q : A -> GSt -> config -> Prop) c,
  Q a s c -> implMA bsegs node gnstepA obsF (mret a) s Q c.
Proof. intros A a s Q c H. eapply implMA_ret. all: first [intros ?; split; reflexivity | exact H]. Qed.

Lemma bindA : forall {A B} (x : @M GSt A) (f : A -> @M GSt B) s (Q : B -> GSt -> config -> Prop) c,
  implMA bsegs node gnstepA obsF x s (fun a s' c' => implMA bsegs node gnstepA obsF (f a) s' Q c') c ->
  implMA bsegs node gnstepA obsF (mbind x f) s Q c.
Proof. intros A B x f s Q c H. eapply implMA_bindK. all: first [exact gA_nstep_obs | exact H]. Qed.

Lemma sysA : forall {B} (n : node) (dec : resp -> option Z) (k : Z -> @M GSt B) s (Q : B -> GSt -> config -> Prop) c
    (P' : config -> Prop),
  cps bsegs (eq c) P' ->
  (forall c', P' c' -> exists rsp mo1, gnstepA n (cfg_model c) rsp mo1 [] /\ obsF mo1 (cfg_model c')
                       /\ forall a, dec rsp = Some a -> implMA bsegs node gnstepA obsF (k a) s Q c') ->
  implMA bsegs node gnstepA obsF (mbind (msys n dec) k) s Q c.
Proof.
  intros B n dec k s Q c P' H1 H2. eapply implMA_sys_bind_u.
  all: first [exact obsF_sym' | exact obsF_trans' | exact gA_nstep_obs | (intros ?; split; reflexivity) | exact H1
             | exact H2].
Qed.

(** The stack budget of mkstemp's statement: seal_open's 32 bytes and the interceptors' runtime stack, open's 96
    and __syscall_ret's 16. *)
Definition MK_STK : Z := RT_STACK + 128.

Section MkA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** Memory that keeps the client's bytes at [Σ] and [sp] outside [P]. *)
Definition ACP (Σ : rts RT) (sp : Z) (P : Z -> Prop) (m m' : mem) : Prop :=
  forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp (bv_unsigned a) -> ~ P (bv_unsigned a) -> m' a = m a.

Lemma ACP_trans : forall Σ sp P1 P2 m1 m2 m3, ACP Σ sp P1 m1 m2 -> ACP Σ sp P2 m2 m3 ->
  ACP Σ sp (fun x => P1 x \/ P2 x) m1 m3.
Proof. intros Σ sp P1 P2 m1 m2 m3 H1 H2 a Ha Hn. rewrite (H2 a Ha ltac:(tauto)). exact (H1 a Ha ltac:(tauto)). Qed.

Lemma ACP_weak : forall Σ sp P P' m m', ACP Σ sp P m m' -> (forall x, P x -> P' x) -> ACP Σ sp P' m m'.
Proof. intros Σ sp P P' m m' H HP a Ha Hn. apply H; [exact Ha | intros Hp; exact (Hn (HP _ Hp))]. Qed.



(** The lib's cells (client statics) across [ACP], when [P] misses them (ENV_LIB (a'): genvA's [LIB_A]). *)
Lemma ACP_lib : forall Σ sp P m m', ACP Σ sp P m m' -> L_libA.LIB_A m ->
  (forall x, in_ranges D_libiface.LIB_FP x -> ~ P x) -> L_libA.LIB_A m'.
Proof.
  intros Σ sp P m m' H LB HP. apply (L_libA.LIB_A_loc m m' LB). intros a Ha.
  apply H; [right; left; exact (lib_staticA _ Ha) | exact (HP _ Ha)].
Qed.

(** A lib cell is not errno's. *)
Lemma lib_not_errno : forall x, in_ranges D_libiface.LIB_FP x -> ~ (D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4).
Proof.
  intros x Hx H1. pose proof (lib_errno_out _ Hx) as LE. unfold ERRNO_IV in LE. cbn [outside] in LE.
  unfold D_defs.ERRNO_A, D_defs.TP_A in H1. unfold TP_A in LE. lia.
Qed.

(** An interceptor's post ([rt_pres_ex] at its sp) as [ACP] at the caller's. *)
Lemma ACP_of_pres : forall Σ sp sp' d n m m', rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) sp' d n m m' -> sp' <= sp ->
  ACP Σ sp (fun x => d <= x < d + n) m m'.
Proof. intros Σ sp sp' d n m m' H Hs a Ha Hn. exact (H a (aclient_sp_le _ _ _ _ _ Hs Ha) Hn). Qed.

Lemma ACP_of_pres0 : forall Σ sp sp' m m', rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) sp' 0 0 m m' -> sp' <= sp ->
  ACP Σ sp (fun _ => False) m m'.
Proof. intros Σ sp sp' m m' H Hs a Ha _. apply H; [exact (aclient_sp_le _ _ _ _ _ Hs Ha) | lia]. Qed.

(** Client memory below [sp] lies below the stack's low bound. *)
Lemma aclient_low : forall (Σ : rts RT) (m : mem) usp lo a, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) usp a -> a < usp -> a < lo.
Proof.
  intros Σ m usp lo a HA L1 L2 L3 [H|[H|[H|[H|H]]]] Hlt.
  - lia.
  - pose proof (client_static_range a H). unfold SEGTOP_A in L2. lia.
  - destruct H as (p & n & Hin & Ha). destruct (af_live_range RT AF Σ m p n HA Hin) as (_ & E & _). lia.
  - destruct H as (f & k & Hin & Ha). destruct (af_frames_range RT AF Σ m f k HA Hin) as (_ & E & _). lia.
  - destruct H as (f & k & Hin & Ha). destruct (af_frames_range RT AF Σ m f k HA Hin) as (F0 & E & _).
    pose proof (af_sp0_range RT AF Σ m HA) as SP.
    pose proof (shad_mono (f + fs_size k) USTACK_TOP ltac:(unfold STACK_WIN in *; lia)). lia.
Qed.

(** A write in the stack below [sp] keeps the client's bytes at [sp]. *)
Lemma ACP_munch_low : forall (Σ : rts RT) (m m' : mem) usp lo L H, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo -> lo <= L -> H <= usp -> munch [(L, H)] m m' ->
  ACP Σ usp (fun _ => False) m m'.
Proof.
  intros Σ m m' usp lo L H HA L1 L2 L3 HL HH MU a Ha _. apply MU. cbn [outside]. split; [| exact I].
  intros [H1 H2]. pose proof (aclient_low Σ m usp lo _ HA L1 L2 L3 Ha ltac:(lia)). lia.
Qed.

(** The shadow of a byte of a fake frame is client memory. *)
Lemma shad_fframe : forall (Σ : rts RT) sp f k x, In (f, k) (rt_frames RT Σ) -> f mod 64 = 0 -> f <= x < f + fs_size k ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) sp (shad x).
Proof.
  intros Σ sp f k x Hin Hf Hx. right; right; right; right. exists f, k. split; [exact Hin|].
  pose proof (fs_size_mod64 k) as M. unfold shad. Z.div_mod_to_equations. lia.
Qed.

(** A byte of a fake frame, below its last 8 bytes, is client memory. *)
Lemma in_fframe_aclient : forall (Σ : rts RT) sp f k x, In (f, k) (rt_frames RT Σ) -> f <= x < f + fs_size k - 8 ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) sp x.
Proof. intros Σ sp f k x Hin Hx. right; right; right; left. exists f, k. split; [exact Hin | exact Hx]. Qed.

(** The template's addressability across a change that keeps the client's bytes outside it: its shadow is client
    memory (the fake frame's), and the shadow lies apart from the frame. *)
Lemma acc_tpl_keep : forall (Σ : rts RT) (m m' : mem) sp P f k T n, acc bsegs m T n -> ACP Σ sp P m m' ->
  In (f, k) (rt_frames RT Σ) -> f mod 64 = 0 -> f <= T -> T + n <= f + fs_size k -> 0 <= n ->
  (forall i, 0 <= i < n -> ~ P (shad (T + i))) -> 0 <= T -> T + n < 2 ^ 47 -> acc bsegs m' T n.
Proof.
  intros Σ m m' sp P f k T n H K Hin Hf H1 H2 Hn HP T0 T1.
  apply (acc_keep_shad m m' T n H). intros i Hi. assert (Sr : 0 <= shad (T + i) < 2 ^ 64) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  apply K; rewrite wa_unsigned by lia; [| exact (HP i Hi)].
  exact (shad_fframe Σ sp f k (T + i) Hin Hf ltac:(lia)).
Qed.

(** The interceptor contracts seal_open calls. *)
Hypothesis SLC : strlen_icontract RT.
Hypothesis MSC : memset_icontract RT e_memset.
Hypothesis SRC : strrchr_icontract RT.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** The template's first 11 bytes, and the name's. *)
Definition TPL11 : list byte := gz_bytes [103; 122; 105; 111; 46; 88; 88; 88; 88; 88; 88].
Definition NAME11 : list byte := gz_bytes GZIO_NAME.

Lemma TPL11_len : length TPL11 = 11%nat. Proof. reflexivity. Qed.
Lemma NAME11_len : length NAME11 = 11%nat. Proof. reflexivity. Qed.

Lemma TPL11_nz : ~ In (Z_to_bv 8 0) TPL11.
Proof. vm_compute. intros H. repeat (destruct H as [H|H]; [inversion H|]). exact H. Qed.

Lemma NAME11_nz : ~ In (Z_to_bv 8 0) NAME11.
Proof. vm_compute. intros H. repeat (destruct H as [H|H]; [inversion H|]). exact H. Qed.

Lemma NAME_noslash : ~ In (Z_to_bv 8 47) (NAME11 ++ [Z_to_bv 8 0]).
Proof. vm_compute. intros H. repeat (destruct H as [H|H]; [inversion H|]). exact H. Qed.

(** strrchr(t, '/') on "gzio.000000" is NULL. *)
Lemma memrchr_name_null : forall P0 r, C3_MuslStr.memrchr_resA P0 (NAME11 ++ [Z_to_bv 8 0]) (Z_to_bv 8 47) r -> r = Z_to_bv 64 0.
Proof.
  intros P0 r [[-> _] | (k & _ & _ & Hk & _)]; [reflexivity|].
  exfalso. apply NAME_noslash. exact (nth_error_In _ _ Hk).
Qed.

(** From __wrap_mkstemp's entry to musl's open: seal_open's frame, strlen(t) = 11, the six 'X's, memset(t + 5,
    '0', 6), strrchr(t, '/') = NULL, and the tail call of open(t, 577, 384) with the caller's ra, s0, s1. *)
Lemma mk_seal : forall (Σ : rts RT) (PM : Model -> Prop)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp T fT : Z) (kT : nat) (cf : config),
  fdfs_only PM -> mat_stable PM -> ART RT Σ m -> mem_inv bsegs m ->
  stk bsegs m lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo -> SEGTOP_A <= lo -> shad USTACK_TOP <= lo ->
  lo + RT_STACK + 128 <= usp -> usp + 16 <= USTACK_TOP -> usp mod 16 = 0 ->
  In (fT, kT) (rt_frames RT Σ) -> fT <= T -> T + 16 <= fT + fs_size kT - 8 -> T mod 8 = 0 ->
  bytes_at bsegs m T (gz_bytes HW_TPL0) -> acc bsegs m T 12 -> rng_class RT Σ T 12 ->
  ASTA RT Σ PM (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                         s11 t3 t4 t5 t6 F fc HW_MKSTEMP m)) cf ->
  cps bsegs (eq cf) (ASTA RT Σ PM (fun ms => exists (m4 : mem) (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                                                  (F' : bvmap 5 word),
      ms = entry_st ra (wz usp) gp tp t0' t1' t2' s0 s1 (wz T) (wz 577) (wz 384) a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 t3' t4' t5' t6' F' fc D_iface.e_open m4
      /\ ART RT Σ m4 /\ mem_inv bsegs m4 /\ wmono bsegs m m4 /\ stk bsegs m4 lo usp
      /\ ACP Σ usp (fun x => T + 5 <= x < T + 11) m m4
      /\ bytes_at bsegs m4 T (gz_bytes (GZIO_NAME ++ [0])))).
Proof.
  intros until cf. intros FDO MST ART0 MI0 STK0 LOW LOS SHL LOU UT U16 INF FT1 FT2 T8 TPL ACC0 RNG HA.
  pose proof (af_frames_align RT AF Σ m fT kT ART0 INF) as (FA & FS).
  pose proof (af_frames_range RT AF Σ m fT kT ART0 INF) as (FP & FR & _ & _).
  pose proof (af_frames_hi RT AF Σ m fT kT ART0 INF) as FH.
  pose proof (fs_size_pos kT) as FSP.
  assert (TLO : T + 16 <= lo) by (unfold STACK_WIN in *; lia).
  assert (EU32 : bv_unsigned (wz (usp + -32)) = usp + -32) by (apply unsigned_lit; ul).
  (* the template's bytes and its shadow are the fake frame's: client memory, apart from the stack *)
  assert (KT : forall x, T <= x < T + 16 -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp x)
    by (intros x Hx; exact (in_fframe_aclient Σ usp fT kT x INF ltac:(lia))).
  assert (AGT : forall (mA mB : mem) (P : Z -> Prop), ACP Σ usp P mA mB -> forall a b, T <= a -> b <= T + 16 ->
            (forall x, a <= x < b -> ~ P x) -> agree_on (fun x => a <= x < b) mA mB).
  { intros mA mB P K a b Ha Hb HP x Hx. apply K; [apply KT; lia | apply HP; lia]. }
  assert (SHX : forall i, 0 <= i < 12 -> ~ (T + 5 <= shad (T + i) < T + 11)).
  { intros i Hi. unfold shad, SHB. destruct FH as [FH|FH]; Z.div_mod_to_equations; lia. }
  assert (ACCK : forall (m' : mem) P, ACP Σ usp P m m' -> (forall i, 0 <= i < 12 -> ~ P (shad (T + i))) ->
            acc bsegs m' T 12).
  { intros m' P K HP. exact (acc_tpl_keep Σ m m' usp P fT kT T 12 ACC0 K INF FA FT1 ltac:(lia) ltac:(lia) HP
                               ltac:(lia) ltac:(ul)). }
  rewrite tpl0_pieces in TPL. destruct (bytes_at_mid m T _ _ _ TPL) as (PRE0 & XS0 & NUL0).
  change (Z.of_nat (length (gz_bytes TPL_PRE))) with 5 in XS0, NUL0.
  change (Z.of_nat (length XS6)) with 6 in NUL0.
  rewrite <- tpl0_pieces in TPL.
  (* 1. seal_open's frame, to strlen *)
  change HW_MKSTEMP with MS_ENTRY in HA.
  pose proof (msA_entry usp lo T ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                t6 F fc m STK0 LOS ltac:(ul) ltac:(ul) ltac:(ul) MI0) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  eapply cps_seq; [eapply cps_conseq; [exact (asta_evt' RT AF Σ PM _ _ MST W1') | intros c0 <-; exact HA |
                                       intros c' H; exact H]|].
  apply cps_of_each. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & jk1 & -> & MU1 & WM1 & MI1 & FR1 & ST1) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 32) ART0); [ul| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [| exact I]. intros Hr. apply Ha. left. ul. }
  assert (AC1 : ACP Σ usp (fun _ => False) m m1)
    by exact (ACP_munch_low Σ m m1 usp lo (usp - 32) usp ART0 LOW LOS SHL ltac:(ul) ltac:(lia) MU1).
  (* 2. strlen(t) = 11 *)
  pose proof (af_frames_wr RT AF Σ m1 fT kT ART1 INF) as (WF1 & _).
  destruct (wr_at_rw_CB m1 (T + 12) 4 ltac:(apply (wr_at_sub m1 fT (fs_size kT - 8) (T + 12) 4 WF1); lia) ltac:(lia))
    as (sj1 & SJ1).
  destruct SJ1 as [[[LJ1 _] BJ1] _]. cbn [cells_bytes cbytes] in BJ1. rewrite app_nil_r in BJ1.
  assert (TPL1 : bytes_at bsegs m1 T (gz_bytes HW_TPL0)).
  { apply (bytes_at_agree bsegs m m1 _ _ TPL). apply (AGT m m1 _ AC1); [lia | cbn; lia | intros x _ H; exact H]. }
  assert (B1 : bytes_at bsegs m1 T (TPL11 ++ Z_to_bv 8 0 :: sj1)).
  { change (TPL11 ++ Z_to_bv 8 0 :: sj1) with ((TPL11 ++ [Z_to_bv 8 0]) ++ sj1). apply bytes_at_app.
    split; [exact TPL1|]. change (Z.of_nat (length (TPL11 ++ [Z_to_bv 8 0]))) with 12. exact BJ1. }
  assert (CALL1 : call_ok RT Σ m1 (wz (usp + -32)) lo).
  { unfold call_ok. rewrite EU32. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
    Z.div_mod_to_equations. lia. }
  assert (CS1 : checked_src RT Σ m1 (wz (usp + -32)) lo T (Z.of_nat (length TPL11) + 1)).
  { rewrite TPL11_len. split; [intros _; split; [exact (ACCK m1 _ AC1 (fun i _ H => H)) | exact RNG]|]. left. lia. }
  pose proof (SLC Σ PM (wz MS_RA_LEN) (wz (usp + -32)) gp tp t0 t1 t2 (wz T) (wz 0) (wz T) (wz 0) a2 a3 a4 a5 a6 a7 s2
                s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 T TPL11 sj1 lo FDO MST eq_refl B1 TPL11_nz
                ltac:(rewrite TPL11_len; cbn; lia) ltac:(rewrite TPL11_len, LJ1; Z.div_mod_to_equations; lia)
                ltac:(ul) ltac:(left; rewrite TPL11_len, LJ1; lia) CS1 ART1 MI1 CALL1) as C2.
  eapply cps_seq; [eapply cps_conseq; [exact C2 | intros c0 <-; exact Hc1' | intros c' H; exact H]|].
  apply cps_of_each. intros c2 Hc2. unfold icpt_post in Hc2.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & _) & Hc2').
  clear Hc2 C2.
  destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
  rewrite EU32 in ST2, PRES2.
  assert (AC2 : ACP Σ usp (fun _ => False) m1 m2) by exact (ACP_of_pres0 Σ usp (usp + -32) m1 m2 PRES2 ltac:(lia)).
  assert (FR2 : rw_cells bsegs m2 (usp + -32) [CB 8 jk1; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR1). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply PRES2; [left; ul | lia]. }
  (* 3. the six 'X's, to memset *)
  rewrite (ret_pc_even MS_RA_LEN ltac:(unfold MS_RA_LEN; lia) ltac:(unfold MS_RA_LEN; lia)) in Hc2'.
  change (Z_to_bv 64 (Z.of_nat (length TPL11))) with (wz 11) in Hc2'.
  assert (XS2 : rw_cells bsegs m2 (T + 5) [CB 6 XS6]).
  { pose proof (af_frames_wr RT AF Σ m2 fT kT ART2 INF) as (WF2 & _).
    apply (rw_CB_of m2 (T + 5) XS6); [| apply (wr_at_sub m2 fT (fs_size kT - 8) (T + 5) 6 WF2); cbn; lia].
    apply (bytes_at_agree bsegs m m2 _ _ XS0).
    apply (AGT m m2 _ (ACP_trans Σ usp _ _ m m1 m2 AC1 AC2)); [lia | cbn; lia | intros x _ [H|H]; exact H]. }
  pose proof (msA_scan (usp + -32) T gp tp u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2
                fc m2 ltac:(ul) ltac:(ul) XS2) as W3.
  lazymatch type of W3 with evt bsegs _ ?X =>
    assert (W3' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W3) end.
  clear W3.
  eapply cps_seq; [eapply cps_conseq; [exact (asta_evt' RT AF Σ PM _ _ MST W3') | intros c0 <-; exact Hc2' |
                                       intros c' H; exact H]|].
  apply cps_of_each. intros c3 Hc3.
  (* 4. memset(t + 5, '0', 6) *)
  assert (CALL2 : call_ok RT Σ m2 (wz (usp + -32)) lo).
  { unfold call_ok. rewrite EU32. split; [exact ST2|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
    Z.div_mod_to_equations. lia. }
  assert (ACC2 : acc bsegs m2 T 12).
  { apply (ACCK m2 _ (ACP_trans Σ usp _ _ m m1 m2 AC1 AC2)). intros i _ [H|H]; exact H. }
  assert (CD2 : checked_dst RT Σ m2 (wz (usp + -32)) (T + 5) 6).
  { pose proof (af_frames_wr RT AF Σ m2 fT kT ART2 INF) as (WF2 & _).
    split; [intros _; split; [exact (acc_sub bsegs m2 T 12 (T + 5) 6 ACC2 ltac:(lia) ltac:(lia))|]|].
    - right; left. exists fT, kT. split; [exact INF | lia].
    - split; [intros i Hi; apply (in_fframe_aclient Σ _ fT kT _ INF); lia|].
      apply (wr_at_sub m2 fT (fs_size kT - 8) (T + 5) 6 WF2); lia. }
  pose proof (MSC Σ PM (wz MS_RA_CPY) (wz (usp + -32)) gp tp u0 u1 u2 (wz T) (wz 0) (wz (T + 5)) (wz 48) (wz 6)
                (wz (T + 11)) (wz 88) b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc m2 (T + 5) 6
                (Z_to_bv 8 48) lo FDO MST eq_refl eq_refl eq_refl ltac:(ul) ltac:(cbn; lia) CD2 ART2 MI2 CALL2) as C4.
  eapply cps_seq; [eapply cps_conseq; [exact C4 | intros c0 <-; exact Hc3 | intros c' H; exact H]|].
  apply cps_of_each. intros c4 Hc4. unfold icpt_post in Hc4.
  destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m3 & RS4 & (ART3 & MI3 & WM3 & ST3) & PRES3 & SEAL3) & Hc4').
  clear Hc4 C4.
  destruct RS4 as (v0 & v1 & v2 & c1' & c2' & c3' & c4' & c5' & c6' & c7' & v3 & v4 & v5 & v6 & F3 & ->).
  rewrite EU32 in ST3, PRES3.
  assert (AC3 : ACP Σ usp (fun x => T + 5 <= x < T + 11) m2 m3).
  { apply (ACP_weak Σ usp _ _ m2 m3 (ACP_of_pres Σ usp (usp + -32) (T + 5) 6 m2 m3 PRES3 ltac:(lia))).
    intros x H. lia. }
  assert (FR3 : rw_cells bsegs m3 (usp + -32) [CB 8 jk1; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree_nw bsegs m2 m3 _ _ FR2). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply PRES3; [left; ul | ul]. }
  (* 5. to strrchr *)
  rewrite (ret_pc_even MS_RA_CPY ltac:(unfold MS_RA_CPY; lia) ltac:(unfold MS_RA_CPY; lia)) in Hc4'.
  pose proof (msA_seal (usp + -32) T gp tp v0 v1 v2 (wz (T + 5)) c1' c2' c3' c4' c5' c6' c7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 v3 v4 v5 v6 F3 fc m3) as W5.
  lazymatch type of W5 with evt bsegs _ ?X =>
    assert (W5' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W5) end.
  clear W5.
  eapply cps_seq; [eapply cps_conseq; [exact (asta_evt' RT AF Σ PM _ _ MST W5') | intros c0 <-; exact Hc4' |
                                       intros c' H; exact H]|].
  apply cps_of_each. intros c5 Hc5.
  (* 6. strrchr(t, '/') = NULL *)
  assert (AC13 : ACP Σ usp (fun x => T + 5 <= x < T + 11) m m3).
  { apply (ACP_weak Σ usp _ _ m m3 (ACP_trans Σ usp _ _ m m2 m3 (ACP_trans Σ usp _ _ m m1 m2 AC1 AC2) AC3)).
    intros x [[H|H]|H]; [destruct H | destruct H | exact H]. }
  assert (BN3 : bytes_at bsegs m3 T (gz_bytes (GZIO_NAME ++ [0]))).
  { rewrite name0_pieces. apply bytes_at_join3.
    - apply (bytes_at_agree bsegs m m3 _ _ PRE0). apply (AGT m m3 _ AC13); [lia | cbn; lia | intros x Hx H; cbv beta in H; cbn in Hx; lia].
    - change (Z.of_nat (length (gz_bytes TPL_PRE))) with 5. rewrite seal6_repeat. exact SEAL3.
    - change (Z.of_nat (length (gz_bytes TPL_PRE))) with 5. change (Z.of_nat (length (gz_bytes SEAL6))) with 6.
      apply (bytes_at_agree bsegs m m3 _ _ NUL0). apply (AGT m m3 _ AC13); [lia | cbn; lia | intros x Hx H; cbv beta in H; cbn in Hx; lia]. }
  pose proof (af_frames_wr RT AF Σ m3 fT kT ART3 INF) as (WF3 & _).
  destruct (wr_at_rw_CB m3 (T + 12) 4 ltac:(apply (wr_at_sub m3 fT (fs_size kT - 8) (T + 12) 4 WF3); lia) ltac:(lia))
    as (sj3 & SJ3).
  destruct SJ3 as [[[LJ3 _] BJ3] _]. cbn [cells_bytes cbytes] in BJ3. rewrite app_nil_r in BJ3.
  assert (B3 : bytes_at bsegs m3 T (NAME11 ++ Z_to_bv 8 0 :: sj3)).
  { change (NAME11 ++ Z_to_bv 8 0 :: sj3) with ((NAME11 ++ [Z_to_bv 8 0]) ++ sj3). apply bytes_at_app.
    split; [exact BN3|]. change (Z.of_nat (length (NAME11 ++ [Z_to_bv 8 0]))) with 12. exact BJ3. }
  assert (CALL3 : call_ok RT Σ m3 (wz (usp + -32)) lo).
  { unfold call_ok. rewrite EU32. split; [exact ST3|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
    Z.div_mod_to_equations. lia. }
  assert (CS3 : checked_src RT Σ m3 (wz (usp + -32)) lo T (Z.of_nat (length NAME11) + 1)).
  { rewrite NAME11_len. split; [intros _; split; [exact (ACCK m3 _ AC13 SHX) | exact RNG]|]. left. lia. }
  change E_STRRCHR with e_strrchr in Hc5.
  pose proof (SRC Σ PM (wz MS_RA_RCHR) (wz (usp + -32)) gp tp v0 v1 v2 (wz T) (wz 0) (wz T) (wz 47) c2' c3' c4' c5' c6'
                c7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6 F3 fc m3 T NAME11 sj3 (Z_to_bv 8 47) lo FDO MST eq_refl
                eq_refl B3 NAME11_nz ltac:(rewrite NAME11_len; cbn; lia)
                ltac:(rewrite NAME11_len, LJ3; Z.div_mod_to_equations; lia) ltac:(ul)
                ltac:(left; rewrite NAME11_len, LJ3; lia) CS3 ART3 MI3 CALL3) as C6.
  eapply cps_seq; [eapply cps_conseq; [exact C6 | intros c0 <-; exact Hc5 | intros c' H; exact H]|].
  apply cps_of_each. intros c6 (r & MR & Hc6). unfold icpt_post in Hc6.
  rewrite (memrchr_name_null T r MR) in Hc6.
  destruct (ASTA_unpack RT Σ _ _ c6 Hc6) as (ms6 & (m4 & RS6 & (ART4 & MI4 & WM4 & ST4) & PRES4 & _) & Hc6').
  clear Hc6 C6.
  destruct RS6 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & ->).
  rewrite EU32 in ST4, PRES4.
  assert (AC4 : ACP Σ usp (fun _ => False) m3 m4) by exact (ACP_of_pres0 Σ usp (usp + -32) m3 m4 PRES4 ltac:(lia)).
  assert (FR4 : rw_cells bsegs m4 (usp + -32) [CB 8 jk1; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree_nw bsegs m3 m4 _ _ FR3). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply PRES4; [left; ul | lia]. }
  (* 7. seal_open's frame released, the tail call of open *)
  rewrite (ret_pc_even MS_RA_RCHR ltac:(unfold MS_RA_RCHR; lia) ltac:(unfold MS_RA_RCHR; lia)) in Hc6'.
  pose proof (msA_tail usp lo T ra gp tp w0 w1 w2 s0 s1 d1 d2 d3 d4 d5 d6 d7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6
                F4 fc m4 jk1 ST4 LOS ltac:(ul) ltac:(ul) FR4 MI4) as W7.
  lazymatch type of W7 with evt bsegs _ ?X =>
    assert (W7' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W7) end.
  clear W7.
  eapply cps_conseq; [exact (asta_evt' RT AF Σ PM _ _ MST W7') | intros c0 <-; exact Hc6' |].
  intros c7 Hc7. eapply asta_mono; [exact Hc7|]. intros ms (-> & ST4').
  exists m4, w0, w1, w2, d3, d4, d5, d6, d7, w3, w4, w5, w6, F4. split; [reflexivity|].
  split; [exact ART4|]. split; [exact MI4|].
  split; [exact (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ WM1 WM2) WM3) WM4)|].
  split; [exact ST4'|]. split.
  - apply (ACP_weak Σ usp _ _ m m4 (ACP_trans Σ usp _ _ m m3 m4 AC13 AC4)). intros x [H|H]; [exact H | destruct H].
  - apply (bytes_at_agree bsegs m3 m4 _ _ BN3). apply (AGT m3 m4 _ AC4); [lia | cbn; lia | intros x _ H; exact H].
Qed.

(* ------------------------------------------------------------------------- *)
(* musl's open and its openat trap                                           *)
(* ------------------------------------------------------------------------- *)

(** open's flags at the trap: O_WRONLY|O_CREAT|O_TRUNC with O_LARGEFILE. *)
Definition OPEN_FL : Z := 33345.

Lemma nretA_svc : forall R F pc x8 fc rv m ro r,
  nretA (MSsvc R F pc x8 fc rv m ro) (mkEffect r [] []) = MS (bvmap_set 10 r R) F (pc + Z_to_bv 64 4)%bv fc None m ro.
Proof. reflexivity. Qed.

(** open's machine state at its openat trap ([mk_walk]'s end). *)
Definition mk_svc (ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (usp T : Z) (m5 : mem) : machine_state :=
  MSsvc (mkR (wz 0xb8568) (wz (usp + -96)) gp tp (wz T) t1 t2 (wz 577) (wz D_iface.SSP_GUARD)
             (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xc272c) (wz 56) fc None m5 (seg_rom bsegs).

(** From open(t, 577, 384)'s entry to its openat trap (MuslSealB's openC_walkA), in every configuration: the trap's
    node is the write-create open of the sealed name, safe, and the frame, the client's bytes and the name kept. *)
Lemma mk_walk : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m4 : mem) (lo usp T : Z) (g : word) (c : config),
  mat_stable PMc -> ART RT Σ m4 -> mem_inv bsegs m4 -> stk bsegs m4 lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo -> lo + 128 <= usp -> usp + 16 <= USTACK_TOP -> 0 <= T -> T + 12 <= lo ->
  ro_cells bsegs m4 D_iface.SSP_GUARD [C8 g] -> bytes_at bsegs m4 T (gz_bytes (GZIO_NAME ++ [0])) ->
  ASTA RT Σ (pin PMc mo0) (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz T) (wz 577) (wz 384) a3 a4 a5 a6 a7 s2 s3 s4
                                 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc D_iface.e_open m4)) c ->
  cps bsegs (eq c) (fun c1 => exists (m5 : mem) (junk : list byte),
      ASTA RT Σ (pin PMc mo0)
        (eq (mk_svc ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc usp T m5)) c1
      /\ at_node bsegs (NOpenF (bytes_of GZIO_NAME) OPEN_FL)
           (mk_svc ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc usp T m5)
      /\ nsafe (NOpenF (bytes_of GZIO_NAME) OPEN_FL) mo0
      /\ ACP Σ usp (fun _ => False) m4 m5 /\ wmono bsegs m4 m5 /\ mem_inv bsegs m5 /\ ART RT Σ m5
      /\ rw_cells bsegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3; C8 a4; C8 a5;
                                         C8 a6; C8 a7]
      /\ stk bsegs m5 lo (usp + -96) /\ bytes_at bsegs m5 T (gz_bytes (GZIO_NAME ++ [0]))).
Proof.
  intros until c. intros MST ART4 MI4 STK4 LOW LOS SHL LOU UT T0 TLO SSP4 BN4 HA.
  pose proof (af_got_lib RT AF Σ m4 ART4) as (_ & GOT).
  pose proof (openC_walkA usp T ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
                lo g STK4 LOS ltac:(ul) ltac:(ul) GOT SSP4 MI4) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  eapply cps_conseq; [exact (asta_evt' RT AF Σ (pin PMc mo0) _ _ (pin_mat_stable PMc mo0 MST) W1') |
                      intros c0 <-; exact HA |].
  intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m5 & junk & -> & MU5 & WM5 & MI5 & FR5 & ST5) & Hc1'). clear Hc1.
  assert (ART5 : ART RT Σ m5).
  { apply (af_frame RT AF Σ m4 m5 (usp - 96) ART4); [ul| |exact WM5].
    intros a Ha. apply MU5. cbn [outside]. split; [| exact I]. intros Hr. apply Ha. left. ul. }
  assert (AC5 : ACP Σ usp (fun _ => False) m4 m5)
    by exact (ACP_munch_low Σ m4 m5 usp lo (usp - 96) usp ART4 LOW LOS SHL ltac:(ul) ltac:(lia) MU5).
  assert (BN5 : bytes_at bsegs m5 T (gz_bytes (GZIO_NAME ++ [0]))).
  { apply (bytes_at_agree bsegs m4 m5 _ _ BN4). intros x Hx.
    change (Z.of_nat (length (gz_bytes (GZIO_NAME ++ [0])))) with 12 in Hx.
    apply MU5. cbn [outside]. split; [| exact I]. ul. }
  exists m5, junk. split; [exact Hc1'|]. split.
  { unfold at_node, mk_svc. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact NAME11_nz|]. split; [reflexivity|].
    change (areg (MSsvc (mkR (wz 0xb8568) (wz (usp + -96)) gp tp (wz T) t1 t2 (wz 577) (wz D_iface.SSP_GUARD)
                            (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz 0xc272c) (wz 56) fc None m5 (seg_rom bsegs)) 11) with (wz T).
    rewrite unsigned_lit by ul.
    split; [exact BN5 | change (Z.of_nat (length (bytes_of GZIO_NAME))) with 11; ul]. }
  split.
  { cbn [nsafe]. unfold OPEN_FL. split; [lia|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|].
    split; [vm_compute; lia|]. split; vm_compute; reflexivity. }
  split; [exact AC5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact ART5|]. split; [exact FR5|].
  split; [exact ST5 | exact BN5].
Qed.

(** The forced-only trap ([trap_openF] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAH/MuslBridgeA.v): a hypothesis here, so that this file builds in both
    configurations (projects/zlib/gzio_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/GzBInstP/HarnessMkFO.v gives it; the equivalence row's walk is GzBInstP/HarnessMkW's). *)
Hypothesis TRAPF : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (fl : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NOpenF p fl) msT -> nsafe (NOpenF p fl) mo0 ->
  cps bsegs (eq ct) (fun c' => exists (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpenF p fl) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True) (eq (nretA msT eff)) c').

(** From open(t, 577, 384)'s entry through its openat trap: every answer lps keeps is a gnstepA step of the
    write-create node from the pinned model [mo0], and the run goes on after the trap. *)
Lemma mk_trap : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m4 : mem) (lo usp T : Z) (g : word) (c : config),
  mat_stable PMc -> ART RT Σ m4 -> mem_inv bsegs m4 -> stk bsegs m4 lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo -> lo + 128 <= usp -> usp + 16 <= USTACK_TOP -> 0 <= T -> T + 12 <= lo ->
  ro_cells bsegs m4 D_iface.SSP_GUARD [C8 g] -> bytes_at bsegs m4 T (gz_bytes (GZIO_NAME ++ [0])) ->
  ASTA RT Σ (pin PMc mo0) (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz T) (wz 577) (wz 384) a3 a4 a5 a6 a7 s2 s3 s4
                                 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc D_iface.e_open m4)) c ->
  cps bsegs (eq c) (fun c' => exists (m5 : mem) (junk : list byte) (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpenF (bytes_of GZIO_NAME) OPEN_FL) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True)
           (eq (nretA (MSsvc (mkR (wz 0xb8568) (wz (usp + -96)) gp tp (wz T) t1 t2 (wz 577) (wz D_iface.SSP_GUARD)
                                 (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (wz 0xc272c) (wz 56) fc None m5 (seg_rom bsegs)) eff)) c'
      /\ ACP Σ usp (fun _ => False) m4 m5 /\ wmono bsegs m4 m5 /\ mem_inv bsegs m5 /\ ART RT Σ m5
      /\ rw_cells bsegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3; C8 a4; C8 a5;
                                         C8 a6; C8 a7]
      /\ stk bsegs m5 lo (usp + -96) /\ bytes_at bsegs m5 T (gz_bytes (GZIO_NAME ++ [0]))).
Proof.
  intros until c. intros MST ART4 MI4 STK4 LOW LOS SHL LOU UT T0 TLO SSP4 BN4 HA.
  eapply cps_seq; [exact (mk_walk Σ PMc mo0 ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                            t5 t6 F fc m4 lo usp T g c MST ART4 MI4 STK4 LOW LOS SHL LOU UT T0 TLO SSP4 BN4 HA)|].
  apply cps_ex. intros m5. apply cps_ex. intros junk.
  intros TT c1 (Hc1 & Hat & Hsafe & AC5 & WM5 & MI5 & ART5 & FR5 & ST5 & BN5) Hk.
  apply (TRAPF Σ PMc mo0 _ c1 (bytes_of GZIO_NAME) OPEN_FL Hc1 Hat Hsafe TT c1 eq_refl).
  intros c' (eff & mo1 & Hst & Ho & HA'). apply Hk.
  exists m5, junk, eff, mo1. split; [exact Hst|]. split; [exact Ho|]. split; [exact HA'|].
  split; [exact AC5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact ART5|]. split; [exact FR5|].
  split; [exact ST5 | exact BN5].
Qed.

(** A write of the stack below [sp] and of one more range keeps the client's bytes outside that range. *)
Lemma ACP_munch2 : forall (Σ : rts RT) (m m' : mem) usp lo L H E1 E2, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo -> lo <= L -> H <= usp -> munch [(L, H); (E1, E2)] m m' ->
  ACP Σ usp (fun x => E1 <= x < E2) m m'.
Proof.
  intros Σ m m' usp lo L H E1 E2 HA L1 L2 L3 HL HH MU a Ha Hn. cbv beta in Hn. apply MU. cbn [outside].
  split; [| split; [exact Hn | exact I]].
  intros [H1 H2]. pose proof (aclient_low Σ m usp lo _ HA L1 L2 L3 Ha ltac:(lia)). lia.
Qed.

(** A model [ret] over an evt stretch from a pinned config (WalkB's [implMA_ret_evt] at the instance). *)
Lemma retA : forall {A} (a : A) (s : GSt) (Q : A -> GSt -> config -> Prop) (Σ : rts RT) PMc mo0
    (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> Q a s c') -> implMA bsegs node gnstepA obsF (mret a) s Q c.
Proof.
  intros A a s Q Σ PMc mo0 Pm Pm' c H1 H2 H3 H4. eapply implMA_ret_evt.
  all: first [exact AF | exact gA_nstep_obs | exact H1 | exact H2 | exact H3 | exact H4].
Qed.

(* ------------------------------------------------------------------------- *)
(* The statement                                                             *)
(* ------------------------------------------------------------------------- *)

Section Inst.
Context {CE__ : Ceiling} {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
(* 1.4: the model's i_inflate is monadic (Gz/GzOps' gi_inflate), as in GzInst/GzSt. *)
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.

Local Notation GOPS := (@gzops CE__ DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                          i_reset i_end).

(** GzAH/HarnessPreP's [mkstemp_stmtA] at the ASan instance. *)
Theorem gA_mkstemp_stmtA : mkstemp_stmtA GOPS gaddr genvA gframeA gclientA clA_live clA_frames RT gnstepA MK_STK.
Proof.
  intros T fT kT ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s
    lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  match goal with |- implMA _ _ _ _ _ _ ?Q _ => set (QQ := Q) end.
  destruct HP as (E0 & CLI & INF & FT1 & FT2 & T8 & TPL & (ve & ENO) & (g & SSP)). subst a0.
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof Henv as (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & LB).
  pose proof (Forall_inv HBS) as HB. cbv beta iota in HB. destruct (HB ltac:(lia)) as (ACC0 & RNG). clear HBS HB.
  set (usp := bv_unsigned sp) in *.
  assert (Esp : sp = wz usp) by (unfold usp; symmetry; apply wa_unsigned_id).
  pose proof CALL as (STK0 & LOW & LRT & UTOP & U16).
  unfold MK_STK in Hlo.
  assert (INFS : In (fT, kT) (rt_frames RT Σ)) by exact (HCF _ INF).
  pose proof (af_frames_range RT AF Σ m fT kT ART0 INFS) as (FP & FR & _ & _).
  pose proof (af_frames_align RT AF Σ m fT kT ART0 INFS) as (FA & FS).
  pose proof (fs_size_pos kT) as FSP.
  assert (TLO : T + 16 <= lo) by (unfold STACK_WIN in *; lia).
  assert (TSEG : SEGTOP_A <= T) by lia.
  rewrite Esp in HA.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  set (mo0 := cfg_model cf) in *.
  (* errno and the stack guard: client statics, apart from the template *)
  assert (CSE : forall x, D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4 -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp x).
  { intros x Hx. right; left. apply D_clx.client_static_intro. unfold D_defs.ERRNO_A, D_defs.TP_A in Hx. lia. }
  assert (CSS : forall x, D_iface.SSP_GUARD <= x < D_iface.SSP_GUARD + 8 ->
            aclient (rt_live RT Σ) (rt_frames RT Σ) usp x).
  { intros x Hx. right; left. apply D_clx.client_static_intro. unfold D_iface.SSP_GUARD in Hx. lia. }
  assert (ESEG : D_defs.ERRNO_A + 4 <= SEGTOP_A /\ D_iface.SSP_GUARD + 8 <= SEGTOP_A)
    by (unfold D_defs.ERRNO_A, D_defs.TP_A, D_iface.SSP_GUARD, SEGTOP_A; lia).
  (* the machine, to the openat trap and through it *)
  assert (MK : cps bsegs (eq cf) (fun c' => exists (m5 : mem) (junk : list byte)
        (t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpenF (bytes_of GZIO_NAME) OPEN_FL) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True)
           (eq (nretA (MSsvc (mkR (wz 0xb8568) (wz (usp + -96)) gp tp (wz T) t1' t2' (wz 577) (wz D_iface.SSP_GUARD)
                                 (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                             F' (wz 0xc272c) (wz 56) fc None m5 (seg_rom bsegs)) eff)) c'
      /\ ACP Σ usp (fun x => T + 5 <= x < T + 11) m m5 /\ wmono bsegs m m5 /\ mem_inv bsegs m5 /\ ART RT Σ m5
      /\ rw_cells bsegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3'; C8 a4'; C8 a5';
                                         C8 a6'; C8 a7']
      /\ stk bsegs m5 lo (usp + -96) /\ bytes_at bsegs m5 T (gz_bytes (GZIO_NAME ++ [0])))).
  { eapply cps_seq.
    { exact (mk_seal Σ (pin PMc mo0) ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6 F fc m lo usp T fT kT cf (pin_fdfs_only PMc mo0 FDO) (pin_mat_stable PMc mo0 MST) ART0 MI STK0 LOW
               LOI SH ltac:(ul) UTOP U16 INFS FT1 FT2 T8 TPL ACC0 RNG HAp). }
    apply cps_of_each. intros c4 Hc4.
    destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m4 & t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5'
                                                & t6' & F' & -> & ART4 & MI4 & WM4 & ST4 & AC4 & BN4) & Hc4').
    clear Hc4.
    assert (SSP4 : ro_cells bsegs m4 D_iface.SSP_GUARD [C8 g]).
    { apply (ro_cells_agree bsegs m m4 _ _ SSP). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AC4; [apply CSS; lia | cbv beta; lia]. }
    eapply cps_conseq; [exact (mk_trap Σ PMc mo0 ra gp tp t0' t1' t2' s0 s1 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                                s10 s11 t3' t4' t5' t6' F' fc m4 lo usp T g c4 MST ART4 MI4 ST4 LOW LOI SH ltac:(ul)
                                UTOP ltac:(lia) ltac:(lia) SSP4 BN4 Hc4') | intros c0 <-; reflexivity |].
    intros c' (m5 & junk & eff & mo1 & Hst & Ho & HA5 & AC5 & WM5 & MI5 & ART5 & FR5 & ST5 & BN5).
    exists m5, junk, t1', t2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', eff, mo1.
    split; [exact Hst|]. split; [exact Ho|]. split; [exact HA5|].
    split; [apply (ACP_weak Σ usp _ _ m m5 (ACP_trans Σ usp _ _ m m4 m5 AC4 AC5)); intros x [H|H];
            [exact H | destruct H]|].
    split; [exact (wmono_trans _ _ _ _ WM4 WM5)|]. split; [exact MI5|]. split; [exact ART5|]. split; [exact FR5|].
    split; [exact ST5 | exact BN5]. }
  (* the post, from the return of open to the harness *)
  assert (POST : forall (s' : GSt) (rr : Z + Z) (m' : mem) (c3 : config) (a0' : word) (Pfp : Z -> Prop)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
      gfd_ok s' -> gs_p s' = gs_p s -> ghost_keep s s' ->
      ACP Σ usp Pfp m m' -> (forall x, Pfp x -> (T <= x < T + 12) \/ (D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4)) ->
      wmono bsegs m m' -> mem_inv bsegs m' -> stk bsegs m' lo usp -> ART RT Σ m' ->
      a0' = gzw (match rr with inl fd => fd | inr _ => -1 end) ->
      (match rr with inl fd => 3 <= fd <= 4096 | inr _ => True end) ->
      bytes_at bsegs m' T (gz_bytes (GZIO_NAME ++ [0])) -> (exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) ->
      ASTA RT Σ (fun _ => True)
        (eq (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'
                     t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))) c3 ->
      QQ rr s' c3).
  { intros s' rr m' c3 a0' Pfp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' GF' Ep GK ACm HPf WM' MI' ST'
      ART' A0 RR BN' EN' HA3.
    unfold QQ. exists Σ. split.
    - eapply asta_mono; [exact HA3|]. intros ms <-. split.
      + exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc, m'.
        split; [reflexivity|]. split; [exact FRM|]. split.
        { split; [| exact (conj HTP (conj HLV (conj HCL (conj HCF HBD))))].
          apply (genvA_state_p c s s' m' [] sp tp lo); [| exact GF' | exact Ep].
          split; [exact ST'|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI'|].
          split; [exact GF|]. split; [exact OW|]. split; [exact CL|]. split; [exact CF|]. split; [exact ND|].
          split; [exact HD|]. split; [exact SH|]. split; [exact W|]. split; [exact N|]. split; [exact PS|].
          split; [exact CO|]. split; [exact FO|].
          (* the lib's cells: below the template, apart from errno *)
          apply (ACP_lib Σ usp Pfp m m' ACm LB). intros x Hx Hp. pose proof (lib_rangeA _ Hx) as R.
          destruct (HPf _ Hp) as [H1|H1]; [lia | exact (lib_not_errno x Hx H1)]. }
        split.
        { split; [| split; [rewrite Ep; reflexivity | split; [rewrite Ep; reflexivity | exact GK]]].
          intros x Hx Hk Ho. split; [| apply WM'].
          destruct (Z_lt_le_dec x USTACK_TOP) as [Hu|Hu].
          - apply ACm; rewrite wa_unsigned by lia.
            + exact (keptA_aclient RT Σ c _ x HCL HCF Hk Hu).
            + intros Hp. unfold ERRNO_IV in Ho. cbn [outside fst snd] in Ho. destruct Ho as (Ho1 & Ho2 & _).
              destruct (HPf _ Hp) as [H1|H1]; [exact (Ho1 H1)|].
              apply Ho2. unfold D_defs.ERRNO_A, D_defs.TP_A in H1. unfold TP_A. lia.
          - rewrite (mem_inv_none_above m' (wa x) MI'), (mem_inv_none_above m (wa x) MI); [reflexivity | |];
              rewrite wa_unsigned by lia; exact Hu. }
        split; [apply keeps_nil|].
        split; [exact A0|]. split; [exact RR|]. split; [exact BN' | exact EN'].
      + cbn [ms_mem]. split; [exact ART'|]. split; [exact MI'| exact ST'].
    - split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
      exact (live_keep_refl _ _ _). }
  (* the model: open *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gzops].
  apply bindA. unfold g_sys_open. apply getA. cbv beta zeta.
  destruct (open_guard s (bytes_of GZIO_NAME) (Z.lor MKSTEMP_FLAGS O_LARGEFILE)) eqn:G; [apply unrA|].
  change (Z.lor MKSTEMP_FLAGS O_LARGEFILE) with OPEN_FL in *.
  change (open_node (bytes_of GZIO_NAME) OPEN_FL) with (NOpenF (bytes_of GZIO_NAME) OPEN_FL).
  apply (sysA _ _ _ s _ cf _ MK).
  intros c' (m5 & junk & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & eff & mo1 & Hst & Ho & HA5
             & AC5 & WM5 & MI5 & ART5 & FR5 & ST5 & BN5).
  exists (strip eff), mo1. split; [exact Hst|]. split; [exact Ho|].
  intros v Hd.
  (* the answer *)
  pose proof Hst as (_ & (Hn & _) & _). cbn [nstep] in Hn.
  destruct (wcreate_res_ok_shape _ _ _ _ _ _ Hn) as (_ & (r & Er) & _ & _).
  assert (Ens : forall ms, nretA ms eff = nretA ms (mkEffect r [] [])).
  { intros ms. change (nret ms eff = nret ms (mkEffect r [] [])). transitivity (nret ms (strip eff));
      [symmetry; apply nret_strip | rewrite Er; reflexivity]. }
  rewrite Ens, nretA_svc, mkR_set_a0, pc_bdeec in HA5.
  rewrite Er in Hd. destruct (dec_open_g_Some' _ _ _ _ Hd) as [Hd' Hv].
  pose proof (asta_pin RT Σ _ _ c' HA5) as HA5p.
  assert (SSP5 : ro_cells bsegs m5 D_iface.SSP_GUARD [C8 g]).
  { apply (ro_cells_agree bsegs m m5 _ _ SSP). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AC5; [apply CSS; lia | cbv beta; lia]. }
  assert (ENO5 : rw_cells bsegs m5 D_defs.ERRNO_A [C4 ve]).
  { apply (rw_cells_agree_nw bsegs m m5 _ _ ENO). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AC5; [apply CSE; lia | cbv beta; lia]. }
  assert (EUT : bv_unsigned tp = TP_A) by (rewrite HTP; apply unsigned_lit; unfold TP_A; lia).
  destruct (dec_rz_fd_cases r v Hd') as [(e & -> & -> & He) | (Ev & Hv3)].
  - (* openat failed: open returns -1 with errno set *)
    replace (0 <=? - e) with false by (symmetry; apply Z.leb_gt; lia).
    rewrite errno_ret_wz in HA5p.
    eapply (retA (- e) s _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA5p).
    { intros ms <-. exact (openC_walkB_err usp T e ra gp tp t1' t2' s0 s1 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3' t4' t5' t6' F' fc m5 lo g ve junk ST5 LOI ltac:(ul) ltac:(ul) He FR5 SSP5
                             ltac:(rewrite EUT; unfold D_defs.ERRNO_A, D_defs.TP_A in ENO5; unfold TP_A; exact ENO5)
                             ltac:(rewrite EUT; unfold TP_A; lia) ltac:(rewrite EUT; unfold TP_A; lia) MI5). }
    intros c3 Hc3. cbv beta.
    replace (negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false by reflexivity. rewrite andb_false_r.
    apply bindA. apply retF. apply retF.
    replace (sys_failed (- e)) with true
      by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m6 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4
                                                         & u5 & u6 & F6 & ->) & MU6 & WM6 & MI6 & ER6 & ST6)) & Hc3').
    rewrite EUT in MU6, ER6.
    assert (ART6 : ART RT Σ m6).
    { apply (af_frame RT AF Σ m5 m6 (usp - 112) ART5); [ul| |exact WM6].
      intros a Ha. apply MU6. cbn [outside]. split; [intros Hr; apply Ha; left; ul|].
      split; [| exact I]. intros Hr. apply Ha. right; left. apply D_clx.client_static_intro. unfold TP_A in Hr. lia. }
    assert (AC6 : ACP Σ usp (fun x => TP_A + -164 <= x < TP_A + -164 + 4) m5 m6)
      by exact (ACP_munch2 Σ m5 m6 usp lo (usp + -112) (usp + -96) _ _ ART5 LOW LOI SH ltac:(ul) ltac:(lia) MU6).
    rewrite <- Esp in Hc3'.
    apply (POST s (inr (- - e)) m6 c3 (wz (-1)) (fun x => (T + 5 <= x < T + 11) \/ (TP_A + -164 <= x < TP_A + -164 + 4))
             u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6 GF eq_refl (ghost_keep_refl s)
             (ACP_trans Σ usp _ _ m m5 m6 AC5 AC6)).
    + intros x [H|H]; [left; lia | right; unfold D_defs.ERRNO_A, D_defs.TP_A; unfold TP_A in H; lia].
    + exact (wmono_trans _ _ _ _ WM5 WM6).
    + exact MI6.
    + exact ST6.
    + exact ART6.
    + symmetry. apply gzw_wz.
    + exact I.
    + apply (bytes_at_agree bsegs m5 m6 _ _ BN5). intros x Hx.
      change (Z.of_nat (length (gz_bytes (GZIO_NAME ++ [0])))) with 12 in Hx.
      apply MU6. cbn [outside]. split; [ul|]. split; [| exact I]. unfold TP_A, SEGTOP_A in *. lia.
    + exists (wz e). unfold D_defs.ERRNO_A, D_defs.TP_A. unfold TP_A in ER6. exact ER6.
    + exact (asta_true RT _ _ _ _ Hc3').
  - (* openat succeeded: the fd *)
    destruct Hv as [Hv | (Ea & OK & Free)]; [lia|].
    replace (0 <=? v) with true by (symmetry; apply Z.leb_le; lia).
    assert (Er' : r = wz v) by (rewrite Ev; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Er' in HA5p.
    apply bindA. apply updA. cbv beta.
    set (s' := open_ghost (bytes_of GZIO_NAME) OPEN_FL v s).
    eapply (retA v s' _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA5p).
    { intros ms <-. exact (openC_walkB_ok usp T v ra gp tp t1' t2' s0 s1 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3' t4' t5' t6' F' fc m5 lo g junk ST5 LOI ltac:(ul) ltac:(ul) ltac:(lia) FR5 SSP5
                             MI5). }
    intros c3 Hc3. cbv beta.
    replace (negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false by reflexivity. rewrite andb_false_r.
    apply bindA. apply retF. apply retF.
    replace (sys_failed v) with false
      by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6
                                                     & F6 & ->) & ST6) & Hc3').
    rewrite <- Esp in Hc3'.
    assert (GK : ghost_keep s s').
    { unfold s'. rewrite Ea. exact (ghost_keep_open _ _ s G OK Free). }
    apply (POST s' (inl v) m5 c3 (wz v) (fun x => T + 5 <= x < T + 11) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6
             (gfd_ok_keep s s' GK GF) eq_refl GK AC5).
    + intros x H. left. lia.
    + exact WM5.
    + exact MI5.
    + exact ST6.
    + exact ART5.
    + symmetry. apply gzw_wz.
    + lia.
    + exact BN5.
    + exists ve. exact ENO5.
    + exact (asta_true RT _ _ _ _ Hc3').
Qed.

End Inst.

End MkA.
