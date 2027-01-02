(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_vprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 621 of its 651 lines of code are new or changed and 386 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzC3A/ISnBr.v of this fuzz target, with its module paths changed. *)
(* ICPT_SN's snprintf contracts proved on gzio's ASan image.  GzA/IcptSnA's snprintf1_cspecA
   (gz_open's "%s") and snprintf3_cspecA (gz_error's "%s%s%s") from GzC3A/ISnS.isnp_s and ISnSSS.isnp_sss (GzFPA's
   world), across GzFPA.BridgeA, as a call_contract_A by WalkA.implMA_ret_evt.  The facts the GzFPA walk asks of the
   entry memory come from the runtime's state, in A/I_vprintf's pattern: every checked range (W1's buffers, the
   stack) is chkr through AF_SHW; the startup cells GzFPA's walks read (printf_common's and the interceptors' cells,
   the canary) are one hypothesis on ART, [sn_consts], to be discharged, as I_vprintf's AF_PF is.
   Section hypotheses besides those: the instance's env laws (own writes keep env and the frame), the owned blocks
   listed once each ([HND]), snprintf's entry and budget on the ASan link. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA Require Import BridgeA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require I_vprintfw I_vsnw2 FX_Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3A Require ISn ISnFmt ISnS ISnSSS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface R_m2s I_qck I_consts I_lkit I_lift F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA WalkA IcptSnA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_asan.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Module GPw := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.I_vprintfw.
Module GVs := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.I_vsnw2.
Module GFL := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.FX_Layout.

(* ------------------------------------------------------------------------- *)
(* Read-only bytes on the ASan image                                         *)
(* ------------------------------------------------------------------------- *)

(** GzInst/GzBridgesF's find_segment_spec (that file is plain-only) *)
Lemma find_segment_specA : forall segs addr n seg, find_segment segs addr n = Some seg ->
  In seg segs /\ Z.of_N (seg_base seg) <= addr /\ addr + n <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg).
Proof.
  induction segs as [|s0 segs IH]; intros addr n seg H; cbn [find_segment] in H; [discriminate|].
  destruct ((Z.of_N (seg_base s0) <=? addr) && (addr + n <=? Z.of_N (seg_base s0) + Z.of_N (seg_size s0))) eqn:E.
  - injection H as <-. apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1, E2.
    split; [left; reflexivity| split; assumption].
  - destruct (IH addr n seg H) as (Hin & H1 & H2). split; [right; exact Hin| split; assumption].
Qed.

(** The ASan image's read-only segments are [0x10000, 0xc3000) (rodata, then text). *)
Lemma ro_addr_rangeA : forall a, 0 <= a < 2 ^ 64 -> ro_addr asegs (wa a) = true -> 0x10000 <= a < 0xc5000.
Proof.
  intros a Ha H. unfold ro_addr in H. rewrite wa_unsigned in H by lia.
  destruct (find_segment asegs a 1) as [seg|] eqn:F; [| discriminate H].
  destruct (find_segment_specA _ _ _ _ F) as (Hin & H1 & H2).
  unfold asegs, Tgt_gzio_fuzzer_asan.M.loaded_segments, Tgt_gzio_fuzzer_asan_loaded_segments in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    first [ vm_compute in H; discriminate H
          | cbv [Tgt_gzio_fuzzer_asan_segment_000 Tgt_gzio_fuzzer_asan_segment_001 seg_base seg_size Z.of_N] in H1, H2;
            lia ].
Qed.

(** [ro_bytes] reads through [wa], so it holds at any address with the same remainder. *)
Lemma ro_bytes_modA : forall bs a a', a mod 2 ^ 64 = a' mod 2 ^ 64 -> ro_bytes asegs a bs -> ro_bytes asegs a' bs.
Proof.
  induction bs as [|b bs IH]; intros a a' E H; cbn in *; [exact I|].
  destruct H as [[H1 H2] H3].
  assert (W : wa a = wa a') by (apply bv_eq; unfold wa; rewrite !unsigned_lit_wrap; exact E).
  split; [split; [rewrite <- W; exact H1| rewrite <- W; exact H2]|].
  apply (IH (a + 1)); [| exact H3]. rewrite Zplus_mod, E, <- Zplus_mod. reflexivity.
Qed.

(** A C string in the ASan image's read-only bytes lies in [0x10000, 0xc3000), its NUL too. *)
Lemma ro_str_rangeA : forall P bs, ro_bytes asegs P (gz_bytes (bs ++ [0])) -> 0 <= P < 2 ^ 64 ->
  (zlen bs < 2 ^ 32 \/ P + zlen bs + 1 <= 2 ^ 64) ->
  0x10000 <= P /\ P + zlen bs + 1 <= 0xc5000.
Proof.
  intros P bs H HP HL. unfold zlen in *.
  assert (E0 : exists b0, nth_error (gz_bytes (bs ++ [0])) 0 = Some b0).
  { unfold gz_bytes. rewrite map_app. destruct bs as [|c bs']; cbn; eexists; reflexivity. }
  destruct E0 as (b0 & E0). destruct (ro_bytes_nth asegs _ _ _ _ H E0) as [_ R0].
  pose proof (ro_addr_rangeA (P + Z.of_nat 0) ltac:(lia) R0) as L0.
  assert (E1 : nth_error (gz_bytes (bs ++ [0])) (length bs) = Some (Z_to_bv 8 0)).
  { unfold gz_bytes. rewrite map_app, nth_error_app2 by (rewrite length_map; lia).
    rewrite length_map, Nat.sub_diag. reflexivity. }
  destruct (ro_bytes_nth asegs _ _ _ _ H E1) as [_ R1].
  apply ro_addr_rangeA in R1; [lia| lia].
Qed.

(** A format literal on the ASan image: at its address modulo 2^64, in read-only bytes, readable. *)
Lemma snp_fmtA : forall m Fm fmt, mem_inv asegs m -> ro_bytes asegs Fm (gz_bytes (fmt ++ [0])) -> zlen fmt < 2 ^ 32 ->
  bytes_at asegs m (Fm mod 2 ^ 64) (gz_bytes (fmt ++ [0])) /\ 0x10000 <= Fm mod 2 ^ 64
  /\ Fm mod 2 ^ 64 + zlen fmt + 1 <= 0xc5000 /\ wz Fm = Z_to_bv 64 (Fm mod 2 ^ 64).
Proof.
  intros m Fm fmt MI H HL.
  assert (HA : 0 <= Fm mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  apply (ro_bytes_modA _ Fm (Fm mod 2 ^ 64)) in H; [| rewrite Z.mod_mod by lia; reflexivity].
  destruct (ro_str_rangeA _ _ H HA (or_introl HL)) as [R0 R1].
  split; [| split; [exact R0| split; [exact R1|]]].
  - apply ro_bytes_at; [exact MI| lia| | exact H].
    unfold gz_bytes, zlen in *. rewrite length_map, length_app. cbn [length]. lia.
  - apply bv_eq. rewrite !unsigned_lit_wrap. rewrite Z.mod_mod by lia. reflexivity.
Qed.

(** The next 8-aligned address after [e] is at most any 8-aligned bound at or above [e]. *)
Lemma align_le : forall e X, e <= X -> X mod 8 = 0 -> e + (- e) mod 8 <= X.
Proof. intros e X H HX. lia. Qed.

(** The first bytes of a block's single cell, as an array. *)
Lemma cb_u8arr_head : forall m A k bs rest, rw_cells asegs m A [CB k (bs ++ rest)] -> u8arr asegs m A bs.
Proof.
  intros m A k bs rest [[W B] (WA0 & WA1 & WR)]. cbn [cells_bytes cbytes app] in B.
  cbn [cells_wf cell_wf] in W. destruct W as [W _].
  rewrite app_nil_r in B. apply (proj1 (bytes_at_app _ _ _ _ _)) in B. destruct B as [B _].
  rewrite length_app in W. cbn [cells_size csize] in WA1, WR.
  split; [exact B|]. split; [lia|]. split; [lia|]. intros i Hi. apply WR. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The runtime's facts                                                        *)
(* ------------------------------------------------------------------------- *)

(** GzFPA's startup cells at gzio's ASan addresses: what the snprintf interceptor, printf_common and REAL
    vsnprintf's walks read of constant memory (it is discharged from the runtime's start-up state). *)
Definition sn_consts (m : mem) : Prop :=
  GPw.pfcells m /\ GVs.vsncells m /\ GAc.ictx m /\ GAc.rod_chk m /\ GKit.rod_chk_fp m /\ GKit.frx_cell m
  /\ exists canary, GFL.ssp_cells m canary.

Section Br.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** A/I_lift's: a range in a runtime class has its first and last shadow words readable. *)
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
(** The live chunks lie outside the shadow (the allocator's space is above it). *)
Hypothesis AF_LSH : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  p + n <= GAc.SHADOW_LO \/ GAc.SHADOW_HI <= p.
Hypothesis AF_SN : forall Σ m, ART RT Σ m -> sn_consts m.

Lemma rng_class_sub' : forall Σ p n p' n', rng_class RT Σ p n -> p <= p' -> p' + n' <= p + n -> rng_class RT Σ p' n'.
Proof.
  intros Σ p n p' n' H H1 H2. unfold rng_class in *.
  destruct H as [(q & k & IN & A1 & A2) | [(f & k & IN & A1 & A2) | [(A1 & A2) | (A1 & A2)]]].
  - left. exists q, k. split; [exact IN| lia].
  - right; left. exists f, k. split; [exact IN| lia].
  - right; right; left. lia.
  - right; right; right. lia.
Qed.

(** GzFPA's checkable range, from the runtime's state (A/I_vprintf's chkr_of, then BridgeA) *)
Lemma gchkr_of : forall Σ m p n, ART RT Σ m -> 0 < n <= 2^40 -> acc asegs m p n -> rng_class RT Σ p n -> GAc.chkr m p n.
Proof using AF_SHW.
  intros Σ m p n ART0 Hn AC RC. apply chkr_to. split; [exact AC|]. split.
  - intros i Hi. destruct (AF_SHW Σ m (p + i) 1 ART0 ltac:(lia) (rng_class_sub' Σ p n (p + i) 1 RC ltac:(lia) ltac:(lia)))
      as (QW & _).
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & _). exists w1. exact W1.
  - destruct (AF_SHW Σ m p n ART0 ltac:(lia) RC) as (_ & RIM). split; [exact RIM| lia].
Qed.

(** a range in a runtime class lies in the user address space *)
Lemma rng_class_range : forall Σ m s n, ART RT Σ m -> 0 < n -> rng_class RT Σ s n -> 0 < s /\ s + n <= USTACK_TOP - 10.
Proof using AF.
  intros Σ m s n ART0 Hn RC. pose proof (af_sp0_range RT AF Σ m ART0) as R0.
  destruct RC as [(p & k & IN & A1 & A2) | [(f & k & IN & A1 & A2) | [(A1 & A2) | (A1 & A2)]]].
  - destruct (af_live_range RT AF Σ m p k ART0 IN) as (P0 & P1 & _). unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
  - destruct (af_frames_range RT AF Σ m f k ART0 IN) as (F0 & F1 & _).
    assert (0 <= fs_size k) by (unfold fs_size; rewrite Z.shiftl_mul_pow2 by lia; lia).
    unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
  - unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
  - unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
Qed.

Context {St ptr DS IS Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cl_live : Cl -> list (Z * Z).
Variable cl_frames : Cl -> list (Z * nat).
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
(** The instance's env laws (an own write keeps env and the caller's memory), and its owned blocks each listed once. *)
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis HND : forall c s m O sp tp lo, env c s m O sp tp lo -> List.NoDup (map (fun pn => (addr (fst pn), snd pn)) O).
(** projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA's AL8 at this env: the owned blocks are 8-aligned. *)
Hypothesis HAL8 : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
(** snprintf on the ASan link: the interceptor's trampoline, and a budget for its frames, REAL vsnprintf's and 64
    bytes below them (the runtime's checkable stack starts 64 bytes above its window). *)
Hypothesis Hpc : cpc_of CSnprintf = 0x471c4.
Hypothesis Hstk : ISn.ISN_DEPTH + 64 <= cstack_of CSnprintf.

Local Notation env_A := (GzContractsA.env_A addr env cl_live cl_frames RT).

(** an owned block is a live chunk *)
Lemma owned_live : forall Σ c s m O sp tp lo p k, env_A Σ c s m O sp tp lo -> In (p, k) O -> In (addr p, k) (rt_live RT Σ).
Proof.
  intros Σ c s m O sp tp lo p k (_ & _ & HL & _) Hin. rewrite Forall_forall in HL. exact (HL (p, k) Hin).
Qed.

(** another owned block misses the block [(q, n)] *)
Lemma owned_apart : forall Σ c s m O1 q n O2 sp tp lo p k,
  env_A Σ c s m (O1 ++ (q, n) :: O2) sp tp lo -> ART RT Σ m -> In (p, k) (O1 ++ O2) ->
  addr q + n <= addr p \/ addr p + k <= addr q.
Proof using AF HND.
  intros Σ c s m O1 q n O2 sp tp lo p k HE ART0 Hin.
  pose proof HE as (Henv & _). pose proof (HND _ _ _ _ _ _ _ Henv) as ND.
  rewrite map_app in ND. cbn [map fst snd] in ND. apply NoDup_remove_2 in ND.
  assert (Hne : (addr p, k) <> (addr q, n)).
  { intros E. apply ND. rewrite <- E. rewrite <- map_app. apply (in_map (fun pn => (addr (fst pn), snd pn))) in Hin.
    exact Hin. }
  assert (Qin : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  assert (Pin : In (p, k) (O1 ++ (q, n) :: O2)).
  { apply in_app_or in Hin. apply in_or_app. destruct Hin as [H|H]; [left; exact H| right; right; exact H]. }
  pose proof (owned_live _ _ _ _ _ _ _ _ _ _ HE Qin) as QL. pose proof (owned_live _ _ _ _ _ _ _ _ _ _ HE Pin) as PL.
  destruct (in_split _ _ QL) as (L1 & L2 & EL).
  assert (PL' : In (addr p, k) (L1 ++ L2)).
  { rewrite EL in PL. apply in_app_or in PL. apply in_or_app. destruct PL as [H|[H|H]]; [left; exact H| congruence| right; exact H]. }
  exact (af_live_disj RT AF Σ m (addr q) n (addr p) k L1 L2 ART0 EL PL').
Qed.

(** A string where [str_homeA] puts it, with the destination block [(q, n)] owned: positive, below lo (to its next
    8-aligned address) or at or above sp, and apart from the destination block. *)
Lemma str_placeA : forall Σ c s m O1 q n O2 sp tp lo P bs,
  env_A Σ c s m (O1 ++ (q, n) :: O2) sp tp lo -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo <= bv_unsigned sp ->
  str_homeA addr sp (O1 ++ O2) P bs -> bytes_at asegs m P (gz_bytes (bs ++ [0])) ->
  0 < P
  /\ (P + zlen bs + 1 + (- (P + zlen bs + 1)) mod 8 <= lo \/ bv_unsigned sp <= P)
  /\ (P + zlen bs + 1 + (- (P + zlen bs + 1)) mod 8 <= addr q \/ addr q + n <= P).
Proof using AF HND HAL8.
  intros Σ c s m O1 q n O2 sp tp lo P bs HE ART0 LOW LSP H HB.
  pose proof (bytes_at_bound _ _ _ _ HB) as BB. unfold gz_bytes in BB. rewrite length_map, length_app in BB.
  cbn [length] in BB.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof HE as (Henv & _).
  assert (Qin : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  pose proof (owned_live _ _ _ _ _ _ _ _ _ _ HE Qin) as QL.
  destruct (af_live_range RT AF Σ m _ _ ART0 QL) as (Q0 & Q1 & Q2).
  pose proof (HAL8 _ _ _ _ _ _ _ Henv) as AL. rewrite Forall_forall in AL.
  pose proof (AL (addr q, addr q + n) (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Qin)) as QA.
  cbn [fst] in QA. unfold zlen in *. unfold SEGTOP_A, STACK_WIN in *.
  destruct H as [(p & k & Hin & Ep & Hk) | [Hro | Hsp]].
  - (* in an owned block *)
    assert (Pin : In (p, k) (O1 ++ (q, n) :: O2)).
    { apply in_app_or in Hin. apply in_or_app. destruct Hin as [H|H]; [left; exact H| right; right; exact H]. }
    pose proof (owned_live _ _ _ _ _ _ _ _ _ _ HE Pin) as PL.
    destruct (af_live_range RT AF Σ m _ _ ART0 PL) as (P0 & P1 & _).
    destruct (af_live_slack RT AF Σ m _ _ ART0 PL) as (sl & _ & SLM & SLE).
    pose proof (owned_apart Σ c s m O1 q n O2 sp tp lo p k HE ART0 Hin) as AP.
    unfold STACK_WIN in *. subst P. unfold zlen in Hk.
    assert (EA : (addr p + k + (- (addr p + k)) mod 8) mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (E1 : addr p + Z.of_nat (length bs) + 1 + (- (addr p + Z.of_nat (length bs) + 1)) mod 8
                 <= addr p + k + (- (addr p + k)) mod 8) by (apply align_le; [lia | exact EA]).
    split; [lia|]. split; [left; lia|].
    destruct AP as [AP|AP]; [right; lia| left]. apply align_le; [lia | exact QA].
  - (* in read-only bytes *)
    destruct (ro_str_rangeA P bs Hro ltac:(lia) ltac:(right; unfold zlen; lia)) as [R0 R1]. unfold zlen in R1.
    assert (E1 : P + Z.of_nat (length bs) + 1 + (- (P + Z.of_nat (length bs) + 1)) mod 8 <= 0xc5000)
      by (apply align_le; [lia | reflexivity]).
    split; [lia|]. split; [left; lia|]. destruct Q2 as [Q2|Q2]; [right; lia| left; lia].
  - (* in the caller's frame *)
    split; [lia|]. split; [right; exact Hsp|]. right. lia.
Qed.

(** [str_placeA]'s facts for a string in a fake frame of the client (snprintf1_cspecAF): the frame lies below
    rt_sp0 - STACK_WIN <= lo and apart from every live chunk (af_frames_range), and its last 8 bytes cover the pad
    to the string's next 8-aligned address. *)
Lemma str_placeAF : forall Σ c s m O1 q n O2 sp tp lo P (bs : list Z) fP kP,
  env_A Σ c s m (O1 ++ (q, n) :: O2) sp tp lo -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + zlen bs + 1 <= fP + fs_size kP - 8 ->
  0 < P
  /\ (P + zlen bs + 1 + (- (P + zlen bs + 1)) mod 8 <= lo \/ bv_unsigned sp <= P)
  /\ (P + zlen bs + 1 + (- (P + zlen bs + 1)) mod 8 <= addr q \/ addr q + n <= P).
Proof using AF.
  intros Σ c s m O1 q n O2 sp tp lo P bs fP kP HE ART0 LOW Hin H1 H2.
  pose proof HE as (_ & _ & _ & _ & HCL2 & _).
  assert (Qin : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  pose proof (owned_live _ _ _ _ _ _ _ _ _ _ HE Qin) as QL.
  destruct (af_frames_range RT AF Σ m fP kP ART0 (HCL2 _ Hin)) as (F0 & F1 & _ & FD).
  assert (Hk : 0 <= (- (P + zlen bs + 1)) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  split; [lia|]. split; [left; lia|].
  destruct (FD _ _ QL) as [D|D]; [left | right]; lia.
Qed.

(** [sarg_ofA] for a string in a fake frame of the client *)
Lemma sarg_ofAF : forall Σ c s m O1 q n O2 sp tp lo P bs fP kP,
  env_A Σ c s m (O1 ++ (q, n) :: O2) sp tp lo -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo <= bv_unsigned sp ->
  cstr asegs m P bs -> In (fP, kP) (cl_frames c) -> fP <= P -> P + zlen bs + 1 <= fP + fs_size kP - 8 ->
  str_slackA m P bs ->
  (0 < zlen bs + 1 -> acc asegs m P (zlen bs + 1) /\ rng_class RT Σ P (zlen bs + 1)) -> zlen bs + 1 <= 2 ^ 40 ->
  exists slack, ISnS.sarg m (lo + 64) (bv_unsigned sp) P bs slack
    /\ (P + zlen bs + 1 + GPr.zlength slack <= addr q \/ addr q + n <= P).
Proof using AF AF_SHW.
  intros Σ c s m O1 q n O2 sp tp lo P bs fP kP HE ART0 LOW LSP [HB HF] Hin H1 H2 (sl & HS & HK) BS B40.
  destruct (str_placeAF Σ c s m O1 q n O2 sp tp lo P bs fP kP HE ART0 LOW Hin H1 H2) as (HP & HW & HD).
  destruct (BS ltac:(unfold zlen; lia)) as (AC & RC).
  destruct (rng_class_range Σ m P (zlen bs + 1) ART0 ltac:(unfold zlen; lia) RC) as (_ & RH).
  pose proof (bytes_at_bound _ _ _ _ HB) as BB. unfold gz_bytes in BB. rewrite length_map, length_app in BB.
  cbn [length] in BB. unfold zlen, USTACK_TOP in *.
  assert (Hk : 0 <= (- (P + Z.of_nat (length bs) + 1)) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (LF : length (firstn (Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) sl)
               = Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) by (rewrite length_firstn; lia).
  exists (firstn (Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) sl).
  unfold ISnS.sarg, GPr.zlength. rewrite LF. split; [| lia].
  split.
  { lazymatch goal with |- context [?f bs ++ Z_to_bv 8 0 :: _] => change (f bs) with (map (Z_to_bv 8) bs) end.
    replace (map (Z_to_bv 8) bs ++ Z_to_bv 8 0 :: firstn (Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) sl)
      with (gz_bytes (bs ++ [0]) ++ firstn (Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) sl)
      by (unfold gz_bytes; rewrite map_app, <- app_assoc; reflexivity).
    apply (proj2 (bytes_at_app _ _ _ _ _)). split; [exact HB|].
    rewrite <- (firstn_skipn (Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) sl) in HS.
    apply (proj1 (bytes_at_app _ _ _ _ _)) in HS.
    replace (P + Z.of_nat (length (gz_bytes (bs ++ [0])))) with (P + Z.of_nat (length bs) + 1)
      by (unfold gz_bytes; rewrite length_map, length_app; cbn [length]; lia).
    exact (proj1 HS). }
  split; [exact HF|]. split; [lia|]. split; [exact HP|]. split; [lia|]. split; [lia|].
  apply (gchkr_of Σ m P _ ART0); [lia | exact AC | exact RC].
Qed.

(** printf_core's "%s" argument (ISnS.sarg) for a string where [str_homeA] puts it, readable to its next 8-aligned
    address and checkable, apart from the destination block *)
Lemma sarg_ofA : forall Σ c s m O1 q n O2 sp tp lo P bs,
  env_A Σ c s m (O1 ++ (q, n) :: O2) sp tp lo -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo <= bv_unsigned sp ->
  cstr asegs m P bs -> str_homeA addr sp (O1 ++ O2) P bs -> str_slackA m P bs ->
  (0 < zlen bs + 1 -> acc asegs m P (zlen bs + 1) /\ rng_class RT Σ P (zlen bs + 1)) -> zlen bs + 1 <= 2 ^ 40 ->
  exists slack, ISnS.sarg m (lo + 64) (bv_unsigned sp) P bs slack
    /\ (P + zlen bs + 1 + GPr.zlength slack <= addr q \/ addr q + n <= P).
Proof using AF AF_SHW HND HAL8.
  intros Σ c s m O1 q n O2 sp tp lo P bs HE ART0 LOW LSP [HB HF] HH (sl & HS & HK) BS B40.
  destruct (str_placeA Σ c s m O1 q n O2 sp tp lo P bs HE ART0 LOW LSP HH HB) as (HP & HW & HD).
  destruct (BS ltac:(unfold zlen; lia)) as (AC & RC).
  destruct (rng_class_range Σ m P (zlen bs + 1) ART0 ltac:(unfold zlen; lia) RC) as (_ & RH).
  pose proof (bytes_at_bound _ _ _ _ HB) as BB. unfold gz_bytes in BB. rewrite length_map, length_app in BB.
  cbn [length] in BB. unfold zlen, USTACK_TOP in *.
  assert (Hk : 0 <= (- (P + Z.of_nat (length bs) + 1)) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (LF : length (firstn (Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) sl)
               = Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) by (rewrite length_firstn; lia).
  exists (firstn (Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) sl).
  unfold ISnS.sarg, GPr.zlength. rewrite LF. split; [| lia].
  split.
  { lazymatch goal with |- context [?f bs ++ Z_to_bv 8 0 :: _] => change (f bs) with (map (Z_to_bv 8) bs) end.
    replace (map (Z_to_bv 8) bs ++ Z_to_bv 8 0 :: firstn (Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) sl)
      with (gz_bytes (bs ++ [0]) ++ firstn (Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) sl)
      by (unfold gz_bytes; rewrite map_app, <- app_assoc; reflexivity).
    apply (proj2 (bytes_at_app _ _ _ _ _)). split; [exact HB|].
    rewrite <- (firstn_skipn (Z.to_nat ((- (P + Z.of_nat (length bs) + 1)) mod 8)) sl) in HS.
    apply (proj1 (bytes_at_app _ _ _ _ _)) in HS.
    replace (P + Z.of_nat (length (gz_bytes (bs ++ [0])))) with (P + Z.of_nat (length bs) + 1)
      by (unfold gz_bytes; rewrite length_map, length_app; cbn [length]; lia).
    exact (proj1 HS). }
  split; [exact HF|]. split; [lia|]. split; [exact HP|]. split; [lia|]. split; [lia|].
  apply (gchkr_of Σ m P _ ART0); [lia | exact AC | exact RC].
Qed.

(** the free stack above [lo + 64] is checkable (the runtime's stack class starts 64 bytes above its window) *)
Lemma stk_gchkr : forall Σ m lo usp, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> usp + 16 <= USTACK_TOP ->
  usp <= rt_ceil RT Σ -> forall p n, lo + 64 <= p -> p + n <= usp -> GAc.chkr m p n.
Proof using AF AF_SHW.
  intros Σ m lo usp ART0 LOW SPT CEIL p n H1 H2. pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct (Z_lt_le_dec 0 n) as [NP|NN].
  - apply (gchkr_of Σ m p n ART0).
    + unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *. lia.
    + apply (af_acc_stack RT AF Σ m p n ART0); unfold STACK_WIN, USTACK_TOP in *; lia.
    + right; right; left. unfold STACK_WIN, USTACK_TOP in *. lia.
  - unfold GAc.chkr. split; [intros i Hi; lia| split; [intros i Hi; lia|]]. split; [| lia].
    unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.I_consts.region_in_mem,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.R_m2s.kLowMemEnd,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.R_m2s.kHighShadowEnd,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.R_m2s.kHighMemEnd.
    right. unfold STACK_WIN, USTACK_TOP in *. lia.
Qed.

(** gz_open's snprintf(q, n, "%s", P1) on the ASan image: ICPT_SN's first contract *)
Theorem snprintf1_okA : snprintf1_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Proof using AF AF_SHW AF_LSH AF_SN Hlaws HND HAL8 Hpc Hstk.
  unfold snprintf1_cspecA, GzContractsA.call_contract_A.
  intros O1 O2 q n Fm P1 bs1 HL HN Hn31.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    PMc cf HE (-> & -> & Hq0 & Hq1 & HFm & -> & HC & HH & HS & ->) HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  rewrite Hpc in HA.
  assert (Hn1 : 1 <= n) by (unfold zlen in HN; lia).
  pose proof (Forall_inv HBS) as BQ. pose proof (Forall_inv (Forall_inv_tail HBS)) as BF.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail HBS))) as BP. cbv beta iota in BQ, BF, BP.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  pose proof HE as (Henv & HTP & HLV & HCL1 & HCL2).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  assert (Qin : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  pose proof (owned_live _ _ _ _ _ _ _ _ _ _ HE Qin) as QL.
  destruct (af_acc_live RT AF Σ m _ _ ART0 QL) as (QW & QA).
  destruct (af_live_range RT AF Σ m _ _ ART0 QL) as (Q0 & Q1 & Q2).
  pose proof (AF_LSH Σ m _ _ ART0 QL) as QSH.
  destruct (wr_at_rw_CB m (addr q) n QW ltac:(lia)) as (junk & DST).
  destruct (snp_fmtA m Fm fmt_sA MI HFm ltac:(unfold zlen; cbn; lia)) as (FB & FA0 & FA1 & _).
  destruct (BF ltac:(unfold zlen; cbn; lia)) as (FAC & FRC).
  destruct (rng_class_range Σ m Fm (zlen fmt_sA + 1) ART0 ltac:(unfold zlen; cbn; lia) FRC) as (Fm0 & FmH).
  assert (FmR : 0 <= Fm < 2 ^ 64) by (unfold USTACK_TOP, zlen, fmt_sA in FmH; cbn [length Z.of_nat] in FmH; lia).
  rewrite (Z.mod_small Fm) in FB, FA0, FA1 by exact FmR.
  destruct (AF_SN Σ m ART0) as (PFC & VSN & IC & ROD & RODF & FRX & canary & SSP).
  destruct (sarg_ofA Σ c s m O1 q n O2 sp tp lo P1 bs1 HE ART0 LOW ltac:(unfold RT_STACK in LOR; lia) HC HH HS BP
              ltac:(unfold zlen in *; lia)) as (slack & SA & SD).
  assert (LO64 : lo + 64 <= usp - ISn.ISN_DEPTH) by lia.
  assert (LO64' : lo + 64 + 8160 <= usp) by (unfold ISn.ISN_DEPTH in LO64; lia).
  destruct (stk_split asegs m lo (lo + 64) usp ST ltac:(lia)) as (STa & STb).
  pose proof (stk_gchkr Σ m lo usp ART0 LOW SPT CEIL) as STKC.
  eapply (implMA_ret_evt RT AF) with (Σ := Σ) (PMc := PMc) (mo0 := cfg_model cf).
  - exact MST.
  - apply asta_pin. exact HA.
  - shelve.
  - intros c' HA'. exists Σ. destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c' HA') as [HA2 _].
    split; [exact (asta_true RT Σ PMc _ c' HA2)|]. split; [reflexivity|]. split; [lia|]. split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]].
  Unshelve.
  intros ms <-. unfold entry_st. rewrite ESP.
  eapply evt_to.
  { apply (ISnS.isnp_s GRp.rip_proof ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (GFc.mkFc fc FRM)
             m usp (addr q) n Fm (Z.to_nat n) junk (lo + 64) canary P1 bs1 slack);
      first [ (apply rw_cells_to; exact DST) | exact FB | exact SA | exact STb | exact SSP | exact MI | exact FRM | exact I
            | exact IC
            | exact ROD | exact RODF | exact FRX | exact PFC | exact VSN
            | (apply (gchkr_of Σ m Fm 3 ART0); [lia | exact FAC | exact FRC])
            | (apply (gchkr_of Σ m (addr q) n ART0); [lia | apply BQ; lia | apply BQ; lia])
            | (intros p n' H1 H2; apply STKC; lia)
            | (unfold GPr.zlength, zlen in *; rewrite Z2Nat.id by lia; destruct SD; [left | right]; lia)
            | (unfold ISnFmt.dst_apart; rewrite Z2Nat.id by lia; unfold GAc.SHADOW_LO, GAc.SHADOW_HI in QSH;
               unfold GFL.GLOBALS_TOP, GAc.SHADOW_LO, GAc.SHADOW_HI, STACK_WIN, SEGTOP_A in *;
               split; [left; lia| split; [destruct Q2; [left| right]; lia | destruct QSH; [left | right]; lia]])
            | (unfold GFL.STATIC_SPLIT; unfold zlen in FA1; cbn in FA1; lia)
            | (unfold GFL.GLOBALS_TOP, STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia)
            | (unfold ISn.ISN_DEPTH in *; lia)
            | (unfold GPr.zlength, zlen in *; rewrite ?Z2Nat.id by lia; lia)
            | (unfold USTACK_TOP in *; lia)
            | (unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.R_m2s.kHighShadowEnd, STACK_WIN, USTACK_TOP in *; lia)
            | lia ]. }
  intros ms' P. unfold ISn.isn_c_post, IVsn.ivsn_c_post in P.
  destruct P as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m' & -> & MU & WM & MI'
                 & FRM' & _ & ST' & _ & DST').
  rewrite Z2Nat.id in MU by lia.
  (* GzFPA's munch / wmono / mem_inv / stk are root-convertible; restate them at root types *)
  assert (MUr : munch [(lo + 64, usp); (addr q, addr q + n)] m m') by exact MU. clear MU. rename MUr into MU.
  assert (WMr : wmono asegs m m') by exact WM. clear WM. rename WMr into WM.
  assert (MIr : mem_inv asegs m') by exact MI'. clear MI'. rename MIr into MI'.
  assert (STr : stk asegs m' (lo + 64) usp) by exact ST'. clear ST'. rename STr into ST'.
  assert (QIV : In (addr q, addr q + n) (fp_of addr (O1 ++ (q, n) :: O2)))
    by exact (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Qin).
  assert (MUo : munch ((lo, usp) :: fp_of addr (O1 ++ (q, n) :: O2)) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [H1 H2]. cbn [outside].
    pose proof (outside_mem _ _ _ _ QIV H2) as H3. split; [lia| split; [lia | exact I]]. }
  destruct (Lown c s m m' _ sp tp lo Henv MUo WM MI') as [Henv' Hfr'].
  rewrite ESP in Henv', Hfr'.
  split.
  -- unfold gz_post.
    exists u0, u1, u2, (Z_to_bv 64 (zlen bs1)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft, (GFc.fcv fc'), m'.
    split; [rewrite <- ESP; reflexivity|]. split; [exact (GFc.fc_ok fc')|].
    split; [split; [exact Henv'|]; split; [exact HTP|]; split; [exact HLV|]; split; [exact HCL1| exact HCL2]|].
    split; [exact Hfr'|].
    split.
    + apply (munch_keeps asegs [(lo + 64, usp); (addr q, addr q + n)] (fp_of addr (O1 ++ O2)) m m' MU WM).
      intros x Hx. destruct (not_outside_in _ _ Hx) as (l & h & Hlh & Hx').
      apply in_map_iff in Hlh. destruct Hlh as ((p & k) & E & Hpk). cbn [fst snd] in E. injection E as <- <-.
      pose proof (owned_apart Σ c s m O1 q n O2 sp tp lo p k HE ART0 Hpk) as AP.
      assert (Pin : In (p, k) (O1 ++ (q, n) :: O2)).
      { apply in_app_or in Hpk. apply in_or_app. destruct Hpk as [H|H]; [left; exact H| right; right; exact H]. }
      pose proof (Lssep _ _ _ _ _ _ _ Henv) as SS. rewrite Forall_forall in SS.
      pose proof (SS (addr p, addr p + k) (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Pin)) as SSp.
      cbn [fst snd] in SSp. cbn [outside]. split; [lia| split; [lia | exact I]].
    + split; [reflexivity|].
      apply rw_cells_to in DST'. cbn [map c_to] in DST'.
      lazymatch type of DST' with context [CB _ (?f bs1 ++ Z_to_bv 8 0 :: ?r)] =>
        assert (EB : gz_bytes (bs1 ++ [0]) ++ r = f bs1 ++ Z_to_bv 8 0 :: r)
          by (unfold gz_bytes; rewrite map_app, <- app_assoc; reflexivity);
        rewrite <- EB in DST' end.
      exact (cb_u8arr_head _ _ _ _ _ DST').
  -- unfold rt_after_f. cbn [ms_mem]. split; [| split; [exact MI'|]].
    + destruct (icpt_after RT AF Σ m m' usp lo [(lo + 64, usp); (addr q, addr q + n)] (addr q) n ART0 LOW
                  ltac:(unfold RT_STACK in LOR; lia) ltac:(lia) MU WM) as [ART' _].
      * intros x (l & h & Hin & Hx). cbn in Hin. destruct Hin as [E|[E|[]]]; injection E as <- <-; [right | left]; lia.
      * intros i Hi. right; right; left. exists (addr q), n. split; [exact QL| lia].
      * exact ART'.
    + apply (stk_merge asegs m' lo (lo + 64) usp); [| exact ST' | lia].
      apply (stk_transport_disjoint asegs _ _ _ _ _ STa MU WM). cbn [disjoint_from]. unfold STACK_WIN in *. lia.
Qed.

Theorem snprintf1_okAF : snprintf1_cspecAF addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Proof using AF AF_SHW AF_LSH AF_SN Hlaws HND HAL8 Hpc Hstk.
  unfold snprintf1_cspecAF, GzContractsA.call_contract_A.
  intros O1 O2 q n Fm P1 fP kP bs1 HL HN Hn31.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    PMc cf HE (-> & -> & Hq0 & Hq1 & HFm & -> & HC & HFin & HF1 & HF2 & HS & ->) HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  rewrite Hpc in HA.
  assert (Hn1 : 1 <= n) by (unfold zlen in HN; lia).
  pose proof (Forall_inv HBS) as BQ. pose proof (Forall_inv (Forall_inv_tail HBS)) as BF.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail HBS))) as BP. cbv beta iota in BQ, BF, BP.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  pose proof HE as (Henv & HTP & HLV & HCL1 & HCL2).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  assert (Qin : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  pose proof (owned_live _ _ _ _ _ _ _ _ _ _ HE Qin) as QL.
  destruct (af_acc_live RT AF Σ m _ _ ART0 QL) as (QW & QA).
  destruct (af_live_range RT AF Σ m _ _ ART0 QL) as (Q0 & Q1 & Q2).
  pose proof (AF_LSH Σ m _ _ ART0 QL) as QSH.
  destruct (wr_at_rw_CB m (addr q) n QW ltac:(lia)) as (junk & DST).
  destruct (snp_fmtA m Fm fmt_sA MI HFm ltac:(unfold zlen; cbn; lia)) as (FB & FA0 & FA1 & _).
  destruct (BF ltac:(unfold zlen; cbn; lia)) as (FAC & FRC).
  destruct (rng_class_range Σ m Fm (zlen fmt_sA + 1) ART0 ltac:(unfold zlen; cbn; lia) FRC) as (Fm0 & FmH).
  assert (FmR : 0 <= Fm < 2 ^ 64) by (unfold USTACK_TOP, zlen, fmt_sA in FmH; cbn [length Z.of_nat] in FmH; lia).
  rewrite (Z.mod_small Fm) in FB, FA0, FA1 by exact FmR.
  destruct (AF_SN Σ m ART0) as (PFC & VSN & IC & ROD & RODF & FRX & canary & SSP).
  destruct (sarg_ofAF Σ c s m O1 q n O2 sp tp lo P1 bs1 fP kP HE ART0 LOW ltac:(unfold RT_STACK in LOR; lia) HC HFin
              HF1 HF2 HS BP
              ltac:(unfold zlen in *; lia)) as (slack & SA & SD).
  assert (LO64 : lo + 64 <= usp - ISn.ISN_DEPTH) by lia.
  assert (LO64' : lo + 64 + 8160 <= usp) by (unfold ISn.ISN_DEPTH in LO64; lia).
  destruct (stk_split asegs m lo (lo + 64) usp ST ltac:(lia)) as (STa & STb).
  pose proof (stk_gchkr Σ m lo usp ART0 LOW SPT CEIL) as STKC.
  eapply (implMA_ret_evt RT AF) with (Σ := Σ) (PMc := PMc) (mo0 := cfg_model cf).
  - exact MST.
  - apply asta_pin. exact HA.
  - shelve.
  - intros c' HA'. exists Σ. destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c' HA') as [HA2 _].
    split; [exact (asta_true RT Σ PMc _ c' HA2)|]. split; [reflexivity|]. split; [lia|]. split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]].
  Unshelve.
  intros ms <-. unfold entry_st. rewrite ESP.
  eapply evt_to.
  { apply (ISnS.isnp_s GRp.rip_proof ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (GFc.mkFc fc FRM)
             m usp (addr q) n Fm (Z.to_nat n) junk (lo + 64) canary P1 bs1 slack);
      first [ (apply rw_cells_to; exact DST) | exact FB | exact SA | exact STb | exact SSP | exact MI | exact FRM | exact I
            | exact IC
            | exact ROD | exact RODF | exact FRX | exact PFC | exact VSN
            | (apply (gchkr_of Σ m Fm 3 ART0); [lia | exact FAC | exact FRC])
            | (apply (gchkr_of Σ m (addr q) n ART0); [lia | apply BQ; lia | apply BQ; lia])
            | (intros p n' H1 H2; apply STKC; lia)
            | (unfold GPr.zlength, zlen in *; rewrite Z2Nat.id by lia; destruct SD; [left | right]; lia)
            | (unfold ISnFmt.dst_apart; rewrite Z2Nat.id by lia; unfold GAc.SHADOW_LO, GAc.SHADOW_HI in QSH;
               unfold GFL.GLOBALS_TOP, GAc.SHADOW_LO, GAc.SHADOW_HI, STACK_WIN, SEGTOP_A in *;
               split; [left; lia| split; [destruct Q2; [left| right]; lia | destruct QSH; [left | right]; lia]])
            | (unfold GFL.STATIC_SPLIT; unfold zlen in FA1; cbn in FA1; lia)
            | (unfold GFL.GLOBALS_TOP, STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia)
            | (unfold ISn.ISN_DEPTH in *; lia)
            | (unfold GPr.zlength, zlen in *; rewrite ?Z2Nat.id by lia; lia)
            | (unfold USTACK_TOP in *; lia)
            | (unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.R_m2s.kHighShadowEnd, STACK_WIN, USTACK_TOP in *; lia)
            | lia ]. }
  intros ms' P. unfold ISn.isn_c_post, IVsn.ivsn_c_post in P.
  destruct P as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m' & -> & MU & WM & MI'
                 & FRM' & _ & ST' & _ & DST').
  rewrite Z2Nat.id in MU by lia.
  (* GzFPA's munch / wmono / mem_inv / stk are root-convertible; restate them at root types *)
  assert (MUr : munch [(lo + 64, usp); (addr q, addr q + n)] m m') by exact MU. clear MU. rename MUr into MU.
  assert (WMr : wmono asegs m m') by exact WM. clear WM. rename WMr into WM.
  assert (MIr : mem_inv asegs m') by exact MI'. clear MI'. rename MIr into MI'.
  assert (STr : stk asegs m' (lo + 64) usp) by exact ST'. clear ST'. rename STr into ST'.
  assert (QIV : In (addr q, addr q + n) (fp_of addr (O1 ++ (q, n) :: O2)))
    by exact (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Qin).
  assert (MUo : munch ((lo, usp) :: fp_of addr (O1 ++ (q, n) :: O2)) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [H1 H2]. cbn [outside].
    pose proof (outside_mem _ _ _ _ QIV H2) as H3. split; [lia| split; [lia | exact I]]. }
  destruct (Lown c s m m' _ sp tp lo Henv MUo WM MI') as [Henv' Hfr'].
  rewrite ESP in Henv', Hfr'.
  split.
  -- unfold gz_post.
    exists u0, u1, u2, (Z_to_bv 64 (zlen bs1)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft, (GFc.fcv fc'), m'.
    split; [rewrite <- ESP; reflexivity|]. split; [exact (GFc.fc_ok fc')|].
    split; [split; [exact Henv'|]; split; [exact HTP|]; split; [exact HLV|]; split; [exact HCL1| exact HCL2]|].
    split; [exact Hfr'|].
    split.
    + apply (munch_keeps asegs [(lo + 64, usp); (addr q, addr q + n)] (fp_of addr (O1 ++ O2)) m m' MU WM).
      intros x Hx. destruct (not_outside_in _ _ Hx) as (l & h & Hlh & Hx').
      apply in_map_iff in Hlh. destruct Hlh as ((p & k) & E & Hpk). cbn [fst snd] in E. injection E as <- <-.
      pose proof (owned_apart Σ c s m O1 q n O2 sp tp lo p k HE ART0 Hpk) as AP.
      assert (Pin : In (p, k) (O1 ++ (q, n) :: O2)).
      { apply in_app_or in Hpk. apply in_or_app. destruct Hpk as [H|H]; [left; exact H| right; right; exact H]. }
      pose proof (Lssep _ _ _ _ _ _ _ Henv) as SS. rewrite Forall_forall in SS.
      pose proof (SS (addr p, addr p + k) (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Pin)) as SSp.
      cbn [fst snd] in SSp. cbn [outside]. split; [lia| split; [lia | exact I]].
    + split; [reflexivity|].
      apply rw_cells_to in DST'. cbn [map c_to] in DST'.
      lazymatch type of DST' with context [CB _ (?f bs1 ++ Z_to_bv 8 0 :: ?r)] =>
        assert (EB : gz_bytes (bs1 ++ [0]) ++ r = f bs1 ++ Z_to_bv 8 0 :: r)
          by (unfold gz_bytes; rewrite map_app, <- app_assoc; reflexivity);
        rewrite <- EB in DST' end.
      exact (cb_u8arr_head _ _ _ _ _ DST').
  -- unfold rt_after_f. cbn [ms_mem]. split; [| split; [exact MI'|]].
    + destruct (icpt_after RT AF Σ m m' usp lo [(lo + 64, usp); (addr q, addr q + n)] (addr q) n ART0 LOW
                  ltac:(unfold RT_STACK in LOR; lia) ltac:(lia) MU WM) as [ART' _].
      * intros x (l & h & Hin & Hx). cbn in Hin. destruct Hin as [E|[E|[]]]; injection E as <- <-; [right | left]; lia.
      * intros i Hi. right; right; left. exists (addr q), n. split; [exact QL| lia].
      * exact ART'.
    + apply (stk_merge asegs m' lo (lo + 64) usp); [| exact ST' | lia].
      apply (stk_transport_disjoint asegs _ _ _ _ _ STa MU WM). cbn [disjoint_from]. unfold STACK_WIN in *. lia.
Qed.

(** gz_open's snprintf(q, n, "%s%s%s", P1, P2, P3) on the ASan image: ICPT_SN's second contract *)
Theorem snprintf3_okA : snprintf3_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Proof using AF AF_SHW AF_LSH AF_SN Hlaws HND HAL8 Hpc Hstk.
  unfold snprintf3_cspecA, GzContractsA.call_contract_A.
  intros O1 O2 q n Fm P1 P2 P3 bs1 bs2 bs3 HL HN Hn31.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    PMc cf HE (-> & -> & Hq0 & Hq1 & HFm & -> & HC1 & HH1 & HS1 & -> & HC2 & HH2 & HS2 & -> & HC3 & HH3 & HS3 & ->)
    HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  rewrite Hpc in HA.
  assert (Hn1 : 1 <= n) by (unfold zlen in HN; lia).
  pose proof (Forall_inv HBS) as BQ. pose proof (Forall_inv (Forall_inv_tail HBS)) as BF.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail HBS))) as BP1.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail HBS)))) as BP2.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail HBS))))) as BP3.
  cbv beta iota in BQ, BF, BP1, BP2, BP3.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  pose proof HE as (Henv & HTP & HLV & HCL1 & HCL2).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  assert (Qin : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  pose proof (owned_live _ _ _ _ _ _ _ _ _ _ HE Qin) as QL.
  destruct (af_acc_live RT AF Σ m _ _ ART0 QL) as (QW & QA).
  destruct (af_live_range RT AF Σ m _ _ ART0 QL) as (Q0 & Q1 & Q2).
  pose proof (AF_LSH Σ m _ _ ART0 QL) as QSH.
  destruct (wr_at_rw_CB m (addr q) n QW ltac:(lia)) as (junk & DST).
  destruct (snp_fmtA m Fm fmt_sssA MI HFm ltac:(unfold zlen; cbn; lia)) as (FB & FA0 & FA1 & _).
  destruct (BF ltac:(unfold zlen; cbn; lia)) as (FAC & FRC).
  destruct (rng_class_range Σ m Fm (zlen fmt_sssA + 1) ART0 ltac:(unfold zlen; cbn; lia) FRC) as (Fm0 & FmH).
  assert (FmR : 0 <= Fm < 2 ^ 64)
    by (unfold USTACK_TOP, zlen, fmt_sssA in FmH; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in FmH; lia).
  rewrite (Z.mod_small Fm) in FB, FA0, FA1 by exact FmR.
  destruct (AF_SN Σ m ART0) as (PFC & VSN & IC & ROD & RODF & FRX & canary & SSP).
  destruct (sarg_ofA Σ c s m O1 q n O2 sp tp lo P1 bs1 HE ART0 LOW ltac:(unfold RT_STACK in LOR; lia) HC1 HH1 HS1 BP1
              ltac:(unfold zlen in *; lia)) as (slack1 & SA1 & SD1).
  destruct (sarg_ofA Σ c s m O1 q n O2 sp tp lo P2 bs2 HE ART0 LOW ltac:(unfold RT_STACK in LOR; lia) HC2 HH2 HS2 BP2
              ltac:(unfold zlen in *; lia)) as (slack2 & SA2 & SD2).
  destruct (sarg_ofA Σ c s m O1 q n O2 sp tp lo P3 bs3 HE ART0 LOW ltac:(unfold RT_STACK in LOR; lia) HC3 HH3 HS3 BP3
              ltac:(unfold zlen in *; lia)) as (slack3 & SA3 & SD3).
  assert (LO64 : lo + 64 <= usp - ISn.ISN_DEPTH) by lia.
  assert (LO64' : lo + 64 + 8160 <= usp) by (unfold ISn.ISN_DEPTH in LO64; lia).
  destruct (stk_split asegs m lo (lo + 64) usp ST ltac:(lia)) as (STa & STb).
  pose proof (stk_gchkr Σ m lo usp ART0 LOW SPT CEIL) as STKC.
  eapply (implMA_ret_evt RT AF) with (Σ := Σ) (PMc := PMc) (mo0 := cfg_model cf).
  - exact MST.
  - apply asta_pin. exact HA.
  - shelve.
  - intros c' HA'. exists Σ. destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c' HA') as [HA2 _].
    split; [exact (asta_true RT Σ PMc _ c' HA2)|]. split; [reflexivity|]. split; [lia|]. split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]].
  Unshelve.
  intros ms <-. unfold entry_st. rewrite ESP.
  eapply evt_to.
  { apply (ISnSSS.isnp_sss GRp.rip_proof ra gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
             (GFc.mkFc fc FRM) m usp (addr q) n Fm (Z.to_nat n) junk (lo + 64) canary P1 P2 P3 bs1 bs2 bs3
             slack1 slack2 slack3);
      first [ (apply rw_cells_to; exact DST) | exact FB | exact SA1 | exact SA2 | exact SA3 | exact STb | exact SSP
            | exact MI | exact FRM | exact I | exact IC
            | exact ROD | exact RODF | exact FRX | exact PFC | exact VSN
            | (apply (gchkr_of Σ m Fm 7 ART0); [lia | exact FAC | exact FRC])
            | (apply (gchkr_of Σ m (addr q) n ART0); [lia | apply BQ; lia | apply BQ; lia])
            | (intros p n' H1 H2; apply STKC; lia)
            | (unfold GPr.zlength, zlen in *; rewrite Z2Nat.id by lia; destruct SD1; [left | right]; lia)
            | (unfold GPr.zlength, zlen in *; rewrite Z2Nat.id by lia; destruct SD2; [left | right]; lia)
            | (unfold GPr.zlength, zlen in *; rewrite Z2Nat.id by lia; destruct SD3; [left | right]; lia)
            | (unfold ISnFmt.dst_apart; rewrite Z2Nat.id by lia; unfold GAc.SHADOW_LO, GAc.SHADOW_HI in QSH;
               unfold GFL.GLOBALS_TOP, GAc.SHADOW_LO, GAc.SHADOW_HI, STACK_WIN, SEGTOP_A in *;
               split; [left; lia| split; [destruct Q2; [left| right]; lia | destruct QSH; [left | right]; lia]])
            | (unfold GFL.STATIC_SPLIT; unfold zlen in FA1; cbn in FA1; lia)
            | (unfold GFL.GLOBALS_TOP, STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia)
            | (unfold ISn.ISN_DEPTH in *; lia)
            | (rewrite !length_app; unfold zlen in *; lia)
            | (unfold GPr.zlength, zlen in *; rewrite ?Z2Nat.id by lia; lia)
            | (unfold USTACK_TOP in *; lia)
            | (unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.R_m2s.kHighShadowEnd, STACK_WIN, USTACK_TOP in *; lia)
            | lia ]. }
  intros ms' P. unfold ISn.isn_c_post, IVsn.ivsn_c_post in P.
  destruct P as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m' & -> & MU & WM & MI'
                 & FRM' & _ & ST' & _ & DST').
  rewrite Z2Nat.id in MU by lia.
  (* GzFPA's munch / wmono / mem_inv / stk are root-convertible; restate them at root types *)
  assert (MUr : munch [(lo + 64, usp); (addr q, addr q + n)] m m') by exact MU. clear MU. rename MUr into MU.
  assert (WMr : wmono asegs m m') by exact WM. clear WM. rename WMr into WM.
  assert (MIr : mem_inv asegs m') by exact MI'. clear MI'. rename MIr into MI'.
  assert (STr : stk asegs m' (lo + 64) usp) by exact ST'. clear ST'. rename STr into ST'.
  assert (QIV : In (addr q, addr q + n) (fp_of addr (O1 ++ (q, n) :: O2)))
    by exact (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Qin).
  assert (MUo : munch ((lo, usp) :: fp_of addr (O1 ++ (q, n) :: O2)) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [H1 H2]. cbn [outside].
    pose proof (outside_mem _ _ _ _ QIV H2) as H3. split; [lia| split; [lia | exact I]]. }
  destruct (Lown c s m m' _ sp tp lo Henv MUo WM MI') as [Henv' Hfr'].
  rewrite ESP in Henv', Hfr'.
  split.
  -- unfold gz_post.
    exists u0, u1, u2, (Z_to_bv 64 (zlen bs1 + zlen bs2 + zlen bs3)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft,
      (GFc.fcv fc'), m'.
    split; [rewrite <- ESP; reflexivity|]. split; [exact (GFc.fc_ok fc')|].
    split; [split; [exact Henv'|]; split; [exact HTP|]; split; [exact HLV|]; split; [exact HCL1| exact HCL2]|].
    split; [exact Hfr'|].
    split.
    + apply (munch_keeps asegs [(lo + 64, usp); (addr q, addr q + n)] (fp_of addr (O1 ++ O2)) m m' MU WM).
      intros x Hx. destruct (not_outside_in _ _ Hx) as (l & h & Hlh & Hx').
      apply in_map_iff in Hlh. destruct Hlh as ((p & k) & E & Hpk). cbn [fst snd] in E. injection E as <- <-.
      pose proof (owned_apart Σ c s m O1 q n O2 sp tp lo p k HE ART0 Hpk) as AP.
      assert (Pin : In (p, k) (O1 ++ (q, n) :: O2)).
      { apply in_app_or in Hpk. apply in_or_app. destruct Hpk as [H|H]; [left; exact H| right; right; exact H]. }
      pose proof (Lssep _ _ _ _ _ _ _ Henv) as SS. rewrite Forall_forall in SS.
      pose proof (SS (addr p, addr p + k) (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Pin)) as SSp.
      cbn [fst snd] in SSp. cbn [outside]. split; [lia| split; [lia | exact I]].
    + split; [reflexivity|].
      rewrite (app_assoc bs2 bs3 [0]), (app_assoc bs1 (bs2 ++ bs3) [0]).
      apply rw_cells_to in DST'. cbn [map c_to] in DST'.
      lazymatch type of DST' with context [CB _ (?f (bs1 ++ bs2 ++ bs3) ++ Z_to_bv 8 0 :: ?r)] =>
        assert (EB : gz_bytes ((bs1 ++ bs2 ++ bs3) ++ [0]) ++ r = f (bs1 ++ bs2 ++ bs3) ++ Z_to_bv 8 0 :: r)
          by (unfold gz_bytes; rewrite map_app, <- app_assoc; reflexivity);
        rewrite <- EB in DST' end.
      exact (cb_u8arr_head _ _ _ _ _ DST').
  -- unfold rt_after_f. cbn [ms_mem]. split; [| split; [exact MI'|]].
    + destruct (icpt_after RT AF Σ m m' usp lo [(lo + 64, usp); (addr q, addr q + n)] (addr q) n ART0 LOW
                  ltac:(unfold RT_STACK in LOR; lia) ltac:(lia) MU WM) as [ART' _].
      * intros x (l & h & Hin & Hx). cbn in Hin. destruct Hin as [E|[E|[]]]; injection E as <- <-; [right | left]; lia.
      * intros i Hi. right; right; left. exists (addr q), n. split; [exact QL| lia].
      * exact ART'.
    + apply (stk_merge asegs m' lo (lo + 64) usp); [| exact ST' | lia].
      apply (stk_transport_disjoint asegs _ _ _ _ _ STa MU WM). cbn [disjoint_from]. unfold STACK_WIN in *. lia.
Qed.
End Br.
