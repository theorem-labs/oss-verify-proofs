(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_depot_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 422 of its 494 lines of code are new or changed and 734 lines of the source are left out. *)
(** * GzU.UIBridge — U5: inflateInit2_ / inflateEnd's call contracts on gzio's patched UBSan image
    ([GzU.UReadCalls] at [usegs]) through the instance (GzI/IBridge at [usegs])

    [iinit2_spec usegs] and [iend_spec usegs] at the light inflate representation ([zriU]: GzI/IInstance's [zriG] at
    [usegs] and the UBSan link's zcalloc / zcfree) and GzI/IInstance's model functions ([gi_init2_of],
    [gi_end_of]), over the abstract [env] / [frame] and the gz layer's malloc / free contracts at [usegs]
    ([Gz.GzCallees] at [gzio_callee_pc_u]), from GzU/UGiInit2 / UGiEnd's machine segments:
    - [iinit2_spec_ok]: [UGiInit2.gi2_to_malloc] (the entry, the checks, the stream's msg / zalloc / zfree /
      opaque, zcalloc's tail call of malloc(7160)), the malloc contract, then [UGiInit2.gi2_block] (the
      state set up, inflateReset2 at windowBits 31, Z_OK) or [gi2_null] (Z_MEM_ERROR);
    - [iend_spec_ok]: [UGiEnd.gi_end_to_free] (the checks, up to zfree), zcfree's jump to free
      ([ub_zcfree_step]), the free contract, then [UGiEnd.gi_end_tail] (strm->state = NULL, Z_OK).
    Around each callee the frame is pushed and popped with the env laws ([law_push] / [law_pop]); the writes
    to the stream and the new block are owned writes ([law_own_write]).  UBSan's alignment checks: the stream's
    from the statements' [S mod 8 = 0], the state block's from [law_owned_align] (it is owned at both calls). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require InitMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UReadCalls UGiKit UGiReset2 UGiInit2 UGiEnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** The stream relation at U: GzI/IInstance's [zriG] at [usegs] and the UBSan link's zcalloc / zcfree (a notation,
    so the statements below name [zriG] itself, as the U instance's relation does). *)
Local Notation zriU addr := (zriG usegs Z_ZCALLOC Z_ZCFREE addr).

(** zcfree(opaque, ptr) at U: [mv a0, a1; j free]. *)
Lemma ub_zcfree_step : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evt usegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz GI_FREE) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ZCFREE) fc None m (seg_rom usegs)).
Proof. intros. unfold Z_ZCFREE, GI_FREE. zs. zs. apply evt_done. reflexivity. Qed.

(** GzI/GiCalls' cell-cutting kit (image-free), at [usegs]. *)
(* ------------------------------------------------------------------------- *)
(* Cutting a fresh block into the inflate state's fields                     *)
(* ------------------------------------------------------------------------- *)

Fixpoint cfirstn (n : nat) (l : list cell) : list cell :=
  match n, l with O, _ => [] | S n', c :: l' => c :: cfirstn n' l' | S _, [] => [] end.
Fixpoint cskipn (n : nat) (l : list cell) : list cell :=
  match n, l with O, _ => l | S n', _ :: l' => cskipn n' l' | S _, [] => [] end.
Lemma cfirstn_cskipn : forall n l, cfirstn n l ++ cskipn n l = l.
Proof. induction n as [|n IH]; intros [|c l]; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

(** [P.Printf_lib]'s two byte-list lemmas (that file also defines a [zs] of its own). *)
Lemma gi_bytes_le_to_Z_range : forall bs : list byte, (0 <= bytes_le_to_Z bs < 2^(8 * Z.of_nat (length bs)))%Z.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z length]; [cbn; lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  assert (Hs : (0 <= Z.shiftl (bytes_le_to_Z bs) 8)%Z) by (apply Z.shiftl_nonneg; lia).
  split. { apply Z.lor_nonneg. lia. }
  pose proof (Z.add_lor_land (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as E.
  pose proof (Z.land_nonneg (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as L.
  rewrite Z.shiftl_mul_pow2 in * by lia.
  replace (2 ^ (8 * Z.of_nat (S (length bs))))%Z with (2^8 * 2 ^ (8 * Z.of_nat (length bs)))%Z.
  2:{ rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  nia.
Qed.

Lemma gi_Z_to_le_bytes_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  pose proof (gi_bytes_le_to_Z_range bs) as HR.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?z) with (z mod 2^8)%Z.
    rewrite <- Z.land_ones by lia. rewrite Z.land_lor_distr_l.
    replace (Z.land (Z.shiftl (bytes_le_to_Z bs) 8) (Z.ones 8)) with 0%Z.
    2:{ symmetry. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
        destruct (Z.ltb_spec0 i 8).
        - rewrite Z.shiftl_spec_low by lia. reflexivity.
        - rewrite Z.ones_spec_high by lia. apply andb_false_r. }
    rewrite Z.lor_0_r, Z.land_ones by lia. apply Z.mod_small. lia.
  - rewrite Z.shiftr_lor, Z.shiftr_shiftl_l, Z.sub_diag, Z.shiftl_0_r by lia.
    rewrite (Z.shiftr_div_pow2 _ 8), Z.div_small by lia.
    rewrite Z.lor_0_l. exact IH.
Qed.

Lemma gi_le8_bytes : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (gi_bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8)) with (2^64) in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply gi_Z_to_le_bytes_to_Z.
Qed.
Lemma gi_le4_bytes : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le4, le_bytes_to_word.
  pose proof (gi_bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 4)) with (2^32) in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply gi_Z_to_le_bytes_to_Z.
Qed.

Lemma gi_cb8 : forall m A pre post bs, rw_cells usegs m A (pre ++ CB 8 bs :: post) ->
  rw_cells usegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite gi_le8_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
Lemma gi_cb4 : forall m A pre post bs, rw_cells usegs m A (pre ++ CB 4 bs :: post) ->
  rw_cells usegs m A (pre ++ C4 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite gi_le4_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

(** Turn the cell at index [k] (a CB 8 or CB 4) into a C8 / C4. *)
Ltac cb_conv H k :=
  lazymatch type of H with rw_cells _ ?m ?A ?cs =>
    let pre := eval cbv [cfirstn] in (cfirstn k cs) in
    let rest := eval cbv [cskipn] in (cskipn k cs) in
    lazymatch rest with
    | CB 8 ?b :: ?post =>
        let E := fresh in
        assert (E : cs = pre ++ CB 8 b :: post) by reflexivity; rewrite E in H; clear E;
        apply (gi_cb8 m A pre post b) in H; cbn [app] in H
    | CB 4 ?b :: ?post =>
        let E := fresh in
        assert (E : cs = pre ++ CB 4 b :: post) by reflexivity; rewrite E in H; clear E;
        apply (gi_cb4 m A pre post b) in H; cbn [app] in H
    end
  end.

(** [GiCalls.disj] (local to that file's section). *)
Ltac ib_disj := cbn [disjoint_from cells_size csize Nat.add fst snd]; repeat split; try exact I; lia.

(** [Malloc.Malloc_ifaceP.rw_cells_app] and [GiCalls.gi_recast] without the [Ceiling] those files' sections carry. *)
Lemma ib_rw_cells_app : forall m A cs1 cs2,
  rw_cells usegs m A (cs1 ++ cs2) <->
  rw_cells usegs m A cs1 /\ rw_cells usegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption| split; [exact B1| rewrite L1; exact B2]] |].
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.



(** The GOT slots inflateInit2_ reads zcalloc / zcfree from lie in the RELRO, which holds the image's bytes. *)


Lemma ib_disjoint_from_In : forall W a n lo hi, disjoint_from W a n -> In (lo, hi) W -> a + n <= lo \/ hi <= a.
Proof.
  induction W as [|[l h] W IH]; intros a n lo hi D Hin; [destruct Hin|].
  destruct D as [D1 D2]. destruct Hin as [E|Hin]; [inversion E; subst; exact D1| exact (IH a n lo hi D2 Hin)].
Qed.

Lemma ib_disj_cons : forall iv W K, disj_all [iv] K -> disj_all W K -> disj_all (iv :: W) K.
Proof.
  intros [a b] W K H1 H2. unfold disj_all in *. rewrite Forall_forall in *. intros jv Hj.
  specialize (H1 _ Hj). specialize (H2 _ Hj). cbn [disjoint_from] in *. destruct H1 as [H1 _]. split; assumption.
Qed.

Lemma ib_disj_nil : forall K, disj_all [] K.
Proof. intros K. unfold disj_all. apply Forall_forall. intros iv _. exact I. Qed.

(** A fresh block's bytes as one cell. *)
Lemma ib_fresh_cells : forall m A (bs : list byte), wr_at usegs m A 7176 -> Z.of_nat (length bs) = 7176 ->
  bytes_at usegs m A bs -> rw_cells usegs m A [CB (Z.to_nat 7176) bs].
Proof.
  intros m A bs Hw Hl Hb. split; [split|].
  - cbn [cells_wf cell_wf]. split; [| exact I]. apply Nat2Z.inj. rewrite Z2Nat.id by lia. exact Hl.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact Hw.
Qed.

Section IBridge.
Context {St ptr DS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS ptr.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (init2_stack end_stack : Z).
(** the gz layer's malloc / free *)
Hypothesis MALLOC : malloc_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis FREE : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
(** the env laws *)
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_push : law_push usegs addr env.
Hypothesis L_pop : law_pop usegs env.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 0x3fae0.
Hypothesis L_lo : law_lo_img env 0x3fae0.
Hypothesis L_sp : law_sp_bound env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
(** the instance's model functions and stack budgets *)
Hypothesis GINIT : gi_init2 gops = gi_init2_of (gmalloc gops).
Hypothesis GEND : forall i, gi_end gops i = gi_end_of (gfree gops) i.
Hypothesis STK_INIT : 128 <= init2_stack /\ 48 + cstack_of CMalloc <= init2_stack.  (* 1.4 UBSan: frame 48 *)
Hypothesis STK_END : 32 <= end_stack /\ 16 + cstack_of CFree <= end_stack.

(** What an owned allocation covers: it misses the image and lies below the free stack. *)
Lemma ib_owned_bounds : forall c s m O sp tp lo a b, env c s m O sp tp lo -> owned_in addr O [(a, b)] ->
  (b <= 0x10000 \/ 0x3fae0 <= a) /\ b <= lo.
Proof.
  intros c s m O sp tp lo a b E OW. pose proof (L_heap _ _ _ _ _ _ _ E) as HB. pose proof (L_img _ _ _ _ _ _ _ E) as HI.
  rewrite Forall_forall in HB, HI. unfold owned_in in OW. apply Forall_cons_iff in OW.
  destruct OW as [(lo' & hi' & Hin & H1 & H2) _]. cbn [fst snd] in H1, H2.
  specialize (HB _ Hin). specialize (HI _ Hin). cbn [fst snd] in HB, HI. lia.
Qed.

Lemma ib_owned_app : forall O O' W, owned_in addr O W -> owned_in addr (O ++ O') W.
Proof.
  intros O O' W OW. unfold owned_in in *. refine (Forall_impl _ _ OW). intros iv (a & b & Hin & H1 & H2).
  exists a, b. split; [| split; assumption]. unfold fp_of. rewrite map_app. apply in_or_app. left. exact Hin.
Qed.

Lemma ib_outside_owned : forall O W x, owned_in addr O W -> outside (fp_of addr O) x -> outside W x.
Proof.
  intros O W. induction W as [|[a b] W IH]; intros x OW Ho; [exact I|].
  apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) OW]. cbn [fst snd] in H1, H2.
  split; [| exact (IH x OW Ho)].
  pose proof (GzCall.outside_mem _ _ _ x Hin Ho). lia.
Qed.

(** Cells inside what stays owned survive a callee that keeps it. *)
Lemma ib_cells_keep : forall O' a b A cs m m', owned_in addr O' [(a, b)] -> a <= A -> A + Z.of_nat (cells_size cs) <= b ->
  keeps usegs (fp_of addr O') m m' -> rw_cells usegs m A cs -> rw_cells usegs m' A cs.
Proof.
  intros O' a b A cs m m' OW Ha Hb KP H. unfold owned_in in OW. apply Forall_cons_iff in OW.
  destruct OW as [(lo' & hi' & Hin & H1 & H2) _]. cbn [fst snd] in H1, H2.
  apply (GzCall.rw_cells_agree usegs m m' _ _ H).
  eapply GzCall.keeps_agree_iv; [exact KP| exact Hin| lia| lia].
Qed.

(** Kept intervals owned or above sp miss the free stack. *)
Lemma ib_kx_stack : forall c s m O sp tp lo Kx, env c s m O sp tp lo -> kx_off addr O sp Kx ->
  disj_all [(lo, bv_unsigned sp)] Kx.
Proof.
  intros c s m O sp tp lo Kx E HK. pose proof (L_sep _ _ _ _ _ _ _ E) as SEP. rewrite Forall_forall in SEP.
  unfold disj_all. unfold kx_off in HK. refine (Forall_impl _ _ HK). intros [a b] [OW|H]; cbn [fst snd disjoint_from] in *.
  - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _].
    cbn [fst snd] in H1, H2. specialize (SEP _ Hin). cbn [fst snd] in SEP. split; [lia| exact I].
  - split; [lia| exact I].
Qed.

(** ... and a fresh block below the stack, apart from everything owned. *)
Lemma ib_kx_fresh : forall O (sp : word) Kx A n lo, kx_off addr O sp Kx ->
  Forall (fun iv => A + n <= fst iv \/ snd iv <= A) (fp_of addr O) -> A + n <= lo -> lo <= bv_unsigned sp ->
  disj_all [(A, A + n)] Kx.
Proof.
  intros O sp Kx A n lo HK HD H1 H2. unfold disj_all. unfold kx_off in HK. rewrite Forall_forall in HD.
  refine (Forall_impl _ _ HK). intros [a b] [OW|H]; cbn [fst snd disjoint_from] in *.
  - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & Q1 & Q2) _].
    cbn [fst snd] in Q1, Q2. specialize (HD _ Hin). cbn [fst snd] in HD. split; [lia| exact I].
  - split; [lia| exact I].
Qed.

(** A kept interval owned by [O ++ blk] and apart from [blk] is owned by [O], or above sp, or empty. *)
Lemma ib_kx_free : forall O blk sp Kx, kx_off addr (O ++ blk) sp Kx -> disj_all (fp_of addr blk) Kx ->
  Forall (fun iv => owned_in addr O [iv] \/ bv_unsigned sp <= fst iv \/ snd iv <= fst iv) Kx.
Proof.
  intros O blk sp Kx HK DJ. unfold kx_off, disj_all in *. rewrite Forall_forall in *. intros [a b] Hin.
  specialize (DJ _ Hin). destruct (HK _ Hin) as [OW|H]; [| right; left; exact H].
  unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin' & H1 & H2) _].
  cbn [fst snd] in *. unfold fp_of in Hin'. rewrite map_app in Hin'. apply in_app_or in Hin'.
  destruct Hin' as [Hin'|Hin'].
  - left. apply Forall_cons; [| apply Forall_nil]. exists lo', hi'. split; [exact Hin'| cbn [fst snd]; lia].
  - right; right. pose proof (ib_disjoint_from_In _ _ _ _ _ DJ Hin') as D. lia.
Qed.

(** Kept intervals across a callee that keeps what stays owned and everything above sp. *)
Lemma ib_keeps_mix : forall Ow (spz : Z) Kx m m',
  Forall (fun iv => owned_in addr Ow [iv] \/ spz <= fst iv \/ snd iv <= fst iv) Kx ->
  keeps usegs (fp_of addr Ow) m m' -> (forall x : word, spz <= bv_unsigned x -> m' x = m x) -> keeps usegs Kx m m'.
Proof.
  intros Ow spz Kx m m' HK KP AB x Hx.
  destruct (GzCall.not_outside_in _ _ Hx) as (a & b & Hin & Hab).
  rewrite Forall_forall in HK. destruct (HK _ Hin) as [OW|[H|H]]; cbn [fst snd] in *.
  - apply KP. unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin' & H1 & H2) _].
    cbn [fst snd] in H1, H2.
    exact (GzCall.inside_K _ (bv_unsigned x) 1 lo' hi' Hin' ltac:(lia) ltac:(lia) (bv_unsigned x) ltac:(lia)).
  - assert (E : m' x = m x) by (apply AB; lia). split; [exact E|]. unfold wview. rewrite E. exact (fun H => H).
  - lia.
Qed.

Lemma ib_sp_mod : forall (sp : word) k, bv_unsigned sp mod 16 = 0 -> bv_unsigned (wz (bv_unsigned sp + - (16 * k))) =
  bv_unsigned sp + - (16 * k) -> bv_unsigned (wz (bv_unsigned sp + - (16 * k))) mod 16 = 0.
Proof.
  intros sp k H E. rewrite E. replace (bv_unsigned sp + - (16 * k)) with (bv_unsigned sp + (- k) * 16) by lia.
  rewrite Z.mod_add by lia. exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* inflateInit2_                                                             *)
(* ------------------------------------------------------------------------- *)

Theorem iinit2_spec_ok : iinit2_spec usegs gops init2_stack addr (zriU addr) i_tin i_tout iblocks env frame.
Proof using Halign MALLOC FREE L_mi L_stk L_sep L_perm L_own L_push L_pop L_trans L_mono L_above L_heap L_img L_lo L_sp
  L_relro GINIT STK_INIT.
  unfold iinit2_spec, call_contract.
  intros O S ni ai ti no ao to p1 p2 jmsg jstate jrest Kx DJ OWS S0 S8.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZS & -> & -> & -> & -> & KO) LOSP SP16 FRM.
  unfold ZSTREAM_SIZE, ZSTREAM_PUB in *.
  rewrite GINIT. unfold gi_init2_of, GI_STATE_SIZE.
  destruct STK_INIT as [SI1 SI2].
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB. pose proof (L_lo _ _ _ _ _ _ _ ENV) as LOI.
  destruct (ib_owned_bounds _ _ _ _ _ _ _ _ _ ENV OWS) as [S3f SLO].
  assert (E32 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  assert (SP32 : bv_unsigned (wz (bv_unsigned sp + -48)) mod 16 = 0)
    by exact (ib_sp_mod sp 3 SP16 E32).
  (* the entry, up to malloc(7160) *)
  change (wz GZC_ZVERSION) with (wz A_ZVERSION_GZ). change (wz 112) with (wz GI_ZS_SIZE).
  change (wz GZC_INFLATEINIT2_) with (wz GI_INFLATEINIT2_).
  eapply implM_evt; [exact (gi2_to_malloc S lo ni ai ti no ao to p1 p2 jmsg jstate jrest ra sp gp tp t0 t1 t2 s0 s1 (wz 31)
                              a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                              STK ltac:(lia) ltac:(lia) ZS S0 S3f SLO ltac:(lia) S8 MI)|].
  intros ms1 (fj & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1 & ZS1
              & MU1 & WM1 & MI1).
  (* the frame pushed, the stream written: both owned writes *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x [H1 H2]. split; [exact H1| exact (ib_outside_owned O _ x OWS H2)]. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MU1' WM1 MI1) as [_ FR01].
  pose proof (L_push c s m m1 _ sp (wz (bv_unsigned sp + -48)) tp lo ENV ltac:(rewrite E32; lia) MU1' WM1 MI1) as ENV1.
  (* malloc *)
  pose proof (MALLOC O 7176 ltac:(lia)) as MC. unfold call_contract in MC.
  eapply implM_bind.
  { change (wz GI_MALLOC) with (wz (gzio_callee_pc_u CMalloc)).
    eapply MC; [exact ENV1| reflexivity| rewrite E32; lia| exact SP32| exact FRM]. }
  intros r s1' ms2 HP. cbv beta. unfold gz_post in HP.
  destruct HP as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                  -> & FC2 & ENV2 & FR12 & KP12 & R2).
  rewrite ret_pc_even by (unfold PC_GI2_RET; lia).
  (* what the call leaves *)
  assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -48) [CB 8 fj; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (GzCall.rw_cells_agree usegs m1 m2 _ _ FR). intros x Hx.
    apply (L_above _ _ _ _ _ _ _ x FR12); [rewrite E32; cbn [cells_size csize Nat.add] in Hx; lia| exact I]. }
  assert (ZS2 : rw_cells usegs m2 S (gi_pub ni ai ti no ao to p1 p2
                                     ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])).
  { eapply (ib_cells_keep O S (S + 112)); [exact OWS| lia| | exact KP12| exact ZS1].
    unfold gi_pub. cbn [app cells_size csize Nat.add]. lia. }
  pose proof (L_frame_stk := stk_of_rw_cells usegs _ _ _ FR2).
  assert (STKF : stk usegs m2 (bv_unsigned (wz (bv_unsigned sp + -48))) (bv_unsigned sp)).
  { rewrite E32. destruct L_frame_stk as (X1 & X2 & X3). split; [lia|]. split; [lia|].
    intros a Ha. apply X3. cbn [cells_size csize Nat.add]. lia. }
  pose proof (L_frame_mono := L_mono _ _ _ _ _ sp _ [] [] FR12 ltac:(rewrite E32; lia) (fun x H => H)).
  assert (DJs : disj_all [(lo, bv_unsigned sp)] Kx) by exact (ib_kx_stack _ _ _ _ _ _ _ Kx ENV KO).
  assert (KP01 : keeps usegs Kx m m1)
    by exact (GzCall.disj_all_keeps usegs _ Kx m m1 MU1 WM1 (ib_disj_cons _ _ _ DJs DJ)).
  assert (KP12' : keeps usegs Kx m1 m2).
  { apply (ib_keeps_mix O (bv_unsigned sp) Kx m1 m2); [| exact KP12|].
    - refine (Forall_impl _ _ KO). intros iv [H|H]; [left; exact H| right; left; exact H].
    - intros x Hx. apply (L_above _ _ _ _ _ _ _ x FR12); [rewrite E32; lia| exact I]. }
  destruct r as [p|].
  - (* a block: the state set up *)
    cbv beta iota in ENV2, R2. destruct R2 as (Eb0 & P0 & P63 & PW & (bs & PL & PB) & DSJ). subst b0.
    cbv beta iota. apply implM_ret.
    pose proof (L_heap _ _ _ _ _ _ _ ENV2) as HB2. cbn [fp_of map fst snd] in HB2. apply Forall_cons_iff in HB2.
    destruct HB2 as [HBp _]. cbn [fst snd] in HBp.
    (* UBSan: the new block is owned, so 16-aligned *)
    pose proof (Halign _ _ _ _ _ _ _ ENV2) as AL2. cbn [fp_of map fst snd] in AL2. apply Forall_cons_iff in AL2.
    destruct AL2 as [ALp _]. cbn [fst] in ALp.
    assert (A8 : addr p mod 8 = 0) by lia.
    assert (SA : S + 112 <= addr p \/ addr p + 7176 <= S).
    { unfold owned_in in OWS. apply Forall_cons_iff in OWS. destruct OWS as [(lo' & hi' & Hin & H1 & H2) _].
      cbn [fst snd] in H1, H2. rewrite Forall_forall in DSJ. pose proof (DSJ _ Hin) as D. cbn [fst snd] in D. lia. }
    pose proof (ib_fresh_cells m2 (addr p) bs PW PL PB) as GB.
    pose proof (L_stk _ _ _ _ _ _ _ ENV2) as STK2. rewrite E32 in STK2.
    pose proof (L_mi _ _ _ _ _ _ _ ENV2) as MI2.
    eapply evt_mono.
    { eapply (gi2_block S (addr p) lo ni ai ti no ao to p1 p2 jstate jrest bs fj);
        [exact FR2| exact STK2| lia| lia| exact ZS2| exact GB| lia| lia| lia| lia| lia| exact SA| exact S8| exact A8
        | exact MI2]. }
    intros ms' (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m' & -> & MU' & WM' & MI' & STK'
                & ZS' & GA' & GM' & GT').
    (* back at sp: env, frame, kept intervals *)
    pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV2 ENV ltac:(rewrite E32; lia) STKF) as ENVp2.
    assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr ((p, 7176) :: O)) m2 m').
    { eapply munch_weaken; [| exact MU']. intros x Hx. cbn [fp_of map fst snd outside] in Hx |- *.
      destruct Hx as (H1 & H2 & H3). destruct (ib_outside_owned O _ x OWS H3) as [HS _].
      repeat split; lia. }
    destruct (L_own _ _ _ _ _ _ _ _ ENVp2 MUo WM' MI') as [ENV' FRo].
    assert (DJf : disj_all [(addr p, addr p + 7176)] Kx)
      by exact (ib_kx_fresh O sp Kx (addr p) 7176 lo KO DSJ HBp ltac:(lia)).
    assert (KP2' : keeps usegs Kx m2 m').
    { apply (GzCall.disj_all_keeps usegs _ Kx m2 m' MU' WM'). apply ib_disj_cons; [exact DJs|].
      apply ib_disj_cons; [exact DJ|]. apply ib_disj_cons; [exact DJf| apply ib_disj_nil]. }
    unfold gz_post. exists w0, w1, w2, (wz 0), c1, c2, c3, c4, c5, c6, c7, w3, w4, w5, w6, F2, fc2, m'.
    split; [reflexivity|]. split; [exact FC2|].
    split.
    { eapply L_perm; [| exact ENV']. exact (Permutation_cons_append O (p, 7176)). }
    split; [eapply L_trans; [eapply L_trans; [exact FR01| exact L_frame_mono]| exact FRo]|].
    split; [exact (GzCall.keeps_trans usegs Kx m m1 m' KP01 (GzCall.keeps_trans usegs Kx m1 m2 m' KP12' KP2'))|].
    cbv beta iota.
    apply ib_rw_cells_app in ZS'. destruct ZS' as [ZP ZQ].
    replace (S + Z.of_nat (cells_size (gi_pub ni ai 0 no ao 0 p1 p2))) with (S + 48) in ZQ
      by (unfold gi_pub; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
    split; [apply bv_eq; vm_compute; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exists p1, p2; exact ZP|].
    split.
    { unfold zriG, GiEnd.gi_repG, GiEnd.gi_stateG. split.
      - exists (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (gi_zeros 4). split; [exact GA'| exact GT'].
      - exists (gi_dt14 (firstn 8 jrest)), (firstn 8 (skipn 8 (skipn 8 jrest))). unfold GiEnd.gi_privG. exact ZQ. }
    cbn [fp_of iblocks map fst snd]. unfold GI_STATE_SIZE.
    split; [split; [apply Forall_nil| exact I]|].
    split; [apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]|].
    apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. exact DSJ.
  - (* NULL: Z_MEM_ERROR *)
    cbv beta iota in ENV2, R2. subst b0.
    cbv beta iota. apply implM_ret.
    pose proof (L_stk _ _ _ _ _ _ _ ENV2) as STK2. rewrite E32 in STK2.
    pose proof (L_mi _ _ _ _ _ _ _ ENV2) as MI2.
    eapply evt_mono; [eapply (gi2_null lo); [exact FR2| exact STK2| lia| lia| lia| exact MI2]|].
    intros ms' (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m' & -> & MU' & WM' & MI' & STK').
    pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV2 ENV ltac:(rewrite E32; lia) STKF) as ENVp2.
    assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m2 m').
    { eapply munch_weaken; [| exact MU']. intros x [H1 _]. split; [exact H1| exact I]. }
    destruct (L_own _ _ _ _ _ _ _ _ ENVp2 MUo WM' MI') as [ENV' FRo].
    assert (ZS3 : rw_cells usegs m' S (gi_pub ni ai ti no ao to p1 p2
                                       ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])).
    { eapply rw_cells_transport; [exact ZS2| exact MU'| exact WM'|]. unfold gi_pub.
      cbn [app disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
    unfold gz_post. exists w0, w1, w2, (wz (-4)), c1, c2, c3, c4, c5, c6, c7, w3, w4, w5, w6, F2, fc2, m'.
    split; [reflexivity|]. split; [exact FC2|]. split; [exact ENV'|].
    split; [eapply L_trans; [eapply L_trans; [exact FR01| exact L_frame_mono]| exact FRo]|].
    split; [exact (GzCall.keeps_trans usegs Kx m m1 m' KP01 (GzCall.keeps_trans usegs Kx m1 m2 m' KP12'
                     (GzCall.disj_all_keeps usegs _ Kx m2 m' MU' WM' DJs)))|].
    cbv beta iota.
    apply ib_rw_cells_app in ZS3. destruct ZS3 as [ZP ZQ].
    replace (S + Z.of_nat (cells_size (gi_pub ni ai ti no ao to p1 p2))) with (S + 48) in ZQ
      by (unfold gi_pub; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
    split; [apply bv_eq; vm_compute; reflexivity|]. split; [reflexivity|]. split; [exact ZP|].
    destruct (rw_cells_forget usegs m' _ _ ZQ) as (j & Hj). exists j. exact Hj.
Qed.

(* ------------------------------------------------------------------------- *)
(* inflateEnd                                                                *)
(* ------------------------------------------------------------------------- *)

Theorem iend_spec_ok : iend_spec usegs gops end_stack addr (zriU addr) iblocks env frame.
Proof using Halign FREE L_mi L_stk L_sep L_perm L_own L_push L_pop L_trans L_mono L_above L_heap L_img L_lo L_sp
  L_relro GEND STK_END.
  unfold iend_spec, call_contract.
  intros O S ni ai ti no ao to i p1 p2 Kx DJ OWS SEPI S0 S8 IPOS.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZH & ZR & -> & KO) LOSP SP16 FRM.
  unfold ZSTREAM_SIZE, ZSTREAM_PUB in *.
  rewrite GEND. unfold gi_end_of.
  destruct STK_END as [SE1 SE2].
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB. pose proof (L_lo _ _ _ _ _ _ _ ENV) as LOI.
  destruct (ib_owned_bounds _ _ _ _ _ _ _ _ _ ENV (ib_owned_app O (iblocks i) _ OWS)) as [S3f SLO].
  (* the state block *)
  pose proof (L_heap _ _ _ _ _ _ _ ENV) as HB.
  unfold fp_of in HB. rewrite map_app in HB. apply Forall_app in HB. destruct HB as [_ HB].
  cbn [iblocks map fst snd] in HB. apply Forall_cons_iff in HB. destruct HB as [HBi _].
  cbn [fst snd] in HBi. unfold GI_STATE_SIZE in HBi.
  (* UBSan: the state block is owned, so 16-aligned *)
  pose proof (Halign _ _ _ _ _ _ _ ENV) as AL.
  unfold fp_of in AL. rewrite map_app in AL. apply Forall_app in AL. destruct AL as [_ AL].
  cbn [iblocks map fst snd] in AL. apply Forall_cons_iff in AL. destruct AL as [ALi _]. cbn [fst] in ALi.
  assert (A8 : addr i mod 8 = 0) by lia.
  cbn [fp_of iblocks map fst snd] in IPOS. apply Forall_cons_iff in IPOS. destruct IPOS as [AI0 _].
  cbn [fst snd] in AI0.
  assert (SA : S + 112 <= addr i \/ addr i + 7176 <= S).
  { cbn [fp_of iblocks map fst snd] in SEPI. apply Forall_cons_iff in SEPI. destruct SEPI as [SA _].
    cbn [fst snd] in SA. unfold GI_STATE_SIZE in SA. exact SA. }
  assert (DJh : disj_all [(S + 48, S + 112)] Kx).
  { unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [H _]. split; [exact H| exact I]. }
  assert (DJi : disj_all (fp_of addr (iblocks i)) Kx).
  { unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [_ H]. exact H. }
  unfold zriG, GiEnd.gi_repG, GiEnd.gi_stateG in ZR.
  destruct ZR as ((v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & GA & GT) & (jdt & jrs & ZQ)).
  assert (E16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  assert (SP16' : bv_unsigned (wz (bv_unsigned sp + -16)) mod 16 = 0) by exact (ib_sp_mod sp 1 SP16 E16).
  (* the entry, up to zfree *)
  change (wz GZC_INFLATEEND) with (wz GI_INFLATEEND).
  eapply implM_evt; [exact (gi_end_to_free S (addr i) jdt jrs v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 lo
                              ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                              STK ltac:(lia) ltac:(lia) ZQ GA ltac:(lia) SLO ltac:(lia) ltac:(lia) HBi SA S8 A8 MI)|].
  intros ms1 (t0' & t1' & t2' & a0' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1
              & MU1 & WM1 & MI1).
  eapply implM_evt; [exact (ub_zcfree_step (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0' t1' t2' (wz S) s1 a0'
                              (wz (addr i)) a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1)|].
  intros ms2 ->.
  (* the frame pushed: a write of the free stack *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (O ++ iblocks i)) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x [H1 _]. split; [exact H1| exact I]. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MU1' WM1 MI1) as [_ FR01].
  pose proof (L_push c s m m1 _ sp (wz (bv_unsigned sp + -16)) tp lo ENV ltac:(rewrite E16; lia) MU1' WM1 MI1) as ENV1.
  assert (ZQ1 : rw_cells usegs m1 (S + 48) (gi_priv (addr i) jdt jrs)).
  { eapply rw_cells_transport; [exact ZQ| exact MU1| exact WM1|]. unfold gi_priv, GiEnd.gi_privG. ib_disj. }
  assert (ZH1 : rw_cells usegs m1 S (zs_head ni ai ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZH| exact MU1| exact WM1|]. unfold zs_head. ib_disj. }
  (* free *)
  pose proof (FREE O [] i 7176) as FC. unfold call_contract in FC.
  eapply implM_bind.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact ENV1| reflexivity| rewrite E16; lia| exact SP16'| exact FRM]. }
  intros u s1' ms3 HP. cbv beta. unfold gz_post in HP.
  destruct HP as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                  -> & FC2 & ENV2 & FR12 & KP12 & _).
  cbv beta in ENV2. rewrite app_nil_r in ENV2, KP12.
  rewrite ret_pc_even by (unfold PC_GIE_RET2; lia).
  assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
  { apply (GzCall.rw_cells_agree usegs m1 m2 _ _ FR). intros x Hx.
    apply (L_above _ _ _ _ _ _ _ x FR12); [rewrite E16; cbn [cells_size csize Nat.add] in Hx; lia| exact I]. }
  assert (ZQ2 : rw_cells usegs m2 (S + 48) (gi_priv (addr i) jdt jrs)).
  { eapply (ib_cells_keep O S (S + 112)); [exact OWS| lia| | exact KP12| exact ZQ1].
    unfold gi_priv, GiEnd.gi_privG. cbn [cells_size csize Nat.add]. lia. }
  assert (ZH2 : rw_cells usegs m2 S (zs_head ni ai ti no ao to p1 p2)).
  { eapply (ib_cells_keep O S (S + 112)); [exact OWS| lia| | exact KP12| exact ZH1].
    unfold zs_head. cbn [cells_size csize Nat.add]. lia. }
  pose proof (L_stk _ _ _ _ _ _ _ ENV2) as STK2. rewrite E16 in STK2.
  pose proof (L_mi _ _ _ _ _ _ _ ENV2) as MI2.
  pose proof (L_frame_stk := stk_of_rw_cells usegs _ _ _ FR2).
  assert (STKF : stk usegs m2 (bv_unsigned (wz (bv_unsigned sp + -16))) (bv_unsigned sp)).
  { rewrite E16. destruct L_frame_stk as (X1 & X2 & X3). split; [lia|]. split; [lia|].
    intros a Ha. apply X3. cbn [cells_size csize Nat.add]. lia. }
  pose proof (L_frame_mono := L_mono _ _ _ _ _ sp _ [] [] FR12 ltac:(rewrite E16; lia) (fun x H => H)).
  (* the tail *)
  apply implM_ret.
  eapply evt_mono; [exact (gi_end_tail S (addr i) jdt jrs lo ra sp gp tp u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m2
                             FR2 STK2 ltac:(lia) ltac:(lia) ZQ2 ltac:(lia) SLO ltac:(lia) MI2)|].
  intros ms' (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m' & -> & MU' & WM' & MI' & STK' & ZJ).
  pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV2 ENV ltac:(rewrite E16; lia) STKF) as ENVp2.
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m2 m').
  { eapply munch_weaken; [| exact MU']. intros x [H1 H2]. destruct (ib_outside_owned O _ x OWS H2) as [HS _].
    cbn [outside]. repeat split; lia. }
  destruct (L_own _ _ _ _ _ _ _ _ ENVp2 MUo WM' MI') as [ENV' FRo].
  assert (DJs : disj_all [(lo, bv_unsigned sp)] Kx) by exact (ib_kx_stack _ _ _ _ _ _ _ Kx ENV KO).
  unfold gz_post. exists w0, w1, w2, (wz 0), c1, c2, c3, c4, c5, c6, c7, w3, w4, w5, w6, F2, fc2, m'.
  split; [reflexivity|]. split; [exact FC2|]. split; [exact ENV'|].
  split; [eapply L_trans; [eapply L_trans; [exact FR01| exact L_frame_mono]| exact FRo]|].
  split.
  { apply (GzCall.keeps_trans usegs Kx m m1 m' (GzCall.disj_all_keeps usegs _ Kx m m1 MU1 WM1 DJs)).
    apply (GzCall.keeps_trans usegs Kx m1 m2 m').
    - apply (ib_keeps_mix O (bv_unsigned sp) Kx m1 m2); [exact (ib_kx_free O (iblocks i) sp Kx KO DJi)| exact KP12|].
      intros x Hx. apply (L_above _ _ _ _ _ _ _ x FR12); [rewrite E16; lia| exact I].
    - exact (GzCall.disj_all_keeps usegs _ Kx m2 m' MU' WM' (ib_disj_cons _ _ _ DJs DJh)). }
  cbv beta.
  split; [apply bv_eq; vm_compute; reflexivity|].
  split; [| exact ZJ].
  eapply rw_cells_transport; [exact ZH2| exact MU'| exact WM'|]. unfold zs_head. ib_disj.
Qed.

End IBridge.
