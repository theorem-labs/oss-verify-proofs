(** * MgU.GzI.IBridgeMU — inflateInit2_ / inflateEnd's call contracts ([GzR.GzReadCalls]) through the instance
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    [MgU/GzI/IBridgeMU, zlib 1.4:        2026-11-12.  GzI/IBridge (union u5's 1.4 text) ported to minigzip's UBSan
     image MU by                       , the rules of        's                      (psegs -> usegs, MU's
     pcs and addresses, the image bound 0x42000, the MU stream relation GzI/IInstRU / IInstRUi for
     IInstRS / IInstRSi); hand edits for UBSan's checks are marked (* MU: *).]
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    [iinit2_spec] and [iend_spec] at [GzI.IInstance]'s stream relation ([zri]: the light inflate
    representation [GzI.GiEndMU.gi_rep]) and model functions ([gi_init2_of], [gi_end_of]), over the abstract
    [env] / [frame] and the gz layer's malloc / free contracts ([Gz.GzCallees]), from GiInit2 / GiEnd's
    machine segments:
    - [iinit2_spec_ok]: [GiInit2MU.gi2_to_malloc] (the entry, the checks, the stream's msg / zalloc / zfree /
      opaque, zcalloc's tail call of malloc(7176) at zlib 1.4), the malloc contract, then [GiInit2MU.gi2_block] (the
      state set up, inflateReset2 at windowBits 31, Z_OK) or [gi2_null] (Z_MEM_ERROR);
    - [iend_spec_ok]: [GiEndMU.gi_end_to_free] (the checks, up to zfree), zcfree's jump to free
      ([GiCallsMU.gi_zcfree_step]), the free contract, then [GiEndMU.gi_end_tail] (strm->state = NULL, Z_OK).
    Around each callee the frame is pushed and popped with the env laws ([law_push] / [law_pop]); the writes
    to the stream and the new block are owned writes ([law_own_write]).

    [MgU/GzI/IBridgeMU:        , H-ubsan U5 (a) (ii), 2026-11-04.  GzI/IBridge ported to minigzip's UBSan image MU
     by                      (psegs -> usegs, MU's pcs and addresses, the image bound 0x42000, pc-inflate's
     MU stream relation GzI/IInstRU / IInstRUi for IInstRS / IInstRSi); hand edits for UBSan's checks are
     marked (* MU: *).  NEW.] *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require InitMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiKitMU GiReset2MU GiInit2MU GiEndMU GiCallsMU.
(* MU: IInstance (the light model) is not imported: its two contracts are cut below. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** [GiCallsMU.disj] (local to that file's section). *)
Ltac ib_disj := cbn [disjoint_from cells_size csize Nat.add fst snd]; repeat split; try exact I; lia.

(** [Malloc.Malloc_ifaceP.rw_cells_app] and [GiCallsMU.gi_recast] without the [Ceiling] those files' sections carry. *)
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

Lemma ib_recast : forall m A (junk : list byte),
  rw_cells usegs m A [CB (Z.to_nat 7160) junk] ->
  exists v0 v8 v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v72 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144
         vT vwas padT,
    rw_cells usegs m A (gi_rawA v0 v8 v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v72 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144)
    /\ rw_cells usegs m (A + 7144) [C8 vT; C4 vwas; CB 4 padT].
Proof.
  intros m A junk H.
  apply (rw_cells_split_CB usegs m A [] (Z.to_nat 7160) junk []
           [8;4;4;4;4;8;8;8;8;4;4;8;8;8;4;4;4;4;8;8;4;4;4;4;4;4;8;6992;8;4;4]%nat) in H; [|reflexivity].
  cbn [app mk_CB_cells] in H.
  cb_conv H 0%nat. cb_conv H 1%nat. cb_conv H 2%nat. cb_conv H 3%nat. cb_conv H 4%nat. cb_conv H 5%nat. cb_conv H 6%nat.
  cb_conv H 7%nat. cb_conv H 8%nat. cb_conv H 9%nat. cb_conv H 10%nat. cb_conv H 11%nat. cb_conv H 12%nat. cb_conv H 13%nat.
  cb_conv H 14%nat. cb_conv H 15%nat. cb_conv H 16%nat. cb_conv H 17%nat. cb_conv H 18%nat. cb_conv H 19%nat. cb_conv H 20%nat.
  cb_conv H 21%nat. cb_conv H 22%nat. cb_conv H 23%nat. cb_conv H 24%nat. cb_conv H 25%nat. cb_conv H 26%nat.
  cb_conv H 28%nat. cb_conv H 29%nat.
  rewrite <- (cfirstn_cskipn 27) in H. apply ib_rw_cells_app in H. destruct H as [H1 H2]. cbv [cfirstn cskipn] in H1, H2.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2.
  rewrite <- (cfirstn_cskipn 1) in H2. apply ib_rw_cells_app in H2. destruct H2 as [_ H3]. cbv [cfirstn cskipn] in H3.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H3.
  replace (A + 152 + 6992) with (A + 7144) in H3 by lia.
  do 30 eexists. split; [unfold gi_rawA; exact H1| exact H3].
Qed.

(* 1.3.1's [ib_got] (the GOT slots at 0x2cce8 inflateInit2_ read zcalloc / zcfree from) is gone: zlib 1.4's
   inflateInit2_ computes both addresses pc-relative, and 0x2cce8 lies in no segment of the 1.4 image. *)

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
Hypothesis L_img : law_heap_img addr env 0x10000 (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_lo : law_lo_img env (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_sp : law_sp_bound env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
(** the instance's model functions and stack budgets *)
(* MU: GINIT / GEND (the light model's functions) cut with the two contracts that read them. *)
Hypothesis STK_INIT : 128 <= init2_stack /\ 32 + cstack_of CMalloc <= init2_stack.
Hypothesis STK_END : 32 <= end_stack /\ 16 + cstack_of CFree <= end_stack.

(** What an owned allocation covers: it misses the image and lies below the free stack. *)
Lemma ib_owned_bounds : forall c s m O sp tp lo a b, env c s m O sp tp lo -> owned_in addr O [(a, b)] ->
  (b <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= a) /\ b <= lo.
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

(* MU: iinit2_spec_ok cut: the light model's contract; the IRealS chain uses only this file's ib_* helpers *)
(* ------------------------------------------------------------------------- *)
(* inflateEnd                                                                *)
(* ------------------------------------------------------------------------- *)

(* MU: iend_spec_ok cut: the light model's contract; the IRealS chain uses only this file's ib_* helpers *)
End IBridge.
