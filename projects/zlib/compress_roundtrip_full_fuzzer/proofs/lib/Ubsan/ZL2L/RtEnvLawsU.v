(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-port (       ): ZL2L/RtEnvLaws.v                                  -> ZL2L/RtEnvLawsU.v *)
(** * ZL2L.RtEnvLawsU — GzEnvLaws' [env_laws] for zlib-98kb's round-trip harness instance (RtEnvLXU r1's [rt_frame] /
      [rt_client]) at [rt_envS], r1's [rt_env] with the stack order [lo <= sp] added (            ,           ;
               ).  NEW.

    r1's [rt_env] has no [lo <= sp] (gzio's genv has it, GzEnv's LOSP), and without it [law_own_write],
    [law_client_sep] and [law_client_write] are false (an env whose sp lies below an owned block:                    ).
    [rt_envS] adds that one conjunct; if RtEnvLXU r2 takes the text [(exists errv, lx_env ..) /\ lo <= bv_unsigned sp],
    [rt_envS] is r2's [rt_env] by definition.

    [rt_env_lawsS]: env_laws psegs raddr rt_envS rt_frame rt_client, after live GzInst/GzEnv's [g_env_laws], with
    W5P/P/Zh_kit's [lx_env_munch] / [lx_env_sp] / [lx_env_blocks] for the env and its [lx_pres_*] lemmas for the
    frame.  [call_envS] lifts any callee contract at r1's [rt_env] to [rt_envS] (sp and lo are kept), so RtHeapCU's
    malloc / free move over ([rt_malloc_okS], [rt_free_okS]); RtLibcCU's four libc contracts are generic in the env
    and close from [rt_env_lawsS].

    r1 (      ): re-pointed to           's RtEnvLXU r2 (        ), whose [rt_env] is the text above.  [rt_envS] is
    now only a name for r2's [rt_env] (a parsing notation, so every statement here is at [rt_env] itself);
    [rt_env1] names the first conjunct (r1's body) for the helper lemmas; [call_envS] is the identity.

    r2 (          ,           ,           s1): over RtEnvLXU r3, whose [rt_client] has a third case, an empty range
    in the image's static data (the empty payload).  [r_client_sep]: heap blocks lie below         or at or above
    GLOBALS_TOP, so they are apart from it.  [r_client_write]: a write to an empty range is a write to nothing
    ([munch_weaken] to the empty footprint).  The statements are unchanged. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec ubsan_halts.Lib.Ceiling ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface ubsan_halts.Malloc.CeilWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2L.RtHeapCU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation psegs := RtImageU.rtu_psegs.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].

(** RtEnvLXU r2's env (r1's body with the stack order) *)
Notation rt_envS := RtEnvLXU.rt_env (only parsing).

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** r2's first conjunct: r1's body *)
Definition rt_env1 (c : rt_cl) (s : PState) (m : mem) (O : list (rgptr * Z)) (sp tp : word) (lo : Z) : Prop :=
  exists errv : word, lx_env m s (map rblk O) (rc_lb c) sp tp (rc_b c) lo errv (rc_canary c).

(* ------------------------------------------------------------------------- *)
(* Facts about the definitions                                               *)
(* ------------------------------------------------------------------------- *)

Lemma fp_of_rblk : forall (O : list (rgptr * Z)) iv, In iv (fp_of raddr O) ->
  exists b, In b (map rblk O) /\ iv = (blk_addr b, blk_addr b + blk_size b).
Proof.
  intros O iv H. unfold fp_of in *. apply in_map_iff in H as ([[bp A] n] & <- & HIn).
  exists (rblk ((bp, A), n)). split; [apply in_map; exact HIn| reflexivity].
Qed.

(** Every block the heap holds (the harness's and the caller's) lies below [lo] and outside the image. *)
Lemma rt_block : forall c s m O sp tp lo b, rt_env1 c s m O sp tp lo -> In b (map rblk O ++ rc_lb c) ->
  0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= lo
  /\ (blk_addr b + blk_size b <= 0x10000 \/ 0x40000 <= blk_addr b).
Proof.
  intros c s m O sp tp lo b (errv & HP & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _) Hb.
  destruct (RHEAP_block_range_proof _ _ _ _ HP Hb) as (H1 & _ & H3 & H4 & H5). lia.
Qed.

(** The harness's blocks and the caller's are apart. *)
Lemma rt_sep : forall c s m O sp tp lo b1 b2, rt_env1 c s m O sp tp lo -> In b1 (map rblk O) -> In b2 (rc_lb c) ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
Proof.
  intros c s m O sp tp lo b1 b2 (errv & HP & _) H1 H2.
  apply (RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; left; exact H1| apply in_or_app; right; exact H2|].
  pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
  intros Eq. revert ND. apply (in_map blk_id) in H1, H2. rewrite Eq in H1. clear - H1 H2.
  induction (map blk_id (map rblk O)) as [|x l IH]; [contradiction|]. cbn [app]. intros ND.
  inversion ND as [|? ? NI ND']; subst.
  destruct H1 as [->|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH H1 ND')].
Qed.

Lemma outside_of_forall_r : forall W a, (forall iv, In iv W -> ~ (fst iv <= a < snd iv)) -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; [exact I|]. cbn. split.
  - exact (H (l, h) (or_introl eq_refl)).
  - apply IH. intros iv Hiv. apply H. right. exact Hiv.
Qed.

Lemma outside_rin : forall W a, outside W a <-> ~ rin_ivs W a.
Proof.
  induction W as [|[l h] W IH]; intros a; cbn [outside rin_ivs fst snd]; [tauto|].
  rewrite IH. tauto.
Qed.

Lemma rin_dec : forall W a, rin_ivs W a \/ ~ rin_ivs W a.
Proof.
  induction W as [|[l h] W IH]; intros a; cbn [rin_ivs fst snd]; [right; tauto|].
  destruct (Z_le_gt_dec l a), (Z_lt_ge_dec a h); try (left; left; lia).
  all: destruct (IH a); [left; right; assumption| right; intros [K|K]; [lia| contradiction]].
Qed.

Lemma psegs_w_r_rt : forallb (fun seg => negb (seg_writable seg) || seg_readable seg) psegs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma find_segment_in_r : forall segs a n seg, find_segment segs a n = Some seg -> In seg segs.
Proof.
  induction segs as [|s0 segs IH]; intros a n seg H; cbn in H; [discriminate|].
  destruct (_ && _); [injection H as <-; left; reflexivity| right; eapply IH; eassumption].
Qed.

Lemma wview_mrd_r : forall (m : mem) a, wview psegs m a <> None -> exists b, mrd psegs m a = Some b.
Proof.
  intros m a H. unfold wview, mrd in *. destruct (m a) as [b|]; [exists b; reflexivity|].
  unfold seg_rom, memory_read.
  destruct (find_segment psegs (bv_unsigned a) 1) as [seg|] eqn:FS; [| contradiction].
  change (Z.of_N 1) with 1. rewrite FS.
  pose proof (find_segment_in_r _ _ _ _ FS) as IN.
  pose proof psegs_w_r_rt as W. rewrite forallb_forall in W. specialize (W seg IN).
  destruct (seg_writable seg) eqn:SW; [| contradiction]. cbn in W. rewrite W.
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at _ _) as [b|]; [| contradiction]. exists b. reflexivity.
Qed.

Lemma stk_wmono_r : forall (m m' : mem) lo hi, stk psegs m lo hi -> wmono psegs m m' -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [Hw _]. pose proof (W _ Hw) as Hw'. split; [exact Hw'| exact (wview_mrd_r m' _ Hw')].
Qed.

(** The harness's writes: inside its allocations or the free stack. *)
Lemma rt_own : forall c s m m' O sp sp' tp lo,
  rt_envS c s m O sp tp lo -> lo <= bv_unsigned sp' <= bv_unsigned sp ->
  munch ((lo, bv_unsigned sp) :: fp_of raddr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  rt_envS c s m' O sp' tp lo.
Proof.
  intros c s m m' O sp sp' tp lo [E LOSP] Hsp MU WM MI'. pose proof E as (errv & ENV).
  pose proof ENV as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  split; [| lia]. exists errv.
  eapply lx_env_munch; [exact RHEAP_frame_proof| exact ENV| exact MU| exact WM| exact MI'| | | |].
  - destruct (stk_split psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
    exact (stk_wmono_r _ _ _ _ ST1 WM).
  - lia.
  - constructor; [left; cbn [fst]; exact LOC|].
    apply Forall_forall. intros iv Hiv. destruct (fp_of_rblk O iv Hiv) as (b & Hb & ->). right; right.
    exists b. split; [apply in_or_app; left; exact Hb| cbn [fst snd]; lia].
  - intros a Ha. cbn [outside]. split.
    + lia.
    + apply outside_of_forall_r. intros iv Hiv. destruct (fp_of_rblk O iv Hiv) as (b & Hb & ->). cbn [fst snd].
      destruct (rt_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2). lia.
Qed.

(** A byte the frame keeps is outside the harness's writes. *)
Lemma rt_client_own : forall c s m O sp tp lo a, rt_envS c s m O sp tp lo ->
  lx_client (rc_lb c) (bv_unsigned sp) [] a -> outside ((lo, bv_unsigned sp) :: fp_of raddr O) a.
Proof.
  intros c s m O sp tp lo a [E LOSP] (_ & Hc).
  pose proof E as (errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _). cbn [outside]. split.
  - destruct Hc as [Hc|[(b & Hb & Hab)|Hs]]; [lia| |lia].
    destruct (rt_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & _). lia.
  - apply outside_of_forall_r. intros iv Hiv. destruct (fp_of_rblk O iv Hiv) as (b1 & Hb1 & ->). cbn [fst snd].
    destruct (rt_block c s m O sp tp lo b1 E ltac:(apply in_or_app; left; exact Hb1)) as (_ & _ & K1 & K2).
    destruct Hc as [Hc|[(b2 & Hb2 & Hab)|Hs]].
    + lia.
    + destruct (rt_sep c s m O sp tp lo b1 b2 E Hb1 Hb2); lia.
    + lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Env laws                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma r_mem_inv : law_mem_inv psegs rt_envS.
Proof. intros c s m O sp tp lo ((errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI) & _). exact MI. Qed.

Lemma r_stk : law_stk psegs rt_envS.
Proof. intros c s m O sp tp lo ((errv & _ & _ & _ & _ & _ & _ & _ & _ & ST & _) & _). exact ST. Qed.

Lemma r_stack_sep : law_stack_sep raddr rt_envS.
Proof.
  intros c s m O sp tp lo [E _]. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_rblk O iv Hiv) as (b & Hb & ->). cbn [fst snd]. left.
  destruct (rt_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K & _). exact K.
Qed.

Lemma r_perm : law_perm rt_envS.
Proof.
  intros c s m O O' sp tp lo P [(errv & ENV) L]. split; [| exact L]. exists errv.
  pose proof ENV as (HP & _). eapply lx_env_blocks; [exact ENV|].
  eapply RHEAP_perm; [exact HP|]. apply Permutation_app_tail. apply Permutation_map. exact P.
Qed.

Lemma r_own_write : law_own_write psegs raddr rt_envS rt_frame.
Proof.
  intros c s m m' O sp tp lo E MU WM MI'. pose proof E as [_ LOSP].
  split; [eapply rt_own; [exact E| lia| exact MU| exact WM| exact MI']|].
  split; [| split; reflexivity].
  eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a Hc. exact (rt_client_own c s m O sp tp lo a E Hc).
Qed.

Lemma r_push : law_push psegs raddr rt_envS.
Proof. intros c s m m' O sp sp' tp lo E Hsp MU WM MI'. exact (rt_own c s m m' O sp sp' tp lo E Hsp MU WM MI'). Qed.

Lemma r_pop : law_pop psegs rt_envS.
Proof.
  intros c s m O sp sp' tp lo s0 m0 O0 [(errv & ENV) L1] [(errv0 & ENV0) L0] Hsp STK.
  pose proof ENV as (_ & _ & _ & _ & _ & _ & _ & _ & ST & _).
  pose proof ENV0 as (_ & _ & _ & _ & _ & _ & SPB0 & _).
  split; [| exact L0]. exists errv.
  eapply lx_env_sp; [exact ENV| exact (stk_merge psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST STK ltac:(lia))|].
  exact SPB0.
Qed.

Lemma r_frame_local : law_frame_local psegs rt_envS rt_frame.
Proof.
  intros c s m m' sp X lo' MU WM (O & tp & lo & [E _] & Hlo).
  pose proof E as (errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
  split; [| split; reflexivity].
  eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a (_ & Hc). cbn [outside]. split; [| exact I].
  destruct Hc as [Hc|[(b & Hb & Hab)|Hs]]; [lia| |lia].
  destruct (rt_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & _). lia.
Qed.

Lemma r_frame_refl : law_frame_refl rt_frame.
Proof.
  intros c s m sp X. split; [intros a _ _; split; [reflexivity| exact (fun H => H)]|]. split; reflexivity.
Qed.

Lemma r_frame_trans : law_frame_trans rt_frame.
Proof.
  intros c s1 s2 s3 m1 m2 m3 sp X (P1 & S1 & A1) (P2 & S2 & A2).
  split; [exact (lx_pres_trans _ _ _ _ _ _ P1 P2)| split; congruence].
Qed.

Lemma r_frame_mono : law_frame_mono rt_frame.
Proof.
  intros c s s' m m' sp sp' X X' (P & S & A) Hsp HX. split; [| exact (conj S A)].
  eapply lx_pres_weaken; [exact P| exact Hsp| intros b Hb; exact Hb|].
  intros a Ha. destruct (rin_dec X' a) as [H|H]; [exact H|]. exfalso.
  apply (proj1 (outside_rin X a) (HX a (proj2 (outside_rin X' a) H))). exact Ha.
Qed.

Lemma r_frame_above : law_frame_above rt_frame.
Proof.
  intros c s s' m m' sp X x (P & _) Hsp Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. change (Z.of_N 64) with 64 in R.
  destruct (P (bv_unsigned x) ltac:(lia) (conj (proj1 (outside_rin X _) Ho) (or_introl Hsp))) as [Ex _].
  unfold wa in Ex. rewrite Z_to_bv_bv_unsigned in Ex. exact Ex.
Qed.

Lemma r_client_sep : law_client_sep raddr rt_envS rt_client.
Proof.
  intros c s m O sp tp lo A n [E LOSP] Hc. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_rblk O iv Hiv) as (b1 & Hb1 & ->). cbn [fst snd].
  destruct (rt_block c s m O sp tp lo b1 E ltac:(apply in_or_app; left; exact Hb1)) as (_ & _ & K1 & K2).
  destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|(E0 & H1 & H2)]].
  - right. lia.
  - destruct (rt_sep c s m O sp tp lo b1 b2 E Hb1 Hb2); [right| left]; lia.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.STATIC_SPLIT,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.GLOBALS_TOP in H1, H2. subst n. lia.
Qed.

Lemma r_client_write : law_client_write psegs rt_envS rt_frame rt_client.
Proof.
  intros c s m m' O sp tp lo A n [E LOSP] Hc MU WM MI'. pose proof E as (errv & ENV).
  pose proof ENV as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  assert (Hc' : ((bv_unsigned sp <= A /\ A + n <= rc_b c)
                 \/ (exists b, In b (rc_lb c) /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b))
                \/ (n = 0 /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.STATIC_SPLIT <= A
                    /\ A < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.GLOBALS_TOP))
    by (destruct Hc as [H|[H|H]]; [left; left| left; right| right]; exact H).
  clear Hc. destruct Hc' as [Hc|(E0 & H1 & H2)].
  2: { (* r2: an empty range, nothing is written *)
       subst n.
       assert (MU0 : munch [] m m').
       { eapply munch_weaken; [| exact MU]. intros x _. cbn [outside]. split; [lia| exact I]. }
       split.
       - split; [| exact LOSP]. exists errv.
         eapply lx_env_munch; [exact RHEAP_frame_proof| exact ENV| exact MU0| exact WM| exact MI'
                              | exact (stk_wmono_r _ _ _ _ ST WM)| exact SPB| constructor|].
         intros a _. cbn [outside]. exact I.
       - split; [| split; reflexivity].
         eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a (Hx & _). exact (proj2 (outside_rin _ a) Hx). }
  split.
  - split; [| exact LOSP]. exists errv.
    eapply lx_env_munch; [exact RHEAP_frame_proof| exact ENV| exact MU| exact WM| exact MI'
                         | exact (stk_wmono_r _ _ _ _ ST WM)| exact SPB| |].
    + constructor; [| constructor]. unfold rclient_write_ok. cbn [fst snd].
      destruct Hc as [[H1 H2]|(b2 & Hb2 & H1 & H2)].
      * left. lia.
      * right; right. exists b2. split; [apply in_or_app; right; exact Hb2| lia].
    + intros a Ha. cbn [outside]. split; [| exact I].
      destruct Hc as [[H1 H2]|(b2 & Hb2 & H1 & H2)].
      * lia.
      * destruct (rt_block c s m O sp tp lo b2 E ltac:(apply in_or_app; right; exact Hb2)) as (_ & _ & K1 & K2).
        lia.
  - split; [| split; reflexivity].
    eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a (Hx & _). exact (proj2 (outside_rin _ a) Hx).
Qed.

(** [GzEnvLaws.env_laws], all of it (RtM2Whole's [LAWS]) at [rt_envS]. *)
Theorem rt_env_lawsS : env_laws psegs raddr rt_envS rt_frame rt_client.
Proof.
  exact (conj r_mem_inv (conj r_stk (conj r_stack_sep (conj r_perm (conj r_own_write (conj r_push (conj r_pop
           (conj r_frame_local (conj r_frame_refl (conj r_frame_trans (conj r_frame_mono (conj r_frame_above
           (conj r_client_sep r_client_write))))))))))))).
Qed.

(* ------------------------------------------------------------------------- *)
(* Callee contracts at rt_envS                                               *)
(* ------------------------------------------------------------------------- *)

(** r1: with RtEnvLXU r2, [rt_envS] is [rt_env], so this is the identity (kept for the name). *)
Lemma call_envS : forall {A : Type} (pc stk : Z) (O : list (rgptr * Z)) (act : M PState A) (X K : list (Z * Z))
    (O' : A -> list (rgptr * Z)) pre (R : A -> PState -> mem -> word -> Prop),
  call_contract psegs rt_env rt_frame pc stk O act X K O' pre R ->
  call_contract psegs rt_envS rt_frame pc stk O act X K O' pre R.
Proof. intros A pc stk O act X K O' pre R H. exact H. Qed.

Variable e : rt_eff (@M PState) rgptr.
Hypothesis E_MALLOC : forall n, e_malloc e n = RtHeapCU.r_malloc n.
Hypothesis E_FREE : forall p, e_free e p = RtHeapCU.r_free p.
Variable cstk : rt_callee -> Z.
Hypothesis CSTK_MALLOC : RMALLOC_STACK <= cstk RCMalloc.
Hypothesis CSTK_FREE : RFREE_STACK <= cstk RCFree.

(*         (      ): RtHeapCU's NAMED SLOT (W5U/MallocU covers n < 2^32 only; note-1719 addendum) *)
Hypothesis RMALLOC62 : RtHeapCU.rmalloc_stmt62.
Theorem rt_malloc_okS : rt_malloc_spec e raddr rt_envS rt_frame cstk.
Proof. exact (RtHeapCU.rt_malloc_ok e E_MALLOC cstk CSTK_MALLOC RMALLOC62). Qed.

Theorem rt_free_okS : rt_free_spec e raddr rt_envS rt_frame cstk.
Proof. exact (RtHeapCU.rt_free_ok e E_FREE cstk CSTK_FREE). Qed.

End WithCeiling.
