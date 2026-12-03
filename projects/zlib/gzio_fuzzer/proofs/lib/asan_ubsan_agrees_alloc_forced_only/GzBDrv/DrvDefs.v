(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span; the recorded (KReplay) proofs of TCTX_agree and TCTX_agree_nw re-proved by tactics). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/bilateral_fuzzer/proofs/lib/K5/A02/D_trdefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 293 of its 352 lines of code are new or changed and 123 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzBDrv/DrvDefs.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_trpro X_atexit X_atx D_trwalk D_trdefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import SoLines.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require GzContractsB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Contracts.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable LIB : mem -> Prop.

(** printf("%d\n", v) at v in {0, -1}: [vprintf_emit0_icontract] with the argument cell holding v and
    GzA/SoLines' stdout form. *)
Definition vprintf_line_icontract : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (so : stdout_st) (ap : Z) (lo : Z) (v : Z) (line : list Z),
  line_ok v line ->
  a0 = Z_to_bv 64 FMT_emit -> a1 = Z_to_bv 64 ap ->
  rw_cells bsegs m ap [C8 (Z_to_bv 64 v)] ->
  ap = bv_unsigned sp + 24 ->
  so_shape_l so ->
  fd_lookup F0 (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  OUT_rep so m -> io_ssp m ->
  ART RT Σ m -> bv_unsigned sp <= rt_ceil RT Σ -> mem_inv bsegs m -> call_ok RT Σ m sp lo ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_vprintf m)))
    (evw 1 (emit_out so line))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists v' m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v' m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m' /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
          /\ OUT_rep (emit_next so line) m' /\ (ERR_rep m -> ERR_rep m'))).

(** The exit, flushing whatever lines stdout holds: [exit_contract] on [so_shape_l]. *)
Definition exit_contract_l : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (so : stdout_st) (code lo : Z),
  a0 = Z_to_bv 64 code -> 0 <= code < 256 -> tp = Z_to_bv 64 TP_A ->
  so_shape_l so ->
  fd_lookup F0 (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  OUT_rep so m -> ERR_rep m -> XENV m ->
  ART RT Σ m -> mem_inv bsegs m -> call_ok RT Σ m sp lo -> io_ssp m ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_exit m)))
    (evw 1 (so_buf so)) (EXITc fs0 code).

Definition ERRNO_FP : list (Z * Z) := GzContractsB.ERRNO_IV.

Definition fuzz_one_g (rc_of : list Z -> Fs -> Z) (fs_of : Fs -> Fs) (FSOK : Fs -> Prop) : Prop :=
  forall (Σ : rts RT) fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (d : Z) (bs : list byte) (lo : Z),
  FSOK fs0 ->
  a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 (Z.of_nat (length bs)) -> tp = Z_to_bv 64 TP_A -> ra = Z_to_bv 64 e_fuzz_ret ->
  0 < d -> Z.of_nat (length bs) < 2^26 -> bytes_at bsegs m d bs ->
  ((exists p n, In (p, n) (rt_live RT Σ) /\ p <= d /\ d + Z.of_nat (length bs) <= p + n) \/ (bs = [] /\ d = TR_EMPTY)) ->
  rt_frames RT Σ = [] -> rt_vsh RT Σ = [] -> (forall p n, In (p, n) (rt_live RT Σ) -> 0 < n) ->
  Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE_GZ <= LIVE_MAX -> FUZZ_COST <= rt_credit RT Σ ->
  (bv_unsigned s0 < bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0) ->
  LIB m -> ERR_rep m -> io_ssp m -> ART RT Σ m -> mem_inv bsegs m -> (exists v, rw_cells bsegs m ERRNO_A [C4 v]) ->
  (exists g, ro_cells bsegs m SSP_GUARD [C8 g]) ->
  stk bsegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo + FUZZ_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= rt_sp0 RT Σ ->
  cpsE bsegs (ASTA RT Σ (PMfd fds0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                       s10 s11 t3 t4 t5 t6 F fc e_fuzz m)))
    []
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' (PMfd fds0 (fs_of fs0))
         (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 (Z_to_bv 64 (rc_of (map bv_unsigned bs) fs0)) m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (LIB_FP ++ IO_FP ++ ERRNO_FP) m m' /\ LIB m'
            /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')
            /\ (exists v, rw_cells bsegs m' ERRNO_A [C4 v])) c
       /\ (forall p n, In (p, n) (rt_live RT Σ) -> In (p, n) (rt_live RT Σ'))
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ))%nat
       /\ (forall p n, In (p, n) (rt_live RT Σ') -> 0 < n)
       /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - FUZZ_COST <= rt_credit RT Σ').

End Contracts.

Section TrDefsG.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.

(** D_trdefs' [TCTX], the live chunks by membership. *)
Definition TCTXg (XE : mem -> Prop) (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned : Z) (payload : list byte)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 : word) (m : mem) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ CLX OUT_rep ERR_rep XE LIB so m
  /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 /\ tr_frame m (usp - 80) (Z_to_bv 64 RET_TR) x0 x1 x2 x3 x4 x5 x6 x7
  /\ stk bsegs m (rt_sp0 RT Σ - ASTK) (usp - 160)
  /\ usp mod 16 = 0 /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp /\ usp <= rt_sp0 RT Σ /\ 0x7fff80000000 <= rt_sp0 RT Σ
  /\ (forall p n, In (p, n) (tr_live plen owned buf cap) -> In (p, n) (rt_live RT Σ))
  /\ (forall p n, In (p, n) (rt_live RT Σ) -> 0 < n)
  /\ (plen <> 0 -> owned + plen <= buf \/ buf + cap <= owned)
  /\ rt_frames RT Σ = []
  /\ plen = Z.of_nat (length payload) /\ plen < 2^26 /\ bytes_at bsegs m d payload
  /\ (plen = 0 -> d = TR_EMPTY /\ owned = 0) /\ (0 < plen -> d = owned) /\ 0 < cap /\ usp + 16 <= USTACK_TOP
  /\ rt_vsh RT Σ = [].

Definition TLOOPg (fs : Fs) (pl : list Z) (k : Z) (so : stdout_st) (usp buf cap : Z) (x0 x1 x2 x3 x4 x5 x6 x7 : word)
    (c : config) : Prop :=
  exists (Σ : rts RT) (plen d owned : Z) (payload : list byte)
         (gp t0 t1 t2 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (eq (entry_st (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
             (Z_to_bv 64 d) (Z_to_bv 64 plen) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k)
             (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fuzz m)) c
    /\ TCTXg (XSUSP XENV XENV_FP) Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m
    /\ 1 <= k <= 4 /\ k * FUZZ_COST <= rt_credit RT Σ
    /\ Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE_GZ <= LIVE_MAX
    /\ pl = map bv_unsigned payload /\ rw_cells bsegs m IN_CB [C1 (Z_to_bv 8 1)] /\ atx2 m.

Definition TFREEg (fs : Fs) (so : stdout_st) (usp buf cap : Z) (x0 x1 x2 x3 x4 x5 x6 x7 : word) (c : config) : Prop :=
  exists (Σ : rts RT) (plen d owned : Z) (payload : list byte)
         (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (eq (entry_st (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
             (Z_to_bv 64 owned) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0)
             (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m)) c
    /\ TCTXg XENV Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m.

Lemma TCTXg_in_owned : forall XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m,
  TCTXg XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m -> plen <> 0 ->
  In (owned, plen) (rt_live RT Σ).
Proof.
  intros until m. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LVI & _) NZ.
  apply LVI. unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) NZ). left. reflexivity.
Qed.

Lemma TCTXg_in_buf : forall XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m,
  TCTXg XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m -> In (buf, cap) (rt_live RT Σ).
Proof.
  intros until m. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LVI & _).
  apply LVI. unfold tr_live. apply in_or_app. right. left. reflexivity.
Qed.


Hypothesis AF : art_facts RT.

(** compress's context gives gzio's: the exact live list gives membership, and ART gives the copy's disjointness. *)
Lemma TCTXg_of : forall XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m,
  TCTX RT OUT_rep ERR_rep LIB XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  TCTXg XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m.
Proof using AF.
  intros until m. intros HT.
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & (lk & LV & LKP) & FRS & PL & PB & BD & P0 & P1
                    & CAP0 & UT0 & VS0).
  split; [exact ART0|]. split; [exact MI0|]. split; [exact CLX0|]. split; [exact FR0|]. split; [exact TF0|].
  split; [exact ST0|]. split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|].
  split; [intros p n Hin; rewrite LV; apply in_or_app; right; exact Hin|].
  split; [exact (TCTX_live_pos RT OUT_rep ERR_rep LIB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HT)|].
  split.
  { intros NZ. apply (af_live_disj RT AF Σ m owned plen buf cap lk [(buf, cap)] ART0).
    - rewrite LV. unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) NZ). reflexivity.
    - apply in_or_app. right. left. reflexivity. }
  split; [exact FRS|]. split; [exact PL|]. split; [exact PB|]. split; [exact BD|].
  split; [exact P0|]. split; [exact P1|]. split; [exact CAP0|]. split; [exact UT0| exact VS0].
Qed.

(** tr_start's loop entry (compress's TLOOP) is gzio's at the same file system. *)
Lemma TLOOPg_of : forall fs pl k so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c,
  TLOOP RT OUT_rep ERR_rep XENV XENV_FP LIB fs pl k so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c ->
  TLOOPg fs pl k so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c.
Proof using AF.
  intros fs pl k so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c
    (Σ & plen & d & owned & payload & gp & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & s8 & s9 & s10 & s11 & t3 & t4 & t5
     & t6 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & F & fc & m & HA & HT & Hk & HCR & HLK & HM & ICB & AT).
  exists Σ, plen, d, owned, payload, gp, t0, t1, t2, a2, a3, a4, a5, a6, a7, s3, s8, s9, s10, s11, t3, t4, t5, t6.
  exists c0, c1, c2, c3, c4, c5, c6, c7, F, fc, m.
  split; [exact HA|]. split; [exact (TCTXg_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HT)|].
  split; [exact Hk|]. split; [exact HCR|].
  split; [unfold FUZZ_LIVE_GZ, LIVE_MAX, FUZZ_LEAK in *; lia|]. split; [exact HM|]. split; [exact ICB| exact AT].
Qed.

(** D_trdefs' [TCTX_agree]: the same live list. *)
Lemma TCTXg_agree : forall XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m',
  TCTXg XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  ART RT Σ' m' -> mem_inv bsegs m' -> wmono bsegs m m' -> stk bsegs m' (rt_sp0 RT Σ - ASTK) (usp - 160) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ -> rt_live RT Σ' = rt_live RT Σ -> rt_frames RT Σ' = [] ->
  CLX OUT_rep ERR_rep XE' LIB so' m' ->
  agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' ->
  agree_on (fun x => d <= x < d + plen) m m' ->
  TCTXg XE' Σ' so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m'.
Proof using AF.
  intros XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m'
    (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & LVI & LVP & DISJ & FRS & PL & PB & BD & P0 & P1 & CAP0 & UT0
     & VS0)
    ART1 MI1 WM ST1 ESP EVS ELV EFR CLX1 AGS AGD.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
  split; [apply (main_frame_agree m m' usp _ _ _ _ _ _ _ _ FR0); [eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia| exact WM]|].
  split; [apply (tr_frame_agree m m' _ _ _ _ _ _ _ _ _ _ TF0); [eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia| exact WM]|].
  rewrite ESP, ELV, EFR. split; [exact ST1|].
  split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|].
  split; [exact LVI|]. split; [exact LVP|]. split; [exact DISJ|]. split; [reflexivity|].
  split; [exact PL|]. split; [exact PB|].
  split; [apply (bytes_at_agree bsegs m m' _ _ BD); rewrite <- PL; exact AGD|].
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption| rewrite EVS; exact VS0].
Qed.

(** After a harness call: every chunk live before is live after, for gzio's harness. *)
Lemma TCTXg_call : forall XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m',
  TCTXg XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  ART RT Σ' m' -> mem_inv bsegs m' -> stk bsegs m' (rt_sp0 RT Σ - ASTK) (usp - 160) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  (forall p n, In (p, n) (rt_live RT Σ) -> In (p, n) (rt_live RT Σ')) ->
  (forall p n, In (p, n) (rt_live RT Σ') -> 0 < n) -> rt_frames RT Σ' = [] ->
  CLX OUT_rep ERR_rep XE' LIB so' m' ->
  agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' ->
  agree_on (fun x => d <= x < d + plen) m m' ->
  TCTXg XE' Σ' so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m'.
Proof using AF.
  intros XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m'
    (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & LVI & LVP & DISJ & FRS & PL & PB & BD & P0 & P1 & CAP0 & UT0
     & VS0)
    ART1 MI1 ST1 ESP EVS KEEP LVP1 EFR CLX1 AGS AGD.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
  split; [apply (main_frame_agree_nw m m' usp _ _ _ _ _ _ _ _ FR0); eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia|].
  split; [apply (tr_frame_agree_nw m m' _ _ _ _ _ _ _ _ _ _ TF0); eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia|].
  rewrite ESP, EFR. split; [exact ST1|].
  split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|].
  split; [intros p n Hin; exact (KEEP p n (LVI p n Hin))|]. split; [exact LVP1|]. split; [exact DISJ|]. split; [reflexivity|].
  split; [exact PL|]. split; [exact PB|].
  split; [apply (bytes_at_agree bsegs m m' _ _ BD); rewrite <- PL; exact AGD|].
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption| rewrite EVS; exact VS0].
Qed.

End TrDefsG.

Section TrLoopG.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_COST, CREDIT_DRV, g_read_stage in *; lia.

(** D_trdefs' [tr_enter_loop] for [TLOOPg]. *)
Lemma tr_enter_loop_g : forall (fs : Fs) (pl : list Z) (k : Z) (so : stdout_st) (Σ : rts RT) (usp buf cap plen d owned : Z)
    (payload : list byte) (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (T : TSet) (c : config),
  TCTXg RT OUT_rep ERR_rep LIB XENV Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  1 <= k <= 4 -> k * FUZZ_COST <= rt_credit RT Σ -> Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE_GZ <= LIVE_MAX ->
  pl = map bv_unsigned payload -> atx2 m ->
  ASTA RT Σ (PMfd fds0 fs)
    (eq (MS (mkR ra (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d) a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom bsegs))) c ->
  (forall c', TLOOPg RT OUT_rep ERR_rep XENV XENV_FP LIB fs pl k so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c' -> rz bsegs c' T) ->
  rz bsegs c T.
Proof using AF OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR.
  intros fs pl k so Σ usp buf cap plen d owned payload ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6
    c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 F fc m T c HT Hk HCR HLK HM HAT HA Hkont.
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & LVI & LVP & DISJ & FRS & PL & PB & BD & P0 & P1
                    & CAP0 & UT0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof XTR as (_ & XINCB & _ & INFP).
  pose proof (XINCB m (proj1 (proj2 (proj2 CLX0)))) as IC0.
  pose proof (tr_loop_top (usp - 160) ra gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d) a0 a1 a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 owned) s3 (Z_to_bv 64 k) s8 s9 s10 s11 t3 t4 t5 t6 (Z_to_bv 8 0) F fc m IC0 MI0) as W.
  lazymatch type of W with evt bsegs _ ?X =>
    assert (W' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W) end.
  clear W.
  apply (cps_realizes bsegs _ _ _ c (asta_evt RT AF Σ _ fs _ _ W') HA).
  intros cf1 Hc1. apply Hkont.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & IC1) & Hc1').
  pose proof (proj1 (XENV_img IN_CB INFP)) as CSI. pose proof (client_static_range _ CSI) as RGI.
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 160) ART0); [ul| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [| exact I]. intros Hin. apply Ha. right; left.
    replace (bv_unsigned a) with IN_CB by lia. exact CSI. }
  assert (AGX : agree_ximg m m1) by (apply (agree_ximg_of_munch _ _ _ MU1); intros x Hx Hn; cbn [outside]; split; [lia| exact I]).
  assert (CLX1 : CLX OUT_rep ERR_rep (XSUSP XENV XENV_FP) LIB so m1)
    by exact (CLX_susp OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR so m m1 _ CLX0 AGX WM1 IC1).
  assert (AGS : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [ul| exact I]. }
  assert (AGD : agree_on (fun x => d <= x < d + plen) m m1).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ]; [intros a Ha; lia|].
    assert (IN : In (owned, plen) (rt_live RT Σ)) by (eapply TCTXg_in_owned; [exact HT| exact NZ]).
    pose proof (af_live_range RT AF Σ m owned plen ART0 IN) as (R1 & R2 & R3). rewrite (P1 ltac:(lia)) in *.
    apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [| exact I]. ul. }
  assert (ST1 : stk bsegs m1 (rt_sp0 RT Σ - ASTK) (usp - 160)).
  { apply (stk_agree bsegs m m1 _ _ ST0); [| exact WM1]. apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [| exact I]. ul. }
  exists Σ, plen, d, owned, payload, gp, t0, t1, t2, a2, a3, a4, a5, a6, a7, s3, s8, s9, s10, s11.
  exists t3, t4, t5, t6, c0, c1, c2, c3, c4, c5, c6, c7, F, fc, m1.
  split; [exact Hc1'|].
  assert (AT1 : atx2 m1).
  { apply (atx2_agree m m1 HAT). apply (agree_of_munch _ _ _ _ MU1). intros x (lo & hi & Hin & Hx). cbn [outside]. split; [| exact I].
    unfold ATX_FP in Hin. unfold IN_CB. cbn in Hin. destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; lia. }
  split; [| split; [exact Hk| split; [exact HCR| split; [exact HLK| split; [exact HM| split; [exact IC1| exact AT1]]]]]].
  exact (TCTXg_agree RT OUT_rep ERR_rep LIB AF XENV (XSUSP XENV XENV_FP) Σ Σ so so usp buf cap plen d owned payload
           c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m1 HT ART1 MI1 WM1 ST1 eq_refl eq_refl eq_refl FRS CLX1 AGS AGD).
Qed.

End TrLoopG.

(* ------------------------------------------------------------------------- *)
(* errno across the harness call                                             *)
(* ------------------------------------------------------------------------- *)

Lemma outside_app_r : forall W1 W2 x, outside (W1 ++ W2) x -> outside W2 x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H; [exact H|]. cbn [app outside] in H. exact (IH W2 x (proj2 H)). Qed.

(** [ERRNO_IV] is A/D_defs' [ERRNO_A] cell (both 164 bytes below their thread pointer, the same one). *)
Lemma errno_fp_out : forall x, ~ (ERRNO_A <= x < ERRNO_A + 4) -> outside ERRNO_FP x.
Proof.
  intros x H. unfold ERRNO_FP, GzContractsB.ERRNO_IV, GzContractsB.TP_A. cbn [outside].
  unfold ERRNO_A, TP_A in H. split; [lia| exact I].
Qed.

(** What lies outside errno's cell: anything that is no driver cell, the stack, any non-static address. *)
Lemma errno_out_nd : forall x, ~ drv_cell x -> outside ERRNO_FP x.
Proof. intros x H. apply errno_fp_out. intros Hx. apply H. unfold drv_cell. left. exact Hx. Qed.

Lemma errno_out_hi : forall x, SEGTOP_A <= x -> outside ERRNO_FP x.
Proof. intros x H. apply errno_fp_out. unfold ERRNO_A, TP_A, SEGTOP_A in *. lia. Qed.

Lemma errno_out_ns : forall x, ~ (0x10000 <= x < SEGTOP_A) -> outside ERRNO_FP x.
Proof. intros x H. apply errno_fp_out. unfold ERRNO_A, TP_A, SEGTOP_A in *. lia. Qed.

Section ErrnoG.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

(** The libio clause when the call may also write errno: its cell comes from the call's post. *)
Lemma CLX_libio_e : forall so m m' live frames sp, CLX OUT_rep ERR_rep XENV LIB so m ->
  rt_pres_fp live frames sp (LIB_FP ++ IO_FP ++ ERRNO_FP) m m' -> (exists v, rw_cells bsegs m' ERRNO_A [C4 v]) ->
  LIB m' -> OUT_rep so m' -> ERR_rep m' -> CLX OUT_rep ERR_rep XENV LIB so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so m m' live frames sp (H1 & H2 & H3 & H4 & (g & SG) & _ & RS & (l & LT)) PR ER' L' O' E'.
  assert (AG : agree_on (fun x => in_ranges XENV_FP x \/ (drv_cell x /\ ~ (ERRNO_A <= x < ERRNO_A + 4))) m m').
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PR). intros x [Hx|[Hx Hne]].
    - destruct (XENV_img x Hx) as (X1 & X2 & X3 & X4).
      split; [right; left; exact X1|].
      apply outside_app_alib; [exact X4| apply outside_app_alib; [exact X3| exact (errno_out_nd x X2)]].
    - split; [right; left; exact (drv_cell_static x Hx)|].
      apply outside_app_alib; [exact (drv_cell_not_lib x Hx)|]. apply outside_app_alib.
      + apply outside_of_not_in_ranges'. intros Hin. exact (proj1 (proj2 (IO_img x Hin)) Hx).
      + exact (errno_fp_out x Hne). }
  split; [exact O'|]. split; [exact E'|].
  split; [apply (XENV_loc m m' H3); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; left; exact Hx]|].
  split; [exact L'|].
  assert (AGD : forall lo n, (forall x, lo <= x < lo + n -> drv_cell x /\ ~ (ERRNO_A <= x < ERRNO_A + 4)) ->
                             agree_on (fun x => lo <= x < lo + n) m m').
  { intros lo n Hd. eapply agree_sub; [exact AG|]. intros x Hx. right. exact (Hd x Hx). }
  unfold drv_cell in AGD.
  split; [exists g; apply (ro_cells_agree bsegs m m' _ _ SG); apply AGD; cbn;
          unfold ERRNO_A, TP_A, SSP_GUARD, g_read_stage, TR_INIT in *; lia|].
  split; [exact ER'|].
  split; [apply (stk_agree_nw bsegs m m' _ _ RS); eapply agree_sub;
          [apply (AGD g_read_stage 65536); unfold ERRNO_A, TP_A, SSP_GUARD, g_read_stage, TR_INIT in *; lia| cbv beta; lia]|].
  exists l. apply (rw_cells_agree_nw bsegs m m' _ _ LT); apply AGD; cbn;
    unfold ERRNO_A, TP_A, SSP_GUARD, g_read_stage, TR_INIT in *; lia.
Qed.

End ErrnoG.
