(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/X_openw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 146 of its 270 lines of code are new or changed and 52 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzBH/MuslSealB.v of this fuzz target, with its module paths changed. *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Notation wz := (Z_to_bv 64).

(** A/X_openw's local [zhide]: literal [mod]s evaluated, alignment facts turned into witnesses. *)
Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

(** The sealed mkstemp's entry, seal_open's return points from its calls. *)
Definition MS_ENTRY : Z := 0xb1774.
Definition MS_RA_LEN : Z := 0xb17a0.      (* after strlen(t) *)
Definition MS_RA_CPY : Z := 0xb17f8.      (* after memset(t + 5, '0', 6) *)
Definition MS_RA_RCHR : Z := 0xb1804.     (* after strrchr(t, '/') *)
Definition E_STRRCHR : Z := 0x47394.

(** The template's six 'X's. *)
Definition XS6 : list byte := repeat (Z_to_bv 8 88) 6.

(** From __wrap_mkstemp(t) to the call of strlen(t): seal_open's 32-byte frame (s1, s0, ra saved), t and the
    suffix length 0 checked, t in s0. *)
Lemma msA_entry : forall (sp lo T : Z) (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 32 <= sp -> sp < 2^64 -> 0 < T < 2^63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte) junk,
      ms' = entry_st (wz MS_RA_LEN) (wz (sp + -32)) gp tp t0 t1 t2 (wz T) (wz 0) (wz T) (wz 0) a2 a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_strlen m'
      /\ munch [(sp - 32, sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp + -32) [CB 8 junk; C8 s1; C8 s0; C8 ra]
      /\ stk bsegs m' lo (sp + -32))
    (entry_st ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc MS_ENTRY m).
Proof.
  intros until m. intros ST LO0 LO UT HT MI.
  unfold entry_st, MS_ENTRY, MS_RA_LEN, e_strlen. pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  carve_frame 32%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 32 _ [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 step.
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with false; [cbv iota| symmetry; unfold_cond; fold_lit_ux; rewrite (unsigned_lit T) by lia;
                                     solve_cond_rec] end.
  step. step. if_false.
  step. step.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact FR| exact ST].
Qed.

(** After strlen(t) = 11: the length against the suffix plus 6, the six 'X's at t + 5 checked one by one, up to
    the call of memset(t + 5, '0', 6). *)
Lemma msA_scan : forall (sp T : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  0 < T -> T + 12 < 2^63 -> rw_cells bsegs m (T + 5) [CB 6 XS6] ->
  evt bsegs (eq (entry_st (wz MS_RA_CPY) (wz sp) gp tp t0 t1 t2 (wz T) (wz 0) (wz (T + 5)) (wz 48) (wz 6)
                   (wz (T + 11)) (wz 88) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_memset m))
    (MS (mkR (wz MS_RA_LEN) (wz sp) gp tp t0 t1 t2 (wz T) (wz 0) (wz 11) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz MS_RA_LEN) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HT0 HT XS.
  unfold entry_st, MS_RA_LEN, MS_RA_CPY, e_memset, XS6 in *.
  apply (rw_cells_split_CB bsegs _ _ [] 6 _ [] [1; 1; 1; 1; 1; 1]%nat) in XS; [| reflexivity].
  cbn [mk_CB_cells app repeat firstn skipn] in XS.
  (* the addresses the scan forms, for the stepper's unsigned rewrites *)
  assert (EUT : bv_unsigned (wz T) = T) by (apply unsigned_lit; lia).
  assert (EU11 : bv_unsigned (wz (T + 11)) = T + 11) by (apply unsigned_lit; lia).
  assert (EU5 : bv_unsigned (wz (T + 5)) = T + 5) by (apply unsigned_lit; lia).
  assert (EU6 : bv_unsigned (wz (T + 6)) = T + 6) by (apply unsigned_lit; lia).
  assert (EU7 : bv_unsigned (wz (T + 7)) = T + 7) by (apply unsigned_lit; lia).
  assert (EU8 : bv_unsigned (wz (T + 8)) = T + 8) by (apply unsigned_lit; lia).
  assert (EU9 : bv_unsigned (wz (T + 9)) = T + 9) by (apply unsigned_lit; lia).
  assert (EU10 : bv_unsigned (wz (T + 10)) = T + 10) by (apply unsigned_lit; lia).
  step. step. if_true.
  step. step. step.
  rewrite ?EU11. replace (T + 11 - 0 + -6) with (T + 5) by lia.
  do 3 step.
  do 2 step. if_false. do 3 step. if_true.
  do 2 step. if_false. do 3 step. if_true.
  do 2 step. if_false. do 3 step. if_true.
  do 2 step. if_false. do 3 step. if_true.
  do 2 step. if_false. do 3 step. if_true.
  do 2 step. if_false. do 3 step. if_false.
  do 3 step.
  apply evt_done. reflexivity.
Qed.

(** After the seal's memset: strrchr(t, '/'). *)
Lemma msA_seal : forall (sp T : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  evt bsegs (eq (entry_st (wz MS_RA_RCHR) (wz sp) gp tp t0 t1 t2 (wz T) (wz 0) (wz T) (wz 47) a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc E_STRRCHR m))
    (MS (mkR (wz MS_RA_CPY) (wz sp) gp tp t0 t1 t2 (wz T) (wz 0) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz MS_RA_CPY) fc None m (seg_rom bsegs)).
Proof.
  intros. unfold entry_st, MS_RA_CPY, MS_RA_RCHR, E_STRRCHR.
  step. step. step. apply evt_done. reflexivity.
Qed.

(** After strrchr(t, '/') = NULL (no '/' in "gzio.000000"): seal_open's frame released, and the tail call of
    open(t, O_WRONLY|O_CREAT|O_TRUNC, 0600) with the caller's ra, s0 and s1. *)
Lemma msA_tail : forall (sp lo T : Z) (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 : word) F fc (m : word -> option byte) junk,
  stk bsegs m lo (sp + -32) -> SEGTOP_A <= lo -> lo + 32 <= sp -> sp < 2^64 ->
  rw_cells bsegs m (sp + -32) [CB 8 junk; C8 s1; C8 s0; C8 ra] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => ms' = entry_st ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz T) (wz 577) (wz 384) a3 a4 a5 a6 a7
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_open m
                        /\ stk bsegs m lo sp)
    (MS (mkR (wz MS_RA_RCHR) (wz (sp + -32)) gp tp t0 t1 t2 (wz T) (wz 0) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz MS_RA_RCHR) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST LO0 LO UT FR MI.
  unfold entry_st, MS_RA_RCHR, e_open. pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  step. if_true.
  do 3 step.
  do 4 step.
  release_frame FR ST sp.
  step.
  apply evt_done. split; [reflexivity|]. replace (sp + -32 + 32) with sp in ST by lia. exact ST.
Qed.

(** musl's open(path, 577, 384) (O_WRONLY|O_CREAT|O_TRUNC, 0600), to its openat trap: B/X_openw.open_walkA's frame
    and stack canary, then O_CREAT's branch, which reads the mode from the saved variadic a2. *)
Lemma openC_walkA : forall (sp path : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6 : word) F fc (m : word -> option byte) (lo : Z) (g : word),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 128 <= sp -> sp < 2^64 ->
  ro_cells bsegs m GOT_SSP [C8 (Z_to_bv 64 SSP_GUARD)] -> ro_cells bsegs m SSP_GUARD [C8 g] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte) junk,
      ms' = MSsvc (mkR (wz 0xb8568) (wz (sp + -96)) gp tp (wz path) t1 t2 (wz 577) (wz SSP_GUARD)
                       (wz (-100)) (wz path) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (wz 0xc272c) (wz 56) fc None m' (seg_rom bsegs)
      /\ munch [(sp - 96, sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3; C8 a4; C8 a5;
                                         C8 a6; C8 a7]
      /\ stk bsegs m' lo (sp + -96))
    (entry_st ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz path) (wz 577) (wz 384) a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_open m).
Proof.
  intros until g. intros ST LO0 LO UT G1 G2 MI.
  unfold entry_st, e_open. pose proof ST as (STa & STb & _). unfold GOT_SSP, SSP_GUARD in G1, G2.
  unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp - 96, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
  carve_frame 96%nat ST.
  zhide.
  do 11 step. change (Z_to_le_bytes 8 384) with (le8 (Z_to_bv 64 384)). mem_after_store.
  do 6 step.
  step. if_true.
  (* O_CREAT's lwu reads the low word of the saved a2 (the mode): view that slot as two words *)
  lazymatch type of FR with rw_cells _ ?mm ?A [?c0; ?c1; ?c2; ?c3; ?c4; ?c5; ?c6; ?c7; ?c8; ?c9; ?c10] =>
    change (rw_cells bsegs mm A ([c0; c1; c2; c3; c4] ++ [c5] ++ [c6; c7; c8; c9; c10])) in FR end.
  apply rw_cells_app in FR as [FRa FRbc]. apply rw_cells_app in FRbc as [FRb FRc].
  cbn [cells_size csize Nat.add] in FRb, FRc.
  replace (sp + -96 + Z.of_nat 48) with (sp + -48) in FRb, FRc by lia.
  apply (rw_cells_recast _ (sp + -48) [C8 (Z_to_bv 64 384)] [C4 (Z_to_bv 64 384); C4 (Z_to_bv 64 0)]) in FRb;
    [| cbn; tauto | vm_compute; reflexivity].
  step.
  do 8 step.
  do 8 step.
  step_ecall.
  (* the slot as one doubleword again, and the frame as one cell list *)
  apply (rw_cells_recast _ (sp + -48) [C4 (Z_to_bv 64 384); C4 (Z_to_bv 64 0)] [C8 (Z_to_bv 64 384)]) in FRb;
    [| cbn; tauto | vm_compute; reflexivity].
  do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [| exact ST].
  apply (proj2 (rw_cells_app _ (sp + -96) [CB 16 _; C8 g; C8 s1; C8 s0; C8 ra] _)).
  split; [exact FRa|]. cbn [cells_size csize Nat.add].
  replace (sp + -96 + Z.of_nat 48) with (sp + -48) by lia.
  apply (proj2 (rw_cells_app _ (sp + -48) [C8 (Z_to_bv 64 384)] _)). split; [exact FRb|].
  cbn [cells_size csize Nat.add]. exact FRc.
Qed.

(** From the openat trap's success (fd) to open's return: as B/X_openw.open_walkB_ok, at mkstemp's flags (no
    O_CLOEXEC, so no fcntl). *)
Lemma openC_walkB_ok : forall (sp path fd : Z) (ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6 : word) F fc (m : word -> option byte) (lo : Z) (g : word) junk,
  stk bsegs m lo (sp + -96) -> SEGTOP_A <= lo -> lo + 128 <= sp -> sp < 2^64 -> 0 <= fd < 2^31 ->
  rw_cells bsegs m (sp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3; C8 a4; C8 a5; C8 a6;
                                 C8 a7] ->
  ro_cells bsegs m SSP_GUARD [C8 g] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 fd) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m (seg_rom bsegs))
                 /\ stk bsegs m lo sp)
    (MS (mkR (wz 0xb8568) (wz (sp + -96)) gp tp (wz path) t1 t2 (wz 577) (wz SSP_GUARD)
             (wz fd) (wz path) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xc2730) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST LO0 LO UT Hfd FR G2 MI.
  pose proof ST as (STa & STb & _). unfold SSP_GUARD in *. unfold SEGTOP_A in LO0.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -96)) = sp + -96) by (rewrite unsigned_lit by lia; lia).
  assert (EF : bv_unsigned (Z_to_bv 64 fd) = fd) by (apply unsigned_lit; lia).
  assert (ES : bv_swrap 32 (bv_unsigned (Z_to_bv 64 fd) + 0) = fd).
  { rewrite EF, Z.add_0_r. apply bv_swrap_small. change (bv_half_modulus 32) with (2^31). lia. }
  zhide.
  step. step. step. step. if_true.
  do 5 step. rewrite ES. if_true.
  do 3 step. step. if_false.
  do 6 step.
  release_frame FR ST sp.
  apply evt_done. split; [| replace (sp + -96 + 96) with sp in ST by lia; exact ST].
  rewrite ES. do 15 eexists. reflexivity.
Qed.

(** From the openat trap's failure (errno e, an implied directory's EISDIR at forced_only) to open's return of -1
    with errno set: as B/X_openw.open_walkB_err, at mkstemp's flags. *)
Lemma openC_walkB_err : forall (sp path e : Z) (ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 : word) F fc (m : word -> option byte) (lo : Z) (g errv : word) junk,
  stk bsegs m lo (sp + -96) -> SEGTOP_A <= lo -> lo + 128 <= sp -> sp < 2^64 -> 1 <= e <= 4095 ->
  rw_cells bsegs m (sp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3; C8 a4; C8 a5; C8 a6;
                                 C8 a7] ->
  ro_cells bsegs m SSP_GUARD [C8 g] -> rw_cells bsegs m (bv_unsigned tp + -164) [C4 errv] ->
  164 <= bv_unsigned tp -> bv_unsigned tp + -164 + 4 <= 0x624d58 ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))
                 /\ munch [(sp + -112, sp + -96); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m m'
                 /\ wmono bsegs m m' /\ mem_inv bsegs m'
                 /\ rw_cells bsegs m' (bv_unsigned tp + -164) [C4 (Z_to_bv 64 e)]
                 /\ stk bsegs m' lo sp)
    (MS (mkR (wz 0xb8568) (wz (sp + -96)) gp tp (wz path) t1 t2 (wz 577) (wz SSP_GUARD)
             (wz (- e)) (wz path) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xc2730) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST LO0 LO UT He FR G2 ERR TP TPB MI.
  pose proof ST as (STa & STb & _). unfold SSP_GUARD in *. unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp + -112, sp + -96); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -96)) = sp + -96) by (apply unsigned_lit; lia).
  assert (EE : bv_unsigned (Z_to_bv 64 (- e)) = 2^64 - e) by (rewrite unsigned_lit_wrap; Z.div_mod_to_equations; lia).
  assert (ES : bv_swrap 32 (2^64 - e + 0) = - e).
  { rewrite Z.add_0_r. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    replace (2^64 - e + 2^31) with ((2^31 - e) + 2^32 * 2^32) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  zhide.
  step. step. step. step. if_true.
  step. rewrite EE, ES.
  assert (EE' : bv_unsigned (Z_to_bv 64 (- e)) = 2^64 - e) by exact EE.
  do 4 step. if_false.
  carve_frame 16%nat ST.
  step. step. change (Z_to_le_bytes 8 755108) with (le8 (Z_to_bv 64 755108)). mem_after_store.
  (* __syscall_ret saves s0, which open's O_CLOEXEC test shifted: 577 << 44 *)
  step. change (Z_to_le_bytes 8 10150691347628032) with (le8 (Z_to_bv 64 10150691347628032)). mem_after_store.
  do 6 step.
  do 5 step.
  release_frame FR0 ST (sp + -96).
  do 3 step. if_false.
  do 6 step.
  release_frame FR ST sp.
  apply evt_done. eexists. split.
  { do 15 eexists. reflexivity. }
  split; [intros x Hx; apply MU; cbn [outside] in *; intuition lia|]. split; [exact WM|]. split; [exact MI|].
  rewrite EE, negw_errno in ERR by lia. replace (2^64 - (2^64 - e)) with e in ERR by lia.
  split; [exact ERR| exact ST].
Qed.
