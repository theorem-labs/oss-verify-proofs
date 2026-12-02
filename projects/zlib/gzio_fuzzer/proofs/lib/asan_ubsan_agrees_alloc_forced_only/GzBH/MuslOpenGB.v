(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/X_openw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 171 of its 268 lines of code are new or changed and 79 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzBH/MuslOpenGB.v of this fuzz target, with its module paths changed. *)
                                                  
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

(** A store of a literal doubleword: its bytes as [le8] of the word, then the memory after it. *)
Local Ltac st_lit :=
  lazymatch goal with |- context [Z_to_le_bytes 8 ?v] => change (Z_to_le_bytes 8 v) with (le8 (Z_to_bv 64 v)) end;
  mem_after_store.

(* ------------------------------------------------------------------------- *)
(* The flag words                                                            *)
(* ------------------------------------------------------------------------- *)

(** gz_oflag's twenty words: read, write (O_TRUNC) and append, each with O_EXCL ('x', not for read) and O_CLOEXEC
    ('e') or not, all with O_LARGEFILE; 1.4 adds O_NONBLOCK ('N', 2048) to each. The four read words come first
    (openG_walkA's no-O_CREAT arm), then the eight create words, then their eight O_NONBLOCK twins. musl's open
    does not branch on O_NONBLOCK, and the lps's open ignores it (Open.open_ignored_flags). *)
Definition GZ_OPEN_WORDS : list Z :=
  [32768; 557056; 34816; 559104;
   33345; 33473; 557633; 557761; 33857; 33985; 558145; 558273;
   35393; 35521; 559681; 559809; 35905; 36033; 560193; 560321].

(** The mode register at the trap: the saved a2 (438) under O_CREAT, 0 otherwise. *)
Definition omode (fl : Z) : Z := if Z.land fl 64 =? 0 then 0 else 438.

(** O_CLOEXEC: musl's fcntl after a successful open. *)
Definition ocl (fl : Z) : bool := negb (Z.land fl 524288 =? 0).

(** musl's fd test on the raw answer (bit 31), and the fd it hands fcntl (the low 31 bits). *)
Lemma fd_bit31A : forall v, 3 <= v <= 4096 -> Z.land v 2147483648 = 0 /\ Z.land v 2147483647 = v.
Proof.
  intros v Hv.
  assert (Hall : forallb (fun k => Z.eqb (Z.land k 2147483648) 0 && Z.eqb (Z.land k 2147483647) k)
                   (map Z.of_nat (seq 3 4094)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In v (map Z.of_nat (seq 3 4094))).
  { apply in_map_iff. exists (Z.to_nat v). split; [lia|]. apply in_seq. lia. }
  specialize (Hall v Hk). apply andb_prop in Hall as [H1 H2]. apply Z.eqb_eq in H1, H2. auto.
Qed.

Lemma errno_bit31A : forall e, 1 <= e <= 4095 -> Z.land (2^64 - e) 2147483648 = 2147483648.
Proof.
  intros e He.
  assert (Hall : forallb (fun k => Z.eqb (Z.land (2^64 - k) 2147483648) 2147483648)
                   (map Z.of_nat (seq 1 4095)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall. apply Z.eqb_eq. apply Hall. apply in_map_iff.
  exists (Z.to_nat e). split; [lia|]. apply in_seq. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* To the openat trap                                                        *)
(* ------------------------------------------------------------------------- *)

(** open(path, fl, 438) to its openat trap, at every word: the frame and canary, the variadic registers saved, the
    mode read under O_CREAT, then __syscall_cp. *)
Lemma openG_walkA : forall (fl sp path : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6 : word) F fc (m : word -> option byte) (lo : Z) (g : word),
  In fl GZ_OPEN_WORDS ->
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 128 <= sp -> sp < 2^64 ->
  ro_cells bsegs m GOT_SSP [C8 (Z_to_bv 64 SSP_GUARD)] -> ro_cells bsegs m SSP_GUARD [C8 g] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte) junk,
      ms' = MSsvc (mkR (wz 0xb8568) (wz (sp + -96)) gp tp (wz path) t1 t2 (wz fl) (wz SSP_GUARD)
                       (wz (-100)) (wz path) (wz fl) (wz (omode fl)) (wz 0) (wz 0) (wz 0) (wz 56)
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (wz 0xc272c) (wz 56) fc None m' (seg_rom bsegs)
      /\ munch [(sp - 96, sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 438); C8 a3; C8 a4; C8 a5;
                                         C8 a6; C8 a7]
      /\ stk bsegs m' lo (sp + -96))
    (entry_st ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz path) (wz fl) (wz 438) a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_open m).
Proof.
  intros until g. intros Hfl ST LO0 LO UT G1 G2 MI.
  unfold entry_st, e_open. pose proof ST as (STa & STb & _). unfold GOT_SSP, SSP_GUARD in G1, G2.
  unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp - 96, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
  carve_frame 96%nat ST.
  zhide.
  do 11 step. st_lit.
  do 6 step.
  cbn [GZ_OPEN_WORDS In] in Hfl.
  repeat destruct Hfl as [<- | Hfl]; [ .. | contradiction ].
  (* the read words: no O_CREAT, no O_TMPFILE, mode 0 *)
  1-4: step; if_false; do 3 step; if_false; do 10 step; do 8 step; step_ecall;
       do 2 eexists; split; [reflexivity|];
       split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [exact FR| exact ST].
  (* the create words: O_CREAT's lwu reads the low word of the saved a2 (the mode): view that slot as two words *)
  all: step; if_true;
    lazymatch type of FR with rw_cells _ ?mm ?A [?c0; ?c1; ?c2; ?c3; ?c4; ?c5; ?c6; ?c7; ?c8; ?c9; ?c10] =>
      change (rw_cells bsegs mm A ([c0; c1; c2; c3; c4] ++ [c5] ++ [c6; c7; c8; c9; c10])) in FR end;
    apply rw_cells_app in FR as [FRa FRbc]; apply rw_cells_app in FRbc as [FRb FRc];
    cbn [cells_size csize Nat.add] in FRb, FRc;
    replace (sp + -96 + Z.of_nat 48) with (sp + -48) in FRb, FRc by lia;
    apply (rw_cells_recast _ (sp + -48) [C8 (Z_to_bv 64 438)] [C4 (Z_to_bv 64 438); C4 (Z_to_bv 64 0)]) in FRb;
      [| cbn; tauto | vm_compute; reflexivity].
  all: step; do 8 step; do 8 step; step_ecall.
  (* the slot as one doubleword again, and the frame as one cell list *)
  all: apply (rw_cells_recast _ (sp + -48) [C4 (Z_to_bv 64 438); C4 (Z_to_bv 64 0)] [C8 (Z_to_bv 64 438)]) in FRb;
         [| cbn; tauto | vm_compute; reflexivity].
  all: do 2 eexists; split; [reflexivity|];
    split; [exact MU|]; split; [exact WM|]; split; [exact MI|];
    split; [| exact ST];
    apply (proj2 (rw_cells_app _ (sp + -96) [CB 16 _; C8 g; C8 s1; C8 s0; C8 ra] _));
    split; [exact FRa|]; cbn [cells_size csize Nat.add];
    replace (sp + -96 + Z.of_nat 48) with (sp + -48) by lia;
    apply (proj2 (rw_cells_app _ (sp + -48) [C8 (Z_to_bv 64 438)] _)); split; [exact FRb|];
    cbn [cells_size csize Nat.add]; exact FRc.
Qed.

(* ------------------------------------------------------------------------- *)
(* From the openat trap to the return                                        *)
(* ------------------------------------------------------------------------- *)

(** open's machine state just after its openat trap, the answer [r] in a0. *)
Definition og_ret (fl sp path : Z) (gp tp t1 t2 r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : word -> option byte) : machine_state :=
  MS (mkR (wz 0xb8568) (wz (sp + -96)) gp tp (wz path) t1 t2 (wz fl) (wz SSP_GUARD)
          r (wz path) (wz fl) (wz (omode fl)) (wz 0) (wz 0) (wz 0) (wz 56)
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     F (wz 0xc2730) fc None m (seg_rom bsegs).

(** An fd at a word without O_CLOEXEC: open returns it. *)
Lemma openG_walkB_ok : forall (fl sp path fd : Z) (ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6 : word) F fc (m : word -> option byte) (lo : Z) (g : word) junk,
  In fl GZ_OPEN_WORDS -> ocl fl = false ->
  stk bsegs m lo (sp + -96) -> SEGTOP_A <= lo -> lo + 128 <= sp -> sp < 2^64 -> 0 <= fd < 2^31 ->
  rw_cells bsegs m (sp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 438); C8 a3; C8 a4; C8 a5; C8 a6;
                                 C8 a7] ->
  ro_cells bsegs m SSP_GUARD [C8 g] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 fd) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m (seg_rom bsegs))
                 /\ stk bsegs m lo sp)
    (og_ret fl sp path gp tp t1 t2 (wz fd) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until junk. intros Hfl Hcl ST LO0 LO UT Hfd FR G2 MI.
  unfold og_ret. pose proof ST as (STa & STb & _). unfold SSP_GUARD in *. unfold SEGTOP_A in LO0.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -96)) = sp + -96) by (rewrite unsigned_lit by lia; lia).
  assert (EF : bv_unsigned (Z_to_bv 64 fd) = fd) by (apply unsigned_lit; lia).
  assert (ES : bv_swrap 32 (bv_unsigned (Z_to_bv 64 fd) + 0) = fd).
  { rewrite EF, Z.add_0_r. apply bv_swrap_small. change (bv_half_modulus 32) with (2^31). lia. }
  zhide.
  cbn [GZ_OPEN_WORDS In] in Hfl.
  repeat destruct Hfl as [<- | Hfl]; [ .. | contradiction ]; vm_compute in Hcl; try discriminate Hcl.
  all: step; step; step; step; if_true;
    do 5 step; rewrite ES; if_true;
    do 3 step; step; if_false;
    do 6 step;
    release_frame FR ST sp;
    apply evt_done; (split; [| replace (sp + -96 + 96) with sp in ST by lia; exact ST]);
    rewrite ES; do 15 eexists; reflexivity.
Qed.

(** open's machine state at its fcntl trap: fcntl(fd, F_SETFD, FD_CLOEXEC), the fd also in a3. *)
Definition og_fc (sp path fd : Z) (gp tp t1 t2 s0' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : word -> option byte) : machine_state :=
  MSsvc (mkR (wz 0xb8568) (wz (sp + -96)) gp tp (wz path) t1 t2 s0' (wz SSP_GUARD)
             (wz fd) (wz 2) (wz 1) (wz fd) (wz 0) (wz 0) (wz 0) (wz 25)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xb8598) (wz 25) fc None m (seg_rom bsegs).

(** An fd at an O_CLOEXEC word: open's fcntl trap. *)
Lemma openG_walkB_fc : forall (fl sp path fd : Z) (gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte) (lo : Z),
  In fl GZ_OPEN_WORDS -> ocl fl = true ->
  stk bsegs m lo (sp + -96) -> SEGTOP_A <= lo -> lo + 128 <= sp -> sp < 2^64 -> 3 <= fd <= 4096 ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists s0' : word,
                 ms' = og_fc sp path fd gp tp t1 t2 s0' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
    (og_ret fl sp path gp tp t1 t2 (wz fd) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until lo. intros Hfl Hcl ST LO0 LO UT Hfd MI.
  unfold og_ret, og_fc. pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -96)) = sp + -96) by (rewrite unsigned_lit by lia; lia).
  assert (EF : bv_unsigned (Z_to_bv 64 fd) = fd) by (apply unsigned_lit; lia).
  destruct (fd_bit31A fd Hfd) as [B1 B2].
  zhide.
  cbn [GZ_OPEN_WORDS In] in Hfl.
  repeat destruct Hfl as [<- | Hfl]; [ .. | contradiction ]; vm_compute in Hcl; try discriminate Hcl.
  all: step; step; step; step; if_false;
    do 4 step; rewrite ?EF, ?B1; step; if_false;
    do 4 step; rewrite ?EF, ?B2;
    step_ecall;
    eexists; reflexivity.
Qed.

(** From fcntl's answer [r] (any: musl ignores it), open returns the fd. *)
Lemma openG_walkC_ok : forall (sp path fd : Z) (ra gp tp t1 t2 s0' s0 s1 r a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                s11 t3 t4 t5 t6 : word) F fc (m : word -> option byte) (lo : Z) (g : word) junk,
  stk bsegs m lo (sp + -96) -> SEGTOP_A <= lo -> lo + 128 <= sp -> sp < 2^64 -> 0 <= fd < 2^31 ->
  rw_cells bsegs m (sp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 438); C8 a3; C8 a4; C8 a5; C8 a6;
                                 C8 a7] ->
  ro_cells bsegs m SSP_GUARD [C8 g] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 fd) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m (seg_rom bsegs))
                 /\ stk bsegs m lo sp)
    (MS (mkR (wz 0xb8568) (wz (sp + -96)) gp tp (wz path) t1 t2 s0' (wz SSP_GUARD)
             r (wz 2) (wz 1) (wz fd) (wz 0) (wz 0) (wz 0) (wz 25)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xb859c) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST LO0 LO UT Hfd FR G2 MI.
  pose proof ST as (STa & STb & _). unfold SSP_GUARD in *. unfold SEGTOP_A in LO0.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -96)) = sp + -96) by (rewrite unsigned_lit by lia; lia).
  assert (EF : bv_unsigned (Z_to_bv 64 fd) = fd) by (apply unsigned_lit; lia).
  assert (ES : bv_swrap 32 (bv_unsigned (Z_to_bv 64 fd) + 0) = fd).
  { rewrite EF, Z.add_0_r. apply bv_swrap_small. change (bv_half_modulus 32) with (2^31). lia. }
  zhide.
  do 5 step. rewrite ES. if_true.
  do 3 step. step. if_false.
  do 6 step.
  release_frame FR ST sp.
  apply evt_done. split; [| replace (sp + -96 + 96) with sp in ST by lia; exact ST].
  rewrite ES. do 15 eexists. reflexivity.
Qed.

(** An answer -e at any word: __syscall_ret sets errno to e (its 16-byte frame below open's) and open returns -1. *)
Lemma openG_walkB_err : forall (fl sp path e : Z) (ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 : word) F fc (m : word -> option byte) (lo : Z) (g errv : word) junk,
  In fl GZ_OPEN_WORDS ->
  stk bsegs m lo (sp + -96) -> SEGTOP_A <= lo -> lo + 128 <= sp -> sp < 2^64 -> 1 <= e <= 4095 ->
  rw_cells bsegs m (sp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 438); C8 a3; C8 a4; C8 a5; C8 a6;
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
    (og_ret fl sp path gp tp t1 t2 (wz (- e)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until junk. intros Hfl ST LO0 LO UT He FR G2 ERR TP TPB MI.
  unfold og_ret. pose proof ST as (STa & STb & _). unfold SSP_GUARD in *. unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp + -112, sp + -96); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -96)) = sp + -96) by (apply unsigned_lit; lia).
  assert (EE : bv_unsigned (Z_to_bv 64 (- e)) = 2^64 - e) by (rewrite unsigned_lit_wrap; Z.div_mod_to_equations; lia).
  assert (ES : bv_swrap 32 (2^64 - e + 0) = - e).
  { rewrite Z.add_0_r. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    replace (2^64 - e + 2^31) with ((2^31 - e) + 2^32 * 2^32) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  pose proof (errno_bit31A e He) as B1.
  zhide.
  cbn [GZ_OPEN_WORDS In] in Hfl.
  repeat destruct Hfl as [<- | Hfl]; [ .. | contradiction ].
  (* to __syscall_ret: past the O_CLOEXEC test, or through it (bit 31 of the answer set: no fcntl) *)
  all: step; step; step; step;
    first [ if_true
          | if_false; do 4 step; rewrite ?EE, ?B1; step; if_true ].
  all: step; rewrite ?EE, ?ES;
    do 4 step; if_false;
    carve_frame 16%nat ST;
    step; step; st_lit;
    (* __syscall_ret saves s0, which open's O_CLOEXEC test shifted *)
    step; st_lit;
    do 6 step;
    do 5 step;
    release_frame FR0 ST (sp + -96);
    do 3 step; if_false;
    do 6 step;
    release_frame FR ST sp.
  all: apply evt_done; eexists; split; [do 15 eexists; reflexivity|];
    split; [intros x Hx; apply MU; cbn [outside] in *; intuition lia|]; split; [exact WM|]; split; [exact MI|];
    rewrite EE, negw_errno in ERR by lia; replace (2^64 - (2^64 - e)) with e in ERR by lia;
    split; [exact ERR| exact ST].
Qed.
