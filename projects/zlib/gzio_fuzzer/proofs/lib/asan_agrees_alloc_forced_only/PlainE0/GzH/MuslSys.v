(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: proves that an open's path ends below TASK_SIZE, which the open node now asks. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/Drv_sys.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 376 of its 638 lines of code are new or changed and 44 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/plain_halts_any_exit/GzH/MuslSys.v of this fuzz target, with its module paths changed. *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
Import ITree.Exc.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call psegs m mm MU WM end end.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
Open Scope Z_scope.
Open Scope bv_scope.
Abbreviation rsegs := psegs.

Definition sysret_entry := 0x247d8%Z.
Definition read_entry := 0x2c4f4%Z.
Definition close_entry := 0x2c494%Z.
Definition open_entry := 0x246f4%Z.

Definition sysret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r errv : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (sysret_val r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' (errno_addr tp) [C4 (sysret_errno r errv)].

Lemma sysret_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  evt rsegs (sysret_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 errv F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x247d8) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST ERR MI LO SEP TP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  do 3 step. if_cases Hc; zify_cond Hc.
  -
    step. unfold sysret_post, sysret_val, sysret_errno. rewrite (errno_of_small a0) by lia. finish.
  - carve_frame 16%nat ST.
    do 14 step.
    pose proof (bv_unsigned_in_range 64 a0) as Ra0. unfold bv_modulus in Ra0.
    rewrite negw_errno in ERR by lia.
    unfold sysret_post, sysret_val, sysret_errno. rewrite (errno_of_big a0) by lia.
    release_frame FR ST (bv_unsigned sp).
    finish.
Qed.

Definition read_ret (a : read_ans) : word :=
  match a with RdErr _ => Z_to_bv 64 (-1) | RdData bs => Z_to_bv 64 (Z.of_nat (length bs)) end.

Definition read_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B : Z) (n : nat) (junk : list byte) (errv : word) (lo : Z) (m : word -> option byte)
    (a : read_ans) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (read_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (B, B + Z.of_nat n); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ match a with
       | RdErr e => rw_cells rsegs m' B [CB n junk]
                    /\ rw_cells rsegs m' (errno_addr tp) [C4 (Z_to_bv 64 e)] /\ (1 <= e <= 4095)%Z
       | RdData bs => rw_cells rsegs m' B [CB (length bs) bs; CB (n - length bs) (skipn (length bs) junk)]
                      /\ rw_cells rsegs m' (errno_addr tp) [C4 errv] /\ (length bs <= n)%nat
       end.

Lemma read_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd count : Z) (junk : list byte) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (bv_unsigned a1) [CB (Z.to_nat count) junk] ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 count ->
  (3 <= fd < 2^32)%Z -> (0 < count <= 16777216)%Z ->
  (bv_unsigned a1 + count <= 2^63 - 1)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a1 + count <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (bv_unsigned a1 + count <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NRead fd (bv_unsigned a1) count) (dec_read (bv_unsigned a1) count))
       (epost (read_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c4f4) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST DST ERR MI -> -> FD CNT TSM LO SEP1 SEP2 SEP3 TP.

  pose proof (rw_cells_below _ _ _ _ MI DST ltac:(cbn; lia)) as TOP47.
  cbn [cells_size csize] in TOP47. unfold UTOP in TOP47. rewrite Nat.add_0_r, Z2Nat.id in TOP47 by lia.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (bv_unsigned a1, bv_unsigned a1 + Z.of_nat (Z.to_nat count));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 18 step.
  step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. apply dec_read_Some in Hdec; [|lia].
  destruct ans as [e|bs].
  - destruct Hdec as [-> He]. unfold efferr, eff0. sys_nret.
    do 3 step. release_frame FR ST (bv_unsigned sp).
    step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
    unfold read_post, sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
    finish; lia.
  - destruct Hdec as [-> Hlen]. sys_nret.
    do 3 step. release_frame FR ST (bv_unsigned sp).
    step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
    unfold read_post, sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    finish; lia.
Qed.

Lemma eintr_mask_errno : forall e, (1 <= e <= 4095)%Z ->
  Z_to_bv 64 (Z.land ((Z.b2z ((bv_unsigned (errno_ret e) + 4) mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
                     (bv_unsigned (errno_ret e)))
  = if (e =? 4)%Z then Z_to_bv 64 0 else errno_ret e.
Proof.
  intros e He. rewrite unsigned_errno_ret by lia.
  destruct (Z.eqb_spec e 4) as [->|Hne].
  - replace ((2 ^ 64 - 4 + 4) mod 18446744073709551616)%Z with 0%Z by reflexivity.
    cbn. reflexivity.
  - assert (Hnz : ((2 ^ 64 - e + 4) mod 18446744073709551616 <? 1)%Z = false).
    { apply Z.ltb_ge. destruct (Z.ltb_spec0 e 4).
      - replace (2 ^ 64 - e + 4)%Z with ((4 - e) + 1 * 18446744073709551616)%Z by lia.
        rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    rewrite Hnz. cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616)%Z with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. change (2^64)%Z with 18446744073709551616%Z.
    rewrite Z.mod_small by lia. unfold errno_ret. rewrite <- (Z_to_bv_minus_mod (18446744073709551616 - e)). f_equal. lia.
Qed.

Definition close_ret (a : sret) : word :=
  match a with
  | SVal _ => Z_to_bv 64 0
  | SErr e => if (e =? EINTR)%Z then Z_to_bv 64 0 else Z_to_bv 64 (-1)
  end.
Definition close_errno (a : sret) (errv : word) : word :=
  match a with
  | SVal _ => errv
  | SErr e => if (e =? EINTR)%Z then errv else Z_to_bv 64 e
  end.

Definition close_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (errv : word) (lo : Z) (m : word -> option byte) (a : sret) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (close_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' (errno_addr tp) [C4 (close_errno a errv)].

Lemma close_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd : Z) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> (3 <= fd < 2^32)%Z ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NClose fd) dec_close)
       (epost (close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c494) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST ERR MI -> FD LO SEP1 TP.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 20 step.
  step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. apply dec_plain_Some in Hdec.
  destruct ans as [e|v].
  - destruct Hdec as [-> He]. unfold efferr, eff0. sys_nret.
    do 2 step. rewrite sextw_errno by lia.
    do 4 zstep. rewrite eintr_mask_errno by lia. step.
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *.
    destruct (Z.eqb_spec e 4) as [->|Hne].
    + rewrite errno_of_lit in * by lia.
      do 4 step. release_frame FR ST (bv_unsigned sp).
      unfold close_post, close_ret, close_errno, EINTR. rewrite Z.eqb_refl. finish.
    + rewrite errno_of_errno_ret in * by lia.
      do 4 step. release_frame FR ST (bv_unsigned sp).
      unfold close_post, close_ret, close_errno, EINTR. replace (e =? 4)%Z with false by (symmetry; apply Z.eqb_neq; lia). finish.
  - destruct Hdec as (-> & Hv & _). apply Z.eqb_eq in Hv. subst v. unfold eff0. sys_nret.
    do 6 zstep. rewrite Z.land_0_r. step.
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    do 4 step. release_frame FR ST (bv_unsigned sp).
    unfold close_post, close_ret, close_errno. finish.
Qed.

(** close(-1): the harness closes what a failed mkstemp returned (node [NCloseNeg]). *)
Lemma close_neg_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 (-1) ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode NCloseNeg dec_close)
       (epost (close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c494) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST ERR MI -> LO SEP1 TP.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 20 step.
  step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. apply dec_plain_Some in Hdec.
  destruct ans as [e|v].
  - destruct Hdec as [-> He]. unfold efferr, eff0. sys_nret.
    do 2 step. rewrite sextw_errno by lia.
    do 4 zstep. rewrite eintr_mask_errno by lia. step.
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *.
    destruct (Z.eqb_spec e 4) as [->|Hne].
    + rewrite errno_of_lit in * by lia.
      do 4 step. release_frame FR ST (bv_unsigned sp).
      unfold close_post, close_ret, close_errno, EINTR. rewrite Z.eqb_refl. finish.
    + rewrite errno_of_errno_ret in * by lia.
      do 4 step. release_frame FR ST (bv_unsigned sp).
      unfold close_post, close_ret, close_errno, EINTR. replace (e =? 4)%Z with false by (symmetry; apply Z.eqb_neq; lia). finish.
  - destruct Hdec as (-> & Hv & _). apply Z.eqb_eq in Hv. subst v. unfold eff0. sys_nret.
    do 6 zstep. rewrite Z.land_0_r. step.
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    do 4 step. release_frame FR ST (bv_unsigned sp).
    unfold close_post, close_ret, close_errno. finish.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzio: write, lseek, remove, open                                          *)
(* ------------------------------------------------------------------------- *)

Definition write_entry := 0x2c528%Z.
Definition lseek_entry := 0x2c4e8%Z.
Definition remove_entry := 0x26a98%Z.
Definition got_ssp := 0x2d758%Z.
Definition ssp_guard := 0x5ed38%Z.

(** The C result of a raw answer [v] ([GzioNodes.ret_z]): -1 with errno [-v] on a failure. *)
Definition cret (v : Z) : word := if (v <? 0)%Z then Z_to_bv 64 (-1) else Z_to_bv 64 v.
Definition cerrno (v : Z) (errv : word) : word := if (v <? 0)%Z then Z_to_bv 64 (- v) else errv.

Lemma dec_ret_Some : forall rsp v, dec_ret rsp = Some v -> exists r, rsp = eff0 r /\ v = ret_z r.
Proof.
  intros [r ws zs us cs ci] v H. unfold dec_ret in H.
  destruct ws, zs, us, cs, ci; try discriminate H. injection H as <-. exists r. split; reflexivity.
Qed.

Lemma sysret_cret : forall r errv, sysret_val r = cret (ret_z r) /\ sysret_errno r errv = cerrno (ret_z r) errv.
Proof.
  intros r errv. unfold sysret_val, sysret_errno, cret, cerrno, ret_z.
  destruct (errno_of r) as [e|] eqn:E.
  - apply errno_of_Some in E as [_ He]. replace (- e <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite Z.opp_involutive. split; reflexivity.
  - pose proof (bv_unsigned_in_range 64 r) as R.
    replace (bv_unsigned r <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite Z_to_bv_bv_unsigned. split; reflexivity.
Qed.

(** What a one-syscall wrapper leaves: the C result in a0, errno, and only its own frame and errno written. *)
Definition sys1_post (fr : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (errv : word) (lo : Z) (m : word -> option byte) (v : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (cret v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - fr, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' (errno_addr tp) [C4 (cerrno v errv)].

(** write(fd, buf, |bs|) of the bytes [bs] at [buf] to a file fd. *)
Lemma write_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd : Z) (bs : list byte) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  bytes_at rsegs m (bv_unsigned a1) bs ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  (3 <= fd < 2^32)%Z -> (1 <= length bs)%nat -> (Z.of_nat (length bs) <= MAX_RW_COUNT)%Z ->
  (bv_unsigned a1 + Z.of_nat (length bs) <= 0x800000000000)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a1 + Z.of_nat (length bs) <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NWriteF fd bs) dec_ret)
       (epost (sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c528) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST SRC ERR MI -> -> FD N1 NM TOP LO SEP1 SEP2 TP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 18 step.
  step_ecall.
  split.
  { at_node_red. split_spine.
    all: try solve [reflexivity | lia | assumption | symmetry; apply Z_to_bv_bv_unsigned].
    pose proof (bv_unsigned_in_range 64 a1) as Ra1.
    exists (bv_unsigned a1). split; [symmetry; apply Z_to_bv_bv_unsigned|]. split; [lia|]. split; [lia|].
    assumption. }
  intros rsp v Hdec. destruct (dec_ret_Some _ _ Hdec) as (r & -> & ->). unfold eff0. sys_nret.
  do 3 step. release_frame FR ST (bv_unsigned sp).
  step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
  destruct (sysret_cret r errv) as [E1 E2]. unfold sys1_post. rewrite <- E1, <- E2. finish.
Qed.

(** write(fd, buf, n) that lps refuses: [write_spec]'s walk at the node
    [NWriteR fd n], which reads no byte of the buffer, so neither the bytes nor the buffer's place against the frame
    are premises; the buffer's range is only inside user space. *)
Lemma write_specR : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd n : Z) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 n ->
  (3 <= fd < 2^32)%Z -> (1 <= n)%Z -> (n <= MAX_RW_COUNT)%Z ->
  (bv_unsigned a1 + n <= 0x800000000000)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NWriteR fd n) dec_ret)
       (epost (sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c528) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST ERR MI -> -> FD N1 NM TOP LO SEP1 TP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 18 step.
  step_ecall.
  split.
  { at_node_red. split_spine.
    all: try solve [reflexivity | lia | assumption | symmetry; apply Z_to_bv_bv_unsigned].
    pose proof (bv_unsigned_in_range 64 a1) as Ra1.
    exists (bv_unsigned a1). split; [symmetry; apply Z_to_bv_bv_unsigned|]. split; lia. }
  intros rsp v Hdec. destruct (dec_ret_Some _ _ Hdec) as (r & -> & ->). unfold eff0. sys_nret.
  do 3 step. release_frame FR ST (bv_unsigned sp).
  step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
  destruct (sysret_cret r errv) as [E1 E2]. unfold sys1_post. rewrite <- E1, <- E2. finish.
Qed.

(** lseek(fd, off, whence), whence SEEK_SET/CUR/END. *)
Lemma lseek_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd off whence : Z) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 off -> a2 = Z_to_bv 64 whence ->
  (3 <= fd < 2^32)%Z -> (0 <= whence <= 2)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NLseek fd off whence) dec_ret)
       (epost (sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c4e8) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST ERR MI -> -> -> FD WH LO SEP1 TP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  step.
  step_ecall.
  split. { at_node_solve. }
  intros rsp v Hdec. destruct (dec_ret_Some _ _ Hdec) as (r & -> & ->). unfold eff0. sys_nret.
  step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
  destruct (sysret_cret r errv) as [E1 E2]. unfold sys1_post. rewrite <- E1, <- E2. finish.
Qed.

(** A node, then a continuation on its decoded answer. *)
Lemma impl_ebind_enode : forall {A B} n (pl : resp -> option A) (f : A -> itree node (exc B))
    (Q : B -> machine_state -> Prop) ms,
  evt rsegs (fun ms1 => at_node rsegs n ms1 /\
               forall rsp a, pl rsp = Some a -> impl rsegs (at_node rsegs) (f a) (epost Q) (nret ms1 rsp)) ms ->
  impl rsegs (at_node rsegs) (ebind (enode n pl) f) (epost Q) ms.
Proof.
  intros A B n pl f Q ms H. cbn. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp. specialize (Hk rsp). destruct (pl rsp) as [a|]; cbn; [apply Hk; reflexivity | apply evt_done; exact I].
Qed.

(** musl's remove(path): unlinkat(AT_FDCWD, path, 0), and on -EISDIR unlinkat(AT_FDCWD, path, AT_REMOVEDIR). *)
Definition remove_tree (path : list byte) : itree node (exc Z) :=
  ebind (enode (NUnlinkat path false) (dec_rz zero_ok))
    (fun v => if (v =? - EISDIR)%Z then enode (NUnlinkat path true) (dec_rz zero_ok) else Ret (Ok v)).

Lemma sextw_m1 : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 (-1)) + 0)) = Z_to_bv 64 (-1).
Proof. vm_compute. reflexivity. Qed.

Lemma remove_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (path : list byte) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  bytes_at rsegs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) ->
  ~ In (Z_to_bv 8 0) path ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (remove_tree path)
       (epost (sys1_post 32 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x26a98) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST SRC NUL ERR MI LO SEP1 TP.
  (* NUnlinkat conjunct (Lib/Nodes's NUnlinkat), from the spec's own SRC and MI; no premise added *)
  assert (PB : (bv_unsigned a0 + Z.of_nat (length path) < 0x800000000000)%Z).
  { assert (NE : path ++ [Z_to_bv 8 0] <> []) by (intros E; destruct path; cbn [app] in E; discriminate).
    pose proof (bytes_at_below _ _ _ _ MI SRC NE) as TOP. rewrite length_app in TOP. cbn [length] in TOP.
    unfold UTOP in TOP. lia. }
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  unfold remove_tree. apply impl_ebind_enode.
  do 4 step. step_ecall. split.
  { at_node_solve. }
  intros rsp v Hdec. apply dec_rz_Some in Hdec as [(e & -> & -> & He) | (-> & Hok & Hz)].
  - unfold efferr, eff0.
    destruct (Z.eqb_spec e 21) as [-> | Hne].
    + replace (- 21 =? - EISDIR)%Z with true by reflexivity.
      apply impl_enode. sys_nret.
      step. rewrite sextw_errno by lia. do 2 step. if_false. do 3 step. step_ecall.
      split. { at_node_solve. }
      intros rsp' v' Hdec'. apply dec_rz_Some in Hdec' as [(e' & -> & -> & He') | (-> & Hok' & Hz')].
      * unfold efferr, eff0. sys_nret.
        carve_frame 16%nat ST. do 3 step. rewrite sextw_errno by lia. step.
        call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
        unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
        step. try rewrite sextw_m1. do 3 step. release_frame FR ST (bv_unsigned sp).
        unfold sys1_post, cret, cerrno. replace (- e' <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia).
        rewrite Z.opp_involutive. finish.
      * unfold zero_ok in Hok'. apply Z.eqb_eq in Hok'. subst v'. unfold eff0. sys_nret.
        carve_frame 16%nat ST. do 3 step. try rewrite sextw_small by lia. step.
        call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
        unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
        step. try rewrite sextw_small by lia. do 3 step. release_frame FR ST (bv_unsigned sp).
        unfold sys1_post, cret, cerrno. finish.
    + replace (- e =? - EISDIR)%Z with false by (symmetry; apply Z.eqb_neq; unfold EISDIR; lia).
      apply impl_ret_ok. sys_nret.
      step. rewrite sextw_errno by lia. do 2 step. if_cases Hc; zify_cond Hc; [| exfalso; rewrite unsigned_errno_ret in Hc by lia; lia].
      carve_frame 16%nat ST. do 3 step. rewrite sextw_errno by lia. step.
      call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
      unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
      step. try rewrite sextw_m1. do 3 step. release_frame FR ST (bv_unsigned sp).
      unfold sys1_post, cret, cerrno. replace (- e <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z.opp_involutive. finish.
  - unfold zero_ok in Hok. apply Z.eqb_eq in Hok. subst v. unfold eff0.
    replace (0 =? - EISDIR)%Z with false by reflexivity.
    apply impl_ret_ok. sys_nret.
    step. try rewrite sextw_small by lia. do 2 step. if_true.
    carve_frame 16%nat ST. do 3 step. try rewrite sextw_small by lia. step.
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    step. try rewrite sextw_small by lia. do 3 step. release_frame FR ST (bv_unsigned sp).
    unfold sys1_post, cret, cerrno. finish.
Qed.

(** musl's open(path, fl, mode) at the twenty-one words gzio passes: gz_open's [gz_oflag] (read; write or append,
    each with or without 'x' and 'e'), the sealed mkstemp's 577 (O_WRONLY|O_CREAT|O_TRUNC), and (zlib 1.4, mode 'N')
    the ten [gz_oflag] words again with O_NONBLOCK (2048), which openat ignores on a regular file
    ([Open.open_ignored_flags]) and musl passes through; they follow 577 so its position stays.  musl ORs in
    O_LARGEFILE (already set in gz_oflag's; for 577 it makes the "w" word, the harness's [MKSTEMP_FLAGS]), calls
    openat(AT_FDCWD, path, fl, mode), and for an O_CLOEXEC word that opened an fd makes
    fcntl(fd, F_SETFD, FD_CLOEXEC), ignoring its result. *)
Definition open_words : list Z :=
  [32768; 557056; 33345; 33473; 557633; 557761; 33857; 33985; 558145; 558273; 577;
   34816; 559104; 35393; 35521; 559681; 559809; 35905; 36033; 560193; 560321]%Z.

Definition cloexec (fl : Z) : bool := negb (Z.land fl 524288 =? 0).

Definition open_tree (path : list byte) (fl : Z) : itree node (exc Z) :=
  ebind (enode (open_node path (Z.lor fl 32768)) (dec_rz fd_ok))
    (fun v => if (0 <=? v) && cloexec fl
              then ebind (enode (NFcntl v) (dec_rz zero_ok)) (fun _ => Ret (Ok v))
              else Ret (Ok v)).

Definition open_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (errv : word) (lo : Z) (m : word -> option byte) (v : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (cret v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' (errno_addr tp) [C4 (cerrno v errv)]
    /\ (3 <= v <= 4096 \/ -4095 <= v <= -1)%Z.

Lemma open_node_rd : forall p fl, Z.ldiff fl LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Open.open_ignored_flags = 0%Z -> open_node p fl = NOpen p.
Proof. intros p fl H. unfold open_node. rewrite H. reflexivity. Qed.

Lemma open_node_wr : forall p fl, (Z.ldiff fl LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Open.open_ignored_flags =? 0)%Z = false -> open_node p fl = NOpenF p fl.
Proof. intros p fl H. unfold open_node. rewrite H. reflexivity. Qed.

(** The fd test musl makes on the raw answer (bit 31), and the fd it hands fcntl (the low 31 bits). *)
Lemma errno_bit31 : forall e, (1 <= e <= 4095)%Z ->
  Z.land (bv_unsigned (errno_ret e)) 2147483648 = 2147483648%Z.
Proof.
  intros e He. rewrite unsigned_errno_ret by lia.
  assert (Hall : forallb (fun k => Z.eqb (Z.land (2^64 - k) 2147483648) 2147483648)
                   (map Z.of_nat (seq 1 4095)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall. apply Z.eqb_eq. apply Hall. apply in_map_iff.
  exists (Z.to_nat e). split; [lia|]. apply in_seq. lia.
Qed.

Lemma fd_bit31 : forall v, (3 <= v <= 4096)%Z -> Z.land v 2147483648 = 0%Z /\ Z.land v 2147483647 = v.
Proof.
  intros v Hv.
  assert (Hall : forallb (fun k => Z.eqb (Z.land k 2147483648) 0 && Z.eqb (Z.land k 2147483647) k)
                   (map Z.of_nat (seq 3 4094)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In v (map Z.of_nat (seq 3 4094))).
  { apply in_map_iff. exists (Z.to_nat v). split; [lia|]. apply in_seq. lia. }
  specialize (Hall v Hk). apply andb_prop in Hall as [H1 H2]. apply Z.eqb_eq in H1, H2. auto.
Qed.

(** A word cell seen as its eight bytes, so a narrower load can read part of it (musl's open reads the 32-bit
    mode from the slot its va_list saved the 64-bit a2 in). *)
Lemma cells_c8_cb_props : forall cs k v, cell_at cs k = Some (C8 v) ->
  cells_bytes (cell_upd cs k (CB 8 (le8 v))) = cells_bytes cs /\
  cells_size (cell_upd cs k (CB 8 (le8 v))) = cells_size cs /\
  (cells_wf cs -> cells_wf (cell_upd cs k (CB 8 (le8 v)))).
Proof.
  induction cs as [|c cs IH]; intros k v H; cbn [cell_at] in H; [discriminate|].
  cbn [cell_upd]. destruct (Nat.eqb k 0) eqn:E.
  - injection H as ->. cbn [cells_bytes cells_size cells_wf csize cbytes cell_wf].
    split; [reflexivity|]. split; [reflexivity|]. intros [_ Hw]. split; [|exact Hw].
    exact (cbytes_length (C8 v) I).
  - destruct (Nat.ltb k (csize c)); [discriminate|].
    destruct (IH _ _ H) as (E1 & E2 & E3). cbn [cells_bytes cells_size cells_wf]. rewrite E1, E2.
    split; [reflexivity|]. split; [reflexivity|]. intros [Hc Hw]. split; [exact Hc| apply E3; exact Hw].
Qed.

Lemma rw_cells_c8_cb : forall m A cs k v, rw_cells rsegs m A cs -> cell_at cs k = Some (C8 v) ->
  rw_cells rsegs m A (cell_upd cs k (CB 8 (le8 v))).
Proof.
  intros m A cs k v [[Hwf Hb] Hw] Hk. destruct (cells_c8_cb_props cs k v Hk) as (E1 & E2 & E3).
  split; [split; [apply E3; exact Hwf | rewrite E1; exact Hb] | rewrite E2; exact Hw].
Qed.

Local Ltac c8_cb_at FR k :=
  lazymatch type of FR with rw_cells ?segs ?m ?A ?cs =>
    lazymatch eval cbv [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub] in (cell_at cs k) with
    | Some (C8 ?v) =>
        let H := fresh "FRc" in
        pose proof (rw_cells_c8_cb m A cs k v FR eq_refl) as H;
        cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H;
        first [clear FR | rename FR into FRold]; rename H into FR
    end end.

(** Normalize the two masks musl's fd test applies to the raw answer. *)
Local Ltac bit_norm :=
  first [ rewrite errno_bit31 by lia
        | lazymatch goal with
          | |- context [Z.land (bv_unsigned (Z_to_bv 64 ?v)) 2147483648] => rewrite (unsigned_lit v) by lia
          | |- context [Z.land (bv_unsigned (Z_to_bv 64 ?v)) 2147483647] => rewrite (unsigned_lit v) by lia
          | |- context [Z.land ?v 2147483648] => rewrite (proj1 (fd_bit31 v ltac:(lia)))
          | |- context [Z.land ?v 2147483647] => rewrite (proj2 (fd_bit31 v ltac:(lia)))
          end ].

(** Step (deciding branches) until the pc is [pc], or no step applies (an ecall, a return). *)
Local Ltac go_until pc :=
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
          | _ => first [ if_true | if_false | step | bit_norm ]
          end).

Lemma open_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (path : list byte) (fl : Z) (errv canary : word) (lo : Z),
  In fl open_words ->
  stk rsegs m lo (bv_unsigned sp) ->
  bytes_at rsegs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) ->
  ~ In (Z_to_bv 8 0) path ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  rw_cells rsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] ->
  rw_cells rsegs m ssp_guard [C8 canary] ->
  mem_inv rsegs m ->
  a1 = Z_to_bv 64 fl ->
  (lo <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a0)%Z ->
  (ssp_guard + 8 <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= ssp_guard \/ ssp_guard + 8 <= errno_addr tp)%Z ->
  (got_ssp + 8 <= errno_addr tp \/ errno_addr tp + 4 <= got_ssp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (open_tree path fl)
       (epost (open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x246f4) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros Hfl ST SRC NUL ERR GOT SSP MI -> LO SEP1 SEP2 SEP3 SEP4 SEP5 SEP6 TP.
  (* NOpen conjunct (Lib/Nodes's NOpen), from the spec's own SRC and MI; no premise added *)
  assert (PB : (bv_unsigned a0 + Z.of_nat (length path) < 0x800000000000)%Z).
  { assert (NE : path ++ [Z_to_bv 8 0] <> []) by (intros E; destruct path; cbn [app] in E; discriminate).
    pose proof (bytes_at_below _ _ _ _ MI SRC NE) as TOP. rewrite length_app in TOP. cbn [length] in TOP.
    unfold UTOP in TOP. lia. }
  unfold got_ssp, ssp_guard in *.
  pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BP. rewrite length_app in BP. cbn [length] in BP.
  unfold open_tree.
  cbn [open_words In] in Hfl.
  repeat destruct Hfl as [<- | Hfl]; [ .. | contradiction ].
  all: first [ rewrite open_node_rd by reflexivity | rewrite open_node_wr by reflexivity ].
  all: apply impl_ebind_enode.
  all: carve_frame 96%nat ST.
  all: zidle_begin sp 96%Z MUz WMz.
  all: do 9 step.
  all: zidle_end MUz WMz.
  all: repeat (first [if_true | if_false | step]).
  all: try (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 149328) _ _ _ _) => c8_cb_at FR 48%nat end).
  all: repeat (first [if_true | if_false | step]).
  all: step_ecall.
  all: split; [at_node_solve|].
  all: intros rsp v Hdec; apply dec_rz_Some in Hdec as [(e & -> & -> & He) | (-> & Hok & Hz)].
  (* an errno: no fcntl *)
  1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41:
    replace (0 <=? - e)%Z with false by (symmetry; apply Z.leb_gt; lia); cbn [andb];
    apply impl_ret_ok; unfold efferr, eff0; sys_nret;
    go_until 149464%Z; rewrite ?sextw_errno by lia;
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]; rename PC into ST; rename POST into ERR;
    unfold sysret_val, sysret_errno in *; rewrite errno_of_errno_ret in * by lia;
    go_until 0%Z; release_frame FR ST (bv_unsigned sp);
    unfold open_post, cret, cerrno; replace (- e <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia);
    rewrite Z.opp_involutive; sys_finish; lia.
  (* an fd *)
  all: unfold fd_ok in Hok; apply andb_prop in Hok as [Hv1 Hv2]; apply Z.leb_le in Hv1, Hv2;
    replace (0 <=? v)%Z with true by (symmetry; apply Z.leb_le; lia); cbn [andb];
    (lazymatch goal with |- context [cloexec ?f] => let b := eval vm_compute in (cloexec f) in change (cloexec f) with b end);
    first [ apply impl_ebind_enode | apply impl_ret_ok ];
    unfold eff0; sys_nret; go_until 149464%Z.
  (* an fd under O_CLOEXEC: the fcntl, whose answer musl ignores *)
  all: try (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 149412) _ _ _ _) =>
         step_ecall; split; [repeat bit_norm; at_node_solve|];
         intros rsp' v' Hdec'; apply dec_rz_Some in Hdec' as [(e' & -> & -> & He') | (-> & Hok' & Hz')];
         [unfold efferr, eff0 | unfold eff0]; apply impl_ret_ok; sys_nret; go_until 149464%Z end).
  all: rewrite ?sextw_small by lia;
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]; rename PC into ST; rename POST into ERR;
    unfold sysret_val, sysret_errno in *; rewrite errno_of_lit in * by lia;
    go_until 0%Z; rewrite ?sextw_small by lia; release_frame FR ST (bv_unsigned sp);
    unfold open_post, cret, cerrno; replace (v <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia);
    sys_finish; lia.
Qed.
