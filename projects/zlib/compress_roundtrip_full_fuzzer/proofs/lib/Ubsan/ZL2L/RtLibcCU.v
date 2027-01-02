(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-reloc (       ): ZL2L/RtLibcC.v                                  -> ZL2L/RtLibcCU.v; code numerals relocated to RtImageU (comments keep the plain values) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(** * ZL2L.RtLibcCU — the C library callees of zlib-98kb's round-trip harness (plain 1.3.1 image) in RtM2UDefs'
      [call_contract] form (            ,           ; M2-libc,           /       ).  NEW.

    [rt_memcmp_ok]: RtM2UDefs' [rt_memcmp_spec] (the harness's memcmp(..) != 0 calls: bcmp at        , one jump to
    musl's byte loop), from ZL2L/RtMemcmpU's [bcmp_spec_rt].  memcmp writes nothing and uses no stack, so the caller's
    world is as it was: [env] at the same memory, [frame] by its reflexivity, the kept intervals untouched.  The one
    other law it takes is [env]'s memory invariant, which puts every readable byte below UTOP, so the two runs end
    below 2^64 as the walk needs.  [rt_memcmp_ok_laws]: the same from [env_laws] (RtM2Whole's LAWS). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtM2UDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2L.RtMemcmpU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.F_memset
  ubsan_halts.W5U.U.F_memcpy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2L.RtMemchrU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageU.rtu_psegs.

(** byte values in range come back from their bytes *)
Lemma zbytes_unz : forall l, Forall (fun x => 0 <= x < 256) l -> map (fun b => bv_unsigned b) (zbytes l) = l.
Proof.
  induction l as [|x l IH]; intros R; [reflexivity|].
  inversion R as [|x0 l0 Rx Rl]; subst. cbn [zbytes map]. unfold zbytes in IH. rewrite (IH Rl). f_equal.
  apply Z_to_bv_small. change (bv_modulus 8) with 256. lia.
Qed.

Lemma zbytes_inj : forall xs ys, Forall (fun x => 0 <= x < 256) xs -> Forall (fun x => 0 <= x < 256) ys ->
  (zbytes xs = zbytes ys <-> xs = ys).
Proof.
  intros xs ys RX RY. split; [|intros ->; reflexivity].
  intros E. rewrite <- (zbytes_unz xs RX), <- (zbytes_unz ys RY), E. reflexivity.
Qed.

Lemma length_zbytes : forall l, length (zbytes l) = length l.
Proof. intros l. unfold zbytes. apply length_map. Qed.

(** a readable run under the memory invariant ends at or below UTOP *)
Lemma bytes_at_utop : forall m A (bs : list byte), mem_inv psegs m -> bytes_at psegs m A bs -> bs <> [] ->
  A + Z.of_nat (length bs) <= UTOP.
Proof.
  intros m A bs MI BA NE.
  destruct BA as (H0 & H1 & RD).
  destruct bs as [|b bs']; [exfalso; apply NE; reflexivity|].
  specialize (RD (length bs') ltac:(cbn [length]; lia)).
  destruct (nth_error (b :: bs') (length bs')) as [b'|] eqn:E.
  - pose proof (mrd_below psegs m _ b' MI RD) as LT. unfold wa in LT.
    cbn [length] in H1. rewrite unsigned_lit in LT by lia. cbn [length]. lia.
  - apply nth_error_None in E. cbn [length] in E. lia.
Qed.

(** memcmp's answer as a word: zero exactly when the two runs agree *)
Lemma memcmp_answer : forall xs ys, length xs = length ys ->
  Forall (fun x => 0 <= x < 256) xs -> Forall (fun x => 0 <= x < 256) ys ->
  (bv_unsigned (wz (RtMemcmpU.mcmp (zbytes xs) (zbytes ys))) = 0 <-> xs = ys).
Proof.
  intros xs ys L RX RY.
  pose proof (RtMemcmpU.mcmp_range (zbytes xs) (zbytes ys)) as R.
  assert (Lz : length (zbytes xs) = length (zbytes ys)) by (rewrite !length_zbytes; exact L).
  rewrite <- (zbytes_inj xs ys RX RY), <- (RtMemcmpU.mcmp_zero _ _ Lz).
  rewrite unsigned_lit_wrap. change (2 ^ 64) with 18446744073709551616.
  split; intros H; [lia| rewrite H; reflexivity].
Qed.

Section Leaf.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable cstk : rt_callee -> Z.
Hypothesis frame_refl : forall c s m sp X, frame c s s m m sp X.
Hypothesis env_mem_inv : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv psegs m.

Theorem rt_memcmp_ok : rt_memcmp_spec addr env frame cstk.
Proof using St ptr Cl addr env frame cstk frame_refl env_mem_inv.
  unfold rt_memcmp_spec, call_contract.
  intros O A B xs ys L ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv (Ha0 & Ha1 & Ha2 & BA & BB & RX & RY) Hlo Hsp Hfc.
  pose proof (env_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  apply implM_ret. change (rt_callee_pc RCMemcmp) with (symaddr Symbols.Ubsan.s_bcmp).
  assert (Lz : length (zbytes ys) = length (zbytes xs)) by (rewrite !length_zbytes; symmetry; exact L).
  rewrite <- (length_zbytes xs) in Ha2.
  (* the two addresses as the walk takes them: an empty run may sit anywhere *)
  assert (EX : exists A' B', a0 = wz A' /\ a1 = wz B'
                 /\ bytes_at psegs m A' (zbytes xs) /\ bytes_at psegs m B' (zbytes ys)
                 /\ 0 <= A' /\ A' + Z.of_nat (length (zbytes xs)) < 2 ^ 64
                 /\ 0 <= B' /\ B' + Z.of_nat (length (zbytes xs)) < 2 ^ 64).
  { destruct xs as [|x xs'].
    - destruct ys as [|y ys']; [| cbn [length] in L; discriminate].
      exists (bv_unsigned a0), (bv_unsigned a1).
      pose proof (bv_unsigned_in_range 64 a0) as R0. pose proof (bv_unsigned_in_range 64 a1) as R1.
      unfold bv_modulus in R0, R1. change (Z.of_N 64) with 64 in R0, R1.
      split; [symmetry; apply Z_to_bv_bv_unsigned|]. split; [symmetry; apply Z_to_bv_bv_unsigned|].
      cbn [zbytes map length Z.of_nat].
      split; [apply bytes_at_nil; lia|]. split; [apply bytes_at_nil; lia|]. lia.
    - exists A, B. split; [exact Ha0|]. split; [exact Ha1|]. split; [exact BA|]. split; [exact BB|].
      assert (NEx : zbytes (x :: xs') <> []) by discriminate.
      assert (NEy : zbytes ys <> []).
      { destruct ys as [|y ys']; [cbn [length] in L; discriminate| discriminate]. }
      pose proof (bytes_at_utop m A _ MI BA NEx) as UA. pose proof (bytes_at_utop m B _ MI BB NEy) as UB.
      pose proof (bytes_at_bound _ _ _ _ BA) as BA'. pose proof (bytes_at_bound _ _ _ _ BB) as BB'.
      rewrite Lz in UB, BB'. unfold UTOP in UA, UB. lia. }
  destruct EX as (A' & B' & -> & -> & BA' & BB' & HA & HA' & HB & HB').
  eapply evt_mono.
  { apply (RtMemcmpU.bcmp_spec_rt (zbytes xs) (zbytes ys) A' B' ra sp gp tp t0 t1 t2 s0 s1 (wz A') (wz B') a2 a3 a4
             a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m);
      [exact Lz| exact BA'| exact BB'| exact HA| exact HA'| exact HB| exact HB'| reflexivity| reflexivity| exact Ha2]. }
  intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
  unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|].
  split; [intros x _; split; [reflexivity| tauto]|].
  cbv beta. apply memcmp_answer; assumption.
Qed.

End Leaf.

(** a writable run under the memory invariant ends at or below UTOP *)
Lemma wr_at_utop : forall m A k, mem_inv psegs m -> wr_at psegs m A k -> 0 < k -> A + k <= UTOP.
Proof.
  intros m A k MI (H0 & H1 & W) Hk.
  pose proof (wview_below psegs m _ MI (W (k - 1) ltac:(lia))) as LT.
  unfold wa in LT. rewrite unsigned_lit in LT by lia. lia.
Qed.

(** memset(A, 0, n) of the caller's memory above sp (run_init clears the run): RtM2UZDefs r0's [rt_memset_spec]
    (          ) with one premise appended, [client c s sp A n], the caller's leave to write there (GzEnvLaws'
    [law_client_write]); the entry is RtM2UZDefs' ZMemset. *)
Definition RT_MEMSET : Z := (symaddr Symbols.Ubsan.s_memset).

Section Memset.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable stk : Z.
Hypothesis env_mem_inv : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv psegs m.
Hypothesis client_write : forall c s m m' O sp tp lo E n,
  env c s m O sp tp lo -> client c s sp E n -> munch [(E, E + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [(E, E + n)].

Definition rt_memset_cspec : Prop :=
  forall (O : list (ptr * Z)) (A n : Z),
  call_contract psegs env frame RT_MEMSET stk O (mret tt) [(A, A + n)] [] (fun _ => O)
    (fun c s m sp a0 a1 a2 _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz 0 /\ a2 = wz n /\ (exists j : list byte, rw_cells psegs m A [CB (Z.to_nat n) j])
       /\ bv_unsigned sp <= A /\ 0 <= n /\ A + n <= 2 ^ 64 /\ client c s sp A n)
    (fun _ _ m' a0' => a0' = wz A /\ rw_cells psegs m' A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).

Theorem rt_memset_ok : rt_memset_cspec.
Proof using St ptr Cl env frame client stk env_mem_inv client_write.
  unfold rt_memset_cspec, call_contract.
  intros O A n ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv (-> & -> & -> & (j & DST) & Hsa & Hn & HAn & CL) Hlo Hsp Hfc.
  pose proof (env_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  apply implM_ret. unfold RT_MEMSET.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  (* the count is a word: a non-empty run ends below UTOP *)
  assert (Hn' : n < 2 ^ 64).
  { destruct (Z.eq_dec n 0) as [->|NZ]; [lia|].
    destruct DST as [_ W]. cbn [cells_size csize Nat.add] in W.
    pose proof (wr_at_utop m A _ MI W ltac:(lia)) as U. unfold UTOP in U. lia. }
  eapply evt_mono.
  { apply (F_memset.memset_callZ ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m A 0 n j DST MI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
  intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & RW).
  destruct (client_write c s m m' O sp tp lo A n Henv CL MU WM MI') as [Henv' Hfr].
  unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
  cbv beta. split; [reflexivity|]. change (0 mod 256) with 0 in RW. exact RW.
Qed.

End Memset.

(** the same from [env_laws] *)
Corollary rt_memset_ok_laws : forall {St ptr Cl : Type} (addr : ptr -> Z)
    (env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop)
    (frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop)
    (client : Cl -> St -> word -> Z -> Z -> Prop) (stk : Z),
  env_laws psegs addr env frame client -> rt_memset_cspec env frame client stk.
Proof.
  intros St ptr Cl addr env frame client stk (MI & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CW).
  exact (rt_memset_ok env frame client stk MI CW).
Qed.

(** the same from [env_laws] *)
Corollary rt_memcmp_ok_laws : forall {St ptr Cl : Type} (addr : ptr -> Z)
    (env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop)
    (frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop)
    (client : Cl -> St -> word -> Z -> Z -> Prop) (cstk : rt_callee -> Z),
  env_laws psegs addr env frame client -> rt_memcmp_spec addr env frame cstk.
Proof.
  intros St ptr Cl addr env frame client cstk (MI & _ & _ & _ & _ & _ & _ & _ & FR & _).
  exact (rt_memcmp_ok addr env frame cstk FR MI).
Qed.

(** memchr(A, c, n) of [n] bytes the caller holds (the harness's file mode: memchr(name, '/', len) and
    memchr(name, 0, len)), in the same form: PROPOSED here (RtM2UDefs has no memchr callee yet;           's call).
    The answer is memchr's ([Spec.StrFun.memchr_res]: A + the first index of [c], or 0), and it is 0 exactly when
    [c] is not among the bytes.  memchr writes nothing ([munch []]), so [env] carries over by [law_own_write]. *)
Definition RT_MEMCHR : Z := (symaddr Symbols.Ubsan.s_memchr).

Lemma memchr_answer : forall A c xs, 0 < A -> A + Z.of_nat (length xs) <= 2 ^ 64 ->
  Forall (fun x => 0 <= x < 256) xs -> 0 <= c < 256 ->
  (bv_unsigned (wz (memchr_res A c (Z.of_nat (length xs)) (zbytes xs))) = 0 <-> ~ In c xs).
Proof.
  intros A c xs HA HAn RX Hc. unfold memchr_res.
  rewrite Nat2Z.id, firstn_all2 by (rewrite length_zbytes; lia).
  destruct (find_byte c (zbytes xs)) as [i|] eqn:F.
  - destruct (find_byte_Some _ _ _ F) as (Hi & (b & Hb & Hbc) & _). rewrite length_zbytes in Hi.
    rewrite unsigned_lit by lia. split; [lia|]. intros NI. exfalso. apply NI.
    unfold zbytes in Hb. rewrite nth_error_map in Hb.
    destruct (nth_error xs i) as [x|] eqn:Ex; [|discriminate]. cbn in Hb. injection Hb as <-.
    pose proof (proj1 (Forall_forall _ xs) RX x (nth_error_In _ _ Ex)) as Rx. cbv beta in Rx.
    assert (Rx' : 0 <= x < bv_modulus 8) by (change (bv_modulus 8) with 256; lia).
    rewrite (Z_to_bv_small 8 x Rx') in Hbc. subst c. exact (nth_error_In _ _ Ex).
  - rewrite unsigned_lit by lia. split; [intros _ IN| intros _; reflexivity].
    apply In_nth_error in IN. destruct IN as (j & Ej).
    apply (find_byte_None _ _ F j (Z_to_bv 8 c)).
    + unfold zbytes. rewrite nth_error_map, Ej. reflexivity.
    + apply Z_to_bv_small. change (bv_modulus 8) with 256. lia.
Qed.

Section Memchr.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable stk : Z.
Hypothesis env_mem_inv : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv psegs m.
Hypothesis own_write : forall c s m m' O sp tp lo,
  env c s m O sp tp lo -> munch ((lo, bv_unsigned sp) :: fp_of addr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [].

Definition rt_memchr_cspec : Prop :=
  forall (O : list (ptr * Z)) (A c : Z) (xs : list Z),
  call_contract psegs env frame RT_MEMCHR stk O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz c /\ a2 = wz (Z.of_nat (length xs)) /\ bytes_at psegs m A (zbytes xs)
       /\ Forall (fun x => 0 <= x < 256) xs /\ 0 <= c < 256 /\ 0 < A)
    (fun _ _ _ a0' => a0' = wz (memchr_res A c (Z.of_nat (length xs)) (zbytes xs))
                      /\ (bv_unsigned a0' = 0 <-> ~ In c xs)).

Theorem rt_memchr_ok : rt_memchr_cspec.
Proof using St ptr Cl addr env frame stk env_mem_inv own_write.
  unfold rt_memchr_cspec, call_contract.
  intros O A c xs ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m cl s lo Henv (-> & -> & -> & BA & RX & Hc & HA) Hlo Hsp Hfc.
  pose proof (env_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  apply implM_ret. unfold RT_MEMCHR.
  pose proof (bytes_at_bound _ _ _ _ BA) as (_ & HAn). rewrite length_zbytes in HAn.
  assert (Ec : bv_unsigned (wz c) mod 256 = c) by (rewrite unsigned_lit by lia; apply Z.mod_small; lia).
  assert (En : bv_unsigned (wz (Z.of_nat (length xs))) = Z.of_nat (length xs)) by (apply unsigned_lit; lia).
  (* the address as memchr reads it: an empty run may sit at 2^64 *)
  assert (EA : memchr_res (bv_unsigned (wz A)) c (Z.of_nat (length xs)) (zbytes xs)
                 = memchr_res A c (Z.of_nat (length xs)) (zbytes xs)
               /\ bytes_at psegs m (bv_unsigned (wz A)) (zbytes xs)).
  { destruct xs as [|x xs'].
    - split; [reflexivity|]. apply bytes_at_nil.
      pose proof (bv_unsigned_in_range 64 (wz A)) as R. unfold bv_modulus in R. change (Z.of_N 64) with 64 in R. lia.
    - rewrite unsigned_lit by (cbn [length] in HAn; lia). split; [reflexivity| exact BA]. }
  destruct EA as [EA BA'].
  assert (OK : memchr_ok (bv_unsigned (wz A)) (bv_unsigned (wz c) mod 256) (bv_unsigned (wz (Z.of_nat (length xs))))
                 (zbytes xs)).
  { rewrite Ec, En. unfold memchr_ok. rewrite length_zbytes. destruct (find_byte _ _); [left|]; lia. }
  eapply evt_mono.
  { exact (RtMemchrU.memchr_spec ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz c) (wz (Z.of_nat (length xs))) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (zbytes xs) BA' OK MI). }
  intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & _).
  rewrite Ec, En, EA.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x _. exact I. }
  destruct (own_write cl s m m' O sp tp lo Henv MU' WM MI') as [Henv' Hfr].
  unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact (munch_keeps psegs [] _ m m' MU WM (fun x _ => I))|].
  cbv beta. split; [reflexivity|]. apply memchr_answer; assumption.
Qed.

End Memchr.

(** the same from [env_laws] *)
Corollary rt_memchr_ok_laws : forall {St ptr Cl : Type} (addr : ptr -> Z)
    (env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop)
    (frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop)
    (client : Cl -> St -> word -> Z -> Z -> Prop) (stk : Z),
  env_laws psegs addr env frame client -> rt_memchr_cspec addr env frame stk.
Proof.
  intros St ptr Cl addr env frame client stk (MI & _ & _ & _ & OW & _).
  exact (rt_memchr_ok addr env frame stk MI OW).
Qed.

(** memcpy(addr p + off, S, n) into an owned block [(p, k)] from [n] bytes at [S] (the harness's file mode:
    memcpy(path, name, len), path the block malloc just gave), in the same form: PROPOSED here (RtM2UDefs has no
    memcpy callee yet;           's call).  The other owned blocks are kept when the copy misses them (a premise:
    [env_laws] does not say owned blocks are apart; at an RHEAP instance it is GzMem's [heap_apart]).  The walk is
    unit-d's W5P/P/F_memcpy (       ). *)
Definition RT_MEMCPY : Z := (symaddr Symbols.Ubsan.s_memcpy).

Section Memcpy.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable stk : Z.
Hypothesis env_mem_inv : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv psegs m.
Hypothesis own_write : forall c s m m' O sp tp lo,
  env c s m O sp tp lo -> munch ((lo, bv_unsigned sp) :: fp_of addr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [].

(* r2 (                 , g-residue        B): the keep list also holds the destination block PAST the copy,
   [addr p + off + n, addr p + k): the harness stores path[len] = 0 there right after memcpy *)
Definition rt_memcpy_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (k off S : Z) (bs : list Z),
  call_contract psegs env frame RT_MEMCPY stk (O1 ++ (p, k) :: O2) (mret tt) []
    ((addr p + off + Z.of_nat (length bs), addr p + k) :: fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ (p, k) :: O2)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz (addr p + off) /\ a1 = wz S /\ a2 = wz (Z.of_nat (length bs))
       /\ 0 <= off /\ off + Z.of_nat (length bs) <= k
       /\ (exists junk : list byte, rw_cells psegs m (addr p + off) [CB (length bs) junk])
       /\ bytes_at psegs m S (zbytes bs)
       /\ (S + Z.of_nat (length bs) <= addr p + off \/ addr p + off + Z.of_nat (length bs) <= S)
       /\ Forall (fun iv => snd iv <= addr p + off \/ addr p + off + Z.of_nat (length bs) <= fst iv)
            (fp_of addr (O1 ++ O2)))
    (fun _ _ m' a0' => a0' = wz (addr p + off) /\ bytes_at psegs m' (addr p + off) (zbytes bs)).

Theorem rt_memcpy_ok : rt_memcpy_cspec.
Proof using St ptr Cl addr env frame stk env_mem_inv own_write.
  unfold rt_memcpy_cspec, call_contract.
  intros O1 O2 p k off S bs ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m c s lo Henv (-> & -> & -> & Hoff & Hk & (junk & DST) & SRC & SEP & APART) Hlo Hsp Hfc.
  pose proof (env_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  apply implM_ret. unfold RT_MEMCPY.
  remember (addr p + off) as D eqn:ED0.
  pose proof (rw_cells_bound _ _ _ _ DST) as BD. cbn [cells_size csize] in BD. rewrite ?Nat.add_0_r in BD.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite length_zbytes in BS.
  assert (Hin : In (addr p, addr p + k) (fp_of addr (O1 ++ (p, k) :: O2))).
  { unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  destruct bs as [|b0 bs'].
  - (* n = 0: nothing is copied *)
    cbn [length Z.of_nat zbytes map] in *.
    eapply evt_mono.
    { apply (F_memcpy.memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz S) (wz 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6 F fc m [] []).
      - apply bytes_at_nil. pose proof (bv_unsigned_in_range 64 (wz S)) as R. unfold bv_modulus in R.
        change (Z.of_N 64) with 64 in R. lia.
      - reflexivity.
      - change (Z.to_nat (bv_unsigned (wz 0))) with 0%nat. apply F_memset.rw_cells_CB0.
        pose proof (bv_unsigned_in_range 64 (wz D)) as R. unfold bv_modulus in R. change (Z.of_N 64) with 64 in R. lia.
      - change (bv_unsigned (wz 0)) with 0. lia.
      - exact MI. }
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & _ & _).
    change (bv_unsigned (wz 0)) with 0 in MU.
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (O1 ++ (p, k) :: O2)) m m').
    { eapply munch_weaken; [| exact MU]. intros x _. cbn. split; [lia| exact I]. }
    destruct (own_write c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr].
    unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [apply (munch_keeps psegs _ _ m m' MU WM); intros x _; cbn; split; [lia| exact I]|].
    cbv beta. split; [reflexivity|]. apply bytes_at_nil. lia.
  - (* n > 0: both runs end below 2^64 *)
    remember (Z.of_nat (length (b0 :: bs'))) as n eqn:En0.
    assert (Hn1 : 1 <= n) by (cbn [length] in En0; lia).
    assert (ED : bv_unsigned (wz D) = D) by (apply unsigned_lit; lia).
    assert (ES : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (EN : bv_unsigned (wz n) = n) by (apply unsigned_lit; lia).
    assert (Lz : length (zbytes (b0 :: bs')) = Z.to_nat n) by (rewrite length_zbytes; lia).
    eapply evt_mono.
    { apply (F_memcpy.memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz S) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6 F fc m (zbytes (b0 :: bs')) junk).
      - rewrite ES. exact SRC.
      - rewrite EN. exact Lz.
      - rewrite ED, EN. replace (Z.to_nat n) with (length (b0 :: bs')) by lia. exact DST.
      - rewrite ED, ES, EN. exact SEP.
      - exact MI. }
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & RW & _).
    rewrite ED, EN in MU. rewrite ED, EN in RW.
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (O1 ++ (p, k) :: O2)) m m').
    { eapply munch_weaken; [| exact MU]. intros x [_ Ho].
      pose proof (outside_mem _ _ _ x Hin Ho) as NI. cbn. split; [lia| exact I]. }
    destruct (own_write c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr].
    unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [apply (munch_keeps psegs _ _ m m' MU WM); apply outside_one_of; constructor;
            [right; cbn [fst]; lia| exact APART]|].
    cbv beta. split; [reflexivity|].
    pose proof (rw_cells_bytes_at _ _ _ _ RW) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
Qed.

End Memcpy.

(** the same from [env_laws] *)
Corollary rt_memcpy_ok_laws : forall {St ptr Cl : Type} (addr : ptr -> Z)
    (env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop)
    (frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop)
    (client : Cl -> St -> word -> Z -> Z -> Prop) (stk : Z),
  env_laws psegs addr env frame client -> rt_memcpy_cspec addr env frame stk.
Proof.
  intros St ptr Cl addr env frame client stk (MI & _ & _ & _ & OW & _).
  exact (rt_memcpy_ok addr env frame stk MI OW).
Qed.
