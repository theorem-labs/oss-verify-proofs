(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Decode.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem ITree Nodes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Decode () := "I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree4respI47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes5nstepK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node08K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes@nstep_mm_vm_onlyK47Corelib4Init5Logic4True01I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes7vm_onlyI47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4prod00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes3nat00C4ELinuxProcessSemantics?LinuxProcessSem5State;eff_copyinsI47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode;WithCeiling8dec_brk0K47Corelib4Init9Datatypes6option01C45stdpp9bitvector;definitions;bv_unsignedC4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01I6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result00C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4Mmap9check_brkC45stdpp9bitvector;definitions7Z_to_bvK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result01C47Corelib4Init5Logic3notC4ELinuxProcessSemantics?LinuxProcessSem3RunDspurious_refusal_cfgC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2FO6FOCore@alloc_forced_cfgC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes:pure_inputK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes=nstep_brk_iffI4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00K4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4andbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap8brk_r_okC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude:listNN_eqbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap9brk_zerosC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap:brk_unmapsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap=with_brk_nextK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result02K47Corelib4Init9Datatypes4bool01C47Corelib4Init9Datatypes9andb_propC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC4ELinuxProcessSemantics?LinuxProcessSem2Fs9bv_eqb_eqC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude=listNN_eqb_eqC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3ltbC4ELinuxProcessSemantics?LinuxProcessSem5State?page_round_up_ZK47Corelib4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z3subK47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z:ltb_irreflC47Corelib4Init5Logic7f_equalC4ELinuxProcessSemantics?LinuxProcessSem5State?vm_forget_rangeC56Stdlib6ZArith6BinInt1Z3addI47Corelib4Init9Datatypes:comparison00I4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00I4ELinuxProcessSemantics?LinuxProcessSem5State7VmState00K47Corelib4Init9Datatypes:comparison01K47Corelib4Init9Datatypes:comparison02K47Corelib4Init9Datatypes:comparison03C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap>brk_page_rangeC4ELinuxProcessSemantics?LinuxProcessSem5State;with_vmmapsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap>brk_model_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode;WithCeilingFm_vmmaps_with_brk_nextI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00C47Corelib4Init5Logic9False_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section WithCeiling.
Context {CE : Ceiling}.

Definition errno_of (r : word) : option Z :=
  if (2^64 - 4095 <=? bv_unsigned r)%Z then Some (2^64 - bv_unsigned r)%Z else None.

Lemma errno_of_Some : forall r e, errno_of r = Some e -> r = errno_ret e /\ (1 <= e <= 4095)%Z.
Proof.
  intros r e H. unfold errno_of in H. pose proof (bv_unsigned_in_range 64 r) as R. unfold bv_modulus in R.
  destruct (Z.leb_spec0 (2^64 - 4095) (bv_unsigned r)); [|discriminate]. inversion H; subst.
  split; [|lia]. apply bv_eq. unfold errno_ret. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  replace (- (2 ^ 64 - bv_unsigned r))%Z with (bv_unsigned r + (-1) * 2^64)%Z by lia.
  rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma errno_of_errno_ret : forall e, (1 <= e <= 4095)%Z -> errno_of (errno_ret e) = Some e.
Proof.
  intros e He. unfold errno_of. rewrite errno_ret_unsigned by lia. unfold two_pow_64.
  destruct (Z.leb_spec0 (2^64 - 4095) (2^64 - e)); [|lia]. f_equal. lia.
Qed.

Lemma errno_of_small : forall r, (bv_unsigned r <= 2^64 - 4096)%Z -> errno_of r = None.
Proof. intros r H. unfold errno_of. destruct (Z.leb_spec0 (2^64 - 4095) (bv_unsigned r)); [lia|reflexivity]. Qed.

Lemma errno_of_lit : forall z, (0 <= z <= 2^64 - 4096)%Z -> errno_of (Z_to_bv 64 z) = None.
Proof. intros. apply errno_of_small. rewrite unsigned_lit by lia. lia. Qed.

Inductive sret : Type := SErr (e : Z) | SVal (v : Z).

Definition dec_plain (ok : Z -> bool) (rsp : resp) : option sret :=
  match rsp with
  | mkEffectU r [] [] [] [] [] =>
      match errno_of r with
      | Some e => Some (SErr e)
      | None => if ok (bv_unsigned r) then Some (SVal (bv_unsigned r)) else None
      end
  | _ => None
  end.

Lemma dec_plain_Some : forall ok rsp a, dec_plain ok rsp = Some a ->
  match a with
  | SErr e => rsp = efferr e /\ (1 <= e <= 4095)%Z
  | SVal v => rsp = eff0 (Z_to_bv 64 v) /\ ok v = true /\ (0 <= v <= 2^64 - 4096)%Z
  end.
Proof.
  intros ok [r ws zs us cs ci] a H. unfold dec_plain in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (errno_of r) as [e|] eqn:E.
  - inversion H; subst. apply errno_of_Some in E as [-> He]. split; [reflexivity|exact He].
  - destruct (ok (bv_unsigned r)) eqn:Hok; [|discriminate]. inversion H; subst.
    pose proof (bv_unsigned_in_range 64 r) as R. unfold bv_modulus in R.
    unfold errno_of in E. destruct (Z.leb_spec0 (2^64 - 4095) (bv_unsigned r)); [discriminate|].
    unfold eff0. rewrite Z_to_bv_bv_unsigned. repeat split; try reflexivity; try exact Hok; lia.
Qed.

Lemma dec_plain_err : forall ok e, (1 <= e <= 4095)%Z -> dec_plain ok (efferr e) = Some (SErr e).
Proof. intros ok e He. unfold dec_plain, efferr, eff0. rewrite errno_of_errno_ret by lia. reflexivity. Qed.

Lemma dec_plain_val : forall ok z, (0 <= z <= 2^64 - 4096)%Z -> ok z = true ->
  dec_plain ok (eff0 (Z_to_bv 64 z)) = Some (SVal z).
Proof.
  intros ok z Hz Hok. unfold dec_plain, eff0. rewrite errno_of_lit by lia.
  rewrite unsigned_lit by lia. rewrite Hok. reflexivity.
Qed.

Inductive read_ans : Type := RdErr (e : Z) | RdData (bs : list byte).

Definition dec_read (buf count : Z) (rsp : resp) : option read_ans :=
  match rsp with
  | mkEffectU r [] [] [] [] [] =>
      match errno_of r with
      | Some e => Some (RdErr e)
      | None => if (bv_unsigned r =? 0)%Z then Some (RdData []) else None
      end
  | mkEffectU r [(a, bs)] [] [] [] [] =>
      if bv_eqb a (Z_to_bv 64 buf) && (1 <=? Z.of_nat (length bs))%Z
         && (Z.of_nat (length bs) <=? count)%Z && (bv_unsigned r =? Z.of_nat (length bs))%Z
      then Some (RdData bs) else None
  | _ => None
  end.

Lemma dec_read_Some : forall buf count rsp a, (0 <= count)%Z -> dec_read buf count rsp = Some a ->
  match a with
  | RdErr e => rsp = efferr e /\ (1 <= e <= 4095)%Z
  | RdData bs => rsp = mkEffect (Z_to_bv 64 (Z.of_nat (length bs))) (delivered_writes (Z_to_bv 64 buf) bs) []
                 /\ (Z.of_nat (length bs) <= count)%Z
  end.
Proof.
  intros buf count [r ws zs us cs ci] a Hc H. unfold dec_read in H.
  destruct ws as [|[a0 bs] [|? ?]]; try discriminate.
  - destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (errno_of r) as [e|] eqn:E.
    + inversion H; subst. apply errno_of_Some in E as [-> He]. split; [reflexivity|exact He].
    + destruct (Z.eqb_spec (bv_unsigned r) 0); [|discriminate]. inversion H; subst. cbn.
      split; [|lia]. f_equal. apply bv_eq. rewrite unsigned_lit by lia. assumption.
  - destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (bv_eqb a0 (Z_to_bv 64 buf)) eqn:E1; [|discriminate].
    destruct (Z.leb_spec0 1 (Z.of_nat (length bs))); [|discriminate].
    destruct (Z.leb_spec0 (Z.of_nat (length bs)) count); [|discriminate].
    destruct (Z.eqb_spec (bv_unsigned r) (Z.of_nat (length bs))); [|discriminate].
    cbn [andb] in H. inversion H; subst. apply bv_eqb_eq in E1. subst a0.
    destruct bs as [|b bs']; [cbn in *; lia|]. cbn [delivered_writes]. split; [|lia].
    f_equal. apply bv_eq. rewrite unsigned_lit. { assumption. }
    pose proof (bv_unsigned_in_range 64 r). unfold bv_modulus in *. lia.
Qed.

Definition dec_writev (total : Z) (rsp : resp) : option Z :=
  match rsp with
  | mkEffectU r [] [] [] [] [] =>
      if ((total =? 0)%Z && (bv_unsigned r =? 0)%Z)
         || ((1 <=? bv_unsigned r)%Z && (bv_unsigned r <=? total)%Z)
      then Some (bv_unsigned r) else None
  | _ => None
  end.

Lemma dec_writev_Some : forall total rsp k, dec_writev total rsp = Some k ->
  rsp = eff0 (Z_to_bv 64 k) /\ ((total = 0 /\ k = 0) \/ (1 <= k <= total))%Z /\ (0 <= k < 2^64)%Z.
Proof.
  intros total [r ws zs us cs ci] k H. unfold dec_writev in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  pose proof (bv_unsigned_in_range 64 r) as R. unfold bv_modulus in R.
  destruct (Z.eqb_spec total 0); destruct (Z.eqb_spec (bv_unsigned r) 0);
  destruct (Z.leb_spec0 1 (bv_unsigned r)); destruct (Z.leb_spec0 (bv_unsigned r) total); cbn [andb orb] in H;
  try discriminate; inversion H; subst; unfold eff0; rewrite Z_to_bv_bv_unsigned; (split; [reflexivity| lia]).
Qed.

Definition dec_open : resp -> option sret := dec_plain (fun v => (3 <=? v)%Z && (v <=? 4096)%Z).

Definition dec_close : resp -> option sret := dec_plain (fun v => (v =? 0)%Z).

Definition dec_ioctl : resp -> option sret := dec_plain (fun _ => false).

Definition dec_set_tid (rsp : resp) : option Z :=
  match rsp with
  | mkEffectU r [] [] [] [] [] =>
      if (0 <? bv_unsigned r)%Z && (bv_unsigned r <? PID_MAX_ENVELOPE)%Z then Some (bv_unsigned r) else None
  | _ => None
  end.

Definition dec_exit (rsp : resp) : option Empty_set := None.

Lemma dec_set_tid_Some : forall rsp t, dec_set_tid rsp = Some t ->
  rsp = eff0 (Z_to_bv 64 t) /\ (0 < t < PID_MAX_ENVELOPE)%Z.
Proof.
  intros [r ws zs us cs ci] t H. unfold dec_set_tid in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (Z.ltb_spec0 0 (bv_unsigned r)); [|discriminate].
  destruct (Z.ltb_spec0 (bv_unsigned r) PID_MAX_ENVELOPE); [|discriminate]. inversion H; subst.
  unfold eff0. rewrite Z_to_bv_bv_unsigned. split; [reflexivity|lia].
Qed.

Definition dec_brk0 (rsp : resp) : option Z :=
  match rsp with mkEffectU r [] [] [] [] [] => Some (bv_unsigned r) | _ => None end.

Lemma dec_brk0_Some : forall rsp b, dec_brk0 rsp = Some b -> rsp = eff0 (Z_to_bv 64 b) /\ (0 <= b < 2^64)%Z.
Proof.
  intros [r ws zs us cs ci] b H. unfold dec_brk0 in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate]. inversion H; subst.
  pose proof (bv_unsigned_in_range 64 r) as R. unfold bv_modulus in R.
  unfold eff0. rewrite Z_to_bv_bv_unsigned. split; [reflexivity|lia].
Qed.

Definition brk_new_pages (cur req : Z) : option (Z * Z) :=
  let lo := page_round_up_Z cur in let hi := page_round_up_Z req in
  if (lo <? hi)%Z then Some (lo, hi - lo)%Z else None.

Definition zeros_of (p : option (Z * Z)) : list (word * word) :=
  match p with Some (lo, n) => [(wa lo, Z_to_bv 64 n)] | None => [] end.

Inductive brk_ans : Type := BrkGrown | BrkSame.

Definition dec_brk (cur req : Z) (rsp : resp) : option brk_ans :=
  match rsp with
  | mkEffectU r [] zs [] [] [] =>
      if (bv_unsigned r =? cur)%Z && match zs with [] => true | _ => false end then Some BrkSame
      else if (bv_unsigned r =? req)%Z && (req <=? alloc_ceiling)%Z && listNN_eqb zs (zeros_of (brk_new_pages cur req)) then Some BrkGrown
      else None
  | _ => None
  end.

Lemma dec_brk_Some : forall cur req rsp a, dec_brk cur req rsp = Some a ->
  match a with
  | BrkSame => rsp = eff0 (Z_to_bv 64 cur)
  | BrkGrown => rsp = mkEffect (Z_to_bv 64 req) [] (zeros_of (brk_new_pages cur req)) /\ (req <= alloc_ceiling)%Z
  end.
Proof.
  intros cur req [r ws zs us cs ci] a H. unfold dec_brk in H.
  destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
  destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
  destruct (Z.eqb_spec (bv_unsigned r) cur).
  - destruct zs.
    + cbn [andb] in H. inversion H; subst. unfold eff0. rewrite Z_to_bv_bv_unsigned. reflexivity.
    + cbn [andb] in H. destruct (Z.eqb_spec (bv_unsigned r) req); [|discriminate].
      destruct (Z.leb_spec req alloc_ceiling); [|discriminate]. cbn [andb] in H.
      destruct (listNN_eqb _ _) eqn:E; [|discriminate]. inversion H; subst. apply listNN_eqb_eq in E.
      rewrite <- E, Z_to_bv_bv_unsigned. split; [reflexivity| assumption].
  - cbn [andb] in H. destruct (Z.eqb_spec (bv_unsigned r) req); [|discriminate].
    destruct (Z.leb_spec req alloc_ceiling); [|discriminate]. cbn [andb] in H.
    destruct (listNN_eqb _ _) eqn:E; [|discriminate]. inversion H; subst. apply listNN_eqb_eq in E.
    rewrite <- E, Z_to_bv_bv_unsigned. split; [reflexivity| assumption].
Qed.

Inductive mmap_ans : Type := MmErr (e : Z) | MmOk (a : Z).

Definition avoids (a n : Z) (avoid : list (Z * Z)) : bool :=
  forallb (fun iv => (a + n <=? fst iv)%Z || (snd iv <=? a)%Z) avoid.

Definition mmap_len (len : Z) : Z := page_round_up_Z len.

Definition mmap_addr_ok (len : Z) (avoid : list (Z * Z)) (a : Z) : bool :=
  (a mod page_size =? 0)%Z && (0 <? a)%Z && (a + mmap_len len <=? alloc_ceiling)%Z && avoids a (mmap_len len) avoid.

Definition dec_mmap (len : Z) (avoid : list (Z * Z)) (rsp : resp) : option mmap_ans :=
  match rsp with
  | mkEffectU r [] [] [] [] [] => match errno_of r with Some e => Some (MmErr e) | None => None end
  | mkEffectU r [] [(a, n)] [] [] [] =>
      if bv_eqb a r && bv_eqb n (Z_to_bv 64 (mmap_len len)) && mmap_addr_ok len avoid (bv_unsigned r)
      then Some (MmOk (bv_unsigned r)) else None
  | _ => None
  end.

Definition dec_mmap_none (len : Z) (avoid : list (Z * Z)) (rsp : resp) : option mmap_ans :=
  match rsp with
  | mkEffectU r [] [] [] [] [] => match errno_of r with Some e => Some (MmErr e) | None => None end
  | mkEffectU r [] [] [(a, n)] [] [] =>
      if bv_eqb a r && bv_eqb n (Z_to_bv 64 (mmap_len len)) && mmap_addr_ok len avoid (bv_unsigned r)
      then Some (MmOk (bv_unsigned r)) else None
  | _ => None
  end.

Lemma mmap_addr_ok_true : forall len avoid a, mmap_addr_ok len avoid a = true ->
  (a mod page_size = 0 /\ 0 < a /\ a + mmap_len len <= alloc_ceiling)%Z /\ avoids a (mmap_len len) avoid = true.
Proof.
  intros len avoid a H. unfold mmap_addr_ok in H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.eqb_eq in H1. apply Z.ltb_lt in H2. apply Z.leb_le in H3. auto.
Qed.

Lemma dec_mmap_Some : forall len avoid rsp x, dec_mmap len avoid rsp = Some x ->
  match x with
  | MmErr e => rsp = efferr e /\ (1 <= e <= 4095)%Z
  | MmOk a => rsp = mkEffect (Z_to_bv 64 a) [] [(wa a, Z_to_bv 64 (mmap_len len))] /\ mmap_addr_ok len avoid a = true
  end.
Proof.
  intros len avoid [r ws zs us cs ci] x H. unfold dec_mmap in H.
  destruct ws; [|discriminate]. destruct zs as [|[a n] [|? ?]]; try discriminate.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate]. destruct (errno_of r) eqn:E; [|discriminate]. inversion H; subst.
    apply errno_of_Some in E as [-> He]. auto.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (bv_eqb a r) eqn:E1; [|discriminate]. destruct (bv_eqb n _) eqn:E2; [|discriminate].
    destruct (mmap_addr_ok len avoid (bv_unsigned r)) eqn:E3; [|discriminate]. cbn [andb] in H. inversion H; subst.
    apply bv_eqb_eq in E1. apply bv_eqb_eq in E2. subst. unfold wa. rewrite Z_to_bv_bv_unsigned. auto.
Qed.

Lemma dec_mmap_none_Some : forall len avoid rsp x, dec_mmap_none len avoid rsp = Some x ->
  match x with
  | MmErr e => rsp = efferr e /\ (1 <= e <= 4095)%Z
  | MmOk a => rsp = mkEffectU (Z_to_bv 64 a) [] [] [(wa a, Z_to_bv 64 (mmap_len len))] [] [] /\ mmap_addr_ok len avoid a = true
  end.
Proof.
  intros len avoid [r ws zs us cs ci] x H. unfold dec_mmap_none in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us as [|[a n] [|? ?]]; try discriminate; destruct cs; try discriminate; destruct ci; try discriminate.
  - destruct (errno_of r) eqn:E; [|discriminate]. inversion H; subst. apply errno_of_Some in E as [-> He]. auto.
  - destruct (bv_eqb a r) eqn:E1; [|discriminate]. destruct (bv_eqb n _) eqn:E2; [|discriminate].
    destruct (mmap_addr_ok len avoid (bv_unsigned r)) eqn:E3; [|discriminate]. cbn [andb] in H. inversion H; subst.
    apply bv_eqb_eq in E1. apply bv_eqb_eq in E2. subst. unfold wa. rewrite Z_to_bv_bv_unsigned. auto.
Qed.

Inductive range_ans : Type := RgErr (e : Z) | RgDone (changed : bool).

Definition dec_munmap (addr len : Z) (rsp : resp) : option range_ans :=
  match rsp with
  | mkEffectU r [] [] [] [] [] =>
      match errno_of r with Some e => Some (RgErr e) | None => if (bv_unsigned r =? 0)%Z then Some (RgDone false) else None end
  | mkEffectU r [] [] [(a, n)] [] [] =>
      if (bv_unsigned r =? 0)%Z && bv_eqb a (Z_to_bv 64 addr) && bv_eqb n (Z_to_bv 64 (mmap_len len))
      then Some (RgDone true) else None
  | _ => None
  end.

Definition dec_mprotect (addr len : Z) (rsp : resp) : option range_ans :=
  match rsp with
  | mkEffectU r [] [] [] [] [] =>
      match errno_of r with Some e => Some (RgErr e) | None => if (bv_unsigned r =? 0)%Z then Some (RgDone false) else None end
  | mkEffectU r [] [(a, n)] [] [] [] =>
      if (bv_unsigned r =? 0)%Z && bv_eqb a (Z_to_bv 64 addr) && bv_eqb n (Z_to_bv 64 (mmap_len len))
      then Some (RgDone true) else None
  | _ => None
  end.

Lemma dec_munmap_Some : forall addr len rsp x, dec_munmap addr len rsp = Some x ->
  match x with
  | RgErr e => rsp = efferr e /\ (1 <= e <= 4095)%Z
  | RgDone false => rsp = eff0 (Z_to_bv 64 0)
  | RgDone true => rsp = mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 addr, Z_to_bv 64 (mmap_len len))] [] []
  end.
Proof.
  intros addr len [r ws zs us cs ci] x H. unfold dec_munmap in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us as [|[a n] [|? ?]]; try discriminate; destruct cs; try discriminate; destruct ci; try discriminate.
  - destruct (errno_of r) eqn:E. { inversion H; subst. apply errno_of_Some in E as [-> He]. auto. }
    destruct (Z.eqb_spec (bv_unsigned r) 0); [|discriminate]. inversion H; subst.
    unfold eff0. f_equal. apply bv_eq. rewrite unsigned_lit by lia. assumption.
  - destruct (Z.eqb_spec (bv_unsigned r) 0); [|discriminate].
    destruct (bv_eqb a _) eqn:E1; [|discriminate]. destruct (bv_eqb n _) eqn:E2; [|discriminate].
    cbn [andb] in H. inversion H; subst. apply bv_eqb_eq in E1. apply bv_eqb_eq in E2. subst.
    f_equal. apply bv_eq. rewrite unsigned_lit by lia. assumption.
Qed.

Lemma dec_mprotect_Some : forall addr len rsp x, dec_mprotect addr len rsp = Some x ->
  match x with
  | RgErr e => rsp = efferr e /\ (1 <= e <= 4095)%Z
  | RgDone false => rsp = eff0 (Z_to_bv 64 0)
  | RgDone true => rsp = mkEffect (Z_to_bv 64 0) [] [(Z_to_bv 64 addr, Z_to_bv 64 (mmap_len len))]
  end.
Proof.
  intros addr len [r ws zs us cs ci] x H. unfold dec_mprotect in H.
  destruct ws; [|discriminate]. destruct zs as [|[a n] [|? ?]]; try discriminate.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (errno_of r) eqn:E. { inversion H; subst. apply errno_of_Some in E as [-> He]. auto. }
    destruct (Z.eqb_spec (bv_unsigned r) 0); [|discriminate]. inversion H; subst.
    unfold eff0. f_equal. apply bv_eq. rewrite unsigned_lit by lia. assumption.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate]. destruct (Z.eqb_spec (bv_unsigned r) 0); [|discriminate].
    destruct (bv_eqb a _) eqn:E1; [|discriminate]. destruct (bv_eqb n _) eqn:E2; [|discriminate].
    cbn [andb] in H. inversion H; subst. apply bv_eqb_eq in E1. apply bv_eqb_eq in E2. subst.
    f_equal. apply bv_eq. rewrite unsigned_lit by lia. assumption.
Qed.

Lemma length_file_read_le_count : forall data off count,
  (0 <= count < 2^64)%Z -> (Z.of_nat (length (file_read data off (Z_to_bv 64 count))) <= count)%Z.
Proof.
  intros data off count Hc. rewrite file_read_unguarded, firstn_length.
  unfold word_to_nat. rewrite unsigned_lit by lia. lia.
Qed.

Lemma nstep_dec_read : forall fd buf count mo rsp mo' evs,
  (0 <= count < 2^64)%Z ->
  nstep (NRead fd buf count) mo rsp mo' evs ->
  evs = [] /\
  exists a, dec_read buf count rsp = Some a /\
  match a with
  | RdErr e => mo' = mo /\
      ((e = EBADF /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None)
       \/ (e = EISDIR /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some FdDir))
  | RdData bs => exists p off data,
      fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\
      fs_lookup (m_fs mo) p = Some data /\
      bs = file_read data off (Z_to_bv 64 count) /\
      mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo
  end.
Proof.
  intros fd buf count mo rsp mo' evs Hc [-> H]. split; [reflexivity|].
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off| |sk|pi pw|rd wr| |si sside sst|ectx|fam|ai aaf]|] eqn:Hlk; try contradiction.
  - destruct (fs_lookup (m_fs mo) p) as [data|] eqn:Hfs; [|contradiction]. destruct H as [-> ->].
    set (bs := file_read data off (Z_to_bv 64 count)).
    pose proof (length_file_read_le_count data off count Hc) as Hl. fold bs in Hl.
    exists (RdData bs). split.
    + unfold dec_read. destruct bs as [|b bs'] eqn:Ebs; cbn [delivered_writes].
      * unfold len_word. cbn [length Z.of_nat]. rewrite errno_of_lit by lia. reflexivity.
      * rewrite bv_eqb_refl. unfold len_word. rewrite unsigned_lit by (cbn [length] in *; lia).
        rewrite Z.eqb_refl.
        replace (1 <=? Z.of_nat (length (b :: bs')))%Z with true by (symmetry; apply Z.leb_le; cbn; lia).
        replace (Z.of_nat (length (b :: bs')) <=? count)%Z with true by (symmetry; apply Z.leb_le; lia).
        reflexivity.
    + exists p, off, data. auto.
  - destruct H as [-> ->]. exists (RdErr EISDIR). split; [reflexivity| auto].
  - destruct H as [-> ->]. exists (RdErr EBADF). split; [reflexivity| auto].
Qed.

Lemma nstep_dec_writev : forall fd bufs mo rsp mo' evs,
  (Z.of_nat (length (concat bufs)) < 2^64)%Z ->
  nstep (NWritev fd bufs) mo rsp mo' evs ->
  mo' = mo /\
  exists k, dec_writev (Z.of_nat (length (concat bufs))) rsp = Some (Z.of_nat k)
    /\ (k <= length (concat bufs))%nat
    /\ (k = 0%nat <-> concat bufs = [])
    /\ evs = map (WriteEv (Z_to_bv 64 fd)) (firstn k (concat bufs)).
Proof.
  intros fd bufs mo rsp mo' evs Hl [-> H]. split; [reflexivity|].
  destruct H as [(Hnil & -> & ->) | (k & Hk & -> & ->)].
  - exists 0%nat. rewrite Hnil. cbn [length Z.of_nat firstn map]. split; [|split; [lia| split; [tauto|reflexivity]]].
    unfold dec_writev, eff0. cbn. reflexivity.
  - exists k. split; [|split; [lia| split; [|reflexivity]]].
    + unfold dec_writev, eff0. rewrite unsigned_lit by lia.
      replace ((1 <=? Z.of_nat k)%Z && (Z.of_nat k <=? Z.of_nat (length (concat bufs)))%Z) with true
        by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
      rewrite orb_true_r. reflexivity.
    + split; [intros ->; exfalso; lia|]. intros E. rewrite E in Hk. cbn in Hk. lia.
Qed.

Lemma openat_errnos_range : forall e, In e openat_errnos -> (1 <= e <= 4095)%Z.
Proof. intros e H. cbn in H. unfold ENOMEM, EACCES, EMFILE, ENFILE in H. lia. Qed.

Lemma nstep_dec_open : forall path mo rsp mo' evs,
  minv mo ->
  nstep (NOpen path) mo rsp mo' evs ->
  evs = [] /\
  exists a, dec_open rsp = Some a /\
  match a with
  | SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
  | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z
      /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
      /\ exists ent, (ent = FdDir \/ ent = FdFile path (Z_to_bv 64 0))
         /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo
  end.
Proof.
  intros path mo rsp mo' evs Hminv [-> H]. split; [reflexivity|].
  assert (Herr : forall e, (1 <= e <= 4095)%Z -> rsp = efferr e -> mo' = mo ->
            exists a, dec_open rsp = Some a /\
            match a with SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
            | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
                /\ exists ent, (ent = FdDir \/ ent = FdFile path (Z_to_bv 64 0)) /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo end).
  { intros e He -> ->. exists (SErr e). split; [apply dec_plain_err; exact He| auto]. }
  assert (Hres : forall ent, (ent = FdDir \/ ent = FdFile path (Z_to_bv 64 0)) -> open_result mo ent rsp mo' ->
            exists a, dec_open rsp = Some a /\
            match a with SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
            | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
                /\ exists ent, (ent = FdDir \/ ent = FdFile path (Z_to_bv 64 0)) /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo end).
  { intros ent Hent [(e & HIn & -> & ->) | (Hlk & -> & ->)].
    - apply (Herr e); [apply openat_errnos_range; exact HIn | reflexivity | reflexivity].
    - pose proof (alloc_fd_range mo Hminv Hlk) as Hr.
      exists (SVal (bv_unsigned (alloc_fd (m_fds mo)))). split.
      + unfold dec_open. rewrite <- (Z_to_bv_bv_unsigned (alloc_fd (m_fds mo))) at 1.
        apply dec_plain_val; [lia|]. apply andb_true_intro; split; apply Z.leb_le; lia.
      + rewrite Z_to_bv_bv_unsigned. split; [reflexivity|]. split; [lia|]. split; [exact Hlk|]. exists ent. auto. }
  destruct (path_max <=? length path)%nat. { destruct H as [-> ->]. apply (Herr ENAMETOOLONG); try reflexivity. unfold ENAMETOOLONG; lia. }
  destruct path as [|c path']. { destruct H as [-> ->]. apply (Herr ENOENT); try reflexivity. unfold ENOENT; lia. }
  destruct (path_eqb (c :: path') dot_path). { apply (Hres FdDir); [left; reflexivity| exact H]. }
  destruct (fs_lookup (m_fs mo) (c :: path')).
  - apply (Hres (FdFile (c :: path') (Z_to_bv 64 0))); [right; reflexivity| exact H].
  - destruct H as [-> ->]. apply (Herr ENOENT); try reflexivity. unfold ENOENT; lia.
Qed.

Lemma nstep_dec_close : forall fd mo rsp mo' evs,
  nstep (NClose fd) mo rsp mo' evs ->
  evs = [] /\
  exists a, dec_close rsp = Some a /\
  match a with
  | SErr e => e = EBADF /\ mo' = mo /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
  | SVal v => v = 0%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) <> None
      /\ mo' = with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo
  end.
Proof.
  intros fd mo rsp mo' evs (-> & _ & H). split; [reflexivity|].
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) eqn:Hlk; destruct H as [-> ->].
  - exists (SVal 0). split; [apply dec_plain_val; [lia|reflexivity]|]. repeat split; congruence.
  - exists (SErr EBADF). split; [apply dec_plain_err; unfold EBADF; lia|]. auto.
Qed.

Lemma nstep_dec_ioctl : forall fd req mo rsp mo' evs,
  nstep (NIoctl fd req) mo rsp mo' evs ->
  dec_ioctl rsp = Some (SErr ENOTTY) /\ mo' = mo /\ evs = [].
Proof.
  intros fd req mo rsp mo' evs (-> & -> & ->). split; [|auto]. apply dec_plain_err. unfold ENOTTY; lia.
Qed.

Lemma nstep_dec_set_tid : forall mo rsp mo' evs,
  minv mo ->
  nstep NSetTid mo rsp mo' evs ->
  evs = [] /\
  exists t, dec_set_tid rsp = Some t /\ (0 < t < PID_MAX_ENVELOPE)%Z /\
  ((m_tid mo = Some (Z_to_bv 64 t) /\ mo' = mo) \/ (m_tid mo = None /\ mo' = with_tid (Z_to_bv 64 t) mo)).
Proof.
  intros mo rsp mo' evs Hminv (-> & tw & -> & H). split; [reflexivity|].
  exists (bv_unsigned tw). rewrite Z_to_bv_bv_unsigned.
  assert (Hr : (0 < bv_unsigned tw < PID_MAX_ENVELOPE)%Z).
  { destruct (m_tid mo) as [t0|] eqn:E.
    - destruct H as [-> _]. destruct Hminv as (_ & _ & _ & _ & _ & _ & _ & _ & MT & _). exact (MT _ E).
    - exact (proj1 H). }
  split.
  - unfold dec_set_tid, eff0. destruct Hr as [H1 H2]. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. rewrite H1, H2. reflexivity.
  - split; [exact Hr|]. destruct (m_tid mo) as [t0|]; destruct H as [H0 ->]; [left; subst; auto| right; auto].
Qed.

Lemma nstep_exit_none : forall c mo rsp mo' evs, nstep (NExit c) mo rsp mo' evs -> False.
Proof. intros c mo rsp mo' evs H. exact H. Qed.

Lemma m_vmmaps_vm_forget_range : forall lo hi m, m_vmmaps (vm_forget_range lo hi m) = m_vmmaps m.
Proof. reflexivity. Qed.

Lemma m_vmmaps_forget_vm_ranges : forall rs m, m_vmmaps (forget_vm_ranges rs m) = m_vmmaps m.
Proof.
  induction rs as [|[a n] rs IH]; intros m; cbn [forget_vm_ranges]; [reflexivity|].
  rewrite IH. apply m_vmmaps_vm_forget_range.
Qed.

Lemma m_vmmaps_with_brk_next : forall m req r,
  m_vmmaps (with_brk_next m req r) = brk_model_next (m_vmmaps m) req r.
Proof. intros. unfold with_brk_next. rewrite m_vmmaps_forget_vm_ranges. reflexivity. Qed.

Lemma m_vmmaps_with_mmap_destroyed : forall a n h m, m_vmmaps (with_mmap_destroyed a n h m) = h.
Proof. intros. unfold with_mmap_destroyed. rewrite m_vmmaps_vm_forget_range. reflexivity. Qed.

Lemma m_vmmaps_with_mmap_backing_plain : forall flags a n m,
  mmap_noreserve_b flags = false -> m_vmmaps (with_mmap_backing flags a n m) = m_vmmaps m.
Proof. intros flags a n m H. unfold with_mmap_backing. rewrite H. reflexivity. Qed.

Lemma nstep_dec_brk0 : forall mo rsp mo' evs,
  nstep (NBrk 0) mo rsp mo' evs ->
  evs = [] /\ dec_brk0 rsp = Some (bv_unsigned (vm_brk (m_vmmaps mo))) /\ vm_only mo mo'
  /\ vm_brk (m_vmmaps mo') = vm_brk (m_vmmaps mo).
Proof.
  ltac2:(KReplay.run1 (kr_t_Decode ()) [] "p%1p%2p%3p'2g0000S10g000fS11Q10g002;S12g002[S13O1g003QS14g004gS15g006>S16O1f3f2f1f0O5g006\Q15Q16O1f4f3f2f1g008=S17f0O7g008YS18g0094S19f4f2O2Q18g00:LS1:Q12Q13O1f1g00:fS1;Q13O1O3Q1:Q12g00;FS1<g00;fS1=g00<IS1>g00<gS1?Q1?Q1?Q1?Q1?Q1?g00=LS1@O1O1O1S1AO1O1O1O1S1BO1S1Cg00>1O2S1DO1S1Eg00>PS1Ff3O1Q1;Q1DO1S1GO3O2O2Q18Q19f5f3O2Q18Q1:Q12Q13O1f2Q1;Q13O1O3S1HQ1:Q1EQ1Ff4O1Q1GO3O2Q18Q1:Q12Q13O1f3Q1;Q13O1O3Q18Q1:g00?JS1Ig00?lS1JO1g00@JS1Kf5O1g00B0S1LQ1Jg00BRS1MQ1Bg00C<S1Ng00D1S1Of6O1O1S1PO2O2O3Q18Q19f6f4O2Q1:Q1CQ1NQ1Of4O1O1Q1PO3O2O2O2f0Q19f7f5O2Q18Q1:Q12Q13O1f5Q1;Q13O1O3Q1:Q1EQ1Ff7O1Q1GO3O2Q18Q1:Q12Q13O1f6Q1;Q13O1O3Q1:Q1EQ1Ff8O1Q1GO3Q18Q1:Q12Q13O1f7Q1;Q13O1O3Q18Q1:Q1IQ1JO1Q1Kf9O1Q1LQ1JQ1MQ1BQ1NQ1Of:O1O1S1QO2O2O3Q18Q19f:f8O2Q1:Q1CQ1NQ1Of8O1O1Q1QO3O2O2O2f0Q1:Q12Q13O1f8Q1;Q13O1O3g00DhS1RQ12Q13O1Q1;Q13O1Q12Q13O1Q14Q15Q16O1f=f<f;f0O5Q1:Q1EQ1Ff=O1Q1GO3Q18Q1HQ18Q1:Q1IQ1JO1Q1Kf>O1Q1LQ1JQ1MQ1BQ1NQ1Of?O1O1S1SO2O2O3Q18Q19f?f=O2Q1:Q1CQ1NQ1Of=O1O1Q1SO3O2O2O2pB1000i201HpB1120i213evspB0121Q14Q15Q16O1f<f;f:Q1;Q13O1O5Q1:Q1EQ1Ff<O1Q1GO3g00EFS1TQ1:Q12Q13O1Q1;Q13O1Q1;Q13O1O3Q18Q1:Q1IQ1JO1Q1Kf=O1Q1LQ1JQ1MQ1BQ1NQ1Of>O1O1S1UO2O2O3Q18Q19f>f<O2Q1:Q1CQ1NQ1Of<O1O1Q1UO3O2O2g00EaS1VQ12Q13O1Q1;Q13O1O2Q1JQ10Q11Q10Q12Q13O1Q18Q14Q15f4O1f3f2f1f0O5Q18Q1:g00F;S1Wg00GES1Xg00HJS1YQ1Bf5O2S1Zf3f4O3g00I0S1[f2f1O2O3g00J:S1\g00JSS1]g00KTS1^g00M5S1_g00NPQ1?g00NnS1`Q1`Q1?Q1`Q1?Q1`Q1@O1O1O1O1O1O1O1O1S1ag00OSS1bQ1CQ1ZQ1;Q1CO1S1cO3O2f4f3O4O1O2pB1000S1dQ18Q1:Q1WQ1XQ1YQ1Bf4O2S1ef2f3O3Q1[f1f0O2O3Q1\Q1]Q1^Q1_Q1aQ1bQ1CQ1eQ1cO3O2f3f2O4O1O2Q14Q15f5O1f4f3f2f1O5S1fpB1000Q1fQ18Q1:Q1WQ1XQ1YQ1Bf6O2S1gf4f5O3Q1[f3f2O2O3Q1\Q1]Q1^Q1_Q1aQ1bQ1CQ1gQ1cO3O2f5f4O4O1O2pB1000g00P3f4f3f2f1f0O5f1n2111000010120000000pB0121i223mo'pB0122i233effpB0123i242mopB0124i253reqpB0125Q1JQ10Q11Q10Q12Q13O1Q1dpB1121pB1122pB1123pB1124pB1125f0Q16f?f>f=Q1;Q13O1f2O6Q18Q1:Q1WQ1XQ1YQ1BQ16O2S1hf>f?O3Q1[f=Q1;Q13O1O2O3Q1\Q1]Q1^Q1_Q1aQ1bQ1CQ1hQ1cO3O2S1if?f>O4O1O2Q18Q1:Q1WQ1XQ1hf?f@O3Q1[f>Q1;Q13O1O2O3Q1\Q1]Q1^Q1if@f?O4O1Q18Q1:Q1IQ1JO1Q1Kf@O1Q1LQ1JQ1MQ1BQ1NQ1OfAO1O1S1jO2O2O3Q18Q19fAf?O2Q1:Q1CQ1SQ1jO3O2O2f0Q1:Q1WQ1XQ1hfAfBO3Q1[f@Q1;Q13O1O2O3Q1\Q1]Q1^Q1ifCfBO4O1g00QQQ1:Q1WQ1XQ1hf0fEO3Q1[fCQ1;Q13O1O2O3Q18Q1:Q1IQ1JO1Q1Kf1O1Q1LQ1JQ1MQ1BQ1NQ1OfFO1O1S1kO2O2O3Q18Q19fFfDO2Q1:Q1CQ1NQ1OfDO1O1Q1kO3O2O2pB1120fCQ1CQ12Q1<Q1CQ12Q1=Q1>Q1AO1O1O1O2S1lO1S1mQ12Q1<Q1CQ1CO2S1nO1S1oQ1oQ12g00ROS1pO1Q1EQ1:Q1WQ1XQ1hg00SGS1qf5f4f3f2f1f0O6fPO3Q1[fNQ1;Q13O1O2O3Q12Q1lQ1:Q1WQ12Q1lQ1Wf0Q12Q1pQ1Wf3Q12Q1DQ1Wf2g00TES1rQ1Wg00TeS1sQ1sg00UCS1tfRQ1hf7O3g00V@S1uf5g00WFS1vQ1hf7Q1NQ1OfRO1O1S1wO3O2O2Q1uf4g00XDS1xf7Q1wO2O2O2Q1[g00YCS1yfRQ1hf7O3Q1;Q13O1O2g00ZES1zn0100000020000Q1zi26;eff_copyinsi271pi281ln10112600020120127128S1{Q1zi29:eff_copiesi2:2m0n1011290002012012:128Q1zi2;:eff_writesn10112;00020120127128Q1[fPQ1;Q13O1O2S1|O3Q18Q1:Q1IQ1JO1Q1KQ1qf8f1f6f5f4f3O6O1Q1LQ1JQ1MQ1BQ1NQ1OfSO1O1S1}O2O2O3Q18Q19fSfQO2Q1:Q1CQ1NQ1OfQO1O1S1~Q1}O3O2O2pB1120f5Q1:Q1WQ12Q1pQ1Wf2Q12Q1DQ1Wf1Q1rQ1WQ1sQ1sQ1tfQQ1hf6O3Q1uf4Q1vQ1hf6Q1~O3O2O2Q1uf3Q1xf6Q1~O2O2O2Q1[Q1yfQQ1hf6O3Q1;Q13O1O2Q1zn0100000020000Q1zn10112600020120127128Q1zn1011290002012012:128Q1[fOQ1;Q13O1O2O3Q12Q1pQ1:Q1WQ12Q1pQ1Wf0Q12Q1DQ1Wf3Q1rQ1WQ1sQ1sQ1tfSQ1hf8O3Q1uf6Q1vQ1hf8Q1}O3O2O2Q1uf5Q1xf8Q1}O2O2O2Q1[Q1yfSQ1hf8O3Q1;Q13O1O2Q1zn0100000020000S20Q1zn10112600020120127128Q1zn1011290002012012:128Q1[fQQ1;Q13O1O2S21O3Q18Q1:Q1IQ1JO1Q1KQ1qf9Q1;Q1lO1S22f7f6f1f4O6O1Q1LQ1JQ1MQ1BQ1NQ1OfTO1O1S23O2O2O3Q18Q19fTfRO2Q1:Q1CQ1wQ23O3O2O2pB1120f3Q1:Q1WQ1{Q1|O3Q12Q1DQ1:Q1WQ12Q1DQ1Wf0Q1rQ1WQ1sQ1sQ1tfTQ1hf9O3Q1uf7Q1vQ1hf9Q23O3O2O2Q1uf6Q1xf9Q23O2O2O2S24Q1[Q1yfTQ1hf9O3Q1;Q13O1O2Q1zn0100000020000Q1zn10112600020120127128Q1[fRQ1;Q13O1O2O3Q18Q1:Q1IQ1JO1Q1KQ1qf:Q22f8f7Q1;Q1pO1f1O6O1Q1LQ1JQ1MQ1BQ1NQ1OfUO1O1S25O2O2O3Q18Q19fUfSO2Q1:Q1CQ1}Q25O3O2O2pB1120f3Q1:Q1WQ20Q21O3Q24Q1rQ1VQ1rf0O2Q1:Q1rQ1sQ1sQ1tfUQ1hf:O3Q1uf8Q1vQ1hf:Q25O3O2O2Q1uf7Q1xf:Q25O2O2O2f0O3Q1rQ1:Q1rQ1sQ1sQ1tfWQ1hf<O3Q1uf:Q1vQ1hf<Q1NQ1OfWO1O1S26O3O2O2Q1uf9Q1xf<Q26O2O2O2f0O3Q1:Q1WQ1rQ1Wf1Q1[Q1yfXQ1hf=O3Q1;Q13O1O2Q1zn0100000020000Q1[fVQ1;Q13O1O2S27O3Q18Q1:Q1IQ1JO1Q1KQ1qf>Q22f<f;Q1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ1NQ1OfYO1O1S28O2O2S29O3Q18Q19fYfWO2Q1:Q1CQ26Q28O3O2S2:O2S2;pB1120i2<1EpB112<f1Q1:Q1rQ1sQ1sQ1tfVQ1hf;O3Q1uf9Q1vQ1hf;Q1NQ1OfVO1O1S2<O3O2O2Q1uf8Q1xf;Q2<O2O2O2S2=g00[OS2>O3Q1:Q1WQ1[Q1yfWQ1hf<O3Q1;Q13O1O2Q1[fUQ1;Q13O1O2S2?O3g00[oS2@Q1sQ1tfXQ1hf=O3Q1uf;Q1vQ1hf=Q1NQ1OfXO1O1S2AO3O2O2S2BQ1uf:Q1xf=Q2AO2O2S2Cf1O3Q18Q1:Q1rQ2BQ2>O3Q1:Q1rQ2CQ2>O3O2Q18Q1:Q1rQ1sQ1tfYQ1hf>O3Q1uf<Q1vQ1hf>Q28O3O2O2Q2>O3Q1:Q1rQ1uf;Q1xf>Q28O2O2Q2>O3Q18Q1:Q1IQ1JO1Q1KQ1qf?Q22f=f<Q1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ1NQ1OfZO1O1S2DO2O2O3Q18Q19fZfXO2Q1:Q1CQ2AQ2DO3O2O2f0Q1:Q1rQ1sQ1tf[Q1hf@O3Q1uf>Q1vQ1hf@Q1NQ1Of[O1O1O3O2O2Q2>O3Q1:Q1rQ1uf>Q1xfAQ1NQ1Of\O1O1O2O2Q2>O3Q2@Q1tf]Q1hfBO3S2EQ1uf@Q1vQ1hfBQ1NQ1Of]O1O1S2FO3O2S2Gf1O3Q18Q1:Q1rQ2EQ2>O3Q1:Q1rQ2GQ2>O3O2Q18Q1:Q1rQ1tf^Q1hfCO3Q2>O3Q1:Q1rQ1ufAQ1vQ1hfCQ1NQ1Of^O1O1O3O2Q2>O3Q18Q1:Q1IQ1JO1Q1KQ1qfDQ22fBfAQ1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ1NQ1Of_O1O1S2HO2O2O3Q18Q19f_f]O2Q1:Q1CQ2FQ2HO3O2O2f0Q1:Q1rQ1tf`Q1hfEO3Q2>O3Q1:Q1rQ1ufDQ1vQ1hfFQ1NQ1OfaO1O1O3O2Q2>O3Q1CQ1CQ18Q1:Q1rg00\RS2IQ1Bf1f0O3Q2>O3Q1:Q1Cf2f1O3pB1000S2JQ1:Q1Cf1f0O3Q1:Q1rQ2IQ1Bf2f1O3Q2>O3S2KpB1000Q2KQ1:Q1Cf3f2O3pB1000g00]?Q1Bf1f0O3f1n2001000000120000000i2=1bpB012=i2>1apB012>Q1CQ1CQ2JpB112=pB112>f0fHQ1NQ1OfcO1O1S2Lf2O3Q1:Q1CfHQ2LO3Q1RQ1CQ1NQ1OfdO1O1S2MQ1CQ1:Q1rQ1ufHQ1vQ1hf0Q1NQ1OfeO1O1S2NO3O2Q2>O3Q1:Q1rQ1ufHQ1xf1Q1NQ1OffO1O1S2OO2O2Q2>O3Q1:Q1WQ1[Q1yfgQ1hf2O3Q1;Q13O1O2Q1[feQ1;Q13O1O2O3Q18Q1:Q1IQ1JO1Q1KQ1qf3Q22fKfJQ1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ1NQ1OfhO1O1S2PO2O2O3Q18Q19fhffO2Q1:Q1CQ2OQ2PO3O2O2pB1120i2?2E3pB112?i2@2E2pB112@i2A1rpB012AQ1:Q1rQ1ufGQ1vQ1hQ2MQ2MO3O2Q2>O3Q1:Q1rQ1ufGQ1xQ2NQ2NO2O2Q2>O3Q1:Q1WQ1[Q1yffQ1hQ2OO3Q1;Q13O1O2Q1[fdQ1;Q13O1O2O3Q1oQ1oQ18Q1:Q1rQ1uf1f0O2Q2>O3Q1:Q1of2f1O3pB1000S2QQ1:Q1of1f0O3Q1:Q1rQ1uf2f1O2Q2>O3S2RpB1000Q2RQ1:Q1of3f2O3pB1000g00^4f1f0O2f1n2001000000120000000i2B2l2pB012Bi2C2l1pB012CS2SQ1oQ1oQ2QpB112BpB112CS2Tf0fKQ1vQ1hQ2PQ2PO3S2Uf3O3Q1:Q1ofKQ2UO3Q2SQ2Tf0fLQ1xQ1NQ1OfjO1O1S2VQ2VO2S2Wf4O3Q1:Q1ofLQ2WO3Q1RQ1oQ1;Q1nO1S2XQ1oQ18Q1:Q1IQ1JO1Q1KQ1qQ1NQ1OflO1O1S2YQ22f0fNQ1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ2YO2S2ZO2O3Q18Q19flfjO2Q1:Q1CQ2VQ2YO3O2O2i2D2zspB012Dg00_=S2[Q1rg00_YS2\g00`6S2]Q1MQ1BQ1NQ1OfkO1O1O2S2^O1S2_Q2_O2Q1rQ1:Q1ofNQ1rQ1oQ2\Q16Q2ZO2S2`Q1rQ1of0Q1bQ1ng00a4Q1CQ1CQ1YQ1BQ2]Q2ZO1S2aO2Q1YQ1Bg00aTQ2aQ2aO2O2O4Q2XO3Q2Xn0100000020100Q2Xn0100000020100O3pB012=f0g00b1S2bg00bQQ2_O1O6Q1:Q1ofMQ1rQ1oQ2\Q16Q2^O2Q2XQ2Xn0100000020000O3Q2`Q1rQ1rQ1:Q1ofPQ1rQ1of0Q2XQ2Xn0100000020000O3Q18Q1:Q1IQ1JO1Q1KQ1qQ1NQ1OfoO1O1S2cQ22Q2XfQQ1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ2cO2O2S2dO3Q18Q19fofmO2Q1:Q1CQ1NQ1OfmO1O1Q2cO3O2S2eO2pB112?f0Q1:Q1ofOQ2XO3Q1RQ1oQ2XQ1oQ18Q1:Q1IQ1JO1Q1KQ1qQ2cQ22Q2Xf0Q1;Q1pO1Q1GO6O1Q2dO3Q2eO2i2E2uspB012EQ1:Q1WQ1[Q1yfnQ1hQ1NQ1OfnO1O1S2fO3Q1;Q13O1O2S2gQ1:Q1Wf1Q1[fnQ1;Q13O1O2S2hO3Q18Q1:Q1IQ1JO1Q1KQ1qQ1NQ1OfqO1O1S2iQ22Q2XQ2XQ1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ2iO2S2jO2O3Q18Q19fqfoO2Q1:Q1CQ2cQ2iO3O2O2pB1000f7Q1:Q1WQ2gQ1[flQ1;Q13O1O2S2kO3Q1:Q1WQ1[Q1yfoQ1hQ2cO3Q1;Q13O1O2Q1[fmQ1;Q13O1O2S2lO3g00c5Q1WQ10Q1WQ1WQ10f0f1Q1oQ10Q10i2F1mpB112Fi2G6rangespB112GQ1oQ10Q12Q1nQ10f1f0Q1<Q1CQ1CQ10f1f6f2g00cRQ1MQ1Bf1O2S2mg00dPQ2mQ1MQ1Bf0O2O2f4O3O2i2H1nn200112700012012>12Hi2I4restn10112G0002002112712IpB012FpB012Gi2J@forget_vm_rangesp?100012JQ1rQ1og00dmS2nQ1rQ1JQ2nQ1=Q1BQ1Jg00eSS2oQ1Cg00fJS2pQ2oQ10Q2pfqf5i2K4m_fdi2L4m_vmi2M4m_ioi2N6m_fsysi2O6m_proci2P5m_limi2Q6m_timen0112F00017012K12L12M12N12O12P12Qf4i2R1vi2S9vmst_mapsi2T9vmst_lazyi2UAvmst_materializedi2V;vmst_kerneli2W9vmst_vdson0112R00015012S12T12U12V12Wf3i2X;vm_reservedi2Y7vm_mapsi2Z;vm_noaccessi2[<vm_start_brki2\6vm_brki2]8vm_limiti2^<vm_mmap_basei2_:vm_init_spn0112R00018012X12Y12Z12[12\12]12^12_f1i2`;bv_unsignedi2a8bv_is_wfn10112=00012012`12ag00gBg00ghg00hNi2b1yi2c2y'n0112b0003001012c1012cQ2bQ2>Q2bi2d1xn0112d0003000000g00i4Q2]Q2jO1S2qQ2qO2Q2Xn0100000020000g00j7g00k1S2rQ1OfqO1Q1hQ2iO3fqO2O2S2sQ2si2e1cn0112e00032012F1210101i2f1epB012fQ1[Q1yfpQ1hQ1NQ1OfpO1O1S2tO3S2uQ1;Q13O1O2Q2hf0O6Q1:Q10Q2ufnO3Q1:Q10Q1yfqQ1hQ2iO3foO3f0Q1:Q10Q1yfrQ1hQ1NQ1OfrO1O1O3fpO3Q2[Q10Q1yfsQ1hQ1NQ1OfsO1O1O3S2vQ10Q18Q1:Q1IQ1JO1Q1KQ1qQ1NQ1OftO1O1S2wQ22Q2XQ2XQ1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ2wO2O2O3Q18Q19ftf0O2Q1:Q1CQ1NQ1Of0O1O1Q2wO3O2O2pB012FQ2[Q10Q2vQ10Q1:Q1WQ1[Q1yftQ1hQ2wO3S2xQ1;Q13O1O2Q1[f0Q1;Q13O1O2O3Q19fuf1O2Q18Q1:Q1IQ1JO1Q1KQ1qQ1NQ1OfvO1O1S2yQ22Q2XQ2XQ1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ2yO2O2O3Q18Q19fvQ1yfvQ1hQ2yO3S2zO2Q1:Q1CQ1NQ1OQ2zO1O1Q2yO3O2O2i2g2HvpB112gpB1120pB0122Q1:Q1WQ1[Q2vQ1;Q13O1O2S2{Q2{O3Q19ftQ2xO2Q1TQ1:Q1IQ1JO1Q1KQ1qQ1NQ1OfuO1O1S2|Q22Q2XQ2XQ1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ2|O2O2S2}O3Q18Q19fuQ1yfuQ1hQ2|O3S2~O2S30Q1:Q1CQ1NQ1OQ2~O1S31O1Q2|O3S32O2Q1VQ1IQ1JO1Q2}O2Q1TQ30Q32f0Q1RQ2oQ2rQ1OfuO1Q1hQ2|O3Q2oQ1:Q1CQ1Nf0O1Q2yO3pB012RQ1VQ1CQ2|O2Q31g00l4fuQ1hQ2|O3O6O4O4pB012gpB0120fqf1f<fkO8fqf0O6i2h2H2pB212hi2i2H1pB012if0O1pB212ii2j2H0pB012jf0O1pB012jn200212e000010101Q1WQ1:Q1Wf0Q2lO3Q18Q1:Q1IQ1JO1Q1KQ1qQ2tQ22Q2XQ2XQ1;Q1pO1Q1GO6O1Q1LQ1JQ1MQ1BQ2tO2O2O3Q18Q19fpfnO2Q1:Q1CQ2fQ2tO3O2O2pB1000pB012eQ2kO1f0Q1VQ1WQ2lO2O1pB212jfPf0O6pB012?S33Q33n0112=01020101f1O1pB212=pB212?fNf2O6pB212?pB212jpB212@pB212jpB0120pB012?pB012@fIf0f2f7f<O9i2k2E1pB212kpB212jpB012@pB012kf1f0O2n2001000010121000000pB212<pB012?pB012<f1f0O2n2001000010121000000pB212<pB0120pB012<Q1:Q1rQ2=Q2bO3Q1:Q1WQ1zQ2?O3S34Q2[Q1WQ1zQ1WQ1Wp-0f0g00mhS35g00nEQ35n0112e00032012F1210000pB012fS36Q17Q27f0O6S37Q35g00naS38Q2;f0O2pB212jpB0120pB012<n0112=01020101f0f2O2pB212<pB212=pB0120Q1DQ1EQ34Q37Q35Q38Q18Q1:Q1IQ1JO1Q1KQ1qf>Q22f<f;Q1;Q1pO1Q1bQ1Df3f2O3O6O1Q29O3Q2:O2f0O2pB212jpB0120i2l2cipB012lpB0127f1f0O2n10112801020121127128f0O1pB0120Q1pQ12Q1pO1Q1:Q1WQ1zQ1[fTQ1;Q13O1O2S39O3Q2[Q1WQ1zQ36Q17Q2?f0O6Q35Q38Q18Q1:Q1IQ1JO1Q1KQ1qf=Q22f;f:Q1bQ1pf3f2O3f8O6O1Q1LQ1JQ1MQ1BQ2AO2O2O3Q18Q19fXfVO2Q1:Q1CQ2<Q2AO3O2O2f0O2pB212jpB0120i2m2cspB012mpB012Ff1f0O2n1011280102012112F128f0O1pB0120Q1lQ1mQ1:Q1WQ1zQ1[fSQ1;Q13O1O2O3Q2[Q1WQ1zQ36Q17Q39f0O6Q35Q38Q18Q1:Q1IQ1JO1Q1KQ1qf<Q1bQ1lf3f2O3f:f9f8f7O6O1Q1LQ1JQ1MQ1BQ26O2O2O3Q18Q19fWfUO2Q1:Q1CQ25Q26O3O2O2f0O2pB212jpB0120i2n2wspB012npB0127f1f0O2n10112801020121127128f0O1pB0120pB012lpB012mpB012EpB012DpB012npB012Af5f4f3f2f1f0O6i2o1si2p7eff_reti2q9eff_zerosi2r:eff_unmapsn0112o01016112p12;12q12r129126f1O1i2s2_HpB012spB0120f1f0O2n2011000010121000000pB2120pB212jO4pB012spB0120f9f0f8O7pB012jf1f0O2n2001000010121000000pB012jpB012gf1f0O2n2001000010121000000pB212jpB0120pB0121pB0122i2t3rsppB012tpB0124o").
Qed.

Lemma nstep_dec_brk : forall req mo rsp mo' evs,
  let h := m_vmmaps mo in
  (0 < bv_unsigned (vm_brk h))%Z ->
  (bv_unsigned (vm_start_brk h) <= bv_unsigned (vm_brk h))%Z ->
  (bv_unsigned (vm_brk h) <= req < 2^64)%Z ->
  alloc_top h = alloc_ceiling ->
  (bv_unsigned (vm_brk h) mod 4096 = 0)%Z -> (req mod 4096 = 0)%Z ->
  nstep (NBrk req) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists a, dec_brk (bv_unsigned (vm_brk h)) req rsp = Some a /\
  match a with
  | BrkSame => vm_brk (m_vmmaps mo') = vm_brk h
  | BrkGrown => vm_brk (m_vmmaps mo') = Z_to_bv 64 req
  end.
Proof.
  intros req mo rsp mo' evs h Hb Hsb Hreq Htop Hbal Hral H.
  pose proof (nstep_mm_vm_only (NBrk req) mo rsp mo' evs I H) as (Hv & -> & _). split; [reflexivity|]. split; [exact Hv|].
  apply nstep_brk_iff in H. destruct H as [H _]. destruct rsp as [r ws zs us cs ci]. unfold check_brk in H.
  destruct ws; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (brk_r_ok mo (Z_to_bv 64 req) r && listNN_eqb zs _ && listNN_eqb us _) eqn:E; [|discriminate].
  inversion H; subst; clear H. rewrite m_vmmaps_with_brk_next. cbn [brk_model_next vm_brk].
  apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply listNN_eqb_eq in E2. apply listNN_eqb_eq in E3. subst zs us.
  fold h in E1 |- *.
  unfold brk_r_ok in E1. fold h in E1. rewrite w_is0_lit in E1 by lia.
  replace (req =? 0)%Z with false in E1 by (symmetry; apply Z.eqb_neq; lia).
  unfold min_brk in E1. rewrite unsigned_lit in E1 by lia.
  replace (req <? bv_unsigned (vm_start_brk h))%Z with false in E1 by (symmetry; apply Z.ltb_ge; lia).
  replace (req <? bv_unsigned (vm_brk h))%Z with false in E1 by (symmetry; apply Z.ltb_ge; lia).
  cbn [orb] in E1. apply andb_prop in E1 as [E1 Hgo].
  assert (Hr : r = Z_to_bv 64 req \/ r = vm_brk h).
  { apply orb_prop in E1 as [E1|E1]; apply bv_eqb_eq in E1; auto. }
  assert (Hus : brk_unmaps r (vm_brk h) = []).
  { unfold brk_unmaps, brk_page_range.
    assert (Hle : (page_round_up_Z (bv_unsigned (vm_brk h)) <= page_round_up_Z (bv_unsigned r))%Z).
    { apply page_round_up_Z_mono. destruct Hr as [-> | ->]; [rewrite unsigned_lit by lia|]; lia. }
    replace (page_round_up_Z (bv_unsigned r) <? page_round_up_Z (bv_unsigned (vm_brk h)))%Z with false
      by (symmetry; apply Z.ltb_ge; lia).
    destruct (0 <? _)%Z; reflexivity. }
  rewrite Hus.
  destruct (Z.eq_dec req (bv_unsigned (vm_brk h))) as [Ereq | Hne].
  -
    assert (Hr' : r = vm_brk h). { destruct Hr as [-> | ->]; [subst req; apply Z_to_bv_bv_unsigned| reflexivity]. }
    subst r. exists BrkSame. split; [|reflexivity].
    unfold dec_brk. rewrite Z.eqb_refl. unfold brk_zeros, brk_is_grow. rewrite Z.ltb_irrefl, !andb_false_r. reflexivity.
  - destruct Hr as [-> | ->].
    + exists BrkGrown. split; [|reflexivity].

      assert (Hceil : (req <= alloc_ceiling)%Z).
      { unfold brk_grow_ok, brk_budget_ok in Hgo. fold h in Hgo. rewrite unsigned_lit in Hgo by lia.
        replace (0 <? bv_unsigned (vm_brk h))%Z with true in Hgo by (symmetry; apply Z.ltb_lt; lia).
        replace (bv_unsigned (vm_brk h) <? req)%Z with true in Hgo by (symmetry; apply Z.ltb_lt; lia).
        cbn [andb] in Hgo.
        assert (Eu : page_round_up_Z req = req).
        { unfold page_round_up_Z, page_size. rewrite (Z.div_mod req 4096) at 1 by lia. rewrite Hral, Z.add_0_r.
          replace (4096 * (req / 4096) + 4096 - 1)%Z with ((req / 4096) * 4096 + 4095)%Z by lia.
          rewrite Z.div_add_l by lia. change (4095 / 4096)%Z with 0%Z. lia. }
        assert (El : page_round_up_Z (bv_unsigned (vm_brk h)) = bv_unsigned (vm_brk h)).
        { set (b := bv_unsigned (vm_brk h)) in *.
          unfold page_round_up_Z, page_size. rewrite (Z.div_mod b 4096) at 1 by lia. rewrite Hbal, Z.add_0_r.
          replace (4096 * (b / 4096) + 4096 - 1)%Z with ((b / 4096) * 4096 + 4095)%Z by lia.
          rewrite Z.div_add_l by lia. change (4095 / 4096)%Z with 0%Z. lia. }
        rewrite Eu, El in Hgo.
        replace (bv_unsigned (vm_brk h) <? req)%Z with true in Hgo by (symmetry; apply Z.ltb_lt; lia).
        apply andb_prop in Hgo as [Hgo _]. apply andb_prop in Hgo as [Hgo _].
        apply Z.leb_le in Hgo. rewrite <- Htop. exact Hgo. }
      unfold dec_brk. rewrite unsigned_lit by lia.
      replace (req =? bv_unsigned (vm_brk h))%Z with false by (symmetry; apply Z.eqb_neq; lia).
      cbn [andb]. rewrite Z.eqb_refl. rewrite (proj2 (Z.leb_le _ _) Hceil).
      unfold brk_zeros, brk_is_grow. rewrite w_is0_lit by lia.
      replace (req =? 0)%Z with false by (symmetry; apply Z.eqb_neq; lia).
      replace (0 <? bv_unsigned (vm_brk h))%Z with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite unsigned_lit by lia.
      replace (bv_unsigned (vm_brk h) <? req)%Z with true by (symmetry; apply Z.ltb_lt; lia).
      cbn [negb andb]. unfold brk_page_range, brk_new_pages, zeros_of, wa.
      destruct (_ <? _)%Z; rewrite (proj2 (listNN_eqb_eq _ _) eq_refl); reflexivity.
    + exists BrkSame. split; [|reflexivity].
      unfold dec_brk. rewrite Z.eqb_refl. unfold brk_zeros, brk_is_grow. rewrite Z.ltb_irrefl, !andb_false_r. reflexivity.
Qed.

Definition covered (maps : list (word * word)) (iv : Z * Z) : Prop :=
  exists e sz, In (e, sz) maps /\ (bv_unsigned e <= fst iv)%Z /\ (snd iv <= bv_unsigned e + bv_unsigned sz)%Z.

Lemma region_free_In : forall maps a n e sz,
  region_free maps a n = true -> In (e, sz) maps ->
  (bv_unsigned a + bv_unsigned n <= bv_unsigned e \/ bv_unsigned e + bv_unsigned sz <= bv_unsigned a)%Z.
Proof.
  induction maps as [|[e0 sz0] maps IH]; intros a n e sz H Hin; [destruct Hin|].
  cbn [region_free] in H. apply andb_prop in H as [H1 H2].
  destruct Hin as [E|Hin]; [|exact (IH _ _ _ _ H2 Hin)].
  inversion E; subst. unfold iv_overlap in H1.
  destruct (Z.ltb_spec0 (bv_unsigned a) (bv_unsigned e + bv_unsigned sz));
  destruct (Z.ltb_spec0 (bv_unsigned e) (bv_unsigned a + bv_unsigned n)); cbn in H1; try discriminate; lia.
Qed.

Lemma avoids_of_region_free : forall maps a n avoid,
  region_free maps a n = true ->
  Forall (covered maps) avoid ->
  avoids (bv_unsigned a) (bv_unsigned n) avoid = true.
Proof.
  intros maps a n avoid Hrf Hc. unfold avoids. apply forallb_forall. intros [lo hi] Hin.
  pose proof (proj1 (Forall_forall _ _) Hc _ Hin) as (e & sz & He & H1 & H2). cbn in H1, H2. cbn [fst snd].
  pose proof (region_free_In _ _ _ _ _ Hrf He) as [H|H].
  - apply orb_true_intro. left. apply Z.leb_le. lia.
  - apply orb_true_intro. right. apply Z.leb_le. lia.
Qed.

Lemma mmap_len_bound : forall len, (0 < len)%Z -> (len <= mmap_len len < len + 4096)%Z.
Proof. intros len H. unfold mmap_len, page_round_up_Z, page_size. split; [|]; nia || lia. Qed.

(** Forced-only port: the unpatched spec offers the plain [mmap_errnos] / [mprotect_errnos] lists (lps
    patch 04's [mmap_errnos_when] / [mprotect_errnos_when] are gone), so the errno arms below read
    [errno_ret_in mmap_errnos r] directly and the two weakening lemmas the patch needed are dropped. *)

Lemma nstep_dec_mmap : forall len avoid mo rsp mo' evs,
  let h := m_vmmaps mo in
  (0 < len)%Z -> (mmap_len len < 2^64)%Z ->
  alloc_top h = alloc_ceiling ->
  Forall (covered (vm_reserved h ++ vm_maps h)) avoid ->
  nstep (NMmap 0 len (PROT_READ + PROT_WRITE) (MAP_PRIVATE + MAP_ANONYMOUS)) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists x, dec_mmap len avoid rsp = Some x /\
  match x with
  | MmErr e => e = ENOMEM /\ mo' = mo
  | MmOk a => mmap_addr_ok len avoid a = true
      /\ region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true
      /\ (vm_backing_used mo + mmap_len len <= vm_limit h)%Z
      /\ m_vmmaps mo' = mkVmMapsFull (vm_reserved h) ((Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) :: vm_maps h)
                                    (vm_noaccess h) (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)
  end.
Proof.
  intros len avoid mo rsp mo' evs h Hlen Hlen2 Htop Hcov H.
  pose proof (mmap_len_bound len Hlen) as Hb.
  assert (Hnr : mmap_noreserve_b (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS)) = false) by reflexivity.
  pose proof (nstep_mm_vm_only (NMmap 0 len _ _) mo rsp mo' evs Hnr H) as (Hv & -> & _). split; [reflexivity|]. split; [exact Hv|].
  apply nstep_mmap_iff in H; [|exact Hnr]. destruct H as [H _]. destruct rsp as [r ws zs us cs ci]. unfold check_mmap in H.
  change (mmap_off_aligned_b (Z_to_bv 64 0)) with true in H.
  change (mmap_anon_b (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS))) with true in H. cbn [negb] in H.
  rewrite w_is0_lit in H by lia. replace (len =? 0)%Z with false in H by (symmetry; apply Z.eqb_neq; lia).
  change (mmap_modeled_b (Z_to_bv 64 (PROT_READ + PROT_WRITE)) (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS)) (Z_to_bv 64 0)) with true in H.
  rewrite place_declined_b_null in H.  (* the NULL-hint decline *)
  cbv iota beta in H. destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
  destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
  (* at the success test is [linux_place_is] (Checks/Placement.v l.1012),
     no longer the four-part guard; [linux_place_is_admissible] (l.1038) gives the four facts back. *)
  fold h in H. rewrite unsigned_lit in H by lia. fold (mmap_len len) in H.
  match type of H with context [errno_ret_in ?es r] => destruct (errno_ret_in es r) eqn:Herr end.
  - destruct zs; [|discriminate]. inversion H; subst.
    apply errno_ret_in_true in Herr as (e & HIn & ->). cbn in HIn. destruct HIn as [<-|[]].
    exists (MmErr ENOMEM). split; [|auto]. unfold dec_mmap. rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity.
  - cbv zeta in H.
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    inversion H; subst; clear H.
    apply andb_prop in E as [E E7]. apply andb_prop in E as [Epl E5].
    assert (Hal : (mmap_len len mod page_size = 0)%Z)
      by (unfold mmap_len; first [apply page_round_up_Z_mod | apply page_round_up_Z_aligned | (unfold page_round_up_Z, page_size; rewrite Z.mod_mul by lia; reflexivity)]).
    assert (Hpos : (0 < mmap_len len)%Z) by lia.
    destruct (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is_admissible _ _ _ _ _ Hpos Hal Epl) as (A1 & A2 & A3 & E4).
    rewrite Htop in A3.
    assert (E1 : (bv_unsigned r mod page_size =? 0)%Z = true) by (apply Z.eqb_eq; exact A1).
    assert (E2 : (0 <? bv_unsigned r)%Z = true) by (apply Z.ltb_lt; exact A2).
    assert (E3 : (bv_unsigned r + mmap_len len <=? alloc_ceiling)%Z = true) by (apply Z.leb_le; exact A3).
    apply listNN_eqb_eq in E7. subst zs.
    assert (Hok : mmap_addr_ok len avoid (bv_unsigned r) = true).
    { unfold mmap_addr_ok. rewrite E1, E2, E3. cbn [andb].
      rewrite <- (unsigned_lit (mmap_len len)) by lia. apply (avoids_of_region_free (vm_reserved h ++ vm_maps h)); [exact E4| exact Hcov]. }
    exists (MmOk (bv_unsigned r)). split.
    + unfold dec_mmap. rewrite !bv_eqb_refl, Hok. reflexivity.
    + rewrite Z_to_bv_bv_unsigned. split; [exact Hok|]. split; [exact E4|]. split.
      * unfold mmap_noreserve_backed_ok in E5. rewrite Hnr in E5. apply Z.leb_le in E5. exact E5.
      * rewrite m_vmmaps_with_mmap_backing_plain by exact Hnr. reflexivity.
Qed.

Lemma nstep_dec_mmap_none : forall len avoid mo rsp mo' evs,
  let h := m_vmmaps mo in
  (0 < len)%Z -> (mmap_len len < 2^64)%Z ->
  alloc_top h = alloc_ceiling ->
  Forall (covered (vm_reserved h ++ vm_maps h)) avoid ->
  nstep (NMmap 0 len PROT_NONE (MAP_PRIVATE + MAP_ANONYMOUS)) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists x, dec_mmap_none len avoid rsp = Some x /\
  match x with
  | MmErr e => e = ENOMEM /\ mo' = mo
  | MmOk a => mmap_addr_ok len avoid a = true
      /\ region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true
      /\ m_vmmaps mo' = mkVmMapsFull (vm_reserved h) ((Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) :: vm_maps h)
                                    ((Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) :: vm_noaccess h)
                                    (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)
  end.
Proof.
  intros len avoid mo rsp mo' evs h Hlen Hlen2 Htop Hcov H.
  pose proof (mmap_len_bound len Hlen) as Hb.
  assert (Hnr : mmap_noreserve_b (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS)) = false) by reflexivity.
  pose proof (nstep_mm_vm_only (NMmap 0 len _ _) mo rsp mo' evs Hnr H) as (Hv & -> & _). split; [reflexivity|]. split; [exact Hv|].
  apply nstep_mmap_iff in H; [|exact Hnr]. destruct H as [H _]. destruct rsp as [r ws zs us cs ci]. unfold check_mmap in H.
  change (mmap_off_aligned_b (Z_to_bv 64 0)) with true in H.
  change (mmap_anon_b (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS))) with true in H. cbn [negb] in H.
  rewrite w_is0_lit in H by lia. replace (len =? 0)%Z with false in H by (symmetry; apply Z.eqb_neq; lia).
  change (mmap_modeled_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS)) (Z_to_bv 64 0)) with false in H.
  change (mmap_noaccess_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS)) (Z_to_bv 64 0)) with true in H.
  rewrite place_declined_b_null in H.  (* the NULL-hint decline *)
  cbv iota beta in H. destruct ws; [|discriminate]. destruct zs; [|destruct us; discriminate].
  destruct cs; [|destruct us; discriminate]. destruct ci; [|destruct us; discriminate].
  (* [linux_place_is] replaces the four-part guard (as in nstep_dec_mmap). *)
  fold h in H. rewrite unsigned_lit in H by lia. fold (mmap_len len) in H.
  match type of H with context [errno_ret_in ?es r] => destruct (errno_ret_in es r) eqn:Herr end.
  - destruct us; [|discriminate]. inversion H; subst.
    apply errno_ret_in_true in Herr as (e & HIn & ->). cbn in HIn. destruct HIn as [<-|[]].
    exists (MmErr ENOMEM). split; [|auto]. unfold dec_mmap_none. rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity.
  - cbv zeta in H.
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    inversion H; subst; clear H.
    apply andb_prop in E as [Epl E6].
    assert (Hal : (mmap_len len mod page_size = 0)%Z)
      by (unfold mmap_len; first [apply page_round_up_Z_mod | apply page_round_up_Z_aligned | (unfold page_round_up_Z, page_size; rewrite Z.mod_mul by lia; reflexivity)]).
    assert (Hpos : (0 < mmap_len len)%Z) by lia.
    destruct (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is_admissible _ _ _ _ _ Hpos Hal Epl) as (A1 & A2 & A3 & E4).
    rewrite Htop in A3.
    assert (E1 : (bv_unsigned r mod page_size =? 0)%Z = true) by (apply Z.eqb_eq; exact A1).
    assert (E2 : (0 <? bv_unsigned r)%Z = true) by (apply Z.ltb_lt; exact A2).
    assert (E3 : (bv_unsigned r + mmap_len len <=? alloc_ceiling)%Z = true) by (apply Z.leb_le; exact A3).
    apply listNN_eqb_eq in E6. subst us.
    assert (Hok : mmap_addr_ok len avoid (bv_unsigned r) = true).
    { unfold mmap_addr_ok. rewrite E1, E2, E3. cbn [andb].
      rewrite <- (unsigned_lit (mmap_len len)) by lia. apply (avoids_of_region_free (vm_reserved h ++ vm_maps h)); [exact E4| exact Hcov]. }
    exists (MmOk (bv_unsigned r)). split.
    + unfold dec_mmap_none. rewrite !bv_eqb_refl, Hok. reflexivity.
    + rewrite Z_to_bv_bv_unsigned. split; [exact Hok|]. split; [exact E4|].
      rewrite m_vmmaps_with_mmap_backing_plain by exact Hnr. reflexivity.
Qed.

(* at a whole-entry munmap removes the
   range with [maps_subtract] (Sys/Mm/Mmap.v l.1679-1685 mmap_fixed_destroyed_next), not [map_remove].
   On a pairwise-disjoint list of nonempty, non-wrapping entries the two agree for a whole entry.
   NEW helper lemmas only; nothing below changes a statement. *)
Definition dlo (e : word * word) : Z := bv_unsigned (fst e).
Definition dhi (e : word * word) : Z := (bv_unsigned (fst e) + bv_unsigned (snd e))%Z.
Inductive dpw : list (word * word) -> Prop :=
| dpw_nil : dpw []
| dpw_cons e l : (forall e', In e' l -> (dhi e <= dlo e' \/ dhi e' <= dlo e)%Z) -> dpw l -> dpw (e :: l).

Lemma iv_subtract_disjoint : forall (b sz : word) (lo hi : Z),
  (0 < bv_unsigned sz)%Z -> (lo < hi)%Z ->
  (bv_unsigned b + bv_unsigned sz <= lo \/ hi <= bv_unsigned b)%Z ->
  (bv_unsigned b + bv_unsigned sz <= 2^64)%Z ->
  iv_subtract b sz lo hi = [(b, sz)].
Proof.
  intros b sz lo hi Hsz Hlh Hd Hw. unfold iv_subtract. cbv zeta.
  destruct Hd as [Hd|Hd].
  - rewrite (proj2 (Z.ltb_lt (bv_unsigned b) lo)) by lia.
    rewrite (proj2 (Z.ltb_ge hi (bv_unsigned b + bv_unsigned sz))) by lia.
    rewrite Z.min_l by lia. rewrite Z_to_bv_bv_unsigned. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (bv_unsigned b) lo)) by lia.
    rewrite (proj2 (Z.ltb_lt hi (bv_unsigned b + bv_unsigned sz))) by lia.
    rewrite Z.max_l by lia.
    replace (bv_unsigned b + bv_unsigned sz - bv_unsigned b)%Z with (bv_unsigned sz) by lia.
    rewrite !Z_to_bv_bv_unsigned. reflexivity.
Qed.

Lemma iv_subtract_self : forall (a n : word),
  iv_subtract a n (bv_unsigned a) (bv_unsigned a + bv_unsigned n) = [].
Proof. intros a n. unfold iv_subtract. cbv zeta. rewrite !Z.ltb_irrefl. reflexivity. Qed.

Lemma maps_subtract_disjoint_all : forall maps (lo hi : Z), (lo < hi)%Z ->
  (forall e, In e maps -> (0 < bv_unsigned (snd e))%Z /\ (dhi e <= 2^64)%Z /\ (dhi e <= lo \/ hi <= dlo e)%Z) ->
  maps_subtract maps lo hi = maps.
Proof.
  induction maps as [|[b sz] maps IH]; intros lo hi Hlh H; [reflexivity|].
  cbn [maps_subtract]. destruct (H (b, sz) (or_introl eq_refl)) as (H1 & H2 & H3).
  unfold dhi, dlo in H2, H3. cbn [fst snd] in H1, H2, H3.
  rewrite (iv_subtract_disjoint b sz lo hi H1 Hlh H3 H2). cbn [app]. f_equal.
  apply IH; [exact Hlh|]. intros e He. apply H. right. exact He.
Qed.

Lemma filter_none_at : forall (maps : list (word * word)) (a : word),
  (forall e, In e maps -> fst e <> a) -> List.filter (fun p => negb (bv_eqb (fst p) a)) maps = maps.
Proof.
  induction maps as [|e maps IH]; intros a H; [reflexivity|]. cbn [List.filter].
  destruct (bv_eqb (fst e) a) eqn:E; [apply bv_eqb_eq in E; exfalso; exact (H e (or_introl eq_refl) E)|].
  cbn [negb]. f_equal. apply IH. intros e' He'. apply H. right. exact He'.
Qed.

Lemma maps_subtract_whole_entry : forall maps (a n : word),
  dpw maps ->
  (forall e, In e maps -> (0 < bv_unsigned (snd e))%Z /\ (dhi e <= 2^64)%Z) ->
  In (a, n) maps ->
  maps_subtract maps (bv_unsigned a) (bv_unsigned a + bv_unsigned n) = map_remove maps a.
Proof.
  induction maps as [|[b sz] maps IH]; intros a n Hpw Hnz Hin; [destruct Hin|].
  inversion Hpw as [|e l Hdisj Hpw']; subst.
  unfold map_remove. cbn [maps_subtract List.filter fst].
  destruct (Hnz (b, sz) (or_introl eq_refl)) as [Hsz Hw]. unfold dhi in Hw. cbn [fst snd] in Hsz, Hw.
  destruct (bv_eqb b a) eqn:Eba.
  - apply bv_eqb_eq in Eba. subst b. cbn [negb].
    destruct Hin as [Heq | Hin].
    + injection Heq as Hs. subst sz. rewrite iv_subtract_self. cbn [app].
      rewrite maps_subtract_disjoint_all; [| lia |].
      * symmetry. apply filter_none_at. intros e He E.
        destruct (Hnz e (or_intror He)) as [Hn1 _].
        destruct (Hdisj e He) as [D|D]; unfold dhi, dlo in D; cbn [fst snd] in D; rewrite E in D; lia.
      * intros e He. destruct (Hnz e (or_intror He)) as [Hn1 Hn2]. split; [exact Hn1|]. split; [exact Hn2|].
        destruct (Hdisj e He) as [D|D]; unfold dhi, dlo in D |- *; cbn [fst snd] in D |- *; lia.
    + exfalso. destruct (Hnz (a, n) (or_intror Hin)) as [Hn1 _]. cbn [snd] in Hn1.
      destruct (Hdisj (a, n) Hin) as [D|D]; unfold dhi, dlo in D; cbn [fst snd] in D; lia.
  - cbn [negb].
    destruct Hin as [Heq | Hin]; [injection Heq as -> _; rewrite bv_eqb_refl in Eba; discriminate|].
    destruct (Hnz (a, n) (or_intror Hin)) as [Hn1 _]. cbn [snd] in Hn1.
    rewrite (iv_subtract_disjoint b sz); [| exact Hsz | lia | | exact Hw].
    + cbn [app]. f_equal. unfold map_remove in IH. apply IH; [exact Hpw'| | exact Hin].
      intros e He. apply Hnz. right. exact He.
    + destruct (Hdisj (a, n) Hin) as [D|D]; unfold dhi, dlo in D; cbn [fst snd] in D; lia.
Qed.

Lemma map_has_In : forall maps (a n : word), map_has maps a n = true -> In (a, n) maps.
Proof.
  intros maps a n H. unfold map_has in H. apply existsb_exists in H as ([b s] & Hin & E).
  apply andb_prop in E as [E1 E2]. apply bv_eqb_eq in E1. apply bv_eqb_eq in E2. cbn [fst snd] in E1, E2. subst. exact Hin.
Qed.

(* The success answer a whole-entry munmap has at : the witness that makes its injected ENOMEM
   refusal spurious. *)
Lemma check_munmap_whole_ok : forall addr len mo,
  let a := Z_to_bv 64 addr in let n := Z_to_bv 64 (mmap_len len) in
  (0 < len < 2^64)%Z -> (bv_unsigned a mod page_size = 0)%Z ->
  (TASK_SIZE <? bv_unsigned a + mmap_len len)%Z = false ->
  map_has (vm_maps (m_vmmaps mo)) a n = true ->
  check_munmap a (Z_to_bv 64 len) (mkEffectU (Z_to_bv 64 0) [] [] [(a, n)] [] []) mo
  = CheckOk (with_mmap_destroyed a n (mmap_fixed_destroyed_next (m_vmmaps mo) a n) mo) [].
Proof.
  intros addr len mo a n Hlen Hal Ht Hhas. unfold check_munmap.
  assert (E1 : (negb (bv_unsigned a mod page_size =? 0)%Z || w_is0 (Z_to_bv 64 len)) = false).
  { rewrite (proj2 (Z.eqb_eq _ 0) Hal). rewrite w_is0_lit by lia. cbn [negb orb]. apply Z.eqb_neq. lia. }
  rewrite E1. rewrite (unsigned_lit len) by lia. fold (mmap_len len). cbv zeta. fold n.
  rewrite Ht, Hhas.
  change (errno_ret_in munmap_errnos (Z_to_bv 64 0)) with false.
  rewrite w_is0_lit by lia. rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
Qed.

(* RESTATED with two premises: the range is a whole entry of vm_maps, and vm_maps is pairwise disjoint (dpw) with nonempty,
   non-wrapping entries. At munmap has an injected ENOMEM refusal (excluded here by the node
   relation not-spurious conjunct), removes the range with maps_subtract (equal to map_remove for a whole
   entry), and a partial-cut arm (unreachable for a whole entry). The conclusion is unchanged. *)
Lemma nstep_dec_munmap : forall addr len mo rsp mo' evs,
  let h := m_vmmaps mo in
  let a := Z_to_bv 64 addr in let n := Z_to_bv 64 (mmap_len len) in
  (0 <= addr < 2^64)%Z -> (0 < len)%Z -> (mmap_len len < 2^64)%Z ->
  map_has (vm_maps h) a n = true ->
  dpw (vm_maps h) -> (forall e, In e (vm_maps h) -> (0 < bv_unsigned (snd e))%Z /\ (dhi e <= 2^64)%Z) ->
  nstep (NMunmap addr len) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists x, dec_munmap addr len rsp = Some x /\
  match x with
  | RgErr e => e = EINVAL /\ mo' = mo
  | RgDone false => mo' = mo /\ munmap_free_ok h a (mmap_len len) = true
  | RgDone true => map_has (vm_maps h) a n = true
      /\ m_vmmaps mo' = mkVmMapsFull (vm_reserved h) (map_remove (vm_maps h) a)
                                    (maps_subtract (vm_noaccess h) (bv_unsigned a) (bv_unsigned a + bv_unsigned n))
                                    (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)
  end.
Proof.
  intros addr len mo rsp mo' evs h a n Ha Hlen Hlen2 Hhas Hpw Hnz H.
  pose proof (mmap_len_bound len Hlen) as Hb.
  pose proof (nstep_mm_vm_only (NMunmap addr len) mo rsp mo' evs I H) as (Hv & -> & _). split; [reflexivity|]. split; [exact Hv|].
  apply nstep_munmap_iff in H. destruct H as [H Hns]. destruct rsp as [r ws zs us cs ci]. unfold check_munmap in H.
  fold a h in H. rewrite (unsigned_lit len) in H by lia. fold (mmap_len len) in H. fold n in H.
  destruct (negb (bv_unsigned a mod page_size =? 0)%Z || w_is0 (Z_to_bv 64 len)) eqn:Egate.
  { apply check_ret_only_ok_iff in H as (-> & -> & _). exists (RgErr EINVAL). split; [|auto].
    unfold dec_munmap. rewrite errno_of_errno_ret by (unfold EINVAL; lia). reflexivity. }
  cbv zeta in H. destruct (TASK_SIZE <? _)%Z eqn:Etask.
  { apply check_ret_only_ok_iff in H as (-> & -> & _). exists (RgErr EINVAL). split; [|auto].
    unfold dec_munmap. rewrite errno_of_errno_ret by (unfold EINVAL; lia). reflexivity. }
  rewrite Hhas in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (errno_ret_in munmap_errnos r) eqn:Herr.
  - (* the injected ENOMEM refusal: spurious, because a success answer exists (check_munmap_whole_ok) *)
    destruct us; [|discriminate]. injection H as Emo. subst mo'. exfalso. apply Hns.
    assert (Hsys : bv_unsigned (in_sysno (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len])) = 215%Z) by reflexivity.
    assert (Hal : (bv_unsigned a mod page_size = 0)%Z).
    { apply orb_false_elim in Egate as [G _]. apply negb_false_iff in G. apply Z.eqb_eq. exact G. }
    split; [unfold injected_family_off; rewrite Hsys; reflexivity|].
    split; [unfold refusal_b; rewrite Hsys; cbn [eff_ret]; change (errno_ret_in munmap_errnos r = true); exact Herr|].
    exists (mkEffectU (Z_to_bv 64 0) [] [] [(a, n)] [] []), (with_mmap_destroyed a n (mmap_fixed_destroyed_next h a n) mo), [].
    split.
    + apply check_syscall_ok_iff.
      rewrite (LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.check_syscall_munmap _ _ _ Hsys).
      cbn [in_arg in_args nth pure_input].
      apply (check_munmap_whole_ok addr len mo); [lia| exact Hal| exact Etask| exact Hhas].
    + unfold refusal_b. rewrite Hsys. cbn [eff_ret]. change (errno_ret_in munmap_errnos (Z_to_bv 64 0) = false). reflexivity.
  - destruct (w_is0 r && listNN_eqb us [(a, n)]) eqn:E; [|discriminate]. inversion H; subst; clear H.
    apply andb_prop in E as [E1 E2]. apply listNN_eqb_eq in E2. subst us. unfold w_is0 in E1. apply bv_eqb_eq in E1. subst r.
    exists (RgDone true). split.
    + unfold dec_munmap. subst a n. rewrite !bv_eqb_refl. reflexivity.
    + split; [exact Hhas|]. rewrite m_vmmaps_with_mmap_destroyed. unfold mmap_fixed_destroyed_next.
      rewrite (maps_subtract_whole_entry (vm_maps h) a n Hpw Hnz (map_has_In _ _ _ Hhas)). reflexivity.
Qed.

Lemma nstep_dec_mprotect : forall addr len mo rsp mo' evs,
  let h := m_vmmaps mo in
  let a := Z_to_bv 64 addr in let n := Z_to_bv 64 (mmap_len len) in
  (0 <= addr < 2^64)%Z -> (0 < len)%Z -> (mmap_len len < 2^64)%Z ->
  nstep (NMprotect addr len (PROT_READ + PROT_WRITE)) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists x, dec_mprotect addr len rsp = Some x /\
  match x with
  | RgErr e => (e = EINVAL \/ e = ENOMEM) /\ mo' = mo
  | RgDone false => mo' = mo
  | RgDone true => map_contains (vm_noaccess h) a n = true /\ map_contains (vm_maps h) a n = true
      /\ mprotect_budget_ok mo a n = true
      /\ m_vmmaps mo' = mkVmMapsFull (vm_reserved h) (vm_maps h)
                                    (maps_subtract (vm_noaccess h) (bv_unsigned a) (bv_unsigned a + bv_unsigned n))
                                    (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)
  end.
Proof.
  intros addr len mo rsp mo' evs h a n Ha Hlen Hlen2 H.
  pose proof (mmap_len_bound len Hlen) as Hb.
  pose proof (nstep_mm_vm_only (NMprotect addr len _) mo rsp mo' evs I H) as (Hv & -> & _). split; [reflexivity|]. split; [exact Hv|].
  apply nstep_mprotect_iff in H. destruct H as [H _]. destruct rsp as [r ws zs us cs ci]. unfold check_mprotect in H.
  fold a h in H. rewrite (unsigned_lit len) in H by lia. fold (mmap_len len) in H. fold n in H.
  change (mprotect_grows_conflict_b (Z_to_bv 64 (PROT_READ + PROT_WRITE))) with false in H.
  change (mprotect_modeled_b (Z_to_bv 64 (PROT_READ + PROT_WRITE))) with true in H. cbn [negb] in H. cbv iota in H.
  destruct (negb (bv_unsigned a mod page_size =? 0)%Z).
  { apply check_ret_only_ok_iff in H as (-> & -> & _). exists (RgErr EINVAL). split; [|auto].
    unfold dec_mprotect. rewrite errno_of_errno_ret by (unfold EINVAL; lia). reflexivity. }
  rewrite w_is0_lit in H by lia. replace (len =? 0)%Z with false in H by (symmetry; apply Z.eqb_neq; lia).
  destruct (two_pow_64 <=? _)%Z.
  { apply check_ret_only_ok_iff in H as (-> & -> & _). exists (RgErr ENOMEM). split; [|auto].
    unfold dec_mprotect. rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity. }
  cbv zeta in H.
  (* declines (unmodeled) a range meeting the vDSO pair first
     (Checks/Sys/Mm/Mprotect.v l.32-37); an Ok answer is past that test. *)
  match type of H with (if negb ?c then CheckUnmodeled else _) = _ => destruct c; cbn [negb] in H; [|discriminate] end.
  destruct (map_contains (vm_noaccess h) a n && map_contains (vm_maps h) a n) eqn:Hc.
  - destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
    destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
    match type of H with context [errno_ret_in ?es r] => destruct (errno_ret_in es r) eqn:Herr end.
    + destruct zs; [|discriminate]. inversion H; subst.
      apply errno_ret_in_true in Herr as (e & HIn & ->). cbn in HIn. destruct HIn as [<-|[]].
      exists (RgErr ENOMEM). split; [|auto]. unfold dec_mprotect. rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity.
    + destruct (mprotect_budget_ok mo a n && w_is0 r && listNN_eqb zs [(a, n)]) eqn:E; [|discriminate]. inversion H; subst; clear H.
      apply andb_prop in E as [E E2]. apply andb_prop in E as [E0 E1]. apply listNN_eqb_eq in E2. subst zs.
      unfold w_is0 in E1. apply bv_eqb_eq in E1. subst r.
      apply andb_prop in Hc as [Hc1 Hc2].
      exists (RgDone true). split; [| auto].
      unfold dec_mprotect. subst a n. rewrite !bv_eqb_refl. reflexivity.
  - destruct (map_contains (vm_maps h) a n && region_free (vm_noaccess h) a n); [|discriminate].
    destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (w_is0 r) eqn:E; [|discriminate]. inversion H; subst. unfold w_is0 in E. apply bv_eqb_eq in E. subst r.
    exists (RgDone false). split; [reflexivity| reflexivity].
Qed.

End WithCeiling.
