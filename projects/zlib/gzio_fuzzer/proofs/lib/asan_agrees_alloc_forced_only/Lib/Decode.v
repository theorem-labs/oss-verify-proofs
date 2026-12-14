(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Decode.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 9 of its 886 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Lib/Decode.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Decode () := KReplay.lz_vm "##U#I4ELinuxProcessSemantics?!s<25State5Model00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree4respI47Corelib4Init9Datatypes4list00!tyRevent!typNodes5nstepK!s|r4node08K!uy+7Numbers7BinNums1Z01!uAs@!uA$_mm_vm!sA$K!wH15Logic4True01I!sB73and!w%u7!t]&!tA82eq00K!yAA1!ya=prod00I45stdpp9bitvector;definitions2bv!t1/!wQ4N02!sD=8positive!sKI3!ty<3nat00C!{[P;eff_copyins!t#<6option00I!z+?0C:!xDk6Decode;WithCeiling8dec_brk!x8=!tt'1C!wr@;bv_unsigned!vJQ6vm_brk!s[Q8m_vmmapsC!zZ78eq_ind_rK!|;<1K!{;;1I6!tXI6Checks3Sys7Prelude<check_result00C7!spT2Mm4Mmap9!sp%!v7$!w>?7Z_to_bvK!u'k1!vp83not!whK3RunDspurious_refusal_cfg!#4Nh2FO6FOCore@!sB0!t/l!#5W+:pure_input!#8`?!#3hG1!#6'A2!u4s=!#9M$brk_iff!#=LP=SyscallEffec!#>2S7MemCopy00K!tD_!#95=bool00C!sF<andbC!{yJ!},/8brk_r_okC!|^]:listNN_eq!tQX9brk_zeros!sdW:brk_unmap!seX=with!yI$next!#3[k2K!x8A1!x8<9andb_prop!#4,:5Riscv!tF'6bv!w?$!z6J2Fs9!sX%_eq!xb^=!xb,_eq!#6A76!#:3$C56Stdlib6ZArith6BinInt1Z3ltb!#;KP?page_round_up_Z!w'=prod01!tI=sub!whB2!sc<:ltb_irrefl!un87f_equal!uRRvm_forget_range!u2=add!#3-;:comparis!#BE$!tOO6VmMaps!#5QSVm!s-$!#GB=!tc/1!sLH2!sLH3!~OW>brk_!y^%!w,$!#FePwith!#Bg&!tK[model_next!#Fh~gF!#D`&_!#59/!#LJ75False!#Hg-!sC-!#NF$0!{R89!s_$_ind".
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
       \/ (e = EISDIR /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some FdDir)
       (* gzio: a write-only or append fd *)
       \/ (e = EBADF /\ exists p off, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFileW p off)
                                     \/ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFileA p off))
       (* a file fd at a position where [off + count] passes 2^63 - 1 *)
       \/ (e = EINVAL /\ exists p off, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off)
                                      /\ rw_pos_einvalb off count = true))
  | RdData bs => exists p off data,
      fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\
      fs_lookup (m_fs mo) p = Some data /\
      bs = file_read data off (Z_to_bv 64 count) /\
      mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo
  end.
Proof.
  intros fd buf count mo rsp mo' evs Hc [-> H]. split; [reflexivity|].
  (* the source's case split (14 fd kinds); the linux-process-semantics model has no
     scalar-read position test, so the EINVAL read result is never produced here (the statement keeps it) *)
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
  - destruct H as [-> ->]. exists (RdErr EBADF). split; [reflexivity|]. split; [reflexivity|].
    right; right; left. split; [reflexivity|]. exists p, off. left. reflexivity.
  - destruct H as [-> ->]. exists (RdErr EBADF). split; [reflexivity|]. split; [reflexivity|].
    right; right; left. split; [reflexivity|]. exists p, off. right. reflexivity.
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
  ltac2:(KReplay.run1z (kr_t_Decode ()) [] "#$B/p%1p%2p%3p'2g0000S10g000fS11Q!s1$2;S12g002[S13O1g003QS14g004gS15g006>S16O1f3f2f1f0O!s:$\Q15Q!s=$4!s?%g008=S17f0O7g008YS18g0094S19f4f2O2Q!s7$:LS1:Q12Q13O1!s]$:fS1;!s5$O3Q!sB$g00;FS1<g00;fS1=g00<IS1>g00<gS1?Q!s%1g00=LS1@O1O1O1S1A!s/%O1S1BO1S1Cg00>1O2S1DO1S1Eg00>PS1Ff3O1Q1;Q!s=%GO3O!tt%Q19f5f3!s2&!t{,2Q!tv+S1H!s@$EQ1Ff4O1Q!se%!sW23!sW,!s@%g00?JS1Ig00?lS1J!w6$@JS1Kf5!s2$B0S1LQ1Jg00BRS1MQ1Bg00C<S1Ng00D1S1Of6!uQ%PO2O2!t#&9f6f4O2!tJ$CQ1NQ1Of4O1O1Q1P!uM%O2f0Q19f7f5!tu45Q!wF1!uK$7!uK;6!sT78!sT&!sR27!uw3Q1IQ1JO1Q1Kf9O1Q!uc$Q!u^$!u,&:!uT%Q!uT0:f8!uT28!uT%Q!uT/!tF,8!tF,g00DhS1R!sB'!s@'!s6,4!{1+=f<f;f0O5!uO,=!uO/H!u;5>!u;8?!u;%S!u;0?f=!u;2=!u;%S!u;'pB1000i201HpB1120i213evspB012!tx0<f;f:!u[+!t~-<!t~&g00EFS1T!v4-!up,!wZ==!uE8>!uE%U!uE0>f<!uE2<!uE%U!uE%g00EaS1V!tM3O2!t,$0Q11!s+$!sD'8!uV%f4!#3q-!|E+F;S1Wg00GES1Xg00HJS1YQ1Bf5O2S1Zf3f4!uk$I0S1[f2f1O2!s6$J:S1\g00JSS1]g00KTS1^g00M5S1_g00NP!#3G$NnS1`Q1`Q1?!s+-!#3Y%!s$,S1ag00OSS1b!un$Z!uL$CO1S1cO3O2f4f3O4O1!x:'S1d!w''WQ1XQ!u&%4O2S1ef2f3O3Q1[!ua$!vw$\Q1]Q1^Q1_Q1aQ!t2&eQ!t&&3f2!t&%!vH&5!#6|+O5S1f!tA%Q1f!tA66O2S1gf4f5!tA%3f2!tA>g!tA'5f4!uE/g00P3!tB'f0O5f1n2111000010120!s#%!zn%i223mo'!s3$2i233eff!s3$3i242mo!s2$4i253req!s3$5!y09d!{s$1!s+$2!s+$3!s+$4!s+$5f0Q16f?f>f=!yz'f2O6!u{5Q1!u|$hf>f?!u|%!sW+!v&>h!v&&S1if?f>!wH'!t'/hf?f@!sx%>!sx:if@f?O4!{O&!}&0@!}&8A!z,%j!}&0Af?!}&,SQ1j!|y%!#5S%!t['AfB!t[%@!t[<CfBO4O1g00QQ!sb00fE!sb%C!sb1!u'31!u'8F!u'%k!u'0FfD!#3/1D!#3/$k!u4%!#5A$fC!sF$2Q1<!s/'=Q1>Q!#=d'2S1lO1S1m!sK-CO2S1nO1S1oQ1o!#>x$ROS1pO1Q1E!uO/g00SGS1qf5!z}-6fP!uc%N!uc12Q1l!sc'!s2%Wf!zN%pQ1Wf!sH%DQ1Wf2g00TES1rQ1Wg00TeS1sQ1sg00UCS1tfRQ1hf7O3g00V@S1uf5g00WFS1v!s?$!v-&R!vU%w!#?h&uf4g00XDS1xf7Q1w!#8l$Q1[g00YCS1y!s~+!u-,g00ZES1zn0!}D$00!}C$Q1zi26;eff_copyinsi271pi281ln101126!sQ$120127128S1{!sZ$9:!sZ&iesi2:2m0!sU%9!sU,:128!sR$;!sR$writes!sL%;!s{1Q1[fP!ty,S1|!yi6Q1qf8f1f6!wi%O6!yx8S!vI%}!yx0SfQ!yx2Q!sM%~Q1}!y{05!xE-!x:$2!x:,1Q!x5$Q!x0$Q1tfQQ1hf6O3!wW$Q!wy%6Q1~!wm,3Q1x!s9%!wh'Q1y!s^-!#;8+!w^5!wE8!s>+!w-4[fO!zc4p!uD30!uD,3!uD3SQ1hf8!uD%6!uD&8!v>+Q1uf5Q1x!s9%!uD/!s^,!uD<S2!uGXQ!y%-21!y%:9!sK$lO1S22f7f6f1f4!y2:T!xc$23!y20TfR!y2,wQ23!x~03!v`'{Q!zS%!v]%!vt+D!vt&!vi1TQ1hf9!vi%7!vi&9!t%+!w#&x!s9%!vi$S24!vl&!sa,!y2V[fR!#7<?Q1qf:Q22f8!#HH%pO1f1!vL:U!vL%5!vL0UfS!vL,}Q25!vL820Q!wv$24!v8$VQ1rf0!s^&r!vE,UQ1hf:!vE%8!vE&:!sz+!v[&x!s9%!#I;%O!zu%!sn1WQ1hf<!sn%:!sn&<!u<&W!u<%6!sz,9Q1xf<Q26!sz/!x?%r!~E&!wP$XQ1hf=!wPB[fV!zc/7!w;:>Q22f<f;!w;'Q1G!w<:Y!t~%8!y+%9!w?+YfW!w?+26Q28O3O2S2:O2S2;!#J'&<1E!s1$<f1!vB3VQ1hf;!vB%9!vB&;!tB&V!tB%<!vB,8Q1xf;Q2<!z]'=g00[OS2>!vK,!vC$!wA,!vC,[fU!v2/?O3g00[oS2@!tZ&!vx,uf;!tZ&=!tZ&X!tZ%A!tZ%S2B!xC&xf=Q2A!s:%Cf!~k-rQ2BQ!tf+rQ2C!s4$O!#Ba'!u{%tfYQ1hf!sN$uf<!tD&>!vg&O2!si/!te%x!sD%!sB,!xF6?Q22f=f<!xFEZ!uN%D!|\0ZfX!xC,AQ2D!#C5/!u/'[Q1h!#Dm$uf>!u/&@!s}&[O1O1!u88>Q1xfA!sM&\!#AX$!sK'2@Q1tf]Q1hfBO3S2EQ1uf@!t%&!u$']!u$%F!z#%G!w:2E!w:0G!w:5tf^Q1hfCO3!tg2A!t6&!#<y&^!u9'!w,=DQ22fBfA!w,E_!u'%H!w,0_f]!w,,FQ2H!w,3tf`Q1hfE!tz4D!tz&F!t,&a!tz2!#Ej$!uj&g00\RS2IQ1Bf1f0!ss/Cf2f1O3!#OZ%2J!s;&1!#4''rQ!s^%!sM$!s^$S2K!#Nn%2K!sU&3f2!sj'g00]?!t7+f1n20!#4H&!#M|'i2=1bpB012=i2>1a!s1$>!u'&2JpB112=!s+$>f0fH!uY&c!v`%Lf2!u2+HQ2LO3Q1R!#Av+d!sL%M!s8$!vL'H!vL&0!sK&e!sK%N!vO-!sQ-xf1!sN&f!sN%O!{+1!#3i&gQ1h!t[%!#3i-e!#;/C3Q22fKfJ!yKEh!tN%!#^o0hff!yK,OQ2P!#;0-i2?2E!#Ps$?i2@2E!s>%@i2A1r!w-$A!ub,G!v5%Q2MQ2M!v&6GQ1xQ2NQ2N!uw9f!sc$O!ux3d!ux1!#LO$!}5+u!#V3$!st,o!zA1!#O<$o!zA01u!#Xg$!z>&R!z>'R!sR&!z>1^4!t1%!z;;B2l2!v%$Bi2C2l1!s2$CS2S!tz&2Q!vR$B!s+$CS2Tf0fK!vI'P!w7$S2U!#XQ$!tM$KQ2UO3Q2SQ!sR$LQ1x!x/&j!x/%VQ2VO2S2Wf4!s[+LQ2W!zz&o!vO$nO1S2X!vK-!yK/!sv&l!sv%YQ22f0!#Oc%!yX:2YO2S2Z!yO-lfj!yO,VQ2Y!yO%i2D2z!#`8$Dg00_=S2[!#3;$_YS2\g00`6S2]!zW0k!#7]$S2^O1S2_Q2_O2!wo$!uQ$N!s1$oQ2\Q16Q2ZO2S2`!s:%f0Q1bQ1ng00a4!#4U&Y!t~$]Q2ZO1S2aO2!s9%g00aTQ2aQ2a!{g$4Q2XO3Q2X!#@z,100!s74O3!#3b$f0g00b1S2bg00bQQ2_O1O6!tr&M!tr1^O2Q2X!sq1000O3Q!u0&!uR'P!u>+!sU9!x&=o!x&%cQ22Q2X!#Jb%!x';c!#?7$d!x'+ofmO!#P80mO1O1Q2!#[%$2e!~`&?!#93%ofO!vM%!yw%!yo=!t_+0!t_3!tL$2eO2i2E2u!y8%!#WA'!~_$nQ1h!t\&n!uT%f!~k/S2g!sU%f1Q1[fn!s@/h!vJ@q!st%i!ti%!u4$!vK>iO2S2j!{P-qfo!{P,cQ2i!#5y'000f7!u:&2gQ1[fl!td/k!#581o!~R$c!#582m!sZ/lO3g00c5!s\$0!s+$WQ10f0f1!w:$0Q10i2F1m!wf$Fi2G6ranges!s6$G!sJ'2Q1nQ10f1f0!#[k'!s6%6f2g00cR!ue%f!tC$mg00dPQ2m!s;&0O2O2f4O3O2i2H1nn2001127!#5P$12>12Hi2I4rest!#Nb$G!zs%2112712I!xL$F!s+$Gi2J@forget_vm_!t{&?1!sr$J!{f%g00dmS2n!s4$JQ2nQ1=!~}$Jg00eSS2oQ1Cg00fJS2pQ2!uY$2pfqf5i2K4m_fdi2L4m_vmi2M4m_ioi2N6m_fsysi2O6m_proci2P5m_limi2Q6m_timen0112F00017012K12L12M12N12O12P12Qf4i2R1vi2S9vmst_mapsi2T!s3%lazyi2UA!s@&terializedi2V;!s;$kerneli2W!sW%vdso!tA$R00015012S12T12U12V12Wf3i2X;vm_reservedi2Y7vm!tC&Z;vm_noaccessi2[<vm_start_brki2\6vm!s0%]8v!u]%ti2^<vm_mmap_basei2_:vm_init_sp!tX,8012X12Y12Z12[12\12]12^12_f1i2`;bv_unsignedi2a8bv_is_wf!xi%=!y+'`12ag00gBg00ghg00hNi2b1yi2c2y'!t<$b0003!#jB$c!s'$Q2bQ2>Q2bi2d1x!sJ$d!sJ%0!#<m$i4Q2]Q2jO1S2qQ2qO2!#5~3g00j7g00k1S2r!~N&!|x$iO3fq!#5Q$sQ2si2e1c!t1$e00032012F1210101i2f1e!zm$f!}b&p!#4;+p!#3E$tO3S2u!}q-2hf0!#8P%0Q2ufn!~M&0Q1yfq!tP+oO3!#6D%!s?$r!t#,r!#H5$fpO3Q2[!sF&s!sF,s!sF%S2v!sB$!#56;t!to%w!#56Hw!#D-/t!#WX'!#8X&0!#8X$!#e\%!~$%!tm&!tW&!#5%,t!u]$wO3S2x!#5+00!#C>09fuf!#mG,!u<6v!u<%y!u<Iy!u<0vQ1yf!#B1$yO3S2z!uJ1Q2z!uK%y!#@3&g2HvpB112g!#Fh$!#qT$!uQ,2v!#7;-{Q2{!u;%tQ2xO2Q!#yG%!u<6u!u<%|!u<I|!z\%}!u?+uQ1yfu!u?$|O3S2~O2S30!uB1~O1S3!uE$|O3S32O2Q1V!t[+2}!tn%30Q32f0Q1RQ2oQ!|#%u!|#&|O3Q2o!s|+f0!v:&!u|$R!st$C!tk$Q31g00l4!ta,O6O4O4!sO$g!s+$0fqf1f<fkO8fqf0O6i2h2H2pB212hi2i2H!#G9$if0O1!s<$ii2j2H!w9%j!s<%012jn2002!}R%0!}K$!wQ$:!#bX$2l!#=x92t!w0It!yF0pfn!#=i+fQ2t!#=i-!t]$eQ2kO1f0!v'$WQ2lO2!u5&jfPf0O6!sL$?S33Q33n!#5^$1020101f1!sP&=!s+$?fNf2O6!s2%!sh%!s+$@!s2'0!z>'?!s+$@fIf0f2f7f<O9i2k2E!st%k!sV-@!s+$k!#K`$!#K^'1012!#5o%!sR$<!s|-<!sRH!tV%<!v8$rQ2=Q2b!#@R+zQ2?O3S34!~l$!s7$1WQ1Wp-0f0g00mhS35g00nEQ35!#6f5!vy'fS36Q17Q27f0O6S37Q!s]%aS38Q2;f0O2!v94<!w%20f2!sL&<!w1'0120Q1DQ1EQ34Q!s|$Q38!yK7!#c-5bQ1D!#O_$!#F'$9O3Q2:O2!t[3i2l2ci!s2$l!s+$7!vv&101128!tn%!#A<%8!{B+0Q1p!#n\$O1!vl,1[fT!#3l,39!#8U%!sC$!vA&?f0O6!u@>=Q22!$/&$bQ1p!u8%f8!{e5A!{e0XfV!{e,<Q!#be&!uc5m2c!#Hx$m!s+$F!uc:F!uc2lQ1m!u^0S!#8[/!u[239!u[B<!uT$l!uT&:f9f8f7!uZ56!uZ0WfU!uZ,5Q!#j9&!uZ5n2w!uZ%n!x?N!xp-!v9%E!s+$D!so-A!#|R0i2o1si2p7eff_reti2q9eff_zerosi2r:eff_unmaps!{R$o01016112p12;12q12r129126f1O1i2s2_H!t5$!u2%0!~=+1!~=8!s+%j!#7`%!sZ'9f0f8O7!s4$j!#3#>0!vN'g!#3MA!}j/!vI%2i2t3rsp!s3$t!s+$4o").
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
