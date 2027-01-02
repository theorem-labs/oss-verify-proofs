(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Decode.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 6 of its 675 lines of code are new or changed and 222 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFP/Lib/Decode.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import PropExec MState Mem ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Decode () := KReplay.lz_vm "##QVI4ELinuxProcessSemantics?!s<25State5Model00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzFP3Lib5ITree4respI47Corelib4Init9Datatypes4list00!t~Revent!t~uNodes5nstepK!t%w4node08K!v'+7Numbers7BinNums1Z01!uKx@!uK$_mm_vm!sF$K!wW15Logic4True01I!sB73and!w8z7!tb&!tF82eq00K!yUA1!yu=prod00I45stdpp9bitvector;definitions2bv!t1/!w[4N02!sD=8positive!sKI3!ty<3nat00C!{oP;eff_copyins!t#<6option00I!z6?0C;!xIp6Decode;WithCeiling8dec_brk!x==!ty'1C!ww@;bv_unsigned!vOQ6vm_brk!s[Q8m_vmmapsC!z_78eq_ind_rK!|E<1K!{@;1I6!tXI6Checks3Sys7Prelude<check_result00C7!spT2Mm4Mmap9!sp%!v7$!w>?7Z_to_bvK!u'k!#5Cx=!#5C$brk_iff!#9QP=SyscallEffec!#:7S7MemCopy00K!tD_!#4~=bool00C!sF<andbC!weJ!xq/8brk_r_okC!xJ]:listNN_eq!tQX9brk_zeros!sdW:brk_un!}]$!seV=with!yI$next!{Gl2K!x8A1!x8<9andb_prop!#4[:5Riscv!tF'6bv!w?$!z6J2Fs9!sX%_eq!xb^=!xb,_eq!#5w76!#5w$C56Stdlib6ZArith6BinInt1Z3ltb!#77P?page_round_up_Z!#>]A!wK>prod01!ti=sub!x0B2!sc<:ltb_irrefl!v687f_equal!urRvm_forget_range!u2=add!#3N;:comparis!#>V$!tOO6VmMaps!#5qSVm!s-$!#CS=!tc/1!sLH2!sLH3!~oW>brk_!y~%!w,$!#BvPwith!#>s&!tK[model_next!#By~!#By$F!#@q&_!#5^/!#H`75False!#D}-!sC-!#Ja$0!{W89!s_$_ind".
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

Lemma avoids_In : forall a n avoid lo hi, avoids a n avoid = true -> In (lo, hi) avoid -> (a + n <= lo \/ hi <= a)%Z.
Proof.
  intros a n avoid lo hi H Hin. unfold avoids in H. rewrite forallb_forall in H.
  specialize (H _ Hin). cbn in H. apply orb_prop in H as [H|H]; [left|right]; apply Z.leb_le; exact H.
Qed.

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
  ltac2:(KReplay.run1z (kr_t_Decode ()) [] "#$<Bp%1p%2p'2g0000S10g000fS11Q!s1$2@S12g002`S13O1g003VS14g0051S15g006MS16O1f3f2f1f0O!s:$kQ15Q!s=$4!s?%g008QS17f0O7g008mS18g009HS19f4f2O2Q!s7$:eS1:Q12Q13O1!s]$;?S1;!s5$O3Q!sB$g00;_S1<g00<?S1=g00<bS1>g00=@S1?Q!s%1g00=eO1O1O1S1@!s/%O1S1AO1S1Bg00>JO2S1CO1S1Dg00>iS1Ef3O1Q1;Q!s=%FO3O!tq%Q19f5f3!s2&!tx,2Q!ts+S1G!s@$DQ1Ef4O1Q!se%!sW23!sW,!s@%g00?cS1Hg00@ES1I!w3$@cS1Jf5!s2$BNS1KQ1Ig00C0S1LQ1Ag00CZS1Mg00DOS1Nf6!uQ%OO2O2!t#&9f6f4O2!tJ$BQ1MQ1Nf4O1O1Q1O!uM%O2f0Q19f7f5!tu45Q!wC1!uK$7!uK;6!sT78!sT&!sR27!uw3Q1HQ1IO1Q1Jf9O1Q!uc$Q!u^$!u,&:!uT%P!uT0:f8!uT28!uT%P!uT/!tF,8!tF,g00EFS1Q!sB'!s@'!s6,4!{-+=f<f;f0O5!uO,=!uO/G!u;5>!u;8?!u;%R!u;0?f=!u;2=!u;%R!u;'pB1000i201HpB1120i213evspB012!tx0<f;f:!u[+!t~-<!t~&g00EdS1S!v4-!up,!wZ==!uE8>!uE%T!uE0>f<!uE2<!uE%T!uE%g00F?S1U!tM3O2!t,$0Q11!s+$!sD'8!uV%f4!#3n-!|B%FYS1Vg00GcS1Wg00HhS1XQ1Af5O2f3f4!ue$INS1Yf2f1O2O3!vh%S1Z!to$VQ1WQ!sX%4O2f2f3O3Q1Y!t1$!uG$!tG$5!#4x+O5S1[!sj%Q1[!sj36O2f4f5!sj%3f2!t?,g00JX!sk'f0O5f1n20010!s#$12!s-%0!x>%i223mo'!s3$2i233eff!s3$3i242mo!s2$4i253req!s3$5!vX9Z!yC$1!s+$2!s+$3!s+$4!s+$5f0Q16f?f>f=!wJ'f2O6!uL2Q16O2S1\f>f?!uP%!sT+O2!w#$L;!sY-\f0fA!sN%?!sN/!yi51!yi8B!yi%]!yi0Bf@!yi2@!yi%]!yi%!{{%f?!sF$2Q1<!s/'=Q1>Q!#8F'2S1^O1S1_!sK-BO2S1`O1S1aQ1a!#9W$M9S1bO1!|H$!uO,g00N1S1cf5!x7-6fL!uc%J!uc12Q1^!sc'!s2%Vf!w`%bQ1Vf!sH%CQ1Vf2g00NoS1dQ!{1$OOS1eQ1eg00OmS1ffNQ1\f7!w/$PjS1gf5g00R0S1h!s?$!v-&N!vU%i!#:J&gf4g00RnS1jf7Q1i!#3N$Q1Yg00SmS1k!s~+!u-,g00ToS1ln!zV'!zU$Q1li26;eff_copyinsi271pi281ln101126!sQ$120127128S1m!sZ$9:!sZ&iesi2:2m0!sU%9!sU,:128!sR$;!sR$writes!sL%;!s{1Q1YfL!ty,S1n!yi6Q1cf8f1f6!wi%O6!yx8O!vI%o!yx0OfM!yx2M!sM%pQ1o!y{05!xE-!x:$2!x:,1Q!x5$Q!x0$Q1ffMQ1\f6O3!wW$Q!wy%6Q1p!wm,3Q1j!s9%!wh'Q1k!s^-!#5r+!w^5!wE8!s>+!w-4YfK!zc4b!uD30!uD,3!uD3OQ1\f8!uD%6!uD&8!v>+Q1gf5Q1j!s9%!uD/!s^,!uD<S1q!uGWM!y%/r!y%:9!sK$!~X$sf7f6f1f4!y2:P!xc%t!y20PfN!y2,iQ1t!x~03!v`'mQ!zS%!v]%!vt+C!vt&!vi1PQ1\f9!vi%7!vi&9!t%+!w#&j!s9%!vi$S1u!vl&!sa,!y2VYfN!#7<?Q1cf:Q1sf8!#C&%bO1f1!vL:Q!vL%v!vL0QfO!vL,oQ1v!vL9qQ!wv%u!v8$UQ1df0!s^&d!vE,QQ1\f:!vE%8!vE&:!sz+!v[&j!s9%!#Cu%O!zu%!sn1SQ1\f<!sn%:!sn&<!u<&S!u<%w!sz,9Q1jf<Q1w!sz/!u,%d!~E&!wP$TQ1\f=!wPBYfR!zc/x!w;:>Q1sf<f;!w;'Q1F!w<:U!t~%y!y+%z!w?+UfS!w?,wQ1yO3O2S1{O2S1|!#De&<1E!s1$<f1!vB3RQ1\f;!vB%9!vB&;!tB&R!tB%}!vB,8Q1jf;Q1}!z]'~g00V9S2!vK-!vC$!wA,!vC,YfQ!v2-2!#H\$VYS22!tZ&!vx,gf;!tZ&=!tZ&T!tZ$23!tZ%S24!xC&jf=Q2!s:&5f!#FD,dQ24Q!tf+dQ25!s4$O!#L/'!u{%ffUQ1\f>!tD%<!tD&>!vg&O2!si/!te%j!sD%!sB,!xF6?Q1sf=f<!xFEV!uN%6!|\0VfT!xC+23Q26!tZ%!#LD%!u/'WQ1\f@!u/%>!u/&@!s}&WO1O1!u88>Q1jf!tL'X!#AX$!sK'22Q1ffYQ1\fBO3S27Q1gf@!t%&!#;i&Y!u$%8!z#$29!w:27!w:09!w:5ffZQ1\fCO3!tg2A!t6&C!t6&Z!u9'!w,=DQ1sfBfA!w,E[!u'%:!w,0[fY!w,,8Q2:!w,3ff\Q1\fE!tz4D!tz&F!t,&]!tz2B!s%$!uj&g00W<S2;Q1Af1f0!ss/Bf2f1!#Kf'2<!s;&1f!vb-!s^$!sM$!s^$S2=!#KQ%2=!sU&3f!#K9-Wi!t7+!#K68i2=1bpB012=i2>1a!s1$>!u'&2<pB11!t2$12>f0fH!uY&_!v`%>f2!u2+HQ2!|F$Q!#Av+`!sL%!#Hb$!vL'H!vL&0!sK&a!sK%@!vO-!sQ-jf1!sN&b!sN%A!{+1!#3i&cQ1\!t[%!#3i-a!#;/C3Q1sfK!#I1%!yK@d!tN%B!yK0dfb!yK,AQ2B!#;0-i2?2E!#N,$?i2@2E!s>%@i2A1r!w-$A!ub,G!v5%Q2?Q2?!v&6GQ1jQ2@Q2@!uw9b!sc$A!ux3`!ux1!#LO$!}5+g!#RE$!st,a!zA1!#@S$a!zA01g!#SO$!z>&D!z>'!#M?$a!z>2X^!t1%!z;;B2l2!v%$Bi2C2l1!s2$CS2E!tz&2C!vR$B!s+$CS2Ff0fK!vI'B!w7$S2G!#Tc$!tM$KQ2GO3Q2EQ!sR$LQ1j!x/&f!x/%HQ2HO2S2If4!s[+LQ2I!zz&!yI%`O1S2J!vK-!yK/!sv&h!sv%KQ1sf0!#B2%!yX:2KO2S2L!yO-hff!yO,HQ2K!yO%i2D2z!#Zr$Dg00YgS2M!#3;$ZCS2Ng00Z`S2O!zW0g!#7]$S2PO1S2QQ2QO2!wo$!uQ$N!s1$aQ2NQ16Q2LO2S2R!s:%f0g00[^S2SQ1`g00\!~U'!#UK$2OQ2LO1S2TO2!s9%g00\^Q2TQ2!#[5$4Q2JO3Q2J!#A#,100!s74O3!#3g$!t?$];S2Ug00][Q2QO1!#Vk%afM!tw1PO2Q2J!sq1000O3Q!u5&!uW'P!uC'!sU:!x/=k!x/%VQ1sQ2J!#?v%!x0;V!#?<$W!x0+kfiO!#P=0iO1O1Q2V!#;R$X!~e&?!#98%afO!vM%!y|%!yt=!t_+0!t_3!tL$2XO2i2E2u!y=%E!sg$!~d'jQ1\!t\&j!uT%Y!~p/S2!#^3%f1Q1Yfj!s@/[!vJ@m!st%\!ti%!u4$!vK>\O2S2]!{U-mfk!{U,VQ2\!#5~'000f7!u:&2ZQ1Yfh!td/^!#5=1k!~W$V!#5=2i!sZ/_O3g00^?!s\$0!s+$VQ10f0f1!w:$0Q10i2F1m!wf$Fi2G6ranges!s6$G!sJ'2Q1`Q10f1f0!#[p'!s6%6f2g00^\!ue%f!tC$`g00_ZQ2`!s;&0O2O2f4O3O2i2H1nn2001127!#5U$12>12Hi2I4rest!#Ng$G!zs%2112712I!xL$F!s+$Gi2J@forget_vm_!t{&?1!sr$J!{f%g00`7S2a!s4$IQ2aQ1=Q1A!#mF$`]S2bQ1Bg00aTS2cQ2bQ10Q2cfmf5i2K4m_fdi2L4m_vmi2M4m_ioi2N6m_fsysi2O6m_proci2P5m_limi2Q6m_timen0112F00017012K12L12M12N12O12P12Qf4i2R1vi2S9vmst_mapsi2T!s3%lazyi2UA!s@&terializedi2V;!s;$kerneli2W!sW%vdso!tA$R00015012S12T12U12V12Wf3i2X;vm_reservedi2Y7vm!tC&Z;vm_noaccessi2[<vm_start_brki2\6vm!s0%]8v!u]%ti2^<vm_mmap_basei2_:vm_init_sp!tX,8012X12Y12Z12[12\12]12^12_f1i2`;bv_unsignedi2a8bv_is_wf!xi%=!y+'`12ag00bLg00c2g00cXi2b1yi2c2y'!t<$b0003001012c!s'$Q2UQ20Q2Ui2d1x!sJ$d!sJ%0!#<r$d>Q2OQ2]O1S2dQ2dO2!#5~3g00eAg00f;S2e!~N&!|x$\O3fm!#5Q$fQ2fi2e1c!t1$e00032012F1210101i2f1e!zm$f!}b&l!#4;+l!#3E$gO3S2!~>-Q2[f0!#8P%0Q2hfj!~M&0Q1kfm!tP+kO3!#6D%!s?$n!t#,n!#H:$flO3Q2M!sF&o!sF,o!sF%S2i!sB$!#56;p!to%j!#56Hj!#D3/p!#W]'!#8X&0!#8X$j!#5<&012F!tm&!tW&!#5%,p!u]$jO3S2k!#5+00!#CC09fqf1!#MU+!u<6r!u<%l!u<Il!u<0rQ1kfr!tZ$lO3S2m!uJ1Q2m!uK%l!#@8&g2HvpB112g!#Fm$!#nk$!uQ,2!#7;/nQ2n!u;%pQ2kO2Q!#t-%!u<6q!u<%o!u<Io!z\%p!u?+qQ1kfq!u?$oO3S2qO2S2r!uB1qO1S2sO1!sI&tO2Q1U!t[+2p!tn%2rQ2tf0Q1QQ2bQ!|#%q!|#&oO3Q2b!s|+f0!v:&!u|$R!st$B!tk$Q2sg00g>!ta,O6O4O4!sO$g!s+$0fmf1f<fgO8fmf0O6i2h2H2pB212hi2i2H!#G>$if0O1!s<$ii2j2H!w9%j!s<%012jn2002!}R%0!}K$!wQ$:!#b]$2_!#=x92g!w0Ig!yF0lfj!#=i+YQ2g!#=i-!t]$eQ2^O1f0!v'$VQ2_O2!u5&jfPf0O6!sL$?S2uQ2un!#5^$1020101f1!sP&=!s+$?fNf2O6!s2%!sh%!s+$@!s2'0!z>'?!s+$@fIf0f2f7f<O9i2k2E!st%k!sV-@!s+$k!#Ke$!#Kc'1012!#5o%!sR$<!s|-<!sRH!tV%!#Tk$dQ1~Q2U!#@R+lQ21O3S2v!~l$!s7$1VQ1Vp-0f0g00i7S2wg00iTQ2w!#6f5!vy'fS2xQ17Q1xf0O6S2yQ!s]$j0S2zQ1|f0O2!v94<!w%20f2!sL&<!w1'0120Q1CQ1DQ2vQ!s|$Q2z!yK7!#c342SQ1C!#Od$!yQ%zO3Q1{O2!t[3i2l2ci!s2$l!s+$7!vv&101128!tn%!#A<%8!{B+0Q1b!#na$O1!vl,1YfP!#3l-{!#8U%!w1%!vA$21f0O6!u@>=Q1sf;f:!u8$b!u8%f8!{e53!{e0TfR!#5w+}Q!#bj&!uc5m2c!#Hx$m!s+$F!uc:F!uc2^Q1_!u^0O!#8[/!u[3{!u[B<!uT$^!uT&:f9f8f7!#X84w!uZ0SfQ!uZ,vQ!#j>&!uZ5n2w!uZ%n!x?N!xp-!v9%E!s+$D!so-A!#|W0i2o1si2p7eff_reti2q9eff_zerosi2r:eff_unmaps!{R$o01016112p12;12q12r129126!#6F'!}o%jO4i2s2_H!tC$!u@%0f9f0f8O7!s4$j!~Y?0!v$'g!#3#A!}D/!u{%2i2t3rsp!s3$t!s+$4o").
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
  apply nstep_brk_iff in H. destruct rsp as [r ws zs us cs ci]. unfold check_brk in H.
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



Lemma mmap_errnos_range : forall r e, errno_ret_in mmap_errnos r = true ->
  errno_of r = Some e -> e = ENOMEM.
Proof.
  intros r e H He. apply errno_ret_in_true in H as (e' & HIn & ->). cbn in HIn. destruct HIn as [<-|[]].
  rewrite errno_of_errno_ret in He by (unfold ENOMEM; lia). inversion He. reflexivity.
Qed.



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

End WithCeiling.
