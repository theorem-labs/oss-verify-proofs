(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem ITree Nodes.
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
  (* #2049 devices: the fd is not a device ([nstep_dec_read_dev] has the device arms) *)
  match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with Some e => fd_nodev e | None => True end ->
  nstep (NRead fd buf count) mo rsp mo' evs ->
  evs = [] /\
  exists a, dec_read buf count rsp = Some a /\
  match a with
  | RdErr e => mo' = mo /\
      ((e = EBADF /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None)
       \/ (e = EISDIR /\ exists k, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdDir k))
       (* gzio: a write-only or append fd *)
       \/ (e = EBADF /\ exists p off, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFileW p off)
                                     \/ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFileA p off))
       (* #2049: a file fd at a position where [off + count] passes 2^63 - 1 *)
       \/ (e = EINVAL /\ exists p off, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off)
                                      /\ rw_pos_einvalb off count = true))
  | RdData bs => exists p off data,
      fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\
      (* #2049: a file fd holds an inode; its bytes are [fs_ino_data] *)
      fs_ino_data (m_fs mo) p = data /\
      bs = file_read data off (Z_to_bv 64 count) /\
      mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo
  end.
Proof.
  intros fd buf count mo rsp mo' evs Hc Hnd [-> H]. split; [reflexivity|].
  (* #2049 (         k1): the 13 fd kinds of e8396b0b; the FdFile arm tests the position *)
  revert Hnd H. destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  2: { intros _ [-> ->]. exists (RdErr EBADF). split; [reflexivity|]. split; [reflexivity|]. left. split; reflexivity. }
  destruct e as [ch|p off|p off|p off|p off|k|sk|pi pw|rd wr|rd wr|si sside sst|ectx|fam]; intros Hnd H;
    cbn [fd_nodev] in Hnd; try contradiction.
  - revert H. destruct (rw_pos_einvalb off count) eqn:Hpos; intros H.
    + destruct H as [-> ->]. exists (RdErr EINVAL). split; [reflexivity|]. split; [reflexivity|].
      right; right; right. split; [reflexivity|]. exists p, off. split; [reflexivity|exact Hpos].
    + cbv zeta in H. destruct H as [-> ->].
      set (bs := file_read (fs_ino_data (m_fs mo) p) off (Z_to_bv 64 count)).
      pose proof (length_file_read_le_count (fs_ino_data (m_fs mo) p) off count Hc) as Hl. fold bs in Hl.
      exists (RdData bs). split.
      * unfold dec_read. destruct bs as [|b bs'] eqn:Ebs; cbn [delivered_writes].
        -- unfold len_word. cbn [length Z.of_nat]. rewrite errno_of_lit by lia. reflexivity.
        -- rewrite bv_eqb_refl. unfold len_word. rewrite unsigned_lit by (cbn [length] in *; lia).
           rewrite Z.eqb_refl.
           replace (1 <=? Z.of_nat (length (b :: bs')))%Z with true by (symmetry; apply Z.leb_le; cbn; lia).
           replace (Z.of_nat (length (b :: bs')) <=? count)%Z with true by (symmetry; apply Z.leb_le; lia).
           reflexivity.
      * exists p, off, (fs_ino_data (m_fs mo) p). split; [reflexivity|]. split; [reflexivity|].
        split; reflexivity.
  - destruct H as [-> ->]. exists (RdErr EBADF). split; [reflexivity|]. split; [reflexivity|].
    right; right; left. split; [reflexivity|]. exists p, off. left. reflexivity.
  - destruct H as [-> ->]. exists (RdErr EBADF). split; [reflexivity|]. split; [reflexivity|].
    right; right; left. split; [reflexivity|]. exists p, off. right. reflexivity.
  - destruct H as [-> ->]. exists (RdErr EISDIR). split; [reflexivity|]. split; [reflexivity|].
    right; left. split; [reflexivity|]. exists k. reflexivity.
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

Lemma oerrs_range : forall fl mo path e, In e (oerrs fl mo path) -> (1 <= e <= 4095)%Z.
Proof.
  intros fl mo path e H. apply oerrs_small in H. cbn in H.
  unfold ENOMEM, EACCES, ELOOP, ENOENT, ENAMETOOLONG in H. lia.
Qed.

(** #2049: the descriptor a read-only open binds on a resolution the hub answers ([ores_safe]): the directory's
    key, or the file's inode at offset 0. *)
Definition open_ent (r : Fs.Resolved) (ent : FdEntry) : Prop :=
  match r with
  | Fs.RFound k Fs.EDir => ent = FdDir k
  | Fs.RFound _ (Fs.EFile ino) => ent = FdFile ino (Z_to_bv 64 0)
  | _ => False
  end.

(** The answers of the #2049 read-only open ([RelSpecF.orel] at word 0): an errno that leaves the model as it
    was, or the lowest free descriptor bound to the entry the walk resolved to ([open_ent]). The premise
    [ores_safe] is [nsafe]'s (no device, modeled). *)
Lemma nstep_dec_open : forall path mo rsp mo' evs,
  minv mo -> (path <> [] -> (length path < path_max)%nat -> ores_safe (ores_of 0 mo path)) ->
  nstep (NOpen path) mo rsp mo' evs ->
  evs = [] /\
  exists a, dec_open rsp = Some a /\
  match a with
  | SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
  | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z
      /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
      /\ exists ent, open_ent (ores_of 0 mo path) ent
         /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo
  end.
Proof.
  intros path mo rsp mo' evs Hminv Hsafe [-> H]. split; [reflexivity|].
  assert (Herr : forall e, (1 <= e <= 4095)%Z -> rsp = efferr_r e -> mo' = mo ->
            exists a, dec_open rsp = Some a /\
            match a with SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
            | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
                /\ exists ent, open_ent (ores_of 0 mo path) ent
                   /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo end).
  { intros e He -> ->. exists (SErr e). split; [apply dec_plain_err; exact He| auto]. }
  assert (Hok : forall ent, open_ent (ores_of 0 mo path) ent -> open_ok_rel mo ent false rsp mo' ->
            exists a, dec_open rsp = Some a /\
            match a with SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
            | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
                /\ exists ent, open_ent (ores_of 0 mo path) ent
                   /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo end).
  { intros ent Hent [(e & HIn & -> & ->) | (Hlk & -> & ->)].
    - apply (Herr e); [apply openat_errnos_range; exact HIn | reflexivity | reflexivity].
    - pose proof (alloc_fd_range mo Hminv Hlk) as Hr.
      exists (SVal (bv_unsigned (alloc_fd (m_fds mo)))). split.
      + unfold dec_open. rewrite <- (Z_to_bv_bv_unsigned (alloc_fd (m_fds mo))) at 1.
        apply dec_plain_val; [lia|]. apply andb_true_intro; split; apply Z.leb_le; lia.
      + rewrite Z_to_bv_bv_unsigned. split; [reflexivity|]. split; [lia|]. split; [exact Hlk|].
        exists ent. split; [exact Hent| reflexivity]. }
  (*          h1: the two short names answer an errno and leave the model ([OpenShort.orel0x]) *)
  destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
  2:{ destruct (orel0x_short path mo rsp mo' Hs H) as [-> (e & -> & He)].
      apply (Herr e); [exact (orel0x_short_range e He)| reflexivity| reflexivity]. }
  apply orel0x_plain in H; [|exact Hne|exact Hl]. specialize (Hsafe Hne Hl).
  destruct H as [(e & HIn & -> & ->) | H].
  { apply (Herr e); [apply (oerrs_range 0 mo path e HIn) | reflexivity | reflexivity]. }
  change (resolved_rel mo (ores_of 0 mo path) rsp mo') in H.
  revert Hsafe H Herr Hok.
  destruct (ores_of 0 mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    cbn [resolved_rel ores_safe open_ent]; intros Hsafe H Herr Hok; try contradiction.
  all: first
    [ eapply Hok; [reflexivity| exact H]
    | destruct H as [-> ->]; eapply Herr; [| reflexivity | reflexivity]; unfold ELOOP, ENOENT, ENOTDIR; lia ].
Qed.

(** #2049 devices: the entry a read-only open binds on any modeled resolution, a device included. *)
Definition open_ent_dev (r : Fs.Resolved) (ent : FdEntry) : Prop :=
  match r with
  | Fs.RFound k Fs.EDir => ent = FdDir k
  | Fs.RFound _ (Fs.EFile ino) => ent = FdFile ino (Z_to_bv 64 0)
  | Fs.RFound _ (Fs.EDev Fs.DevNull) => ent = FdDevNull true false
  | Fs.RFound _ (Fs.EDev Fs.DevUrandom) => ent = FdUrandom true false
  | _ => False
  end.

(** A device entry: its open also unpins the descriptor ([RelSpec.open_ok_rel]'s flag). *)
Definition dev_ent (ent : FdEntry) : bool :=
  match ent with FdDevNull _ _ | FdUrandom _ _ => true | _ => false end.

(** The answers of the #2049 read-only open on any modeled resolution ([nsafe]'s [res_modeled]): an errno that
    leaves the model as it was, or the lowest free descriptor bound to [open_ent_dev]'s entry. *)
Lemma nstep_dec_open_dev : forall path mo rsp mo' evs,
  minv mo -> (path <> [] -> (length path < path_max)%nat -> res_modeled (ores_of 0 mo path)) ->
  nstep (NOpen path) mo rsp mo' evs ->
  evs = [] /\
  exists a, dec_open rsp = Some a /\
  match a with
  | SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
  | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z
      /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
      /\ exists ent, open_ent_dev (ores_of 0 mo path) ent
         /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent)
                    (if dev_ent ent then with_fd_unpinned (Z_to_bv 64 fd) mo else mo)
  end.
Proof.
  intros path mo rsp mo' evs Hminv Hsafe [-> H]. split; [reflexivity|].
  assert (Herr : forall e, (1 <= e <= 4095)%Z -> rsp = efferr_r e -> mo' = mo ->
            exists a, dec_open rsp = Some a /\
            match a with SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
            | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
                /\ exists ent, open_ent_dev (ores_of 0 mo path) ent
                   /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent)
                              (if dev_ent ent then with_fd_unpinned (Z_to_bv 64 fd) mo else mo) end).
  { intros e He -> ->. exists (SErr e). split; [apply dec_plain_err; exact He| auto]. }
  assert (Hok : forall ent, open_ent_dev (ores_of 0 mo path) ent -> open_ok_rel mo ent (dev_ent ent) rsp mo' ->
            exists a, dec_open rsp = Some a /\
            match a with SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
            | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
                /\ exists ent, open_ent_dev (ores_of 0 mo path) ent
                   /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent)
                              (if dev_ent ent then with_fd_unpinned (Z_to_bv 64 fd) mo else mo) end).
  { intros ent Hent [(e & HIn & -> & ->) | (Hlk & -> & ->)].
    - apply (Herr e); [apply openat_errnos_range; exact HIn | reflexivity | reflexivity].
    - pose proof (alloc_fd_range mo Hminv Hlk) as Hr.
      exists (SVal (bv_unsigned (alloc_fd (m_fds mo)))). split.
      + unfold dec_open. rewrite <- (Z_to_bv_bv_unsigned (alloc_fd (m_fds mo))) at 1.
        apply dec_plain_val; [lia|]. apply andb_true_intro; split; apply Z.leb_le; lia.
      + rewrite Z_to_bv_bv_unsigned. split; [reflexivity|]. split; [lia|]. split; [exact Hlk|].
        exists ent. split; [exact Hent| reflexivity]. }
  (*          h1: the two short names answer an errno and leave the model ([OpenShort.orel0x]) *)
  destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
  2:{ destruct (orel0x_short path mo rsp mo' Hs H) as [-> (e & -> & He)].
      apply (Herr e); [exact (orel0x_short_range e He)| reflexivity| reflexivity]. }
  apply orel0x_plain in H; [|exact Hne|exact Hl]. specialize (Hsafe Hne Hl).
  destruct H as [(e & HIn & -> & ->) | H].
  { apply (Herr e); [apply (oerrs_range 0 mo path e HIn) | reflexivity | reflexivity]. }
  change (resolved_rel mo (ores_of 0 mo path) rsp mo') in H.
  revert Hsafe H Herr Hok.
  destruct (ores_of 0 mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    cbn [resolved_rel res_modeled open_ent_dev]; intros Hsafe H Herr Hok; try contradiction.
  all: first
    [ eapply Hok; [reflexivity| exact H]
    | destruct H as [-> ->]; eapply Herr; [| reflexivity | reflexivity]; unfold ELOOP, ENOENT, ENOTDIR; lia ].
Qed.

(** #2049 devices: a read on any fd of the invariant, devices included: an errno that changes nothing, or at most
    [count] bytes, from a file, from /dev/null (none), or from the front of the declared /dev/urandom stream. *)
Lemma nstep_dec_read_dev : forall fd buf count mo rsp mo' evs,
  minv mo -> (0 < count < 2^63)%Z ->
  nstep (NRead fd buf count) mo rsp mo' evs ->
  evs = [] /\
  exists a, dec_read buf count rsp = Some a /\
  match a with
  | RdErr e => mo' = mo
  | RdData bs => (Z.of_nat (length bs) <= count)%Z /\
      ((exists p off, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\
          bs = file_read (fs_ino_data (m_fs mo) p) off (Z_to_bv 64 count) /\
          mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo)
       \/ (exists wr, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdDevNull true wr) /\ bs = [] /\ mo' = mo)
       \/ (exists wr k, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdUrandom true wr) /\
            bs = fst (stream_take_z (m_urandom mo) k) /\
            mo' = with_urandom (snd (stream_take_z (m_urandom mo) k)) mo))
  end.
Proof.
  intros fd buf count mo rsp mo' evs Hminv Hc H.
  assert (Hplain : match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with Some e => fd_nodev e | None => True end ->
    evs = [] /\
    exists a, dec_read buf count rsp = Some a /\
    match a with
    | RdErr e => mo' = mo
    | RdData bs => (Z.of_nat (length bs) <= count)%Z /\
        ((exists p off, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\
            bs = file_read (fs_ino_data (m_fs mo) p) off (Z_to_bv 64 count) /\
            mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo)
         \/ (exists wr, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdDevNull true wr) /\ bs = [] /\ mo' = mo)
         \/ (exists wr k, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdUrandom true wr) /\
              bs = fst (stream_take_z (m_urandom mo) k) /\
              mo' = with_urandom (snd (stream_take_z (m_urandom mo) k)) mo))
    end).
  { intros Hnd. destruct (nstep_dec_read fd buf count mo rsp mo' evs ltac:(lia) Hnd H) as (-> & a & Hd & Ha).
    split; [reflexivity|]. exists a. split; [exact Hd|].
    destruct a as [e|bs]; [exact (proj1 Ha)|].
    destruct Ha as (p0 & off0 & data & Hl0 & Hd0 & -> & ->). subst data.
    split; [apply length_file_read_le_count; lia|]. left. exists p0, off0.
    split; [exact Hl0| split; reflexivity]. }
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk; [|apply Hplain; exact I].
  destruct e as [ch|p off|p off|p off|p off|k|sk|pi pw|rd wr|rd wr|si sside sst|ectx|fam];
    try (apply Hplain; exact I).
  - destruct H as [-> H]. rewrite Hlk in H. cbv beta iota in H. split; [reflexivity|].
    destruct rd; destruct H as [-> ->].
    + exists (RdData []). split.
      * unfold dec_read, eff0. rewrite errno_of_lit by lia. reflexivity.
      * split; [cbn; lia|]. right; left. exists wr. split; [first [exact Hlk | reflexivity]| split; reflexivity].
    + exists (RdErr EBADF). split; reflexivity.
  - destruct H as [-> H]. rewrite Hlk in H. cbv beta iota in H. split; [reflexivity|].
    destruct rd; [|destruct H as [-> ->]; exists (RdErr EBADF); split; reflexivity].
    destruct H as (k & Hk & -> & ->).
    assert (Hkr : (0 < k <= count)%Z).
    { destruct Hk as [-> | Hk]; [lia|]. unfold random_page_stopb in Hk.
      apply andb_true_iff in Hk as [Hk _]. apply andb_true_iff in Hk as [H1 H2].
      apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia. }
    pose proof (stream_take_z_infinite_length (m_urandom mo) k (minv_urandom mo Hminv) ltac:(lia)) as Hlen.
    exists (RdData (fst (stream_take_z (m_urandom mo) k))). split.
    + unfold dec_read, len_word. rewrite bv_eqb_refl. rewrite unsigned_lit by lia. rewrite Hlen.
      replace ((1 <=? k)%Z) with true by (symmetry; apply Z.leb_le; lia).
      replace ((k <=? count)%Z) with true by (symmetry; apply Z.leb_le; lia).
      rewrite Z.eqb_refl. reflexivity.
    + split; [rewrite Hlen; lia|]. right; right. exists wr, k. split; [first [exact Hlk | reflexivity]| split; reflexivity].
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
  intros mo rsp mo' evs H.
  pose proof (nstep_mm_vm_only (NBrk 0) mo rsp mo' evs I H) as (Hv & -> & _). split; [reflexivity|].
  apply nstep_brk_iff in H. destruct H as [H _]. destruct rsp as [r ws zs us cs ci]. unfold check_brk in H.
  destruct ws; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (brk_r_ok mo (Z_to_bv 64 0) r && listNN_eqb zs _ && listNN_eqb us _) eqn:E; [|discriminate].
  apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  unfold brk_r_ok in E1. change (w_is0 (Z_to_bv 64 0)) with true in E1. cbn [orb] in E1. apply bv_eqb_eq in E1. subst r.
  apply listNN_eqb_eq in E2. apply listNN_eqb_eq in E3.
  unfold brk_zeros, brk_is_grow in E2. change (w_is0 (Z_to_bv 64 0)) with true in E2. cbn [negb andb] in E2. subst zs.
  unfold brk_unmaps, brk_page_range in E3. rewrite Z.ltb_irrefl in E3. destruct (0 <? _)%Z; subst us.
  all: inversion H; subst; split; [reflexivity|]; split; [exact Hv|]; rewrite m_vmmaps_with_brk_next; reflexivity.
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
  rewrite place_declined_b_null in H.  (*                TRIAL sem727: the NULL-hint decline *)
  cbv iota beta in H. destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
  destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
  (*                TRIAL sem727: at 727298f3 the success test is [linux_place_is] (Checks/Placement.v l.1012),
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
  rewrite place_declined_b_null in H.  (*                TRIAL sem727: the NULL-hint decline *)
  cbv iota beta in H. destruct ws; [|discriminate]. destruct zs; [|destruct us; discriminate].
  destruct cs; [|destruct us; discriminate]. destruct ci; [|destruct us; discriminate].
  (*                TRIAL sem727: [linux_place_is] replaces the four-part guard (as in nstep_dec_mmap). *)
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

(*                TRIAL sem727 (2026-11-15, NOT-OFFICIAL): at 727298f3 a whole-entry munmap removes the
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

(* The success answer a whole-entry munmap has at 727298f3: the witness that makes its injected ENOMEM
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

(*                TRIAL sem727: RESTATED with two premises (team-lead YES, a1c7ab95 confirmed; milestone 3
   finding 2): the range is a whole entry of vm_maps, and vm_maps is pairwise disjoint (dpw) with nonempty,
   non-wrapping entries. At 727298f3 munmap has an injected ENOMEM refusal (excluded here by the node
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
  (*                TRIAL sem727: 727298f3 declines (unmodeled) a range meeting the vDSO pair first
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
