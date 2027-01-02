(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Lib/RelSpec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 23 of its 665 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RelSpec () := KReplay.lz_vm "##PAI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I4ELinuxProcessSemantics?!s<25State<SyscallInput00!scQ5Model!s\S7FdEntry!s^NMonad7outcome!t>S=!uY&Effec!uZ$!vd'4Init5Logic2eq!s@49Datatypes6option00C!tHP9fd_lookup!s^Q5m_fdsK!t\C1C!u@73notK!wWY:!uw<4bool00C6!s~I3Sys2Fs5Ioctl@tty_only_requestK!t4A1K!uM8and01!x&:x!x&>4lis!{@Ueven!yB;!tY$0K!z{Y1K!twA1C!s~P3SysK!{u_1!{9Rerrno_ret!s^Q6ENOTTY!wl=prod!#3PSMemCopy!xl>3nat!wr\2!uZ;5Riscv7Prelude6bv_eqbC5!|'M4Uapi<SIOCGIFINDEX!|iXAsiocgifindex_spec!w\Rin_argK!v\@2!sEA!#442!sE-app!}g9or!#6IR5EBADF!#5G78eq_ind_rC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP3Lib7RelSpec6Ok_inj!tK86!tK%!#6oY!#5A82eq!}MM2Fs4path!tPZ2!s^Z3!s^Z4!s^Z5!s^Z6!#3XP9Sock!s0$!#3;M!t@17!s^Z8!s^Z9!zV89False_ind!uwStreamE!#;$O!t_1;!t@Q:EventfdCtx!tA\<!#3m+!#H'3Z!s|\=!u?Q8AnonFil!yQ]>!#4pz<Unmodeled_Ok!#3z9x!#D~:iff!#?zP4bind!sYQ9get_!tq$!#<4N7!#@Y%7err!#?yO!tB%u!v3'!s^Q5input!#=FW:ioctl_spec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


Lemma bv_eqb_refl : forall {n : N} (a : bv n), bv_eqb a a = true.
Proof. intros n a. apply bv_eqb_eq. reflexivity. Qed.

Lemma word_unsigned_range : forall (w : word),
  (0 <= bv_unsigned w < two_pow_64)%Z.
Proof.
  intros w. pose proof (bv_unsigned_in_range _ w) as H.
  unfold two_pow_64. unfold bv_modulus in H.
  change (Z.of_N 64) with 64%Z in H. exact H.
Qed.

Lemma errno_ret_unsigned : forall e,
  (1 <= e)%Z -> (e <= 4095)%Z ->
  bv_unsigned (errno_ret e) = (two_pow_64 - e)%Z.
Proof.
  intros e H1 H2. unfold errno_ret, two_pow_64.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (Z.of_N 64) with 64%Z.
  replace (- e)%Z with (2 ^ 64 - e + (-1) * 2 ^ 64)%Z by lia.
  rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.

Lemma errno_ret_error_b : forall e,
  (1 <= e)%Z -> (e <= 4095)%Z -> addr_is_error_b (errno_ret e) = true.
Proof.
  intros e H1 H2. unfold addr_is_error_b.
  rewrite (errno_ret_unsigned e H1 H2). unfold two_pow_64.
  apply Z.ltb_lt. lia.
Qed.

Definition errnos_ok (es : list Z) : bool :=
  forallb (fun e => (1 <=? e)%Z && (e <=? 4095)%Z) es.

Lemma errnos_ok_range : forall es e,
  errnos_ok es = true -> In e es -> (1 <= e)%Z /\ (e <= 4095)%Z.
Proof.
  induction es as [|x es IH]; intros e Hok HIn; [destruct HIn|].
  cbn in Hok. apply andb_true_iff in Hok as [Hx Hok].
  apply andb_true_iff in Hx as [H1 H2].
  destruct HIn as [-> | HIn];
    [ split; apply Z.leb_le; assumption
    | apply IH; assumption ].
Qed.

Lemma read_bytes_aux_prefix : forall k n mp a w,
  (k <= n)%nat -> read_bytes_aux mp a n = Some w ->
  read_bytes_aux mp a k = Some (firstn k w).
Proof.
  induction k as [|k IH]; intros n mp a w Hk Hw; [reflexivity|].
  destruct n as [|n]; [lia|].
  cbn in Hw. destruct (mp a) as [b|] eqn:Hb; [|discriminate].
  destruct (read_bytes_aux mp (a + 1) n) as [r|] eqn:Hr; [|discriminate].
  inversion Hw; subst w.
  cbn. rewrite Hb. rewrite (IH n mp (a + 1) r ltac:(lia) Hr). reflexivity.
Qed.

Lemma read_bytes_map_prefix : forall mp a len k w,
  (bv_unsigned k <= bv_unsigned len)%Z -> read_bytes_map mp a len = Some w ->
  read_bytes_map mp a k = Some (firstn (word_to_nat k) w).
Proof.
  intros mp a len k w Hk Hw. rewrite read_bytes_map_eq in *.
  unfold word_to_nat in *.
  apply read_bytes_aux_prefix with (n := Z.to_nat (bv_unsigned len));
    [lia | assumption].
Qed.

Lemma read_bytes_aux_length : forall mp k a w,
  read_bytes_aux mp a k = Some w -> length w = k.
Proof.
  intros mp k; induction k as [|k IH]; intros a w Hw; cbn in Hw.
  - inversion Hw. reflexivity.
  - destruct (mp a); [|discriminate].
    destruct (read_bytes_aux mp (a + 1) k) eqn:Hr; [|discriminate].
    inversion Hw; subst. cbn. now rewrite (IH _ _ Hr).
Qed.

Lemma read_bytes_map_length : forall mp a len w,
  read_bytes_map mp a len = Some w -> Z.of_nat (length w) = bv_unsigned len.
Proof.
  intros mp a len w Hw. rewrite read_bytes_map_eq in Hw.
  unfold word_to_nat in Hw.
  rewrite (read_bytes_aux_length _ _ _ _ Hw).
  pose proof (word_unsigned_range len). lia.
Qed.

Lemma readable_bytes_aux_full : forall mp k a w,
  read_bytes_aux mp a k = Some w -> readable_bytes_aux mp a k = w.
Proof.
  intros mp k; induction k as [|k IH]; intros a w Hw; cbn in *.
  - now inversion Hw.
  - destruct (mp a); [|discriminate].
    destruct (read_bytes_aux mp (a + 1) k) eqn:Hr; [|discriminate].
    inversion Hw; subst. now rewrite (IH _ _ Hr).
Qed.

Lemma readable_bytes_full : forall mp a len w,
  read_bytes_map mp a len = Some w -> readable_bytes mp a len = w.
Proof.
  intros. rewrite read_bytes_map_eq in *. rewrite readable_bytes_eq.
  now apply readable_bytes_aux_full.
Qed.

Lemma len_word_unsigned : forall {A} (l : list A),
  (Z.of_nat (length l) < two_pow_64)%Z ->
  bv_unsigned (len_word l) = Z.of_nat (length l).
Proof.
  intros A l Hl. unfold len_word.
  rewrite Z_to_bv_small; [reflexivity|].
  unfold bv_modulus. change (Z.of_N 64) with 64%Z.
  unfold two_pow_64 in Hl. lia.
Qed.

Lemma firstn_length_le_Z : forall {A} (l : list A) r,
  (0 <= r)%Z -> (r <= Z.of_nat (length l))%Z ->
  Z.of_nat (length (firstn (Z.to_nat r) l)) = r.
Proof.
  intros A l r H0 Hle. rewrite firstn_length_le; lia.
Qed.

Lemma len_word_firstn_ret : forall (ret : word) {A} (l : list A),
  (0 <= bv_unsigned ret <= Z.of_nat (length l))%Z ->
  len_word (firstn (Z.to_nat (bv_unsigned ret)) l) = ret.
Proof.
  intros ret A l H. unfold len_word.
  rewrite (firstn_length_le_Z l (bv_unsigned ret)) by lia.
  apply Z_to_bv_bv_unsigned.
Qed.

Lemma gather_prefix_full : forall mp iovs bs,
  gather_iovecs mp iovs = Some bs -> gather_prefix mp iovs = bs.
Proof.
  induction iovs as [|[base len] r IH]; intros bs Hg; cbn in *.
  - now inversion Hg.
  - destruct (read_bytes_map mp base len) as [w|] eqn:Hw; [|discriminate].
    destruct (gather_iovecs mp r) as [rest|] eqn:Hr; [|discriminate].
    inversion Hg; subst.
    rewrite (readable_bytes_full _ _ _ _ Hw).
    rewrite (read_bytes_map_length _ _ _ _ Hw), Z.eqb_refl.
    now rewrite (IH _ eq_refl).
Qed.

Lemma gather_iovecs_length : forall mp iovs bs,
  gather_iovecs mp iovs = Some bs -> Z.of_nat (length bs) = iovs_total iovs.
Proof.
  induction iovs as [|[base len] r IH]; intros bs Hg; cbn in *.
  - now inversion Hg.
  - destruct (read_bytes_map mp base len) as [w|] eqn:Hw; [|discriminate].
    destruct (gather_iovecs mp r) as [rest|] eqn:Hr; [|discriminate].
    inversion Hg; subst.
    rewrite length_app, Nat2Z.inj_add.
    rewrite (read_bytes_map_length _ _ _ _ Hw), (IH _ eq_refl). reflexivity.
Qed.

Lemma page_round_up_Z_nonneg : forall z,
  (0 <= z)%Z -> (0 <= page_round_up_Z z)%Z.
Proof.
  intros z Hz. unfold page_round_up_Z, page_size.
  apply Z.mul_nonneg_nonneg; [|lia].
  apply Z.div_pos; lia.
Qed.

Lemma page_round_up_Z_mono : forall a b,
  (a <= b)%Z -> (page_round_up_Z a <= page_round_up_Z b)%Z.
Proof.
  intros a b H. unfold page_round_up_Z, page_size.
  apply Z.mul_le_mono_nonneg_r; [lia|].
  apply Z.div_le_mono; lia.
Qed.

Lemma access_okb_of_le : forall (buf : word) (count : Z),
  (0 <= count)%Z -> (bv_unsigned buf + count <= TASK_SIZE)%Z -> access_okb buf count = true.
Proof.
  intros buf count H0 H. unfold access_okb.
  pose proof (bv_unsigned_in_range 64 buf) as [Hb _].
  apply Bool.andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma access_okb_true_le : forall (buf : word) (count : Z),
  (0 <= count)%Z -> access_okb buf count = true -> (bv_unsigned buf + count <= TASK_SIZE)%Z.
Proof.
  intros buf count H0 H. unfold access_okb in H.
  apply Bool.andb_true_iff in H as [_ H]. apply Z.leb_le in H. lia.
Qed.


Ltac sys_unfold :=
  unfold record_copyins, with_copyins,
    err_ret, ret_only, errno_from, lowest_fd,
    set_fds, set_vmmaps, forget_vm_range,
    set_stdin, set_fs, set_halted, set_tid,
    get_model, get_fds, get_vmmaps, modify, input, sysno, arg,
    bind, pure, choose, alt, unmodeled, emit in *.

Lemma Ok_inj {A} : forall (x x' : A) m m' e e',
  Ok x m e = Ok x' m' e' -> x = x' /\ m = m' /\ e = e'.
Proof. intros x x' m m' e e' H. injection H. auto. Qed.

Lemma Ok_Unmodeled {A} : forall (x : A) m e, Ok x m e = Unmodeled -> False.
Proof. intros x m e H. discriminate H. Qed.

Lemma Unmodeled_Ok {A} : forall (x : A) m e, Unmodeled = Ok x m e -> False.
Proof. intros x m e H. discriminate H. Qed.

Lemma Some_inj' {A} : forall (x y : A), Some x = Some y -> x = y.
Proof. intros x y H. injection H. auto. Qed.

Lemma Some_None {A} : forall (x : A), Some x = None -> False.
Proof. intros x H. discriminate H. Qed.

Lemma None_Some {A} : forall (x : A), None = Some x -> False.
Proof. intros x H. discriminate H. Qed.

Ltac inv_sys :=
  repeat first
  [ progress subst
  | match goal with
    | H : exists _, _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    | H : Ok _ _ _ = Ok _ _ _ |- _ => apply Ok_inj in H; destruct H as (? & ? & ?); subst
    | H : Ok _ _ _ = Unmodeled |- _ => exfalso; exact (Ok_Unmodeled _ _ _ H)
    | H : Unmodeled = Ok _ _ _ |- _ => exfalso; exact (Unmodeled_Ok _ _ _ H)
    | H : Some _ = Some _ |- _ => apply Some_inj' in H; subst
    | H : Some _ = None |- _ => exfalso; exact (Some_None _ H)
    | H : None = Some _ |- _ => exfalso; exact (None_Some _ H)
    | H : False |- _ => contradiction
    | H : true = false |- _ => exfalso; exact (Bool.diff_true_false H)
    | H : false = true |- _ => exfalso; exact (Bool.diff_false_true H)
    | H : _ \/ _ |- _ => destruct H
    end
  | progress cbv beta zeta in * ].


Definition out_det (eff : SyscallEffect) (m' : Model) (evs : list event)
    (o : outcome SyscallEffect) : Prop :=
  o = Ok eff m' evs.


Lemma syscall_spec_29 : forall i m o,
  bv_unsigned (in_sysno i) = 29%Z ->
  syscall_spec i m o <-> ioctl_spec (fd32 (in_arg i 0)) (cmd32 (in_arg i 1)) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_56 : forall i m o,
  bv_unsigned (in_sysno i) = 56%Z ->
  syscall_spec i m o <-> openat_spec (fd32 (in_arg i 0)) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_57 : forall i m o,
  bv_unsigned (in_sysno i) = 57%Z ->
  syscall_spec i m o <-> close_spec (fd32 (in_arg i 0)) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_63 : forall i m o,
  bv_unsigned (in_sysno i) = 63%Z ->
  syscall_spec i m o <-> read_spec (fd32 (in_arg i 0)) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_64 : forall i m o,
  bv_unsigned (in_sysno i) = 64%Z ->
  syscall_spec i m o <-> write_spec (fd32 (in_arg i 0)) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_66 : forall i m o,
  bv_unsigned (in_sysno i) = 66%Z ->
  syscall_spec i m o <-> writev_spec (fd32 (in_arg i 0)) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_96 : forall i m o,
  bv_unsigned (in_sysno i) = 96%Z ->
  syscall_spec i m o <-> set_tid_address_spec i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_214 : forall i m o,
  bv_unsigned (in_sysno i) = 214%Z ->
  syscall_spec i m o <-> brk_spec (in_arg i 0) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_215 : forall i m o,
  bv_unsigned (in_sysno i) = 215%Z ->
  syscall_spec i m o <-> munmap_spec (in_arg i 0) (in_arg i 1) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_222 : forall i m o,
  bv_unsigned (in_sysno i) = 222%Z ->
  syscall_spec i m o <->
  mmap_spec (in_arg i 0) (in_arg i 1) (in_arg i 2) (in_arg i 3) (in_arg i 4) (in_arg i 5) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_226 : forall i m o,
  bv_unsigned (in_sysno i) = 226%Z ->
  syscall_spec i m o <-> mprotect_spec (in_arg i 0) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.



Lemma close_outcome : forall fd i m e o,
  fd_lookup (m_fds m) fd = Some e ->
  close_spec fd i m o <->
  o = Ok (mkEffect (Z_to_bv 64 0) [] []) (with_fds (fd_remove (m_fds m) fd) m) [].
Proof.
  intros fd i m e o Hlk. unfold close_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk.
    split; [|reflexivity]. eexists _, _, _, _. repeat split; reflexivity.
Qed.


Lemma ioctl_tty_outcome : forall fd req i m e o,
  fd_lookup (m_fds m) fd = Some e ->
  e <> FdUrandom ->
  tty_only_request req = true ->
  ioctl_spec fd req i m o <->
  o = Ok (mkEffect (errno_ret ENOTTY) [] []) m [].
Proof.
  ltac2:(KReplay.run1z (kr_t_RelSpec ()) [] "#&uTp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VO1O1O1S13!s/%O1S14O1S15Q15g002;S16g0038S17g003nS18g004fS19g005^S1:O1g006\S1;g0076S1<Q18!s;$7XS1=g008PS1>f2O1f5O2g009DS1?Q18f1O2O3g009fS1@Q1;Q18f2g00:?S1AO3O1Q!s{$;7S1Bg00;WS1Cf6!t&$<]S1D!sc$==S1EQ19Q1:p-0f!s9$XS1FQ17!s%$!s/,g00>2S1Gg00>RS1HO1Q1GQ!s-%F!s1,!s-%g00?HS1I!te$9Q17!s9%cS1JQ17f3f2f1O4S1KQ!s7%<f<g00@[S1L!sf$O4O3Q1IQ!v,$g00A;S1MQ1:O1Q1=Q1>f3O1f?O2Q18Q!s?&f0Q1B!s3'Q1Cf@O1Q16!u3$9!s;&;!s1'f0!tG$:g00AmS1Ng00BkS1Og00CcS1PO1Q1Lg00DXS1QQ15!uN$0Q11Q!x\+2O1S1RQ1LQ!sH&5!s9%SQ1S!sc%E8S1T!sp$!sI%g00F0!sK%UO6S1Vf!sB%!uf&i201opB0120i211m!s1$1pB!zP%W!uB>g00FOS1X!s5$O3!sj%!s_%!se'Yn010!s#$20100S1Z!vL2AO1Q1WQ!sO5[Q!s%,!sX0?!sX;\Q1Z!sX'Y!s[2B!s[;]Q!ta4@!sR&!s;+g00GGS1^Q14f@g00H4S1_O3!v83!{3'0!zW$6!s%$!{7/!zi1!s98!zw+6O1!y@$6!zr'!s4&9f8Q!zj1g00I2S1`g00J9S1a!|Z$JnS1bQ1bg00KM!#3%$cO2f3f9f2!z@%f6f5f0O4S1dO5!tD$!tR%f4g00KlS1eQ1Hf1f0O3S1fO3S1gO2O2i224evs2!xZ$!s6$34evs1!s6$3O2i242m!s4%4O2i251x!s3$!#3J$LIS1h!uY0X!ua/2!zW1!veJ!vR62!u/$!vR'5f4!s}1`Q1af2Q!v1$2f5f!tV%:O1O5O2!u@'!u:'!u5'O2i261yi272m2i283evsn10112!yd$3112612712801!{p+121i291i!s1$9S1i!z@4!s401Q1[i2:1fi2;4chani2<1pi2=6offseti2>2ski2?2idi2@6writeri2A2rdi2B2wri2C4sidei2D2sti2E3ctxi2F6familyi2G2afn0112:000>1112;2112<12=!s-;011112>2112?12@2112A12B003!s8%C12D1112E1112F!sM&G!#5ZCQ1NQ1Og00LcS1jO1Q1RQ!#4t&Q!#4o$UO6!y%1!vw/!#3i&k!wL%500021!uO$1f=f2Q1dO3Q!zt%!zl'!xJ;Q!zT,7!zT&7!yc&7f5f5!zT4!#:C2!zT>!so,!zT&S1l!s7&8!~'/S1mO3!#9o$Q!#9j02O1f;!#9j@<O!#559n!sO2=!sO;oQ!s%,!sX0;!sX;pQ1n!sX'!#6m2>!s[;qQ!ta4!u2'!s;-^Q14f<Q!#6c$!|BCS1rQ1o!{:~!{:,S1sQ!z-89!#3J,3!#3J>S1t!#3;:!|1/4!|1'Vf6!y9/uO3pB1000!sS/3!sS,!zh0S1v!#:3+4!zvJ!{1D!#Aq&=f=!th/w!#Ao,Q!#Aj4@!z~4[Q1]!s%-Z!s8-!yd3C!yd;x!#>\4A!yd:A!ydJQ1]!ya~!ya/y!ya9>!#4iPS1z!#4l?6!yW1{O3S1|!#4rW!#4d&9f9!sx/}!#4d=<!xd4oQ1q!s%-n!s8-YQ1\!#4,4=!x>:=!x><S1~!xA3q!xA~!xA-20!xA9:!~|IS21O2S22!#?<<!~X%9!~K$!#ED,zQ!s[=!#3/-1!#3/+7!x1-23!#3\&f3!sE$7!~m0!#3:m?f?!#F<1!#37;B!yQ4x!y02DO!~t924Q!s%+1]Q1x!s2'!#3]2E!sg;5!t;5C!zE:C!#3]J24!#BT~!#BT,!z?7@!#AER!xeq@f@!z,/6!xhAC!xh324Q25!s%,!x?&!s2%!xB3F!xB;7!xq$!yW8!xB3D!xBL5!#3^~!#3^,8!xE9A!#O3'7f6f0!|a%!#O0+5Q1fO3!x_E!#3%,!su&4f3f2O!#?k,!#>%-29O3f0!y4mBfB!~sKE!y147!xB2G!xn;:Q!s%,5Q27!s2&!yW4H!sg;;!t;5F!yW:F!yWL:!~s~!~sCC!yT+9f8!yT57!yTD!xnb!xk$4!#X+,7fCfC!z#/<!x|=4O1fF!x|4:Q2;!s%-7!s8,!xV4I!xV;=!y,$!yk8!xV3G!xVL;!#3/~!#3/,>!xY9D!xY+:f9!xY58!xYB!#3#48f7f6!#3#-A!w~/?!#3#-!y-Y6!y-0EfE!#3%F6O1fH!y'4=!x<2J!xh;@Q!s%,;Q2=!s2&!yQ4K!sg;A!t;5I!yQ:I!yQL@!#3%~!#3%AF!yN+<f;!yN5:!yN<!xh^7f3!xh-FfF!yp/B!xk=7O1fI!xk4@Q2A!s%-=!s8,!xE4L!xE;C!xt$!yZ8!xE3J!xELA!xE~!xECG!#V1&f=f<!xE5;!xE:!~e5<f;f:!~e/!}]-S2D!~e%!xmQ9f5f!sd$E!s7&HfH!~ZG9O1fK!xm4C!w~2M!xR;FQ!s%,AQ2C!s2&!y;4N!sg;G!t;5L!y;:L!y;LF!y;~!y;CIf5!xT&?f>!y;5=!y;4!xPK:f6!#E3'7fIfI!xMG:O1fL!xM4FQ2G!s%-C!s8,!x#4O!x#;H!xV$!y<8!x#3M!x#LG!x#~!x#CJf6!x#&@f?!x#5>Q!#r9$2f0O3!x0/!~=5@f?f>!~=/!wq0!~:/!xU6<f8f4!xU+KfK!xUG<O1fN!xU4H!wf2P!x:;IQ!s%,GQ2H!s2&!x{4Q!sg;J!t;5O!x{:O!x{LI!x{~!x{CLf8!x;&BfA!x{5@!x{&4!x{,!x;8=f9f5!x;+LfL!x;G=O1fO!x;4IQ2J!s%-H!s8,!wm4R!wm;K!xD$!y&8!wm3P!wmLJ!wm~!wmCMf9!wm&CfBf1!wm3A!wm&5f1!wm%!}b5DfCfB!}b/M!}b3!xB3?f;f7!xB+NfN!xBG@O1fRO!#t:?S!w|;L!sO2T!sO;MQ!s%,KQ2L!s2&!y64U!sg;NQ!t;4S!y6:S!y6LM!y6~!y6CPf<!xV&FfEf4!y63D!y6&8f4!y6'!x,9AO1fS!}I4MQ2N!s%-L!s8,!w94V!w9;O!wh$!xN8!w93T!w9LN!w9~!w9CQf=!w9&GfFf5!w93E!w9&9f5O3O!#GB5HfGfF!}G/Q!}G3!wf6CO1fU!wf4O!vw2W!wK;PQ!s%,NQ2O!s2&!x44X!sg;Q!t;5V!x4:V!#}5J2RQ2P!#XN~!#XN,S!x:9Sf?!w\&IfHf7!x:3H!x:&<f8O3O3g00MWS2T!#@m+!sD$=f9O3!s:,!x^3LfK!$3:'!x^$U!x^/pB0128g00N5S2U!#Wz$TfAfT!#e1+f5O8!#<k&!sE$!#7+%!s5$A!s5%!#HN/!t+&3S2V!#=O-7fFfU!sb/B!s5%!#D1/!sb'!#9A6MfL!ui&?f;O3!uJ/V!#9K57fHfW!t>/EfX!#:]3!t>/!tu,Y!sN1!#g-+!|^6QfP!td&Cf?!td1Z!#Q+-W!tg0[!}l4!t0+2TQ17f]Q17!}A80O1fa!#;0@b!|U;X!sO2c!sO;YQ!s%+!sX1a!sX;ZQ2X!sX'!s[3d!s[;[Q!ta4!u2'!~53b!~5L\Q2Y!~5~!~5/]!~59_f!#mZ$:fUfTfCO4S2^!yQ7!}B$!yQ$HfD!yQ1_!{7/i2H2H0pB112Hi2I2x!$8x$!#<98]O1f`!#7Q3!we%!s%'!w91`!we9!s[,1!xz%Z!xz:!wq3a!#<6KX!#<6~!#<6A^fJ!wM&TfSfBO4!}1+^!}1;_O1fbO2S2_!v|2YQ2[!s%-X!s8,!{r4e!{r;`!|{5c!w#:c!w#L[!w#~!w#C`!$AG&fVfUfDO4S2a!{l7WfV!{l&IfE!{l1`!#6?-bO3!{i'J2x!$Eb$J!wn8^!#5y%!}V=^Q!}H$!#<:-!t7%!#<6<!tu,0!tu&2bO3i2K2x!#WO$Kg00OTS2c!tb%O1Q2_!s1+!tu0f0!yV2[Q2`!s%-Y!s8,!yV4f!yV;d!z,$!#6v7!yV3d!yVL`!yV~!yVCaf`!wA,fE!#@<'0f0Q!$ZP$^O2f\O6!vk/^!#9}+!s%&!#:70!}U&!#8r~!#8r/f`f_Q!{^%8!yj$!x~'!zg$aO1fdO2!uE&0O2S2eO3Q!$\m'1Q!$\h$S2f!u[/2Q2d!xY2g!y,;gQ!s%,`Q2d!s2&!yn4h!sg;h!t;5f!yn:f!#=:KiQ2g!wF~!wF-dfc!y\&ZfYfHO4S2j!#446[fZ!~=%!#Fu'I!#4:0d!#G]0!#47$L3Hnd!s3$Li2M3Hlk!s3$Mf_Q15!x^5bO1feO2S2k!xa%g00P0S2lf0O1O2S2m!xk-Q2lf1O!xp,nQ2dfefd!t~,fIO4S2oO3Q2c!wS$!xu&B!w`-f0!xD9pfgff!sq&]f\fKO4S2qO3i2N1b!|u$Nf0Q1Df`O6!vK5\f[fJ!v;/e!v;/S2rQ2U!t$$Q1Vf\ff!#e;+f0!#Jk+!sF%!#Hp-\ff!#G>0K!#Hp-!#Hr+:f^!s`$S2s!sc,]fg!sc1L!#Jm@_f^!x`2M!x`1h!#Js5:f`!tH&t!tH,`fj!tH1O!tH/S2u!sQ,afkO3S2v!sT/P!sT,S2w!tw5cfb!tw2Q!tw1l!wD1x!#K-'cfmO3S2y!t</S!t</zQ2T!sk%!s+$!tH30ff!tH2UO3S2{!tK/p!#=:-|!#7J%5!#B%%oQ17!s}4Q1Vf0Q!sl$2|O3i2O2m'!s]$O!#=$N!tK&!tm00O3S2}!t#+P2x!t^%Pg00PhS2~!si5o!v[-2fTf0O6fef1O6fff5O6i2Q2H!#?S$Q!s+$!$as$2n20!|a%1012!|j&!sF%i2R1H!s1$R!sQ'1!sQ6212HS3!s/&!s`%S3!t7%L!s+$M!s+$;f0O1g00QBS32!#3[7dO1fgO2S33!#3['R2S34!tK%O2S35!#3]-3!$4I$2!#3_&36Q2h!~l$2q!#3Q-i!#3Q$2pfifh!|A,fMO4S37!xV&!#3'%b!#3'6^f]fL!y@/g!ze/!#3$%_Q1Vf^fh!#g=+!#3$0_!#3$1^fh!|y1M!|y038!#3'$!}T/_fiO3S39!s\/!#gz+3S3:!~|7af`!yr2O!}'1j!}'03;!#3#'b!#3#$3<!tQ,bfl!u+1Q!tN/=!u&&!}]0R!sH,!tk5efd!tk2SO3S3!#uj/n!}N-3?!#V{,efoO3S3@!t</!#[Z+3!~pCh!tH2WO3S3A!tH/r!tH/B!~p2q!~p=!sl$!sW+!~jTrQ!~X$!sg+PQ!~M7q!~M0V!~M$g!~M$hf5O6!~GO!~BI!~?1C!~?4=!s+$<!sm%Q!~B4!~4/jS3D!~4,E!~40D!~42FQ!t:`SbS3G!t:,H!t:0G!t:2I!t:aTZS3J!t:,K!t:0J!t:2L!t:E1!#5x2`O1fcO2S3M!tB+URS3NO2S3O!t<0N!t6+PQ2[!#<h$!{^$YfXfGO4S3Q!#5z-e!#5z'efdQ2o!#5l0^!#5l02j!zD,c!|1/R!#5d'[Q1VfZfd!$$_+!#5d0[!#5d1Zfd!#3^0I!#5d-!#Af-\!s`2[fe!s`1J!s`/!|n4f]f\!~V2K!#5e0f!#5e-f0Q2sQ3!u0$39Q3:Q3;f0Q2vQ3=!#3fBdQ3>O4Q3?!#3?1m!#3?=!sW0!#3?Sn!#3?%?!#3??m!#3?/Rf0O6fcf1O6fd!#3?~!#3?$!{X/g00VJS3S!{N/!#Jo,WDS3T!#Jo%3U!{D0T!#Jo-3VQ!#?U5>f0O1!}a$B!t-/!}d-X<S3W!}d,X!t00W!}d2Y!}d7@!s+$?!}d'B!t:=Y4S3Z!t:,[!t:0Z!t:2\!t:7B!s+$A!~x5!~j'Q1AO2S3]!t%/1A!s{+^!yH/3Q!$cu+g00YlS3_!{%5ZfY!|92H!|9$3RO3f1!yr$!tD'`O1S3a!$4W%!xS0!wI%g00ZKS3b!u//!#5%$fO1fiO2!vH+[ES3c!$w0%3O2S3d!vJ0c!%&M%3!uO+e!#U&1jO!#UV7fifhQ37!#5K-k!#5K'kf!#5%%faf`fO!#Z@'!#5V%d!#DD6`f_fN!#3?-i!#3?-!#5^%aQ1Vf`fj!#M_+!#5^0a!#4|$2u!#59$!#BI$2vQ2wO2Q!#Ln':fd!#5L1dfnO3Q2z!s]&!#A9/T!#A9,!u+4gff!#Kw+!#B$'gfq!#6C0W!sj-!#5=Aj!y:2YO3S3f!v7/t!#8r-g!#5d1s!#5d=fO4Q!sW+!#5dSt!#5d%g!#5d?s!#5d/Xf0O6fif1O6fj!#5d~!#5d4!s+$D!s+$!~\%?!{l'g00\=S3h!|K/!#5~,]8S3i!#5~&j!|<0i!#5~/k!#5~6E!#NU%^0S3l!t0:^NS3m!t0'n!t00m!t00oQ2i!#?$'!#ZkD!#_]2h!#_]I!#OK'!u8$!#Z~,2rQ!#Q?0!ue4F!#8e%g00_FS3p!uh/!#7V,`?S3q!#7V+r!uj0q!#7V1s!#7V6G!x2&!x|%!#aX$1!#aXa1!#aX@]f\f0O3!uv%fHf2!z}&HfKf2f0O7!s4&Nf5f:O7i2S2H!#7X$S!s+$Q!{GB!{m%R!sL?212RfIf0!|G91!|GH01!sL8R!s+$P!sL7!#k6$!sL-K!sLHJ!sLHI!sLH8!s+$O!s+$5!}o'Q1tQ1hQ1|Q2!#4Q0!#<j$Q23!$>73!$~Y/7!$xT/3tO3S3uQ!#=A1X!#5#1!%3x-3vO3g00a7S3wQ!%4>0f0!%;R'R!{z%!%#X]:f:!tD/xO!%#X<=O!$'x2qQ1\!s%-o!s8-YQ1Z!s5$!#=x/!%4&&!#3E2>!#rlJ1\!$&5~!$&5+3!%+p9;!%#UI3z!w\`;f;!#?y/!wY;>!wY4!%H7$!s%+q!s8-YQ1[!s5$!wY0?!wY:?!wYLZ!#wG~!#wGA<!wVG!}'@!%0?-3{!$v}G!wz4w!wi>@O2Q!%3V<!u4@!tTO!yM$3f1!$;n'7f>!$:',4S3|!ts:3O1fA!y^4]Q1x!s%-[!s8-Y!%++&!y^0B!y^:B!y^Lx!y^~!y^BS3}f?!wS?!#8R79!$qB>!we65!we&!%'+$!wQ65!%'%%!%#{<!tq8!$rWN!y5,A!$s_-!t_:6O1fD!y23!$}z%!s%+4!s8,1Y!$~C%!y21E!y2:E!$+3K7!#3j~!#3jABf2!w<5!y#8?!$`HC8f4!xq%<!w8:8!$|k%!$ye<4!t[/!t32!$lH'DfD!xKD9O1fG!xK4!$wD$!s%+:!s8,1Y!$we%!xK1H!xK:H!xKL=!xK~!xKCEf5!vn,!xC8D!$[%8;f7f3O4Q!$v6$!v}6<O1fJ!v}4!$og$!s%+@!s8,1Y!$p0%!v}1K!v}:K!v}LC!v}~!v}CHf8!v}-!$N\$=fHf9fH!%M#+f1!$N\-=fHO!#X~,9!s5%!#X/+!%M^+!#h-/7f>fI!s_/:!s5%!s_,6!s_/!xY7!#>R'J!|J/!#Ya'@fK!t-/=fL!t-19!t-1!te,M!sN1!#H?+3!tT@N!tT:OO3Q2V!#Y{%QQ1!$Mz<UO2Q!$Tf<C!{_A!tV+S!tV/!$3<$!#B6&!tF6QO1fT!{]4!$Y$$!s%+M!s8,1Y!$YI%!{]1U!{]:U!{]LO!{]~!{]CRfB!{]/!wp$R!wp;SO1fVO2S3~!vS2PQ2Q!s%-O!s8,!$;A3YO!$;A84!sm$!sR1W!vy:W!vyLQ!vy~!vyCTf0!zvJT!zv:!$Q&8R!|>DR!xA/!$GH+3~!s1+!s~0f!$GH2QQ40!s%,!x:%!s2%!x=4Z!x=;1!xl$!sR0X!x=:X!x=K40!x=~!x=CUfT!vu,!we$!$GB+RO2fP!$GB0R!$eP+!$eb7!|6&!$dE~!$dE/fTfS!zM/!$GG5UO1fXO2Q2eO3Q!$G'241!x<2[!xh;2Q!s%,0Q41!s2&!yQ4\!sg;3!t;5Z!yQ:Z!$G'J44Q42!w/~!w/-XfW!~VJX!~V/S45!~Y'112L!$FY%S!$9|7VO1fYO2S46Q2mO3Q2nQ41fYfX!~W2B!wo+BQ2p!$HE$!{%0!#iN%T!#t'1!tw3Y!tw17!#aV92WO3Q3w!s[&!$eg'!#a=$S48!$1T/49!s/$!$<m3Q!$<h9XO1f[O2S4:Q35O3Q36Q43!uI1!uj,]!uj+]f\!uj9V!ujB[!#K]/!#d?A\!sS1w!s=3!#d8&!uv/;!uv4!$1|A4:Q3EO3Q3FQ!scYHO3Q3I!scZKO3Q3L!scE!x#4TO1fWO2S4<Q3OO3Q3PQ2Q!$[$$!x#5Y!x#+!{40!t0$!x#&R!x#BW!zk1=Q3_Q45!w[,X!w[=!uQ/Q!$+c046Q3UO3Q3VQ!zx6!$+894:Q3XO3Q3Y!vV7!$'aA4:Q3[O3Q3\!sc7!$'2;4<Q3]O3Q!$&l0!vD+!w9+3_Q4=Q!$&/>Q!$&&6ZO1f]O2Q3dO3Q!$%O3^O!$%O8!}<0!x\,_!x\+_f^!x\9X!x\B]!}]O^!}]9^!y$I!s+$!#|+7Q!#|#046Q3jO3Q3k!yB7E!#5<$l!sX3nO3Q3oQ44!#7oA!w8,f!#{%8\!#{%J!#8^?47Q!#7X0!u?4!#{-&Q!#{%04:Q3rO3Q3s!zv7!#zR~!#zR9QfP!#zR+!uB%fC!#zL/Ff5f9!s4&!#zFo!vX-!#yrH!#x~n5!sLCf0O1!sD-2!s/$!s'$!sF%!#G+$!sA$31125!se$801Q1vQ2T!|u,u!s1,9!&9u/!%lmg!#l~$IQ3}f?!&0`T3uQ3zO!%ue=0120g00b\S4>!u$kxO!%;B;3!#z>%!#w^<2!#4^+:!%BK3!#4X&Q1fO3S4?!u}Ef6Q!uO0!uFTJ!#]s$!%_1%}!uQ=9!%}C%!%z`<!uQ-!%ax&!u9?!u1&!u$Y8f8!u$%m!u$=8!&5'$S4@Q!&0c<8!u',8!u'>!w`+!u%7!tn03tQ3t!tc=7O1f:O2S4A!#TR1!&5B$!s%+!#<g/!s,$!#Mc6B!s^-YQ1o!s5$!sa0!&6Z&!#9=2;!#ufKn!$$y~!$$y+4C!wi98f7!wi,7!|A=2}O!%Q`/!|X'E!yS0{Q1{!wc=6O1f9O2S4D!wc1!w-&!s%+!w$09!wc;E!s^-YQ1n!s5$!xF8!wc3:!wc$S4F!wfGp!#Y,~!#Y,A7f6Q1u!#4r9!$Bs-!#By'3S4GO3S4HO2!$AD&!w_%O2Q2T!#Ee+?Q18f5O2!s8,!wy2f0Q!yI?23O3Q4H!x~&0!xv$!sb,5Q!wd%!s%+!w^18!xA9!s[,1YQ1pQ4E!xy:!x>39!#^BKB!#Wl~!#Wl+!w~+4H!#[s14A!#[h8!&Bg+o!#3n&!&By-!&6g$!&A\~!&A\/f:f9Q3{!#d~%!#YE&5!#R72@!#Y7'2T!w\$D!#KW%<f;!#3[+!$4R,S4I!#GR&!$Hz7!$9[,O2S4JQ!&E3$f5O6S4K!s_$!#XAK:!#>j$S4L!#XA'!tt2>f=Q29!t_@<!t_/Q!$:9$f7O6S4M!t\4!#U]BL!#W#+!scX!#W#&!scX!#W#&!scC!s]/D!#Vq+!vW1!y4,!vW33v!vE%:O1f3!$DR%!#Ui9@!#Ui+!xH5!#Ui:L!#Ui+!u@5!#UiBL!#Ui+!sc5!#Ui<D!#Ui'!#S#03v!#Of+f0Q3`O1!#5e%!#U_D<!&bc%!#U_&!w#2@!%MD&Q1V!&<_0!w95!sN+>!zj3@O1f9!wK1!s+$!#T4G@!#T4+!we5!#T47@!#T4'!uD/1!#Sw2!&Ca1f<f;Q!~u-!~S0!tG4!#S<:L!#S<+!xI5!#S<~!#S<93f2!#<o%!#=L%4GO2O4Q4Df3O6O4!s$'f4!$Ma'RO4g00c6S4Ng00cOS4OQ17!&h8$dB!#~>>9O!%M:?!&d,$e:S4PQ1P!s3$f6S4Q!sG$!wS-000S4R!sc2;O1Q!s^&Q!sY:SQ!s%+!#=E4!sb@Q4R!sb'!sE%!sg2<!sgG!uc4!sY+!s@-4FQ4OQ16!vm%fn!s1$`Q1af0!&a{$0!}q&9O4!t99!tG3S!#<w,012;20!yO&!s-:!#V@$>20!y_&0!#<w'0!y_,012E1012F!sM&G!uB$jO1!#Bd3!#Vc$1f6f5f3O7Q1vO2eQ!yQ$gb!&2;$!s@$5!s@%i2T4Hreq!s\$T!|040i2U1e!s1$U!t#%!v'%i2V3!s\'Vi2W2fd!s2$Wo").
Qed.


Lemma set_tid_fresh_outcome : forall i m o,
  m_tid m = None ->
  set_tid_address_spec i m o <->
  exists t, (0 < bv_unsigned t < PID_MAX_ENVELOPE)%Z
            /\ o = Ok (mkEffect t [] []) (with_tid t m) [].
Proof.
  intros i m o Htid. unfold set_tid_address_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Htid in *; inv_sys.
    eexists; split; [split; eassumption|reflexivity].
  - intros (t & Ht & ->). eexists _, _, _, _. split; [reflexivity|]. rewrite Htid.
    split; [|reflexivity]. eexists _, _, _, _. split; [exists t; split; [exact Ht|reflexivity]|].
    split; [|reflexivity]. eexists _, _, _, _. repeat split; reflexivity.
Qed.


Lemma brk_outcome : forall req i m o,
  brk_spec req i m o <->
  exists r, brk_r_ok m req r = true
            /\ o = Ok (mkEffectU r [] (brk_zeros req r (vm_brk (m_vmmaps m)))
                                   (brk_unmaps r (vm_brk (m_vmmaps m))) [] [])
                      (with_brk_next m req r) [].
Proof.
  intros req i m o. unfold brk_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys.
    eexists; split; [eassumption|reflexivity].
  - intros (r & Hr & ->). eexists _, _, _, _. split; [reflexivity|].
    split; [|reflexivity]. eexists _, _, _, _. split; [exists r; split; [exact Hr|reflexivity]|].
    split; [|reflexivity]. eexists _, _, _, _. repeat split; reflexivity.
Qed.




Definition mmap_err_out (m : Model) (o : outcome SyscallEffect) : Prop :=
  exists e, In e mmap_errnos /\ o = Ok (mkEffect (errno_ret e) [] []) m [].




Lemma read_dir_outcome : forall fd buf count i m o,
  fd_lookup (m_fds m) fd = Some FdDir ->
  access_okb buf (bv_unsigned count) = true ->
  read_spec fd buf count i m o <->
  o = Ok (mkEffect (errno_ret EISDIR) [] []) m [].
Proof.
  intros fd buf count i m o Hlk Hacc. unfold read_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk, ?Hacc in *; cbn [negb] in *; inv_sys.
    reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk, Hacc. cbn [negb]. split; reflexivity.
Qed.

Lemma read_file_outcome : forall fd buf count i m o p off data w,
  fd_lookup (m_fds m) fd = Some (FdFile p off) ->
  access_okb buf (bv_unsigned count) = true ->
  rw_pos_einvalb off (bv_unsigned count) = false ->
  fs_lookup (m_fs m) p = Some data ->
  let bs := file_read data off (Z_to_bv 64 (rw_count_clamp count)) in
  read_bytes_map (in_wmem i) buf (len_word bs) = Some w ->
  read_spec fd buf count i m o <->
  o = Ok (mkEffect (len_word bs) (delivered_writes buf bs) [])
         (with_fds (fd_insert (m_fds m) fd (FdFile p (off + len_word bs))) m) [].
Proof.
  intros fd buf count i m o p off data w Hlk Hacc Hpos Hfs. cbv zeta. intros Hw.
  unfold read_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk, Hacc in *; cbn [negb] in *;
      rewrite Hfs in *; cbv zeta in *; rewrite Hw in *; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk, Hacc. cbn [negb].
    rewrite Hfs. cbv zeta. rewrite Hw.
    split; [|reflexivity]. eexists _, _, _, _. repeat split; reflexivity.
Qed.

(** In the linux-process-semantics model, the scalar FdFile read arm has NO position test there (offsets wrap at 2^64), so the
    position premise above is not needed.  This form is the one the node facts use.  The patched-only
    lemma [read_file_einval] (a read at or past 2^63 answers -EINVAL) is FALSE in the linux-process-semantics model and is not stated here. *)
Lemma read_file_outcome_any : forall fd buf count i m o p off data w,
  fd_lookup (m_fds m) fd = Some (FdFile p off) ->
  access_okb buf (bv_unsigned count) = true ->
  fs_lookup (m_fs m) p = Some data ->
  let bs := file_read data off (Z_to_bv 64 (rw_count_clamp count)) in
  read_bytes_map (in_wmem i) buf (len_word bs) = Some w ->
  read_spec fd buf count i m o <->
  o = Ok (mkEffect (len_word bs) (delivered_writes buf bs) [])
         (with_fds (fd_insert (m_fds m) fd (FdFile p (off + len_word bs))) m) [].
Proof.
  intros fd buf count i m o p off data w Hlk Hacc Hfs. cbv zeta. intros Hw.
  unfold read_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk, Hacc in *; cbn [negb] in *;
      rewrite Hfs in *; cbv zeta in *; rewrite Hw in *; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk, Hacc. cbn [negb].
    rewrite Hfs. cbv zeta. rewrite Hw.
    split; [|reflexivity]. eexists _, _, _, _. repeat split; reflexivity.
Qed.



Definition open_reads (i : SyscallInput) (pathp : word) : list (word * nat) :=
  [(pathp, cstr_access_len_aux (in_mem i) pathp path_max)].

Definition after_copyins (R : list (word * nat)) (body : outcome SyscallEffect -> Prop)
    (o : outcome SyscallEffect) : Prop :=
  match o with
  | Ok eff m' evs => exists core, body (Ok core m' evs)
                                  /\ eff = with_copyins (R ++ eff_copyins core) core
  | Unmodeled => body Unmodeled
  end.

Lemma record_copyins_iff : forall R (spec : Sys SyscallEffect) i m o,
  record_copyins R spec i m o <-> after_copyins R (spec i m) o.
Proof.
  intros R spec i m o. unfold record_copyins, after_copyins, bind, pure.
  destruct o as [eff m' evs|]; split.
  - intros (core & m1 & evs1 & evs2 & Hc & Hp & ->). apply Ok_inj in Hp as (-> & -> & ->).
    exists core. rewrite app_nil_r. auto.
  - intros (core & Hc & ->). exists core, m', evs, []. rewrite app_nil_r. auto.
  - intros [H | (core & m1 & evs1 & _ & Hp)]; [exact H|]. exfalso. exact (Unmodeled_Ok _ _ _ Hp).
  - intros H. left. exact H.
Qed.

Lemma after_copyins_det : forall R body r m0 evs0,
  (forall o, body o <-> o = Ok (mkEffect r [] []) m0 evs0) ->
  forall o, after_copyins R body o <-> o = Ok (with_copyins R (mkEffect r [] [])) m0 evs0.
Proof.
  intros R body r m0 evs0 Hb o. unfold after_copyins. destruct o as [eff m' evs|]; split.
  - intros (core & Hc & ->). apply Hb in Hc. apply Ok_inj in Hc as (-> & -> & ->).
    cbn [eff_copyins]. rewrite app_nil_r. reflexivity.
  - intros H. apply Ok_inj in H as (-> & -> & ->). exists (mkEffect r [] []).
    split; [apply Hb; reflexivity|]. cbn [eff_copyins]. rewrite app_nil_r. reflexivity.
  - intros H. apply Hb in H. exfalso. exact (Unmodeled_Ok _ _ _ H).
  - intros H. exfalso. exact (Unmodeled_Ok _ _ _ H).
Qed.

Definition open_res (m : Model) (mk : word -> Model) (o : outcome SyscallEffect) : Prop :=
  (exists e, In e openat_errnos /\ o = Ok (mkEffect (errno_ret e) [] []) m [])
  \/ (fd_lookup (m_fds m) (alloc_fd (m_fds m)) = None
      /\ o = Ok (mkEffect (alloc_fd (m_fds m)) [] []) (mk (alloc_fd (m_fds m))) []).

Definition open_out (R : list (word * nat)) (m : Model) (mk : word -> Model)
    (o : outcome SyscallEffect) : Prop :=
  (exists e, In e openat_errnos
             /\ o = Ok (with_copyins R (mkEffect (errno_ret e) [] [])) m [])
  \/ (fd_lookup (m_fds m) (alloc_fd (m_fds m)) = None
      /\ o = Ok (with_copyins R (mkEffect (alloc_fd (m_fds m)) [] []))
                (mk (alloc_fd (m_fds m))) []).

Lemma open_result_outcome : forall m (mk : word -> Model -> Model) i o,
  open_result_spec m mk i m o <-> open_res m (fun fd => mk fd m) o.
Proof.
  intros m mk i o. unfold open_result_spec, open_res. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys.
    + left. eexists; split; [eassumption|reflexivity].
    + right. split; [assumption|reflexivity].
  - intros [(e & He & ->) | (Hfree & ->)].
    + left. eexists _, _, _, _. split; [exists e; split; [exact He|reflexivity]|]. split; reflexivity.
    + right. eexists _, _, _, _. split; [eexists; split; [split; [exact Hfree|reflexivity]|reflexivity]|].
      split; [|reflexivity]. eexists _, _, _, _. repeat split; reflexivity.
Qed.

Lemma after_copyins_open : forall R body m mk,
  (forall o, body o <-> open_res m mk o) ->
  forall o, after_copyins R body o <-> open_out R m mk o.
Proof.
  intros R body m mk Hb o. unfold after_copyins, open_out. destruct o as [eff m' evs|]; split.
  - intros (core & Hc & ->). apply Hb in Hc.
    destruct Hc as [(e & He & Hc) | (Hfree & Hc)]; apply Ok_inj in Hc as (-> & -> & ->);
      cbn [eff_copyins]; rewrite app_nil_r.
    + left. exists e. auto.
    + right. auto.
  - intros [(e & He & H) | (Hfree & H)]; apply Ok_inj in H as (-> & -> & ->).
    + exists (mkEffect (errno_ret e) [] []). split; [apply Hb; left; exists e; auto|].
      cbn [eff_copyins]. rewrite app_nil_r. reflexivity.
    + exists (mkEffect (alloc_fd (m_fds m)) [] []). split; [apply Hb; right; auto|].
      cbn [eff_copyins]. rewrite app_nil_r. reflexivity.
  - intros H. apply Hb in H. destruct H as [(e & _ & H) | (_ & H)]; exfalso; exact (Unmodeled_Ok _ _ _ H).
  - intros [(e & _ & H) | (_ & H)]; exfalso; exact (Unmodeled_Ok _ _ _ H).
Qed.

Lemma openat_spec_body : forall dirfd pathp flags i m o,
  modeled_open_flags flags = true ->
  openat_spec dirfd pathp flags i m o <->
  after_copyins (open_reads i pathp) (openat_body_spec i m dirfd pathp flags i m) o.
Proof.
  intros dirfd pathp flags i m o Hfl. unfold openat_spec.
  transitivity (record_copyins (open_reads i pathp) (openat_core_spec dirfd pathp flags) i m o).
  { unfold bind, input, open_reads. destruct o as [eff m' evs|]; split.
    - intros (i0 & m1 & evs1 & evs2 & Hi & Hk & ->). apply Ok_inj in Hi as (-> & -> & ->). exact Hk.
    - intros Hk. exists i, m, [], evs. split; [reflexivity|]. split; [exact Hk|reflexivity].
    - intros [H | (i0 & m1 & evs1 & Hi & Hk)]; [exfalso; exact (Unmodeled_Ok _ _ _ H)|].
      apply Ok_inj in Hi as (-> & -> & ->). exact Hk.
    - intros Hk. right. exists i, m, []. split; [reflexivity|exact Hk]. }
  rewrite record_copyins_iff.
  assert (Hcore : forall o', openat_core_spec dirfd pathp flags i m o' <->
                            openat_body_spec i m dirfd pathp flags i m o').
  { intros o'. unfold openat_core_spec. rewrite Hfl. cbn [negb].
    unfold bind, input, get_model. destruct o' as [eff m' evs|]; split.
    - intros (i0 & m1 & evs1 & evs2 & Hi & (m0 & m2 & evs3 & evs4 & Hm & Hb & ->) & ->).
      apply Ok_inj in Hi as (-> & -> & ->). apply Ok_inj in Hm as (-> & -> & ->). exact Hb.
    - intros Hb. exists i, m, [], evs. split; [reflexivity|]. split; [|reflexivity].
      exists m, m, [], evs. split; [reflexivity|]. split; [exact Hb|reflexivity].
    - intros [H | (i0 & m1 & evs1 & Hi & [H | (m0 & m2 & evs2 & Hm & Hb)])];
        [exfalso; exact (Unmodeled_Ok _ _ _ H)| exfalso; exact (Unmodeled_Ok _ _ _ H)|].
      apply Ok_inj in Hi as (-> & -> & ->). apply Ok_inj in Hm as (-> & -> & ->). exact Hb.
    - intros Hb. right. exists i, m, []. split; [reflexivity|]. right.
      exists m, m, []. split; [reflexivity|exact Hb]. }
  unfold after_copyins. destruct o as [eff m' evs|]; [|apply Hcore].
  split; intros (core & Hc & ->); exists core; (split; [apply Hcore; exact Hc|reflexivity]).
Qed.

Lemma err_ret_outcome : forall e i m o,
  err_ret e i m o <-> o = Ok (mkEffect (errno_ret e) [] []) m [].
Proof. intros. unfold err_ret, ret_only, pure. reflexivity. Qed.

Section Openat.
  Variables (dirfd pathp flags : word) (i : SyscallInput) (m : Model).
  Hypothesis Hfl : modeled_open_flags flags = true.

  Lemma openat_toolong_outcome : forall o,
    read_cstr (in_mem i) pathp = CstrTooLong ->
    openat_spec dirfd pathp flags i m o <->
    o = Ok (with_copyins (open_reads i pathp) (mkEffect (errno_ret ENAMETOOLONG) [] [])) m [].
  Proof.
    intros o Hp. rewrite (openat_spec_body _ _ _ _ _ _ Hfl). apply after_copyins_det.
    intros o'. unfold openat_body_spec. rewrite Hp. apply err_ret_outcome.
  Qed.

  Lemma openat_empty_outcome : forall o,
    read_cstr (in_mem i) pathp = CstrOk [] ->
    openat_spec dirfd pathp flags i m o <->
    o = Ok (with_copyins (open_reads i pathp) (mkEffect (errno_ret ENOENT) [] [])) m [].
  Proof.
    intros o Hp. rewrite (openat_spec_body _ _ _ _ _ _ Hfl). apply after_copyins_det.
    intros o'. unfold openat_body_spec. rewrite Hp. cbn [path_eqb]. apply err_ret_outcome.
  Qed.

  Hypothesis Hdir : dirfd = AT_FDCWD32.
  Hypothesis Hrd : Z.ldiff (bv_unsigned flags) open_ignored_flags = 0%Z.

  Lemma openat_body_resolved : forall p o,
    read_cstr (in_mem i) pathp = CstrOk p -> p <> [] -> path_has_slash p = false ->
    openat_body_spec i m dirfd pathp flags i m o <-> openat_read_spec p m i m o.
  Proof.
    intros p o Hp Hne Hsl. unfold openat_body_spec. rewrite Hp.
    replace (path_eqb p []) with false by (destruct p; [congruence|reflexivity]).
    rewrite Hdir, bv_eqb_refl. cbn [negb]. unfold openat_resolved_spec. rewrite Hsl, Hrd.
    reflexivity.
  Qed.

  Lemma openat_absent_outcome : forall p o,
    read_cstr (in_mem i) pathp = CstrOk p -> p <> [] -> path_has_slash p = false ->
    path_is_dirref p = false ->
    fs_lookup (m_fs m) p = None ->
    openat_spec dirfd pathp flags i m o <->
    o = Ok (with_copyins (open_reads i pathp) (mkEffect (errno_ret ENOENT) [] [])) m [].
  Proof.
    intros p o Hp Hne Hsl Hnd Hfs. rewrite (openat_spec_body _ _ _ _ _ _ Hfl). apply after_copyins_det.
    intros o'. rewrite (openat_body_resolved p o' Hp Hne Hsl). unfold openat_read_spec.
    rewrite Hnd, Hfs. apply err_ret_outcome.
  Qed.

  Lemma openat_dirref_outcome : forall p o,
    read_cstr (in_mem i) pathp = CstrOk p -> p <> [] -> path_has_slash p = false ->
    path_is_dirref p = true ->
    openat_spec dirfd pathp flags i m o <->
    open_out (open_reads i pathp) m (fun fd => with_fds (fd_insert (m_fds m) fd FdDir) m) o.
  Proof.
    intros p o Hp Hne Hsl Hd. rewrite (openat_spec_body _ _ _ _ _ _ Hfl). apply after_copyins_open.
    intros o'. rewrite (openat_body_resolved p o' Hp Hne Hsl).
    unfold openat_read_spec. rewrite Hd. apply open_result_outcome.
  Qed.

  Lemma dot_path_dirref : path_is_dirref dot_path = true.
  Proof. reflexivity. Qed.

  Lemma dot_path_no_slash : path_has_slash dot_path = false.
  Proof. reflexivity. Qed.

  Lemma openat_dot_outcome : forall o,
    read_cstr (in_mem i) pathp = CstrOk dot_path ->
    openat_spec dirfd pathp flags i m o <->
    open_out (open_reads i pathp) m (fun fd => with_fds (fd_insert (m_fds m) fd FdDir) m) o.
  Proof.
    intros o Hp. apply (openat_dirref_outcome dot_path o Hp ltac:(discriminate) dot_path_no_slash dot_path_dirref).
  Qed.

  Lemma openat_file_outcome : forall p d o,
    read_cstr (in_mem i) pathp = CstrOk p -> p <> [] -> path_has_slash p = false ->
    path_is_dirref p = false ->
    fs_lookup (m_fs m) p = Some d ->
    openat_spec dirfd pathp flags i m o <->
    open_out (open_reads i pathp) m
      (fun fd => with_fds (fd_insert (m_fds m) fd (FdFile p (Z_to_bv 64 0))) m) o.
  Proof.
    intros p d o Hp Hne Hsl Hnd Hfs. rewrite (openat_spec_body _ _ _ _ _ _ Hfl). apply after_copyins_open.
    intros o'. rewrite (openat_body_resolved p o' Hp Hne Hsl). unfold openat_read_spec.
    rewrite Hnd, Hfs. apply open_result_outcome.
  Qed.
End Openat.


Lemma cap_iovecs_aux_id : forall iovs left,
  (iovs_total iovs <= left)%Z -> cap_iovecs_aux iovs left = iovs.
Proof.
  induction iovs as [|[b n] r IH]; intros left H; [reflexivity|].
  cbn [cap_iovecs_aux]. cbn [iovs_total] in H. pose proof (iovs_total_nonneg r).
  rewrite Z.min_r by lia. rewrite Z_to_bv_bv_unsigned, IH by lia. reflexivity.
Qed.

Lemma cap_iovecs_id_rw : forall iovs,
  (iovs_total iovs <= MAX_RW_COUNT)%Z -> cap_iovecs iovs = iovs.
Proof.
  intros iovs H. unfold cap_iovecs. apply cap_iovecs_aux_id.
  unfold MAX_RW_COUNT in *. lia.
Qed.

Lemma gather_prefix_total0 : forall mp iovs,
  iovs_total iovs = 0%Z -> gather_prefix mp iovs = [].
Proof.
  intros mp iovs; induction iovs as [|[b n] r IH]; intros H; [reflexivity|].
  cbn [iovs_total] in H. pose proof (iovs_total_nonneg r). pose proof (word_unsigned_range n).
  assert (Hn : bv_unsigned n = 0%Z) by lia.
  cbn [gather_prefix]. rewrite readable_bytes_eq. unfold word_to_nat. rewrite Hn.
  cbn [Z.to_nat readable_bytes_aux length Z.of_nat Z.eqb app]. apply IH. lia.
Qed.

Lemma input_model_bind : forall (k : SyscallInput -> Model -> Sys SyscallEffect) i m o,
  (bind input (fun i0 => bind get_model (fun m0 => k i0 m0))) i m o <-> k i m i m o.
Proof.
  intros k i m o. unfold bind, input, get_model. destruct o as [eff m' evs|]; split.
  - intros (i0 & m1 & e1 & e2 & Hi & (m0 & m2 & e3 & e4 & Hm & Hk & ->) & ->).
    apply Ok_inj in Hi as (-> & -> & ->). apply Ok_inj in Hm as (-> & -> & ->). exact Hk.
  - intros Hk. exists i, m, [], evs. split; [reflexivity|]. split; [|reflexivity].
    exists m, m, [], evs. split; [reflexivity|]. split; [exact Hk|reflexivity].
  - intros [H | (i0 & m1 & e1 & Hi & [H | (m0 & m2 & e2 & Hm & Hk)])];
      [exfalso; exact (Unmodeled_Ok _ _ _ H) | exfalso; exact (Unmodeled_Ok _ _ _ H) |].
    apply Ok_inj in Hi as (-> & -> & ->). apply Ok_inj in Hm as (-> & -> & ->). exact Hk.
  - intros Hk. right. exists i, m, []. split; [reflexivity|]. right.
    exists m, m, []. split; [reflexivity| exact Hk].
Qed.

(* LPS's writev_spec reads the launch fact
   m_channel_reader before a nonempty channel transfer (Sys/Fs/ReadWrite.v l.2882: "else if negb (m_channel_reader m)
   then sigpipe_write"). The lemma characterizes the transfer, so it takes the reader as a premise; Run.valid_input
   pins in_channel_reader = true at launch (Run.v l.4606) and no node step writes it. *)

Lemma writev_chan_outcome : forall fd iov iovcnt i m o ch iovs bs,
  fd_lookup (m_fds m) fd = Some (FdChannel ch) ->
  w_is0 ch = false ->
  m_channel_reader m = true ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  (iovs_total iovs <= MAX_RW_COUNT)%Z ->
  gather_iovecs (in_mem i) iovs = Some bs ->
  (1 <= Z.of_nat (length bs))%Z ->
  let CA := import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt) in
  writev_spec fd iov iovcnt i m o <->
  exists k, (1 <= k <= length bs)%nat /\
    o = Ok (mkEffectU (Z_to_bv 64 (Z.of_nat k)) [] [] [] [] (CA ++ iov_prefix_accesses iovs k))
           m (map (WriteEv ch) (firstn k bs)).
Proof.
  intros fd iov iovcnt i m o ch iovs bs Hfd Hch Hrdr Himp Htot Hg Hbs1.
  cbv zeta.
  pose proof (gather_iovecs_length _ _ _ Hg) as Hlen.
  pose proof (cap_iovecs_id_rw _ Htot) as Hcap.
  assert (Herrk : forall k, (k <= length bs)%nat ->
            addr_is_error_b (len_word (firstn k bs)) = false).
  { intros k Hk. unfold addr_is_error_b, two_pow_64. apply Z.ltb_ge.
    rewrite len_word_unsigned by (rewrite firstn_length_le by lia; unfold two_pow_64;
                                   unfold MAX_RW_COUNT in Htot; lia).
    rewrite firstn_length_le by lia. unfold MAX_RW_COUNT in Htot. lia. }
  unfold writev_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  rewrite Hfd, Hch, Hrdr. cbn [negb].
  transitivity
    (record_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt))
       (ds <- choose (fun ds : list byte =>
                       (1 <= Z.of_nat (length ds))%Z
                       /\ (Z.of_nat (length ds) < two_pow_64)%Z
                       /\ addr_is_error_b (len_word ds) = false
                       /\ ds = firstn (length ds) bs) ;;
        emit (map (WriteEv ch) ds) ;;
        record_copyins (iov_prefix_accesses (cap_iovecs iovs) (length ds))
          (ret_only (len_word ds)))%sys i m o).
  { rewrite Himp. unfold writev_gathered.
    rewrite Hcap, (gather_prefix_full _ _ _ Hg). cbv zeta.
    rewrite <- Hlen.
    replace (Z.of_nat (length bs) =? 0)%Z with false by (symmetry; apply Z.eqb_neq; lia).
    replace (length bs =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (addr_is_error_b (len_word bs)) with false
      by (symmetry; rewrite <- (firstn_all bs); rewrite (Herrk (length bs)) by lia; reflexivity).
    reflexivity. }
  rewrite Hcap. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys.
    match goal with Hds : ?ds = firstn (length ?ds) bs |- _ =>
      exists (length ds); rewrite <- Hds;
      assert (Hk : (length ds <= length bs)%nat)
        by (rewrite Hds; rewrite length_firstn; apply Nat.le_min_r)
    end.
    split; [lia|]. rewrite !app_nil_r. unfold len_word. reflexivity.
  - intros (k & Hk & ->).
    assert (Hlk : length (firstn k bs) = k) by (apply firstn_length_le; lia).
    eexists _, _, _, _. split.
    + eexists _, _, _, _. split.
      * exists (firstn k bs). split; [|reflexivity].
        rewrite Hlk. split; [lia|]. split; [unfold two_pow_64, MAX_RW_COUNT in *; lia|].
        split; [apply Herrk; lia|reflexivity].
      * split; [|reflexivity]. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
        eexists _, _, _, _. split; [reflexivity|]. split; reflexivity.
    + rewrite Hlk, !app_nil_r. unfold len_word. rewrite Hlk. split; reflexivity.
Qed.

Lemma writev_chan_zero_outcome : forall fd iov iovcnt i m o ch iovs,
  fd_lookup (m_fds m) fd = Some (FdChannel ch) ->
  w_is0 ch = false ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  iovs_total iovs = 0%Z ->
  writev_spec fd iov iovcnt i m o <->
  o = Ok (with_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt))
                       (mkEffect (Z_to_bv 64 0) [] [])) m [].
Proof.
  intros fd iov iovcnt i m o ch iovs Hfd Hch Himp Htot.
  assert (Htot' : (iovs_total iovs <= MAX_RW_COUNT)%Z) by (rewrite Htot; unfold MAX_RW_COUNT; lia).
  pose proof (cap_iovecs_id_rw _ Htot') as Hcap.
  unfold writev_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  rewrite Hfd, Hch, Himp. cbv zeta.
  rewrite Hcap, Htot. cbn [Z.eqb].
  rewrite record_copyins_iff. apply after_copyins_det. intros o'. unfold ret_only, pure. reflexivity.
Qed.
