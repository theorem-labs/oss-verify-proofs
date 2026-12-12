(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/CatSim.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit OmniEquivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run OmniRun.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Fs.ReadWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require Import SimInv ExitSim.

Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_CatSim () := KReplay.lz_vm "#$;tI47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!seN>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K!u?+7Numbers7BinNums1N02!sD=8positive!sKI3!uHK5State5Model00!w,<3nat00C89OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit6CatSim6fdchan!t825Logic3and!tS4!sA%2eq!tm>6option!x7M!um%7FdEntry00C!s^P9fd_lookup!s^Q5m_fdsK!u<C1K!u<Y1!|4=bool00C5!s~I3Sys7Syscall5w_is0K!t$A2!u~Q@m_channel_reader!t,B1!u/W4fd32I!|}=Z00C!}f@;bv_unsigned!}m>Z!utM!#3E16ms_gp!us=!}'$1!t'Z=ms!v{$_bytes!t2A!x,R:access_okb!~pg;buf_modeled!~Z3Peano2le00C!|D<lengthI6!u9I6Checks!y@$Prelude<check_result00C7!spT2Fs9ReadWrite;!su%write!vwK3Run9sys_input!wUQ<with_copyin!xW=!#;o$2!#3%<prod0!~G>!sF$1!t-B!#4iQ=!}b&Effec!{RN6BvBase8len_word!y3,5Lists7ListDef6firstn!#8dQMemCopy00K!yjk1!to;3map!#=AQevent00K!s\W2!|T2!#<J$8eq_ind_r!#3qY<!#3q-!zzQ>!#4Q+_map!#3UfH!sy1!th[6in_mem!t`g@!sq%_!~>,!yn]E!uT2!#5S$C56Stdlib6ZArith6BinInt1Z6of_na!t?_Cword!#;N'_range!t=<2le!#;p?1!s`>!#5LQ:two_pow_64C4!s{&9micromega;ZifyClasses7rew_iff!sMB5mkrel!to34Znat5Nat2Z6inj_!uW/!#Eu11!sb>9is_nonneg!#@YOU!#<X$<rw!xa+xI!u=5:ZM!uH,!tI$!zh$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#9C-!yB63!t6K2!u\N1!sR66VarMap1t!tA8!sD,2!sD@1I!sD?!wP75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#=|<uni!t\?4kind!vD8!t|34K!t|L1!xw>5PExpr!z<F3Op2!#?e>!uO$1!#MrC!t7J3!w#<8B!uM&C!z4@CZ!sT$Checker_sound!sXA=!sX0C!yd<4find!#3LVArw!#7e$_in!#7n%!vl<negb!t2W@!#I>%_!t:'!#9p]>!#Ay&t_only!#TQQerrno_re!#9MQ5EBADF!#D#k3!uvW!vj&D!sp%!#N''_zero!#Qi@7Z_to_bv!#@yQEFAULT!#LfbC!t~%sigpipe!#Ln%!#;Y&5Arith8PeanoNat3Nat3eq!yzX<!t$$_sourceI!#K6^!#Pc<4andb!#@;;3leb!{?^A!xA&!|/$s_!u}$!t8:6to_nat!zNl2!xScH!#R;,_fault_extend!z1K2Fs9fs!#^}W4m_fs!w>K!u04!#4I'file_ga!tKR8with_fds!#46Qfd_insert!#`cY3!~PA6bv_add!tcQ7!uB%s!wzN6fs_s!#6KL2Fs:!w-$!~d%!z}]F!#8S0!#X5&!xt\>rw_pos_einvalb!#6#RINVAL!x8Z4!u']append_ne!u3$!tNZ5!#TIQsock_send_dea!yxR=pipe_end_liv!#T$Q7PipeBuf!s\Q;!t@$!#3]V7m_pipe!~7R?!#;'+_room!sdK!#]Q%;word_!#8+$!tGWneeds_pa!#B@_<!#A['_in!z\\!#<~%!sr$!vcR:with!wDW!x\%!#6W$!s`W!|_%!{wRrw_count_clamp!#<8bB!#Ae%tream!#gTP!u@&se_nonblock!#CBieventfd!t\W:anon_agre!s_R5af_wr!sZQ9af!x1X6af_off!vLc!#:3%!uh$!#A@,!s}c>!sw$place_fds!#uKV9w_is0!#8s$!#SzB1!$#/F1!#S6H!#9RRreadable!#]m$!#hd73not!#J]>7eqb_neq!#`eA;!#a4%_rev!sQB9not_morph!t_87iff_sym!#`u=7inj_iff!#Y6E7!$$u75Fals!#uD43Nat3min!#KX<min!#lJ8!uq%fl!#d+Dapp!sKB6!sK$2!#O;?!tt6!v?3!u??8min_spec!$+48or!#_1G6!sJF5!sJF!#[M+!#qm$4List=!#k:$_!#sb$!#On^!#tm&!#j}'!|T;5Riscv!s^'6bv!#PC@leb_l!#T&?8eqb!y,%!u5];!tU%!sm%!xa=2i!#7KQ:eff!#6U$!#N&Reff_zer!#?lSeff_unmap!s_Wcopi!txS7e!}L$!#qN_!#6A0_full!#YDVB!#YD-_of_rw".
Open Scope bv_scope.

(* ========================================================================= *)
(* Small word facts.                                                          *)
(* ========================================================================= *)

(** [w_is0_pos] lives in [LinuxProcessSem.Specs], next to [w_is0] itself. *)

(* ========================================================================= *)
(* Memory-read bridge: [read_bytes_map] over [ms_read_byte] is [ms_read_bytes].*)
(* ========================================================================= *)

Lemma read_aux_read_byte : forall ms k a,
  read_bytes_aux (ms_read_byte ms) a k = ms_read_bytes_aux ms a k.
Proof.
  intros ms. induction k as [|k IH]; intro a; [reflexivity|].
  cbn [read_bytes_aux ms_read_bytes_aux].
  destruct (ms_read_byte ms a) as [b|]; [rewrite IH|]; reflexivity.
Qed.

Lemma read_bytes_map_read_byte : forall ms a len,
  read_bytes_map (ms_read_byte ms) a len = ms_read_bytes ms a len.
Proof. intros. rewrite read_bytes_map_eq. unfold ms_read_bytes.
  apply read_aux_read_byte. Qed.

(* ========================================================================= *)
(* [apply_effect] of a no-write effect just sets a0.                          *)
(* ========================================================================= *)

Lemma apply_effect_no_write : forall ms r,
  apply_effect ms (mkEffect r [] []) = set_gpr0 ms r.
Proof.
  intros ms r. unfold apply_effect, set_gpr0.
  cbn [eff_ret eff_writes eff_zeros apply_zeros apply_writes].
  reflexivity.
Qed.

Lemma apply_effect_copyins_no_write : forall ms r copyins,
  apply_effect ms (with_copyins copyins (mkEffect r [] [])) = set_gpr0 ms r.
Proof.
  intros ms r copyins. unfold with_copyins, apply_effect, set_gpr0.
  cbn [eff_ret eff_writes eff_zeros eff_unmaps eff_copies
       apply_unmaps apply_zeros apply_copies apply_writes].
  reflexivity.
Qed.

(* ========================================================================= *)
(* Argument decoding for a write syscall input.                               *)
(* ========================================================================= *)

Lemma in_sysno_sys_input64 : forall segs ms x8,
  in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.
Lemma in_arg0_sys_input64 : forall segs ms x8,
  in_arg (sys_input segs ms x8) 0 = ms_gpr ms 0.
Proof. reflexivity. Qed.
Lemma in_arg1_sys_input64 : forall segs ms x8,
  in_arg (sys_input segs ms x8) 1 = ms_gpr ms 1.
Proof. reflexivity. Qed.
Lemma in_arg2_sys_input64 : forall segs ms x8,
  in_arg (sys_input segs ms x8) 2 = ms_gpr ms 2.
Proof. reflexivity. Qed.
Lemma in_mem_sys_input : forall segs ms x8,
  in_mem (sys_input segs ms x8) = ms_read_byte ms.
Proof. reflexivity. Qed.

(** Which arm answers this number, on the SPEC side.  [syscall_spec] is
    [dispatch spec_table], so fixing the number settles the table lookup by
    conversion and the dispatcher disappears -- the same one-line argument
    [Checks.Sys.DispatchCompute] makes for [check_syscall], made here instead
    so that this file needs only the write checker rather than the module
    that re-exports every arm's. *)
Lemma syscall_spec_write : forall segs ms x8 model o,
  bv_unsigned x8 = 64%Z ->
  (syscall_spec (sys_input segs ms x8) model o
   <-> write_spec (fd32 (ms_gpr ms 0)) (ms_gpr ms 1) (ms_gpr ms 2)
         (sys_input segs ms x8) model o).
Proof.
  intros segs ms x8 model o Hno.
  unfold syscall_spec, dispatch.
  change (in_sysno (sys_input segs ms x8)) with x8.
  rewrite Hno. reflexivity.
Qed.
(* ========================================================================= *)
(* fd 1 resolves to channel 1, and the far end has a reader.                 *)
(* ========================================================================= *)

(** THE READER CONJUNCT IS THE KERNEL'S, NOT A SHORTCUT.
    [ReadWrite.write_spec]'s channel arm reads [State.m_channel_reader]:
    with the reader gone a nonzero write answers -EPIPE and raises
    SIGPIPE ([ReadWrite.raise_sigpipe]), which KILLS the process at the
    default disposition.  So the delivery facts below hold only with a
    reader, and that is why it is a conjunct here -- not because the
    model assumes one.  The reader-gone launch is covered separately:
    by [wexit_ready] for a run that never writes, and by
    [to_wexit_kill_exec] for one whose first write dies. *)
Definition fd1chan (model : Model) : Prop :=
  fd_lookup (m_fds model) (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1))
  /\ m_channel_reader model = true.

(** One buffer is inside the transfer size the model judges, and a whole
    run's worth of them is.  [ReadWrite.write_spec] is [unmodeled] above
    [Uaccess.rw_bytes_max] (see the bound's own comment for why), so a
    write-then-exit derivation only tells us anything about a run whose
    writes all fit.  Carrying the obligation HERE, on the buffers the run
    emits, rather than as a premise of the write NODE, keeps it a single
    fact each binary proves once about its own output — the symbolic
    execution that builds the derivation is unaffected. *)
Definition buf_modeled (b : list byte) : Prop :=
  (Z.of_nat (length b) <= rw_bytes_max)%Z.

Definition bufs_modeled (bufs : list (list byte)) : Prop :=
  Forall buf_modeled bufs.

(** A binary that emits ONE buffer is the common case, so it gets the
    wrapper rather than each example unfolding [Forall] for itself. *)
Lemma bufs_modeled_single : forall b, buf_modeled b -> bufs_modeled [b].
Proof. intros b H. apply Forall_cons; [exact H | apply Forall_nil]. Qed.

(** A retry loop reissues the write on the UNDELIVERED tail, so the
    obligation has to survive [skipn]: a shorter buffer is still one the
    model can judge.  The empty tail — what the loop ends on — is the
    degenerate case. *)
Lemma buf_modeled_nil : buf_modeled [].
Proof. unfold buf_modeled. cbn. unfold rw_bytes_max. lia. Qed.

Lemma buf_modeled_skipn : forall n (b : list byte),
  buf_modeled b -> buf_modeled (skipn n b).
Proof.
  intros n b H. unfold buf_modeled in *. rewrite length_skipn. lia.
Qed.

(* ========================================================================= *)
(* The channel-write spec facts, derived through the verified checker.  A     *)
(* channel write is not a singleton outcome: for every n with                 *)
(* 1 <= n <= length buf, delivering [firstn n buf] (with return the delivered *)
(* length) is admissible, and EVERY admissible outcome is of that form.       *)
(* ========================================================================= *)

(** [fd1chan]'s reader conjunct is what this lemma and [write1_ok_inv]
    stand on: the reader-gone resolution of the same write KILLS the
    process (SIGPIPE at the default disposition), so no delivery is
    admissible there.  It is not a modelling shortcut, and it is not the
    model assuming a reader. *)
Lemma write1_check_n : forall segs ms x8 model buf n,
  fd1chan model ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  (* THE RANGE [vfs_write]'s [access_ok] ACCEPTS.  The channel arm asks it
     on the named count before it reads the source, so a delivery is
     admissible only there: without this premise the lemma was true of a
     walk that wrapped at 2^64 and is false of one that does not, exactly
     where the buffer leaves the user address space ([buf + count] past
     [State.TASK_SIZE]; [Uaccess.access_okb_intro] gives it from that
     inequality).  A repair of a statement that had become false, not a
     weakening *)
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= n)%nat -> (n <= length buf)%nat ->
  check_write (sys_input segs ms x8)
    (fd32 (ms_gpr ms 0)) (ms_gpr ms 1) (ms_gpr ms 2)
    (with_copyins [(ms_gpr ms 1, n)]
      (mkEffect (len_word (firstn n buf)) [] [])) model
    = CheckOk model (map (WriteEv (Z_to_bv 64 1)) (firstn n buf)).
Proof.
  intros segs ms x8 model buf n Hfd Hno Hg Hr Hok Hcnt Hn1 Hn2.
  unfold fd1chan in Hfd. destruct Hfd as [Hfd Hrdr].
  assert (Hrb : read_bytes_map (in_mem (sys_input segs ms x8))
                  (ms_gpr ms 1) (ms_gpr ms 2) = Some buf).
  { rewrite in_mem_sys_input, read_bytes_map_read_byte. exact Hr. }
  pose proof (read_bytes_map_length _ _ _ _ Hrb) as Hlen.
  pose proof (word_unsigned_range (ms_gpr ms 2)) as Hcr.
  assert (Hcw : (bv_unsigned (ms_gpr ms 2) <= rw_bytes_max)%Z)
    by (unfold buf_modeled in Hcnt; lia).
  assert (Hmc : negb (modeled_rw_range (ms_gpr ms 1) (ms_gpr ms 2)) = false)
    by (apply rw_range_in_range; exact Hcw).
  unfold check_write.
  rewrite Hg; norm_fd32; rewrite Hfd.
  change (w_is0 (Z_to_bv 64 1)) with false. cbv beta iota.
  rewrite Hmc. cbv beta iota.
  assert (Hc : w_is0 (ms_gpr ms 2) = false) by (apply w_is0_pos; lia).
  rewrite Hc. cbv beta iota. cbv zeta.
  rewrite Hok. cbn [negb]. cbv beta iota.
  rewrite Hrdr. change (negb true) with false. cbv beta iota.
  rewrite (write_source_of_rw _ _ _ Hcw), (readable_bytes_full _ _ _ _ Hrb).
  assert (Hg0 : Nat.eqb (length buf) 0 = false) by (apply Nat.eqb_neq; lia).
  rewrite Hg0. cbv beta iota. unfold with_copyins; cbn.
  assert (Hlenf : Z.of_nat (length (firstn n buf)) = Z.of_nat n)
    by (rewrite length_firstn; lia).
  assert (Hru : bv_unsigned (len_word (firstn n buf)) = Z.of_nat n).
  { rewrite (len_word_unsigned (firstn n buf));
      [exact Hlenf | rewrite Hlenf; lia]. }
  rewrite ?Hru.
  assert (Hg1 : (1 <=? Z.of_nat n)%Z = true) by (apply Z.leb_le; lia).
  assert (Hg2 : (Z.of_nat n <=? Z.of_nat (length buf))%Z = true)
    by (apply Z.leb_le; lia).
  rewrite ?Hg1, ?Hg2. cbn [andb].
  rewrite ?Nat2Z.id, bv_eqb_refl, Nat.eqb_refl. reflexivity.
Qed.

(** For every 1 <= n <= length buf, the n-byte delivery is admissible. *)
Lemma write1_ok_n : forall segs ms x8 model buf n,
  fd1chan model ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  (* see [write1_check_n] *)
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= n)%nat -> (n <= length buf)%nat ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (with_copyins [(ms_gpr ms 1, n)]
          (mkEffect (len_word (firstn n buf)) [] [])) model
        (map (WriteEv (Z_to_bv 64 1)) (firstn n buf))).
Proof.
  intros segs ms x8 model buf n Hfd Hno Hg Hr Hok Hcnt Hn1 Hn2.
  apply (proj2 (syscall_spec_write _ _ _ _ _ Hno)).
  apply check_write_sound_ok. apply write1_check_n; assumption.
Qed.

(** Every admissible write-to-fd-1 outcome delivers SOME nonempty prefix,
    given the reader [fd1chan] carries and on a range [vfs_write]'s
    [access_ok] accepts.  The reader-gone resolution KILLS the process
    instead (see [write1_check_n]), which is why the reader hypothesis is
    there and not a modelling shortcut; on a refused range the -EFAULT is
    admissible and delivers nothing, so [write1_check_n]'s range premise
    is this lemma's too, for the same reason. *)
Lemma write1_ok_inv : forall segs ms x8 model eff model' evs buf,
  fd1chan model ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  (1 <= length buf)%nat ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  exists n, (1 <= n)%nat /\ (n <= length buf)%nat /\
    eff = with_copyins [(ms_gpr ms 1, n)]
            (mkEffect (len_word (firstn n buf)) [] []) /\ model' = model /\
    evs = map (WriteEv (Z_to_bv 64 1)) (firstn n buf).
Proof.
  intros segs ms x8 model eff model' evs buf Hfd Hno Hg Hr Hok Hnb Hspec.
  unfold fd1chan in Hfd. destruct Hfd as [Hfd Hrdr].
  assert (Hrb : read_bytes_map (in_mem (sys_input segs ms x8))
                  (ms_gpr ms 1) (ms_gpr ms 2) = Some buf).
  { rewrite in_mem_sys_input, read_bytes_map_read_byte. exact Hr. }
  pose proof (read_bytes_map_length _ _ _ _ Hrb) as Hlen.
  apply (proj1 (syscall_spec_write _ _ _ _ _ Hno)) in Hspec.
  apply check_write_complete_ok in Hspec.
  unfold check_write in Hspec.
  rewrite Hg in Hspec; norm_fd32; rewrite Hfd in Hspec.
  change (w_is0 (Z_to_bv 64 1)) with false in Hspec. cbv beta iota in Hspec.
  (* being handed [Ok] already rules the transfer-size guard out: had it
     fired, the checker would have answered [CheckUnmodeled] *)
  destruct (negb (modeled_rw_range (ms_gpr ms 1) (ms_gpr ms 2)));
    cbv beta iota in Hspec; [discriminate|].
  assert (Hc : w_is0 (ms_gpr ms 2) = false) by (apply w_is0_pos; lia).
  rewrite Hc in Hspec. cbv beta iota zeta in Hspec.
  rewrite Hok in Hspec. cbn [negb] in Hspec. cbv beta iota in Hspec.
  rewrite Hrdr in Hspec. change (negb true) with false in Hspec.
  cbv beta iota in Hspec.
  (* the source the transfer sees is the CLAMPED prefix of the range the
     call named -- [buf] itself for every count under [MAX_RW_COUNT], and
     a prefix of it above, which the gate above admits at an in-range
     buffer *)
  rewrite (write_source_prefix _ _ _ _ Hrb) in Hspec.
  pose proof (rw_count_clamp_range (ms_gpr ms 2)) as Hcl.
  set (c := Z.to_nat (rw_count_clamp (ms_gpr ms 2))) in *.
  assert (Hcpos : (1 <= c)%nat)
    by (unfold c, rw_count_clamp, MAX_RW_COUNT in *; lia).
  assert (Hfl : length (firstn c buf) = Nat.min c (length buf))
    by apply length_firstn.
  assert (Hg0 : Nat.eqb (length (firstn c buf)) 0 = false)
    by (rewrite Hfl; apply Nat.eqb_neq; lia).
  rewrite Hg0 in Hspec. cbv beta iota in Hspec.
  destruct eff as [ret ws zs us cs copyins]; destruct ws as [|? ?];
    destruct zs as [|? ?]; destruct us as [|? ?];
      destruct cs as [|? ?]; try discriminate.
  destruct ((1 <=? bv_unsigned ret)%Z
            && (bv_unsigned ret <=? Z.of_nat (length (firstn c buf)))%Z) eqn:Hgr;
    [|discriminate].
  destruct (access_ranges_eqb copyins [(ms_gpr ms 1, Z.to_nat (bv_unsigned ret))])
    eqn:Hreads; [|discriminate].
  inversion Hspec; clear Hspec; subst.
  apply andb_true_iff in Hgr as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2.
  rewrite Hfl in H2.
  apply access_ranges_eqb_eq in Hreads. subst copyins.
  exists (Z.to_nat (bv_unsigned ret)).
  assert (Hff : firstn (Z.to_nat (bv_unsigned ret)) (firstn c buf)
                = firstn (Z.to_nat (bv_unsigned ret)) buf)
    by (rewrite firstn_firstn; f_equal; lia).
  rewrite Hff.
  assert (Hlw : len_word (firstn (Z.to_nat (bv_unsigned ret)) buf) = ret)
    by (apply len_word_firstn_ret; lia).
  rewrite Hlw. repeat split; try reflexivity; lia.
Qed.

(** Write to fd 1 with a readable buffer never takes the error transition:
    on this checker branch the answer is CheckOk or CheckReject only.  It
    needs no range premise: a range [access_ok] refuses is -EFAULT, which
    is an answer and not a decline. *)
Lemma write1_no_unmodeled : forall segs ms x8 model buf,
  fd1chan model ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  buf_modeled buf ->
  (* a zero [count] is genuinely unmodeled when the range verdict is
     unclear (see [access_ok_zero] in the write spec), so the nonempty
     buffer is load-bearing here, not just convenient *)
  (1 <= length buf)%nat ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof.
  intros segs ms x8 model buf Hfd Hno Hg Hr Hcnt Hnb Hspec.
  unfold fd1chan in Hfd. destruct Hfd as [Hfd Hrdr].
  assert (Hrb : read_bytes_map (in_mem (sys_input segs ms x8))
                  (ms_gpr ms 1) (ms_gpr ms 2) = Some buf).
  { rewrite in_mem_sys_input, read_bytes_map_read_byte. exact Hr. }
  pose proof (read_bytes_map_length _ _ _ _ Hrb) as Hlen.
  assert (Hcw : (bv_unsigned (ms_gpr ms 2) <= rw_bytes_max)%Z)
    by (unfold buf_modeled in Hcnt; lia).
  assert (Hmc : negb (modeled_rw_range (ms_gpr ms 1) (ms_gpr ms 2)) = false)
    by (apply rw_range_in_range; exact Hcw).
  apply (proj1 (syscall_spec_write _ _ _ _ _ Hno)) in Hspec.
  apply (check_write_complete_unmodeled _ _ _ _ _ (mkEffect (Z_to_bv 64 0) [] []))
    in Hspec.
  unfold check_write in Hspec.
  rewrite Hg in Hspec; norm_fd32; rewrite Hfd in Hspec.
  change (w_is0 (Z_to_bv 64 1)) with false in Hspec. cbv beta iota in Hspec.
  rewrite Hmc in Hspec. cbv beta iota in Hspec.
  destruct (w_is0 (ms_gpr ms 2)) eqn:Hc; try rewrite Hc in Hspec.
  { exfalso.
    assert (Hc0 : w_is0 (ms_gpr ms 2) = false) by (apply w_is0_pos; lia).
    congruence. }
  (* [vfs_write]'s [access_ok]: a refused range is -EFAULT, an answer *)
  destruct (negb (access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)))).
  { now apply check_ret_only_no_unmodeled in Hspec. }
  rewrite Hrdr in Hspec. change (negb true) with false in Hspec.
  cbv beta iota in Hspec.
  rewrite (write_source_of_rw _ _ _ Hcw), (readable_bytes_full _ _ _ _ Hrb)
    in Hspec.
  destruct (length buf =? 0)%nat eqn:Hz; try rewrite Hz in Hspec.
  { now apply check_ret_only_no_unmodeled in Hspec. }
  discriminate Hspec.
Qed.

(* ========================================================================= *)
(* The reader-gone write.  With no reader on the far end of fd 1, SIGPIPE at *)
(* its default disposition and signal 13 open in the mask, a nonzero write  *)
(* past [access_ok] KILLS the process: [ReadWrite.raise_sigpipe] is         *)
(* [State.with_killed] there, the effect is -EPIPE with an empty ledger,    *)
(* and [Run.sstep_killed] discards it.                                      *)
(* ========================================================================= *)

(** fd 1 is channel 1, its far end has NO reader, SIGPIPE's disposition
    is SIG_DFL, the launch declares the SIGPIPE death
    ([State.m_sigpipe_terminal]) and the mask leaves the signal open.
    The last three conjuncts are what make the write a death: under
    SIG_IGN [ReadWrite.raise_sigpipe] discards the signal, with the
    death undeclared [ReadWrite.sigpipe_write] declines the write, and
    with signal 13 blocked it records it as pending; in none of those
    does a [to_wexit] derivation's continuation apply. *)
Definition fd1_dead (model : Model) : Prop :=
  fd_lookup (m_fds model) (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1))
  /\ m_channel_reader model = false
  /\ m_sigpipe_default model = true
  /\ m_sigpipe_terminal model = true
  /\ sigpipe_blocked (m_sigmask model) = false.

(** The checker's answer, whatever the claimed effect: -EPIPE over the
    killed model.  [access_ok] is a premise because the arm tests the
    NAMED range before it raises the signal ([vfs_write]'s order), and
    a nonzero count because a zero-length write returns 0 before the
    readers test ([anon_pipe_write]) and raises nothing. *)
Lemma write1_dead_check : forall segs ms x8 model eff,
  fd1_dead model ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  w_is0 (ms_gpr ms 2) = false ->
  check_write (sys_input segs ms x8)
    (fd32 (ms_gpr ms 0)) (ms_gpr ms 1) (ms_gpr ms 2) eff model
  = check_ret_only eff (errno_ret EPIPE)
      (with_killed (Z_to_bv 64 SIGPIPE) model) [].
Proof.
  intros segs ms x8 model eff (Hfd & Hrdr & Hdef & Hterm & Hmask) Hg Hok Hc.
  unfold check_write.
  rewrite Hg; norm_fd32; rewrite Hfd.
  change (w_is0 (Z_to_bv 64 1)) with false. cbv beta iota.
  rewrite (rw_range_of_access_ok _ _ Hok). cbv beta iota.
  rewrite Hc. cbv beta iota.
  rewrite Hrdr. change (negb false) with true. cbv beta iota.
  rewrite Hok. change (negb true) with false. cbv beta iota.
  unfold check_sigpipe_write, sigpipe_declines, raise_sigpipe.
  rewrite Hdef, Hterm, Hmask. reflexivity.
Qed.

Lemma write1_dead_ok : forall segs ms x8 model,
  fd1_dead model ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  w_is0 (ms_gpr ms 2) = false ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffect (errno_ret EPIPE) [] [])
        (with_killed (Z_to_bv 64 SIGPIPE) model) []).
Proof.
  intros segs ms x8 model Hd Hno Hg Hok Hc.
  apply (proj2 (syscall_spec_write _ _ _ _ _ Hno)).
  apply check_write_sound_ok.
  rewrite (write1_dead_check segs ms x8 model _ Hd Hg Hok Hc).
  apply check_ret_only_ok_iff. split; [reflexivity | split; reflexivity].
Qed.

(** ... and it is the only outcome. *)
Lemma write1_dead_ok_inv : forall segs ms x8 model eff model' evs,
  fd1_dead model ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  w_is0 (ms_gpr ms 2) = false ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  eff = mkEffect (errno_ret EPIPE) [] []
  /\ model' = with_killed (Z_to_bv 64 SIGPIPE) model /\ evs = [].
Proof.
  intros segs ms x8 model eff model' evs Hd Hno Hg Hok Hc Hspec.
  apply (proj1 (syscall_spec_write _ _ _ _ _ Hno)) in Hspec.
  apply check_write_complete_ok in Hspec.
  rewrite (write1_dead_check segs ms x8 model eff Hd Hg Hok Hc) in Hspec.
  apply check_ret_only_ok_iff in Hspec. exact Hspec.
Qed.

Lemma write1_dead_no_unmodeled : forall segs ms x8 model,
  fd1_dead model ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  w_is0 (ms_gpr ms 2) = false ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof.
  intros segs ms x8 model Hd Hno Hg Hok Hc Hspec.
  apply (proj1 (syscall_spec_write _ _ _ _ _ Hno)) in Hspec.
  apply (check_write_complete_unmodeled _ _ _ _ _ (mkEffect (Z_to_bv 64 0) [] []))
    in Hspec.
  rewrite (write1_dead_check segs ms x8 model _ Hd Hg Hok Hc) in Hspec.
  exact (check_ret_only_no_unmodeled _ _ _ _ Hspec).
Qed.

(* ========================================================================= *)
(* Prefix helpers.                                                            *)
(* ========================================================================= *)

Lemma is_prefix_app_mono {A} : forall (l a b : list A),
  is_prefix a b -> is_prefix (l ++ a) (l ++ b).
Proof.
  induction l as [|x l IH]; intros a b H; cbn; [exact H | split; [reflexivity | apply IH; exact H]].
Qed.

(* ========================================================================= *)
(* Delivery choices.  A run's complete write trace is one [WriteEv ch] per    *)
(* delivered byte, where the environment picks, for EACH buffer, a nonempty   *)
(* prefix.  [wevents_ch] is the full-delivery instance.                       *)
(* ========================================================================= *)

Fixpoint wevents_ch (ch : word) (bufs : list (list byte)) : list event :=
  match bufs with
  | [] => []
  | buf :: rest => map (WriteEv ch) buf ++ wevents_ch ch rest
  end.

Inductive wpick (ch : word) : list (list byte) -> list event -> Prop :=
| wp_nil : wpick ch [] []
| wp_cons : forall buf bufs n tr,
    (1 <= n)%nat -> (n <= length buf)%nat ->
    wpick ch bufs tr ->
    wpick ch (buf :: bufs) (map (WriteEv ch) (firstn n buf) ++ tr).

(** Full delivery is one of the choices (for nonempty buffers). *)
Lemma wpick_wevents : forall ch bufs,
  Forall (fun b => (1 <= length b)%nat) bufs ->
  wpick ch bufs (wevents_ch ch bufs).
Proof.
  intros ch bufs H; induction H as [|b bs Hb Hbs IH].
  - apply wp_nil.
  - cbn [wevents_ch].
    pose proof (wp_cons ch b bs (length b) _ Hb (Nat.le_refl _) IH) as Hc.
    rewrite firstn_all in Hc. exact Hc.
Qed.

Section WithSegs.
Variable segs : list Segment.

(* ========================================================================= *)
(* to_wexit: the machine-deterministic straight line of writes then exit.     *)
(* The write node is RET-OBLIVIOUS: the environment may deliver any nonempty  *)
(* prefix, so the continuation must handle every delivered length n.          *)
(* ========================================================================= *)

Inductive to_wexit : machine_state -> list (list byte) -> word -> Prop :=
| tw_exit : forall ms x8,
    ms_svc_pending ms = Some x8 ->
    is_exit_no x8 ->
    to_wexit ms [] (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
| tw_write : forall ms x8 buf bufs code,
    ms_svc_pending ms = Some x8 ->
    bv_unsigned x8 = 64%Z ->
    ms_gpr ms 0 = Z_to_bv 64 1 ->
    ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
    (* the range [vfs_write]'s [access_ok] accepts; see [write1_check_n] *)
    access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
    (1 <= length buf)%nat ->
    (forall n, (1 <= n)%nat -> (n <= length buf)%nat ->
       to_wexit (advance_past_svc (set_gpr0 ms (len_word (firstn n buf)))) bufs code) ->
    to_wexit ms (buf :: bufs) code
| tw_step : forall ms ms' bufs code,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_wexit ms' bufs code ->
    to_wexit ms bufs code.

(* Every example proof goes through the [_te]
   (to_wexit-witness-taken-directly) variants: see
   [cat_obs_iff_te]/[cat_no_error_run_te]/[cat_strong_equiv_te] below. *)

(* ========================================================================= *)
(* [msteps]: a run of ordinary (non-syscall) instruction steps.  Every such   *)
(* step is a [tw_step], so a straight line of instructions prepended to a      *)
(* [to_wexit] configuration is again [to_wexit].  This is the ergonomic bridge *)
(* the per-binary loop proofs use: chain per-instruction [PropExec.step_*]     *)
(* facts into an [msteps], then attach the write/exit tail.                    *)
(* ========================================================================= *)

Inductive msteps : machine_state -> machine_state -> Prop :=
| mst_refl : forall ms, msteps ms ms
| mst_step : forall ms ms' ms'',
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    msteps ms' ms'' ->
    msteps ms ms''.

Lemma msteps_one : forall ms ms',
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  msteps ms ms'.
Proof. intros ms ms' Hsvc Hstep. eapply mst_step; [exact Hsvc | exact Hstep | apply mst_refl]. Qed.

Lemma msteps_trans : forall ms ms' ms'',
  msteps ms ms' -> msteps ms' ms'' -> msteps ms ms''.
Proof.
  intros ms ms' ms'' H; induction H; [auto|].
  intro H2. eapply mst_step; eauto.
Qed.

Lemma msteps_to_wexit : forall ms ms' bufs code,
  msteps ms ms' -> to_wexit ms' bufs code -> to_wexit ms bufs code.
Proof.
  intros ms ms' bufs code H; induction H; [auto|].
  intro Hw. eapply tw_step; eauto.
Qed.

(** Every buffer a [to_wexit] derivation writes is nonempty (the checker
    EFAULTs an empty readable prefix), so full delivery inhabits [wpick]. *)
Lemma to_wexit_bufs_nonempty : forall ms bufs code,
  to_wexit ms bufs code ->
  Forall (fun b => (1 <= length b)%nat) bufs.
Proof.
  intros ms bufs code H;
    induction H as
      [ms x8 Hsvc Hx8
      | ms x8 buf bufs code Hsvc Hno Hg Hr Hok Hnb Hcont IH
      | ms ms' bufs code Hsvc Hstep Hte IH].
  - constructor.
  - constructor; [exact Hnb | apply (IH (length buf)); lia].
  - exact IH.
Qed.


(* ========================================================================= *)
(* One-step inversion for a write config.                                     *)
(* ========================================================================= *)

Lemma sstep_write_next_inv : forall ms model x8 buf evs c',
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  (* see [write1_check_n]: on a refused range the step is the -EFAULT *)
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  (1 <= length buf)%nat ->
  sstep segs (mkCfg ms model) evs (SNext c') ->
  exists n, (1 <= n)%nat /\ (n <= length buf)%nat /\
    evs = map (WriteEv (Z_to_bv 64 1)) (firstn n buf) /\
    c' = mkCfg (advance_past_svc (set_gpr0 ms (len_word (firstn n buf)))) model.
Proof.
  intros ms model x8 buf evs c' Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hnb Hss.
  inversion Hss; subst; try congruence.
  - (* sstep_syscall *)
    match goal with
    | H2 : ms_svc_pending ms = Some ?x, H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0) |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (write1_ok_inv segs ms x8 model eff model' evs0 buf Hfd Hno Hg Hr Hok Hnb H3)
        as (n & Hn1 & Hn2 & Heff & Hm & Hevs);
      subst eff model' evs0; exists n
    end.
    match goal with
    | Hmat : materialize_model_accesses model _ = Some ?model'' |- _ =>
        rewrite (materialize_model_accesses_no_lazy model _ Hlazy) in Hmat;
        inversion Hmat; subst model''
    end.
    rewrite apply_effect_copyins_no_write. repeat split; auto.
  - (* sstep_exit : model' halted, but write leaves model unchanged *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (write1_ok_inv segs ms x8 model eff model' evs0 buf Hfd Hno Hg Hr Hok Hnb H3)
        as (n & _ & _ & _ & Hm & _);
      subst model'; rewrite Hh in H6; discriminate
    end.
  - (* sstep_killed : the same, through [State.m_killed_of_m_halted_none] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (write1_ok_inv segs ms x8 model eff model' evs0 buf Hfd Hno Hg Hr Hok Hnb H3)
        as (n & _ & _ & _ & Hm & _);
      subst model'; rewrite (m_killed_of_m_halted_none model Hh) in H6;
      discriminate
    end.
Qed.

Lemma sstep_write_inv : forall ms model x8 buf evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= length buf)%nat ->
  sstep segs (mkCfg ms model) evs st ->
  exists n, (1 <= n)%nat /\ (n <= length buf)%nat /\
    evs = map (WriteEv (Z_to_bv 64 1)) (firstn n buf) /\
    st = SNext (mkCfg (advance_past_svc (set_gpr0 ms (len_word (firstn n buf)))) model).
Proof.
  intros ms model x8 buf evs st Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hcnt Hnb Hss.
  destruct st as [c'|].
  - destruct (sstep_write_next_inv ms model x8 buf evs c'
                Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hnb Hss) as (n & Hn1 & Hn2 & Hevs & Hc').
    exists n. repeat split; [exact Hn1 | exact Hn2 | exact Hevs | now rewrite Hc'].
  - (* SError: only [sstep_syscall_unmodeled] reaches it, and the write
       is modeled *)
    exfalso. inversion Hss; subst; try congruence.
    + match goal with
      | H2 : ms_svc_pending ms = Some ?x,
        H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
        Hmat : materialize_model_accesses ?model' _ = None |- _ =>
        assert (Hx : x = x8) by congruence; subst x;
        destruct (write1_ok_inv segs ms x8 model eff model' evs0 buf
                    Hfd Hno Hg Hr Hok Hnb H3)
          as (n & _ & _ & _ & Hm & _);
        subst model'; rewrite (materialize_model_accesses_no_lazy model _ Hlazy) in Hmat;
        discriminate
      end.
    + match goal with
      | H2 : ms_svc_pending ms = Some ?x,
        H3 : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
        assert (Hx : x = x8) by congruence; subst x;
        apply (write1_no_unmodeled segs ms x8 model buf Hfd Hno Hg Hr Hcnt Hnb H3)
      end.
Qed.

(* ========================================================================= *)
(* Trace characterization.                                                    *)
(* ========================================================================= *)

Fixpoint wevents (bufs : list (list byte)) : list event :=
  match bufs with
  | [] => []
  | buf :: rest => map (WriteEv (Z_to_bv 64 1)) buf ++ wevents rest
  end.

(* ========================================================================= *)
(* The omni reading: one induction over [to_wexit] gives, for EVERY          *)
(* delivery choice at once, the exact trace, termination and error-freedom.  *)
(* The "admits" half ([to_wexit_star_admits] below) is the existential one   *)
(* and stays: an omni judgment is realised by SOME execution, and here every *)
(* delivery choice has to be shown realised.                                 *)
(* ========================================================================= *)

Definition wexit_post (bufs : list (list byte)) (code : word) (fs : Fs.Fs) : post :=
  fun tr o =>
    (exists full, wpick (Z_to_bv 64 1) bufs full /\ tr = full ++ [ExitEv code fs])
    /\ exits_with code tr o.

(** WHAT A [to_wexit] RUN NEEDS OF THE MODEL: a reader on fd 1 if it
    writes at all.  A run that never writes ([bufs = []]) never reaches
    [ReadWrite.write_spec]'s channel arm, so it never reads
    [State.m_channel_reader] and is covered for both values of it as it
    stands.  A run that writes needs [fd1chan], whose reader conjunct is
    there because the reader-gone write KILLS the process -- that launch
    is [to_wexit_kill_exec]'s. *)
Definition wexit_ready (bufs : list (list byte)) (model : Model) : Prop :=
  bufs = [] \/ fd1chan model.

Lemma to_wexit_exec : forall ms bufs code,
  to_wexit ms bufs code ->
  forall model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  wexit_ready bufs model ->
  bufs_modeled bufs ->
  OmniRun.exec segs (mkCfg ms model) (wexit_post bufs code (m_fs model)).
Proof.
  intros ms bufs code Hte.
  induction Hte as
    [ms x8 Hsvc Hx8
    | ms x8 buf bufs code Hsvc Hno Hg Hr Hok Hnb Hcont IH
    | ms ms' bufs code Hsvc Hstep Hte IH];
    intros model Hh Hlazy Hfd Hbm.
  - (* tw_exit: the one transition is the exit *)
    apply (exec_step_only segs _ _
             [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)]
             (mkCfg ms (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model))).
    + replace [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)]
        with ([] ++ [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
                       (m_fs (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model))])
        by (cbn; reflexivity).
      apply (sstep_exit segs ms model x8 (mkEffect (Z_to_bv 64 0) [] [])
               (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model) []
               (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))).
      * exact Hh.
      * exact Hsvc.
      * apply (exit_dispatch_ok (sys_input segs ms x8) model).
        rewrite in_sysno_sys_input. exact Hx8.
      * cbn. reflexivity.
      * apply m_killed_with_halted.
    + intros evs st Hss. exact (sstep_exit_inv segs ms model x8 evs st Hh Hsvc Hx8 Hss).
    + apply exec_halt.
      * cbn. rewrite m_halted_with_halted. discriminate.
      * unfold wexit_post. cbn beta. rewrite app_nil_r. split.
        -- exists []. split; [apply wp_nil | reflexivity].
        -- cbn [exits_with cfg_model]. split;
          [ rewrite m_halted_with_halted; reflexivity
          | apply m_killed_with_halted ].
  - (* tw_write: every delivered length is a successor, each covered by the IH *)
    destruct Hfd as [Hnil | Hfd]; [discriminate Hnil |].
    apply Forall_cons_iff in Hbm as [Hb Hbs].
    apply exec_step; [exact Hh | | |].
    + (* progress: full delivery *)
      eexists; eexists.
      apply (sstep_syscall segs ms model x8
               (with_copyins [(ms_gpr ms 1, length buf)]
                  (mkEffect (len_word (firstn (length buf) buf)) [] [])) model model
               (map (WriteEv (Z_to_bv 64 1)) (firstn (length buf) buf))).
      * exact Hh.
      * exact Hsvc.
      * apply write1_ok_n; try assumption. apply Nat.le_refl.
      * exact Hh.
      * rewrite (materialize_model_accesses_no_lazy model _ Hlazy). reflexivity.
    + intros evs Hss.
      destruct (sstep_write_inv ms model x8 buf evs SError
                  Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hb Hnb Hss) as (n & _ & _ & _ & Habs).
      discriminate Habs.
    + intros evs c' Hss.
      destruct (sstep_write_inv ms model x8 buf evs (SNext c')
                  Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hb Hnb Hss) as (n & Hn1 & Hn2 & -> & Hc').
      injection Hc' as ->.
      eapply exec_conseq; [exact (IH n Hn1 Hn2 model Hh Hlazy (or_intror Hfd) Hbs) |].
      intros tr o ((full & Hpick & ->) & Hx). split.
      * exists (map (WriteEv (Z_to_bv 64 1)) (firstn n buf) ++ full).
        split; [apply wp_cons; assumption | apply app_assoc].
      * exact Hx.
  - (* tw_step: one silent instruction *)
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH model Hh Hlazy Hfd Hbm) |].
      intros tr o H. cbn [app]. exact H.
Qed.

Lemma to_wexit_star_admits : forall ms bufs code,
  to_wexit ms bufs code ->
  forall model full,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  wexit_ready bufs model ->
  bufs_modeled bufs ->
  wpick (Z_to_bv 64 1) bufs full ->
  exists c, star segs (mkCfg ms model) (full ++ [ExitEv code (m_fs model)]) c.
Proof.
  intros ms bufs code Hte.
  induction Hte as
    [ms x8 Hsvc Hx8
    | ms x8 buf bufs code Hsvc Hno Hg Hr Hok Hnb Hcont IH
    | ms ms' bufs code Hsvc Hstep Hte IH];
    intros model full Hh Hlazy Hfd Hbm Hpick.
  - (* tw_exit *)
    inversion Hpick; subst. cbn [app].
    exists (mkCfg ms (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model)).
    apply star_one.
    replace [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)]
      with ([] ++ [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
                     (m_fs (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model))])
      by (cbn; reflexivity).
    apply (sstep_exit segs ms model x8 (mkEffect (Z_to_bv 64 0) [] [])
             (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model) []
             (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))).
    + exact Hh.
    + exact Hsvc.
    + apply (exit_dispatch_ok (sys_input segs ms x8) model).
      rewrite in_sysno_sys_input. exact Hx8.
    + cbn. reflexivity.
    + apply m_killed_with_halted.
  - (* tw_write *)
    destruct Hfd as [Hnil | Hfd]; [discriminate Hnil |].
    apply Forall_cons_iff in Hbm as [Hb Hbs].
    inversion Hpick as [|buf' bufs' n tr Hn1 Hn2 Hpick']; subst.
    destruct (IH n Hn1 Hn2 model tr Hh Hlazy (or_intror Hfd) Hbs Hpick') as [c Hstar].
    exists c. rewrite <- app_assoc.
    eapply star_step; [| exact Hstar].
    rewrite <- (apply_effect_copyins_no_write ms
                  (len_word (firstn n buf)) [(ms_gpr ms 1, n)]).
    apply (sstep_syscall segs ms model x8
             (with_copyins [(ms_gpr ms 1, n)]
                (mkEffect (len_word (firstn n buf)) [] [])) model model
             (map (WriteEv (Z_to_bv 64 1)) (firstn n buf))).
    + exact Hh.
    + exact Hsvc.
    + apply write1_ok_n; assumption.
    + exact Hh.
    + rewrite (materialize_model_accesses_no_lazy model _ Hlazy). reflexivity.
  - (* tw_step *)
    destruct (IH model full Hh Hlazy Hfd Hbm Hpick) as [c Hstar].
    exists c.
    replace (full ++ [ExitEv code (m_fs model)])
      with ([] ++ (full ++ [ExitEv code (m_fs model)])) by reflexivity.
    eapply star_step; [| exact Hstar].
    apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
Qed.

Lemma to_wexit_star_only : forall ms bufs code,
  to_wexit ms bufs code ->
  forall model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  wexit_ready bufs model ->
  bufs_modeled bufs ->
  forall tr c, star segs (mkCfg ms model) tr c ->
    exists full, wpick (Z_to_bv 64 1) bufs full /\
      is_prefix tr (full ++ [ExitEv code (m_fs model)]).
Proof.
  intros ms bufs code Hte model Hh Hlazy Hfd Hbm tr c Hstar.
  destruct (exec_realizes _ _ _
              (exec_star _ _ _ _ _ (to_wexit_exec ms bufs code Hte model Hh Hlazy Hfd Hbm) Hstar))
    as (tr' & o & _ & HQ).
  unfold wexit_post in HQ. cbn beta in HQ. destruct HQ as ((full & Hpick & Heq) & _).
  exists full. split; [exact Hpick |]. rewrite <- Heq. apply is_prefix_app.
Qed.

(* ========================================================================= *)
(* No-error characterization: a corollary of [to_wexit_exec].                *)
(* ========================================================================= *)

Lemma to_wexit_no_error : forall ms model bufs code,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  wexit_ready bufs model ->
  to_wexit ms bufs code ->
  bufs_modeled bufs ->
  ~ reaches_error segs (mkCfg ms model).
Proof.
  intros ms model bufs code Hh Hlazy Hfd Hte Hbm. apply exec_no_error.
  eapply exec_conseq; [exact (to_wexit_exec ms bufs code Hte model Hh Hlazy Hfd Hbm) |].
  intros tr o (_ & Hx). exact (exits_with_never_errors _ _ _ Hx).
Qed.

(* ========================================================================= *)
(* The reader-gone launch with signal 13 open: the run is its silent prefix  *)
(* up to the first write, then [KillEv 13] over the file system there.  The *)
(* first write names a range [access_ok] passes ([wfirst_ok]).  A [to_wexit]*)
(* derivation NOW CARRIES that premise: [tw_write] gained its [access_okb]  *)
(* hypothesis in the uaccess merge, so [wfirst_ok] is implied for any       *)
(* non-empty [bufs] and is kept as a standalone statement, not removed.    *)
(* Retiring it means restating [cat_launch], [cat_kill_*], the             *)
(* [to_wexit_kill_*] lemmas, CatSimSigpipe.v and theories/Examples/README. *)
(* ========================================================================= *)

(** The first write the run reaches names a range [access_ok] passes.
    With no reader the channel arm tests the NAMED range before it raises
    the signal ([vfs_write]'s order), and a range past [State.TASK_SIZE]
    answers -EFAULT and lets the run go on, on a return no [to_wexit]
    write node continues from.  The prefix it walks is [to_wexit]'s own
    silent prefix, so a per-binary proof builds it from the same
    [msteps] ([msteps_wfirst_ok]). *)
Inductive wfirst_ok : machine_state -> Prop :=
| wfo_write : forall ms x8,
    ms_svc_pending ms = Some x8 ->
    access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
    wfirst_ok ms
| wfo_step : forall ms ms',
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    wfirst_ok ms' ->
    wfirst_ok ms.

Lemma msteps_wfirst_ok : forall ms ms',
  msteps ms ms' -> wfirst_ok ms' -> wfirst_ok ms.
Proof.
  intros ms ms' H; induction H; [auto|].
  intro Hw. eapply wfo_step; eauto.
Qed.

(** How such a run ends: one [KillEv] carrying SIGPIPE over [fs], in a
    model that records the kill. *)
Definition wkill_post (fs : Fs.Fs) : post :=
  fun tr o =>
    tr = [KillEv (Z_to_bv 64 SIGPIPE) fs]
    /\ match o with
       | OHalt c => m_killed (cfg_model c) = Some (Z_to_bv 64 SIGPIPE)
       | OError _ => False
       end.

(** The one transition from a reader-gone write: [Run.sstep_killed]. *)
Lemma sstep_write_dead_inv : forall ms model x8 evs st,
  m_halted model = None ->
  fd1_dead model ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  w_is0 (ms_gpr ms 2) = false ->
  sstep segs (mkCfg ms model) evs st ->
  evs = [KillEv (Z_to_bv 64 SIGPIPE) (m_fs model)]
  /\ st = SNext (mkCfg ms (with_killed (Z_to_bv 64 SIGPIPE) model)).
Proof.
  intros ms model x8 evs st Hh Hd Hsvc Hno Hg Hok Hc Hss.
  inversion Hss; subst; try congruence.
  all: match goal with
       | H2 : ms_svc_pending ?m = Some ?x,
         H3 : syscall_spec (sys_input segs ?m ?x) _ _ |- _ =>
           try (assert (Hx : x = x8) by congruence; subst x)
       end.
  all: match goal with
       | H3 : syscall_spec (sys_input segs ?m ?x) ?mo Unmodeled |- _ =>
           exfalso; exact (write1_dead_no_unmodeled segs m x mo Hd Hno Hg Hok Hc H3)
       | H3 : syscall_spec (sys_input segs ?m ?x) ?mo (Ok ?eff ?model' ?evs0) |- _ =>
           destruct (write1_dead_ok_inv segs m x mo eff model' evs0
                       Hd Hno Hg Hok Hc H3) as (-> & -> & ->)
       end.
  all: rewrite ?m_halted_with_killed, ?m_killed_with_killed in *;
       try discriminate.
  match goal with
  | H : Some _ = Some ?sig |- _ => injection H as Hsig; subst sig
  end.
  split; reflexivity.
Qed.

Lemma to_wexit_kill_exec : forall ms bufs code,
  to_wexit ms bufs code ->
  bufs <> [] ->
  wfirst_ok ms ->
  forall model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1_dead model ->
  OmniRun.exec segs (mkCfg ms model) (wkill_post (m_fs model)).
Proof.
  intros ms bufs code Hte.
  induction Hte as
    [ms x8 Hsvc Hx8
    | ms x8 buf bufs code Hsvc Hno Hg Hr _ Hnb Hcont IH
    | ms ms' bufs code Hsvc Hstep Hte IH];
    intros Hne Hfo model Hh Hlazy Hd.
  - exfalso. exact (Hne eq_refl).
  - (* the first write: signal 13 kills the process *)
    assert (Hok : access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true).
    { inversion Hfo; subst; [assumption | congruence]. }
    assert (Hrb : read_bytes_map (in_mem (sys_input segs ms x8))
                    (ms_gpr ms 1) (ms_gpr ms 2) = Some buf).
    { rewrite in_mem_sys_input, read_bytes_map_read_byte. exact Hr. }
    pose proof (read_bytes_map_length _ _ _ _ Hrb) as Hlen.
    assert (Hc : w_is0 (ms_gpr ms 2) = false) by (apply w_is0_pos; lia).
    apply (exec_step_only segs _ _ [KillEv (Z_to_bv 64 SIGPIPE) (m_fs model)]
             (mkCfg ms (with_killed (Z_to_bv 64 SIGPIPE) model))).
    + replace [KillEv (Z_to_bv 64 SIGPIPE) (m_fs model)]
        with ([] ++ [KillEv (Z_to_bv 64 SIGPIPE)
                       (m_fs (with_killed (Z_to_bv 64 SIGPIPE) model))])
        by reflexivity.
      apply (sstep_killed segs ms model x8 (mkEffect (errno_ret EPIPE) [] [])
               (with_killed (Z_to_bv 64 SIGPIPE) model) [] (Z_to_bv 64 SIGPIPE)).
      * exact Hh.
      * exact Hsvc.
      * exact (write1_dead_ok segs ms x8 model Hd Hno Hg Hok Hc).
      * apply m_killed_with_killed.
    + intros evs st Hss.
      exact (sstep_write_dead_inv ms model x8 evs st Hh Hd Hsvc Hno Hg Hok Hc Hss).
    + apply exec_halt.
      * cbn [cfg_model]. rewrite m_halted_with_killed. discriminate.
      * cbv beta. unfold wkill_post.
        split; [rewrite app_nil_r; reflexivity |].
        cbn [cfg_model]. apply m_killed_with_killed.
  - (* a silent instruction: the first write is still ahead *)
    assert (Hfo' : wfirst_ok ms').
    { inversion Hfo; subst; [congruence |].
      match goal with
      | Hs : RiscvSemantics.step segs ms = MachineOk ?m2, Hw : wfirst_ok ?m2 |- _ =>
          rewrite Hstep in Hs; injection Hs as Hm2; subst m2; exact Hw
      end. }
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH Hne Hfo' model Hh Hlazy Hd) |].
      intros tr o H. cbn [app]. exact H.
Qed.

Lemma to_wexit_kill_obs_iff : forall ms bufs code model,
  to_wexit ms bufs code -> bufs <> [] -> wfirst_ok ms ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1_dead model ->
  forall tr, obs_trace segs (mkCfg ms model) tr
             <-> is_prefix tr [KillEv (Z_to_bv 64 SIGPIPE) (m_fs model)].
Proof.
  intros ms bufs code model Hte Hne Hfo Hh Hlazy Hd.
  apply exec_obs_iff.
  eapply exec_conseq;
    [exact (to_wexit_kill_exec ms bufs code Hte Hne Hfo model Hh Hlazy Hd) |].
  intros tr o (Htr & Ho). split; [exact Htr |].
  destruct o; [exact (fun h => h) | destruct Ho].
Qed.

Lemma to_wexit_kill_no_error : forall ms bufs code model,
  to_wexit ms bufs code -> bufs <> [] -> wfirst_ok ms ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1_dead model ->
  ~ reaches_error segs (mkCfg ms model).
Proof.
  intros ms bufs code model Hte Hne Hfo Hh Hlazy Hd. apply exec_no_error.
  eapply exec_conseq;
    [exact (to_wexit_kill_exec ms bufs code Hte Hne Hfo model Hh Hlazy Hd) |].
  intros tr o (_ & Ho). destruct o; [exact (fun h => h) | destruct Ho].
Qed.

End WithSegs.

(* ========================================================================= *)
(* Run-level packaging and the equivalence glue.                              *)
(* ========================================================================= *)

(** The launches the exit-reading lemmas below cover: a reader on the far
    end of fd 1, or any launch at all for a run that never writes, since
    such a run never reaches [ReadWrite.write_spec]'s channel arm and so
    never reads [State.m_channel_reader].  A run that writes in a
    reader-gone launch does not exit -- see [cat_launch]. *)
Definition wexit_launch (bufs : list (list byte)) (inp : ProcInput) : Prop :=
  bufs = [] \/ in_channel_reader inp = true.

Lemma init_model_fd1chan : forall reserved brk0 mb sp lim inp,
  in_channel_reader inp = true ->
  fd1chan (init_model reserved brk0 mb sp lim inp).
Proof. intros reserved brk0 mb sp lim inp Hr. split; [reflexivity | exact Hr]. Qed.

Lemma init_model_wexit_ready : forall reserved brk0 mb sp lim inp bufs,
  wexit_launch bufs inp ->
  wexit_ready bufs (init_model reserved brk0 mb sp lim inp).
Proof.
  intros reserved brk0 mb sp lim inp bufs [Hnil | Hr];
    [left; exact Hnil | right; apply init_model_fd1chan; exact Hr].
Qed.

(** The vDSO counter does not move the ready state: [State.with_vdso]
    rebuilds the VM subsystem and keeps [m_fd] and the channel reader,
    which is all [wexit_ready] reads.  Stated rather than left to
    unification, because the goal at the use site names the wrapper and
    [init_model_wexit_ready] names the model under it. *)
Lemma wexit_ready_with_vdso : forall v m bufs,
  wexit_ready bufs m -> wexit_ready bufs (with_vdso v m).
Proof. intros v m bufs [Hnil | Hr]; [left; exact Hnil | right; exact Hr]. Qed.

(** The same for the reader-gone launch's ready state. *)
Lemma fd1_dead_with_vdso : forall v m, fd1_dead m -> fd1_dead (with_vdso v m).
Proof. intros v m H; exact H. Qed.

(** SIGPIPE kills at this launch: its disposition is SIG_DFL
    ([State.in_sigpipe_default], which no predicate a caller here uses
    pins -- [Run.valid_input] and [Run.valid_input_channel_closed] both
    leave it free, since both dispositions are starts Linux produces, and
    only [Run.valid_input_sigpipe_ignored] pins it, to the OTHER value --
    so a caller discharges this conjunct from the launch it names, not
    from a validity premise), the
    launch declares the death ([State.in_sigpipe_terminal], which
    [Run.valid_input_channel_closed] pins and [Run.valid_input] does
    not) and the launch mask leaves signal 13 open. *)
Definition sigpipe_fatal (inp : ProcInput) : Prop :=
  in_sigpipe_default inp = true /\ in_sigpipe_terminal inp = true
  /\ sigpipe_blocked (in_sigmask inp) = false.

Lemma init_model_fd1_dead : forall reserved brk0 mb sp lim inp,
  in_channel_reader inp = false ->
  sigpipe_fatal inp ->
  fd1_dead (init_model reserved brk0 mb sp lim inp).
Proof.
  intros reserved brk0 mb sp lim inp Hr (Hd & Ht & Hm).
  split; [reflexivity | split; [exact Hr | split; [exact Hd | split; [exact Ht | exact Hm]]]].
Qed.

(* ========================================================================= *)
(* [to_wexit]-based entry points.                                             *)
(*                                                                           *)
(* For a cat-argv binary the write buffers depend on argv, which is          *)
(* universally quantified, so a fuel-bounded EXECUTABLE witness could never  *)
(* be closed by [vm_compute] (there is no concrete argv to read).  The       *)
(* per-binary proof therefore builds the inductive [to_wexit] directly, by   *)
(* symbolic execution over the argv layout (see [Common.PropExec] step       *)
(* lemmas); these are the entry points every example uses.                  *)
(* ========================================================================= *)

(** The run-level omni judgment of a write-then-exit binary. *)
Lemma cat_omni_run_te : forall segs pc ph sp brk0 mb rnd lim inp bufs code,
  to_wexit (run_segments segs inp sp mb) (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) bufs code ->
  bufs_modeled bufs ->
  wexit_launch bufs inp ->
  omni_run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp
    (wexit_post bufs code (in_fs inp)).
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp bufs code Hte Hbm Hl.
  cbn [omni_run]. unfold init_config.
  exact (to_wexit_exec (run_segments segs inp sp mb) _ bufs code Hte
           (with_vdso (vdso_run_init (ed_vdso rnd))
              (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp))
           eq_refl eq_refl
           (wexit_ready_with_vdso _ _ _
              (init_model_wexit_ready
                 (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp
                 lim inp bufs Hl)) Hbm).
Qed.

Lemma cat_obs_iff_te : forall segs pc ph sp brk0 mb rnd lim inp bufs code,
  to_wexit (run_segments segs inp sp mb) (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) bufs code ->
  bufs_modeled bufs ->
  wexit_launch bufs inp ->
  forall tr, obs_trace (run_segments segs inp sp mb) (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) tr
             <-> exists full, wpick (Z_to_bv 64 1) bufs full /\
                 is_prefix tr (full ++ [ExitEv code (in_fs inp)]).
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp bufs code Hte Hbm Hl tr.
  set (fs0 := in_fs inp) in *.
  unfold init_config in *.
  set (ms := init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) in *.
  assert (Hh : m_halted (with_vdso (vdso_run_init (ed_vdso rnd))
              (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) = None) by reflexivity.
  assert (Hlazy : m_vm_lazy (with_vdso (vdso_run_init (ed_vdso rnd))
              (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) = []) by reflexivity.
  assert (Hfd : wexit_ready bufs (with_vdso (vdso_run_init (ed_vdso rnd))
              (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)))
    by (apply wexit_ready_with_vdso;
        apply init_model_wexit_ready; exact Hl).
  assert (Hfs : m_fs (with_vdso (vdso_run_init (ed_vdso rnd))
              (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) = fs0) by reflexivity.
  split.
  - intros (tr' & c & Hstar & Hp).
    destruct (to_wexit_star_only (run_segments segs inp sp mb) ms bufs code Hte _ Hh Hlazy Hfd Hbm tr' c Hstar)
      as (full & Hw & Hpref).
    rewrite Hfs in Hpref.
    exists full. split; [exact Hw|].
    eapply is_prefix_trans; eauto.
  - intros (full & Hw & Hp).
    destruct (to_wexit_star_admits (run_segments segs inp sp mb) ms bufs code Hte _ full Hh Hlazy Hfd Hbm Hw)
      as [c Hstar].
    rewrite Hfs in Hstar.
    exists (full ++ [ExitEv code fs0]), c. split; assumption.
Qed.

Lemma cat_no_error_run_te : forall segs pc ph sp brk0 mb rnd lim inp bufs code,
  to_wexit (run_segments segs inp sp mb) (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) bufs code ->
  bufs_modeled bufs ->
  wexit_launch bufs inp ->
  ~ reaches_error (run_segments segs inp sp mb) (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp).
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp bufs code Hte Hbm Hl. apply exec_no_error.
  eapply exec_conseq; [exact (cat_omni_run_te segs pc ph sp brk0 mb rnd lim inp bufs code Hte Hbm Hl) |].
  intros tr o (_ & Hx). exact (exits_with_never_errors _ _ _ Hx).
Qed.

(** The code half of [wexit_post], consumed and pinned: the run satisfies
    [MustExit.must_exit_with] at [code], and at no other.  On a
    [wexit_launch] only: a run that writes into a reader-gone launch dies
    by SIGPIPE or reads -EPIPE, and exits with nothing this lemma
    knows. *)
Lemma cat_must_exit_with_te : forall segs pc ph sp brk0 mb rnd lim inp bufs code,
  to_wexit (run_segments segs inp sp mb) (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) bufs code ->
  bufs_modeled bufs ->
  wexit_launch bufs inp ->
  must_exit_with code (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp.
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp bufs code Hte Hbm Hl. apply must_exit_with_iff.
  eapply exec_conseq; [exact (cat_omni_run_te segs pc ph sp brk0 mb rnd lim inp bufs code Hte Hbm Hl) |].
  intros tr o (_ & Hx). exact Hx.
Qed.

Lemma cat_omni_run_te_code_unique : forall segs pc ph sp brk0 mb rnd lim inp bufs code code',
  to_wexit (run_segments segs inp sp mb) (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) bufs code ->
  bufs_modeled bufs ->
  wexit_launch bufs inp ->
  omni_run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp (exits_with code') ->
  code' = code.
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp bufs code code' Hte Hbm Hl Hex.
  pose proof (cat_omni_run_te segs pc ph sp brk0 mb rnd lim inp bufs code Hte Hbm Hl) as Hrun.
  cbn [omni_run] in Hrun, Hex.
  destruct (exec_realizes _ _ _ Hrun) as (tr & [c' | c'] & Hm & _ & Hx); [| destruct Hx].
  pose proof (exec_sound _ _ _ Hex _ _ Hm) as Hx'.
  cbn [exits_with] in Hx, Hx'. destruct Hx as (Hx & _). destruct Hx' as (Hx' & _).
  rewrite Hx in Hx'. injection Hx' as Hx'. symmetry. exact Hx'.
Qed.

(* ========================================================================= *)
(* The reader-gone launch, run level.                                         *)
(* ========================================================================= *)

(** A run that writes, launched with no reader on fd 1 and signal 13 open:
    killed at its first write, which [wfirst_ok] says passes [access_ok]. *)
Lemma cat_kill_omni_run_te : forall segs pc ph sp brk0 mb rnd lim inp bufs code,
  to_wexit (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
    bufs code ->
  bufs <> [] ->
  wfirst_ok (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) ->
  in_channel_reader inp = false ->
  sigpipe_fatal inp ->
  omni_run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp
    (wkill_post (in_fs inp)).
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp bufs code Hte Hne Hfo Hr Hm.
  cbn [omni_run]. unfold init_config.
  exact (to_wexit_kill_exec (run_segments segs inp sp mb) _ bufs code Hte Hne Hfo
           (with_vdso (vdso_run_init (ed_vdso rnd))
              (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp))
           eq_refl eq_refl
           (fd1_dead_with_vdso _ _
              (init_model_fd1_dead
                 (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp
                 lim inp Hr Hm))).
Qed.

Lemma cat_kill_obs_iff_te : forall segs pc ph sp brk0 mb rnd lim inp bufs code,
  to_wexit (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
    bufs code ->
  bufs <> [] ->
  wfirst_ok (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) ->
  in_channel_reader inp = false ->
  sigpipe_fatal inp ->
  forall tr, obs_trace (run_segments segs inp sp mb)
               (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) tr
             <-> is_prefix tr [KillEv (Z_to_bv 64 SIGPIPE) (in_fs inp)].
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp bufs code Hte Hne Hfo Hr Hm tr.
  unfold init_config.
  exact (to_wexit_kill_obs_iff (run_segments segs inp sp mb) _ bufs code
           (with_vdso (vdso_run_init (ed_vdso rnd))
              (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp))
           Hte Hne Hfo eq_refl eq_refl
           (fd1_dead_with_vdso _ _
              (init_model_fd1_dead
                 (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp
                 lim inp Hr Hm)) tr).
Qed.

Lemma cat_kill_no_error_run_te : forall segs pc ph sp brk0 mb rnd lim inp bufs code,
  to_wexit (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
    bufs code ->
  bufs <> [] ->
  wfirst_ok (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) ->
  in_channel_reader inp = false ->
  sigpipe_fatal inp ->
  ~ reaches_error (run_segments segs inp sp mb)
      (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp).
Proof.
  intros segs pc ph sp brk0 mb rnd lim inp bufs code Hte Hne Hfo Hr Hm.
  unfold init_config.
  exact (to_wexit_kill_no_error (run_segments segs inp sp mb) _ bufs code
           (with_vdso (vdso_run_init (ed_vdso rnd))
              (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp))
           Hte Hne Hfo eq_refl eq_refl
           (fd1_dead_with_vdso _ _
              (init_model_fd1_dead
                 (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp
                 lim inp Hr Hm))).
Qed.

(** THE LAUNCHES THE AGREEMENT LEMMAS COVER, for two runs that write the
    same buffers and exit with the same code.  [wexit_launch]: a reader
    on fd 1, or no write at all.  Or no reader with SIGPIPE fatal
    ([sigpipe_fatal]: SIG_DFL and open in the mask): each run's first
    write kills it, so both trace sets are the prefixes of [KillEv 13]
    over the launch file system, which the two runs share -- they agree,
    and neither errors.  That needs each run's first write to pass
    [access_ok] ([wfirst_ok]); past it the arm raises the signal, before
    it the arm answers -EFAULT.

    NOT COVERED: no reader with signal 13 BLOCKED or IGNORED, for a run
    that writes.  [ReadWrite.raise_sigpipe] records the signal as pending
    or discards it, and the first write RETURNS -EPIPE; the run goes on,
    and [to_wexit]'s write node -- ret-oblivious over the delivered
    counts [1 .. length buf] only -- has no continuation for that
    return. *)
Definition cat_launch (source_segs : list Segment) (ms_source : machine_state)
    (target_segs : list Segment) (ms_target : machine_state)
    (bufs : list (list byte)) (inp : ProcInput) : Prop :=
  wexit_launch bufs inp
  \/ (sigpipe_fatal inp
      /\ wfirst_ok source_segs ms_source /\ wfirst_ok target_segs ms_target).

Lemma cat_launch_cases : forall source_segs ms_source target_segs ms_target bufs inp,
  cat_launch source_segs ms_source target_segs ms_target bufs inp ->
  wexit_launch bufs inp
  \/ (bufs <> [] /\ in_channel_reader inp = false
      /\ sigpipe_fatal inp
      /\ wfirst_ok source_segs ms_source /\ wfirst_ok target_segs ms_target).
Proof.
  intros source_segs ms_source target_segs ms_target bufs inp
    [Hw | (Hm & Hfs & Hft)]; [left; exact Hw |].
  destruct bufs as [| b bs]; [left; left; reflexivity |].
  destruct (in_channel_reader inp) eqn:Hr; [left; right; exact Hr |].
  right. split; [discriminate |].
  split; [reflexivity | split; [exact Hm | split; [exact Hfs | exact Hft]]].
Qed.

(** The omni equivalence for two exit-after-writes binaries whose
    [to_wexit] derivations emit the same buffers and exit code, at the two
    role budgets, on every launch [cat_launch] covers. *)
Lemma cat_omni_strong_equiv_te :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd bufs code inp,
  to_wexit (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp) bufs code ->
  to_wexit (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp) bufs code ->
  bufs_modeled bufs ->
  cat_launch (run_segments source_segs inp rsp rmb)
             (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
             (run_segments target_segs inp asp amb)
             (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
             bufs inp ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd bufs code inp
    Hsource Htarget Hbm Hl.
  destruct (cat_launch_cases _ _ _ _ _ _ Hl) as [Hw | (Hne & Hr & Hm & Hfs & Hft)].
  - (* a reader, or no write: both runs exit after the same deliveries *)
    split.
    { cbn [img_segments].
      eapply coexec_conseq;
        [apply exec_coexec;
         exact (cat_omni_run_te source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp bufs code Hsource Hbm Hw) |].
      intros tr o (_ & Hx).
      exact (never_errors_covered _ _ _ (exits_with_never_errors _ _ _ Hx)). }
    right. split.
    + apply trace_equiv_iff_omni. intro tr. cbn.
      rewrite (cat_obs_iff_te source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp bufs code Hsource Hbm Hw tr).
      rewrite (cat_obs_iff_te target_segs apc aph asp abrk amb arnd target_alloc_limit inp bufs code Htarget Hbm Hw tr).
      reflexivity.
    + apply bh_errors_iff. cbn.
      apply (cat_no_error_run_te target_segs apc aph asp abrk amb arnd target_alloc_limit inp bufs code Htarget Hbm Hw).
  - (* no reader, signal 13 open: both runs die at their first write *)
    split.
    { cbn [img_segments].
      eapply coexec_conseq;
        [apply exec_coexec;
         exact (cat_kill_omni_run_te source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp bufs code
                  Hsource Hne Hfs Hr Hm) |].
      intros tr o (_ & Ho). apply never_errors_covered.
      destruct o; [exact (fun h => h) | destruct Ho]. }
    right. split.
    + apply trace_equiv_iff_omni. intro tr. cbn.
      rewrite (cat_kill_obs_iff_te source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp bufs code
                 Hsource Hne Hfs Hr Hm tr).
      rewrite (cat_kill_obs_iff_te target_segs apc aph asp abrk amb arnd target_alloc_limit inp bufs code
                 Htarget Hne Hft Hr Hm tr).
      reflexivity.
    + apply bh_errors_iff. cbn.
      apply (cat_kill_no_error_run_te target_segs apc aph asp abrk amb arnd target_alloc_limit inp bufs code
               Htarget Hne Hft Hr Hm).
Qed.

(** The [Equivalence]-level equivalence for two exit-after-writes binaries whose
    (symbolic, argv-dependent) [to_wexit] derivations emit the same buffers
    and exit code: both denote the same set of delivery choices, or, on a
    reader-gone launch with signal 13 open, the same death. *)
Lemma cat_strong_equiv_te :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim bufs code inp,
  to_wexit (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp) bufs code ->
  to_wexit (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp) bufs code ->
  bufs_modeled bufs ->
  cat_launch (run_segments source_segs inp rsp rmb)
             (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
             (run_segments target_segs inp asp amb)
             (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
             bufs inp ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim bufs code inp
    Hsource Htarget Hbm Hl.
  destruct (cat_launch_cases _ _ _ _ _ _ Hl) as [Hw | (Hne & Hr & Hm & Hfs & Hft)].
  - split.
    { apply no_error_run_modeled.
      apply (cat_no_error_run_te source_segs rpc rph rsp rbrk rmb rrnd rlim inp bufs code Hsource Hbm Hw). }
    right. split.
    + intro tr. cbn.
      rewrite (cat_obs_iff_te source_segs rpc rph rsp rbrk rmb rrnd rlim inp bufs code Hsource Hbm Hw tr).
      rewrite (cat_obs_iff_te target_segs apc aph asp abrk amb arnd alim inp bufs code Htarget Hbm Hw tr).
      reflexivity.
    + cbn. apply (cat_no_error_run_te target_segs apc aph asp abrk amb arnd alim inp bufs code Htarget Hbm Hw).
  - split.
    { apply no_error_run_modeled.
      apply (cat_kill_no_error_run_te source_segs rpc rph rsp rbrk rmb rrnd rlim inp bufs code
               Hsource Hne Hfs Hr Hm). }
    right. split.
    + intro tr. cbn.
      rewrite (cat_kill_obs_iff_te source_segs rpc rph rsp rbrk rmb rrnd rlim inp bufs code
                 Hsource Hne Hfs Hr Hm tr).
      rewrite (cat_kill_obs_iff_te target_segs apc aph asp abrk amb arnd alim inp bufs code
                 Htarget Hne Hft Hr Hm tr).
      reflexivity.
    + cbn. apply (cat_kill_no_error_run_te target_segs apc aph asp abrk amb arnd alim inp bufs code
                    Htarget Hne Hft Hr Hm).
Qed.


(* ######################################################################### *)
(* CHANNEL-PARAMETRIC RESTATEMENT                                            *)
(*                                                                           *)
(* Everything above is hardwired to fd 1 (stdout).  A binary that reports on *)
(* stderr has exactly the same SHAPE, with 2 in place of 1 and channel 2 in  *)
(* place of channel 1, so this section restates the write node and the       *)
(* write-then-exit relation over an ARBITRARY (fd, channel) pair.  Nothing   *)
(* above changes: [fd1chan_fdchan] and [to_wexit_ch_1] exhibit the fd-1      *)
(* development as the instance [fd = ch = 1].                                *)
(* ######################################################################### *)

(** The fd is open on channel [ch], [ch] is not stdin (which
    [write_spec] rejects with -EBADF), and the far end has a reader.
    [fd] is stated already truncated to 32 bits, as [check_syscall] hands
    it to [check_write].  The reader conjunct is [fd1chan]'s, for the
    same reason: the reader-gone write KILLS the process (SIGPIPE at the
    default disposition), so the delivery lemmas below need a reader --
    it is not the model assuming one.  One field answers for both
    standard channels ([State.procst_channel_reader]). *)
Definition fdchan (fd ch : word) (model : Model) : Prop :=
  fd_lookup (m_fds model) fd = Some (FdChannel ch) /\ w_is0 ch = false
  /\ m_channel_reader model = true.

Lemma fd1chan_fdchan : forall model,
  fd1chan model -> fdchan (Z_to_bv 64 1) (Z_to_bv 64 1) model.
Proof.
  intros model [H Hr]. split; [exact H | split; [reflexivity | exact Hr]].
Qed.

Lemma init_model_fdchan2 : forall reserved brk0 mb sp lim inp,
  in_channel_reader inp = true ->
  fdchan (Z_to_bv 64 2) (Z_to_bv 64 2) (init_model reserved brk0 mb sp lim inp).
Proof.
  intros reserved brk0 mb sp lim inp Hr.
  split; [reflexivity | split; [reflexivity | exact Hr]].
Qed.

Lemma write_ch_check_n : forall segs ms x8 model fd ch buf n,
  fdchan fd ch model ->
  fd32 fd = fd ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = fd ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  (* see [write1_check_n] *)
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= n)%nat -> (n <= length buf)%nat ->
  check_write (sys_input segs ms x8)
    (fd32 (ms_gpr ms 0)) (ms_gpr ms 1) (ms_gpr ms 2)
    (with_copyins [(ms_gpr ms 1, n)]
      (mkEffect (len_word (firstn n buf)) [] [])) model
    = CheckOk model (map (WriteEv ch) (firstn n buf)).
Proof.
  ltac2:(KReplay.run1z (kr_t_CatSim ()) [] "#&-Rp%1p%2p%3p%4p%5p%6p'2g0000S10g000PO1g001Og002VS11g0039S12g003WS13Q!s%1g004<S14O1O1S15O1S16O1!s4%7O1S18O1S19g004aQ19!s%$0Q11Q12Q!sP%S1:O1S1;g005WS1<g0066f3f2f4O3g007AS1=g007\S1>g0086S1?g008XS1@!t{$9PS1Ag00:HS1Bf5O1f4O2g00;<S1CQ1@g00;^S1Df3O1O2O3Q1=Q!sq$<VS1Eg00=6S1Ff3!ss$>0S1GO3Q1>Q!sB$>PS1Hf5!sB$?OS1IO3O2!sD$9g00?oS1J!tA$5!sZ$g00@hS1Kg00AFS1LQ18f8!t[$B0S1MQ!v2%N!t-&9g00BNS1Of:g00CLS1PO2f7!sD&?Q1;O1S1Qg00CkS1Rf;Q1Of;g00E0S1SQ1PO1O2!s:$Q1SQ!s8'1S1T!u]%CQ1;f6!s2%!uE&EOS1UQ1Of<Q!sh-LQ18!s;&TO2O2O2Q1I!wD$FHS1Vf8!uu$GXS1W!s]'f8O2Q1Wf9g00H2S1XQ1:f:!sa%>g00HRS1Yg00I\S1Zg00JhS1[fAf@f?O3Q1JQ1Of@Q1PO2O1!s2&!t^'S1\!s8&TO2S1]g00K^S1^g00LYS1_g00M9S1`!yc$<O2S1ag00MYS1b!s9%Q1\f:O4g00N9S1cQ1aO1S1d!uG$NYS1eg00OWS1fQ1:g00POS1g!u5$f;O3S1hO2Q1cQ!t/&;O2S1iO1S1j!s<-9O2S1kO1S1lQ1lQ1cg00PnS1mO1Q1dO6O2f>O6g00QfS1nf>g00S0S1o!t@%SLS1pg00TBS1qf<O1Q1hO4O2O3pB1000!s+Mf0!yB'@O1Q1AQ1Bf7O1f6O2!xn$@Q1Df5!{^/Q1EQ1Ff6O1Q!{O,Q1Hf8O1Q!{E'!sO-7!sO49!sO&!{&%Q1Jf9O1f9!s7&K!ye%f<O2Q!{P,Q1Of>!x]$f;!s:&QQ1Rf?Q1Of?!zJ/!s5$!{#/:!{#,Q1UQ1\!zn']!zg+Q1V!vd%!z],!tM$Wf=Q!zX%>!zX&Q1YQ1ZQ1[fEfDfC!zI+D!zI-D!zI/r!s8&TO2Q1^Q1_Q1aQ!z#,rf>O4Q1dO3Q1eQ!yh$Q!yc%>f?O3S1sO2Q1jQ!y='Q!y8/BO6Q1nfBQ!y-$Q1pQ1qf!x6$s!x|`!w~$9!w~4<!w~4<!vG$!w~1?!w~4A!w~%>!w~/BQ1OfB!w~1B!w~1=!w~2OfC!#3z6C!#3z0Q1Vf?!x91!t`$Wf@!x9&AO2O2g00U8S1t!tq$?Q1:O1!uy%S1ug00UVS1vfGO1Q1u!u'%g00VZS1wf0Q1OfH!xQ/x!s8&TO2S1y!u6+CO2S1zO3i201opB0120Q1t!uv&GQ1OfG!sl/{!s8&!sl$|O3!sO$>Q1Qf0Q1zO3!sh%f4Q1wQ!tj'{Q1|O3g00WWfG!s5'O6g00Y4S1}Q1[fHfGfFO3O1S1~g00Yi!s8+6!wT'wQ1~!sc'!u2&BO2!s~$[>Q!sm%IfHfGO3O1Q1xQ1yfCf0O5!xf%g00\OS20!v}&C!{m%!we%y!sn&\oQ1OfI!uT%21O1Q1=g00^>S22g00^ZS23!sZ&21O2S2!#<p$_8S25Q24g00_TS26!x$&`MS27Q1WfD!tB&EO2S28O2Q22Q20fDO1Q20Q28O1S29O2S2:g00a4S2;!}'$KQ1W!sG$2g00aYS2<fD!s^&g00b;S2=Q1K!s8&O2Q28Q29Q!s;&9O2O<f3O4Q2:Q!tU$!z#+E!tP%1MQ14!tQ$fE!xJ$2>Q!tH4Q2!#<0'!sW,!t0$!s4&O2S2?fE!sl&!tL'!sy&O<f5O4Q2>g00bUS2@fFO1!s|$3Q20fF!u,%!{X'HO2S2A!sG-Q2A!|S%=!s9&!|\+N!wi&BO2S2CO2Q25Q2CQ26!uQ&!sN'O!sN&DO2S2Eg00c:S2FO2f4!sx3P!sP&GO2S2!tX$IQ25!sF,Q!sF&JO2S2K!t8%1K!s%'_g00d;S2Lg00dgS2Mg00eSS2N!z7%f<!s-&e!s-%gF!vZ&g00gdS2O!sk$!t-$PO3S2QQ!s`$Q!s?&!#3T'!s6&PO2S2RO3S2S!zu$hMS2!sc$UQ1cQ2LO1O3Q10!s0$g00i9S2V!su$V!tM%iWS2WQ1Kf3O2S2Xf2g00j5S2YQ1KO1O4S2Zf1Q!s5-[g00jSS2\!s8$g00k1S2]g00kUS2^!s;'l@S2_g00l_S2`Q2`g00m?S2ag00m_S2bQ!sQ&Q2_Q!sG$Q!sB$nCS2c!tg%nnS2d!uY$5O2S2eg00oQS2fQ!s<&4O2S2gO4g0108S2hO7g010XS2iQ2`O1Q2]!t27Q!tI9Q!tD$Q2eg011:S2j!t4'3!{?+kO4Q2hO7S2lQ!t2+!ss@gQ2jQ!s^-mO8O8g011a!s\,aO2S2ng012Cf0f2!|B$EQ1I!#=P%Eg0135f0f!#8z&dg013a!t,$3f1O3O4S2oi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#7a$6!{<->Q1Kf2f0O3Q22f3f2O2S2pQ22f2!yQ%q!#=21124!s+$5!s+$6f0Q!#6n'NO2O1S2rQ2F!|c,S!{[&sO2S2tf:f>O5i277__arith!u1$7i282H0!tk$8i291H!s1$9f1f0O2n20010!s#$12!s/&i2:5cstr0!sf$:i2;4cstr!s4$;i2<3Hn!sA%<!s+%!#38/J!#=>%Q2FO2g014@Q1Of!};-S2u!s8&!u1$v!v=$!w~'5FS2wg015dS2xQ2uQ2v!#9^$GO3Q1tQ19fIQ19!#C$&?Q1@!s/$AQ1BfKO1Q1Jf0!#5J$@Q1Yf0!y0$YQ1Ff0O1g016iS2y!#C$6OfO!tr/zfI!#C79IfJO3S2{O2S2|!#C::S2}g0183S2~g018kS30O1fM!sL$pO1O4!tf&2wQ2xQ2zQ2D!xN$31g019_S32!u/+Q2D!u0$:iS33!sQ%Q2}fMQ2yQ!t4$<9S34Q18Q23O2S35!t5/O5!t7,1U!sd$E!t7%6!sf%Q!to$<_S37!to1S38!sa-HfMO1!tU$=TS39!tO$O2S3:!sJ%g01>hS3;!zj%g01?HS3<!#?:%PfOfNO3S3=O1!ua&3O2Q1PO2Q38g01@IS3!x>$2}Q10Q1iQ1Yf4!s1$kQ1Yf3!s1,2!s1$mQ1Yf1!tI+AGS3?g01AeS3@!#<T'!#E}$5O2S3AO2S3BQ3@Q3A!|`+Q!to+VfUfT!#A'$OfU!xt-3C!s8&TO2S3DO3S3!v\$!#E\$!tL&BBS3Ff0!yg33Cg01COS3GQ3AO1S3H!yf&O2S3IQ1nfS!#IF/6O1!yw%Q3HQ3EO3O4!|N$CoS3Jn!}Z'20100Q!s76i2=:eff_copiesi2>2m0i2?1ln10112=!sQ%2012>12?!sW$@!sW$unmapsi2A1p!sQ%@!sQ,A!sQ'B9eff_zeros!sK%B!sK6C!sv$write!sL&C!sL1i2D3effi2E3reti2F7copyinsn0112D00016112E12C12B12@12=12F!ub01!s4X0!sB3S3KQ!~f;P!xp/LfJ!~f:JfK!x;%M!~c<3NQ2~Q!~Y$N!|h/O!~\03LQ2G!}K%PQ!~W+!}g%3LQ2H!sB%QQ2yQ!sx&7!sx3R!s\&3?!s_$FQ2GO1S3SO1Q!}L'!{V,QfPfO!{V$!tI%3S3T!}G&O2S3Ug01E9Q1dfNf1f0Q3NO5S3V!t0'SQ33!s_%Q3NfN!#\o$!{q%FRg01GGS3WfNO1f!v_$X!uF+g01H:f0f1!tX,RfQfPO3S3Y!}3%Q!wA/ZQ2JO3S3[O3O1S3\Q!#5k/JO1S3]!x393ZfK!w|:KfLO3S3^!#Su<S3_!sX&3[O2S3`g01IDS3ag01J;S3bQ1BfO!#9a$4O1g01K3f2g01KkQ18f1Q3`O3S3cO2S3dO3g01LPS3eg01MFS3fQ3WfOO1!sX$N8S3g!v0%[O3O3fOO2S3hO2S3i!xL,g01NnS3j!u\5!xG'!tv$k!uh&S3lQ3_Q3`Q!sk-5!|%?Q32i2G1xi2H4data!}s%G00021112H00S3mO5Q3m!}3[!yR'!{F-3QQ!zt'g01P@S3nf0!{S$S3o!{Q+g01QH!{S3p!si'U!si+!zU=Q!z@+!yD%!v9&aQ!x76R=!w]$S5f0Q3[f1!~>%qO3Q3eQ!x%-Q3gf0!y;%f0O2!x+0rO2S3s!#>#,3jQ!wX,s!wX;Q32!w=7tO5Q3t!#5Xh!wKA!vl$V!vlN!}F-!vxET=f2Q!{z%uO3Q!{J%v!vD;v!zvL!vR7wO5Q3w!vD\!#8e:N!#4J-xf!#=e&S3y!#3j2HfIO3S3z!#3j:S3{O2S3|!#8k'L!{D/}!#6/-U5f0O1O1!w2-!s2/6Q38Q3:!uF?!s41S3~!t,+f0O1Q!#:&'!y,0!xm3!}E%35!}>/!#E1'!y[/!u'$V2Q1B!#8P$Q1!#\<$39!so$O2Q1?g01Vn!~U%Wdg01X^S40!#9#&!sn/YTf0Q2KO2!uv/2wQ3;Q3kg01ZRQ2JO1!sF0g01[M!uP%>!tk$_!#E%P0!xe$!#JW'g01\Kg01]Sf5O2Q1nfU!ux+2Q!#7:41OfW!y>-41!#<j2XfWfV!v1$41!sT&TO2S42O3S43O2!#:U'!zA441fQ!#:s9QfR!#Gy$!#:p8Q42g01^YS44g01_RS45Q40fUO1f8g01`LS46f6Q!tM$3fUO2!}58!}#$!ug7Y!ug/7!ug3ZfYfX!ug%7!sT&!ug$8O3S49!ug@7fS!ug:SfT!ugA8Q44Q!u]%WO1f:Q46f8Q!t>$3fW!uX/S4:i2I;!#Gb%yin!#F:%I!|]%21!#F`%4:!#Gp01!#Gp%!s>'@!sV:B!s>:C!s>1!#G%?I!#5u+2J!uP,!#:&$46f0Q3[!uP$O!x&:!~tBQ32i2J2st!#6M1J00!#6EZ!sB1S4;!#3}?!#3t74Q18g01a!#FK$O2!#4'0!t=A<Q!#6F,Q1UQ3Z!#3P&!#:H$!#Gl&O!sz,g01bCf2f1f0g01cV!tw$1G!sa$JQ3YQ3_fOO!#6k1S4=!#73-g01dPS4>Q1Jf2O1f0!#T_%3=!#S9$7!sd1!#5,-g01ed!#67'f0O3O1S4?!sI2f]!#8_$S4@!#7b9!#=i-?g01gQ!w8%ng01hI!s2$2HO2O2S4AQ!#B&,g01i>!#Il14B!sE'!#>O60!#{+&@O2O1S4C!#6/$jUS4D!u?&Q1Jf3!uF%Q3T!#9%+!#>o/f0fOO2S4E!#>N9!s?-!{;2S4F!zz$K4fds'!z|2K00S4GO5Q4G!{+X!{:B!sB1i2L1fi2M2chi2N6offseti2O3offi2P2ski2Q2idi2R1wi2S2rdi2T2wri2U4sidei2V3ctxi2W6familyi2X2af!~v$L000>1112M!#35%N!s-&O!s-3011112P2112Q12R2112S12T013!s8%U12J1112V1012W!sM&X!#A&;M!#8%-HfG!#759GfHO3S4I!#Mk=4J!#@|'K!#@|,4K!w{2L01Q1nfK!#Xj/IO1Q4IO4O2S4LO3i2Y1bpB012Y!#aJFf0!#aE,3K!|EF!#G0tf4Q3d!#Fw&4M!{O;M!#7dH!#Fw84NO5Q4N!{D[!v3CoQ!#N7rf4Q!#Ms$rO2S4O!v3;O!v3;!u}:PO5Q4P!~Qi!y@~!y@>!#M9'4Q!v3;Q!y@`RO5Q4R!v3\3}Q3~Q4;Q!#<V$!#;I0Q4>f2!#;?L!#;$-!#:rF!#:S0Q!#:@?4C!sX$!#:'&f3!#9~+4F!v95K00S4SO5Q4S!yTi!sBB!#8#~!#8#%!#6^74L!$,=%!#6=$!$7{&!$7m&H!#pN$!s='!#6T/f0!#6H~!#6HGN!#6H-T!|-;T!|-`UO5Q4U!|-\!v3B!#6HuN!#6H-V!v3;V!#6HQWO5Q4W!{ri!y@~!y@>!#6H+X!v3;X!y@`YO5Q4Y!v3\!#6HCL!#6H~!#6H\M!#6HEZO5Q4Z!yTi!sBB!#6H~!#6HG!$=I$EQ1G!s+$!#62$E!#6#$4K!vw&!#rM$4H!#H$%TO2S4[!#]t01FQ4[O1S4\Q33Q4HQ4[Q4JfKQ2yQ4JQ35!#Gd-!#}s14H!$&d%!s{$2S4]!#RL$!#HI%7!#HI2^!sd-HfK!#bE$9!t=$O2S4_!x}'!#sF3NfMfL!#QU$`!tr%O3S4a!#}j&4^!#_b%4J!#}eTQ3?Q!#}A=TfSfR!#}A&S!#Kd-bQ2sO3S4c!#}70Q!#}264bQ!#|},Q1nfQ!#K6/O!#|z-4c!#|z$Q!#|uF!y:%!#|\4!s>%!#|I4!s>%B!s>:!#|-1!#{mNS4d!s73e!s73f!s73g!}'?!#>u2!{S932Q!sm3!s_-g01kdQ1OfL!{e&h!$AQ$fF!$4T%GO2S4i!$C$'FO1Q20Q4iO1S4jO2S4k!$AY7fF!sT+!$A6&!$@j$4iQ4j!s;&4j!$AG'4k!$Bq1G!$Bq3G!ym%l!$BqI?fG!s\&!tQ,!si$O<f7O4Q4lQ2@fHO!$B\,!#BF$!$B\'JO2S4m!sG-Q4mO1S4nO!$B_$IQ25Q2H!$BB%5!sJ$KO2f6!$B$2R!vz&oO2S4pO2S4q!sV$t!$Ak3Q2LQ2M!$@z3T!uq%r!s?'PQ2SO3S4sO3Q2T!#bA$!$@s$S4t!$@v&Q!$@q,!$@I&f3Q2XO4f1Q!$@}$2O2S4uO4Q!$@W%!$>nVg01lbS4v!t{$!$G%'4wQ!$>~,g01mES4x!sD%!sF$y!$>P&4zQ!$@<^4y!t7,!t/'2S4{!t,&!t&a{Q2fQ2g!sr4!s[@!v$$23O2S4|g01mjS4}!sk,O8O8O8Q2nQ2o!$@9$!$@,$!$?|$!$?t$!$?l$!$?d2!{u,f2O2Q2p!$?v%3f2O3!z?%f3O2!$Uz7!$?n6fOO1!$?u+PO2S4~O1S50!zx&3DO2S51f7f8f<O6!$?b$!$?\$!$?WB!$?N$!$?F$!$??-O!$CW%Q1FQ4hO1S52!$>H+!#4n93Q3xQ2BQ3|fLQ2yQ3|Q35!#wH-!#<d13xQ2C!#h#'|!#<Y'!#wz-53!#<Y/L!#<Y&3|fLO2S54!#<Y;OfNfM!#v@$xQ2B!$;?+53!#u7&|!#<SsUfTfS!#<S&T!#<S,55!s8&TO2S56O3S57!#<]E55!#<]-S58Q1nfR!#<`/P!#<`-57!#<`~!#<`{59!s73!#}/<1!#cm$L!u{0JO1Q3zO4O2S5;!#<Z2I!zj2!#pX&53Q!t63Q!sdN4Q!u,3!sd3;g01nQQ!#Cq,5<Q1;!st0!zw'!#eA$!z^yf6!z%2!y^Cf6!y]70!y]~!y]g!wE,?S5=!wH%fHQ5=Q1<!s%$!$jR&3;!#5g$Q1GO3g01oNS5>!sB$<f2f1O3O1S5?!#79$Q!s@+1f0O3S5!#Zx&!sm$2!$&W$G!$g/&S5AQ5?!sF,3!$Rh$!sF+g01og!tK%f0!#76/!s-%0i2Z1y!u:$Z!s+$G!u2&5ApB1!s;$112Gf!xG'IO2S5BQ1Pg020KS5C!t}+Q!s=$O3S5DO1!s<'KQ20Q5BO1S5EQ23O3S5FO1g0216Q5DQ5F!#C9,>Q1<!#9m%>!#<0$!tX$g021_!ss+f1!sI$f0O1O3Q5@g022!vH%2!wQ&!u='5BQ5E!#Cg%5EO2S5GQ1PQ23!#C{&3O2O<O3!#FT%HQ5B!#FJ'HO1!sZ&H!#FB8H!sL'!#Do'H!#6t$I!tF&5G!#D{$S5JQ5H!#F@1I!#F@3I!sd%K!#F@KI!s\&!tO,!si&LO<f9O4S5MQ5KQ2@fJO!#FF,J!sK%N!#FI+LO2S5OO1S5P!#FL+!s7%QO2S5RQ1=Q!#El$4p!#El$!xJ,r!xB$O1f8!#FW/56O2S5SO2S5TQ25Q51!#FM/!#FJ&4s!#Ey1!#Ev?2Q4u!#Ev$!$_R&!#EqB!#Dmh!#Ci2g022_!$^yUgQ2fQ4|!#Cr&6!#CrJQ!#Ci3!x1$U!$\I$!s2$V!wV%f2!wU$g023C!#Cq@!#Ck$QO!#Ck,RO2O1f7f8O4!#CUg4O3!s0$9!#4J'Q2!$s<$!#C]C8Q!$Uy\!#:,/50!#@|-!$T75Q!#9y-P!#9y~!#9y{1nfM!uJ0!z=${!$x{&!#>Y'<g023`!#5=%S5WQ1<!#6S+0!#44+3i2[1n!s_$[Q5C!#7l,WO1S5X!#5B&!$xp%g0247S5Y!#640Z!sL,2;!~U'!#7{&Kf0!#9`&!s9+!sp&T!{/&!$/y%!#7v0XQ5Zg0252!#5x&!{~%!$df$!s{-!s1-<!#5u+0O1O2!sq'W!sq&W!#=?&!sw,g026=!s|&20Q5Yg026]!#8?+!#80-BO<!#8V'!sD'O<Q!#8A$!#7#/5NQ5PQ5Rg027@Q20fL!}2/MO2S5[O1S5\O2g027bS5]Q1=Q25!sR'5\!#M7%KQ!w3%!s;'S5^!s5&!%',&22Q5\!s:'!s[+^Q5\O3!{v$!sg%MO1Q2r!#7<%=Q!#7P%SQ26O2S5!#<`%f!uP$OO1O3f:!#Wc2V!$f}%S5`O2S5a!$rb+4!s<$b!sr&cp-0!ww,!#Wq1!#Wa/RO3!#W^'!sM%U!#XI3Q!sM$!#901!s^$!#94'[!#8hAg028<!s?;`S5d!sB:9D!s?7f5O6!#8JF!$oP+5eO7Q!t49Q2l!srHe!#9>&7!#Woa2kQ2j!sv,!sr+5e!#W3Pi2\4__p!}j%\!x`0!{2$f!#37%f0f!zh+!#:W'0f2!zZ&2q!#:j&f3!%-k3!#WQ1!s+$\f0!|5&S!|a/TO2O1S5fO2Q5f!sD&f5f6f:!#WUPi2]3z3!#:i$]i2^3H!s3&^!#;@<!#TR&zO2S5gg029h!$P9'!%'%%!#6P$g!#3?'!#;W%K!u7+Q2{!u8%hQ!#6:&!#=K$J!#7J$_1z!u1$_f!#Z2&2|O2S5ig02:J!sg%!sy+fI!#6c$!#>7$6!#5^%_!#Fx%IQ4m!#Fx'IO1Q4nO2S5j!#Fx8!#EO'5LQ4mQ4n!#f0&nO2O<f8O4Q5j!#Fn1J!#Fn3!#E^%k!#FnKJ!s\&!#7w+!$Ot$<f:O4Q5kQ2@!#;@$!#Fh&K!#f0&5[!s=+5\!#fC,!$:n%MfNO3S5lO2S5!#fP/5m!#6=$=Q5TQ5_!y{&OO!#FJ$f:Q5aQ5c!{L,1KQ!#e84Zf!s1+WQ1Kf4!%&,$!#F@&!#e5`!$|0&e!#cWf!#dU+3!#ea+5nQ4}!#4g+!t/aeQ2fQ5n!#d`O2g!tO0!#dPRi2`4__x!s:%`!wr022!$~t%25f4f!%=`&Kf4f5O3Q25f3f4!#d`H!s+$`!}>+48O2S5oQ5fQ26!#4$&9f1f@O7!#4$Pa5cstr!uY%a!#3u:Q5hf0O6!#3`,5i!}Y&!#3[,!|I$!#3O%Y!#GP,!$vA'!$cb$@f0Q5Q!#G[-?Q3?g02;WS5pQ18Q3ZQ3ZO3Q3;fKQ3G!#B5$O2!%&p%nfO!#Eb/M!#H-+!sQ$fL!#H2K!sr83^!#FV,_!x;'!#Y\'@!#Y\&IO3Q5V!#YF%22!s='!sL'!#Y;%I!#Y;+q!#:&&!sF$3!%+}'!#Y;&2<D!#Y;@b1m!tc$!$F&$[S5r!tl&5q!y6$b!s+$[S5sf0!#5_-!{]$7Q1WfKQ5O!#7,'KO1!wO$S5t!#7,8K!sc+!#5f&!#5G$5OQ5Q!#XD&Q!#5w+t!#791L!#793L!~P%u!#79KL!s\&!tQ,!si&vO<f<O4Q5uQ2@!#E>$!#7<&MO!#vF/OO2S5w!sG-Q5wO1S5x!#7N4OfP!#h`$y!sU0y!#7K'aQ25Q5`!%:6+!uQ,QO1O2f<!#F>2X!#F>%!#wJ$5o!#WK+!#E,$!#7s+WQ1K!yJ$!#7T^!#uN%!#VN&S5!#WE+5z!#5+B!#4a$!}d05U!#4@-!#>\$U!%SL$!#3nN!#3e@!#Tt2@!#=\3!||&rQ!{A$!#K`'!{<&LQ5[!{<+!#Kz+{!{<9!yi+5vQ5[!sl$!{0%\!{0$;O4Q5{!{02M!x]4!y{$S5|!{0LM!s\&!{0,M!#?C%=O4Q5|Q2@fN!{,/N!{,'4~!s=+50!zs5PfQ!zs%}!zs0}!zs'!s`&bO2Q5c!vC&RO!#FE,S!#jf$f!sQ+o!zk%!{&+Z!%6A'!#_G,!z}3V!z=$u!#^zN2m!#=7+m!#]?Qf0!|:%2f1f2!#<2,!#\m0!uX&W!#w6$0fV!%UG$!zy~Q!#6W,!%P#%!#q$93?f0!sW&!#S,&!#;Y0Q!#;T$4bQ4bO3S5~Q3;fMQ3G!yS'1S60!#;_/!$3|:60fN!#;[9S61!#;^7!sq55lO4O2S62!#sRC3?Q1If0O2S63Q!t-7!sj2<fL!#[p&Y!uw1!ui%f!u\Hf!u[=!t?,[!u'?!wX%;fMfM!t?,6!su?!uz@63!shH2=!s\$nfP!uN0N!uN+LfM!uN%S6!uS$;fLfLO2g02<dfLO1O6!y@&!$1b$!#}4'65Q65O3S66g02=IQ18Q65O2O6!yY&L!yY%7g02>P!so&!x54!w<&!w[-66!tQ$Q67!w\0!u4:Q67!u5'!#BoE64O3e!{{&!#7o&f0O6!#8b1LO1O2f1O6i2c3Hg!#3-$ci2d3Hg!#3A$d!$+s&M!sg%i2e3Hru!sB$ei2f5Hlen!%H:$f!uk'!#g,%g02>nQ3{!#53$1k!s9%?g!s94@_!s9,m!s9%AX!s9&!#F{4!t_%g02BQ!sJ$O2S68O2Q3@Q68Q5E!$%j/Q3y!%0l3xQ3GQ68O1S69!$?R/!#~s4!w@&9fI!$%o~!$%oNQ5;O3e!w0&!#~Gi5x!#~;NO!#k@~!#k@l!vG$S6:eQ6:eQ3;!#{8%!{'&g3Hg!#:0$gQ5<g02CG!$&g'fHf5O5O6Q4ag02DV!s?,2O4!~921GQ4_Q!$CY2Q4L!wk$HfKO1f>!sZ+4e!s@'!si-2wQ1IO1Q4^Q!$D82!sT&4]f9!sj,f!s<$S6;eQ6;eQ4\!uH%h2Hc!uG$h!t+052Q33!$C_%!#5#+<Q4h!$mo56<fF!$m`9FfGO3S6=O!$m`<6>fJQ2yQ6>Q35fJ!$7?;6<!#T'&hO2!$7G&6>!$7G'!s`-S6?!sa-HfJ!$7G&6>fJ!~E,!$7D3MfLfKO3S6@O1Q!ud$!$7G+6?!|F&6>Q1!$7GqSfRfQO3O1Q65Q4oO3S6A!$7-E65!$Le2!#8S:3HQ6A!$7'~!$7'z!s4MS6BQ1nfJ!ux0HO1Q6=!#=R$CO3e!$Ta%!xI%2O1S6Df0!}R26DQ32Q6B!#4U/1Q!sf%1FfH!}R'AQ1BfJ!$'q$!%qJ$JfIO1f<O6!|H&PO2S6Ef:!t0,ZQ6@Q1JQ6E!yx'!zR%6!t-%i2i3Hm!}G%ii2j3Hcw!s3$ji2k3Hc!%Yj$ki2l4Hlen!s4$li2m3Hrb!s3$mi2n3Hn!#f{$ni2o3Hn!#ku$oi2p4Hcnt!s4$pi2q3Hok!s3$qi2r2Hr!s2$ri2s2Hg!s2$si2t3Hn!%o'$ti2u3H3!t$%ui2v4Hrd!sZ%vi2w3Hch!s3$w!#IA11!#IA-0129i2x3Hfd!s3$x!sSC!#Dc$i2y3buf!s3$!$46$Mi2z2!sk&zi2{5model!s5${i2|2x!#Jv$|i2}2ms!s2$}i2~4seg!s4%~o").
Qed.

Lemma write_ch_ok_n : forall segs ms x8 model fd ch buf n,
  fdchan fd ch model -> fd32 fd = fd ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = fd ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= n)%nat -> (n <= length buf)%nat ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (with_copyins [(ms_gpr ms 1, n)]
          (mkEffect (len_word (firstn n buf)) [] [])) model
        (map (WriteEv ch) (firstn n buf))).
Proof.
  intros segs ms x8 model fd ch buf n Hfdc H32 Hno Hg Hr Hok Hcnt Hn1 Hn2.
  apply (proj2 (syscall_spec_write _ _ _ _ _ Hno)).
  apply check_write_sound_ok. eapply write_ch_check_n; eassumption.
Qed.

Lemma write_ch_ok_inv : forall segs ms x8 model fd ch eff model' evs buf,
  fdchan fd ch model -> fd32 fd = fd ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = fd ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  (* see [write1_ok_inv] *)
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  (1 <= length buf)%nat ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  exists n, (1 <= n)%nat /\ (n <= length buf)%nat /\
    eff = with_copyins [(ms_gpr ms 1, n)]
            (mkEffect (len_word (firstn n buf)) [] []) /\ model' = model /\
    evs = map (WriteEv ch) (firstn n buf).
Proof.
  intros segs ms x8 model fd ch eff model' evs buf Hfdc H32 Hno Hg Hr Hok Hnb Hspec.
  destruct Hfdc as [Hfd [Hch Hrdr]].
  assert (Hrb : read_bytes_map (in_mem (sys_input segs ms x8))
                  (ms_gpr ms 1) (ms_gpr ms 2) = Some buf).
  { rewrite in_mem_sys_input, read_bytes_map_read_byte. exact Hr. }
  pose proof (read_bytes_map_length _ _ _ _ Hrb) as Hlen.
  apply (proj1 (syscall_spec_write _ _ _ _ _ Hno)) in Hspec.
  apply check_write_complete_ok in Hspec.
  unfold check_write in Hspec.
  rewrite Hg, H32, Hfd, Hch in Hspec. cbv beta iota in Hspec.
  (* see [write1_ok_inv]: [Ok] rules the guard out *)
  destruct (negb (modeled_rw_range (ms_gpr ms 1) (ms_gpr ms 2)));
    cbv beta iota in Hspec; [discriminate|].
  assert (Hc : w_is0 (ms_gpr ms 2) = false) by (apply w_is0_pos; lia).
  rewrite Hc in Hspec. cbv beta iota zeta in Hspec.
  rewrite Hok in Hspec. cbn [negb] in Hspec. cbv beta iota in Hspec.
  rewrite Hrdr in Hspec. change (negb true) with false in Hspec.
  cbv beta iota in Hspec.
  (* the source the transfer sees is the CLAMPED prefix of the range the
     call named -- [buf] itself for every count under [MAX_RW_COUNT], and
     a prefix of it above, which the gate above admits at an in-range
     buffer *)
  rewrite (write_source_prefix _ _ _ _ Hrb) in Hspec.
  pose proof (rw_count_clamp_range (ms_gpr ms 2)) as Hcl.
  set (c := Z.to_nat (rw_count_clamp (ms_gpr ms 2))) in *.
  assert (Hcpos : (1 <= c)%nat)
    by (unfold c, rw_count_clamp, MAX_RW_COUNT in *; lia).
  assert (Hfl : length (firstn c buf) = Nat.min c (length buf))
    by apply length_firstn.
  assert (Hg0 : Nat.eqb (length (firstn c buf)) 0 = false)
    by (rewrite Hfl; apply Nat.eqb_neq; lia).
  rewrite Hg0 in Hspec. cbv beta iota in Hspec.
  destruct eff as [ret ws zs us cs copyins]; destruct ws as [|? ?];
    destruct zs as [|? ?]; destruct us as [|? ?];
      destruct cs as [|? ?]; try discriminate.
  destruct ((1 <=? bv_unsigned ret)%Z
            && (bv_unsigned ret <=? Z.of_nat (length (firstn c buf)))%Z) eqn:Hgr;
    [|discriminate].
  destruct (access_ranges_eqb copyins [(ms_gpr ms 1, Z.to_nat (bv_unsigned ret))])
    eqn:Hreads; [|discriminate].
  inversion Hspec; clear Hspec; subst.
  apply andb_true_iff in Hgr as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2.
  rewrite Hfl in H2.
  apply access_ranges_eqb_eq in Hreads. subst copyins.
  exists (Z.to_nat (bv_unsigned ret)).
  assert (Hff : firstn (Z.to_nat (bv_unsigned ret)) (firstn c buf)
                = firstn (Z.to_nat (bv_unsigned ret)) buf)
    by (rewrite firstn_firstn; f_equal; lia).
  rewrite Hff.
  assert (Hlw : len_word (firstn (Z.to_nat (bv_unsigned ret)) buf) = ret)
    by (apply len_word_firstn_ret; lia).
  rewrite Hlw. repeat split; try reflexivity; lia.
Qed.

Lemma write_ch_no_unmodeled : forall segs ms x8 model fd ch buf,
  fdchan fd ch model -> fd32 fd = fd ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = fd ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  buf_modeled buf ->
  (* see [write1_no_unmodeled]: a zero [count] is genuinely unmodeled *)
  (1 <= length buf)%nat ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof.
  intros segs ms x8 model fd ch buf [Hfd [Hch Hrdr]] H32 Hno Hg Hr Hcnt Hnb Hspec.
  assert (Hrb : read_bytes_map (in_mem (sys_input segs ms x8))
                  (ms_gpr ms 1) (ms_gpr ms 2) = Some buf).
  { rewrite in_mem_sys_input, read_bytes_map_read_byte. exact Hr. }
  pose proof (read_bytes_map_length _ _ _ _ Hrb) as Hlen.
  assert (Hcw : (bv_unsigned (ms_gpr ms 2) <= rw_bytes_max)%Z)
    by (unfold buf_modeled in Hcnt; lia).
  assert (Hmc : negb (modeled_rw_range (ms_gpr ms 1) (ms_gpr ms 2)) = false)
    by (apply rw_range_in_range; exact Hcw).
  apply (proj1 (syscall_spec_write _ _ _ _ _ Hno)) in Hspec.
  apply (check_write_complete_unmodeled _ _ _ _ _ (mkEffect (Z_to_bv 64 0) [] []))
    in Hspec.
  unfold check_write in Hspec.
  rewrite Hg, H32, Hfd, Hch in Hspec. cbv beta iota in Hspec.
  rewrite Hmc in Hspec. cbv beta iota in Hspec.
  destruct (w_is0 (ms_gpr ms 2)) eqn:Hc; try rewrite Hc in Hspec.
  { exfalso.
    assert (Hc0 : w_is0 (ms_gpr ms 2) = false) by (apply w_is0_pos; lia).
    congruence. }
  (* [vfs_write]'s [access_ok]: a refused range is -EFAULT, an answer *)
  destruct (negb (access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)))).
  { now apply check_ret_only_no_unmodeled in Hspec. }
  rewrite Hrdr in Hspec. change (negb true) with false in Hspec.
  cbv beta iota in Hspec.
  rewrite (write_source_of_rw _ _ _ Hcw), (readable_bytes_full _ _ _ _ Hrb)
    in Hspec.
  destruct (length buf =? 0)%nat eqn:Hz; try rewrite Hz in Hspec.
  { now apply check_ret_only_no_unmodeled in Hspec. }
  discriminate Hspec.
Qed.

Section WithSegsCh.
Variable segs : list Segment.
Variable fd ch : word.

(** The channel-parametric [to_wexit], with the same ret-oblivious write
    node. *)
Inductive to_wexit_ch : machine_state -> list (list byte) -> word -> Prop :=
| twc_exit : forall ms x8,
    ms_svc_pending ms = Some x8 ->
    is_exit_no x8 ->
    to_wexit_ch ms [] (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
| twc_write : forall ms x8 buf bufs code,
    ms_svc_pending ms = Some x8 ->
    bv_unsigned x8 = 64%Z ->
    ms_gpr ms 0 = fd ->
    ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
    access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
    (1 <= length buf)%nat ->
    (forall n, (1 <= n)%nat -> (n <= length buf)%nat ->
       to_wexit_ch (advance_past_svc (set_gpr0 ms (len_word (firstn n buf)))) bufs code) ->
    to_wexit_ch ms (buf :: bufs) code
| twc_step : forall ms ms' bufs code,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_wexit_ch ms' bufs code ->
    to_wexit_ch ms bufs code.

Lemma msteps_to_wexit_ch : forall ms ms' bufs code,
  msteps segs ms ms' -> to_wexit_ch ms' bufs code -> to_wexit_ch ms bufs code.
Proof.
  intros ms ms' bufs code H; induction H; [auto|].
  intro Hw. eapply twc_step; eauto.
Qed.

Hypothesis Hfd32 : fd32 fd = fd.

Lemma sstep_write_ch_inv : forall ms model x8 buf evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fdchan fd ch model ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = fd ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= length buf)%nat ->
  sstep segs (mkCfg ms model) evs st ->
  exists n, (1 <= n)%nat /\ (n <= length buf)%nat /\
    evs = map (WriteEv ch) (firstn n buf) /\
    st = SNext (mkCfg (advance_past_svc (set_gpr0 ms (len_word (firstn n buf)))) model).
Proof.
  intros ms model x8 buf evs st Hh Hlazy Hfdc Hsvc Hno Hg Hr Hok Hcnt Hnb Hss.
  revert Hg Hfdc. inversion Hss; subst; intros Hg Hfdc; try congruence.
  - match goal with
    | H2 : ms_svc_pending ms = Some ?x, H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0) |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (write_ch_ok_inv segs ms x8 model fd ch eff model' evs0 buf Hfdc Hfd32 Hno Hg Hr Hok Hnb H3)
        as (n & Hn1 & Hn2 & Heff & Hm & Hevs);
      subst eff model' evs0; exists n
    end.
    match goal with
    | Hmat : materialize_model_accesses model _ = Some ?model'' |- _ =>
        rewrite (materialize_model_accesses_no_lazy model _ Hlazy) in Hmat;
        inversion Hmat; subst model''
    end.
    rewrite apply_effect_copyins_no_write. repeat split; auto.
  - exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (write_ch_ok_inv segs ms x8 model fd ch eff model' evs0 buf
                  Hfdc Hfd32 Hno Hg Hr Hok Hnb H3)
        as (n & _ & _ & _ & Hm & _);
      subst model'; rewrite (materialize_model_accesses_no_lazy model _ Hlazy) in Hmat;
      discriminate
    end.
  - exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (write_ch_ok_inv segs ms x8 model fd ch eff model' evs0 buf Hfdc Hfd32 Hno Hg Hr Hok Hnb H3)
        as (n & _ & _ & _ & Hm & _);
      subst model'; rewrite Hh in H6; discriminate
    end.
  - (* sstep_killed: the write arm hands back the model it was given, and
       a running model is not a killed one *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (write_ch_ok_inv segs ms x8 model fd ch eff model' evs0 buf Hfdc Hfd32 Hno Hg Hr Hok Hnb H3)
        as (n & _ & _ & _ & Hm & _);
      subst model'; rewrite (m_killed_of_m_halted_none model Hh) in H6;
      discriminate
    end.
  - exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x, H3 : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      apply (write_ch_no_unmodeled segs ms x8 model fd ch buf Hfdc Hfd32 Hno Hg Hr Hcnt Hnb H3)
    end.
Qed.

End WithSegsCh.

(** The fd-1 development IS the instance [fd = ch = 1]. *)
Lemma to_wexit_ch_1 : forall segs ms bufs code,
  to_wexit segs ms bufs code ->
  to_wexit_ch segs (Z_to_bv 64 1) ms bufs code.
Proof.
  intros segs ms bufs code H; induction H.
  - eapply twc_exit; eassumption.
  - eapply twc_write; eassumption.
  - eapply twc_step; eassumption.
Qed.

Lemma wevents_ch_1 : forall bufs, wevents_ch (Z_to_bv 64 1) bufs = wevents bufs.
Proof.
  induction bufs as [|b bs IH]; cbn [wevents_ch wevents]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.
