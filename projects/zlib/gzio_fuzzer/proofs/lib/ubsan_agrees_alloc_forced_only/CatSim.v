(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/CatSim.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit OmniEquivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run OmniRun.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Fs.ReadWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import SimInv ExitSim.

Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_CatSim () := KReplay.lz_vm "#$\bI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00!smK5State5Model00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes4list!uWTeven!s\N3Run7step_to00!tZ25Logic2eq!s@4!tt,6option00C!tvP8m_haltedK!t#C2C89OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6CatSim8fd1_deadC!z>Y>ms_svc_pending!u5D1I!y^=Z00C!zG@;bv_unsign!vG/!sn62!uDZ6ms_gpr!u<<3nat01!tsA7Z_to_bv!{/=bool!y7S:access_okb!tlA2K!tFA1C5!{qJSys7Syscall5w_is0!t$B2!|sO5sstep00K!sZN6config01I!s[V!~'93and0!uO>lis!vq$!#3zU4!w/O4Uapi7SIGPIPE!y0Q4m_fs!u8B1K!#5VV1!tWQ;with_killed!#:lY>!#:l&result!#6f=4prod!|SM3Run?mi_account_stepK!tri1K!trA1C!z777f_equal!sC88eq_ind_r!sD86!sD%!s`<trans!s`<sym!{p85False!|5:4True!|64!sB/!u\99!s{$_ind!w3j2!{/X2!tLj3!{=K4Vdso6VdsoF!#>IM!#Ca2vdso_entry_fn!skZ5ms_pc!#AkP=!#8D%Effect!u6M!ul$!u+%fn_sysno!#3HLpecs<s!tG%_spec!~9O9sys_input!#7QKMonad7outcom!z};3not!#5ZP7eff_re!s\R9errno!s^U6EFAULT!s[QJmaterialize_model_!#?B$es!soQG!wt'e!y>$!slT!x#$!yD$post!{FZ:!z,%rame!u4Q>with_!sd$bump!u'OC!s\$!uq$un!v`$ed!sfO@advance_past_sv!{QP<apply!w:&!#J&pBwrite!#J,$_ok_invK!#3?^!#>~Q5EPIPE!#4YP7MemCopy!#>h=3nat!#H<RD!#NM&_!#@b,!siQ8m!s]+!tg;app!#E0W3!uCT!tX%!uC/K!#UHC!#LUBbv_wrap!sLAD!#L{%_obligation_1!#?,73and0!sA92eq!#F@L!#8#1!#S5qH!|1/no!~^,!zuK<MemImageType7Segment00!ttq6fdchan!|YRFdEntry!|:S9fd_lookup!~MRm_fdsK!trY!#3aQ@m_channel_reader!#RcV4fd3!#VWZ=ms!tH$_bytes!x\q;buf_!zE+!|N1Peano2le00!#45;6lengthI6!uOI6Checks!v7$Prelude<check!#Nr'C7!spT2Fs9ReadWrite;!su%!|x$!xUQ<with_copyin!#?mK6BvBase8len_wor!#7V,5Lists7ListDef6firstnK!vFk1!t7;3ma!#8fX!z[[<!z[/!#A|Q!{;,_map!#6kq!t'1!tr[6in_mem!tjq@!s{%_!#K?'C!y-]E!u^2!}G%C56Stdlib6ZArith6BinInt1Z6of_na!t?_Cword!#dx'_range!t=<2le!#eB?1!s`>!#L>Q:two_pow_64C4!s{&9micromega;ZifyClasses7rew_iff!sMB5mkrel!to34Znat5Nat2Z6inj_le!sH>9is_nonneg!#9&OU!#L|$<rw!xG+xI!t{5:ZM!u-,!tI$!zX$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#C--!y$63!t6K2!u\N1!sR66VarMap1t!tA8!sD,2!sD@1I!sD?!wP75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#cw<uni!t\?4ki!#Gg$!t|D4K!t|L1!xw>5PExpr!z<F3Op2!#dT>!uO$1!smI3!v]<8B!u'&C!yj@CZ!sT$Checker_sound!sXA=!sX0C!yB<4find!#3&VArw!#7%$_in!#72%!vJ<negb!t2W@!#DN%_!t:'!#94]>!#@U&t_only!#U;RBADF!#A{k3!u>W!v2&D!sp%!#vW'_zero!#F;bC!s{%sigpipe!#FC%!#9T&5Arith8PeanoNat3Nat3eq!x?X<!t$$_sourc!yF>andb!#=6;3leb!xv^A!vX&!yf$s_!u?$!t8:6to_nat!xel2!wmcH!#K&,_fault_exten!#['K2Fs9fs!#RW&6!x/M!tU0!}M+file_ga!#SIQ8with_fds!#T`Tinsert!#T+Y3!#[;@6bv_ad!#^nQ7!uB%s!wGN6fs_s!#jRL2Fs:!w-$!}K%!zJ]F!#5W0!#Q#'!xt[>rw_pos_einvalb!#LLQEINVAL!x8Z4!u']append_ne!u3$!tNZ5!#P}Qsock_send!$3zO!sc%=pipe_end_liv!#PRQ7PipeBuf!s\Q;!t@$!#^[V7m_pip!#qHR?!#9j+_room!sdK!#XQ%;word_!#7Q$!tGWneeds_pa!#?D_<!#ub'_in!z\\!#;e%!sr$!vcR:with!wDW!x\%!#6W$!s`W!|_%!{wRrw_!$-P$clamp!#;]bB!#@L%tream!#_hV;se_nonblock!#B%ieventfd!t\W:ano!#Zh%!s_Q5af_wr!sZQ9af!x1X6af_off!vLc!#:3%!uh$!#@e,!s}c>!sw$place_fds!#jVV9w_is0!#8s$!#P\B!#VW=!$IZ+!#P:I!#9RRreadable!#kj%!#I'=7eqb_neq!#\lA;!#];%_rev!sQB9not_morph!$8<8iff_sym!#]>=7inj_iff!#UWE7!t223Nat3min!#JG<min!$8}8!uT%fl!#_nDapp!sKB6!sK$2!#MD?!tt6!uz3!u??8min_spec!$NX8or!#[5G6!sJF5!sJF!#Ws+!#lo$4List=!#f|$_!#n+$!#N]^!#o7&!#fg'!{v;5Riscv!s^'6bv!#O2@leb!#da-!wm68eqb!y,%!u5];!tU%!sm%!xa=2i!#6mQ:eff!#5w$!#MLReff_zer!#?6Seff_unmap!s_Wcopies!#lZ^!#5,0_full!#VoVB!#Vo-_of_rw".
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
  ltac2:(KReplay.run1z (kr_t_CatSim ()) [] "#'S?p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g0017S11g001mS12g002PS13g002nS14Q!s%1g003SS15O1O1O1S16!s/'7O1S18O1S19g0048S1:g004XS1;O1g005NS1<g006DS1=g006^S1>Q19O1S1?g007@S1@f3!sR$87S1A!sB&BO3g008Yf4O1Q1=Q!sS$:0S1Cf6!sS$;6S1DQ19f4O2O3S1EQ!t-$;XS1Fg00<6S1GQ18f5O2g00<`S1HQ17O1O3!su$9g00=>S1If8g00><S1J!sO$>[S1KQ18Q1HQ!ue$2!sW$g00?AS1Lg00?aQ1If9g00@ZS1MQ1JO1O2Q!t<$!s@$Q1MQ!s>'1S1NO2O2!t&$A9!tK&Lg00AYQ1If:Q!sF$1g00BS!ui$C3S1Op,4segsg00CgS1Pf;f:O2S1Qf8f7O4Q!sG+!th%D\S1Rf3Q1Pf@f?O2S1S!t7&:Q1;O1f3f>!s7&<!s2%g00EQS1T!sK/@g00ElS1UQ1;g00FLS1VQ!v&$g00GBS1WO2S1Xg00H;S1YfBO1!uL$HnS1Z!si$O3!t4+?g00INS1[Q1PfCg00JDS1\Q1XfB!v,$1O3O2pB1000!s+/f0Q10Q11!s+'=Q1?Q1@f2O1Q1BO3S1]!s;'C!y0%!s;$^!u~%K>g00LFS1_!sf%O2S1`O1S1ag00LfS1b!vU&f5f4!u{$MbS1cQ1`g00NjS1d!s^%f3f2O4!xh&Q1RQ1Pf6f5O2S1eQ1PfJfIO2S1f!w'0Q!u{&fH!u{'Q1[Q1e!s8-!so$9f8O2S1gQ1PfMfLO2S1h!tZ$OJS1i!sK$1!s+$RQ11f0f0i201ci216cfg_msi229!s0$odeln01120000120121122i231epB0123S1jQ1Pf:f9O2S1kQ1PfNfMO2f0O6!t^$1f9fMO3Q!tE&0!tE'0f0f1!t%5!s|'lQ1QQ1PfOfNO2S1mf1!sv&0f;fO!ub&0f<fPO3f0!s4&=fQ!u\%gS1nQ10f!t?%!tT$>fRO3S1o!vl7QO3S1p!vo-Pf?f>O2S1q!sD%!y;,A!x~&Q!x~$Q1aQ!x_/CO3Q!xZ$Q!xU+BfA!xU'!{p0VQ!{k$Q1VQ1XQ1YfX!~@%!{L'S1r!{O+U!tc&YQ!{E%X!{E%S1sO3S1tO2S1ui242H1pB1124i252H0!s2$5i261H!s1$6i272H4!s2$7i282H3!s2$8!{}%i291m!wE$9!vQ&!vm$f0Q1oQ1nQ11fS!|>'!v^2!vx$v!v^-S!s;'wQ!|[/X!|[+x!v[4Yf4!v[5CfB!v[8W!v[3Y!v[3y!v[+V!v[&Z!v[&Y!v['zO3S1{O2!vR%!vL%!vG%!vA%!v;'!v0%pf0Q1vg00PES1|!uy3!s6,!yZ-Af@O2O1fSO3S1}!yZ,W!u}+~!v:,Y!s;'20!v:4ZfY!v:5DfC!v:%S21!v=24!v=3Z!v=22!#3}&<fW!t{&[!v=&Z!v=&23!#6<%!v:8i2:1l!v9$:Q1wf0Q1}Q1|!uq,BfAO2S24O1!s:$!up'!xo'!um,Z!um+5!um4[fZ!um5EfD!y%7!wO,!up1[!up1O3S2!#3N$<f3!tz&\!up&[!up'7!up9i2;1s!uj$;Q1~Q20Q21Q!xy?!#</+Pf\f[O2S28f0fXO4!u2I\!w|39O3S2:!yz0GfFO2O1!s4&]!uA&\!uA';O3O2i2<3Hss!u<$<i2=3ev!u>%=!tr1[fZO2S2<!~6+WO4!xD0FfEO2S2=O1S2>!s=$!se/]f\!t},f0!u\K]!u\3?O3S2@!u\0HfGO2S2A!u_+^!u_&]!u_'B!wz+<i2>2st!uW$>!tp-28!tP+2>O4g00PaS2C!zF$BQ1Cf]O1Q!#Ct$!wq$Dg00Q?S2E!zh&!sE$Bf3O4S2FQ!s_&!s='Q2Df3Q!st,@f\O1Q2DQ!se&!s6%1Bf4O4!sM'!s:'Q2Df4Q!tX32DQ2FfVO6!s$'!|B'BQ2DO3!w^$!sV%?Q1>Q19p-0f0g00Q[S2Gg00R8S2Hi2?1on10112?000210!s#$!#<T%2Ig00RTS2J!uo&\!#=O%!sg$S0S2K!x2I^!x23LO3S2M!x20IfHO2S2N!x2+_!x2&^!x2'OO3!tN$2pB2!|~$@3Heq!s3$@!u$$<fXf5f0O7!s4+6fOO7i2A2H5!s:$Ai2B2H!#?+$B!s+$4fTf0O6!sl$4!s8$7fS!s828f?!s825f>!s8+!t$%6f0O1!tg%!s0,!t6%f2f1f0f5f4f3O!s:%!tp%8!tV/!s~%!sr%i2C6model'!s6$Ci2D3ms!s3%Di2E!sC%!wm%Ei2F3ms!s3%Ff6!t6%!tB%O7!#FC20O!#6N&P!#6c+!#FX'2Q!#6c33f2O3S2Rg00SOQ1`O1S2!#IP&RQ1P!uK$2Q2=O!#E_7D!#9?&g00TWS2T!s8+!sc$7f6O2S2UQ2NO!#D2'1Q!#Dc$8f7O2S2VQ1f!#D],7fIO!#D]-lQ!#FF$KfJO2S2W!#D8,9fK!t;&0f:fL!#D8,;!#EJ$nQ10fN!#D3+<fNO3S2X!u@7MO3S2Y!zq&2T!sg%!vu'?O!#C}>AO3Q!vS%!#<u/R!|53T!#:'2!t<%fQ!{x&U!{x&T!#L,/!#@'?1!~+'!#C;&!up$f0Q2X!#C;%O!#C;9!v$$Z!uf,!s6$[!#C6/TO!#=E,!ui/Uf4!ui9S!ui3U!ui:R!ui&V!ui&U!uiM!uc$2Yf0Q2ZQ!#BiC2TfOO3S2\!x;,S!{u+!ub-U!s;+!xP5VfU!ue&S2_!#BJBV!#5b2`!uk+S!uk&W!uk&V!uk'S2a!un?012:Q2[f0Q2\!#=#%2T!#B7/!wp0!uF$V!uF+b!uF4WfV!x,8!#8,:W!uI3c!uI+!#A{&X!uI&W!#7s&d!x9;012;Q2]Q2^Q2_!#AvK!t$$S2ef0fT!#?@<!#MI'!v>$s!#>R+!tE$!#@}1WfVO2S2f!{x+S!#@}'!v|&!sT/YfXO2S2g!sT+!#@o=yO3S2h!tX-z!tX2!#?~/e!s_+2TO!#>G0YO!#?y&!ut$i!#?5&!#JM&!#?t$j!#?t+!s=%Q2i!#?t1XO1Q!se,!#HW&!#?t0X!sb+!tS52iQ2jfR!#?t7iO!#?t,2IQ!#?4'!vO$k!#?7%Q!#?2;22O3S2l!vM,!#KA$S2m!#>J+!#>C/T!#>C/Tf6fK!s4&A!s+$!#>7&P!#>73O!#>73=!#>73<!#>7~!s+$E!s+$F!#=],5!#=]%2PQ!#=9'2Rg00UM!#=%%n!{@&>g00VUS2oO1g00WKS2p!y_&g00XPS2qf4!}d%AQ2oO!#bh&RQ1Pf5f4O2Q2AO3S2r!wP6fFO3S2s!wO+!s6%t!sg&2VQ2WO3S2u!#=^0gQ1PfLfKO2S2vf0O6S2w!sY$1f8fKO3S2x!#=d0kQ1hf1O6S2y!sN$0f:!#<k$z!s5&;!#:&${!#=d'<!#7i$|!#=g%P!#=g+=fPO3S2}!uD7!sZ$~Q!#8H-@O!#5k%30!#=`8BO3Q!w2,!v`$Q!w$+Q2qf6O1O2S31!v~/!#8^/UQ!#5t,TQ!#5^$S3!~\%B!#829A!#;$'!#=e2!uq%33f0Q2}!#=h%Q!#=h9PO3S34!x,,!s6$5Q1]Q!#8R74!ubCX!y_3u!u;I!#=7$~f0Q34!#=7GQO3S3!#3Y'@!#<z+37!s;'C!#Y++38!uC4XfW!uC&S39!uF<Y!uF1S3:!x&25Q!#[~$!#[[&!u`>012:Q35f0Q36!#=%8!#<o'3;Q!#^-7X!wFCZ!wF3TQ!#5}&f4Q!#Z?,!tv8012;Q37Q38Q39Q3:!#<YH2<f0!#UN$TQ!#Xx&Q2TQ!#Xc$S3<!t,$!#<>7ZfYO2S3=!zN+V!#<>;!#T:+!#<5&!#W}'2TQ!#W\$!t7-!#;u/<!#;u<\O!#;u&ZO2S3>!#;u+!#T++S3?!#;u+!#T/%3>!#;9/@f[O1Q!se,!s6%1Bf5!#;u-[!sb+5!tS43>Q3?fU!#;u63>!#;u42D!#;k0!#XL'2TQ!#X$$S3@!#;S9Wf6!#;S,Wf7fNO7i2G2H!xr%G!#:/4fR!#;;1AfQ!#;q3>!#;_3=!#;_K8!#;_%!#Qb%!#=3/!#;gN!#RH-6!#;i&oQ1Fg00YMS3AQ11!s%$!#3W,!wb$6O!#G528!s8/!}>/9f8!}>C:!}>%DQ2of8!#qh'>Q1FO1g00ZKS3Bf9!z:&F!sI%g00[FS3Cg00\AS3D!t='<!#uD$f9O2O3f;g00]7S3EQ3Af8f7f5O!#s:$]oS3F!t5$9g00^HS3Gf9!t<$_>S3Hg00`6S3IO1O3!un/9!u\/>Q11!sY$`kS3Jf:g00b4S3Kf;!uF'11!tV%!sU$RQ1SQ1Pf^f]!s:+!#5n%:f\!#:q&!#Ie$g00c:S3L!uL'BfAg00d0S3M!s9&O1f>O5g00e2S3Nf<O1O2O1!sn+RQ1PfCfBO2S3OQ1Pfaf`O2S3PO!#U|3DfCO2S3QQ1Pfbfa!#sa/CfaO!#V&1PfEfDO2Q1PfcfbO2!#V,,Ef!#=0&0fFfd!#V,,GfeO!#V,&f!#?D+HffO3S3R!v&/CfeO3S3S!v,/Q!v$,2fJQ!u{/GO5Q3NfE!uv&e!zR,@fK!wt+!#?q6M!zU631!zE&MO2S3T!zH0Q3BfN!zC+MO2O3S3UQ3CQ!z<,8!z<&NO2S3VO3fPQ!z:%MfLfJO4O3Q!z5'Q3G!su$3HQ!y~'S3W!u3,N!u3&S3X!tS'1O1Q3JfOQ3KfP!#A^$Y!y}&N!#q{5p!#Pu2r!#Pu13Z!z4'fo!#Pu%s!#Pu%rO2S3[O2O1S3\O3S3]O2i2H2H!#U|$!#uG$G!#?}0!#Y#%!#;u7i2I3H1!#v1$Ii2J2H9!s2$J!#Bq5!yC$f0Q3R!#Bn%g!#Bn0fD!yM%^!y9:jf1!y90H!y9%F!y9&fO3!#Y{/l!w/+_!y<4m!#CKDn!wO%`!yO&!xh$a!yO4O!yO+!wp$S3b!yO1p!yO&OO2S3cO3f7!yO&NfMfK!yO4O!yO3d!yO,O!uF+e!yO2PQ3KfQ!t~%f!yO&O!yO6q!yO3s!yO3gO3S3!#T/%fp!yR&t!yR&sO2S3i!yR%j!#?P'!yIT!yB%!y<'!y6$3Sf0Q3^!y,$!tz&g!#Fl1!x{3kfj!x{0I!x{%G!x{&!u?$k!v[,k!v[+l!y8,m!s;+m!y84nfm!#G@'n!y;<o!#;$,!xQ$oO3S3p!y;2P!y;+!w\$S3q!y;1q!y;&PO2S3rO3S3sfp!y>&OfNf6!y>4P!y>3t!ua,P!uL+u!y>2QQ3KfR!y>%v!y>&P!t`%w!yA2r!yA3t!yA3x!#3j'q!y>&u!y>&tO2S3y!y>%z!y>e!#{r$!~p:i!~pBf0Q3k!#w2-!sd-lfk!sd0J!sd%H!sd%!#KZ/lO!#AN2nO!#AN9ofn!#3aBp!yL-P!#AN1Q3BfQ!yF+!sD%!yC0r!yC&QO2O3fq!y=&PfOfo!y=4Q!y=1!uF,QO!#@~3Q3JfRQ3KfS!#@t,Q!#3L5s!y13u!y13{!y1+9!y1&v!y1&uO2S3|!y1%}!y1_!#Nc$lQ3mQ3nQ3pQ!|b&!|G1n!v0%tQ3uQ3w!xu:uft!xu0S!xu%Q!xu%S3~Q!#cY2v!u>$40fs!#cS4ft!v=3v!v=24!#\J&!tY5wfv!tY0U!tY%S!zP'!vj$w!vj&vO2S4!#g[$43!#O_=1Pfu!}J$44frQ3~!#Ob/!#lC%DQ19!sJ%5!#N{+!#l]$f2O4S46!#N~+!s=%Q45f2!#N~/vO1Q!se,!s6%1Bf8O4S47!#PI+v!se+8!tV445Q!t8E@fu!t80!s6%1Bf9!#Pt-u!sb+9!t5Y!uG+47fo!#QG+!s$/!|^'BQ45O!#fJ9u!#~X'!#fG3fu!yA3w!yA1!y><xfw!y>0V!y>%T!y>0x!y>&wO2S48!#p>$!#~e-!#Rl/qf:fiO7i2K3H11!s;$Ki2L2H!#Q#$L!s+$H!s+$!#Rw$!#QK;fh!#R_1IfE!s82JfI!#S'3H!#S'KL!#S'%;f:f9f8f7!#S5'!{b%!#9%$J!u-S!tV%!tJ%i2M4ev!#~y%Mi2N7!$#[$!$#O$N!s+$Ci2O3eff!s3$Oi2P1n!s1$Pi2Q2f!s2%Q!s+$!#TD&@f?f>f=f<!u15!#TZ%A!#TZ-Q!#TU%!#TR25!#7b%S49!#:,+7O!#:,98f7!#:,B9!#:,,7!#:,58!#3$%F!sD&!#:,/;!#:,%8O2O3f:!#6{%!uO$!#:,38!#:,:!#Vc/!#:,+9Q3K!#VC&A!s<$!sI&RQ1qQ28!s4&!#`&0fZO3S4!#^T+!s6%;!s^&24Q1Pf_f^O2S4<O!#S;0!#SX$`f_O2S4=!#S5,Bf_O!#S503QQ3P!#S%,Df!#J:&0fEfb!#S%,F!#SC$nQ10fd!#S%+GfdO3S4>!u87cO3S4?!u8,!#T+&!vJ$J!vJ+!#R[6L!#R[>L!xK6M!xK+L!xK5!#RU&M!xK$O!xK&LfK!#RR5M!xK;M!xK9NQ3KfO!xK3!#5v/n!#5v2p!#5v8fm!#5I%q!#5I%pO2S4@O!$%N-!#Kma!#R'3!xE$f0Q4>!#R'%e!#ms9!xU$A!x;,!s6$B!#Q`/j!}s;k!#Q]Dl!v1$3TO3Q!#W[2nQ3V!#Q$,MfLfKO4S4CO3Q3WQ!#V~1Y!wM<o!wM3q!#@`2!$4;'fn!wP&r!wP&qO2S4E!#@3$F!#PBo4?f0Q4A!#p6GeO3S4G!zQ,i!#6A'H!wL,!#P1'4I!wO4lfk!#Ot&4J!wR<m!wR%aO3S4KQ!#Ua2oQ3cO3fn!#UW,LO4S4LO3S4MQ3dQ!#U/1f!wX,S4N!w[2:Q3ZO3Q3]!#Mug4Bf0Q4G!#qG8!z]+!#Y?7l!#3x6`Q3oO3Q!#RG2pQ3rO3fo!#Hq,MO4S4O!#Ht'!uv/v!zP;!xW+3g!z7+9Q!#W:`012;Q4HQ4IQ4JQ!x,%!w\+4N!$0>KtfsO2S4Pf0fp!$-g;!#SC+Q2TQ3z!$0>@sfrO2S4Q!#3Y'o!#r~;44!sK+!$05<!#N^+!tL$}!#JZ=4P!s\+!#s;1!#JW-!uh$R!#JW33O4S4S!#H64R!$02/C!#IE$!se+C!#IE,S4T!#JW+!#IH&R!#IH6RQ!t8E@ft!t80!s6%1Bf:!#JW-t!sb+:!t5Y!uG+4Tfn!#JWCRO!#JW345f!$1qB!#PR,2TQ!#Oe$!#IP9pf;!#u>,pf<fg!s4&K!s+$!#IQNf!#IQ3e!#IQ3H!#IQ3G!#IQ~!#IQR!s+$M!s+$C!s+$O!s+$P!s+$!#H~0!#H|B@!#H|,!#6&&1O!#9;&U!s;'Cf3O!#=v94f3!#=vB5!#Hk,3O!#uw$eoS4V!sj'!tb$O!$-<$RQ2UQ2v!su&!#?o1J!yI-!s3+RQ1kQ1mO!#sD1QQ1PfPfO!#s;/:!$f~$!#s;0<f;O2S4WQ1PfQfP!#s>/<!$fA'0f=fR!#G;,>fSO!#G;&T!#G;+?fTO3S4!$JE7SO3S4!$JE,!$MB&!w=$BO!#G;>D!#G;>DO2O3Q!vn,7fFfE!#Zt3ZQ2!$r>&<fY!$&H-!#<O@!#9z+!#Do2!uy$f0Q4!$JN&U!#Do9!v1$!$JN,!s6$[Q1]Q!$`I7!#D`C\!yh-E!us2]f6fF!us4[Q2?!us+ZQ!$[:,!usJ!#C7$Yf0Q4!$JXHUO3S4!$96,!$e{'4!#G],[!s;+!xc5\f[!#C7'_!v%<]!v%-FO2O3S4`!v+-^f]fGO4S4a!v/26Q2L!v/+[Q!$Y7$!v/I!#BM$[f0Q4!$Jq9Z!#34-!$0<,O!#3F4]f\!x\C^!uY-G!x\2_f^fH!$aeJ_!#N:95!#Ih%`!#Ih%_!$P_1!#BRC]Q4^Q4_Q4`Q4a!#BFH4=f0f\!u0K`!#_<92T!u1&a!u1&`!u12!#Bl44!$ez+[!#Bc;3P!#BcE!tr2a!#Mi2b!tu5b!tu&a!$OQ%4c!#C@>=!#C@:CfaO!#C@&_O2S4d!#BY+!s@$Bf5O4S4e!#BY+!s=%Q4d!$6q/@f`O1Q!se,!s6%1Bf6!#B--`!sb+6!tS44dQ4efZ!#AO7dO!#e$9`!#e$<!v|;b!v|3f!v|5c!v|&b!v|'g!#B3=\f7!#B3,\f8fS!s4&!#?w$!#As6V!#AO1GfU!s82Af@!#As3?!#AsK7!#As%!#Ak+!tN%!#ASR!#A;0!#A'28!$d#&9Q!$8U3!#bo3!wv$5!#6W$h!#\I1f6O3S4i!#WE'5f4f2O4O3!sm'!#[q+6Q3Kf7!#4w&11!sy%!sK$R!#@:%TfS!t5%j!x}-f6fR!xW+!xT$g00foS4kg00glS4lf=f:O2O1f8!s+$R!s|,Pf>f=O2S4mQ2fO3S4n!#AX0qQ2ef0O6S4!#D+$1f>fWO3S4p!#AX0SQ2gf1O6S4q!sN$0f@fYO3S4!$Oo$0fA!#c#$s!#AR'Bf[O3S4t!#AU%\!#AU+Cf\O3S4u!uY/?!sT%!$~C-PQ4kQ4lf2fC!uL$A!s+$[!#9H+@fFO!#<%&w!wy,4!wy+FO2S4xO3S4y!w|15fGO3S4zfH!w|&FfEfC!w|%w!w|2GQ3K!#|;$S4{!x#&F!#yF5b!}d3d!}d3|!#9c'a!}c&e!}c&d!}c'}O3S4~O2S50!#<vH!#Bt9!wC%51f0Q4u!#Bw%]!$3m1@!wM$52!w96`fD!w3$BO!$<c%S5!$3[0b!w&+GO2S54O3S55!w&1cfHO3S56f4!w&&GfFfD!w&$!x-+G!x-'57!w<2HQ3KfI!w<$58!w<&G!w<6c!w<3e!w<25!#Fn+b!w<&f!w<&e!w<&5:O3O2S5;!w9O!#D:$vf0Q52!$1g-]!#D41!vu/afE!vo$!{6%]O3S5!#Ag,a!v'+=!w/,c!w/+HO2S5>O3S5?!w/1dfIO3S5@fc!w/&HfGf3!w/1H!t&+A!w/2IQ3KfJ!w/%B!w/&HO2O3S5C!w22d!w23f!w23!#do+c!w2&g!w2&f!w2'EO3S5F!#E=O53f0Q5<!$%-/!vo%b!%$L$!zl%!#ET/b!ug+!#d^'Cfd!vk+I!uX%H!vh1efJO3S5Ifd!vh&IfHfb!vh1IO!#FC,!ve,JQ3KfK!#8&,I!zk6e!v_3g!v_3!#R;'!#Ef'h!v_&g!v_'KO3S5L!#ElI5=Q!yE%!y52a!uK$5AQ5C!vu6gfK!vu$I!t@%MQ!$+h2hfgO2S5Nfe!$+h5f!u\3h!u\3O!#:l0!tD&ifM!tD$!tJ$!ut&i!ut&hO2S5P!t]%Q!$+S@gffO2S5RfdQ5MO4Q1i!x$$9!s+$>!s/$9f0f0fN!%$f4i2R1!%+$$RS5S!yB&MO2S5T!s3&!t&$U!#D0%5TQ1CfhO1Q5U!#ES+!s6$Tf4O4fa!#D;'9fM!$Bx$nQ19fg!tU$!zU'j!zU+0O2S5V!#tm2kf1O3fj!#h<,h!zR%!w=0i!w=3k!w=3W!w=8lf!vv$fN!w=-l!w=&kO2S5X!w=%Y!#Ly2i2S2x!#9m$S!uC,i!uC+!y9$Z!uC3jfhO3fi!#mT,g!$Qj%heS5[!uj,ifj!ub%fefcfbfaf`f0O=!ul&3AfOg00jFQ3Hg00kDO!#G\$_!vx$:Q12Q13Q!%O%&!uQ%!sE+9!uH%\Q5\Q1Zg00l8!sF-g00m0O2O1O6S5]O3S5^!w1'1fN!v8&jO2S5_!vo&!wH&h!w3,O2O2!tx,PQ!sn%`!sn,OQ5XO3S5a!x12!sg,!xM2j!xM3l!xM3b!xM8mfQ!xM$O!xM-m!u;&lO2S5c!v'%d!#JE$!u$&R!u$&eQ1nQ3AQ5]Q3A!|v1pfoO2!#zQ&!t;&pf!vW$fR!v]$4!$Ce1foO3S5f!$:9'1fT!$:9%!#6J0UQ3Kf2!#6J,T!#6J-1fVQ3[O3S5g!v>/p!v%/h!v]%!$I9&!tr0tf4!tr$V!v/$!#p|'!%N]$!#q&&8!#3f,O!un1ofnO2fl!sz0oQ5]!s{$Q!uo7pfnO3S5i!#s7&Q5]fSfm!up6TQ3KQ5]O1S5j!ut+S!ut1UQ4EO3S5k!ut/o!yP35gQ5h!uz=!t~'!u{/!#I0%1fXQ3y!#4Y%1Q3|!s+$!uF/wfuO3S5lfv!uF,0ft!#Ge$U!uI22Q5!|:$m!uD&[!#Lb'!u1&w!u1,!{Y2x!{Y3z!{Y3n!{Y8{!uT'!s+$S5!$US&{!{]&zO2S5p!sB%q!xm8!%+Z-C!us1vftO3S5rfu!us+Q3|fs!#>d/Q4!t'$s!#>h5Q48Q!xK-Z!v,3v!v,/!#E,'!s;'!s6,!zQ/{!uI%tf0Q5o!z<3|fzO3f{!t|,!u{%{O2S5uf1O4O3S5v!wA22!wA3|!wA3w!wA8}!wA'_!#3u,}!tA&|O2S5x!w>%y!#9D1!#y$7zfyO2S5z!ut,!t9-z!t9'\!}&7{fyO3fz!ul,5!#3#+!uh${!#Z4&@Q5uO1S5!s4%=Q1?f0!w~$!t`$?S5}f4!#:p$Q1XO2S5~g00mOS60!ve'6!#mA&?Q5~!#EL$62!t,&5~!#?^'p-0f0Q2HQ2G!%AH:Q2JQ1Bf0O6S63!#[`N}O!#aR8!vO/~!vO'`!wb-~!wb&}!#aj+!#[r1!#Yb-<fwf0f:!#Z2'!#E=$!#[r/fYf0f5f@f4O9!sJ%f1f0O2n200!ub$101!uk0!sj/!t4'Sf0f7f4f8!sj31!sj4i2T1a!tw$T!si-BfN!%&7$O8i2U2Hx!sH$U!t,&cf6f[!#^#C^!#^#3A!#^#3D!#^#3C!#^#~!#^#7!#xT$!$Bl%!s+$!#xZ$S!s+$!#^?&!#xL:<!#^G3!z$'!#L`&!%ba'64Q1E!|u17f5O3f6!#=g%4!%b3%3Q64!#8U15Q3K!%%3$!$@R4kQ1PfR!$Sk$S65Q34Q35!sC'Pf=f<O2S66Q1PfU!#>J$S67!#]]/4mQ1PfVfU!#e&$S6!$}y$1f=fUO3S69!#]c0qQ2ff1O6S6!$AV$0f?fWO3S6!$AU$0f@fXO3S6<!#]c'AfYO3S6=!#]c%Z!#]c+BfZO3S6!$@O7!sZ$!$@O,Y!#8q,fE!vu+@!s;'!#]R-EO2S6AO3S6B!#]R2FO3fG!w9&E!%Y~%3S6CQ!sp&!w<,FQ3K!$aB$!$:t;`Q!#gl+f_Q!#gU$S6D!#PmB!#\m?!vM&Ef0Q6!$>W&[Q11Q4:Q4;!#\8/`O1Q4xO3S6F!u^1afGO3!#\''F!%Yo$S6GO3S6H!#`514{!uV<a!#6%2c!#:h16I!uu+`!#5k%d!#5k%c!%AV'6J!#xxU6?f0Q4:!#xxG[O3S6K!y4,_!y4+L!vJ,aO1Q5!xZ$M!vJ1bfHO3fa!#_O,EO4S6NO3S6OQ!#_C058!$<>,6P!vM26Q4|O3Q4~!#xWP;f0Q6K!#xW8`!uA+Q!uA,bO1Q5>O3S6R!#am2IO3fb!#WR,FO4S6SO3S6TQ!#]U05B!$;aC!#a5,5Q!#`w$!uNC012;Q6LQ6MQ!v[%6P!$;=KffeO2S6Uf0fb!#v2;!#^e+Q2TQ5EO!$;=?efdO2S6V!#3\'a!#wX;5R!sK+!#wX<5!$/g-Q5K!#YD=6U!s\+2T!#YA-5SQ!#X`'!ug$W!#X`/gO1Q6W!#X`+g!#X`$5O4f`!#X`/!${|&9ff!#X`/iO1Q!#XV4jf1O3fiQ4O!x]<!~J2j!~J3X!ur/!~K%kQ5_O2O1S6!#X03!#<5$!te,!#[0$!te3ifgO3fhQ4LO3Q!#Wh+jfhfi!$Cb$fd!#Wf%_!#Wh&!#VQ6iO2S6!$zQ&!}E&M!#CZ,2S6[!#OC%!#VG0!#W,1N!ug/\!#VG2!xv,W!xv0Y!#Oi%!#UI1!u`0ofm!$I0,0fSfR!#Q{9f1!#9k81fUQ4@O3S6]!u%/T!u%/^!u%<4!|G0!$M_$S6_!#Tl6012O!u31nflO3S6`fm!#Ql+RfQ!u76S!#N_%!u35T!wq&oO2S6a!w=1S!u:/b!u:%6]Q6^Q6_!#Sa'WQ3[O!#Sa'i!#Sa3ufsO3ft!#S^-X!#S^55m!#A|1!tR&[!tR/c!|2Ix!|23d!|25y!un&xO2S6e!|<%f!#S@RtfrO3S6gfs!#S@,ifW!#S@03yO!#k#6Q3|!w\4!un,Z!u6,!#S;>!t]0yfwO3fx!tZ,6ef0!#e-4!vU;y!#N09!vR+z!vR&yO2S6h!vR%i!#3h-012!#=]1xfvO3S6jfw!td,4!%@9'!tj%!#Qk&6eO1Q5}f3Q5~Q!#QB$xO2O6Q62Q!#PJA!#Y,,2TQ!#XQ$!#O[8f[f0!%<-'!#OS6X!#OS^fSf0f4f9!#P[&!#OK<!#OF96f5O8!#O@/b!$-O/bf8fY!#ONC\!#ON3[!#ON3C!#ON3B!#ON~!#ON=!#OH<!#OF8;!#OF;9Q49Q!$-N$!$->13!#Jo$!%+f,5O!#K^&3O2S6l!}h'g00nRS6m!%A$+!$-8/g00oIS6nQ1;f7!|P%g00ofS6of6Q1Yf8!|T3!$-h2f=f9O!#gy$3Q4nQ4oQ4pQ4qQ4rQ4sf0Q!$,70!$,'/Q!tG%@!}q&6of?Q1YfA!tB4[O3S6!&0N02!$%2%[!$+A$!$+o$4zfHQ6G!#4],!$,X$!v7$DO2S6q!sB+6m!$$l'Q!$'S[!$'G?!uU&A!uU,@Q!&9i&!uU0\O3S6r!uU0`!$#j%!sA$sQ1]Q!$'E$56f4Q6N!uX/GO1Q6A!uN/!$#3&Q!$%hU6pf0Q6r!#Gw-!u=%B!u=,AQ1YfC!#6^4!zw'!u>-a!$-#%]O3S6t!#{51!#JS$u!uA,H!#Pz'v!uD,!#}g&S6!%1s26!#Hx$!$$<Q6sf0Q6t!#|E-fb!$+#$Q1<Q5GQ!$#]$!$#M1GO!$#M354!w</!$oW+T!xs5J!v\,IQ1Y!$#p&!v\,S6x!#Ip$!#~yQ6uQ6vQ6w!ww5I!tA,HQ1Y!$+r$!tA1y!wz,!#Kj+Nf0fd!#Kd3!sz%K!sz,JQ1YfL!sz5zQ!#~}2fifL!v|$!#~X3=!#M206yfcO!&,$0h!$#T$S6{!#M`0!s|$hO2Q6z!#Ma5!t{%L!t{,KQ1YfM!zp5!#>q0i!#BH2|!u?2j!$%8$!s4'Q6Z!tk%!$by>5NQ6xQ6{!$$x>O!#h>9R!#4i%NO2S6~Q5Z!#O+%6~!#NC'Z!#O++iO1Q6~f5O4fb!#O+,NfgO!#O+&h!#O+/k!#O+7lf1O3fk!{a&!&AX$4!{=:O!w%,NQ1Y!%IL$!w%0!#{<2fm!$$]$Q5d!#O4B!$&U+hO!$xA3kfiO3fj!#Pz$!#O;+lfjfk!u'%fffd!$$#%!#O;&`!s+$aQ6\!#~>0Q!#|<$70!#Jh+PQ5!$zm&!#3t%O!uN-2!v+8P!v+,OQ1Y!%6Y$!z/?m!#Ez9!vH%n!#zL$!s4'!#F,%mO2S71!#lz+!u9&S!u9$!#P%2!#}c,0fTfS!x7'5kQ!#O,5!u<%U!u<,TQ!%zN4O3Q!%N6+!tj&s!#zF&\O3O2S7!#K=-!#OR,!#|P2R!yn/1fTQ4@O3Q!#NZ&!tr$Q72!#NZ-iO!#NZ'yQ1!$Sq/0!u5&X!u5,WQ1Yf0!w&5!u&$v!$%A$!#tF$!#{r01fY!#8;02!zH+YO2S7!wo'?Q6m!$dc0!yA&\!t>,!w%8]!tr,\Q1Y!$dk&!|E/!#|$1f{f5!|E%!#{WA!#42'C!v;/4!tG&W!tG,VQ1YQ3!#M<43z!v1&!#|02X!v2-5sQ2k!u|-Q48O1S74!v$%6c!#{`H5t!te&0!v-1Q5pO1S75!v23qO4Q!#{P2!sh&2!sh,^!sh$xO1S76!sh3!#{[+5yQ5yO3S77O!#{,4M!ts/z!t1%!u>,!t7'[Q1YQ6h!v`46iO4Q!#z^'!#zV1!y\$^O2!#z]&f4Q5~Q!#z@1!sK$!%_L%|!w$&5x!#P^$4Q5~g010\S78!#}K%!#Pc?!u3:`Q1!&OT&~O2S79!#4ZB~!#4Z>p+01@Q7!$6v$7:Q7:!#Qj5H!#Qp-!s+$<f\f0!#N0,!#Qx5!sN&Xf0f<f4f?f>O:!sR%!#R$G8fTf0f4!#S$&!#QxOO!#Qx7d!#Qx/df8!#zHW]!#zH~!#zHVi2V4cod!&Yl$V!s+$!#R-B!#zPT!#R0&!#Qp'6mf5O1Q6lO3Q65!~556!zD+f5Q1Y!$YS&!zC,fP!#5~1<!$Xq%PO3Q67Q68Q69Q6:Q6;Q6<f0Q!#xq0!#xe0!tB%?!tB,>Q1Yf@!tB4YO3S7;!tE02!$Wd%YO3Q6@Q6BQ6C!uZ,E!#96'CO2S7<!#8e2f_Q!$dw+f^Q!$d`,!#L<:!%~P6!#wv5!uT4@!uT,!#Ss9ZO3S7=!uT0^!#Ss%!sA$>Q1]Q6FQ6H!uW,FO1Q6qO3Q!#z6%!u+D!t~$7;f0Q7=!#L%4A!ts,!#S98!yi,!tt-_!#S:%[O3S7?!#s$+!tt+!#S0&S7@!wF25Q6IO3Q!#y<'!u6>012:Q7>f0Q7?!#Kq/`!$Q\+6QQ6RQ6T!tI,!#R8&!#:[7H!ue,GQ1Y!$Xe$!ue/S7AQ!$\L,4Q4}!y7A!#uy07@!w%5G!tB,FQ1Y!$^?$!tB1B!#=I56Vf0!#u7$!u>6I!sz,!#Q$97C!#x?,!vV&ffJ!#@h$:O!#vf?dfcO2Q7Bf`!#P21e!$Q~%7D!#P206UQ7C!#P+;J!t{,!#T@8!#xU-!t7%!$S=%!#x`4!#w:/VQ7AQ7D!#OV>M!#OVALO2S7E!s3&dO2S7!&Ug&7EQ1CffO1Q7F!#O`+!s6$Ef4O4f_!#O`,LfdO!#O`&e!#O`/h!#O`7if1!#v#+!vR7M!vR,LQ1YfN!#A24!#S94!$Q-$!#S&,!#OU9!#z3$!tb3hffO3fgQ4C!#ON/ifgfh!%?B$fc!#wa%^!$PM0N!#M$%!#J}&MQ5!#8{&!~T&L!u1-!#Ov%5^Q6[!ur8N!ur,MQ1Y!%II&!ur/X!ur2k!$NS%6!#wb&70!#N_2!#uE+f0!#uD+!u%'S!#C$%nO2O3S7G!u3/!$#1'O3S7HO!#O28!&ME+fRQ!&P/8!#Cl0o!#Cl>fpfT!#QH,pQ6a!#Q>&S7I!#OZ8!x8,mfkO3fl!#M}+QfP!ue1RQ7!#s>1Q!wh/Q1TQ7GQ7HQ7If0Q6]!#Oq%4E!#Oq1Q!ut&!&oi+fU!#Oq>s!#Oq-!#uV/f1!#uU/6mf2O1!&Eh%!tt,Y!sz,!wL8Z!tV,YQ1Y!&Aw&!tV-!%dZ2fw!$Q{$Q!%cx'!vy'G!|Q-!#OO41PfrfqO2!tG&U!tG,TQ1YQ4E!tH5F!$H$2sfqO3fr!#Ob,[fV!u{0Q3!$[K+V!$LN2X!v'/!$LNIwfv!u&+0!vK1Q42!u&53!wq&!#w/1!$L[$Q!#P->1V!#Nu%e!}u5!#|F+6fQ!#|,'!#P$<!#Vq&!uR,!t1'XQ1YQ3|!t143}!#Vm5Q4!sK,!#y8+74Q!#PE,2D!#P>'3Q5~Q!#Oa$wO2!#PE-!&8H$!#9j9g011_Q18g012BQ18Q1WO2g012h!s3'O3i2W1b!#:9/12W!#:9%!tE$!&9>%1=!$MC$!$wR'!s3$\!u2&9Q1X!s+$!xP/|f{!xP'!vM50Q1Y!$Nc$7J!}W8|Q5u!#=y$K!#=d8!sz51Q!#UT8!#UF'<i2X3sig!uT$X!#W<5!sz4Q1XQ!#W;7g013[!tbE!sf$J!#6~@{!yJ1S7!%6~'Q7KQ7KO3g0146S7M!t;+7LO2Q7M!sI%O2O!#O=$<f]!#RW$i2Y4H!u^'Y!#PG-2!#P/&!#Sk&Yf0f3f2!#T;/!sH1V!#T5%>!$#5O8fR!#T3[M!$OM&!#T3/a!&?{/af7fX!s4&!&?u6!$##2A!$##37!$##_!&?ubX!s+$!#~}c!%HY3DQ19f1!#jZ44f2O3f!y`$PS7NQ3AO1O3Q2rQ2sQ2tQ2uQ2wQ2xQ2yQ2zQ2{f0Q!&R{02}Q!&RX$30!tB,!$LJ+@!tB55fAO3fBQ!t=,!#N@0TQ2`O3Q!&c-@!#73%!#RP+!&Qn5!$Pk%!$KH,V!tf+A!tf5WfBO3f4!tf-3!tOD!&Q6J36Q!&Po3!tV$B!#CV$!#AW1XfCO3fW!tY,S7!$I424!&ba%t!vD?!&PI;3;!t[,XO1Q7<!v+3YfDO3fX!wl1!&bH&f3!&bG-!#Q$637Q7OQ7!$GuI3=f0fVO4Q2m!sl$!#O\4!&d<,U!$G;;!'#6,0O4Q!&PP/!#NW-3!%>h1!#N\;!$`L:RQ4xQ7!%XQ&4xQ!%Hj%73!#NH+[O1Q4xf3O4fT!#NH,F!$Uq$nQ19fZ!#NH/]!#NH7^f1O3f]!wN2!&{6&2T!%HY-!#YJ$!#Me3!&P5$!t#3]f[O3f\!t#-2KQ3@g015H!tK,\f]fXfVfUfTfSf0O:O!&{8$!#5%$BfG!#f4+!#7;,V!&de/Vf6fM!#5a/!#75&!&P+27!&P+38!&P+_!&deZ!#6m0!#6c-6i2Z2msi2[5modeli2\2x8n10412012:12;!#:h$;7112Z12[12D12C0!s#'5!s=&!s7+6!s73000A!sb+Q12P12O12C12N12=0!s#=@!s[8!sX?8!sX,!s@2<!s@+\!tL>;!sL5!sI3!so6=12V!sL2!so712X!sI/6!sI,!s:+Q1R!#3S+!$W,$Rf2Q1q!#KN02f!'#8&<!s2'!#6I/?!#BY2A!#RY8f>!#E[%B!#T;%A!%MT/!#NV$!s+-012;!s+$!#ne$0Q4W!&UZ$f0Q7MQ1RQ66!#C7%!tX&:!#CF&!&S3$!{0-<i2]2Hc!s2$]i2^3Hok!s3$^i2_2H!#CZ$_i2`3Hno!s3$`i2a4Hsv!sZ%ai2b2Hd!s2$bi2c2Hh!s2$!sD%>!s+$=!s+$\!s+$[!s+$Zo").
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
  ltac2:(KReplay.run1z (kr_t_CatSim ()) [] "#&-Rp%1p%2p%3p%4p%5p%6p'2g0048S10g016oO1g0000g001mS11g002PS12g002nS13Q!s%1g003SS14O1O1S15O1S16O1!s4%7O1S18O1S19g0017Q19!s%$0Q11Q12Q!sP%S1:O1S1;g00m0S1<g017nf3f2f4O3g00EQS1=g006DS1>g006^S1?g019CS1@O1g01:;S1Ag01;3S1Bf5O1f4O2g00;6S1CQ1@g01;gS1Df3O1O2O3Q1=Q!sq$?AS1Eg00AYS1Ff3!up$BSS1GO3Q1>Q1Eg01<_S1Hf5!sB$A9S1IO3O2!sD$9g01=^S1J!tA$5!sZ$g00;XS1Kg00<6S1LQ18f8!t[$<`S1MQ!v2%N!t-&9g00=>S1Of:g00><S1PO2f7!sD&?Q1;O1S1Qg01>WS1Rf;Q1Of;g00@ZS1SQ1PO1O2!s:$Q1SQ!s8'1S1T!u]%CQ1;f6!s2%!uE%0?aS1UQ1Of<Q!sh-LQ18!s;&TO2O2O2Q1IO3g01?\S1Vf8!w-$A6S1W!s]'f8O2Q1Wf9g01APS1XQ1:f:!sa%>g01B0S1Yg01C:S1Zg00\AS1[fAf@f?O3Q1JQ1Of@Q1PO2O1!s2&!t^'S1\!s8&TO2S1]g01DFS1^g00ElS1_g00LFS1`!yc$<O2S1ag00NjS1b!s9%Q1\f:O4g00HnS1cQ1aO1S1d!ye$jFS1eg01EAS1fQ1:g01F9S1g!u5$f;O3S1hO2Q1cQ!t/&;O2S1iO1S1j!s<-9O2S1kO1S1lQ1lQ1cg00l8S1mO1Q1dO6O2f>O6g01FXS1nf>g01GbS1o!t@$04XS1pg01H>S1qf<O1Q1hO4O2O3pB1000!s+Mf0!yB'@O1Q1AQ1Bf7O1f6O2!xn$@Q1Df5!{^/Q1EQ1Ff6O1Q!{O,Q1Hf8O1Q!{E'!sO-7!sO49!sO&!{&%Q1Jf9O1f9!s7&K!ye%f<O2Q!{P,Q1Of>!x]$f;!s:&QQ1Rf?Q1Of?!zJ/!s5$!{#/:!{#,Q1UQ1\!zn']!zg+Q1V!vd%!z],!tM$Wf=Q!zX%>!zX&Q1YQ1ZQ1[fEfDfC!zI+D!zI-D!zI/r!s8&TO2Q1^Q1_Q1aQ!z#,rf>O4Q1dO3Q1eQ!yh$Q!yc%>f?O3S1sO2Q1jQ!y='Q!y8/BO6Q1nfBQ!y-$Q1pQ1qf!x6$s!x|`!w~$9!w~4<!w~4<!vG$!w~1?!w~4A!w~%>!w~/BQ1OfB!w~1B!w~1=!w~2OfC!#3z6C!#3z0Q1Vf?!x91!t`$Wf@!x9&AO2O2g00OgS1t!tq$?Q1:O1!uy%S1ug01I4S1vfGO1Q1u!u'%g01J8S1wf0Q1OfH!xQ/x!s8&TO2S1y!u6+CO2S1zO3i201opB0120Q1t!uv&GQ1OfG!sl/{!s8&!sl$|O3!sO$>Q1Qf0Q1zO3!sh%f4Q1wQ!tj'{Q1|O3g01K5fG!s5'O6g01L\S1}Q1[fHfGfFO3O1S1~g01MQ!s8+6!wT'wQ1~!sc'!u2&BO2!s~$O0Q!sm%IfHfGO3O1Q1xQ1yfCf0O5!xf%g01PAS20!v}&C!{m%!we%y!sn&PaQ1OfI!uT%21O1Q1=g01R0S22g01RLS23!sZ&21O2S24O!s>$jS25Q24g01SFS26!x$%1T?S27Q1WfD!tB&EO2S28O2Q22Q20fDO1Q20Q28O1S29O2S2:g01TfS2;!}'$KQ1W!sG$2g01UKS2<fD!s^&g0146S2=Q1K!s8&O2Q28Q29Q!s;&9O2O<f3O4Q2:Q!tU$!z#+E!tP%1MQ14!tQ$fE!xJ$2>Q!tH4Q2!#<0'!sW,!t0$!s4&O2S2?fE!sl&!tL'!sy&O<f5O4Q2>g01UmS2@fFO1!s|$3Q20fF!u,%!{X'HO2S2A!sG-Q2A!|S%=!s9&!|\+N!wi&BO2S2CO2Q25Q2CQ26!uQ&!sN'O!sN&DO2S2Eg01VRS2FO2f4!sx3P!sP&GO2S2!tX$IQ25!sF,Q!sF&JO2S2K!t8%1K!s%'_g01WSS2Lg01X?S2Mg01XkS2N!z7%YT!s-%Z=!s-&^!vZ&g01[<S2O!sk$!t-$PO3S2QQ!s`$Q!s?&!#3T'!s6&PO2S2RO3S2S!zu$[eS2!sc$UQ1cQ2LO1O3Q10!s0$g01\QS2V!su$V!tM%\oS2WQ1Kf3O2S2Xf2g01]MS2YQ1KO1O4S2Zf1Q!s5-[g01]kS2\!s8$g01^IS2]g01^mS2^!s;'_XS2_g01`7S2`Q2`g01`WS2ag01a7S2bQ!sQ&Q2_Q!sG$Q!sB%[S2c!tg%bFS2d!uY$5O2S2eg01biS2fQ!s<&4O2S2gO4g01cPS2hO7g0087S2iQ2`O1Q2]!t27Q!tI9Q!tD$Q!t4$d0S2j!t4'3!{?+kO4Q2hO7S2lQ!t2+!ss@gQ2jQ!s^-mO8O8g01dW!s\,aO2S2ng01e9f0f2!|B$EQ1I!#=P%Eg01ekf0f!#8z&dg01fW!t,$3f1O3O4S2oi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#7a$6!{<->Q1Kf2f0O3Q22f3f2O2S2pQ22f2!yQ%q!#=21124!s+$5!s+$6f0Q!#6n'NO2O1S2rQ2F!|c,S!{[&sO2S2tf:f>O5i277__arith!u1$7i282H0!tk$8i291H!s1$9f1f0O2n20010!s#$12!s/&i2:5cstr0!sf$:i2;4cstr!s4$;i2<3Hn!sA%<!s+%!#38/J!#=>%Q2F!}U$g6Q1Of!};-S2u!s8&!u1$v!v=$!w~'h<S2wg01hZS2xQ2uQ2v!#9^$GO3Q1tQ19fIQ19!#C$&?Q1@!s/$AQ1BfKO1Q1Jf0!#5J$@Q1Yf0!y0$YQ1Ff0!|r$i_S2y!#C$6OfO!tr/zfI!#C79IfJO3S2{O2S2|!#C::S2}g00_>S2~g01jiS30O1fM!sL$pO1O4!tf&2wQ2xQ2zQ2D!xN$31g01k]S32!u/+Q2!#:N$lgS33!sQ%Q2}fMQ2yQ!t4$>[S34Q18Q23O2S35!t5/O5!t7,1U!sd$E!t7%6!sf%Q2~g00`6S37!to1S38!sa-HfMO1!tU$n7S39!tO$O2S3:!sJ%g01oKS3;!zj%g01okS3<!#?:%PfOfNO3S3=O1!ua&3O2Q1PO2Q38g00YMS3!x>$2}Q10Q1iQ1Yf4!s1$kQ1Yf3!s1,2!s1$mQ1Yf1!tI'20lS3?g021JS3@!#<T'!#E}$5O2S3AO2S3BQ3@Q3A!|`+Q!to+VfUfT!#A'$OfU!xt-3C!s8&TO2S3DO3S3!v\$!#E\$!tL&1gS3Ff0!yg33Cg0234S3GQ3AO1S3H!yf&O2S3IQ1nfS!#IF/6O1!yw%Q3HQ3EO3O4O2g023TS3Jn!}Z'20100Q!s76i2=:eff_copiesi2>2m0i2?1ln10112=!sQ%2012>12?!sW$@!sW$unmapsi2A1p!sQ%@!sQ,A!sQ'B9eff_zeros!sK%B!sK6C!sv$write!sL&C!sL1i2D3effi2E3reti2F7copyinsn0112D00016112E12C12B12@12=12F!ub01!s4X0!sB3S3KQ!~f;P!xp/LfJ!~f:JfK!x;%M!~c<3NQ2~Q!~Y$N!|h/O!~\03LQ2G!}K%PQ!~W+!}g%3LQ2H!sB%QQ2yQ!sx&7!sx3R!s\&3?!s_$FQ2GO1S3SO1Q!}L'!{V,QfPfO!{V$!tI%3S3T!}G&O2S3Ug024^Q1dfNf1f0Q3NO5S3V!t0'SQ33!s_%Q3NfN!#\o$!{q%67g00H;S3WfNO1f!v_$X!uF+g026lf0f1!tX,RfQfPO3S3Y!}3%Q!wA/ZQ2JO3S3[O3O1S3\Q!#5k/JO1S3]!x393ZfK!w|:KfLO3S3^!#Su<S3_!sX&3[O2S3`g0286S3ag028mS3bQ1BfO!#9a$4O1g029ef2g02:]Q18f1Q3`O3S3cO2S3dO3g02;BS3eg02<8S3fQ3WfOO1!sX$<jS3g!v0%[O3O3fOO2S3hO2S3i!xL,g02=`S3j!u\5!xG'!tv$k!uh&S3lQ3_Q3`Q!sk-5!|%?Q32i2G1xi2H4data!}s%G00021112H00S3mO5Q3m!}3[!yR'!{F-3QQ!zt'g02?2S3nf0!{S$S3o!{Q+g02@:!{S3p!si'U!si+!zU=Q!z@+!yD%!v9&aQ!x76@o!w]$Agf0Q3[f1!~>%qO3Q3eQ!x%-Q3gf0!y;%f0O2!x+0rO2S3s!#>#,3jQ!wX,s!wX;Q32!w=7tO5Q3t!#5Xh!wKA!vl$V!vlN!}F-!vxEBof2Q!{z%uO3Q!{J%v!vD;v!zvL!vR7wO5Q3w!vD\!#8e:N!#4J-xf!#=e&S3y!#3j2HfIO3S3z!#3j:S3{O2S3|!#8k'L!{D/}!#6/-Cgf0O1O1!w2-!s2/6Q38Q3:!uF?!s41S3~!t,+f0O1Q!#:&'!y,0!xm3!}E%35!}>/!#E1'!y[/!u'$DdQ1B!#8P$Q1!#\<$39!so$O2Q1?g02E`!~U%FVg02GPS40!#9#&!sn/HFf0Q2KO2!uv/2wQ3;Q3kg02IDQ2JO1!sF0g02J?!uP%>!tk$_!#E%P0!xe$!#JW'g02K=g02LEf5O2Q1nfU!ux+2Q!#7:41OfW!y>-41!#<j2XfWfV!v1$41!sT&TO2S42O3S43O2!#:U'!zA441fQ!#:s9QfR!#Gy$!#:p8Q42g02MKS44g02NDS45Q40fUO1f8g02O>S46f6Q!tM$3fUO2!}58!}#$!ug7Y!ug/7!ug3ZfYfX!ug%7!sT&!ug$8O3S49!ug@7fS!ug:SfT!ugA8Q44Q!u]%WO1f:Q46f8Q!t>$3fW!uX/S4:i2I;!#Gb%yin!#F:%I!|]%21!#F`%4:!#Gp01!#Gp%!s>'@!sV:B!s>:C!s>1!#G%?I!#5u+2J!uP,!#:&$46f0Q3[!uP$O!x&:!~tBQ32i2J2st!#6M1J00!#6EZ!sB1S4;!#3}?!#3t74Q18g02P8Q2GO1O2!#4'0!t=A<Q!#6F,Q1UQ3Z!#3P&!#:H$!#Gl&O!sz,g02Q5f2f1f0g02RH!tw$1G!sa$JQ3YQ3_fOO!#6k1S4=!#73-g02SBS4>Q1Jf2O1f0!#T_%3=!#S9$7!sd1!#5,-g02TV!#67'f0O3O1S4?!sI2UO!#8_$S4@!#7b9!#=i-?g02VC!w8%ng02W;!s2$2HO2O2S4AQ!#B&,g02X0!#Il14B!sE'!#>O60!#{+&@O2O1S4C!#6/$YGS4D!u?&Q1Jf3!uF%Q3T!#9%+!#>o/f0fOO2S4E!#>N9!s?-!{;2S4F!zz$K4fds'!z|2K00S4GO5Q4G!{+X!{:B!sB1i2L1fi2M2chi2N6offseti2O3offi2P2ski2Q2idi2R1wi2S2rdi2T2wri2U4sidei2V3ctxi2W6familyi2X2af!~v$L000>1112M!#35%N!s-&O!s-3011112P2112Q12R2112S12T013!s8%U12J1112V1012W!sM&X!#A&;M!#8%-HfG!#759GfHO3S4I!#Mk=4J!#@|'K!#@|,4K!w{2L01Q1nfK!#Xj/IO1Q4IO4O2S4LO3i2Y1bpB012Y!#aJFf0!#aE,3K!|EF!#G0tf4Q3d!#Fw&4M!{O;M!#7dH!#Fw84NO5Q4N!{D[!v3CoQ!#N7rf4Q!#Ms$rO2S4O!v3;O!v3;!u}:PO5Q4P!~Qi!y@~!y@>!#M9'4Q!v3;Q!y@`RO5Q4R!v3\3}Q3~Q4;Q!#<V$!#;I0Q4>f2!#;?L!#;$-!#:rF!#:S0Q!#:@?4C!sX$!#:'&f3!#9~+4F!v95K00S4SO5Q4S!yTi!sBB!#8#~!#8#%!#6^74L!$,=%!#6=$!$7{&!$7m&H!#pN$!s='!#6T/f0!#6H~!#6HGN!#6H-T!|-;T!|-`UO5Q4U!|-\!v3B!#6HuN!#6H-V!v3;V!#6HQWO5Q4W!{ri!y@~!y@>!#6H+X!v3;X!y@`YO5Q4Y!v3\!#6HCL!#6H~!#6H\M!#6HEZO5Q4Z!yTi!sBB!#6H~!#6HG!$=I$EQ1G!s+$!#62$E!#6#$4K!vw&!#rM$4H!#H$%TO2S4[!#]t01FQ4[O1S4\Q33Q4HQ4[Q4JfKQ2yQ4JQ35!#Gd-!#}s14H!$&d%!s{$2S4]!#RL$!#HI%7!#HI2^!sd-HfK!#bE$9!t=$O2S4_!x}'!#sF3NfMfL!#QU$`!tr%O3S4a!#}j&4^!#_b%4J!#}eTQ3?Q!#}A=TfSfR!#}A&S!#Kd-bQ2sO3S4c!#}70Q!#}264bQ!#|},Q1nfQ!#K6/O!#|z-4c!#|z$Q!#|uF!y:%!#|\4!s>%!#|I4!s>%B!s>:!#|-1!#{mNS4d!s73e!s73f!s73g!}'?!#>u2!{S932Q!sm3!s_-g02ZVQ1OfL!{e&h!$AQ$fF!$4T%GO2S4i!$C$'FO1Q20Q4iO1S4jO2S4k!$AY7fF!sT+!$A6&!$@j$4iQ4j!s;&4j!$AG'4k!$Bq1G!$Bq3G!ym%l!$BqI?fG!s\&!tQ,!si$O<f7O4Q4lQ2@fHO!$B\,!#BF$!$B\'JO2S4m!sG-Q4mO1S4nO!$B_$IQ25Q2H!$BB%5!sJ$KO2f6!$B$2R!vz&oO2S4pO2S4q!sV$t!$Ak3Q2LQ2M!$@z3T!uq%r!s?'PQ2SO3S4sO3Q2T!#bA$!$@s$S4t!$@v&Q!$@q,!$@I&f3Q2XO4f1Q!$@}$2O2S4uO4Q!$@W%!$>nVg02[TS4v!t{$!$G%'4wQ!$>~,g02\7S4x!sD%!sF$y!$>P&4zQ!$@<^4y!t7,!t/'2S4{!t,&!t&a{Q2fQ2g!sr4!s[@!v$$23O2S4|g02\\S4}!sk,O8O8O8Q2nQ2o!$@9$!$@,$!$?|$!$?t$!$?l$!$?d2!{u,f2O2Q2p!$?v%3f2O3!z?%f3O2!$Uz7!$?n6fOO1!$?u+PO2S4~O1S50!zx&3DO2S51f7f8f<O6!$?b$!$?\$!$?WB!$?N$!$?F$!$??-O!$CW%Q1FQ4hO1S52!$>H+!#4n93Q3xQ2BQ3|fLQ2yQ3|Q35!#wH-!#<d13xQ2C!#h#'|!#<Y'!#wz-53!#<Y/L!#<Y&3|fLO2S54!#<Y;OfNfM!#v@$xQ2B!$;?+53!#u7&|!#<SsUfTfS!#<S&T!#<S,55!s8&TO2S56O3S57!#<]E55!#<]-S58Q1nfR!#<`/P!#<`-57!#<`~!#<`{59!s73!#}/<1!#cm$L!u{0JO1Q3zO4O2S5;!#<Z2I!zj2!#pX&53Q!t63Q!sdN4Q!u,3!sd3;g02]CQ!#Cq,5<Q1;!st0!zw'!#eA$!z^yf6!z%2!y^Cf6!y]70!y]~!y]g!wE,?S5=!wH%fHQ5=Q1<!s%$!$jR&3;!#5g$Q1GO3g00]oS5>!sB$<f2f1O3O1S5?!#79$Q!s@+1f0O3S5!#Zx&!sm$2!$&W$G!$g/&S5AQ5?!sF,3!$Rh$!sF+g02^@!tK%f0!#76/!s-%0i2Z1y!u:$Z!s+$G!u2&5ApB1!s;$112Gf!xG'IO2S5BQ1Pg02^dS5C!t}+Q!s=$O3S5DO1!s<'KQ20Q5BO1S5EQ23O3S5FO1g02_OQ5DQ5F!#C9,>Q1<!#9m%>!#<0$!tX$g02`8!ss+f1!sI$f0O1O3Q5@g02`U!uV%!wQ&!u='5BQ5E!#Cg%5EO2S5GQ1PQ23!#C{&3O2O<O3!#FT%HQ5B!#FJ'HO1!sZ&H!#FB8H!sL'!#Do'H!#6t$I!tF&5G!#D{$S5JQ5H!#F@1I!#F@3I!sd%K!#F@KI!s\&!tO,!si&LO<f9O4S5MQ5KQ2@fJO!#FF,J!sK%N!#FI+LO2S5OO1S5P!#FL+!s7%QO2S5RQ1=Q!#El$4p!#El$!xJ,r!xB$O1f8!#FW/56O2S5SO2S5TQ25Q51!#FM/!#FJ&4s!#Ey1!#Ev?2Q4u!#Ev$!$_R&!#EqB!#Dmh!#Ci2g02a8!$^yUgQ2fQ4|!#Cr&6!#CrJQ!#Ci3!x1$U!$\I$!s2$V!wV%f2!wU$g00Q[!#Cq@!#Ck$QO!#Ck,RO2O1f7f8O4!#CUg4O3!s0$9!#4J'Q2!$s<$!#C]C8Q!$Uy\!#:,/50!#@|-!$T75Q!#9y-P!#9y~!#9y{1nfM!uJ0!z=${!$x{&!#>Y'<g02a\!#5=%S5WQ1<!#6S+0!#44+3i2[1n!s_$[Q5C!#7l,WO1S5X!#5B&!$xp%g02b3S5Y!#640Z!sL,2;!~U'!#7{&Kf0!#9`&!s9+!sp&P!{/&!$/y%!#7v0XQ5Zg02bn!#5x&!{~%!$df$!s{-!s1-<!#5u+0O1O2!sq'W!sq%cS!#=?&!sw,g02d9!s|&20Q5Yg02dY!#8?+!#80-BO<!#8V'!sD'O<Q!#8A$!#7#/5NQ5PQ5Rg02e!sZ$L!}2/MO2S5[O1S5\O2g02e^S5]Q1=Q25!sR'5\!#M7%KQ!w3%!s;'S5^!s5&!%',&22Q5\!s:'!s[+^Q5\O3!{v$!sg%MO1Q2r!#7<%=Q!#7P%SQ26O2S5_!wP'Q!#Ot$O3f:!#Wc2V!$f}%S5`O2S5a!$rb+4!s<$b!sr&cp-0!ww,!#Wq1!#Wa/RO3!#W^'!sM%U!#XI3Q!sM$!#901!s^$!#94'[!#8hAg02f8!s?;\S5d!sB:g@!s?7f5O6!#8JF!$oP+5eO7Q!t49Q2l!srHe!#9>&7!#Woa2kQ2j!sv,!sr+5e!#W3Pi2\4__p!}j%\!x`0!{2$f!#37%f0f!zh+!#:W'0f2!zZ&2q!#:j&f3!%-k3!#WQ1!s+$\f0!|5&S!|a/TO2O1S5fO2Q5f!sD&f5f6f:!#WUPi2]3z3!#:i$]i2^3H!s3&^!#;@<!#TR&zO2S5gg02gd!$P9'!%'%%!#6P$g!#3?'!#;W%K!u7+Q2{!u8%hQ!#6:&!#=K$J!#7J$_1z!u1$_f!#Z2&2|O2S5ig02hF!sg%!sy+fI!#6c$!#>7$6!#5^%_!#Fx%IQ4m!#Fx'IO1Q4nO2S5j!#Fx8!#EO'5LQ4mQ4n!#f0&nO2O<f8O4Q5j!#Fn1J!#Fn3!#E^%k!#FnKJ!s\&!#7w+!$Ot$<f:O4Q5kQ2@!#;@$!#Fh&K!#f0&5[!s=+5\!#fC,!$:n%MfNO3S5lO2S5!#fP/5m!#6=$=Q5TQ5_!y{&OO!#FJ$f:Q5aQ5c!{L,1KQ!#e84Zf!s1+WQ1Kf4!%&,$!#F@&!#e5`!$|0&e!#cWf!#dU+3!#ea+5nQ4}!#4g+!t/aeQ2fQ5n!#d`O2g!tO0!#dPRi2`4__x!s:%`!wr022!$~t%25f4f!%=`&Kf4f5O3Q25f3f4!#d`H!s+$`!}>+48O2S5oQ5fQ26!#4$&9f1f@O7!#4$Pa5cstr!uY%a!#3u:Q5hf0O6!#3`,5i!}Y&!#3[,!|I$!#3O%Y!#GP,!$vA'!$cb$@f0Q5Q!#G[-?!$Jw$iSS5pQ18Q3ZQ3ZO3Q3;fKQ3G!#B5$O2!%&p%nfO!#Eb/M!#H-+!sQ$fL!#H2K!sr83^!#FV,_!x;'!#Y\'!#X7%!%>3$5V!#YF%22!s='!sL'!#Y;%I!#Y;+q!#:&&!sF$3!%+}'!#Y;'j!#Y;Ab1m!tc$!$F&$[S5r!tl&5q!y6$b!s+$[S5sf0!#5_-!{]$7Q1WfKQ5O!#7,'KO1!wO$S5t!#7,8K!sc+!#5f&!#5G$5OQ5Q!#XD&Q!#5w+t!#791L!#793L!~P%u!#79KL!s\&!tQ,!si&vO<f<O4Q5uQ2@!#E>$!#7<&MO!#vF/OO2S5w!sG-Q5wO1S5x!#7N4OfP!#h`$y!sU0y!#7K'aQ25Q5`!%:6+!uQ,QO1O2f<!#F>2X!#F>%!#wJ$5o!#WK+!#E,$!#7s+WQ1K!yJ$!#7T^!#uN%!#VN&S5!#WE+5z!#5+B!#4a$!}d05U!#4@-!#>\$U!%SL$!#3nN!#3e@!#Tt2@!#=\3!||&rQ!{A$!#K`'!{<&LQ5[!{<+!#Kz+{!{<9!yi+5vQ5[!sl$!{0%\!{0$;O4Q5{!{02M!x]4!y{$S5|!{0LM!s\&!{0,M!#?C%=O4Q5|Q2@fN!{,/N!{,'4~!s=+50!zs5PfQ!zs%}!zs0}!zs'!s`&bO2Q5c!vC&RO!#FE,S!#jf$f!sQ+o!zk%!{&+Z!%6A'!#_G,!z}3V!z=$u!#^zN2m!#=7+m!#]?Qf0!|:%2f1f2!#<2,!#\m0!uX&W!#w6$0fV!%UG$!zy~Q!#6W,!%P#%!#q$93?f0!sW&!#S,&!#;Y0Q!#;T$4bQ4bO3S5~Q3;fMQ3G!yS'1S60!#;_/!$3|:60fN!#;[9S61!#;^7!sq55lO4O2S62!#sRC3?Q1If0O2S63Q!t-7!sj2<fL!#[p&Y!uw1!ui%f!u\Hf!u[=!t?,[!u'?!wX%;fMfM!t?,6!su?!uz@63!shH2=!s\$nfP!uN0N!uN+LfM!uN%S6!uS$;fLfLO2g02j`fLO1O6!y@&!$1b$!#}4'65Q65O3S66g02kEQ18Q65O2O6!yY&L!yY%7g02lL!so&!x54!w<&!w[-66!tQ$Q67!w\0!u4:Q67!u5'!#BoE64O3e!{{&!#7o&f0O6!#8b1LO1O2f1O6i2c3Hg!#3-$ci2d3Hg!#3A$d!$+s&M!sg%i2e3Hru!sB$ei2f5Hlen!%H:$f!uk'!#g,%g02ljQ3{!#53$1k!s9%mc!s94n[!s9,m!s9%oT!s9&!#F{4!t_%g00^H!sJ$O2S68O2Q3@Q68Q5E!$%j/Q3y!%0l3xQ3GQ68O1S69!$?R/!#~s4!w@&9fI!$%o~!$%oNQ5;O3e!w0&!#~Gi5x!#~;NO!#k@~!#k@l!vG$S6:eQ6:eQ3;!#{8%!{'&g3Hg!#:0$gQ5<g030M!$&g'fHf5O5O6Q4ag031\!s?,2O4!~921GQ4_Q!$CY2Q4L!wk$HfKO1f>!sZ+4e!s@'!si-2wQ1IO1Q4^Q!$D82!sT&4]f9!sj,f!s<$S6;eQ6;eQ4\!uH%h2Hc!uG$h!t+052Q33!$C_%!#5#+<Q4h!$mo56<fF!$m`9FfGO3S6=O!$m`<6>fJQ2yQ6>Q35fJ!$7?;6<!#T'&hO2!$7G&6>!$7G'!s`-S6?!sa-HfJ!$7G&6>fJ!~E,!$7D3MfLfKO3S6@O1Q!ud$!$7G+6?!|F&6>Q1!$7GqSfRfQO3O1Q65Q4oO3S6A!$7-E65!$Le2!#8S:3HQ6A!$7'~!$7'z!s4MS6BQ1nfJ!ux0HO1Q6=!#=R$CO3e!$Ta%!xI%2O1S6Df0!}R26DQ32Q6B!#4U/1Q!sf%1FfH!}R'AQ1BfJ!$'q$!%qJ$JfIO1f<O6!|H&PO2S6Ef:!t0,ZQ6@Q1JQ6E!yx'!zR%6!t-%i2i3Hm!}G%ii2j3Hcw!s3$ji2k3Hc!%Yj$ki2l4Hlen!s4$li2m3Hrb!s3$mi2n3Hn!#f{$ni2o3Hn!#ku$oi2p4Hcnt!s4$pi2q3Hok!s3$qi2r2Hr!s2$ri2s2Hg!s2$si2t3Hn!%o'$ti2u3H3!t$%ui2v4Hrd!sZ%vi2w3Hch!s3$w!#IA11!#IA-0129i2x3Hfd!s3$x!sSC!#Dc$i2y3buf!s3$!$46$Mi2z2!sk&zi2{5model!s5${i2|2x!#Jv$|i2}2ms!s2$}i2~4seg!s4%~o").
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
