(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Nodes.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 65 of its 1689 lines of code are new or changed and 311 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 8 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import PropExec MState Mem Exec ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Export RelSpec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Nodes () := KReplay.lz_vm "#&GXI47Corelib4Init9Datatypes4list00!sF=prod00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty<6option!uC/!tX4Z00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP3Lib5Nodes8bytes_in!t,y;iovec_!t3$I46Stdlib5Lists4List7Forall2!x845Logic3and!sA:2eq00C!vr;3sndC!xj@7Z_to_bvC5!td&6ZArith6BinInt1Z6of_nat!t1<6length!sf<2lt!sB<3pow!z6>Z!yiI1!tJ>e!tJ=ad!v9B;bv_unsigned!w$=fstC4ELinuxProcessSemantics?!s<25State9TASK_SIZE!x?3Peano2le!}C/!t=3nat!v4/!sE7!v-=3mulC!z=66conca!u>R<MAX_RW_COUNT!x4@1I!t~@!z}3!u~'t!}Bs3Mem2wa!ux79nth_errorI!u{P:iov_impor!u>$!saO=!s]%_!~y$sK!tE\1!uF7;!#3W%_indK!#3w>1!yb<!#9Q$2!sd@!zH3!#4],1!#6HxHcopy!vR&_aux_!#7_'!v_P?!sm2C!u>78eq_ind_r!#<M<bool00!}#=eqb!#3A;4negb!u,Q:access_okb!yG]2!{IQ9iov_entry!{HS@read!w'%!sg%!#4G=in!zG=prod!zgD1!v/]3!tf=lt!whR7IOV_MAX!s\K6BvBase;word_to!#<Y$!{0Piovs_!y-,!uB<8eqb_spec!{4<7reflec!#785!{u$6eq_symK!{sA2!sFB1!#3972eq!#38t7RelSpec@!v<,_of_le!#60'9micromega;ZifyClass!u~$w_iff!sMB9and_morph!sOB5mkrel!w_34Znat5Nat2Z6inj_!#@:4!sH-9is_nonnegI!t:5:ZM!tE,!s`$!v[$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#6`<uni!t\?4kin!~{$!tXK!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4f!#>V-!y`E2!v0D5Psatz06!sOK4!wM>3P!#3-0!#E%53!t6K2!u\N1!|>@3!sD@2!|>F8!z9E2!z9I!#;S<!#SL&2!t:E3!sIE5!#HQv;wa!#Mn+!#:L:>pow_po!#5L+!#9'54True!#B\=:pow!sf9!vN,:comparison!sp>7!sL%e!xSF5!x0I5!wCE7!#<t;ind!#F/8iff_refl!#:/Dapp!uCF3!w>85Fals!#Q\4!w[/1!tn89!s_$!u5<7f_equalK!#EvZ1!#TU<app!#O^7app_nil_r!xj<5min_l!{os6M!#SK$!{o'_lit!un\2!s`\3!#?Z=8inj_succ!ws83no!#Zw<7eqb_neq!yyF7!sk<6ltb_ge!#7gM!#8dK5!sOK7!#Q|xB!#I'1_of!t7z!#Jv,_!#`X&!yB95Riscv7Prelude6bv_eqb!#P9QProcInpu!#X[SAin_channel_reade!#Y~Q7FdE!#QY$K!s^Y1!#`SQfd_lookup!#<xC!t$L2Fs4path!u8Z2!t6N9fs!u5&!umQ4m_fs!#WYQinit_model!uOZ3!s^Z4!s^Z5!uWQ5m_tidC6!sZI3Sys6Kernel4Fork@PID_MAX_ENVELOPE!}$RSock!s0$!{`\7!s^Z8!s^Z9!s^Z:!}XRm_vm_lazy!#48Q!s^$materialized!wXStreamEnd!wX\;!#hRQEventfdCtx!tA\<!s^Z=!tyQ8AnonFil!zl]>!#baQm!#9M1!#5{M2F!#5AQ5in!#5uM2Fs9!#<S$_eqK!#KfF2!urTtid_!#6~+!#b7Qm_fs!sd\5m_fds!u#Tfd!tA0!#AJw4minv!zvK>Riscv!sE+=machine_state00!{eQ5Model!$$Rz7at_nodeK!vTynode06!x@Q8m_halted!uhy:node_factsC;!vqxPerNode9!t2$_de!#NbQ=SyscallEffect01!#FSQMemCopy!y}Tevent!s\NMonad7outcom!{;T!uZ2!#mR83iff!yQMpecs<s!s}%_spec!saK3Run9sys_input!#BrZDset_tid_address!tQ&!#bm'!#ln&MorphismsMtrans_co_eq_inv_impl!#m1$ism!s`5?Relation!s6&>iff_Tran!$-P$K!w~Y1!tq??eq_proper_proxy!#pzz?!w}/_96!~WyE!wh'known_!ux&!t:tITree4resp!$6:9x!#7rz4eff!#SIQ8with_ti!#6jy5strip!#wc9x!$'uz>!tD$_mk!#3d$!uQznste!#RhK!#>P1>ms_svc_pending!}rZ2!}F{!|8+fresh!|8{!t<'6Ok_inj!#<{~de=minv_!{T'!#@|~2!~;zaregK!$GyC!$<v<5ldiff!#:}N2Fs4OpenBopen_ignored_flags!#j562In!{uZ6ms_romC9!vWh6Common8PropExec7seg!t,$!w^r3Mem!$I9%!$0NL!up6mem!#4Q{afe!x`R5Namei>path_has_slash!#QUM8!s`$eqb!tFX;dotdot_path!v3y;!wx'!$=UM!w{2<ms_read_byte!#FvP<!#Fv%!#if&!}DVEmodeled_!}L$!}D$_rd!~6X!sp5!$Kc@4BvW!#3HW;openat!#G:$5!sfM7!vM&4fd3!#WoQ6in_arg!t<O4Uapi:AT_FDCWD32!#Fm~!#Fm+56!#IbD;reflexivity!sTE=iff_R!sX&e!#<Fx8!#<F%2=!vN,_eq!}jy8in_a2_si!t,~1!t,~n_a0_si!{#U!#8i{>!$/u,_i!$/x+5Arith8PeanoNat3Nat9le!$CI$!#JyRpath_max!t'?3le!#x}Q;cstr_resul!$R\Tread_!sg$auxK!tF]!#CjyN!tn0_toolong_!$a]~es<!t,'_ap!#x$Q9!t~+!tiy!#_$+!tfQ<with_copyins!#7lz:open_rea!#i$R9errno_r!uLTENAMETOOLONG!uL{F!#=@%!z:'!#Ob&!}z>6leb!$LND;!$LN%_rev!yDy6efferr!#6dQENOENT!#>eS8!#E|~es;!ys&sult!#uKY6!$;58and_in!#[6yB!#Yp$!}5/!#6d]!#[eyF!#6d0!#6\'!$S1Bt!$TIBnot!$TI%!|<Cgt!}v{D!}v&empty!}t+!#N}L;!#N}&_eq!#Dh~de2>!#8+$!{P$ou!v0|8!t/+!#@MP!{'$!#z,S9fd_inser!uF|B!xP&dot!xN,!$EX:orb!#NnV!#UU$is_dirref!uA{C!uA&file!uB:!$j3+tra!#=c|E!tX&absen!vv+!#a]~3!uAs3Mem5wr!#\z\5wview!yER9ReadWri!#D;&spec!wk{!#S>063!#VHV7fd32_id!#Rt~de2=!$H5,w!#GDy!#iI$fd_cases!#ss8or!#M:R6EISDIR!x2{!$qU$dir!#::R!$nr%8len_word!#:rM9file_read!yHPU!x2%@delivered_write!#^bA6bv_add!w;Q5EBADF!w:s!$UE%C!%0<%_!%,1/!tmO>rw_count_clam!#P3QD!sc1_small!#84+!#mW$7ListDef6firstn!sE;5skipn!#8q13Nat3m!#CG4!$U&+!$u9%!sF;3max!#CbA6mkapp2!#Wq?m!#Dr?7inj_min!t768ZifyInst@!$S3$!$SA&eq!u%<8max!#d|%!sH<in!sH$!$X]E6!#r,6=!%5z$_!wX'!|}LC!|}+_unguarde!#6m~ode2Dwr_at!#k[+s_ma!zeR>!scY!#<21@ms_writable!ss$!#@?{!t}$!#Ao-_an!$K<Q7in_w!#bA{:!t+&!#e-{@minv_update!v$$!#R2y!w0$ebadf!#DF~!#DF&1!|9~ode3=iovs_ok_of_a!$/By6iov_ok!#3\6>!%82&!%B`%!tNx8std_chan!#DPV5w_is0!#G,[;writev!#G/~!#G/2!#[09iff_sym!#:2Biff!#<$<modulo!sF<9mod!#=g%!vN[8iovcnt3!#jqyF!%@?/!#ji~des9!#qi$!#5H{!}r%total!|m$!#8;N:!sb,!s_Q=gather!v`&!#7qy!t20!uRT!xS2!#I-$e!#V'{H!~A&chan_zero!#Wb4!#F503map!#d6P!$Md%!%F%82or!$mQRCiov_prefix!v=~!v=%C!v=/!v8'!#:s~e3;minv!$_S%!vQ<2!#4ROMm4Mmap>mmap_!$/O&b!siW?!si$no!#Ui%!sjX@place_declin!tW$!xmP8m_kern!$_6R8m_vmmap!#d2Q?page_round_up_Z!ugX!vS&reserve_!%KX=and!vrXB!t1$off_al!$%?$!smX;!sm$anon!sfYA!sf$plain!sl^E!sl$fixed!z%/!#RQ;le!%O+Rtwo_pow_64!s_Q9!}|%to!$#CR!y\$size!s^Q;region_fre!s`Svm_!z-&!#XoQ<map_contain!|;R7vm_mapsI!xcJ6Checks3Sys!%%m&<check!$/:+!sp]>!sp't_onl!#P]Q6EINVALK!u?k3!u?^<!$&B'_in!~4]!sl$s!uHl1!spl2!#LHJ!sp&9Placement>linux_!#9F$i!zkR6kb_thp!voWH!#7w2acked_ok!xT^:listNN!$JLS!#6x&with_!tf$backing!#36Q!sf$!#;h$!#CeP6VmMaps!#CLR;vm!#8''!#4OQvm_start_br!#H'Q6vm!s[U8vm_limit!tuU!wV&s!#7cQ:vm!$wk$spC7!yhT!y%'I!|t%!#<;,overflow!ywWC!yw,destroyed!snWI!t^-!so+_next!#>iW!td,rep!~v'!w4Q=maps_subtrac!tTXM!#@?6span!uN\?!sx-rw!#A}XG!sj2udget!#4SM3!#E63!sr+!uM[L!sm1!vA$!tf`G!sw6!tk[I!#7|'!#9G$!#EQ,!#>zQEXIST!|sX!tQ2!xiO!#9J5K!#A90_no_un!#Of%!#3_]V!#3_;!t01!#YUw!#@[$safe_b!u:^:!u:,I!#ix}!%-$zvm!#FSU;eff!$?q'!uk~4!t'~05!t'~07!t'~08!zm^9!zm%brk!#edynstep_brk_if!%Riy?!u:+_shap!#t$~09!u9y>!vE%mmap!vF}@!#6],!vG~!vG%:!zS^!#O,%munmap!v&z!w7&!t1$!w9}B!u@/!w;~!w;&;!w;Y8Mprotect!#X%%m!s5&!v2z!wA&!t3&!wC}D!uD1!wE%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.


Lemma in_sysno_si : forall segs ms x8, in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.

Definition areg (ms : machine_state) (r : bv 5) : word := reg_get (ms_regs ms) r.
Lemma in_a0_si : forall segs ms x8, in_arg (sys_input segs ms x8) 0 = areg ms 10.
Proof. reflexivity. Qed.
Lemma in_a1_si : forall segs ms x8, in_arg (sys_input segs ms x8) 1 = areg ms 11.
Proof. reflexivity. Qed.
Lemma in_a2_si : forall segs ms x8, in_arg (sys_input segs ms x8) 2 = areg ms 12.
Proof. reflexivity. Qed.
Lemma in_a3_si : forall segs ms x8, in_arg (sys_input segs ms x8) 3 = areg ms 13.
Proof. reflexivity. Qed.
Lemma in_a4_si : forall segs ms x8, in_arg (sys_input segs ms x8) 4 = areg ms 14.
Proof. reflexivity. Qed.
Lemma in_a5_si : forall segs ms x8, in_arg (sys_input segs ms x8) 5 = areg ms 15.
Proof. reflexivity. Qed.
Lemma in_mem_si : forall segs ms x8, in_mem (sys_input segs ms x8) = ms_read_byte ms.
Proof. reflexivity. Qed.
Lemma in_wmem_si : forall segs ms x8, in_wmem (sys_input segs ms x8) = ms_writable_byte segs ms.
Proof. reflexivity. Qed.


Definition bytes_in (mp : word -> option byte) (a : Z) (bs : list byte) : Prop :=
  0 <= a /\ a + Z.of_nat (length bs) <= 2^64 /\
  forall i, (i < length bs)%nat -> mp (wa (a + Z.of_nat i)) = nth_error bs i.

Lemma ms_read_byte_mrd : forall segs ms a,
  ms_rom ms = seg_rom segs -> ms_read_byte ms a = mrd segs (ms_mem ms) a.
Proof. intros segs ms a H. unfold ms_read_byte, mrd. rewrite H. reflexivity. Qed.

Lemma bytes_at_in : forall segs ms a bs,
  ms_rom ms = seg_rom segs -> bytes_at segs (ms_mem ms) a bs -> bytes_in (ms_read_byte ms) a bs.
Proof.
  intros segs ms a bs Hrom (Ha & Hl & H). split; [lia|]. split; [lia|].
  intros i Hi. rewrite (ms_read_byte_mrd segs) by exact Hrom. apply H. exact Hi.
Qed.

Lemma bytes_in_app : forall mp a bs1 bs2,
  bytes_in mp a (bs1 ++ bs2) <-> bytes_in mp a bs1 /\ bytes_in mp (a + Z.of_nat (length bs1)) bs2.
Proof.
  intros mp a bs1 bs2. unfold bytes_in. rewrite length_app. split.
  - intros (Ha & Hl & H). repeat split; try lia.
    + intros i Hi. rewrite (H i) by lia. rewrite nth_error_app1 by lia. reflexivity.
    + intros i Hi. replace (a + Z.of_nat (length bs1) + Z.of_nat i) with (a + Z.of_nat (length bs1 + i)) by lia.
      rewrite (H (length bs1 + i)%nat) by lia. rewrite nth_error_app2 by lia. f_equal. lia.
  - intros ((Ha & Hl1 & H1) & (Ha2 & Hl2 & H2)). repeat split; try lia.
    intros i Hi. destruct (Nat.ltb_spec0 i (length bs1)).
    + rewrite nth_error_app1 by lia. apply H1. lia.
    + rewrite nth_error_app2 by lia. rewrite <- (H2 (i - length bs1)%nat) by lia. f_equal. f_equal. lia.
Qed.

Lemma bytes_in_cons : forall mp a b bs,
  bytes_in mp a (b :: bs) -> mp (wa a) = Some b /\ bytes_in mp (a + 1) bs.
Proof.
  intros mp a b bs H. change (b :: bs) with ([b] ++ bs) in H. apply bytes_in_app in H as [H1 H2].
  split; [|exact H2]. destruct H1 as (_ & _ & H1). specialize (H1 0%nat ltac:(cbn; lia)).
  rewrite Z.add_0_r in H1. exact H1.
Qed.

Lemma read_bytes_aux_bytes_in : forall bs mp a,
  bytes_in mp a bs -> read_bytes_aux mp (wa a) (length bs) = Some bs.
Proof.
  induction bs as [|b bs IH]; intros mp a H; [reflexivity|].
  apply bytes_in_cons in H as [Hb H]. cbn [read_bytes_aux length]. rewrite Hb.
  rewrite wa_succ, (IH _ _ H). reflexivity.
Qed.

Lemma word_to_nat_of_nat : forall n, Z.of_nat n < 2^64 -> word_to_nat (Z_to_bv 64 (Z.of_nat n)) = n.
Proof. intros. unfold word_to_nat. rewrite unsigned_lit by lia. lia. Qed.

Lemma read_bytes_map_bytes_in : forall bs mp a,
  bytes_in mp a bs -> Z.of_nat (length bs) < 2^64 ->
  read_bytes_map mp (wa a) (Z_to_bv 64 (Z.of_nat (length bs))) = Some bs.
Proof.
  intros bs mp a H Hl. rewrite read_bytes_map_eq. rewrite word_to_nat_of_nat by exact Hl.
  apply read_bytes_aux_bytes_in, H.
Qed.

Lemma read_cstr_aux_bytes_in : forall str fuel mp a,
  (length str < fuel)%nat -> ~ In (Z_to_bv 8 0) str ->
  (a + Z.of_nat (length str) < TASK_SIZE)%Z ->
  bytes_in mp a (str ++ [Z_to_bv 8 0]) ->
  read_cstr_aux mp (wa a) fuel = CstrOk str.
Proof.
  induction str as [|b str IH]; intros fuel mp a Hf Hnz Hlo H.
  - destruct fuel as [|fuel]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _).
    cbn [app] in H. apply bytes_in_cons in H as [Hb _].
    assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
    assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
    rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb. reflexivity.
  - destruct fuel as [|fuel]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _).
    cbn [app] in H. apply bytes_in_cons in H as [Hb H].
    cbn [length] in Hlo.
    assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
    assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
    rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb.
    assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
    { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
    rewrite Hne, wa_succ. rewrite (IH fuel mp (a + 1)); [reflexivity| cbn in Hf; lia | | lia |exact H].
    intro Hin. apply Hnz. right. exact Hin.
Qed.

Lemma read_cstr_aux_toolong_bytes_in : forall fuel str mp a,
  (fuel <= length str)%nat -> ~ In (Z_to_bv 8 0) str ->
  (fuel <> 0%nat -> a + Z.of_nat fuel <= TASK_SIZE)%Z ->
  bytes_in mp a str ->
  read_cstr_aux mp (wa a) fuel = CstrTooLong.
Proof.
  induction fuel as [|fuel IH]; intros str mp a Hf Hnz Hlo H; [reflexivity|].
  specialize (Hlo ltac:(lia)).
  destruct str as [|b str]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _). apply bytes_in_cons in H as [Hb H].
  assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
  assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
  rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb.
  assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
  { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
  rewrite Hne, wa_succ. rewrite (IH str mp (a + 1)); [reflexivity| cbn in Hf; lia | | intros _; lia |exact H].
  intro Hin. apply Hnz. right. exact Hin.
Qed.

Definition iovec_bytes (iovs : list (word * word)) : list byte :=
  flat_map (fun p => le8 (fst p) ++ le8 (snd p)) iovs.

Lemma length_iovec_bytes : forall iovs, length (iovec_bytes iovs) = (16 * length iovs)%nat.
Proof.
  induction iovs as [|[b l] iovs IH]; [reflexivity|]. cbn [iovec_bytes flat_map fst snd].
  rewrite !length_app, !length_le8. unfold iovec_bytes in IH. rewrite IH. cbn [length]. lia.
Qed.

Lemma read_u64_bytes_in : forall mp a v,
  bytes_in mp a (le8 v) -> read_u64 mp (wa a) = Some v.
Proof.
  intros mp a v H. unfold read_u64.
  pose proof (read_bytes_map_bytes_in _ _ _ H ltac:(rewrite length_le8; cbn; lia)) as R. rewrite length_le8 in R.
  change (Z.of_nat 8) with 8 in R. rewrite R. rewrite le_bytes_to_word_le8. reflexivity.
Qed.

Lemma wa_add : forall a (k : word), (wa a + k)%bv = wa (a + bv_unsigned k).
Proof. intros. rewrite <- (Z_to_bv_bv_unsigned k) at 1. unfold wa. apply lit_add_lit. Qed.

Lemma wa_unsigned_id : forall w : word, wa (bv_unsigned w) = w.
Proof. intros. unfold wa. apply Z_to_bv_bv_unsigned. Qed.

Lemma copy_iovecs_aux_bytes_in : forall iovs (bufs : list (list byte)) mp a,
  bytes_in mp a (iovec_bytes iovs) ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63) iovs bufs ->
  copy_iovecs_aux mp (wa a) (length iovs) = ImpOk iovs.
Proof.
  induction iovs as [|[b l] iovs IH]; intros bufs mp a H HF; [reflexivity|].
  inversion HF as [|iov bs iovs' bufs' [Hl Hlen] HF' E1 E2]; subst.
  cbn [iovec_bytes flat_map fst snd] in H. rewrite <- app_assoc in H.
  apply bytes_in_app in H as [H1 H]. apply bytes_in_app in H as [H2 H3].
  rewrite !length_le8 in H2. rewrite !length_le8 in H3.
  cbn [copy_iovecs_aux length]. unfold read_iovec_entry. rewrite (read_u64_bytes_in _ _ _ H1).
  rewrite !wa_add. change (bv_unsigned (8%bv : word)) with 8. change (bv_unsigned (16%bv : word)) with 16.
  replace (a + Z.of_nat 8) with (a + 8) in H2 by lia. rewrite (read_u64_bytes_in _ _ _ H2).
  cbn [snd] in Hl. subst l. rewrite unsigned_lit by lia.
  replace (2 ^ 63 <=? Z.of_nat (length bs)) with false by (symmetry; apply Z.leb_gt; lia).
  replace (a + Z.of_nat 8 + Z.of_nat 8) with (a + 16) in H3 by lia.
  unfold iovec_bytes in IH. rewrite (IH _ _ _ H3 HF'). reflexivity.
Qed.

Lemma iovs_access_okb_of : forall iovs (bufs : list (list byte)),
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs ->
  iovs_access_okb iovs = true.
Proof.
  intros iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  unfold iovs_access_okb in *. cbn [forallb fst snd]. rewrite IH, andb_true_r.
  cbn [snd] in Hl. subst l. cbn [fst] in Hb. rewrite unsigned_lit by lia. apply access_okb_of_le; [lia| exact Hb].
Qed.

Lemma import_iovecs_bytes_in : forall iovs (bufs : list (list byte)) mp a,
  bytes_in mp a (iovec_bytes iovs) ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs ->
  (1 <= length iovs <= 1024)%nat ->
  a + 16 * Z.of_nat (length iovs) <= TASK_SIZE ->
  Z.of_nat (length (concat bufs)) <= MAX_RW_COUNT ->
  import_iovecs mp (wa a) (Z_to_bv 64 (Z.of_nat (length iovs))) = ImpOk iovs.
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#'N}p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000PS11g0010S12g001SS13g0021S14Q!s%1g002VS15O1O1O1S16O1S17!s2%8O1S19O1S1:Q1:O2S1;O1S1<Q10!s%$2Q13Q16!sS%=O1S1>O1S1?Q1:g003;Q!s;%@pB1000g003]S1Ag004;S1Bf1f0g005ZS1Cf3O1O3g007<S1DQ1;Q1>!s+%g007ZS1Eg0085S1F!t&%8OS1GQ!te$f!s_%8lS1HQ19g009RS1Ig00:2S1JQ1=f0O2O1S1KO2O3S1LQ!st$:RS1MQ1Kg00:nS1Ng00;KS1O!v5$!v,$S1PQ1Og00;iS1QQ!s%0!vN&!sM%RO1S1SO2S1TO2S1Ug00<NS1Vg00<jS1Wg00=GS1X!tm%>1S1Y!u2,O2Q1KO2g00>NS1ZO2O2O2i202bspB0120i213iov!s3$1S1[f4f3O5!u;%?FS1\g00?`S1]g00@?S1^O1Q1JQ1;f5O2S1_O2Q1\Q1_Q1]!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%G^!#Ku$`O1S1a!#L/+!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$AS1bO2O2Q1VQ1Wf3g00@^S1cQ1OQ17O1S1dQ1I!#ay%6!#di$e!sW%Z!s\&!sD%=g00A;S1fQ1=!sO$2O1g00AVS1gO2f4Q1Bf6f5Q1Cf8O1O3Q1EQ1Vg00BQS1hf6O2!s8%Q1Wf6!s{+Q1Cf9O1O2O1O2Q1NQ1P!th$8O1S1iO2S1jO2g00BoS1kg00CNS1lf0!sc,:!sc$2Q1FQ1@f9g00CfS1mQ1Wf8Q1If1!t'&1g00E=S1n!s^&;O1f1O3O3!#h}$i221ipB112!ss%g00E[S1og00FVS1pf8Q1mf7O1Q1HQ19!vQ,:!u1%O3g00GRS1q!t`$3f0!ua$hf8!un/9!un0<!un,jO2Q1kQ!uQ1=O1O2S1r!uT+<Q!uO%;!uO0Q!uJ+>!uJ1!uE,!tN':!tN$r!tB>>!vm0=!t?&<!t?:?!t?7!sb$oQ1p!t~$f;!vR5>!vR'Q1q!t@$!vM'!t8%!t\,?!v@BA!t|0@!t|&?!t|:B!t|7g00HM!#nA&[Q1<Q1?Q!#nS0!v^$LQ1UO2!#kj$!#kc&sf1f0O5i234buf!#l/$3i244iov!s4%4g00Hm!sm'sO3!s1'!t5%E!u0$:Q!#oD'3O3!vK1=f!|w$S1t!vN%EQ1MQ1tQ1T!}S&WQ1X!sV$Y!si,O2Q1tO!}x%O2O2S1u!t:64!t:53!t:%v!#pI$w!t='v!t=>4O3O2S1xQ1v!t@+S1y!va-[f3f2O5S1z!s;-s!#o>&!s8,g00IKS1{Q1;f7f5O3S1|Q1{Q1>f6f4O3S1}O5!x%+000f0!uI36!uI55!z&'S1~!uF'!sB'!#5E$20!uU>7!vl$20!uR,21!sm37!sm%2!sm$S23!sp98!sp%!#6X&S24!vB07f6O5S2!v00f8f7!vB1!v-$;f;f9O3!v:&!t$$S26!v:5!tq-9!tq%7!tq&8!tq9;!yQ%!s['!#51%!t}&9!t}0:f9O5S2:!t}0;f:O5g00Ik!s:,>f=f<f;g00JI!wu3>!wu5=!tw%;!{T%MQ2;!u%$f7f3O4f0O9i252IH!|k$5i263_H!}E%6i272_!s?%7i282H!}c%8!}Z$2n201100001012!s/$00i291!sW%9i2:2H1!s2$:!sW'1!sW4!sR';2l'!s2$;i2<1l!s1$<i2=1y!s1$=i2>1x!s1$>fAf@f<O!v[/sfAf@!vF$JdfB!sG$?f>f0O6!#68$g00LSS2<f@Q1mf?!#x-'B!#60&B!#|+%MQS2=Q1A!#6W+CO2S2>O1S2?!s>$!su&MoS2@!s1%NOS2Af0!xh'!wC%O!#{$$2S2BO2S2CO2Q!sV+lS2Dg00OJS2EQ1mfAO1Q1dO!#>;$PCS2Fg00Q>S2G!sW%R8S2HfB!sQ&!sp'Q2DQ2Ef1g00S7S2I!tN%f!|e$g!#?2$Q2FQ1q!{G%g00STS2J!#{~&f0O4g00T4S2KQ1;O1S2LO3O1S2Mn0!wc&20001S2NQ!t`$TTS2Oi2?4basei2@3lenn0112>00032112?12@0000!sg3P!u$'!vE4hO2S2QO2S2RO2Q1qQ2LO1S2S!vK+UOS2Tg00UlS2U!uS$2O!uv/!v^+cQ1df0!un-o!sJ$<!vV+g00VbS2V!#<$2D!|,%W!}P$3!tG+W]S2Xf0O1Q1q!s,$2F!uM00S2YQ2FQ2O!uz,10124!sB%Z!uz1!s4J10!t=$DO1O3i2A1z!{X$AQ!zR&!yk%!zE+!vt+Q2Wf0O2S2[Q!w2-Q2WQ!vu$!vm'Q2TQ2UQ2W!vdA!sG$!ve'!u?AS2\!uBH!u=1h!u88!|B/]!u>-[!u6$!t6Og00X[Q2?!sx,g00Y=S2^!tD$A!sA/3!tK$!sQ-O2Q2]Q2@Q!sT+!y@+EO2S2_O1S2`!sf-!u?-f1!vs3D!~9&S2aO1S2b!vq$G!sI$Hf!sH'O2Q!|r$!yb0!|^=!vS,!th+GO2S2cO1S2d!|b&e!xd4d!xd8D!xd,d!|K6!sJ+!|F+!sM$!vV$!{e=!{b_GO1O3f1!wB3F!ti$!w<+S2fg00Y`S2g!wr$bg00Z<S2hQ2=Q2@g00Z\S2i!ud$F!sH$D!}{%hO3i2B1b!y@$BS2jg00[<S2k!sK$!vY$lQ2ag00[VS2m!x2,g00]?S2nQ1EQ1\!#g4&Q2cO2S2oQ1\Q2cQ1bO2S2pO!#J>'!}h&2!xq$qQ1VQ2dQ!$59%!s%+8!#Pf'2rO1S2sO2S2tO2S2ug00]fS2vQ2oQ2pQ2qQ2tg00^OS2wQ1k!vA$\!vD$Vg00_4S2x!ti+!tK+k!#3C,O2S2yQ2cQ2d!s?&!tj%zO<Q!sy4Q2x!sQ'zQ1bQ2s!sZ'!tq${O<O6fAO4S2|Q!tz$_VS2}!#Jj&fQ1=fG!#Cg$~O1S3!#N~%Q1IQ2~!tY$31Q!sV&;fIO2S32O1S33!sN,!s7%4O2S35Q2Kg00`;S36O1Q10Q36O1g00`gS37Q1!#81$aES38!s3+cS39g00bGS3:!s;'c2S3;g00cQS3<Q3<g00d1S3=g00dQS3>Q1Ag00e<S3!#>/$hO2S3@g00e_S3AQ!s<&dO2S3BO4g00fFS3CO7g00ffQ!t6&Q3=O2S3Dg00gHf0f2Q!yx&i!#Mq$!za$h:f0f2O2Q2iO3dg00hf!t@%f1O3O4S3Ei2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$E!vV'dO2f0i2F7__arith!sD$Fi2G5cstr0!s5$Gi2H4cstr!s4$Hi2I3Hn!sA%I!#7O$fD!t\$VQ1Wf0!s{$Q1Z!#Nn%AQ!xa$Q30Q31Q33Q35!sS$!s%%{Q36g00iES3Fg00j1S3G!vu%jZS3H!s1%kC!s-&dQ17!x|%Ig00lBS3J!sl$`O2S3KO3Q!sc$Q!s<&!#q<%2!s6'^O2S3LO3S3MO3g00lkS3NO2Q2K!y6$O3!y@-mWS3O!tD%n5S3PQ1Af2O2S3Qf1Q!s5%3O2O4S3RQ!y\,nSS3S!xG,;Q!yM$Q3=Q39!s=9!yZ&o7S3T!ts$!$@>%2S3Ug00oZS3V!y_'!}M+3WO4Q!y_%10AS3XQ3<O1Q!tIX10cS3Y!vT$!tO%5O2S3Zg011FS3[!s?$BQ3UO3O3Q3!sL+4!tZ+\!tZ&Q!tU+!t>>Q!t9&ZQ3B!sv&!sf'O8O8Q3DQ3E!{%%!zu%!zl%i2J4__x!#JA$Ji2K4__x!yu%Ki2L4__x!#=g$L!yq-F!wz$!#<m-!z^$!#D/&3O2S3]O2f!#`,+2!{v%3O2!#O3-pB112J!s+$K!s+$Lf0!#9d+KO2S3^O1S3_Q1ZfHf4fDO5!|U%!|L%!|D%!|=&!#FQ%!#=c%g011iS3`fD!|35g013IS3aQ1PQ1iO2S3bQ1M!}k$PO2S3c!}y'iO2!s?'jO2S3d!u,%S3e!s/'f!sQ'!s_$gg0141S3hg014MS3i!t0%f!#AK$000i2M2Ha!vn$MS3jQ3gQ3h!si'j!v;-!sF$kf1Q2kg0151g015W!t7'O2Q3ceS3lO1S3mQ3eQ!~Q-Q3F!}b'H!s+$I!}['aO2S3nO3Q3MO3Q!}V9Q!}Q$Q!}B%!#7v$O4S3o!}@'!{pWQ3\Q3VQ!|i+Q!|d^Q3@!{A$Z!sr&S3p!sua!|C+!}F+\O3O3S3qQ!#9^+!#>i1!s%~!s%&2rO1!s$mS3rO2!wC2g0168S3s!v:9p!vTBZg016\S3tg017CS3u!s<$!vK%!{p$vQ19O3S3w!wn+xO7S3yO8O8S3z!#4><!#46$!#4-$Q!#3u-1!#3u1hf1O2S3{!#3g'3]O2Q3r!#C}+hf3!}v$f3!|j$!#4%0S3|!#424!#4+-NO2O1fKf7fBfG!#3}&i2N6__sat3!s6$Ni2O!s6%2!s6$O!s<%!#4K6!ta'D!ta%D!ta&eO2O6O4O6O4!#GJ&hQ2bO3g017fS3}!s9'@!#LQ/0!#L1/GQ1mfF!#L1T1qfI!#No'BQ10Q1;Q1BfGfFQ1Cf0!w2%!#^[,1fIO5!#HJ1!vL%2O2S3~O2Q1\Q3~Q!#qQ/I!#LJ%!vy+3!#cA%!#qA&!#dk/LO5!ua'<fLQ1mfKO1Q1_!#[i$!#OT+AQ1e!#Og4!v1'NQ1mfM!v1FQ1qf7!#U@$P2E1!xv$Pi2Q5Hcopy!s5$Qi2R3HF'!s3$R!#7C$i2S2Hn!s2$Si2T2HF!s2$T!s+$9fHQ1BfFfEQ1CQ2L!vf3Q2LfHO5S40!vj7Q2LO2S41O2S4!vn$41!#LA$43O2S44!vt&H!vt,41O1S45!vp8Q2LfK!vq/KQ1mfJO1Q41O3Q2S!vm+45!#T>-n!#Ob,!#L6,!wC,h!#On,46Q2w!}d/O1Q1Af!#b6$>!s9-!#AN$8B!~2'f0O3S47O!#?e$=!sV%S48!tE,!sl-hO1g018`S49!#M9&A!tq'I!sP0!s1-k!#N8&I!{6$2!t1':Q1^Q1h!sD'hO2O<!#Nk'!#Ns'yO<f0O4Q46Q2nQ44!#P`145O2S4;Q1VQ45!#NN$4<O2S4=Q2vQ42Q43Q4;Q4!#O<9!#P23yQ41!sp$!sQ$!t+%>!#Oz:!sQ%4>!#Oz&!#Oo$5O4Q4=Q!#Og1PO2O2S4?O1!#?S&IQ4?!|,%}!yV$!s>&45O2p-0!#>W&!#>U+!#>J$!#>E`@!#>E7g019ES4@!s`7f2O6!#F:>U4__p!yS%Up-0Q46f1!#7},U!#pX%!~w-RQ1mfQ!~wFS4A!|+$f4O!#8'$!#EJ5i2V2E!#Nm$V!tS$P!s+$Q!s+$R!#Cm$!s+$S!s+$T!s+$9!}R$1!#g%$Q1<Q1BfKfJQ1C!#ok%!{|&B!#3=3!sE%2f!}%$CfM!#728!sM&3f2O3S4DO2S4E!#7?$4E!#7?0M!#7?1!s`&4f3O3S4F!#7L;!sN&5f4O3S4GfP!#3f-PQ1mfO!t[26f5O3S4H!#lX%Q4H!#3Q-!tM17f6O3S4I!#\Z0!t/&4A!#jj'f8f7O3!#:^$1!wA$1!wA$!#7K+!#7E$!#7?-!s+$<f0!wC-!#;;&OfN!wI+Q!#kh'3f2O4S4Jf0!t9%!wV5!sR,4f3O4S4Kf1O3fQ!wc?!sZ,5f4O4S4Lf2O3O2S4M!wp&M!wp1Q!wp8!sm,!~V$S4N!#{k$!w}@!s[,7f6O4S4Of4O3fT!x2/TQ1mfS!u&;8f7O4S4P!xB%Q!xB+Q!xB<!sb,9f8O4S4Rf6!tw%!#=X<VQ1mfU!#=XH!t43:f9O4S4S!y7Uf0Q1BfNfM!xz62f1O4Q2LO3S4T!x{:4J!sG&U!{|%!xp<4K!sO&VO2S4W!xe&W!xe1P!xe94L!sb$!xWC4N!sM$fS!xI/SQ1mfR!t[3O!t[&X!x;+X!x;=4P!tM+!x,/!v&/FQ1<f2!v_3<f;O4S4Y!t;&Z!t/&?f2fZ!xo5ZQ1mfY!xoY>f=O4S4[!tw%1O3S4\!$#+/!v0%<Q2L!uK'R!td&]!td'Q2KQ1>O1S4^fW!s;&!sW-!t:+;f:O4S4_!sf&`O3Q3}!sQ'!#3g%p-0f0Q3hg019iS4an10112<!#HX$2!#Hb$0i2W1epB012Wg01:FS4bQ4Zf0O6Q4ag01:bS4c!tj&4^!vQ$!uL$12:f0!#:C%:i2X2!#~x%X!#~/$!s2$:!s8%!wi'!$0t$!$/c$wQ1yQ1z!uV&!uS$!$,n$!u_3FfEO4S4d!vs%!vD'1}fd!x'5dQ1mfc!x'YHfG!|v&O1S4e!$4E,!$+4/~Q!$-0$23Q24Q25!u70:f8!u75JfI!t#'!xR+6fh!u45hQ1mfg!u4YLfK!u4+!u1:28Q29Q2:!u$0=f;!u$5MfL!u$31{Q1>!sT%fk!zU+!sj%?f=!sj5OfN!sj+g01;AS4f!sY$<!#;F,<f0f?f0i2Y1p!z[212Y12<!zV%!t6&@!$-`$!t61PfO!t6&!$'y'<f>!s7$Q!t@&;!t@-;f0fBf1!t;EAf?!t;5QfPO4S4g!t>%1!t>&;fAQ4g!v3&;fB!sV,RfQO4!$<=$!sA$C!sA,SfRO4O3Q2=!t00TfSO4!tx$!u?$C!~=&h!wM0EfCO3fsO3S4i!s?$!$1{,2O!$1{3!#B1&3!$42/GO2O1S4j!$6l/x!sF,H!sF%k!#884[!|:$5!z}3wQ1mfv!z}Y[fZO4S4l!{$+i2Z3HF2pB112Zi2[2Hb!s2$[i2\4Hle!#Rc$\i2]2Hl!s2$]!#4B$!{['012Y!vc&B!y5&Q4h!w5$!#5z'!vq-FfDO3ftO3S4m!vq2!tt,XfWO!$==+4jO2O3S4nQ1MQ4k!$7r$4o!vi'!$7r/!sj,ZfYO4!$8#0I!w0%p!w0&S4q!w304fH!w35xQ1mfw!w3Y\f[!#?8'r!#@7'Z!v~%!vv%!vp1012<Q4if0Q4mQ3}!vT,GfEO3!s5$!vP:YfX!vP/k!zD'4p!$={<Q4l!v>1JO!$;?+!#Ww2I!v95yQ1mfx!v9Y]f\!v9+s!v9A!v3%nQ4oQ4qQ40!v70KfIO3S4t!$F<0[Q4sf0O5!um$!uT&!#S1%1!$&_%1g!#Gd@_f^!#5E&2!uq5|Q1mf{O1O2S4u!utU`f_!#9;012Ri2^4Hmax!s4$^!s+$!#P_$!#BZ04rQ4t!uP7!v/&LfJO3!uZJ^f]!tU&!sc&MfKO3O5Q2Hf{Q1mfz!xK%GQ2kQ2G!$:U$FQ2GQ4uf0O3!v-$!s6$2Hf~Q1mf}O1O2!sA$!vO-f1Q2M!v@Rcfb!#>c,v!sw2!z/Vdfc!sw-w!w<&Qi2_2Er!s2$_f!#Tc'!uJ&p+01BQ1mp+01AO!#s|$;^S4x!#BX$!tc+1qQ4TO1!tD6ffe!xW-Q4f!sU$:!s+$oQ1:f0!#;v&:f0f4!#V6,:f1f0n200112Y00012012B12B!#<@7f3f3!v%$2000311!$2B%!#<W&qQ4U!tn8gff!tn+!#=m':f2ff!t|E6!t|21!t|M5f5!t|AV!t|8hfg!t|,!#>S&:f4!#Cj':f5fi!#Ho%:f6!s]$Bp+01!x9$G!#O[50fj!wg/!#UU=1fk!|;1[fY!|;$!#U]E2fl!t4'2S4y!#Ot%y!#Ot/p+01J!#U^A3fm!sn+!#U\I4fn!u,1^f\!u,%!#Tw?5fo!t8-!#Tu1!#9w66fpO!$S`5`!#<a$z!|<%!#=G?7fq!#=G2a!#://!xO$>fr!~k,!$;m+f@Q!$H+'?O!$H+8!t9,@f?O4S4{!#9w%|O1!#pI3!sY39fs!#7Y0!#bc&[!#=Y,!#W&$!#]5=!#q?$!zQ$Gp+01F!zQ66fi!zQJ7!z{+!xJ&ZfX!zQK8!{5+O2S4}!zQ&}!zQ4I!zQB9!{A-!zQJ:!{++!u,&]f[!zQF;!{0+!zQJ<fo!zQ7_!#Ht+!zN@=!{8%O2Q4z!zB1=fq!#3k'>!sT$!x@$Qp+01P!x@6@f0!x@0!vz'!#a,BA!#]$'!vz2!xMEBf2!xM-!#w`%4!#w`+!yk=Cf3!wd1ffdO3S50O5!xC?Df4!s]1gfe!xC+!wd7Ef5!wd7h!wd,!x|@Ff6!x|:!xC@Gf7!#3k2jO2O1S5!#3n/!#3b0H!#3b+G!#3b14e!#3@CHf8!#3@0!#3:&P!#3@,R!#3-,S!#3F,!#3:$<!yx&Pp+01O!yx6?f>!yx8!#b@34|!yaTAf@!ya,5!s`$\Q52!yaFBfA!y&1efcO3!y^ACfBO4S53!s]%!z4%!yX:DfC!yX7g!yXJEfD!yXN4d!yL1i!#:9-2=!sL$!tV$51O2S54!s7$!w{$Yp+01X!w{6H!~u2!vg=I!~g+!vg&lfj!#87JJ!~h/55!x,&5!#873[!#4;AK!~v+!#87KL!~r3ofm!~r'!#H/'^!#H/%]!vm$4xfMf5!x+FN!~^<!}u4O!}u,7O!#>YBOf7!w[+S56!~<256!#n+/_!#>-E;!xu&Xp+01W!xu6GQ54!xvJH!{R3k!wR&!w+0kfi!y3KI!sw3l!sw0O2S57!yH&7!yH4Z!yHBJ!t'3m!t'2!y]JK!sn3n!ul7nfl!yr4]!yr&\!yr'L!sq3o!tT'!z/DM!sa3p!uD4!$0/-!$ho-=fqO2O1S58!s;$!z_8f0!zWC!tN3rO2S59O1S5:!tT,1S5;!zr3;!$`j'!yq0!#q{%!va%!#q^%s!|O8S!|O$!tF'v!uB%<!t~BS!#5f&<!tl+S5=O1S5>!to3>!#jg0fV!tk%Q2!#u_$S5!#^6$?Q4^fpO3Q!s6/r!#ft'!s5$s!#Bw%?Q4^!#^n&!uC1T!uC0w!uC%@!uCBT!uC'@!uC-AO1S5B!uC3B!w4&<!tV1!w@-5A!zq&wf0!zq%!#Zj9x!%ip$O!#ZjF!$jQ1=fy!|37yf2!#<o1[Q2Lf3!#]x+!vH-X!vH0{!vH%C!tX$S5D!vK=X!vK'C!vK-EO1S5F!vK3F!#a//!#6G$!#^:%i2`5bufs!$sx$`!v`1!v@'vQ4^!va@w!sG%!vbIU!vb3x!vb7x!tB+!vc0Q4^O5!xb$>g01<XQ1=fzQ2KQ1=!#7}$>!ts$K!tT$!y8%f2fzg01=5!sR$O2O6!u>/!s8$!u'&!#3U$5C!#3F8Y!%qr$!wT9Y!uK3|O2S5GO1S5H!#3>/I!wc3IO!$m&,2@Q!$f%'!tM-!$q+%Q!sd=BQ2kQ1oQ5FO2!yl%5CO2Q2m!s0$Q!$f'3!#6{$5EO2S5JO2S5KQ1\Q5J!$@s$5LO!$f621IQ5JO1S5MO2S5NQ1VQ5M!$<\$5OO2S5PQ2vQ5KQ5LQ5NQ5O!$<\K5J!sp$!sQ$!t+%Q!$<\:!sQ%5Q!$<\0>O4S5RQ5PQ2}Q!w:%S!u1$hQ5HO2S5T!$e1'!w}3Z!w}3}!#9e1S5UO1S5V!sv&1IQ5UO1O2S5WQ!$Wb%SO2S5XQ!$WW+SO!$WW'T!$L^&S5Y!s/'Z!$Vo%!$W?%S!$W?+!x8$MS5[!$W90T!$W915\Q3mQ5YQ1A!$>a4PQ1Af!to$]!$>fC!$Td,p!$OsB!wQ$VQ1hf0O2S5^Q3{!tc-J!$Ns+=p+01C!#4u$_f5!$=N/!$NS$!$N_;fAO4O6Q5Dg01=S!}?$gQ!xH%5SQ5TQ5VQ5WQ5XQ5ZQ5[Q!v#/!v&7!$Y#aZ!$`N/S5`!vM+5`!$SBPVf0!wZ%aQ1Vf1f2O2S5b!v^/!s+$Kf0!uh$_f7O3!vUMO3O6!s0$^!tD$Z!s+$!$A/$!s8%Tftf1f:fYf7f[O:ftf0!sX&X!sF$!$-V%!$-hE!#72+f2f1O!$+]05f3O3!#@x,!#7p%!s=$f|!s<&<Q1|!sJ%!$1V$!sa%8!%5s$!$1_/4aQ3h!$1Z7!tk$WQ4bQ2L!$1P%Q!$1K'!tC%!sw$p+01@O!%:6$!$#=0:O!#R/&27!#El$EQ!%3~::O3O2!sN$Q1!%:Q%!v#09f8!#=o7a!#=o-p+01E!{{%c!#A<Aa!#=o&c!#9//d!#8I2d!#=l%:!s+$Xi2a2H!s8%a!$48'!xN%8f1f0!$A|$!s6$!$d&$8!xX/!s+$;!s+$!$+g$!$Om%f5f4f3f2!y2$6i2b2l0n3001312<12b0000102016112>12=!s=$;!tw%!yO'FQ1<f1!#G&-1!#h-9R!#AC/u!vO%e!vOBR!vO'e!vO0f!vO3f!#G#0!uc-<Q2LfoO2f0Q2k!#G:$O2!s1$?fpO2!vk'!%1#/58O2S5gO2g01>2S5hQ58!#<V:!u#2NQ5g!#9X,iO2S5jQ1\Q5i!#<n%k!#<n7iO1S5lO2S5mQ1VQ5l!#<n%nO2S5oQ2vQ5jQ5kQ5mQ5n!#<nLi!sp$!#<n$!t+$p!#<n;!sQ$5p!#<n04O4Q5oQ2}Q59O!$Qz&5:!$R5$!#D[4sfq!#DZ$S5qO!$Ri,5qO1!sZ,!vS4Q!#=A2t!#=A3r!su0!%Jg$!#8{/bQ3fQ3jQ3kQ3mQ3ef4Q3lO1!#<:9!#<0P!#9XYtQ!$f6%vQ13Q1RO1O3!$ki3y!$sC>!{$$J!x+$^Q1Mf1!$,b%!$cs&2O2Q1Mf2!$eV5!#=R'5Hf9fc!#9k&i2c!$e#$!$eG$c!#9{4i2d!sH%4!s6$d!sN%i2e5cstr1!s5$e!s+$!#:H02O6!t}$!$TQ$_!s+$!$TQ;fFf2f7f4f5f6f3fEf1O=!#3:5G!#\g+F!#\gCGfF!#3%,s!#3%2sO3!$D'$[!tu-]!tu-T!tu-!u%%9frf0f8!ts$7f4f2f3f1O>!sB$X!sr-]!sx-!ui=jf0fgf=fefdf;fafAf?!sr'f0O!vw%!s0-!s@$!$X8$!vk%;i2f2b!#O4$f!#=g$Q!$+k'}Q1mf|!#F=$tg01?V!#7'+!vK7bfa!vK-u!#=J%!sS%oQ1o!#=>,Q4a!$#R,0!$#R04bQ4v!#=?1!sl$4wO3!#:J1!uC&!u'&!tu$@P!tu,OQ!tV/O!tV2!#>q$!tVSO!tV>!ss&1!$-x,101f0fY!sT&_!s+$2!xE-!#BR&yf5fXfrfUO!#c%$!#Bv$!x{%\!s+$]fu!#Bh':i2g2E!#O3$gfD!s>,!s8$X!s8-Xi2h2E!t@%h!y'<hf1!zU$4f3f!}+'!#>&-!t\0!%KL<!sX-]!%KAA!sL%`i2i5iov!#VP%i!s+$!sG%1!#?30!#?,Z4`!#?,,Y!y1,!$8D&YQ1mfXO!$;7W=f<!{X+!#>l=4]fV!#>l,!sk%4S!#:#%!#>w%W!#>w+!s]$!$buL<Q1BfRfQ!#i=+4NQ4B!#i0;4OQ4C!$\,&!$X;<PQ4D!#;o$v!#h<%v!$X80T!$X89RQ4F!#gpD4SQ4GO3fW!#G4+<fWQ1mfV!tX3_Q4HO3S5w!$X8&5w!#ml'!$X84YQ4I!#fy4!$p&-!&#9$JQ1;f7O2S5xO1S5yO1S5zO1S5{!#nw1AQ1W!s%$IQ!sQ%|!sG+2!s063S5}!$piG48Q5{!$oj0!%8@%!sz'!s>%S5~Q5~Q5|O1S60O1S61O1Q!$p_M4:Q5zQ6!sZ+!s]+]!s]&5~g01AJS62Q5yQ60!sO>Q62Q5xQ5|!#D1&|O2O<O<!$q@>5}!#Fh@4!$jE&9f8O3!z2$6!s'$4Q1\Q63!#Fd$65!#Fd663O1S66O2S67Q1VQ66!#Fd$68O2S69Q2vQ64Q65Q67Q68!#FdK63!sp$!sQ$!t+%:!#Fd:!sQ%6:!$r2469!$r22\O2O2S6;!#EP-6;!#FG64{!v2&;f:!v2'<!s]0<!s]0f;O2S6=!sH0=!yZ$-0Q!#X<6!%2R$!s+%!$s/$f1Q5]O4!%2d-!$sBc!%;$-!&V:'2S6>!%2vgY!s+,6>Q3WO3!s'&!%4$6!$t\93O6S6?!#GXD!s+$U!vl&5^!~x/!%-f,!~o8f3!#Gl4!s+$!$uB5_Q1mf^!#:,O5!$Y`%f>f=!yA$1O3!#5l'!%bc$f1f5O!#HK$!#[j$!#H<5!s+$!$uiM!s+$!%O5$Y!#>&%!#Yt%1020121!$[^,!sM%!s2%B!#>}'!$E/$1!sR%B12B!ssDfDfCfBfAf6f5f1O7!%SU+EO!%`Y&!#]D1Pf0O1g01AnS6@Q2fO1Q!%Qq%eQ2h!#57&EQ!%1@%!%$o$2Q2hO3Q6!#jx$A!$wf$O1S6A!x2%Q6@Q47O1!s\,2f1!s\&!#f7%6BQ6A!sF,3!%K6$!sF+g01BG!t:%!$J1%!#@L$1!#]L/!#YM%!tt&6B!yL$=!s+$>!%4g-HO2S6CO1S6DQ1h!#6l46CO2S6!s9$6C!#6M%F!#6M36DO2S6GQ1VQ6D!#6E%!t$$IQ2vQ6EQ6FQ6GQ6H!#6ELC!sp$!#6E$!t+$J!#6E;!sQ$6J!#6E0BO4Q6I!#6E2H!#6E$K!#5D/K!#5f0JO2S6L!sH0LO1S6M!#5i;!#ToEs!#4SUW!%@K06NQ6?O7S6O!%&',Bh!#UeXVQ3@!%Ig&6!#4pO!xh0f0O2S6Pf1O2S6Q!{Z&1Q1hO3Q4a!#4k>!#up';fLO2S6RO1S6S!yR$Q6Sf3!#hg/!#hU1!}[%!%;K/e!#Nk$!%;F:!%_?034O2S6T!%_B5FO!%_B&!sJ%UO2S6VO1S6WQ!%_K-!%<3&!%_K+34O2!#D_$!%_Kf!%<\2!#4#%!u4$!{u%X!#426T!#42-!#lg&Q5a!sF,!#3t4YQ5b!sF,!#3t5CL!#3tRY!#3t1!w9$!#3b43!}B$ZQ1\Q3!$?#$S6[!#3b3!wO%\Q1V!sk$sO2S6]O2S6^Q2vQ6ZQ6[Q6\Q6]!#3bK32!sp$!sQ$!t+%_!#3b:!sQ%6_!#3b0CO4S6`Q6^!#3e2I!#3e$aO1S6b!#3F,a!#@J$cQ2}Q3^O1S6d!sD&3_O2S6e!#3_r6?!#szG?Q!%aP%!#3j'fO7S6g!#A1'6f!~zRf1Q1Vf0!wn&hO2S6iQ1Vf1!s8$!~i<!#He+!~q%MO2O1S6jO2Q6j!~k?!y,'UO2e!~w76X!~wA!~`4G!~`+6MO2S6k!tX%l!~]0H!sP'!~]+6!u$&m!~`]Q1qfJ!~R46WQ!%jA&Q2iQ2jQ2lQ6VQ!%i_$FO1Q6UQ!zK%6bQ6cQ6dQ!yf+!%`e%1ClQ3L!%UB,LQ!%`4$NO!~L$!%U-3!z6E!#9{+!#IAG!%S6'Z!#hD'!yoP6Q!|\'cQ1d!#9e$n!yf=6j!#9?%!yRA!%db$!#H]$V!#SH$6!$vw&!tM$A!vx5!#5:%!#M/6R!#Lc`!%VB$U!}A+o!}<,o!#~EH!s+$!%_a-!uK'n!%_E/!%_`&2O2!%_L1!%_F5ZQ6jfJfF!#I{/!%_29!%Pd$3`fF!vV6!#o{3!zb'!%\y2g01DX!s-%E!sE%dO2Q!%\zDo!#Bc}!%e3'!#Or94O6!#QI-z!wvNU!u~-!#B9/1!w{&!%Vz6!#A~7P!#41$p!{b&pfMf6fDfI!#LD%!x%%Oi2j!#pa$!#fD$j!s<%!xE7!#r7&F!#r7$F!%W+>6W!#6f@!#6;,IQ1mfH!#Ar/_!#ArRQ1qfK!#6&-=Q1kQ6LQ1k!tH&!t=4!$tQ$!t/=!sy+i2k1n!s~$k!s~$o!#7?%!s0$!t&,f0!stH!so$2!$;z:f!sO'!&-&3!uX4k!tX,O2Q2XfJO1g01EjfJfIfEO3O6!#:9/6LO3f7O6Q6mg01GSQ6L!#OE5LO2S6qQ1\!v[$bO2S6r!#OE4MO2S6sQ1VQ6!$<:%6tO2S6uQ2vQ6qQ6rQ6sQ6t!#OELL!sp$!#OE$!t+$v!#OE;!sQ$6v!#Ba0DO4Q6u!#B^2J!#B^$w!#N{/!%'5%}Q6R!s>+6SO2!#4@;!#BdT!#Ah,3x!#:wPi!#|9%jO2S6x!#AWKQ!~J%yO2Q6yf6!#;'/O!~7AO2O6Q6l!#X<+Q6T!s3-2AQ6DQ1hO2!#rh-l2N!%S@$lf0O1i2m1rn10212B12m01021112W1112k!sY$B!s+$mQ2RQ5h!#VX72>O2S6zQ1\Q2>!z9&{!z942?O2S6|!xz$?!z9&}O2S6~!z9$zQ6{Q6|Q6}!z9L2>!sp$!sQ$!t+$70!&&#;!sQ$70!z91=O4S71Q6~!z<3C!z<$72O1S7!&%G,72O1O2S74Q2}Q2_O1S7!$Kh$hQ2`O2S76!zH5!%YID!#:jV!#Bj$!#UN&!sSEtQ!%kY'O7!{;;!#8v'!yJ$Q3dO2f0!zLR2C!y<$!wk&!v{%73Q74Q75Q!v>~!v>8W!v>IW!v>U!#f_+M!~0,jO2!vPV!$80-!{+%7O2S78Q5h!zr$!vaF!#P~oNQ6f!$2h1!$HvEEQ6PQ6h!~T%3{Q6x!#Ec0f0Q6Mf6!$Hj/!v<H!#<P+g01I<S79Q19Q77Q2B!&Cw&!#OY+@O!#g$&Q2!%p7,A!sB&O!&=BW!t@,QO3!#\o278O!&=06@!#Q2'78!$2{,!#@X&!t_'Q2VQ77!#\[l!s4-!&=$%CO1O3e!#@|&p!tH,77O3!sG,!w8$Q!s+$!#l[$!$+,$7!$'mBi2n3Ha!s3%n!sS?!#kR'!$-j$!#mb5i2o1!$DU$oi2p2mp!s2$!s+%!#Aq$4o").
Qed.

Definition iov_ok (mp : word -> option byte) (iov : word * word) (bs : list byte) : Prop :=
  snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^64 /\ bytes_in mp (bv_unsigned (fst iov)) bs.

Lemma gather_iovecs_ok : forall mp iovs bufs,
  Forall2 (iov_ok mp) iovs bufs -> gather_iovecs mp iovs = Some (concat bufs).
Proof.
  intros mp iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  cbn [gather_iovecs fst snd] in *. subst l.
  rewrite <- (wa_unsigned_id b). rewrite (read_bytes_map_bytes_in _ _ _ Hb Hlen). rewrite IH. reflexivity.
Qed.

Lemma iovs_total_ok : forall mp iovs bufs,
  Forall2 (iov_ok mp) iovs bufs -> iovs_total iovs = Z.of_nat (length (concat bufs)).
Proof.
  intros mp iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  cbn [iovs_total fst snd concat] in *. subst l. rewrite length_app, IH.
  rewrite unsigned_lit by lia. lia.
Qed.

Lemma read_bytes_aux_wr_at : forall segs m a n k,
  wr_at segs m a n -> Z.of_nat k <= n ->
  exists w, read_bytes_aux (wview segs m) (wa a) k = Some w.
Proof.
  intros segs m a n k W Hk. destruct W as (Ha & Hn & H). revert a n Ha Hn H Hk.
  induction k as [|k IH]; intros a n Ha Hn H Hk; cbn [read_bytes_aux]; [eexists; reflexivity|].
  destruct (wview segs m (wa a)) eqn:E.
  2:{ exfalso. apply (H 0); [lia|]. rewrite Z.add_0_r. exact E. }
  rewrite wa_succ.
  destruct (IH (a + 1) (n - 1)) as [w Hw]; try lia.
  { intros i Hi. replace (a + 1 + i) with (a + (1 + i)) by lia. apply H. lia. }
  rewrite Hw. eexists; reflexivity.
Qed.


Inductive node : Type :=
| NWritev (fd : Z) (bufs : list (list byte))
| NOpen (path : list byte)
| NRead (fd : Z) (buf : Z) (count : Z)
| NClose (fd : Z)
| NIoctl (fd : Z) (req : Z)
| NSetTid
| NExit (code : Z)
| NBrk (req : Z)
| NMmap (addr len prot flags : Z)
| NMunmap (addr len : Z)
| NMprotect (addr len prot : Z).

Definition pure_input (no : Z) (args : list word) : SyscallInput :=
  mkInput (Z_to_bv 64 no) args (fun _ => None) (fun _ => None).

Definition node_input (n : node) : option SyscallInput :=
  match n with
  | NBrk req => Some (pure_input 214 [Z_to_bv 64 req])
  | NMmap addr len prot flags =>
      Some (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags; Z_to_bv 64 (-1); Z_to_bv 64 0])
  | NMunmap addr len => Some (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len])
  | NMprotect addr len prot => Some (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot])
  | _ => None
  end.


Section AtNode.
Variable segs : list Segment.

Definition at_node (n : node) (ms : machine_state) : Prop :=
  match n with
  | NWritev fd bufs =>
      ms_svc_pending ms = Some (Z_to_bv 64 66) /\
      (fd = 1 \/ fd = 2) /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 12 = Z_to_bv 64 (Z.of_nat (length bufs)) /\
      (1 <= length bufs <= 1024)%nat /\
      Z.of_nat (length (concat bufs)) <= MAX_RW_COUNT /\
      ms_rom ms = seg_rom segs /\
      bv_unsigned (areg ms 11) + 16 * Z.of_nat (length bufs) <= 0x800000000000 /\
      exists iovs : list (word * word),
        bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (iovec_bytes iovs) /\
        Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                               bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                               bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs
  | NOpen path =>
      ms_svc_pending ms = Some (Z_to_bv 64 56) /\
      areg ms 10 = Z_to_bv 64 (-100) /\
      Z.ldiff (bv_unsigned (areg ms 12)) open_ignored_flags = 0 /\
      ~ In (Z_to_bv 8 0) path /\
      ms_rom ms = seg_rom segs /\
      bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]) /\
      (* In the linux-process-semantics model, read_cstr_aux tests access_okb at every byte, so the NUL lies below
         TASK_SIZE (appended, as in the simdjson source's projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v l.489-490) *)
      bv_unsigned (areg ms 11) + Z.of_nat (length path) < 0x800000000000
  | NRead fd buf count =>
      ms_svc_pending ms = Some (Z_to_bv 64 63) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 11 = Z_to_bv 64 buf /\
      areg ms 12 = Z_to_bv 64 count /\
      0 < count <= 0x7ffff000 /\
      buf + count <= 0x800000000000 /\
      wr_at segs (ms_mem ms) buf count
  | NClose fd =>
      ms_svc_pending ms = Some (Z_to_bv 64 57) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd
  | NIoctl fd req =>
      ms_svc_pending ms = Some (Z_to_bv 64 29) /\
      0 <= fd <= 2 /\ req = 21523 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 11 = Z_to_bv 64 req
  | NSetTid =>
      ms_svc_pending ms = Some (Z_to_bv 64 96)
  | NExit code =>
      (ms_svc_pending ms = Some (Z_to_bv 64 93) \/ ms_svc_pending ms = Some (Z_to_bv 64 94)) /\
      areg ms 10 = Z_to_bv 64 code
  | NBrk req =>
      ms_svc_pending ms = Some (Z_to_bv 64 214) /\
      areg ms 10 = Z_to_bv 64 req
  | NMmap addr len prot flags =>
      ms_svc_pending ms = Some (Z_to_bv 64 222) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len /\
      areg ms 12 = Z_to_bv 64 prot /\ areg ms 13 = Z_to_bv 64 flags /\
      areg ms 14 = Z_to_bv 64 (-1) /\ areg ms 15 = Z_to_bv 64 0
  | NMunmap addr len =>
      ms_svc_pending ms = Some (Z_to_bv 64 215) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
  | NMprotect addr len prot =>
      ms_svc_pending ms = Some (Z_to_bv 64 226) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len /\ areg ms 12 = Z_to_bv 64 prot
  end.
End AtNode.

Ltac at_node_red :=
  cbn [at_node]; unfold areg; cbn [ms_regs ms_svc_pending ms_rom ms_mem MSsvc MS];
  repeat match goal with
  | |- context [reg_get ?R ?r] =>
      let p := eval vm_compute in (bv_key r) in
      let R' := eval hnf in R in
      change (reg_get R r) with (match tget p R' with Some v => v | None => w0 end);
      cbv beta iota delta [tget]
  end.

Ltac split_spine :=
  lazymatch goal with
  | |- _ /\ _ => split; [|split_spine]
  | |- _ => idtac
  end.


Definition eff0 (r : word) : resp := mkEffect r [] [].
Definition efferr (e : Z) : resp := eff0 (errno_ret e).

Definition strip (eff : resp) : resp :=
  mkEffectU (eff_ret eff) (eff_writes eff) (eff_zeros eff) (eff_unmaps eff) (eff_copies eff) [].

Lemma nret_strip : forall ms eff, nret ms (strip eff) = nret ms eff.
Proof. reflexivity. Qed.

Lemma strip_mkEffect : forall r ws zs, strip (mkEffect r ws zs) = mkEffect r ws zs.
Proof. reflexivity. Qed.

Lemma strip_with_copyins : forall R eff, strip (with_copyins R eff) = strip eff.
Proof. reflexivity. Qed.

Lemma strip_strip : forall eff, strip (strip eff) = strip eff.
Proof. reflexivity. Qed.

Definition open_result (mo : Model) (ent : FdEntry) (eff : resp) (mo' : Model) : Prop :=
  (exists e, In e openat_errnos /\ eff = efferr e /\ mo' = mo)
  \/ (let fd := alloc_fd (m_fds mo) in
      fd_lookup (m_fds mo) fd = None /\ eff = eff0 fd /\
      mo' = with_fds (fd_insert (m_fds mo) fd ent) mo).

Definition nstep (n : node) (mo : Model) (eff : resp) (mo' : Model) (evs : list event) : Prop :=
  match n with
  | NWritev fd bufs =>
      mo' = mo /\
      let bs := concat bufs in
      (bs = [] /\ eff = eff0 (Z_to_bv 64 0) /\ evs = [])
      \/ (exists k, (1 <= k <= length bs)%nat /\
                    eff = eff0 (Z_to_bv 64 (Z.of_nat k)) /\
                    evs = map (WriteEv (Z_to_bv 64 fd)) (firstn k bs))
  | NOpen path =>
      evs = [] /\
      if (path_max <=? length path)%nat then eff = efferr ENAMETOOLONG /\ mo' = mo
      else match path with
           | [] => eff = efferr ENOENT /\ mo' = mo
           | _ => if path_eqb path dot_path then open_result mo FdDir eff mo'
                  else match fs_lookup (m_fs mo) path with
                       | None => eff = efferr ENOENT /\ mo' = mo
                       | Some _ => open_result mo (FdFile path (Z_to_bv 64 0)) eff mo'
                       end
           end
  | NRead fd buf count =>
      evs = [] /\
      match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
      | None => eff = efferr EBADF /\ mo' = mo
      | Some FdDir => eff = efferr EISDIR /\ mo' = mo
      | Some (FdFile p off) =>
          match fs_lookup (m_fs mo) p with
          | None => False
          | Some data =>
              let bs := file_read data off (Z_to_bv 64 count) in
              eff = mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) [] /\
              mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo
          end
      | Some _ => False
      end
  | NClose fd =>
      evs = [] /\ 3 <= fd < 2^32 /\
      match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
      | None => eff = efferr EBADF /\ mo' = mo
      | Some _ => eff = eff0 (Z_to_bv 64 0) /\ mo' = with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo
      end
  | NIoctl fd req => evs = [] /\ eff = efferr ENOTTY /\ mo' = mo
  | NSetTid =>
      evs = [] /\ exists t, eff = eff0 t /\
      match m_tid mo with
      | Some t0 => t = t0 /\ mo' = mo
      | None => 0 < bv_unsigned t < PID_MAX_ENVELOPE /\ mo' = with_tid t mo
      end
  | NExit _ => False
  | NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ =>
      evs = [] /\
      match node_input n with
      | Some i => syscall_spec i mo (Ok eff mo' evs)
      | None => False
      end
  end.
Definition nexit (n : node) (mo : Model) (code : word) (mo' : Model) : Prop :=
  match n with
  | NExit c => code = bv_and (Z_to_bv 64 c) (Z_to_bv 64 255) /\ mo' = with_halted code mo
  | _ => False
  end.

Definition minv (mo : Model) : Prop :=
  fd_lookup (m_fds mo) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) /\
  fd_lookup (m_fds mo) (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) /\
  fd_lookup (m_fds mo) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) /\
  (forall k c, fd_lookup (m_fds mo) k = Some (FdChannel c) -> bv_unsigned k < 3) /\
  (forall k p off, fd_lookup (m_fds mo) k = Some (FdFile p off) -> fs_lookup (m_fs mo) p <> None) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileW p off)) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileA p off)) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileRW p off)) /\
  (forall t, m_tid mo = Some t -> 0 < bv_unsigned t < PID_MAX_ENVELOPE) /\
  (forall k s, fd_lookup (m_fds mo) k <> Some (FdSocket s)) /\
  (forall k i w, fd_lookup (m_fds mo) k <> Some (FdPipe i w)) /\
  (forall k rd wr, fd_lookup (m_fds mo) k <> Some (FdDevNull rd wr)) /\
  (forall k, fd_lookup (m_fds mo) k <> Some FdUrandom) /\
  m_vm_lazy mo = [] /\
  m_vm_materialized mo = [] /\
  (* LPS adds four fd kinds (State.v l.3268-3271), excluded like the others,
     and the launch fact m_channel_reader that writev reads (pinned true by Run.valid_input, l.4606; no node step
     writes it), carried as the simdjson source carries it (projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v l.685). APPENDED, so every pattern
     that names a prefix of minv keeps its meaning. *)
  (forall k i s st, fd_lookup (m_fds mo) k <> Some (FdStream i s st)) /\
  (forall k c, fd_lookup (m_fds mo) k <> Some (FdEventfd c)) /\
  (forall k f, fd_lookup (m_fds mo) k <> Some (FdDgram f)) /\
  (forall k i af, fd_lookup (m_fds mo) k <> Some (FdAnon i af)) /\
  m_channel_reader mo = true.

(* the launch fact in_channel_reader inp = true is a premise now (Run.valid_input
   pins it, Run.v l.4606), as in projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v. *)
Lemma minv_init : forall reserved brk mbase sp lim inp,
  in_channel_reader inp = true ->
  minv (init_model reserved brk mbase sp lim inp).
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#$~Hp%1p%2p%3p%4p'2g0000S10g000PS11g0010S12g001SS13g0021S14Q!s%1g002VS15O1O1O1S16!s/%O1S17O1S18Q18O2S19O1S1:Q!s6$Q18g003]S1;g01Iig0085S1<g00MoS1=g01JcS1>f0O1g00Z\S1?O3g00MQS1@Q10Q11!sj$1KcS1AO2S1BO1S1Cg00IKS1DQ1Bg00STS1E!t=$Ag008lS1FQ17g00BQS1GO2S1Hg01L[S1IQ1HO1S1JO4Q!sd$Q!s_'Q!sZ';KS1KQ!u^$2S1LQ1IQ1LO1S1M!sZ:Q1K!v@$!v8%2S1N!sZ$NO1S1OO4g00T4S1PQ1BO1O3O3O3S1QQ!u:$7ZS1RQ!v-$3;S1SQ1AO1g01MSS1Tf0Q1HO2g01NKS1U!t>$JO2S1VO3Q!s]$Q!sX&Q!sS%LO2Q!sN&MO2S1W!sN:N!sN,OO2S1X!sN&!wx%!sT02f!uH$Y!sV'If0!uZ%Z!wm$:RS1[g00=GS1\Q17f2O2S1]Q1Kg00;i!v2&S1^O2S1_pB1000i201cpB1120i211k!s1$1!tO%g01NmS1`!tW53!t%%a!tW%g01O]S1bf1f0O!s?$cO3g01AnS1d!s`'0Q12Q13Q!zh'S1eO1S1fg01PUS1gg01QJS1hg01R=S1if;f:f9f8f7f6O6O1f2!wC$0AS1jQ!sb%kO3O1!u='23off!u4$2i231p!s1$3!uE/Q!u@&d!uC0!u:,S6S1l!u:,m!t+&122!srVnS1n!sr,o!sr_TfS1p!sr,q!srA!si%8O1S1rg01U^S1sQ1i!vg%f5f4f3O6S1tO1!t/$8f0O2S1u!z3&[Q1GQ!yS%!yo$vO2S1w!s>$vg01VRS1xO2S1yO2S1z!wB'41t!tS$4S1{!yQ+W[S1|!uL3Y!uL+XUS1}!z~'~O3O1i251s!sn$5!uI18Q1=!v==YMS20!v=+21!sq%61w!sk$6i271i!s1$7!s|1=!s|@ZES22!s|,3!s|%82wr!sl$8i292rd!s2$9!s~1!sx1T!sj%!s~+[=O2S24!x2+1!~r':g01\5S25Q1i!wq,f2O6S26O1Q1PQ19O1S27O3S28!s]'0!xZ%29g01\mS2:Q!sT+!s>$;O3S2<!vh/g01]mS2!ur4T!y1$!tx,^gS2>f!uz%3O2S2?!uz%:2s!x\%:!wr-!vz0g01__S2@!xk=`ZS2A!xk&2B!v'+0!vh1;!sg=aRS2C!sg'D!tg%;1!~^%;!yT2g01bJS2E!x[=cCS2F!x[,G!sv%<2a!sw%<!uY1<!vc%d;S2H!w4$S2IQ1?O3S2JO2!s$Gi2=1lpB012=Q1@g01e:S2Kg01ehS2Lf1O1Q2K!xP'!wf+Q1QQ1HO2Q1VO3S2M!sG9LO2Q1WO3S2N!sG9NO2Q1XO3S2O!y,-!sM2!~\$2PQ1ZO3S2QQ!#8}&!wm/S2R!sg'`!sj8!vk$SQ1cO3S2T!wE'fQ1gf4f2O2Q!#7h-!sz$!#5tJ2SQ1mO3S2UO1S2V!sb5S2W!seBoO3S2XO1S2Y!se7Z!seBqO3S2[O1S2\!se7]!se$!#5c%Q!#5^32PQ1~O3S2^O1S2_!s\$!#5K%S2`!}d/!tI521O3S2aO1S2b!sY$6!s+$!z]&S2c!se'=!se93O3S2dO1S2e!sY$8!s+$!#4s%S2f!se'd!x?50O2Q24O3S2gO1S2h!sZ'iQ1RQ!#4B$!#3r0Q!#3m5Q1Qf3O2Q2!|@$jO1S2!#?\$!#3V5S2l!su&!#3T32PQ2BO3S2mO1S2n!sV$!zW+o!tS';!s\6DO3S2pO1S2q!sV$!#36%S2r!u1,!#3432SQ2GO3S2sO1S2!#5W$!~v0S2uQ!~^9S2v!s;5!~\$;Q1@Q1rQ1j!#7T%w!s4$RQ!~;%!}x%!}]%!|z2!|]1Q2Lf!#AY%!|bBS2x!st$!|+$!{K%!zj&!}v%rf1Q!#>K$z!si-4Q!u97i2>1o!u>$>g00[<S2y!xa$HQ1i!#:^+f1O6S2zO1S2{O2!t3$=Q1>!#5;${O3g017fS2|!s=&2O1!s0$!uzX7!uzH!uwAQ2w!ux$S2}!u{2S2~!sU$!}V$!|u%!|<%!{f%1<Q1:Q25Q1tO1Q27!#Ie'29Q2:!s<&;!s<%!{=%!ze%!z5%2u!v9%f0Q1?O3!w45!s$7i2?1b!wH$?g00JIS30!vU<!xg;!uKA!~3/!u'=!x#+?O3S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2Q2y!#3M+VO2Q30Q2NQ3B!s?0W!s?&OQ3A!s?0X!s?&RQ3@!~D'Qg01I<S3CQ17Q1Hf2O3S3D!{+$y!wS$O2S3E!u[&!sL+3O3S3Ff0O3!ur$!sC15O3!s@%!#5J,=!s1'f1Q1V!s6-!s]'Lf6O3S3GQ1W!sD6N!sD%HQ1XQ1j!sA$n010!s#$20000S3I!s701S3J!s71!#P@+5O1O2O3Q1[!#I^%7O2Q1^O2i2@1H!{P$@i2A2E!{\%Af1!uX34O3S3K!x[$!u\0V!t3,4O!xs$LO3!#8Y&R!sl/!#E&$!sh,8f2f1O3!|{%S3M!s;&1!vg+!s^'!sM$!y}&N!sU%Q3N!sU&3f2!sj'g01f\!t7+f1n20!v,'1!vP$!~3$012?i2B1a!s1$BS3O!t|&3M!ur$?!s+$BS3Pf0Q1Hf7f2!u#'!s5$O3Q2|!s3%!s+$!vp'0!vp&!s}$1Q2yg0151g01gQO2S3Q!sP+!#CU%^O2df8f0O6pB212Ai2C2H0!s2$C!sj$@!s+$A!v%'Kg00Z<S3R!y};!ym,5O3S3S!ym;!sD$T!ym>U!ym3VQ!xC$3G!tW$!|$2Lf7!{c'!{}2Lf9!{}C!tp9:O3S3W!tp<!{K;9!{K3;!wY+!{F%D2E!#K9$D!{F3Lf8O3S3X!{F5W!t-,8!{F%YO3Q3OQ!y6%Lf;!y6/Lf;!y6,L!#9U&!|U-0O3Q3RO3S3Z!#Sf$!to,A!yP&!sX1Q1L!sY&Q!yZ0L!yZ'!y<%f<f0f7O7!yV$D!y\4D!s|'XQ!yWENf9O3!wD<Q!uw%W!xz7Nf;!xz:Nf=!xzC!t>;!wF+=!wF%[!xQ/?!u}&S3\!xT'E2E!vo%E!xT3Nf<O3S3]!xT5X!t4,<!t4%^!xT/Nf?!xT/Nf?!xT,NQ18Q3Z!yf31!w|'1!#I_$D!xR@N!sT+!sl0!s?-!xk0N!xk0D!xq&@f0f;f7O8!xm$E!xs4!ws+]!xs5!w@%Q!um$2|!s>4!s6+SQ1Ap-0f0g019iS3_g0141S3`n10112>0002!x+&i2F1e!tG$FS3ag01:FS3bQ3[f0O6Q!s`$:bS3cQ3\f0O2!t}5n0112?01020101f0f2!sL&!uQ%?!{F/!sR<D!sR4A!sR<A!sR4!#8~$1Q30Q2xQ3?Q!#E^-3F!{$$=!{9:0Q1VQ3V!#6K2d!z%'b!#Yq$!#4a$!#FQ09O1f5!#FQ-12@f0!t60!#<f'b!#en$O2S3e!xC&!sm'8O1f4!sm&S3f!xG0V!xB6!s-+3`Q3_!s%Gi2G4chani2H6offseti2I2ski2J2idi2K6writeri2L4sidei2M3ctxi2N6family!wR$;000>1012G2012312H!s-;001012I2012J12K20129128003!s8%L12:1012M1012N!sM&<Q3_!z]0!t@$!zX'gQ3b!vj,5f4!vj%hf1!zd$Q3cQ3_!#DB$ii2O2H1!y<$O!sf$CQ1dQ3fO!{O&@!#6W@L!#A|$j!#;>:4!#6u=S3k!y`3lQ!x`$3S!zEC!t<97O3S3m!t?>n!t?3o!vF,6f5!zy9;O1!#E3$!zy=WQ3h!zh2:O1f6!zh+p!zh0WQ!wj27f6!wj%q!wj+i!wZ4p!wZ83I!tJ%3m!vRC!v4<r!tW,8f7!u{9=O1f9!u{AXQ3q!u{2<O1f8!u{+s!u{0X!u{39f8!u{%t!u{>sO1S3u!zZ7!#8>&qO3Q!t92!sA'aQ3bQ!t,<!s}+!#6L11O1!#6D-!sD_!s+$!#Gv$3!#7-,WQ3>!#7-,U!#7-7!#6e+l!#6e&S3vO3Q3_!#6M@l!#6M+w!#;R1V!wJ&3v!#:`%!v2'C!z#6lQ!sf$!}S7!|V,l!|V'S3x!tj=!#EY'l!#4M+y!tj2!|3'3x!tjFIQ!sf$!{k7!{E,l!{E'S3z!tj=!#Ao'l!}M,{!tj2!zz'3z!tjE!z<+{!#?o8!zT&!sp:!yf&0!yf$0!zJoQ2Ve!zN:ZQ3=!zN-X!zNBn!zN,|!zNFn!zN,}!zN;|!zNI}!zNDn!zN,~!zNFn!zN+40!zN;~!zNH!sf$!zNAn!zN+41!zNFn!zN+42!zN:41!zNM!sk4!zN0!sp;!zN~2Y!zN;]Q3<!zN-[!zNBp!zN+43!zNFp!zN+44!zN:43!zNH!sf$!zNAp!zN+45!zNFp!zN,6!zN:45!zNI6!zNDp!zN,7!zNFp!zN,8!zN;7!zNN8!zN@7!zN~!zN:\!zN;~Q3;!zH$}Q30Q1wQ1y!u0$!#k;$r!u9$8!#K>%_Q!#PX6!ss$F!#A5&8f1O2f0O6S49!sX$c!$-@&]!s>$!#PX%Q!sD0]Q1x!sD/O4pB!t%+4!tv$`Q3!$;9$|Q2^Q!#g7$1!#OC@l!#GH14:!x]'}f3O1O2S4;!|bF}f2!sS%<!|`;;!y0F!#K553O3S4=!#Iw:3!#K5=!uO3>Q!tk$3j!v4CWQ!#he34?!u_,!$=%$4@!~+F}!#gw%4A!~&;@!~&FUQ!sf$3H!~&?}f7!t9%B!~$F}f6!sS%C!}~;B!}~NC!}~@B!}~~!}~:_!}~%5!}x-cQ39Q1!#}t'a!#9H@20!#9H+D!{dE20!#9H+E!{f;D!#9HHE!#9HB20!#9H+F!zBE20!#9H+G!zD;F!#9HHG!#9HB20!#9H+H!zFE20!#9H+I!zH;H!zHNI!zH@H!zH~!zH:b!zH%6!s+$7!zN-fQ3!$/O'=Q2d!zNB2!zN,J!zNF2!zN,K!zN;J!zNIK!zND2!zN,L!zNF2!zN,M!zN;L!zNIM!zND2!zN,N!zNF2!zN,O!zN;N!zNNO!zN@N!zN~!zN:e!zN%8!s+$9!zN-iQ37Q18Q2g!#rG+1!#ok%!#?#?4>!#tz124!z_?2!#H@:24!#>^X2O3!#>[:2!#>[K!te%4=!ueCWQ!#yP2!ue@W!ue5W!ueN3k!t+&T!{I8!tH?X!tH5X!w/O!zg&!sk4!{#0!sp;!{#~2he!zs-8Q36Q2yQ1:Q27!$/L%<Q35Q2yQ29Q2;!s:&lQ34!#>;,=Q2jQ3K!{BE!$,c92>!$P]%3O2S4P!#76E>!$LA%!sW$Q!#78:P!y%FVQ!sf$!$$V$!ziA!{y78O3S4RQ!$#}O2>!$NU$!u4%S!#81E>!$;L$!sW%T!#83:S!ueFnQ!sf$4R!{h8!t=+9f8f7!t=%U!#85E>!$YT%!sW$V!#87:U!#87MV!#87?U!|6~!|6:k!|6%:!s+$!#G/$!#?e-oQ33Q!$E4$2m!#P77!#On'2A!#On&W!{PFA!#On&X!{L;W!vuE4>Q!sf$!#Ni6!#NH'2A!#NH&Y!zQFA!#NH&Z!zM;Y!zMFUQ!sf$!#NH?2A!#NH&[!zIFA!#NH&\!zE;[!zEN\!zE@[!zE~!zE:n!zE%!$#j-rQ32Q18Q1;Q2p!z9BC!z9']!z9FC!z9'^!z9;]!z9I^!z9DC!z9'_!z9FC!z9'`!z9;_!z9I`!z9DC!z9'a!z9FC!z9'b!z9;a!z9Nb!z9@a!z9~!z9:q!z9%;!z9-uQ31!#>F%2EQ2s!#N3AF!#N3+c!z>FF!#N3+d!z@;c!xXFlQ!sf$!#N3@F!#N3+e!zBFF!#N3+f!zD;e!tjFIQ!sf$!#N3@F!#N3+g!zFFF!#N3+h!zH;g!zHNh!zH@g!zH~!zH:t!zH%<!s+$!#<t%f1O4!s$GQ2If!$GF&@Q1sQ2zO1g01h7!$Vh0O6Q1h!sC'i6!sC3g01j4!sE'jh!sE6kg!sE$ei2P4Hrdr!tu$Pi2Q3inp!s3$Qi2R3lim!s3$Ri2S2s!s?%Si2T5mbas!u^%Ti2U3brk!s3$Ui2V8reserve!$=A$Vo").
Qed.

Definition munmap_safe_b (addr len : word) (h : VmMaps) : bool :=
  if negb (Z.eqb (bv_unsigned addr mod page_size) 0) || w_is0 len then true
  else
    let nZ := page_round_up_Z (bv_unsigned len) in
    if (TASK_SIZE <? bv_unsigned addr + nZ) then true
    else
      let n := Z_to_bv 64 nZ in
      map_has (vm_maps h) addr n || munmap_free_ok h addr nZ.

Definition mprotect_safe_b (addr len prot : word) (h : VmMaps) : bool :=
  if mprotect_grows_conflict_b prot then true
  else if negb (Z.eqb (bv_unsigned addr mod page_size) 0) then true
  else if w_is0 len then true
  else if (two_pow_64 <=? bv_unsigned addr + page_round_up_Z (bv_unsigned len)) then true
  else if mprotect_modeled_b prot then
    let nZ := page_round_up_Z (bv_unsigned len) in
    let n := Z_to_bv 64 nZ in
    (map_contains (vm_noaccess h) addr n && map_contains (vm_maps h) addr n)
    || (map_contains (vm_maps h) addr n && region_free (vm_noaccess h) addr n)
  else false.

Definition mmap_safe_b (addr len prot flags fd off : word) (h : VmMaps) : bool :=
  negb (mmap_noreserve_b flags) &&
  (if negb (mmap_off_aligned_b off) then true
   else if negb (mmap_anon_b flags) then false
   else if w_is0 len then mmap_plain_anon_b flags
   else if mmap_modeled_b prot flags off then true
   else if mmap_noaccess_b prot flags off then true
   else if mmap_fixed_noaccess_b prot flags off then
     let nZ := page_round_up_Z (bv_unsigned len) in
     let n := Z_to_bv 64 nZ in
     if (two_pow_64 <=? bv_unsigned addr + nZ) then true
     else if negb (bv_unsigned addr + nZ <=? alloc_top h) then false
     else if negb (Z.eqb (bv_unsigned addr mod page_size) 0) then true
     else if negb (0 <? bv_unsigned addr) then false
     else (region_free (vm_reserved h) addr n && map_contains (vm_maps h) addr n)
          || region_free (vm_reserved h ++ vm_maps h) addr n
          || region_free (vm_reserved h) addr n
   else false).

(* the source's terminus lemma, verbatim (projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v l.802-809):
   a NULL hint is never declined. *)
Definition nsafe (n : node) (mo : Model) : Prop :=
  match n with
  | NOpen path => path_has_slash path = false /\ path_eqb path dotdot_path = false
  | NMmap addr len prot flags =>
      mmap_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                  (Z_to_bv 64 (-1)) (Z_to_bv 64 0) (m_vmmaps mo) = true
      (* [check_mmap] answers
         unmodeled for a hint the model declines ([Mmap.place_declined_b]); ARM-SPECIFIC: the modeled and noaccess
         arms only, no MAP_FIXED arm. *)
      /\ (mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true \/
          mmap_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
          place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
            (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false)
  | NMunmap addr len => munmap_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (m_vmmaps mo) = true
  | NMprotect addr len prot =>
      mprotect_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (m_vmmaps mo) = true
      (* [check_mprotect]
         answers unmodeled for a range meeting the vDSO pair (Checks/Sys/Mm/Mprotect.v l.32-37);
         [mprotect_safe_b] sees only the VmMaps. APPENDED. *)
      /\ region_free (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo)))
           (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))) = true
  | _ => True
  end.

Section Generic.
Variable segs : list Segment.

Lemma sstep_svc_inv : forall ms mo x8 evs X,
  ms_svc_pending ms = Some x8 -> sstep segs (mkCfg ms mo) evs X ->
  (exists eff mo' mo'', syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) /\ m_halted mo' = None /\
                  materialize_model_accesses mo' (syscall_effect_accesses eff) = Some mo'' /\
                  X = SNext (mkCfg (nret ms eff) mo''))
  \/ (exists eff mo' evs0, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_halted mo' = None /\
                  materialize_model_accesses mo' (syscall_effect_accesses eff) = None /\
                  evs = [] /\ X = SError)
  \/ (exists eff mo' evs0 code, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_halted mo' = Some code /\
                  evs = evs0 ++ [ExitEv code (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (exists eff mo' evs0 sig, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_killed mo' = Some sig /\
                  evs = evs0 ++ [KillEv sig (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (syscall_spec (sys_input segs ms x8) mo Unmodeled /\ evs = [] /\ X = SError).
Proof.
  intros ms mo x8 evs X Hsvc Hst. inversion Hst; subst; try congruence;
    match goal with H : ms_svc_pending ms = Some ?x |- _ => rewrite Hsvc in H; inversion H; subst end.
  - left. eexists _, _, _. eauto.
  - right; left. eexists _, _, _. eauto 6.
  - right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; right. auto.
Qed.

Lemma killed_not_running : forall mo sig, m_killed mo = Some sig -> m_halted mo <> None.
Proof. intros mo sig Hk Hh. rewrite (m_killed_of_m_halted_none mo Hh) in Hk. discriminate. Qed.

Definition node_facts (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> nstep n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

Lemma minv_lazy : forall mo, minv mo -> m_vm_lazy mo = [].
Proof. intros mo H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))))))))). Qed.

Lemma minv_materialized : forall mo, minv mo -> m_vm_materialized mo = [].
Proof. intros mo H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))))))))))). Qed.

(* the reader conjunct (the last of minv) *)
Definition vm_backed_bytes (h : VmMaps) : Z := live_bytes (vm_backed_maps h).

Lemma maps_subtract_all_nil : forall maps, maps_subtract_all maps [] = maps.
Proof. reflexivity. Qed.

Lemma vm_backing_used_minv : forall mo, minv mo -> vm_backing_used mo = vm_backed_bytes (m_vmmaps mo).
Proof.
  intros mo H. unfold vm_backing_used, vm_backed_bytes. rewrite (minv_lazy mo H), (minv_materialized mo H).
  rewrite maps_subtract_all_nil. cbn [length Z.of_nat]. lia.
Qed.

Lemma node_kit : forall ms mo n,
  node_facts ms mo n -> m_halted mo = None ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs)
  /\ (forall rsp mo' evs, nstep n mo rsp mo' evs ->
        m_halted mo' = None /\ minv mo' /\ sstep segs (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')))
  /\ (exists rsp mo' evs, nstep n mo rsp mo' evs).
Proof.
  intros ms mo n (x8 & Hsvc & Hc & Hs & Hnu & Hpres) Hh. split; [|split].
  - intros evs X Hst. destruct (sstep_svc_inv _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code & Hsp & Hh' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. inversion Hmat; subst.
      exists (strip eff), mo''. split; [reflexivity| exact Hn].
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. discriminate.
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [Hh'' _]. congruence.
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [Hh'' _].
      exact (killed_not_running _ _ Hk' Hh'').
    + exfalso. exact (Hnu Hsp).
  - intros rsp mo' evs Hn. destruct (Hpres _ _ _ Hn) as [Hh' Hminv']. split; [exact Hh'|]. split; [exact Hminv'|].
    destruct (Hs _ _ _ Hn) as (eff & <- & Hsp). rewrite nret_strip.
    eapply sstep_syscall; [exact Hh | exact Hsvc | exact Hsp | exact Hh' |].
    apply materialize_model_accesses_no_lazy. exact (minv_lazy _ Hminv').
  - pose proof (receptive (sys_input segs ms x8) mo) as Hr.
    destruct (syscall_spec_witness (sys_input segs ms x8) mo) as [eff mo' evs|] eqn:E.
    + exists (strip eff), mo', evs. apply Hc. exact Hr.
    + exfalso. exact (Hnu Hr).
Qed.

Lemma exit_kit : forall ms mo x8 code,
  ms_svc_pending ms = Some x8 -> m_halted mo = None ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
     o = Ok (eff0 (Z_to_bv 64 0)) (with_halted code mo) []) ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted code mo)) /\ evs = [ExitEv code (m_fs mo)])
  /\ sstep segs (mkCfg ms mo) [ExitEv code (m_fs mo)] (SNext (mkCfg ms (with_halted code mo))).
Proof.
  intros ms mo x8 code Hsvc Hh Hchar. split.
  - intros evs X Hst. destruct (sstep_svc_inv _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code' & Hsp & Hh' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hh'. discriminate.
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hh'. discriminate.
    + apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & ->). cbn in Hh'. inversion Hh'; subst.
      split; reflexivity.
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hk'. discriminate.
    + exfalso. apply Hchar in Hsp. discriminate Hsp.
  - change [ExitEv code (m_fs mo)] with ([] ++ [ExitEv code (m_fs (with_halted code mo))]).
    eapply sstep_exit; [exact Hh|exact Hsvc| |reflexivity|reflexivity].
    apply Hchar. reflexivity.
Qed.

End Generic.


Lemma abi_low32_small : forall z, 0 <= z < 2^32 -> abi_low32 (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
  intros z Hz. unfold abi_low32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma w_is0_lit : forall z, 0 <= z < 2^64 -> w_is0 (Z_to_bv 64 z) = (z =? 0).
Proof. intros z Hz. unfold w_is0, bv_eqb. rewrite unsigned_lit by lia. reflexivity. Qed.


Lemma close_ebadf_outcome : forall fd i m o,
  fd_lookup (m_fds m) fd = None ->
  close_spec fd i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd i m o Hlk. unfold close_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Lemma ioctl_ebadf_outcome : forall fd req i m o,
  fd_lookup (m_fds m) fd = None ->
  ioctl_spec fd req i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd req i m o Hlk. unfold ioctl_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Lemma set_tid_known_outcome : forall i m t0 o,
  m_tid m = Some t0 ->
  set_tid_address_spec i m o <-> o = Ok (mkEffect t0 [] []) m [].
Proof.
  intros i m t0 o Htid. unfold set_tid_address_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Htid in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Htid. split; reflexivity.
Qed.

Lemma exit_outcome : forall code i m o,
  exit_spec code i m o <-> o = Ok (mkEffect (Z_to_bv 64 0) [] []) (with_halted (bv_and code (Z_to_bv 64 255)) m) [].
Proof.
  intros code i m o. unfold exit_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma syscall_spec_93 : forall i m o,
  bv_unsigned (in_sysno i) = 93%Z ->
  syscall_spec i m o <-> exit_spec (in_arg i 0) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_94 : forall i m o,
  bv_unsigned (in_sysno i) = 94%Z ->
  syscall_spec i m o <-> exit_spec (in_arg i 0) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma read_ebadf_outcome : forall fd buf count i m o,
  fd_lookup (m_fds m) fd = None ->
  read_spec fd buf count i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd buf count i m o Hlk. unfold read_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.


Section PerNode.
Variable segs : list Segment.

Lemma facts_det : forall ms mo n x8 E mo1 evs1,
  ms_svc_pending ms = Some x8 ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <-> o = Ok E mo1 evs1) ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs <-> (rsp = strip E /\ mo' = mo1 /\ evs = evs1)) ->
  m_halted mo1 = None -> minv mo1 ->
  node_facts segs ms mo n.
Proof.
  intros ms mo n x8 E mo1 evs1 Hsvc Hchar Hn Hh1 Hm1. exists x8. split; [exact Hsvc|]. split; [|split; [|split]].
  - intros eff mo' evs Hsp. apply Hchar in Hsp. apply Ok_inj in Hsp as (-> & -> & ->). apply Hn. repeat split; reflexivity.
  - intros rsp mo' evs Hns. apply Hn in Hns as (-> & -> & ->). exists E. split; [reflexivity|]. apply Hchar. reflexivity.
  - intros Hsp. apply Hchar in Hsp. discriminate Hsp.
  - intros rsp mo' evs Hns. apply Hn in Hns as (-> & -> & ->). auto.
Qed.

Lemma unsigned_sysno : forall z, 0 <= z < 2^64 -> bv_unsigned (in_sysno (pure_input z [])) = z.
Proof. intros. cbn [in_sysno pure_input]. apply unsigned_lit. assumption. Qed.


Lemma bv_eqb_sym : forall (a b : word), bv_eqb a b = bv_eqb b a.
Proof. intros. unfold bv_eqb. apply Z.eqb_sym. Qed.

Lemma fd_lookup_filter : forall fds fd k, bv_eqb fd k = false ->
  fd_lookup (List.filter (fun p => negb (bv_eqb (fst p) fd)) fds) k = fd_lookup fds k.
Proof.
  induction fds as [|[k' e] fds IH]; intros fd k Hne; [reflexivity|].
  cbn [List.filter fst]. destruct (bv_eqb k' fd) eqn:E; cbn [negb fd_lookup].
  - apply bv_eqb_eq in E; subst k'. rewrite Hne. apply IH. exact Hne.
  - rewrite IH by exact Hne. reflexivity.
Qed.

Lemma fd_lookup_insert : forall fds fd e k,
  fd_lookup (fd_insert fds fd e) k = if bv_eqb fd k then Some e else fd_lookup fds k.
Proof.
  intros. unfold fd_insert. cbn [fd_lookup]. destruct (bv_eqb fd k) eqn:E; [reflexivity|].
  apply fd_lookup_filter. exact E.
Qed.

Lemma fd_lookup_remove : forall fds fd k,
  fd_lookup (fd_remove fds fd) k = if bv_eqb fd k then None else fd_lookup fds k.
Proof.
  intros. unfold fd_remove. destruct (bv_eqb fd k) eqn:E.
  - apply bv_eqb_eq in E; subst k. induction fds as [|[k' e] fds IH]; [reflexivity|].
    cbn [List.filter fst]. destruct (bv_eqb k' fd) eqn:E'; cbn [negb fd_lookup]; [exact IH|].
    rewrite E'. exact IH.
  - apply fd_lookup_filter. exact E.
Qed.

Lemma minv_with_fds : forall mo fds',
  minv mo ->
  fd_lookup fds' (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  fd_lookup fds' (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  fd_lookup fds' (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  (forall k e, fd_lookup fds' k = Some e ->
     fd_lookup (m_fds mo) k = Some e \/
     match e with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end) ->
  minv (with_fds fds' mo).
Proof.
  intros mo fds' (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd)
    H0 H1 H2 Hnew.
  unfold minv.
  change (m_fds (with_fds fds' mo)) with fds'. change (m_fs (with_fds fds' mo)) with (m_fs mo).
  change (m_tid (with_fds fds' mo)) with (m_tid mo). change (m_vm_lazy (with_fds fds' mo)) with (m_vm_lazy mo).
  change (m_vm_materialized (with_fds fds' mo)) with (m_vm_materialized mo).
  change (m_channel_reader (with_fds fds' mo)) with (m_channel_reader mo).
  split; [exact H0|]. split; [exact H1|]. split; [exact H2|].
  split; [|split; [|split; [|split; [|split; [|split; [exact MT|split; [|split; [|split; [|split; [|split; [exact ML|
    split; [exact MM|split; [|split; [|split; [|split; [|exact MRd]]]]]]]]]]]]]]]].
  (* the four fd kinds are goals 10-13 (appended after MM); solved first *)
  10: { intros k i s st Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MSt _ _ _ _ H)|destruct H]. }
  10: { intros k c Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MEv _ _ H)|destruct H]. }
  10: { intros k f Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MDg _ _ H)|destruct H]. }
  10: { intros k i af Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MAn _ _ _ H)|destruct H]. }
  - intros k c Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MC _ _ H)|destruct H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MF _ _ _ H)|exact H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MW _ _ _ H)|destruct H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MA _ _ _ H)|destruct H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MR _ _ _ H)|destruct H].
  - intros k s Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MS _ _ H)|destruct H].
  - intros k i w Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MP _ _ _ H)|destruct H].
  - intros k rd wr Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MN _ _ _ H)|destruct H].
  - intros k Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MU _ H)|destruct H].
Qed.
Lemma minv_open_insert : forall mo ent,
  minv mo ->
  fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  match ent with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end ->
  minv (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo).
Proof.
  intros mo ent Hminv Hfree Hent. pose proof Hminv as (M0 & M1 & M2 & _).
  set (fd := alloc_fd (m_fds mo)) in *.
  assert (Hne : forall k e, fd_lookup (m_fds mo) k = Some e -> bv_eqb fd k = false).
  { intros k e Hk. destruct (bv_eqb fd k) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k. congruence. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k e. rewrite fd_lookup_insert. destruct (bv_eqb fd k).
  - intros H. inversion H; subst. right. exact Hent.
  - intros H. left. exact H.
Qed.

Lemma minv_update_file : forall mo k p off off',
  minv mo -> fd_lookup (m_fds mo) k = Some (FdFile p off) ->
  minv (with_fds (fd_insert (m_fds mo) k (FdFile p off')) mo).
Proof.
  intros mo k p off off' Hminv Hk. pose proof Hminv as (M0 & M1 & M2 & MC & MF & _).
  assert (Hne : forall k' c, fd_lookup (m_fds mo) k' = Some (FdChannel c) -> bv_eqb k k' = false).
  { intros k' c Hk'. destruct (bv_eqb k k') eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k'. congruence. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k' e. rewrite fd_lookup_insert. destruct (bv_eqb k k').
  - intros H. inversion H; subst. right. exact (MF _ _ _ Hk).
  - intros H. left. exact H.
Qed.

Lemma minv_remove : forall mo fd, minv mo -> 3 <= fd < 2^32 ->
  minv (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo).
Proof.
  intros mo fd Hminv Hfd. pose proof Hminv as (M0 & M1 & M2 & _).
  assert (Hne : forall z, 0 <= z < 3 -> bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 z) = false).
  { intros z Hz. unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_remove; rewrite ?Hne by lia; try assumption.
  intros k e. rewrite fd_lookup_remove. destruct (bv_eqb _ k); [discriminate|]. intros H. left. exact H.
Qed.

Lemma m_fds_with_tid : forall mo t, m_fds (with_tid t mo) = m_fds mo. Proof. reflexivity. Qed.
Lemma m_fs_with_tid : forall mo t, m_fs (with_tid t mo) = m_fs mo. Proof. reflexivity. Qed.
Lemma m_tid_with_tid : forall mo t, m_tid (with_tid t mo) = Some t. Proof. reflexivity. Qed.
Lemma m_vm_lazy_with_tid : forall mo t, m_vm_lazy (with_tid t mo) = m_vm_lazy mo. Proof. reflexivity. Qed.
Lemma m_halted_with_tid : forall mo t, m_halted (with_tid t mo) = m_halted mo. Proof. reflexivity. Qed.
Lemma m_vm_materialized_with_tid : forall mo t, m_vm_materialized (with_tid t mo) = m_vm_materialized mo. Proof. reflexivity. Qed.

Lemma minv_with_tid : forall mo t, minv mo -> 0 < bv_unsigned t < PID_MAX_ENVELOPE -> minv (with_tid t mo).
Proof.
  intros mo t (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd) Ht.
  unfold minv.
  rewrite m_fds_with_tid, m_fs_with_tid, m_tid_with_tid, m_vm_lazy_with_tid, m_vm_materialized_with_tid.
  change (m_channel_reader (with_tid t mo)) with (m_channel_reader mo).
  split; [exact M0|]. split; [exact M1|]. split; [exact M2|]. split; [exact MC|]. split; [exact MF|].
  split; [exact MW|]. split; [exact MA|]. split; [exact MR|]. split; [|split; [exact MS| split; [exact MP| split; [exact MN| split; [exact MU| split; [exact ML| split; [exact MM|
    split; [exact MSt| split; [exact MEv| split; [exact MDg| split; [exact MAn| exact MRd]]]]]]]]]]].
  intros t' Heq. inversion Heq; subst. lia.
Qed.

Lemma std_chan : forall mo fd, minv mo -> (fd = 1 \/ fd = 2) ->
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel (Z_to_bv 64 fd)) /\
  w_is0 (Z_to_bv 64 fd) = false.
Proof.
  intros mo fd (M0 & M1 & M2 & _) [-> | ->]; split; first [exact M1 | exact M2 | reflexivity].
Qed.

Lemma minv_fd_cases : forall mo k e,
  minv mo -> fd_lookup (m_fds mo) k = Some e ->
  (exists c, e = FdChannel c /\ bv_unsigned k < 3) \/ e = FdDir \/
  (exists p off d, e = FdFile p off /\ fs_lookup (m_fs mo) p = Some d).
Proof.
  intros mo k e (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & _) Hk.
  destruct e as [c|p off|p off|p off|p off| |s|i w|rd wr| |si sside sst|ectx|fam|ai aaf].
  - left. exists c. split; [reflexivity| exact (MC _ _ Hk)].
  - right; right. destruct (fs_lookup (m_fs mo) p) as [d|] eqn:E.
    + exists p, off, d. auto.
    + exfalso. exact (MF _ _ _ Hk E).
  - exfalso. exact (MW _ _ _ Hk).
  - exfalso. exact (MA _ _ _ Hk).
  - exfalso. exact (MR _ _ _ Hk).
  - right; left. reflexivity.
  - exfalso. exact (MS _ _ Hk).
  - exfalso. exact (MP _ _ _ Hk).
  - exfalso. exact (MN _ _ _ Hk).
  - exfalso. exact (MU _ Hk).
  (* the four fd kinds *)
  - exfalso. exact (MSt _ _ _ _ Hk).
  - exfalso. exact (MEv _ _ Hk).
  - exfalso. exact (MDg _ _ Hk).
  - exfalso. exact (MAn _ _ _ Hk).
Qed.

Lemma close_facts : forall ms mo fd,
  at_node segs (NClose fd) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NClose fd).
Proof.
  intros ms mo fd (Hsvc & Hfd & Ha0) Hminv Hh.
  assert (Hd : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 57)) mo o <->
                         close_spec (Z_to_bv 64 fd) (sys_input segs ms (Z_to_bv 64 57)) mo o).
  { intros o. rewrite syscall_spec_57 by reflexivity. rewrite in_a0_si, Ha0.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - apply (facts_det ms mo _ (Z_to_bv 64 57) (mkEffect (Z_to_bv 64 0) [] []) (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo) []);
      [exact Hsvc | | | exact Hh | apply minv_remove; [exact Hminv| exact Hfd]].
    + intros o. rewrite Hd. apply (close_outcome _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold eff0. rewrite strip_mkEffect. tauto.
  - apply (facts_det ms mo _ (Z_to_bv 64 57) (mkEffect (errno_ret EBADF) [] []) mo []); [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. rewrite Hd. apply (close_ebadf_outcome _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.


Lemma ioctl_facts : forall ms mo fd req,
  at_node segs (NIoctl fd req) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NIoctl fd req).
Proof.
  intros ms mo fd req (Hsvc & Hfd & Hreq & Ha0 & Ha1) Hminv Hh. subst req.
  pose proof Hminv as (M0 & M1 & M2 & _).
  assert (Hl : exists c, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel c)).
  { assert (fd = 0 \/ fd = 1 \/ fd = 2) as [-> | [-> | ->]] by lia; eexists; eassumption. }
  destruct Hl as [e Hlk].
  apply (facts_det ms mo _ (Z_to_bv 64 29) (mkEffect (errno_ret ENOTTY) [] []) mo []); [exact Hsvc | | | exact Hh | exact Hminv].
  - intros o. rewrite syscall_spec_29 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    apply (ioctl_tty_outcome _ _ _ _ _ _ Hlk); [discriminate|]. vm_compute. reflexivity.
  - intros rsp mo' evs. cbn [nstep]. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.


Lemma set_tid_facts : forall ms mo,
  at_node segs NSetTid ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo NSetTid.
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#$Olp%1p%2p%3p'2g01mBg01nIS10g01o?p,4segsg020]S11f1O3g01kgS12f1O1g0085S13g003;S14g0010S15g001SS16g0021S17Q!s%1g002VS18O1O1O1S19!s/%O1S1:O1S1;O1S1<g022:S1=f2O1g010AQ!s?%>O3S1?g01U^S1@f3O1Q1<g00[<S1AQ1<f0O2Q13Q1<Q1@f4O1f0O3Q14Q1;!s=,6!s=%g0231!u[&f8f7Q11O4i204HtidpB1120f1!s_07!t[$NKS1BQ1;f0O2S1C!so$4Rf9f8Q1!v4$lQ1:g00;K!uq5;iQ!uq'!un,DO2S1Eg026:S1Ff1g00T4S1Gg000PS1HQ1;g0000S1IQ15Q16Q!vT+2O1S1JQ1GQ!sM$Q1;!s9%KQ1KQ1Gg0278S1LO1!sI+g00Bo!sK%MO6S1Nf8!sO%80S1OO1f7g028fS1Pg029^S1QO1g02:\S1Rg02;5S1Sg02<0S1T!v[':Q1EO3S1Uf9f0O3S1Vg02<fS1WQ!s:'O2g02>3S1Xp-0Q!sq$>mS1YQ1SQ!so,;!so&Zf:f1O3S1[Q1WQ!s5'f0!wQ$PQ1QO1f1g02?^S1\Q1QQ1Ff3Q1JQ!uo'Q!uj%!uX$]f:!s8$OO1O4O3S1^Q1^g02@VS1_!t\$^O2O9i215lemmapB0121g02ABS1`!u8&Q1Ag003]Q!wt%aO4g02Bj!sD%2f0f1O5O2i221o!sf$2g02DVS1bQ10Q1I!tL$g00MQS1c!yd$!yX$4O2!s3$Rg007ZS1d!uW$!sT%f1!u++3S1eg02F1S1f!xT%Q!sQ&bf4g02FKS1gf0!sP%h!{U%p-!z|$!sM%;f!{X$S1i!s5$0f4f!|X$jO2!sI$dg00:RS1kg00BQS1lg00=GS1mQ1:!{M%nO2Q1kQ1ng01VRS1oO2O2S1p!sv&3g02GfS1qf0f=O2S1rO3O2i231xi242t0n10112300021012400O2i251t!vL$5O2!tX&!uJ$3g02H]S1sQ1Ff5!xF;tO1O3!s['0f2f<O3S1uQ1eO2S1vO2O2!wQ%Q1cQ1bQ1Ff4!sr;w!sG$R!st$eQ!w+6Q1Ff0!sd;x!tV,;f0f6O3!v5'f=O3S1y!tZ+5O2S1zO2S1{!ue-!#4S$!u$$i261r!sQ$6g00JIS1|Q!y,10!y,/}!tz63Q!t_35O3Q1uO2S1~!tV,O2S20!s\0tO3S21!tW$pB100!sD-2Q1w!w3/1f;O3Q1}O2S2!sp$3Q1{!s[&!s|&eQ1z!v_26!v_:24!t&&y!u_/2!u_-!u#%!~_&!sF&3!sF,!xP$!s=%!s;'!s6,!v?48!v?4:!wx+7fAO3S26!wx,S27!zZ/8Q1Ff:!u?;8O3S29Q1dQ26!zG$!vi'i273evs!sy$7!tb67!tb49!tb+6f@O3S2:!y\/!si&27!t:$!t@+3!u}5!vb,;!vb'!tF-:!tF4<!tF+9fCO3!}P1;Q1N!sU/1f=!sU+:fDO3!sS/<Q1Ff>!vI;<!yf/;fEO3Q!tp,!sf$=Q1]!xJ&bQ!}Y&!tG'5!wn%=!sf&>fHO3S2>!tM/1Q1FfB!tM;?!tM/?fI!tM&S2@!wy,83rsp!w8$8!tH,4f@!ui+=fG!ui'2=Q2>!tK+Q24Q!t1$2@!uG+;f7fC!uF&;fD!#?@&0fBfL!t[,bQ1NQ1FfF!u/;A!u//CfM!vV+!u+%!y7%!sE&AfK!t?&0fLQ1!~/,Q2AQ!sp10!sp-i293mo'!sq$9Q1|!tg'FfE!td;BQ2B!su/LfLO3S2C!sx$Q1A!tB$BO2Q1|Q!s<$!s:$0fL!sD&!zt1O2S2DO4O4fBf0O6i2:1H!t\$:f8f0O6!s2&1f0O2n200100001012!s/$!u{&:f>!sR51!sR:!vU%!sx+1!sL,!#:T$!sl&4!tL61!sx9Q2!v,$21Q1v!s/$5!~U65!}547O3Q1j!~I/!{x-5Q1Ff7!wJ9!|8,Ff8!wm;E!|S&2:!sx$!#6H%5!#3+-F!|R,!sE&6!sE/G!u<62!u<4;!|1+8fBO3S2HO2S2I!uK/!zm-!|l+0f5f?!sa&!tK&4!tK/J!|z&:Q2F!s/$!t\6Q1Ff;!uv;K!tx%!tX1f0Q2H!|4&C!|4$!tM,9!#9[-!v40:!s@/!tS7?!tS;L!tS$S2M!vP/?O3S2N!u|&2fF!#6x$!vM89!tU/8!tU/!#;L=dQ!#>k1!tM%!tA+F!tA7!#:K$|!}e$!uY42<!xe4>!xe+EfE!su/S2OO2Q2Dg02J9S2PQ1;Q2Of=!#3c/=!vO;QQ2Q!t7/=f=O3S2R!t:&DfDO3S2S!#3o+Q!#3o%RQ2S!s:$;f=!sD&0fDO2O4!s$%f9!~--9!#3`M6!#3`LO4Q1sQ1wO1S2Tg02JSS2U!#E`&O3O6!#EN&!#CR9!#IO%Q!#CB0!sI,2Q2TO3Q!#Be$VO2eQ1@f;O1f!t%%g02L8S2WQ11f;f2!t|$5Q!sO$!xN%!yi%!}>%f5f6O<!s2$!u4%4f0O1!t7$<Q1@f5O1Q1>O3Q!x0%!tx,<g02MTS2Xf8O1Q1C!wt&Q!#Ll,!#OP1f3O3f:Q1\Q1Q!te&4S2YO3Q!tz&Q1sf3O1f2f1O5S2Z!{g'1!u&$1129i2;3eff!s3$!tX%!#N+-!sn&:!uj'S2[!w#$b!#?-,bQ1sf0O1f4O3S2\!tq1=f5O3f<!tq$bf0f3f2O4S2]O3!wO&;!}L,!tc,!s+$8Q1dg01AnS2^!s{18f0O3f7g02NZS2_Q1QO1O3O1!u23[!tq$?Q12f2!#;V$`!t:;S2aO2!s$%i2<2x8!tk$<Q1E!|l'<Q2Xf7O1!#Q+$Q1EO2!wg;Uf9Q!wL-:!wL0!tP:!wB<9!wB,b!wB0!w13<Q1EO3f;Q!v|LQ!vw37!si%6Q!vs>bQ!vd=!v_%f5!#V^&!}L$!x$0!#WB$2cf7f0O3S2dQ1WQ!s5'O2Q!#X%&Q!#W|29!s`&ef8f!~$$WQ!s2'f0!~S1!#SV$!#X0%2!|+%Q1xQ1qf0f9O!#M%+4!vF+5O2S2fQ2fQ!#Wt$2fO2O!~-%1Q1`!tp&Q!#WY%OR!s7&f1O4O!#S#'!uj,2d!t`>1!t`28!t`;!x&$!t$$|!y{6Zf:!y{$S2gQ!~77!yl<[!y\@=!w-&hf<!y_JS2i!yb,2cf7!yT,S2jO1S2kQ2aO2S2lO2!u?22g!vU,d!sf$hf<!#Tx$!x@L>!v^/S2m!va/!u&%S2n!wVJr!sp/o!sp/!vD1>!|7%=f!u[$p!#Tc&p!t5>3!u,2?!xe;!ss%f5f0O1f1n21!#GB+0!#;Z,!z/,2n!y>%f0!#8X%4!#6e$f1O2!t_=!sR&5f4f3O4Q!ud3!s]B6f5f4O4Q!w5/!#4_%>Q1sf6O1!sH$5!#S1+!sl68f7f6O4!v82@O2S2q!v;1!sh$dQ1kQ1lQ!#_9$1O2S2rO2Q1kQ2rQ!#_4%2s!t559f8f7!t5,NQ1qf1fA!wG1!u4&BQ1sf:O1f9f8!u4%!tD13O2S2t!tD&t!tD+u!tD5<f;f:!tD,wQ1qf4fD!tD1g02Q@Q1Qf=Q1tf<Q1qf5fEO2S2vf;!sO'f0O!#IT'!sP%!#CO+0f<Q2v!#Ie0!s_+O!#Vx/Qf>Q!#[l'!#T%$Q1qf6fF!#:i$!sg,<!sg/!v7&GQ1sf?O1f>f=!v7%!sy$@Q2E!#G\%QQ1Ff9!#EV:w!sG$!tH'AQ1qf:fJO2O3S2x!tK/@!tK,S2y!tN+KQ1sf1O1fBfA!#<4+0!#5:&!s|$@Q1qf9fI!uF3?!uF01dQ2xQ2y!t#-Q2K!t$'!uP&0fCQ1qf<fL!ss%cQ10Q1qf=fMO2!#LN1D!t,,!sz&O!sz$LO1S2zf1fE!u#0!#KA/C!sb-!#KA=!s}'2zQ1qf?fOO2S2{f0O5!sy$7Q!#j0%>!s+$d!#K38!#g2$@!#RY91!#GM,!#is0!#ig%Q1qfAfQO2fQ!}I+p!sA,@fPO2!}x%PO2O3O2!#h~6!#:{-!#4t$!#M0:z!t^-!t8-2{!t2%!ux$|O!#M6/}O2Q2D!#H#%2}f>!#T|%2<!#F--f0Q1gf?!t$+!~?1?O2S2~!~?&~!~?&!tJ,2{!tA-6!#N9+2<Q!#_t'!sw1>O2S30!sw%30!#38&31!vX,>fNO2S32Q32O3S33O2S34!#NE&<O!vB$31Q33f:!#N=$Q32!#N>$!vM-<Q1gf>!uK$34O2e!z@$<O1S35Q2U!#ay&O3O6!s_%@fNO1fHO6!yr&NQ35Q3!#4K+5efD!#N_,D!#O?MA!#O?;0!sR,i2=3HsppB212=!sS$=i2>2H!#o3$>!#[`10!#\ZG0!#\Z-!s~%2!sR'!t2%!#Nh-;!z:$iQ2l!#AY3g017fS36!#Nq%;O1!|f'!#\o9!#s@&37!|K:f5f>!|D3f4Q!#rB$S38!|:Gf0Q1>f5O6S39!sn$!#pt1h!t'03!|6%<O2S3:O!#W=1S3;!uE637Q38!sM,S3<!#OT<6O3!#AJ0?!#AJ$>!#OR'5f4!#@h,;!#[j$J!#m}P9!~c8f8!uR%A!#3n$!~_+3=!#@I%!u$8:O3S3>!u'1C!#Fm$3?fB!u-+9f2!u-1!#7b,!#n568!tr97Q2q!w=1S3@!se&3=!tu0!td%!tS1!#DK5;!#n83;!tI9:!v=%C!v='S3A!sZ,<Q1gf1!zl%B!xs$!#Ai$0f;Q1qf1fD!s]%S3C!vj=>!xl3G!xl%F!u7+=!u7=!tU$>Q1gf3!tU%D!#eL&gf4O1!t>'!#6E0!v^$E!#6E%E!#6E'F!u2&?!#Aq$HO2O3S3G!xv?2!u23K!u2%J!u2+A!u2/S3H!xy88!ts64O2S3I!ts&I!#93/f>Q1qf4fG!v|'J!xh$FQ3G!ty<Q1gf7!#7y$H!va1!tE17O2S3K!tE&K!v:+L!tH&BQ1qf8fK!v:%M!#@[+9fLO2S3N!s5$!tR>;!yx%!vR/O!|G&OfN!vU+1!xa9!s-$9Q2P!t/=:!t/5N!t/&PfM!t/'Q1qf:fMO2S3Q!t97Q2w!#d:,sQ2w!t+%9!t+5M!xa%L!t%%Q2wQ3N!sy/!#<l%!sc&2!#Q\13PfM!#Q\L2|!t{6!{5$R!#PG%1!#V'KNO!#RK-3SO!#QY13OfNf1O3!#RW%3TQ3!#Yy1P!up%Of2!sL'fF!{}$0!#PyE3T!#Py/bQ28Q!wR/S3U!#c]0!#O[3bQ2KQ1qf;!uA1Q!uA/f:Q!$'8%!{J-:O2S3V!{J&V!|i/!tj'U!vJ&!tb4WO3f!#i/$!sQ'W!#i5%2!#>_$O4O4fC!#@D+!s+$>!#@v1!#?i3f?!#AJ;!#@=U!sl$5!#uq;!#Ap/?2Hn!u0$?!sR$!s+%!#hS/Q1|Q2kQ2aQ2j!z{0V!zrI!z'$;!z'1XO!#YP43Y!z{N:!sv1Z!z{1[!{s'[!sy>!#Y<,3:!|e9!{;&2!#Y6K3Y!{;+!#]P%!#Y0A!sL&Q!u83!sWE!va-g019iS3[!#Xo9!sY'!#Z6$Q!#==+!sF21!#Wz/!#^J/O3Q!t,$!#WC0!s_2!#W=%!#X[236!sW5P!s--p-0f0Q3[g0141i2@1m!#F?$200023012312@12700i2A1!#p4$Ag01:F!tG't!#=G$B!tG/f0O6!s{%:b!u2$!}W'!sf$=i2B2_!$$R$B!#J>tQ2keQ1!#dZ239Q!#GQ'3<!#:Z&<Q1=!#@9$>O3Q12f4O1!#F^&!#Ck/!sU-8!sU-8!sU&1;Q!#By$3BQ3C!sU0<!sU-<!sU&3DQ!#>u/!sU-@!sU-@!sU'LQ!#>+'!#={%!sX-0!sX-0O1!#=>'!#oV'1=Q3N!sK,!s3$fIg02R_fLf9fJf1!#67X!s+%!#61h!sr2!x|6!#5}>!#z`$i2C5Hchar!sS$CO4O4!sE$0i2D1b!{?-1112D01f0O1!sQ$!t+%2i2E2Hh!sY$Ei2F5Hminv!s5$Fi2G4Hsvc!s4$Gi2H2m!$Er$Hi2I2m!$:&$Io").
Qed.


Lemma exit_char : forall ms mo c x8,
  at_node segs (NExit c) ms -> ms_svc_pending ms = Some x8 ->
  forall o, syscall_spec (sys_input segs ms x8) mo o <->
    o = Ok (eff0 (Z_to_bv 64 0)) (with_halted (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) mo) [].
Proof.
  intros ms mo c x8 [Hsvc Ha0] Hx8 o.
  destruct Hsvc as [Hsvc|Hsvc]; rewrite Hsvc in Hx8; inversion Hx8; subst.
  - rewrite syscall_spec_93 by reflexivity. rewrite in_a0_si, Ha0. apply exit_outcome.
  - rewrite syscall_spec_94 by reflexivity. rewrite in_a0_si, Ha0. apply exit_outcome.
Qed.

End PerNode.

Section PerNode2.
Variable segs : list Segment.


Lemma facts_open_out : forall ms mo n x8 R ent,
  ms_svc_pending ms = Some x8 ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
             open_out R mo (fun fd => with_fds (fd_insert (m_fds mo) fd ent) mo) o) ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs <-> (evs = [] /\ open_result mo ent rsp mo')) ->
  m_halted mo = None -> minv mo ->
  match ent with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end ->
  node_facts segs ms mo n.
Proof.
  intros ms mo n x8 R ent Hsvc Hchar Hn Hh Hminv Hent. exists x8. split; [exact Hsvc|].
  split; [|split; [|split]].
  - intros eff mo' evs Hsp. apply Hchar in Hsp. apply Hn.
    destruct Hsp as [(e & He & Hsp) | (Hfree & Hsp)]; apply Ok_inj in Hsp as (-> & -> & ->);
      rewrite strip_with_copyins, strip_mkEffect; split; [reflexivity| |reflexivity|].
    + left. exists e. unfold efferr, eff0. auto.
    + right. unfold eff0. auto.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [(e & He & -> & ->) | (Hfree & -> & ->)]].
    + exists (with_copyins R (mkEffect (errno_ret e) [] [])). split; [reflexivity|]. apply Hchar. left. exists e. auto.
    + exists (with_copyins R (mkEffect (alloc_fd (m_fds mo)) [] [])). split; [reflexivity|]. apply Hchar. right. auto.
  - intros Hsp. apply Hchar in Hsp. destruct Hsp as [(e & _ & Hsp) | (_ & Hsp)]; discriminate Hsp.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [(e & He & -> & ->) | (Hfree & -> & ->)]].
    + auto.
    + split; [exact Hh|]. apply minv_open_insert; assumption.
Qed.

Lemma AT_FDCWD32_eq : fd32 (Z_to_bv 64 (-100)) = AT_FDCWD32.
Proof. reflexivity. Qed.

Lemma open_facts : forall ms mo path,
  at_node segs (NOpen path) ms -> minv mo -> m_halted mo = None -> nsafe (NOpen path) mo ->
  node_facts segs ms mo (NOpen path).
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#%Xop%1p%2p%3p%4p%5p%6p'2g01mBg01nIS10g0000S11g0010S12g001SS13g0021S14Q!s%$g002VS15O1O1S16O1S17O1S18O1S19O1S1:g01o?p,4segsg02TKS1;f0O1f2O3g007ZS1<g0085S1=g003;S1>Q12Q13Q!t4'Q17O1!t1%?O1S1@O1S1AO1S1Bg02MTS1Cf3O1g01NKS1DQ1Ag008lS1EQ1@g00;KS1FQ!u&-;iS1GQ1GQ!u0%!s$'S1HO2S1IO2S1JO3Q1<Q1=!st$2UhS1Kf3g02WCS1L!tl$G!sv$!ur&MO1S1NQ!t6&MO1!t^$:FS1OO3S1PO2Q!t]'kd!tZ'G!s/-!tX&S1Q!t_+2S1R!tU'g003]S1Sg02WfS1Tg00=GS1UQ1@Q1Kf3Q1LQ!tN&QO1S1VQ!tG%WO2O2g02XES1XO2g00BQS1Y!s}$g01AnS1Zg02YLS1[Q19!ts$8Q1YO2S1\f1O3O1!u~+Q1>Q19O1pB1!y3$]g02YcS1^!wD%2ZaS1_!xY&O1!t1&2\@S1`!xo,]]S1af!s}$!u37G!v[&S1b!u8&cO2O2S1dg01<XS1eQ19f1g00IKS1f!u%$\g00T4S1g!tl$S1hO3S1iO3S1jO4g00:RS1kg00<jS1lQ1dg009RS1mg00:2S1n!sx$O2O1S1oO2Q!yB-!s%~!s%<?!zQ/!s$kS1pO2!s$,g01kgS1q!wN%=Q!|W$2:S1rf4!zw$0AS1sQ!|s%tO3g02^[S1uQ1;f4O1f5!yj$31S1v!xH&f7f6Q1;f5O1O4!y7%!s+/f0!t5%Q1Cf5O1Q!|n0Q1Kf6Q!|2%!{W+Q1SQ1T!y;,6Q!{2%Q1XO2Q!{$&Q1ZQ!zv&\f4!zk/]Q1^f6O1Q!zP3Q!zK+Q1a!sH%!t1-!z'&wQ!y~%4Q1iO3O4Q1kQ1lQ1wQ1mQ!yG%4O2O1O2Q!vw1!uJ07!uJC7!uJD5!uJ47!uJD7!uJ/7!uJ+x!uJ&5!uJ$S1y!uM,x!uM,5!uM6Q1q!s{%!x0%rf8O1Q1tO3Q!y$%8O1f9O2Q!x{,;f:Q1;f9!x{@!vB$9!vBC:!vBD8!vB4:!vBD:!vB/:!vB+z!vB&8!xf2z!v?,8!v?8!u07;!u0D9!u04;!u0D;!u0/;!u0+{!u0&9!u02{!u0,9!u04Q1q!sv%!xG'<!xG1<O1f=!xG0?f>Q1;f=!xG@!u}1=!u}D<!u}4>!u}D>!u}/>!u}+|!u}&<!u}2|!u},<!u}6!t^1=!t^4?!t^D?!t^/?!t^+}!t^&=!t^2}!t^,=!t^2Q1q!st%!w['@!w[1@O1fA!w[0CfBQ1;fA!w[=!uS-?!uS4B!uSDB!uS/B!uS+~!uS&@!uS2~!uS,@!uS4!tG-C!tGDC!tG/C!tG'20!tG&A!tG120!tG,A!tG0Q1q!sr%!vr'D!vr1DO1fE!vr0GfFQ1;fE!{O@!u<$E!u<DF!u</F!u<+1!u<&D!u<21!u<,D!u<2!t#2G!t#/G!t#+2!t#&E!t#22!t#,E!t#-Q1q!sp%!v;'H!v;1HO1fI!v;0KfJQ1;fI!v;=!tt/I!tt/I!tt&!tq&G!yQ2!sM'J!sM+!u$'H!u$2J!u$/K!u$1KO1fL!z''g00MoS23g02`7S24fLO1g00Z<S25O3Q1=Q!sB$a;S26fLg02aoS27O2Q!sE%!uk+OfNQ1;fMO1O4!xn%23Q24fNO1Q!sp,Q26fOQ!sf+g02c0!sh'R!uV,R!ws+8!v$&P!#=,$29f<f8O6g004;S2:g02dRS2;fRO1Q28Q29!s{$<0S2<!s~'SQ1I!s<$eVg02fSQ1KfTQ1WO2fFO2!uX+g]!s?&!#H;$VQ1Og02hdS2=!s7%O2dO3S2>O2!v@%\S2?!s~$8fS2@g029^S2AO1g02:\S2Bg02;5S2CQ!tY,V!tY$S2DfUf0!sb$iGS2Eg02jGS2Fg02k@S2GQ2Dg00@?S2HO2S2IO1Q!s;'?`S2JQ2HO1O2S2K!s>%Q2JQ!s<'1S2LO2S2MQ!t4&6O2g02>3S2Np-0Q!tf$>mS2OQ!ti0W!ti&PfVf1O3Q2EQ2F!t,$PQ2!yt$!s3'!tM,Q!s9'!t@$RQ!sc&6f0Q!uK$l5S2!w5$W!x>$S2T!s3&WO2S2U!sV+S2VQ2Vg02@VS2W!tt$VO2O9i205lemmapB0120g02m1!uM&g00[<S2XQ1SQ1HO2O4g00MQS2Y!#Ap%VQ1PO2S2ZQ1AQ2B!uF%f0O1Q2QQ!tz-!t9$i211b!t3$1Q!sh/!u'$[!sh/!u7&PO2O1S2\f0!sr4!sm6!ue$]!sm-\Q2Tf0!s^?R!u,5TQ!vQ-!sY52S!sY+f0!sT=g02nYS2^!xz+oGS2_!t6$SQ2[Q2]!yO,4!ug$RO1g0307O6Q2ZfLO6Q2Mg031d!{<1O6Q2Kg033C!s>5Ig034b!s>3O2i221o!tf$2Q2@Q2AO1!u8$Cf2!|0%!tf&!ve%!}O%bQ1OQ!}J&b!}J&`O2!sJ%2>O2!sb&6O2pB1!t$$XQ1]Q2;fV!#5y$=Q1]g036AS2af!{?$!sA%3!vh'T!s+$!t^05fX!t^,f1Q1KfY!#3J$!s@%!t<+!w+%f1g00CfS2b!#5'%2T!#3=$376Q2TO!wZ$!t/04fW!ug-!s^+1KfX!#5c%O1!s4&WO2!sU&!tD+g038[g039AS2c!#8a%VO2S2dO2g00Y=S2eg00?FS2fQ2cQ!s>%3:8S2g!s6'O2Q!s3%!se%!#El$23Q2eQ!s[%!s>%X!#9o$!#8G'\f[Q1;fZO1O4f1!sQ0Y!#7j$h!vv$!wH$\O1Q1]Q1=g03:XS2ig03;!{q$!ug-]!#8L'jO1S2kQ2cO3S2lg03<PS2mO3!yI%g03=LQ2cfZ!t%+!si'\!si+nf0fJQ1Z!#;1$BoS2o!ug$HO3O1g00]?S2p!u+0[O2S2q!vV$<NS2rQ1mQ2cO1!s-$qO1S2sO2S2tg00^OS2uQ2oQ1SQ2f!sG$rg00_4S2v!sw$!s`&!#4V%!s4%O2S2wQ2qQ2s!s?&2sO2O<f1O4Q!s}$_VS2x!t\&\O2S2yO1Q2rQ1Y!sj$yO1S2zO2Q2x!t,&!sA+!t,&{!t=$!s%%fg00`;S2|g00iEg00j1S2}Q1Sg00lBS2~!tP$LO2Q!s<$Q!s7&!#84&!s6'HO2O3O3g00lkO2Q1gQ2|!#CU$1!s0$g00mWS30Q1SQ!s+$g00n5S31Q1Sf3O2f2g00`gS32Q1S!yB&!s2+g00aES33!s5$g00nSS34g00bGS35!s;'c2S36g00cQS37Q37g00d1S38g00acS39Q!sQ&Q36Q!sG$Q!sB$dQS3:!t^%o7S3;!v3$!#bx%2S3<g00e_S3=Q!sA&6O2S3>!tb$fFS3?O7Q1sQ37O1Q34!t27Q!tI9Q!tD&10cS3@!v5$!t/%5O2S3AQ3>O3g016\S3Bg00e<!sC$pO2S3CO4Q!tG1!t0>Q!t'&AQ3<O3S3DQ3=Q!si+O8O8g00ff!sg,8O2S3Eg00gHf0f2Q2X!~D$?!#AB+0h:f0f!~]$?O3dg00hf!tl$Yf1O3O4S3Fi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!}o$6i274__x!#6&$7i284__x!~3%8!zx,2rf1f2O2S3G!#F~$f1f3!#Fa&2rQ1lf2!s7+!#H61126!s+$7!s+$8f!#Li,_O2S3HO1S3I!~8,!#3>&a!#3>&3Jf3fFO5i297__arith!u@$9i2:5cstr0!s5$:i2;4cstr!s4$;i2<6Hlong!sD%<!tu%Q2j!}S,g00>NS3KO2ei2=2_H!um$!#MD$SQ1:!s%$<Q2:f3f!#I}&1f0O3!#MP$2:f4f3f2O3!s1$Q1lf3!uR,2O2O1S3LO2!wo$!v4&S3M!sy,!#Cc$:f3!v^$Q1oO2!t+$2!t%&!tA&!sg%3S3N!sj%Q3N!sj&5f4f3!sj%5Q1lf4!tM,3!#KK$f2!tJ,g03?A!tF%f0O4f1n20010!s#$12!s-%0i2>3bs!x}%>i2?3bs!y@%?i2@1!#D+$@i2A2mp!s2$A!vL03M!xS$>!s+$?!s+$@!s+$Af0Q2;f]O1Q2jf[Q1if:O5!u=%!s?/!uC$!s7'!wu%2sO2!#N:$2!sV,^!y@/^!y@+Of\!sh+!sI$lQ3OQ2z!sh&!s@&_!sc/_!sc+Pf]O3f0!sK&`!sK/`!sK+Qf^!sn+a!t0&JQ3I!t0&f!vK%=i2B3Hin!s3$B!w6$2n201!w4+!s/&!zY$Bi2C1H!s1$CO8Q2af8O1f5O6!~b$ig03@dS3R!s?&Q2bQ2n!#6/$SQ2mO3e!sN%Q!sI0!#<m,2`!#@A$O2S3T!sX$g03A\S3U!#>v&]f\Q1;f[O1Q1Ig03C<S3Vg03D7S3Wf9Q2kO2g026:S3Xg03EZS3Yg03FRS3ZO1Q1gg000PS3[Q1AQ1:!{`%\Q1gQ!s9&A!s9%]Q3]!sT$278S3!wg$!sI'2o!sI%_O6S3`O2f\!sO%80S3aO1fW!#C&1:f]!#C&03OO1S3b!x~&WO2!sI&6O2Q!#N,&Q2OQ2Cf;f^!#Mn'!sb%PO1S3c!x}&WO2!sI&6!#SD%!tH%f1g02?^S3dQ2AQ3VQ3Wf;Q3cO2Q!u$$^!uD$aO1O4O3S3eQ3eQ!#MY$3eO2O9!x{$0f6f0O1g03GM!#E42^!wq+!s4&>!u<&9f0f1O8O2!us%!#P9,^Q1IO3!v&&!ty-0Q!tt/:Q3b!tt']!tt/O2e!#CF&2DVS3fQ10Q11!sF$g00Y`S3gQ23!#Ec/^O2S3hO2S3iQ2?Q2oQ2o!#^k%!sP$!{T%S3jQ2?O3Q2ff2f!z:$k!#4m%2f!sI%!sX,!sG&l!sX$!#6#&mQ3k!sI,3!#9u$n!sI-g03I<!sq%f0!#4z8D1m!uV$Di2E1!}D%E!u$&3mpB112D!s+$Ef0Q2cQ3Hg03I_S3o!#E\%3HO2S3pQ!#EP,3IO2S3qQ!#EC3Q!#E>1wQ3HQ3I!#E-%!s]%rO<S3sQ2pQ3pQ3qQ3sf5O4Q3qQ!#E;'`O2S3tO1S3u!#D{+3t!}u%v!#E>+!#E-'!#D+$!#D&&!#Cw$Q!#Cr$2O2!#Ca-S3wQ!#C_%!#AvVQ3AQ3=Q3<!#@^%S3x!#AL+xO8Q3EQ3F!#?l$!#?`$!#?W$!#?O$!#?G$!#?6+0f1O2Q3G!#>f4!#>`-c!~t%y!vu'f3O!t&%9!#>2$!#>&$!#=x$O4!sB&CO4!yO'?Q3iO3g017fS3z!s9&23Q2B!#f^&!{S%f2!{}+3S3{Q23p-0f0!sK&3ff4g03JJS3|Q3Z!#H:$=Q10f3faO3S3}O2S3~Q11Q19p-0f`!s_-Q3|g03KgS40!t+$41Q!sV$42!t4%Q26fbg03L\S43O2g03MVS44fcg03O8S45f6!y;$1>Q1:p-0g01PUS46g01QJS47fcO1fbO2Q44fdg01O]S48fc!$'K$!$%V$49O2f7f6O4!tf,6Q3|Q!ta%!uB&5fcO3S4:O2i2F1xi2G1ln10112F00021012G00n!|u'!|t$i2H4path!sN%H!s=%2112112GS4;!sT01O2S4<!vr02H]S4=!#4U%>!#5d/b!#Sr'!#4i%!#i$&3}Q3{O2S4>O2!#Yo-3fQ4=Q3`O1S4?Q3f!xS&3{Q3~!#e9&!tE$f0O3Q!sd%i2I1r!si$IS4@!sl&3`Q4@g00JIS4A!y>21!y>-4B!s{,3Q3`O3S4C!vk&2f!s5$DO2O2S4E!x~0!s@$F!tP$S4!{g&Q1<Q4C!s+$DQ4B!s]%H!u6&1<Q4F!yL&IO2S4J!s[&4Eg03P0S4KQ3{Q4IQ4G!sV&!t;%5!t;$!ta&4fbO3S4LO2Q4K!xt,!t\$MQ4:!t5$M!s+$:!ui/4!ui/NO2O2!sM$!sz$6fdO3Q4A!su&8!su&O!vT'0f7feO3S4P!sx/6!sx/QO2f1Q4AQ4PQ4Qf0f3O4O4i2J2H!xK%J!s+$Cf0O5i2K2H!#BA$Ki2L2H0!s2$Lf0O!#3m$CQ4HQ4KQ!v}$Q4JQ4F!uG$L!tM/3!tM/R!v,%4:Q4N!sQ$!s+%MQ4:!ua%!v&05!sa/S!u+$Q!sV$OQ4PO2f0!s9$OQ4Pf3f1O4O4!u93!u3%!u,3O4!zl&!yj2!#3u'!y`%Q4HO2eQ4?g02JSS4TQ3Y!sH$Q3\Q3]O3O6Q!|]+=Q2bQ3JO!},$U!|Q&g03PMS4VQ!s8'6!#=s%3HO2S4Wf0O6!#6C$!#bq$L8S4XQ1;f^O1f_!#JZ%5S4Y!tu,2!tA,<!tA$Q!}i4!xy%1f_O3S4Z!vo/0!vo/[!~N$2ei2M3evs!v9$Mi2N3mo'!s3$Ni2O3rs!#KA$Of@fAO=i2P2Hc!u&$Pi2Q5Hlong!sG$Qf0O1Q1ZQ2hO1!#^75Q2iQ2lg03R6S4\f[O1!#]e,S2fZQ2c!sW'2nQ3og00CNS4]!#:;%ZO2S4^Q2cO2Q1kQ1mQ4^O1S4_!#Pq+!#>e+4]Q1mQ1kg03T_S4`Q4^Q4_!#>\%4_O2S4a!#>~0O<Q2p!u5$fQ2cQ4^O2S4b!uH&!#?w+!sb%cO1S4dg03UAS4eQ4bQ4c!#@2F!tT%4aO<O3f0O4Q4dQ2xQ2q!#]b'2s!#]u-!#?];!#?ABg01Bh!#?ZU<Q3=Q3A!#Y:&6!#Z#IAQ3B!#@9+!#@'HS4f!#@-+1f0O2g019iS4g!#7J&k!#XU$!#@B4S4h!#@E$!#b|&3h!#@;:i2R7Hshort!#Oe$RO4fJQ2x!yS$!w:&4_O2!w/[!v7BD!v7$!#]&&S4i!vo+4i!#CJO!#[N$!#CM$!#{1$!#[_%2!#[N2!#C`-2zQ3OfC!v70;!#~5&n!uo%3KO2ef9!#Rj5Q3SQ4\fZO1!#RU,T!s9+Q!#L//Q!#L&$3iQ25!#Km23j!#{P$4]!#]o%4j!#<A&]!uJ'!sO%l!sO$!#K[%4kQ4j!s@'n!s@-g03Uj!#KR@S1y!v^$S!s+$F!t`&4k!v9$S!s+$F!#KM&Q3oQ4]Q3H!#3c'!#^`+!#3[6Q4`!#K4%3r!#3K93p!#3@$3qO1S4lQ4e!#KJ'O3f5O4Q4lQ3uQ!#K&04fQ!{@03y!#HP=R!#HP65Q3iO3Q!#HK%5!#HK%!#D5$3{Q4;!#CK-!#ua%Q2_!#;R&!#Gx&_!#;]1!#Gs&mQ4DO!#Gp,aQ43!#G2$bQ45f5f4!#Ga,Q46Q47fbO1fa!sK%cQ48fbQ49O2!#H5&!#Ar,!#GG'4LO2!#G1B!#G%7O2O4Q!#<D1Q!#<'$4[!uT,^!#<<-!uT-nQ4Z!uT/`!uT+aQ4!#a4$!uT4aO1f`!uy+8fa!uT%!v$%4!u=\2S4o!#V'$M!#<y$!#<r$!}%24o!{/$!#a=$N!s+$O!u]%!$7A/0!$7A$!$0J-`O1Q3QQ1j!$01'3JQ3L!#3c'!$-C&3O!$-C24!$-C+!#`#%d!#`J-d!#`J&4pQ1yO3!#<@+!#=\$6!#Yi&!#_',B!#_'1f!#KR-4\f7!#3t52BQ!#A`$;O1fi!#A`&!xX3;!s7$n!#AH'iO3S4qO2S4r!xU,=!xU+k!xU<k!$@@%44flQ48f>!xU/1<Q4!$3;$0f3fkO3S4s!{$]2!xB7!#yk'hfg!$G$'i2T5Hcase!sL$T!s+$Pi2U6!#;7$!s6$U!s+$Bi2V3Hdd!s3$Vi2W3Hsl!s3$Wi2X3Hl!y_%Xi2Y2Hp!s2$Yi2Z3Hnz!s3$Zf\!yh/Q1h!yi5_O1Q3P!#jd$Q1h!$3}$4t!yw,Q!#Vg'Q1hO2S4uO1!z/3Q1h!z03Q1h!z14!#ny/c!z1+vQ4t!z1/4u!z&4A!z&2e!z&1!tN$!z'<!sD$S4wfh!z/3!y|0hO3!#H%$!x86!#g,+gffQ4wQ1I!#ID%C!tf0g!uK+x!#IV$XQ3YQ40!#KC&!#fZ$Q3^O1Q3_O6S4yO2ff!#IV&fa!#f@1Dfg!$&D9h!ux+S4z!s7&WO2!sX&!#fO5Efh!#fO0!sq+i!sq-{!s7&WO2!sX&!#f^2!#dc/EQ4{O2Q!u<$h!#fY/4|Q4|!#fY%4|!#fY,@!#fY%VMQ2SQ!u2'2>!u2&Cf0f2!#fE7h!#fE$g!#fE@DQ4z!t`'g!#fE7!y<84w!#4=34rO2S4}!vh2!sR%j!#tI%5!#<q&<Q4m!y`&2fjO3S4~!xv$5!#^_/3!#Ol+G!wI0k!{60y!#O{+4~Q4BO2S51O2S52Q52!vr&52!vr-!#t^&3S53!#[++4yO1S54!#[+%5!tV/!sR%5Q51!#?@'IS56!sb'yQ56Q!#Zu$!|5%!#Q{'yO3S57Q4q!uT%8!uR0!sC$9!s{$S5:!#ZR+57!sp$qQ!#Qs$S5;!vU,59Q4~O2S5<O2S5=!s[&58Q4KQ4BQ5<Q5:!#UG/4!t6&>Q4s!#ZD-5!s>&?!wM&4flO3S5@!t3$?!s+$@Q4RO2O2Q!sK+5fm!#Z9-7!sj&!#]g'0f6fnO3S5BQ4S!#Yz&!s3$!#Yz&!vZ$!#WaCQ5;Q4KQ!v;$Q5=Q59!ux$sQ3!|M$K!tj%!s:$R!u#&5@!ty%@Q4NQ4AQ4S!s?$AQ5B!#Y:&!s3$!#Y:V4}Q5;O2eQ54Q!#Xn$!#4Q+O3S5C!#Xq-F!zh0j!zh-S5D!zk&Q4VQ!s3'6!yg&!#A9/fJfKO=!s2$T!s+$P!s+$U!s+$B!s+$V!s+$W!s+$X!s+$Y!s+$ZQ19Q1:!#:h0f!$#N,!#:q2cO1Q4v!#:q&f!#~]'!$J{04p!#:w,!sK$3!#~G$!#:}6!sF$4f!t;%!#;-1!sB$5f4O3!#;73gO1Q4x!tX06f5!tX'!#BD2!sH&7f6!#:$%!#;J0EO1!#6l%!uv'8f7O3!#;??!sM$<f;O3S5EO1fl!#5:1!#B+&Q5EQ43O2S5F!#Ac%5!vR$!#B03lO1Q5E!#B1$mQ48!t1&=f<O3S5G!#B>$3f2!#B>%!#<L+lO3!#B;C1!#<l91=!xn$!t8$:f9O3Q1hO3S5HQ3z!s@,;f:O3S5I!s8$!#Dy&0Q4gg0141S5J!tL%G!#CA%!tE%0i2[1!#8g$[Q1OQ1hf0O6!s[%:bQ4gf0O2S5KpB212L!|R%Q1ZQ5HO1S5LeQ5L!v]$I!#Ed$23!$3e$!#wa,5F!#=X$!yI4>f=O3!s]$!sG$!x1@BfAO3S5MO1fr!x17f4Q44fr!w}<rO1Q5MO2S5NQ44fs!x$,CfBO3S5O!x$=r!x$_!#G$'qfp!uE,@f?O3S5P!$V0%12Ti2\4Hdo!#F|$\f1!vK,5G!zX&Q!#{r$!vF@Af@O3S5RO1S5Sfq!#ea'5T!vL&44fq!vD+!u'9g01NmS5UQ5UQ!#XZ'26!#|~%!tR$1=Q5U!#3[$!#XC%5V!s;&1!#@,'!s[$2f1!s[&S5W!#:{&W!sR&3f2!#Xj,X:!#Xj%!$3:9]1q!z>$]i2^1!#f\$^Q!tu%5V!u1$]!s+$^f0Q5PQ4!$64$!t8$!s6%O3g03Y1S5XfrfqQ5SQ1IQ3WfN!#8//r!#?q/5fl!#Ei1Ofr!#Ei9s!#Dv+5Y!s7&WO2S5Z!s[&!#El5Pfs!#El9t!st-[!s7&WO2!sX&6f0g03Z_S5\Q3WfPQ5[O2fsQ1Ag03\@S5]g03]7S5^g01j4S5_ftO1f0Q45O3ftO2i2_2fd!vd$_f1O4S5`Q5`!#B;&`!#B;,K!#F/%]oQ2SQ5YQ!uF&NQ2X!$Q?$O2S5afef0Q2YQ2iQ4\Q5MO1Q2i!#7g$f0Q4\Q43O1O3i2`1c!t$$`Q2YQ5UQ43!z$$=!s`%f0O1!sT,!xT&2X!s}&!s<$2Q5Mf1O6!#8f%OO1Q5YO2f9O6O:!#G_5s!#G_$!w}%!vN%O!sX%rQ1AQ5]Q5^Q5_fs!v?,s!#=Z%_f0O4!#G`@!}2+DfCO3S5bO1S5cft!#Gt24ft!}/-S5d!#H#4!sq+EfDO3S5eO1S5ffu!#H;144fuQ45!#4[$O2S5gf0Q5gQ5g!x,'g!x,-5!#GB&!#^x/5dO4!#@67UfVQ1OO<pB212\!#\~$!sA$!#@E$\!#7|&Q!#=~$!v04!#3p'!#7$1qO1Q5RO2S5h!#7Q%8Q5M!#6t<q!#6t8!#6f92Y!#ap+!to$g03_ZS5if!#=t$PQ27O2!#@'%!u?$1!sZ5Q5iQ25!#5<$!sM-!$GU$5O2!#:Y+?f>O3S5j!s|$f9O6!t3$j!#:k$1!#hW%3g03`7Q5j!#Ai%S5keQ5k!v-&pO1Q5PO2!vF%O1S5lQ2XQ5l!#<%&5lQ5h!#6K$>Q1:!s9&!sc%sO1Q5O!#<#FGfFO3S5mO1fw!#8\+n!wj2!#<,$x!#;\+HfGO3S5o!wf$S5p!wi8wO3S5qO2S5r!woL!#;W+vfuQ5f!#;F+a3Hfs!s3$af1!ug3tO1Q5bO2Q1DQ1:f0O2!uo=5oO1S5sfx!}85xQ5p!#;A>Q5Xfwfv!v],FfEO3S5tO1S5u!#8}%!#7M0w!#7M,vO2S5w!{@$t!{@%q!#931Tfw!#939x!sn-x!s7&WO2S5y!s[&!#935Ufx!#939y!st-z!s7&WO2!sX&6f0!#5^%UQ5zO2S5{fx!#5a/y!#5a$!x}'IfHO3S5|!x}&}O3fy!#5x'1O4S5~Q5~!#4+&~!#4+,P!#93%a:Q2SQ5xQ!uF&SQ5afjQ5mf3f0f>f<fBf7f2O@!#7f5x!#7f$w!#7f,TQ5xO2S60fw!u-0x!u-$5pO3fx!#7iO5|O1fy!yH5yQ5}!#7Z'61!#7Z=JfIO3S62O1fz!#7W4zQ48Q62!#5F,O2S63f0Q63Q63!vY&63!vY,Q5!#7X061!#7X9Zf[!|:0vO1Q5tO2Q1s!#3`$64O3S65g03bfQ5lQ64!sP&wO1Q5mO2S66!|g&3O2S67Q3g!sN$6Q64f0O4f2!#5%$!sb%67!#qa$!s4%5l!#3L+0Q4gQ!#K-&2!~k%!s#$!tx$!#J~$!t5$4O2!#K,%Q!#Jy&i2b3Heq!s3$!$ka$CQ1ZQ65O1S68eQ68eO<!#:#,ai2c1!#@N$c!$'I$!#61$NQ64!~z:5ufvf!#d0>v!#d0GuftQ5c!#d0+Q!}00u!#]`2ft!#cd'o!~l2Rfu!~l:v!}v,69!s7&WO2S6:!s[&!~l6Sfv!~l-5v!#4L%WO2!sA&!#cP<5w!ty%v!#cI/6;Q6;!zX';!~3-N!~3&cDQ2SQ69Q!te&QQ5afhQ5ef0f<f:f@f5f2O?!~16v!~1%u!#cR@RQ69!vd'u!#cRI!#:z'5rO2S6<!}h55sfx!#cE?xO3S6=O2O2S6>!#cE65{!#c&/6=!#c&$6?O2S6@Q6@!vS'@!~,2YQ3fQ!#bp'6>Q1<Q55Q6?O!#bd+6A!#bd+6A!#bd/57Q5!#bW$6!#ar&!tB%C!#bJ25!#bJ'6D!uZ,59Q6=O2S6EO2S6F!s[&6B!#bJ%6EQ6C!sQ'>!v,&3fyO3S6G!#`5%!#b<+zO3S6HQ!#b<'6H!#b<5{!#b<$!#b/0|O3S6I!#b/,!s3$!#b/Q6D!#b/%6?Q6F!#b/%6G!#b/'!t]$!uq$!#b/&6H!tl$6H!#b/26I!#b/,6I!#b/V6<Q6D!#b/%!#at,60!#aV,!s3'!#aV8XfY!#aV/a!#6D&1021112G01!v@$2pB212a!s+$2i2d3Hnd!s3$d!sc-\n01121010201!s_0!#IH$1i2e3Hne!s3$e!s_-!#btMi2f5path!$;{$f!s+$`!#Tp$!#\W&!tM$!#xr&fLfDfCf=f<f;!#7+%!$+L$T!s+$!tH&f0O1n102!sZ$I00!us&1112E!u1%!s+$Ii2g3Hs!$hK$gi2h4Hmem!s4$h!s:'i3Hm!$h~$ii2j1i!s1$j!s+$!uQ0!u&&!#Vr-!#:U-Ci2k2Hh!s2$ki2l5Hminv!s5$l!v4/!sm'11!sm;m4Hro!$V&$m!tC+!sT:!w&%!sLCi2n3Hf!tU%n!sSEo3Ha!s3%o!t|Ep4Hsv!#TX$p!sTC!s+$Hi2q2m!$}u$qi2r2m!$B;$ro").
Qed.

Lemma wr_at_read_bytes_map : forall ms a n (len : word),
  wr_at segs (ms_mem ms) a n -> bv_unsigned len <= n ->
  exists w, read_bytes_map (ms_writable_byte segs ms) (Z_to_bv 64 a) len = Some w.
Proof.
  intros ms a n len W Hlen. rewrite read_bytes_map_eq. unfold ms_writable_byte.
  pose proof (bv_unsigned_in_range 64 len).
  destruct (read_bytes_aux_wr_at segs (ms_mem ms) a n (word_to_nat len) W ltac:(unfold word_to_nat; lia)) as [w Hw].
  exists w. exact Hw.
Qed.

Lemma access_okb_wr : forall buf count,
  0 <= buf -> 0 < count -> buf + count <= TASK_SIZE ->
  access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true.
Proof.
  intros buf count Hb Hc Hbc. unfold TASK_SIZE in *. apply access_okb_of_le; rewrite ?unsigned_lit; unfold TASK_SIZE; lia.
Qed.

Lemma read_facts : forall ms mo fd buf count,
  at_node segs (NRead fd buf count) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NRead fd buf count).
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#&;fp%1p%2p%3p%4p%5p%6p'2p'3g01mBg01nIS10g003]S11Q!s%$g01o?p,4segsg03e2S12f2f1f0O3f4O3g007ZS13g0085S14g003;S15g0010S16g001SS17g0021S18Q!s%1g002VS19O1O1O1S1:!s,%;O1S1<O1S1=O1S1>O1S1?g02MTS1@f5O1g01NKS1AQ1>g008lS1BQ1=g00;KS1Cg00;iS1DQ!s%0!t3&!t0%EO1S1FO2S1GO2S1HO3Q13Q!u>$<NS1IQ1C!s[,S1Jf3O2g00:RS1Kf3g00:nS1L!sL$8!sL+M!s6$!u3$NO2S1OO2O2!s~$4!tw$2UhS1Pf5g02WCS1QQ17!t3$!sh,RO1S1S!s}'RO1!ua$:FS1TO3S1UO2Q!u`$f3O2!u%&4Q1>Q1Pf5Q1QQ!sb&D!sb&Q!s]%V!s]+2!s]@!w[%!ul,W!sj-X!sj+1!sj+3Q1Kg00BQS1Yf1O2S1ZQ1If1!ss-!s%AD!s%IE!x$,!s$MS1[O2S1\!wH&Ig00<jS1]f2f1O2!tqL!s%z<!u7E!s$US1^O2g03fOS1_!}k+2]]S1`f5O1!uq$4O2!s$,g01kgS1af5O1!y&$?g022:S1bf6!z9$0AS1cQ!}8%dO3g0231S1e!t'&f8f7Q12f6f5f4O3O4pB1000!s+%f0!sx%Q1@f7O1Q!|s,Q1IQ1Jf6O2Q1Kf6Q!|72Q1Pf8Q!{S-6O2S1f!zw28Q!{>-5O2S1g!sH5!zt,4!zt0Q1Yf4O2Q1If4Q1[!tM+IQ1]!uB$2Q1^O2Q!ve+Q1`f8O1!sB$!v`0!uH07!uH%7!uH79!uH/7!}>49!uE&f!s>5!u;$g!u425!u4%5!u446!sA%!u449O1!sB$!u4-Q1af9!xg'Q1bf:O1Q1dO3Q!xP,<f;Q12f:f9f8!xP7!uq'9!uq%9!uq7<!uq/:O2S1h!u\2<!x;/9O2S1i!sH5!x;,8!x;48!v,%8!v,49!sA%!v,4<O1!sB$4!x92!t>'=!u&/;!wu4=!u#&h!s>5!tu$i!tn2!v=$If9!tn4:!sA%!tn4=O1!sB$4!ws/=!ws/>!ws5@f?Q12f>f=f<!}E:!tt$?!uS/=O2S1j!u>2@!uV&!s>6!wM,<!wM4<!u]%<!u]4!sS$!u]6@O1!sB$4!wK8A!y,/>!wK4A!t[&j!tT2=!tT%=!tT4>!sA%!tT4AO1!sB$4!w1,A!w1/B!w15DfCQ12fBfAf@!w1?C!u9/@O2S1k!u<2D!u<&k!u<2@!u<%@!u<4A!sA%!u<4DO1!sB$4!vh6E!w~/A!w~4A!t:%A!t:4B!sA%!t:4EO1!sB$4!vN'E!vN/F!vN5HfGQ12fFfEfD!vN?G!tw/C!tw4D!tw%D!tw4E!sA%!tw4HO1!sB$4!sU+!sq'E!sq%E!sq4F!sA%!sq4IO1!sB$4!uh%I!uh/J!uh5LfKQ12fJfIfH!#689!tV$G!tV%G!tV4IfH!tV8LO1!sB$4!sS/JfI!sS8MO1!sB$4Q1afM!u%/N!u%5PfOQ12fNfMfL!u%7!t8$LfK!t88PO1!s^$!t8$P!t8/Q!t8&f!sX2SO1fPfOO4!u='YfQ!uJ/QfPO2Q1LQ!#H$%<O1S1lO2S1mO2Q11!s],0O2S1nQ1Kf0fQO!#@g$AnS1o!tS$5Q16Q17Q!#J}&pO1S1qg03giS1r!t_-VO1g00CfS1sQ1]fSf1O2O1O3Q1cQ!s\%tO3O1!v/%i201ipB1120O2!vc-UfTQ12fSfRfQO3O4!vW&YfS!uR/T!s5%!u?-!u5&T!xs%!u0%qQ!tn0YO1Q!ti%V!ti,!ta-!t\,!t5'UfT!t59U!t5>Z!t5+W!t5>!ui-YfXQ12fWfVfU!ui-]fWfV!tM9X!tM>]!tM+Z!tM>g02<0S1u!tR'\Q1GO3g02eVg028fS1vg029^S1wO1g02:\S1xg02;5S1yQ!s^,^!s^$S1zf]f0O3g03hfS1{g02jGS1|g02k@S1}Q1zg00@?S1~O2S20O1Q!s;'?`S21Q1~O1O2S22!s>%Q21Q!s<'1S23O2S24Q!t4&6O2g02>3S25p-0Q!tf$>mS26Q!ti0_!ti%27f^f!u{${Q1|Q1}Q27Q1~O2!tR%27Q!tM-8!s9'!t@$9Q!sc&6f0!se$BQ1=f]O2S2:!s3&\O2S2;!s3&[O2S2<!s[+S2=Q2=g02@VS2>p-0Q2=O2O9i215lemmapB0121g03ii!uR&g00[<S2?!x^$FO2O4g00MQS2@!#8/%^Q1UO2S2A!s6$x!uK%f0O1Q28Q!u#-!t9$i221b!t3$2Q!sh/VO2S2B!sh/Q1Pf_!t%$O1S2Cf0!sr4!sm6XO2S2D!sm,2C!sm&!t-$Ef0!sh>2;!u75E!se&!s~$F!sc?<!u202:O1S2Gf0Q!s\@!wj%ZO2S2H!u'-GQ2;!tyKf0Q2;Q!xQ-!sT-g02nY!zN+oG!t'$!sS%H!zx,4!u#$;O1g03kQ!sG$@Q11f\!x`$Kf0Q1OO2S2Ii231z!t$$3g013IS2JQ1MQ1NO2S2K!#;C$Q1MO2S2L!#5x$!sB$!s?'OO2!~M%S2M!s/'N!sN'!s\$Og0141S2Pg014MS2Q!t,%f1O3pB0000i242H!zb%4S2RQ2OQ2P!si'!t-+pB1!sF$SQ!to&lO2S2TQ!td,l!td,m!td,U!s/'V!t#&!tO&l!tO,!tI'W!tI1m!tI3Xf1Q2?g0151g015W!uZ'O2Q2LeS2YO1S2ZQ2Uf4Q!s3%[Q2M!wq$1g00T4S2\g00`;S2]O1g0!te$^Q!s3&n5S2_Q11f1O2S2`g00aES2aQ11!sE%SS2bg00bGS2c!s;'c2S2dg00cQS2eQ2eg00d1S2fg0168S2gQ!sQ&Q2dQ!sG$Q!sB$9ES2h!sB7f3O6S2ig00acS2j!se90dQS2k!uJ%o7S2l!yi$9O2S2mg016\S2ng017CS2o!sL%e<S2p!sL$!y$$qQ17Q1;O1O3O4g00fFS2rO7S2sO7Q1cQ2eO1Q2sO8g00ff!tS,fO2S2tg00gHf0f2!wR$0MoS2ug00Z\S2vO2Q14Q!s6$h:f0f!wa$vO3dg00hf!tP$Yf!tE$S2wi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!yD$8i294__p!s4%9!xR%Q13f1Q2I!zF$f1!z{38!s+$9!#<d%JfcO2S2xfcfYO3i2:7__arith!t<$:i2;6__sat6!s6$;i2<!s6%4!s6$<i2=!s6%3!s6$=!s<'>!s<%5!s6$>!sb%g00=GS2yQ1=Q2;O2g01>2S2zf\Q2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ!{,$Q!z~$Q11Q2\!zd$Q!zl&Q2`Q!zX&Q2b!y<7Q!z:9Q!yj9Q!ye$Q!y:&JO2S2{g00e_S2|Q2mO4Q!y6%}Q!y91!t2]YO2S2~Q!t,030!saBmQ2nQ!{:$Q2qQ1=O3!sa&O7S31O8Q2tQ2w!ye%!yY%!yP%!yH%S3!#G3-Jf0O2!yB&!#GE&1O2S33!yR&mO2O2S34!yW/S35f0!yG$2!y<%!xN%!xj%!xv/!xl/O2O6O2O6Q2DfFO6Q2BfJO6Q2AfNO6Q24g031d!#BE0O6Q22g033C!s>50g034b!s>3O2i2?1o!u`$?Q1vQ1wO1Q1xQ1yf1!#C9$!#:F-!s:&6!|-$12?g03lMf[fZ!zO}30!yN+30!wrC!wo$nQ33!wD/f0fbf>!wAO!xF&[O2e!uOG!#3L%!|{~!|{/~!{4$!{d,6Q2i!|k-36!vCC!#5Q1!#S-%0O2S37!#l'$Z!#5T9faQ1[O2fafIO3!vmO!t0$Z!vmJ!te$!vm4g00mWS3!xQ$!#<^$!|v$9f1g00`gS3:!vP$O4S3;!w>D!w#>g010c!#3=&!#;i$!#sG%2S3<O3Q2|!#4;&^O2!wL+=!wG,=!wGCi2@4__x!#DF$@!ue&!#O8$0!wG%^O2!s7&!u]$!s7$!wZ4@f0fafbfE!wRQ!s}$[fZO2g00>NO2eO5!#<l'OJ!~G$!#9i$HO!#<v&g01MSS3>g01j4S3?f^O1Q2:O2Q15g01KcS3@O1Q2?Q15Q3@O1f0!#=i$!s5&Q3>Q3?f_O1!#H4%^O2O2!#3d$5Q3@!sQ5a!sQ+`O2S3A!sT'!#Rs'cfbQ12faf`f_O3O4i2A3Hlk!v8$Af1!s{8b!s{+aO2S3BO2Q1AQ3@!{c%CO3g03n:fc!sK&bO2S3Df1fBf0O5g03o^S3Eg02F1S3FQ1>!s%$3Q14Q3@f2g01L[S3Gf0!#SZ$K!vf&!ss%cO2S3HO2Q1JO2O2i2B1c!xo$BO2Q3E!sk&1g03O8S3IO3Q3Fg01NmS3JQ3JQ!t?+3FQ2^!#X~$3KQ3K!tP,4g01O]S3L!#w'$S3MO3!u{'KO1S3Ng01PUS3Og01QJS3PffO!yw&AQ3K!u}%QO3O2i2C1d!tm$CO2i2D3off!s5$DO2i2E1p!s3$EO!#d9$3EQ!v-53Q!v%;d!#WD$!u~$!uy52Q!ut&Q!uo5!ug25Q!uY'3NQ3OQ3Pfg!uG&!u=%!u8'!u1'!u+,!y`-ffeQ12fdfcfb!#YU%!uD54!uD<e!uD8!sg45!sg<fO2S3R!sj2!tn-hfgQ12fffefdO3O4S3Sf0!t&07!t&<hO2S3T!t&+!sY,8Q3Gf1!sY7iO2S3U!sY&!tU-lfkQ12fjfifh!#\t&!sq$:Q3Gf3!sq$2@Q3@Q3Gf4O!}89n!}8+mO2S3VO2Q3C!tR5nO2S3WO2S3X!tU3qfpQ12fofnfm!#ds/12Ai2F1e!v^$F!tI5m!tI+lO!{Y'!tz'!#j#$!tR'!te$1JO2g01:b!tJ-pfoQ12fnfmfl!#Lr$17fS3YQ11Q3XQ!#TP'JO2S3Z!tW$3f0fnQ2zfn!#;AG32Q35f0fufk!#DZRQ1Kfn!vL%!#@BH!#@E\!#H<E{!#;`%!#Ik+!#A9P}!#@d0!#RU94O6S3[O8!#A%Hi2G4__p!|p%G!ux,3Z!#IT+1O2f2O2f!#kc/!#A?-!s+$Gf0g019iS3\Q1KfvQ1OO2fvf7flO5!w}Mi2H2Hk!s2$H!~W&H!s+$Af;f0f:O7i2I1!s9%If1f0O2n20010!s#$12!s/&!sF%!#3>$!sL%i2J1xn201!sQ,12J!sQ+f0O1!#6o+3!#6oL6!#6o4h!#6oJ!t>+4!t>M7!t>5i!t>HQ!#5z$!#6x&I!#4J+I!#4F7iO1Q3T!#4<'!~P+kfjQ12fifhfg!#3t%12A!t4$!#3i5h!#3i'gO2S3]!#3l+IO2S3^O3g03A\S3!#q]&fjfiQ12fhfgffO3S3`Q1Gg026:S3ag03EZS3bg0408S3cO1Q2\g000PS3d!vN$KO2O1S3eQ2\Q!s9%1>!s9%fQ3f!sT$278S3g!sa$!sI%g00BoS3h!sN%iO6S3jfi!sR%80S3kO1fb!#Op1>fj!#Op&3UQ3TQ3]!s:&6O2Q!#k+&Q26Q1yf?fk!#jm'!v&$jO2!s]%!sA&6!#z/%!t1%f1g02?^S3lQ1wQ3jfk!ty$kO1O4O3S3mQ3mQ!#j<$3mO2O9!wC$1f=f0O1g040m!tb2f1f<O8O2!u2%!#l^,kQ1GO3!uA'!tO,0Q!tJ+j!tJ/O2!#9B$?g02DVS3nQ10Q2^!sF$Q2@!xj,^!s1+1x!zz&!sM&f1!sw+3S3o!sN%p-0f0!s-,\!#B~$!uW$!{H$pO1!#I|$!{_%nf7Q3ag042VS3pQ1pg043NS3qf0f1Q3WO3S3rO2S3sg044CS3t!w>&oO2Q3rO2Q!x|'Q!xw$3iO6!uw&0f6g03\@S3ug03]7S3vQ3?fq!{,+pO2Q3Lf2g045HS3wQ1=f1Q3sO3O2O3fqO2O3O2Q3\i2K4datan10!#3p%21112K0!uW$!s%%!uF+4g03JJS3xQ3c!v8%y!t]&3fnO3S3z!sz$!s%8i2L1fi2M4chani2N6offseti2O2ski2P2idi2Q6writeri2R2rdi2S2wri2T4sidei2U2sti2V3ctxi2W6familyi2X2afn0112L000>1012M2112E12D20!s-$N!s-3001012O2012P12Q2012R12S003!s8%T12U1012V1012W!sM&X!v#,3Q3xg045mS3{!v#%|!v#&2fmO3S3}O2!vp2L00!y1/3g02H]S3~Q3jO1S4!{A$3Q3}Q3oO2S41!#E$'?Q2@Q3nQ3jQ3n!zg&3o!tZ1!wV&Q3}!#D[-nf3f0O3S42Q!sv%i2Y1r!s{$Yg03P0S4!#<+&kO2S44Q1KfkQ1O!}:&!{w00!{w-45!t1,2Q3jO3S46!uw&1flO3S47!tW'46!s+$7Q45O2S48O2S49O2Q!t<%l!t<%4!#Ws&!tV$:Q1IfkQ1[!tV72!tV/;!zZ-!tV&<Q3z!tJ+<!vK$zQ4;!#L_%!t&%l!t&$g00JIS4=!t/24!t//!#Hz'nf6!t/&?!u_&5fpO3S4@O2O2S4AQ!~T/!sO$B!s9&10f6fqO3S4C!t6/5!t6/DO2S4EO2S4F!#@H$!u5$?!s+$@Q4>!t3%G!s6$D!s+$BQ4CO2S4HO2S4I!s[&4AQ4!sH$4HQ4F!sQ&!td%8!td$!t^&7frO3S4J!wA&!sG$9!u,&K!sJ&8fsO3S4L!t<$K!s+$L!u6/7!u6/!#qK$!sb+9ftO3Q4=!t%&;!t%&N!v0,:fuO3S4O!sx/9!sx/PO2f1Q4=Q4OQ4Pf0f3O4O4i2Z2H6!{%$Zi2[2H3!s2$[f0O5i2\2H5!s6$\i2]2H4!s2$]f0O!s<%[Q4G!v>$BQ4EQ4IQ!wi%4J!tS/6!tS/Q!v?%4LQ4M!sQ$!s+%KQ4L!ug%!v008!sa/R!u2$P!sV$NQ4OO2f0!s9$NQ4Of3f1O4O!to%Z!u9,!u3%!u,3O4i2^2H!~m%^i2_2H!#om$_fSO5i2`2H!#DN$`!s+$IfaO5!|G&!}`2!#3/'!}V&49O2eQ40g02JSS4SQ3b!sH$Q3eQ3fO3O6!#AW%l!#9P'kO2O2f3O6!#{U$L8S4TQ12fkfjfiO3fl!$Wm%!tG040O3Q48O2O2ei2a3evs!ty$ai2b3mo'!s3$bi2c3rs!#WH$cfGfHO=!s2$Af6f0f5O!#J2$!#G'%!#E[E8!#E[4j!#E[I!t+F9!t+5k!t+F!#Ez,jfiQ3`!#W^$!t9@;!t95m!t9@!ss?<Q3L!z>$2!sy2nO1f3!sy:!u+-nfmQ12flfkfj!#VM&!t67>Q3Lf5!t66pO1f5!t64!sh6?Q3Lf6!$YS&!sh-qO1f6!sh2!tp-rfqQ12fpfofn!#[^&!s}-AQ3Lf8!$Qp&!s}-sO1f8!s}+!sW,BQ3Lf9f5!sW4tO1!$K,$AQ3K!u`'!tU+vfuQ12ftfsfr!#Yn/DQ3Lf;!$Qc%!#LL%Lf<f8O2S4U!#LU7x!}6+wO2S4!#Yu+!t\-yO1f>!t\+6!t\2{fzQ12fyfxfw!#Yu2!v`$!#M,5w!tD+vO2S4W!#M,'4U!v&4xO1!$I|$!tL$5O2S4XO3Q3qf6f:Q4WO3Q3K!$/:$!#ZL%4VO2S4YQ1!$@a$!$1>&0O!$E}&xO2S4ZO!#81$3g046aQ4VO1g048LS4[!s3$S4\g049IQ4V!$0@%w!#k\$f0Q1[O2S4]!sf%!#ro~!#ro;i!#YjD!#nT'!t{$^!#nW&4_!#Y<,4_!#rzQf1Q4]O2Q1\!#rp8KQ1Yf~O2f~ff!#nDO4YQ2zfw!$$V~!$$V736Q!v00!#~=E4`!v&%Q37!v'%!#}r14af0!uv$!#`>SIQ4Yg00AVO2e!s8%!z~,Q4\O2Q4V!~9&Kg04:LQ1pg00VbS4bQ4ZO1S4cg04:kS4dQ1pQ4bf<O1f8O3S4eO3S4fQ3K!$e2$9RS4gg00:2S4hQ1pf0O2O1fyO2i2d1l!ua$d!t8$hg04;IS4iQ4cQ!sR$Q4e!#Df$jQ3h!u+$gf0!sc'e1n!sc$e!|D&x!#tz%4gQ4ig04;`S4kf0O1!sr'!tx%k!}s%f=!tU$9O3O2!t_'!}]'3I_!so+Q4kfx!sj;<!s`$8O3O2S4lO2S4mO1S4nfxO2!ut%S7S4og04<@S4pQ1Y!~q%q!t&$lO1S4rO2S4sfxO2g00^OQ!#w9+1f!#AJ$J!s4%!#xo$8BQ1!#_v%O1i2f1y!sJ$!#p0$JQ4nQ4sg018`S4t!vR$!$qe%!t?$g!s{0!s1,3hQ!$Bv$!v}%!v#&JQ4m!st$4<]Q3h!s%&!sw'g04=C!s|&4gQ!u[$=c!vL+qQ4tQ11!sX,4k!t@/!tY$Q!v0%0!t>'g04>Ffxfx!t\%!vI%uO<Q4lQ4r!tq'rO2OBO<!sN$4uO<g00_VS4v!vn$!$<7%4rO2g04?3Q1YfyO!#a8$!#N`&yO!#xn$!tN'yO2S4wfy!#;y'IfyQ1Y!sL,wQ1Y!y=%!sX&zO2!ux%?Uf0!ut$!y37?!y3$;!s`$1S4x!tU-f0Q!s6$!t/&o!s6&S4yf0!tU,Q4x!#zk'1Q4yQ4x!tU'of1!tF<@!tF$<!tF%!tx$!#k\L!#hh+!xV,0IKS4zQ2]g00iES4{g00j1S4|!sD%lBS4}!t3$!s%%3O1S4~!tH$!sI$Q!sD%4~!s7223O2S50!s4&1~O2S51O3O3S52O3g00lkS53O2Q!tJ$Q4{Q52Q!s7$!#79%O3O3!#7='!$&|$!s+&!$&n$f2!$'4%4O2O4f!sD'!s:%3O2f4!sP'O4O4!#7|Ag04@7S54!#<&O!#mP86O6!#<BBg00oZS55!$+5&WO2S56!$8I'!$14X!sq%RO2S57Q2|Q!sw+!#=xC55Q57!tL+!#phD!vEh7!vEC56Q55Q3<!v5a3<Q2|Q2~!v&+!t\98O6!upG!$5m\!u>+!tP;9O6!tN/!#BsD!sx+S58O8!#tXI@i2g4__x!#F1$gi2h4__x!#U=$h!s+$!#i|$Gi2i4__p!sN%ii2j4__p!sN%j!#3R:!#5V$f4!#5$$f0f3!#6r,2f3!#5B&f0f2!#5@%!sX%!#@-$1f4!s>%!sX'Q1YO2f!#`7'!#8,$3O2!$pc&3f4O2!#vL1!$471!s+$g!s+$h!#vd-!s+$!$`S$jf0Q1Ip+01!$g8$S59!t]&9Q1YO!tF&!sF$O!$uA%!#7A:HO2O1fD!#8a%5:O2f9Q5:!sb$f7f8f:flO!#CG$:i2k!$H#$8!s6$k!#Cc,!#wj'l!sH%7!s6$l!sN%i2m2z!$I%$m!s+$]i2n2z!#GI$n!s+$[i2o4cstr!s4$oO4!#L>&ZO2Q2zfx!#GCG4`Q4af0p+01@fg!#EZWgQ4jO1fxO2e!vO'fO2g04@[!s3$cQ4e!#Zb$qf8f<Q4ZO3g04A=!s4+!so,hQ1p!$aL$!#B'$4B<f}fzfyQ3pQ1pf2O2S5;f\!#O$%!sY+!s>$<O1S5=!zd$If0fz!#D:&Q4vQ!sC%>!#?A%5=O2S5?!$>L\Q!$={D58!~F+5!}mJ!|r'I!$<v&I!$<n$S5@!$<l6p+01B!uz,:!zN%Af8!#MaN!s+$o!$/d-!v<$!yZ$Q5=Q5>Q!vGI!#3,+!#>&'!#>h$50!#>q0!$cT&Q!#>h$!#>M1!#>K2!#>E%1Q39!#=vC!$H{-!$,RZ|!#<R&!%5?%2S5B!$,b`3[!#;IABQ2|Q!#Sy'!#Pl1!#8AJ!#7}%!#7R+nQ5@!#7O%If3!$t,1Y!#7N$Kf3!$P@%!#6_E!#T`'!z6$O2!z=%5Af7f8fiO6!z2S!#3G&!z9%5;O2fyO2eO6!#_j,4Q3Ng04D0S5Cg04DmS5D!#\9&~O!#Z@&{O2!~~&!%;?$3QO3i2p1w!v3$p!#`d/4Q3NQ5CQ!sn+p+01@!sq+|!sq+4!sq+!sl%!#][+!#6'$~Q12f}f|f{!#`k,!t+8B!t++~!t++6!t++Q!$'T'p+01C!vt%1!v|$A!t8&O3Q1GQ3a!sb&7O2S5EQ!#}?&!u7&S5Ff7O!#}D6Q3uQ3vQ3?!t[%1!s],AO2S5GQ3LfFQ!#}4$BQ5EO3S5HO2O3!u3'!#mf%fz!$'^1V!u$$!$'a&!s|+BO2S5IQ5GQ5F!sJ,!$'q5Wp+01D!$'t/!sT$O2S5JQ!si$!sJ,!$'}2!$&T&!v4'9O2S5KQ3tQ5If9!v#EDO1Q5JQ3LfH!ur&DQ5KO3!uo'D!uo,O4O3S5LQ5L!$+x%5L!$+x,U!$+x%F5Q!ul4fGfCf?f2f:fTf9O=Q3qf?fC!#ZB&[Q5F!$><%!yT-g04GcS5MfWO1Q5I!uV&0O2S5NO3!#ca%!%Ci%x!vX0DO2S5OQ!v[$fXp+01Ef!#[_&!vV&2!vV31O2S5P!vV$Jf1!vVEEO1Q5OQ3LfI!vV&EQ5P!vV,E!vV1!#3a&i2q2bs!~X$qQ3Y!#]?,[Q5G!#RB$>Q3qfAfE!yh$!|]0MfY!tE%!ux$4X!uq5FO2S5Q!s6,EO2S5RQ5OfZp+01Gf4!u~14!u~,!ut&R!utGGO1Q5QQ3LfK!ut&G!ut0G!ut9!un%!yG$2f0Q5Gf8!#AG$@fDQ5G!ue5X!z\%!x_-4!x_-!uO$Q5JfY!uq$!#u^$!uR,3!uR4O!uRGFO1Q5RQ3LfJ!uR&F!uR0F!uR?f0!$tu&q!s=%S5S!#5]0FO2Q5S!u\+f0!y]$pQ1pQ3qfBfFQ5JO3S5TO2S5U!xU&!vQ$?f3Q5M!$6I+!st$!$ax$1g04HY!s>56O1i2r1R!tk$!#GI$rO!$7:3!|B$!sW$p!#4x+!$7@5!|:'8O2S5V!vp$G!#qZ$!vpAC!}w&LfG!vp&CQ5V!vp,C!vp3!$8@%Q!$8;;!$=f%LfIf!$PV%!$8I/!$82Ip+01I!$856!wV,0f!#8v,GO2S5WO3S5XO2S5Y!#9r/HO2S5ZQ5XO!$89@!v80J!#9}-IO2S5[Q3Lf2!vE&1Q5Y!vE,JO!$86&!$8-A!$7o+!u+%!s[%!s%8!$6i~!$6i/!$6R+!{k%3!$6RCQ3~!z1,;O2S5\!}{&;!w%91O!%>r'0f2!~2E\!~20O3!$7S$5]O2S5^!#ML%!$7V$N!#4'%AO2!s3$!y{/K!ys%!u-+4!yV2GQ5OO3S5_O2S5`!#6a$Q5_!y<A3!#6lD`!#6l/!y/<O2Q!uC2n!vt,:O2S5a!#;;%!s3$b!td6S5c!$:K;aQ5U!w\%Q5T!uJA!wXFU!wX2!#Hz&42Q5]O!$<2&YQ!$;0&p!#>'&dQ1K!s3$!$;6-!$0=05cO3S5e!t[&1!#=cDaO!#=c-O3S5f!t^'5e!s+$f!$;M$5gO2S5hO2Q!tV+E!$;P0!tv+i!#Yt%D!$;V-!$;?1!wc'<O2S5j!#=&%<!vz:S5k!yIMj!yI2S5l!uH+k!s+$l!$<K+5iQ59Q!$<?$!$<$1!tp'>O2S5m!tp$Wf>!tp<n!tp&5!tp0IO1Q5ZQ3LfM!tp&IQ5m!tp,I!tp%oO2O2S5pQ!#7G5f?O2S5q!tO$Zf?!tO<rQ1!#6}<!#6p$N!tR&JQ5q!#6p1S5sQ4!x+$tO2S5u!$=i+5n!s+$o!$=i&5vQ!$=i'5rQ5sO2S5wO2S5x!s[&5p!$=i%5wQ5u!$=i2!uM'@O2S5y!uM$[f@!|dA7!uG0K!#9F-JO2S5zQ3LfO!uT&KQ5y!uT,K!uT%{!$>v1!tT'AO2S5|!tT$z!#5P$!v{8}!tW&8!tW0L!tW/KO2Q3LfP!tT&LQ5|!tT,L!tT%~!vS$}!s+$~Q!$?i%!t'+9!t'0M!t'/LO2S60Q3LfQ!t-&M!u7&B!#3I%!t5$MO2!$@S1!u^'CO2S61Q3tQ60fC!u^;62!y[,:!t\0N!t\/M!ua%R!tY&NQ61!tR,N!ua$63Q!$AF+!s3$!$AF&pB!$?#FQ5vQ4!yw%tQ5xQ!{E%5{Q!$@o&!v^$Q!$@o'5}Q5~!vm%~Q!$@X-62Q63!$@X&!s3$!$@XR!s-$^!s+$_fk!s>&!$@F&y!$@F:!#;e,AfEQ5IO3S64O2S65!#:%$Q64!{[A!#7dD65!#7d1!uw%hO2eQ3~Q5cO1S66Q4SQ5aQ5b!$AV'!#DE&EO1fIO2f;!$Ak&!t7,O2f<O6Q1xQ4T!#WH%Dp!#WZ'!tA&!$An666O3Q5gO2!#F_&!%<d$!%CA$cf_g04J:!sk$Q5GfFfBQ5Hf`f9O7O=i2s2H!#Zg$!$BK$p!$bg'!$b<5212Fi2t4Hle!#jD$ti2u3Hc!#ju$u!#Kq$i2v3Hf!st%v!s+$AfEf0fD!$By'!$cqFC!sL7!$cl-!s+$D!t|?!sL+E!sLCf0O1!sD-2!s/$!s'$!sF/1!sF8212?!u\%!s+$Ff0O!$:I$!$;k/`!$;k'_O2S67O2Q1c!sG$!#]9-fbfaQ12f`f_f^!#],+bQ3{O!$H=%!zz3S68fa!#LT&fZ!#\116fb!$`i'BQ3AQ67!s:&!#[v57fc!#[s&3D!sV%!s:&!#[c968fc!#Mw-S69Q69!#Zc%69!#Zc,5!#Zc%Ka!tV2f1O7!#PG4fc!$`[$b!#PA:68fb!#OAR!w5%!#O8Xfh!#O5D3RO3S6:O2S6;Q3tQ3]Q6:O!#NsI!$hq%!#Nc06!$/?$3fiO!#N`SffO3S6<O!#N`~!#N`RfeO3S6=O2S6>!#NcE68O1S6?!#N<$6=!#M]$6@O!$^2268!#Je/6>!#IS'!sS-YQ43Q2xQ1Kfc!#IC<68O3S6A!#8]&fdO3S6B!#FK&6A!s+$B!#Hm$6CO2S6DO2!s}&d!$]<1cO2S6EQ1Ifc!#Hd<!t?%FQ6<!t3+F!s+$<!#GX+!sk%d!sk%!#G_6!sk%G!u+&5fhO3S6HO2O2S6I!sO,7!sO&JQ!#F5+fiO3S6K!#E_$6LO2S6M!#E_+6G!s+$H!#E_&6NQ!#E_'6JQ6KO2S6OO2S6P!s[&6I!#E_%6OQ6M!#E_168!#E5+fjO3S6Q!#DR0!tn%R!sJ&8fkO3S6S!t<$R!s+$S!#CH&!sK+9fl!#B^0!sj%T!uZ,:fmO3S6U!#AT-U!#ATT6NQ4!ul%LQ6PQ!vd%6Q!#AT'!tj$Q!#AT'6RQ6S!ty%S!#AT0TQ6U!#AT'TQ6U!#AT_K!#AT1Y!$Zt={O1O3Q!{6&6DO2eQ6?Q!$Zo%!#9X'!$Zo,dO1Q3H!$Zh'!#@#$fcfbfaO3fd!#?s7?O3Q6C!#?s:?f@!$ZN&!~`%?!~`,1f0O1pB212A!#<E$i2w4Hacc!s4$wi2x3Hs!%O+$x!s+$0i2y2_!$|/$yi2z3Hc!#=G$z!#?IBi2{3Hb!s3%{!#>\6!sS'2!sS$|2H!$1O$|i2}5Hmin!#@g$}i2~1W!s1$~i304HbufpB0130!sz'1!tO;314Hcnt!sT$1!sT+1!sT;23Ha2!sS$2!t}?!sS%33Ha1!sS$3!sSE43Ha!s3$34!sSE53Hfd!sS$5!sSE64Hsvc!sT$6!uXE75cou!v/&7i383!vj'8i392!tD&9i3:2mo!s2$:i3;2ms!s2$;o").
Qed.
End PerNode2.

Section PerNode3.
Variable segs : list Segment.


Lemma iovs_ok_of_at : forall ms iovs bufs,
  ms_rom ms = seg_rom segs ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                         bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs ->
  Z.of_nat (length (concat bufs)) < 2^63 ->
  Forall2 (iov_ok (ms_read_byte ms)) iovs bufs /\
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs.
Proof.
  intros ms iovs bufs Hrom H. induction H as [|iov bs iovs bufs (Hl & Htop & Hb) _ IH]; intros Hlen; [split; constructor|].
  cbn [concat] in Hlen. rewrite length_app in Hlen.
  destruct IH as [IH1 IH2]; [lia|]. split; constructor.
  - split; [exact Hl|]. split; [lia|]. eapply bytes_at_in; eassumption.
  - exact IH1.
  - split; [exact Hl|]. split; [lia| unfold TASK_SIZE; exact Htop].
  - exact IH2.
Qed.

Lemma minv_reader : forall mo, minv mo -> m_channel_reader mo = true.
Proof. intros mo H. unfold minv in H. tauto. Qed.

Lemma writev_facts : forall ms mo fd bufs,
  at_node segs (NWritev fd bufs) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NWritev fd bufs).
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#+B=p%1p%2p%3p%4p%5p%6p%7p%8p'2g01mBg01nIS10g003]S11g0000S12Q12g0010S13g001SS14g0021S15Q!s%$g002VS16O1O1S17O1S18!s2%9O1S1:O1g01o?p,4segsg04MJS1;f1f0O2f3O3g007ZS1<g0085S1=g003;S1>Q13Q14Q!t5'Q18O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Dg02MTS1Ef4!t@$NKS1FQ1Cg008lS1GQ1Bg00;KS1H!u'%;iS1IQ1?O1!t|%JO2S1KO2S1LO3Q1<g03o^S1MQ1=Q11f2Q1HQ!u\$3!s805Q!uq'NO3O2Q1<!sE$Cg02UhS1Of4g02WCS1P!uD$I!sX/QO1S1R!sm'QO1!u0$:FS1SO3S1TO2Q!u/$f2O2!tb$!t%%Q1Of4Q1PQ!sb,5!t$$!s}&UO1O1Q!sj%V!sj'g009RS1Wg00:2S1XQ1:f1O2S1YO1S1Z!t/+<g00?FS1[g00?`S1\g00@?S1]O1Q1YO2Q1[Q1YQ1\!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%G]!#K2$^O1S1_!#MZ$!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$ES1`O2O2!#an$<NS1aQ1WQ1XQ19g00A;S1bQ19f1O2O2O1g00AVS1c!#dV,Q1>Q19O1pB1000S1dg02YcS1e!#fF$2ZaS1f!#gc%!#eS$<Q1ag00<jS1gg00=GS1hQ1B!#dD2I!#e$%S1i!#d:%jO2O2g00@^S1k!sJ$?O1S1lQ1Z!u:%H!#h<,!s%~!s%:A!vr,mO1!s$mS1nO2g02F1S1o!#l=$0PS1p!wC$CO2S1qO1S1rQ1r!x5$2\@S1s!#kv'2]]S1tf5O1Q!w-+5Q!vk+5ZS1uf0O1O4g007<S1vQ1qQ1:!s+'!#j-'08O!tA%f!x5$G!sr$!yB&f0O2O1S1wO2O3S1x!xT%Q1g!tB%g00>1!sc,O2S1yQ1wO2S1zQ1nO2S1{Q!u&+Q1tf7O1Q1yf0O4O2O2i202bspB0120i213iov!s3$1f0f2O5O2i224iov!sI%2O!s$2g01kgS1|f4O1!uD$Dg022:S1}f5O1g010AS1~Q1CO1S20O3g0231S21!t^&f7f6Q1;f5f4O2O4!{P%!s+%f0!sv%Q1Ef6O1Q!#n:%Q!#n5'5!#n535Q!#n$1Q1Of7Q!#mD,5!#mD37Q!#lw+!w:':f4O2S22O1S23!#lm+Q1[!#IV&Q2!{|$[Q22Q!~E+Q!~@-Q!~;%!w%$O1Q!~6/dQ1e!wK%!}s5!xE+!ti&!ya$Q1kQ1lQ!tY$2!xB$Q1oQ!zT'!xK18!zJ/8!sg&S24Q!zH'Q!zC6!yj%!y=2:!y=0!y7%!y0+5O5!s:&!y$4!wj06!wj46!wj78!wj/6!wj48!wj85O2S25O1S26!wj:5!wj&5!wj@5!wj;8!wj=24!w['6!w[F9!w[/9!xD+!wXS;!wX?6!wX;Q1|!u@%!|[%}!t\$20O3Q!}<,;f:Q1;f9f8!}<7!x;'8!x;48!x;7;!x;/9!x;4;!x;88O2S27O1S28!x;:7!x;&7!x;@8!x;;;!}#F;!}#28!xJF<!xJ/<!}#+9!xMU>!xM?9!xM=!vz-<!wA/:!wA4<!wA89O2S2:O1S2;!wA::!wA&:!wA@9!wA;<!|V>9!w2';!w2F=!w2/=!|V\?!w/?:!w/9Q1|!u>%!|T'=!|T5?f>Q1;f=f<!#:j9!wK$>!wj/<!wj4?!wj8<O2S2<O1S2=!wj:<!wj&<!wj@<!wj;?!|,F?!|,2=!wyF@!wy/@!|,+>!w|UB!w|?=!w|;!vx-@!vx8=O2S2?O1S2@!vx:?!vx&?!vx@=!vx;@!{d>>!vi'@!viFA!vi/A!{d\C!vf?>!vf7Q1|!u<%!{b'A!{b5CfBQ1;fAf@!{b?B!wI8?O2O1!wC9!sG%@O2S2A!wM&A!wM@@!wM;C!{GFC!{G11WQ2A!th$!waCD!wa/D!{L+B!wdUF!wd?A!wd9!vS9AO2S2C!vS&C!vS@A!vS;D!zz>B!vD-C!vDHE!vD/E!{#\G!vA?B!vA5Q1|!u?%!z}'E!z}5GfFQ1;fEfD!z}7!v|6CO2S2D!v|&D!v|@D!v|;G!zQFG!zQ4!tN%D!|B&!w:CH!w:/H!zX+E!w=UJ!w=?E!w=7!v'7E!v';H!z%>E!ut3E!utJI!ut/I!z0\K!uq?F!uq3Q1|!uD%!z-'I!z-5KfJQ1;fIfH!z-7!vT4G!vT;K!yYFK!yY:H!vcJL!vc/L!yY+F!vfUN!vf?I!vf5!u_-L!y5>F!uP3I!uPJM!uP/M!y5\O!uM?J!uM1Q1|!uB%!y3'M!y35OfNQ1;fMfL!#<:9!v0$N!xiFO!xi:L!v?JP!v?/P!xi+G!vBUR!vB?M!vB3!xI+G!u03M!u0JQ!u0/Q!xI\S!u,?N!u,/Q1|!vM%!xG'Q!xG5SfRQ1;fQfP!~T:!x%-R!x%:O!uwJT!uw/T!uw\V!uw?Q!uw1!tY;U!tY/U!tY\W!tY?R!tY,Q1|!ut%!wP'U!wP5WfVQ1;fUfT!wP7!u95W!u9/W!u9\Y!u9?TO5!{b&!sY/X!tH/X!tH-1!tHPZ!tH=1fUO5Q1|!t9%!vS'Y!vS5[fZQ1;fYfX!vS7!t<4!u''Z!u'-3!u'P]!u'=4fX!u'%[!u'/\!u'&g04Ngf^f7f[f?f2g00]?S2H!t2$!#CP2[O2S2IO2S2JQ1[Q2IQ1`O2S2K!#47+!#^4$Q1WQ2IO1S2LO2S2MQ1aQ2L!sD$mO1S2NO2S2OO2S2Pg00]fS2QQ2JQ2KQ2MQ2Og00^OS2Rg00BoS2SQ11!t[$W!#qj$_4S2T!ti,!tA%g00[<S2U!sR$!#_b%2S2VQ2IQ2LQ!s?%!t]%WO<Q2RQ!s~1Q2T!sQ'WQ1`Q2N!sZ'!t{$XO<O6fGO4Q!u%$_VS2Y!#?^/\O2O2S2!x=$ag00BQS2!t%$2ZO1O2Q!sU&:f]O2S2\!sM$Q!sH&\O1O2g013IS2]Q1N!#t$&!s%/6!#qA,2^O1S2_O2g00:RS2`!so$!tv$a!s}&2_O2Q!s?$g00:nS2bQ1N!s<$S2cO2!zJ%S2d!s/%!tZ'!si$eg0141S2fg014MS2g!s`%f1O3pB0000i232Ha!yt$3Q2eQ2f!tC'!t$+pB1123f1Q2Ug0151g015W!t1'O2Q2aeO1S2hQ2dQ11g00T4S2ig00`;S2jO1Q12Q2j!xD$n5S2kQ11f!x>$lg00aES2mQ11!sE%SS2ng00bGS2o!s;'c2S2pg00cQS2qQ2qg00d1S2rg00acS2sQ!sQ&Q2pQ!sG$Q!sB$dQS2t!t^%o7S2u!y6$6O2S2vg00e_S2wg00e<S2x!y}'!#w9FI!s%H2^!#v{<!s$=S2yO2O4g00fFS2zO7S2{Q1~Q2qO1Q!u_9Q!uZ$Q2vg016\S2|g017CS2}!s<$!uP%!xw$~Q14!te%3O4Q2zO7O8g00ff!s|,rO2S30g00gHf0f2!x]$0MoS31g00Z\S32O2Q1=Q!s6$h:f0f2O2Q32O3dg00hf!tA$[f!t0$S33i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!zI$7!u/$af0Q2yO2S34Q2`f1!zR37f0!#JP2bO2O2O1fJO2i287__arith!t0$8i296__sat4!s6$9i2:!s6%3!s6$:!s<';5cstr0!s5$;i2<4cstr!s4$<i2=5Hcnt!sC%=O6Q1<!#7}'g04PTS35g02dRS36f!xs$f7f[O5!#8J;2`Q1w!uO$Q1aQ1zg00>NS37!u>$!#8J/S38!sr%!#7G%!sw'35Q36f_!t:$8f\!t:/38!s8&!#:k+`f_Q1;f^f]O2O4f0!sn3a!sn$:f^!sn2;f_O5g04R1!#:bHe!#:b<<f`f7O6Q1=Q2S!x+$qf<O2!#6Q%`O2O3g04RTfcfbf7fYO4!t/$=Q1>g01KcS39O1g01MSS3:g01j4S3;fcO1!#h'%bO2S3!sw$FQ39g01L[S3=Q3<!#_T&!{%%4T3S3>!s=$g00Z<S3?!#r2->Q39O1Q3:Q3;fd!t'+cO2S3@!t''Q3=Q3@!s~/Q3>!s8$Q3?!#?'/ffeQ1;fdfc!w>'!t23f!t2+eO2S3A!t20A!t23!sP%fO2!t9&g02<0S3B!t>'iQ1K!s<$eV!|%&gO2!zc$28fS3Cg029^S3DO1g02:\S3Eg02;5S3FQ!sk,l!sk$S3Gfkf!#?E$TmS3Hg02jGS3Ig02k@S3JQ3GQ1]O2S3KO1Q!s6&!$IG%2S3L!s9'^O2S3MQ!su&6O2g02>3S3Np-0Q!tO$>mS3OQ!tR0m!tR&Pflf1O3Q3HQ3I!sx$P!tC$!t@&P!t@/Q!s9'!t@$RQ!sc&6f0Q3H!vY&kO2S3SQ1OfmQ1jO2S3T!#ew0qfF!#K:$S3U!sh+S3VQ3Vg02@VS3W!u-$VO2O9i2>5lemm!#<8$>g04V2!u_&!#?a%1J!#8&%MQS3X!#g?%lQ1TO2S3YQ1CQ3E!uS%f0O1Q3QQ!u/-!t4$i2?1b!t-$?Q!sh/!u3$Z!sh/!uL&TO2O1S3[f0!sr4!sm6VO2S3\!sm-[Q3Tf0!s^?!vg$!tM$]!u75T!tT&VO2!sjC!#OM+iO2S3^O1S3_O2S3`!uL03SO1S3a!te@2SQ3^!s+$!s\%aQ!xF3:!u$%bO1S3!~+$d!sr-HQ3S!sX/f0!xp%e!sJ+O2i2@1n!t@$@!u;&!uu-f0Q3TQ!sz8!s;-!u$'g02nY!{d+oG!sS$]Q3ZQ3`!|6,4!us$]O1g03kQ!sG$XQ11fjQ11Q2`f0Q!#D@$1HQ1@O1S3fO2S3gO2i2A1z!t8$AQ2H!#6o/EO2S3hQ3^!#3[$11Q1WQ3hO1S3iQ3_O3S3j!#H#,=Q2S!#J%$!sS$O1Q2SQ2Sg04WZ!sf+f1!sI$!vR$!s|$2Sf1!#3?%X7!$}6$O3i2B1y!tc$Bi2C1x!s1$CS3kQ3hQ3i!|=&3iO2Q3^Q3_!s7'_O2O<f8O4S3lQ3jQ!#LF33bO2S3mQ1[Q3b!#L<$3n!#L<3!xb%oQ1aQ3c!#J/$3pO2S3qQ2QQ3mQ3nQ3oQ3p!#Ju8!#Kp1Q2VQ3b!sp$!tt%!t+$r!#K[:!sQ%3r!#K[&!#KP$VO4S3sQ3qQ!#KN1kO2O2S3tO1S3u!#K&+!s7%vO2S3w!#KR+lO2S3xO1S3y!sQ-!s7$zO2S3{!sQ'qfIO2S3|O1S3}!sQ-!s7$~O2S40Q!#L%$!y_$41Q!#KP'3f!#KP&Q3g!#K@'4!s/+!#Ja&!#K-$3f!#K-+!xT$3S44!#K'/!sk,!#K'$S45Q2hQ42!{@$iQ!#J]-Q2lQ!#JI%Q2n!#Il84@7!#GL8!#GcB0oZS46Q!#J&+!#Q%$47!#GS%!shCQ46Q2~!#H$&7S48!#I/JQ2|Q!#H}%~Q14!}x$!#Hr'S49O8Q30Q3!#Ez$!#F8$5!#GX$!vq$!#GP$!$3q&0!$3q30!$3q%S4:!#Gj$!w927f0fsfjO2S4;!#GM$!#G,$!#G90D5cstr1!s5$D!#G?$!#G7$!#G-$i2E5Hleq!#G=$E!#XR%3]O2g01>2S4<fjQ!}l%!{N%3uQ3wQ3yQ3{Q3}Q!z/+1HQ1AO1S4=O2S4>!z7,4=!z7+!#5B$!sH%?!zB,@!s/'A!zB04=!zB5B!zB0!sk,!zB'C!zB$@!#PK$IKS4DQ2jg00iES4Eg00j1S4F!sD%jZ!s-%kC!s-&d!yQ&g00lBS4G!we$!#@$'4HO3Q!s;&]O2S4IO3S4Jg00lkS4KO2S4LQ!t=$Q4L!{g'O3O3!{kMQ!z9,g0168S4M!{yV!{n$2[O2S4NQ2wQ2v!zP+O!{8QB!#Q#+7S4P!{5G4!#Jv$a!#P\$2!zv%4?!#Jg$!zx,Q!zp=!zg;!z^%O2O6O2O6Q3hf8O6Q3\fYO6Q3Yf]O6Q3Mg031d!#G&0O6Q3Lg033C!s>5Kg034b!s>3O2i2F1o!uL$FQ3CQ3DO1Q3EQ3Ff2!#Gv$!#>+%!#B]$!$Pt$iQ1Sg02hd!s4%O2dO3S4QO!$+k&3iO2S4R!sh&6!v/$!t-$XQ11Q3i!yp$=!#B7'g04XZS4Sf0!~V$O2Q3U!{t$12A!sZ;f0!sM12UQ1CQ4RO2Q4SQ3i!sp$g04Y:!s3%!~7B41Q43Q44Q!#8%&p-0!t@$1!{O'EQ!|\$!{~'^O2S4T!s:'HQ!|2%UO3Q4KO2!{{,S4V!#\H,mWS4W!sX$!s+$!#\T$2O2f2g00`gS4X!zo$O4f1Q!s2+S4Y!|\DO!#7o+!sH:!|n8g019ES4Z!sB7f4O6!|SB!#]E$7O2S4[!}6$!}G%NO2S4\!}A+]O7S4^!toC!#:YE4[!sz+_!su+!#3?94OQ49O7O8O8!~'Ci2G4__x!#Fk$Gi2H4__p!#[$$H!xu,!~G%0O2S4`Q1<f3Q1af2!uc&aO2S4b!#:k%2f3O3S4c!~},3O2S4dQ2`f3!{H&!#kf-!#34-!s+$G!s+$H!#s}%!#iV+!#Ax$rO2O1S4eO2Q4e!#Om+NO2O1f4f7f8O6S4f!#3{Y3O6!#;_%!|Z%<!|M$!|JA>Q4AQ4BQ!#:1&!|J-!{c+Q!{'h!y\D!y//P!xkG!xc%!x[34`Q4bQ!x1%!x#'!#8%1!x#>Q!wD\2!#\_$1Cg04Y]S4gQ4RO1Q4RO3S4heQ4h!#O2&UQ1CQ1=g00E[S4ig00FVS4jg036AS4k!$ZP$Ofn!#T#$4l!#LO$0GRS4mfGO!#?T$!#R?&dQ36fmO1Q1dQ1=Q4iQ4jf0Q4l!#Vj2GO2S4nO1S4oO2S4pO3Q!su0Fg017fS4q!$^7$Cf!#BC&TO2S4rO!$]b$!t0&Q36fnO1f0Q!so5?g02c0!#YT+4rQ1ufFO1fNfBO6g004;!u''!sB+O3g04Z_fGfk!t&&!{1'lO2S4sf0f;g03I_S4t!#NT14nO2S4uQ1[Q4n!#NT$4v!#NT3!ul%wQ1aQ4o!~Y&xO2Q2QQ4uQ4vQ4wQ4x!#NQK4n!sm$U!z0$!t%$y!#NQ:!sQ%4y!#NQ/!#S4+4n!~{&kO2S4z!#S4'4oQ1WQ4zO1S4{O3S4|!#S4?3k!t7,4zQ4{!tk'{O2O<f:O4S4}Q4|!#R45xO2S4~Q1[Q3x!v^%50!#R44zO2S51Q1aQ3z!v^%52O2S53!va$~Q50Q51Q52!#R4Lx!sp$!#R4$!t+$4!#R4;!sQ$54!#R40XO4S55Q53!#R42mO2S56O2S57O1S58Q!#Q9'57O1O2S59!#R4+nO2S5:O1S5;!sN-:!sN%<!#R1+KO2S5=O1S5>!sN-=!sN%?Q!#?W>_O2Q4J!#?F&4V!#H<,!#6YE!#H+U47Q2w!#<b+Q4]O7!#6}N!tA\!#I<'!#I9DwQ!#?N'!#>&$!#8;F!w,&!zY0f1O2Q1af!#@L$!#sH$11f1f2O3S5@!sS22O2Q4a!#8[3!#8U'!#rP+:fqO2O1S5A!#6C+M!s8%Bf4f5O4!#8x,!#8f<4Q!}-%!zh%58Q59Q5;Q5<Q5>Q!yO+!yR4g01DX!s-%EA!sH$lO2Q4TO3Q!#F%5!yf,!#Ey33O2f2Q!#Et7!z9C!#DpF!%Zx%2S5C!#Cn/!#Db^g010cS5D!yA%g011FS5EQ!#PE'1lO2S5FQ4[O3O3!#F<+1!~&$G!tP4!u=?!t4'Q!t/%5FQ5C!s|'!sq+!z]Ki2I4__x!#;N$I!xI,5@!zA$gf1!$9+$f3O2S5HO!$8z&!sB$2Q!s8+!#@2?If0Q5AQ5B!$2$+t!$2$%f5fQO5!zUG!tB%Q4s!$:e%4o!#N{$7O2e!zoE!#^wSQ!$#N-{!vkCS5!vZ$34!~5&y!#TE0S5J!#}-4q!#}-%YO2!uvK3vQ1cO2eO9i2J3Hin!sA$JQ3Tg0376Q3TO1O6Q4kQ3PO1g04\LS5K!#s=0O6Q4gQ3UO1S5Lf0!#D2$!#AY$4kf3!#CP$mQ4QO2Q5L!#Aa$!#@}&]l!#A}&Gfkf<O4!#4h$g04_PS5M!$Q=$!u\&f3O2!~G$!#Cz'o!#Cz'1>Q1:O1S5Ng04`IS5Of0fI!#x+$1:Q56O2!#Cj+4aE!sd&fHflf=O4!uW$!#ud'o!uM%1Q!u`,!s9&!uQ$5NQ5OQ4kf5O1fH!t2'f4!#|B%blQ4k!$xd$Ofp!um%4g!#VY&~!u:&12Q!$}a$2SO2S5PO1f6Q1:Q2UQ1:f0!#7i%:f7f0!sT&9!s8&9!s8%=!|c$M!$H9$!v@'1O2S5Q!#bx&!tw+<O1fO!tw+2O2!#{|/wfvQ1;fuftO2O4i2K2Hg!y|$Ki2L6Htotal!s6$Li2M3Ebs!s3$Mf!#Ww$:f8Q2iQ19O1S5R!th/M!th-Q5RO2S5SO1S5T!tl2;O1fN!wq,R!vf%3A\!to'vfuQ1;ftfsO2Q1Kg03C<S5Uf5g026:S5V!v{&2[O2S5W!t]$!%%]$:!#:J$X!s9$qO1S5YQ5YQ2ig0278S5ZO!~#$5PO1S5[O6S5\O2fu!sG%80S5]O1fo!#\G1=fv!#\G&!#Zj$uO2S5^Q1OfwQ!#\5,!#;x'P!#{%%5_!sb&6O2Q!#}#&Q3OQ3Ff>fw!#|h&!s{%vO2Q1OfxQ1j!sx5Q!sx%!s\&6!$$x$!tt&f1g02?^S5`Q3DQ5Uf7Q!uL$w!u`$]O1O4O3S5aQ5aQ!#|L$5aO2O9!|+$>f;f0!~G$d1Q!uJ'!tP$!u3'Q5^fPf?f>f9!#]s%5TQ!#H^$11f0Q2[!#]k/!#cg%5bQ5MfPO1f2O6O<O2!vj%!}'-w!|p$!vy&!uD-0Q!u?+6!u?%v!u?/O2e!~5'2DVS5cQ10Q12!sF$!tn$:Q5RQ1:Q3E!$,K&0f2fyO3S5dQ1M!s;':f0Q5RO3S5e!s9&5cf3g02FKS5fQ5WO1S5g!{E&!t,%f1!tW+3S5hO2S5iO2Q1o!#w]$!sm$!#K+-f0O2S5jQ1[f0Q5QO2O2S5k!t<,4Q5fQ3eO1S5lO3S5m!t:/2g04ebS5n!|[$]g04f>S5o!yC&y!{N%pg04:LS5qQ19f0f!tf$r!vD%O2i2N1k!vJ$NO!$Wj-!u^&H]S5sQ5Uf9!w+$!#3J$<Q5dQ!uQ%t!$3%+Q3XQ5cQ5sQ5\O1S5uQ5c!v~&!vr1Q5R!vs&vQ!v:7!v'+S!v'%w!s;$!un1Q!ui'Q5pQ!uP&!s{&x!{0%y!th+!uO5!yd$!u2%i2O1r!sM$OS5z!u:'\Q5zg00JIS5{!y7,1fxO3S5|!uC&5v!sy,2Q5\O3S5}!tt/0!xx/~!tR%!ua-!uO%!ta&Q5VQ3eQ5XQ!#4;&Q5ZO1Q5[O6S60!yy3!uu,!x['x!x[$61Q!uw&62!uw3S63!t?0\O3S64!u~$!#?'$!tc$}!s+$|Q5~O2S65O2S66!x20!um%64!xp$!uI>4Q!u,$!wO3S67!t>+6!yc'67!s^/!th%8!w?,3fzO3S69!xq1!v{,6:O2O2!$7@%0f4f{!#>N%0f|!~X$!wv47!t3$!sv/5!sv/;!tx%<!uS<8Q!wZ36!wZ6}O2S6=O1S6>!w]&!v&/S6?!zT/8!un&@!un,1f~!t33!ts-AO!#`I'i2P3mo'!t$$P!ue66!ue44!sp/B!x7@7!ub45!ub6|O2S6CO1!u_6O2Q1MQ6<Q6?!yQ$!uX-~!uX$!uA%!$nv$!yu&@!s;&!u@39!u@47!u@/D!vp/:!sR&!t;&p+01A!s'$!sg18!sg/E!xh%Ff0!tE0<!tE4:!s\/G!tE/=!sR4;!sR,!sM,>!tl5E!s'$!sb1<!sb,!ti%H!{N%5cf?!sh%!#4b+c!s_/?!tC71!y{&I!tF0I!s'$O3S6J!sh/@!tI1!z%'Q3rsp!xJ$Q!sT/>!t>-3X!s='!s;'!s6+!tY'!u#$!tZ$K!x_$JQ!#5y$i2R3e!%BZ%RQ5{Q!sF%!tz+H!s'$O3S6L!tL-!t5+!w[-MO2Q2U!t9%O2S6N!st$LQ6MQ2U!st'!sJ%!sl2O2S6OO4O4f?f0O6i2S1H!t_$Sf@f0O!#NK$!$5w$2n210100001012!s/$!$$|%Si2T2_!s^%T!sR'01!sR9f0O1!}7<9!}747!}76~!#8O$P!#8O'Q!}:/!t'<:!t'48!t'5p+01@!t-%R!~?4Q!|<$!t$5<!t$4:!t$9B!t$%S!t$$S6T!t'%!so$!#A`/!w^$UQ1[f1!#>[%!}'0!#Ig&!$:l$O2S6V!#<>8!}S3!tc8C!tc%W!#?D%1Q5RO3!uo%Q!}:%!tj03O2S6XQ1[f3!tj4@!tj04!tj%Y!tjG>!tj9F!tj%Z!tj&4!tj/!#i<2f5O2S6[Q1[f5!$-x$6\O!$a^4f5!te%]!s=$!s5$!#Hr$6^O2S6_Q2QQ6[Q6\Q6]Q6^!#iBJf5!ss+!$Gq$!t7+`!#iI9!sX,6`Q1]Q2[Q5bO<O6f1O4Q6_!$AD2bO2S6a!#bv$p+01GO2S6b!ve&1Q1WQ6aO1S6c!s1$bO1S6dO3S6e!#mKB6aQ6!$>Z&6cO2Q6bQ6d!s7'dO2O<fUO4Q6eQ!$e~8!#3f%S6fO2S6gQ1[Q6f!#m]$6h!wI6Q6fO1S6iO2S6jQ1aQ6i!#me$6kO2S6l!wI$gQ6hQ6jQ6k!#meK6f!sp$!u-%!t+$m!#me:!sQ%6m!#me0sO4Q6l!#mb1!#9%$2S6nO2S6oO!$dw,6oO!$eA$!%I}$!s=&f9!s<&Q5S!s=+5T!$ej,p+01LO2S6p!st0pO!$f7,qfhO2S6q!sH0qO1O!$-[&!#_h2!#fv-!#f^%f1Q2l!#foP!#lg]!#g4$UO2S6r!#lrG6rQ2wQ4N!#lr'!#n=+!$-R83O6!#e\G!#~J'!#lf/0O2!$`>%[O2O2f2!#e43!#5D&=Q5cfJ!#@E4Q!s'$!#4h0H!#>z0Q1Wf>O1f8O!tq%8i2U5cstr!s5%Ui2V!s5$!#c%$V!#c%@i2W3Hk!$@@$W!#<N$i2X2H!#Q~$X!#<ZB!#:T$!sL712C!#=$/n21!sD'2!s/$!s'$!sF&5!#>H4!t@;Q!#MY$64Q5t!s/$9!#Mb08Q!#L0$!#=;;5!#<933!#>@5zO2!#HN9!#M3&!sq$!#Dc4!x:&f6f}O3S6sQ6;!#:^'10f7f~O3S6t!u'1I!#Hp'!u':2!u'%!#?n0!#Dw+!s8$Q!t4,5f|O3Q6B!tH%!tS$!s/$!tE2K!tEBQ5\!tF$S6u!tI6!#P2'8!#@a$!#P5%p+01AQ10!w$/9!#Gf310f1!#>Y$3!tb4G!tb:6uQ!#?R86W!#@}%v!ws5!v?-PQ6E!#GuD!u8%C!tk:!#Vz;!tk11Q!tZ9!#HW&!t6+!#C;%!u{5MO2S6wO2S6x!t<C!u?+!#Cu&!tB'S6y!#Hb%!t:%O2g04g4Q6xQ6yQ5{Q5vQ6w!#j0$Q5RO2!#JB%6MQ6NQ!#I,$O3O4f9!}V-9!}b6!#I+9f6!#IXLO4!#]w&!#[Z9gO3!#Y?%zO!#[C?lO3S6{Q!#ZS4Q66O2eQ5ug02JSQ5W!#De$O3O6Q!#`$$8Q!#`$$S6|g03PM!s7'6f>f5O6!tp31=Q1:!#ry%vO2Q5RO3Q!tm41!#_m+!#sR-!xJ$}O!#_6'6{!yW1!{D,1!#_|'6}!#Er&O!#_v92Q6!~Y$5O2S6~O2e!$_:$L8S70Q1;fwfvO2fxf2!wV$5Q!sJ$!zV%!|2%!#3Q$fHfIO=!s2$K!s+$L!s+$M!u5$:!uo%f<Q4DQ19!$]s$!#DT'5M!%6=$!#nV&!sJ%2!%mu$O!#pG2?O1fRO!#nY&!sR%3f2!sR$!#3W$!s<'4f!t2$:!se0AO1fT!se'!$_?&Y1l!t|$Yf0f?f2!#sZ1@O1fS!sY+?!t645f4!t6+!uE%UO1Q1w!#k;%Yf2f@f!#tW%!sF%T!ue-f@!#vA,!sy'6f5O3S71!s|$!#E},w!x4&0Q4t!#F>11\!sv&5O2S72O1S73O1S74O2!sP0gQ1WQ!sF%!%o8+2S76O2Q2RQ!#~[%aQ11f!|w%C!s4%!$%7$8BQ1a!$bp%!$Eg$B!sK'!t/'!#Fz+74Q76g018`S77Q!#Fo%!s%%W!s%$!t1-!s1,2S!#Ku+0O1!uh&CQ73Q76Q!so%!sr,\!sr+Q1g!$Zf,!s\&g01AJQ72Q75!s|&75O2O<O<O<!#L;2UO2S78!#G4$fyO2S79!#L8-78O1S7:!s1$9O1S7;O3S7<!#L8B78Q7:!tJ':O2Q79Q7;!s7';O2O<fHO4Q7<!#L89fzO2S7=O2S7>Q1[Q7=!#L5$7!#cG&!xu07=O1S7@O2S7AQ1aQ7@!#L5$7BO2S7CQ2QQ7>Q7?Q7AQ7B!#L5K7=!sp$!u'%!t+$D!#L5:!sQ%7D!#L50fO4Q7C!$:q2{O2O2S7E!#Jo-7E!#K9-9fDO2S7F!sH0F!sH/:f}O2S7G!sH0G!#K}0ZO2S7H!sH0H!t41;O2S7I!sH0I!sH$!$,-W!$JW-!#KlD!$1c'47!%,<,!$[6E`!~81f!$eY,O!#Jh/!$,o,f=O2!#Zm$!#J&$!#Iy$!#IpFO4!#3y2!x8$71!#{@$efAf4O6!sJ7fA!sI%!#}L1Df}f0O3S7JQ3HQ6CQ1Of~!#}E7WO2S7KO1S7LO2S7M!sa&!#}K5Ef~!#}K&6=Q1Op+01@!#}G7X!tb%!sX&6f0!#<r?!%VH%!%1?$!#{N%2!#{N&!#sD7g01<XS7NQ5Pf?g04gNS7OfY!#9j$O6!tg%!#=J+P!#=J&fEO3!#A~%!#Bv+7PQ7P!#~Z%7P!#~Z,B!#~Z%hP!v_+!uc$!vB'Q6CfWfCfFfEg04j<f}fQO2f!$w$$!wh-!#_X$7Q!s;$af0Q1c!tM&!$uY,7K!}$&{O2S7!$,0+7L!|?$RO1S7SO3S7T!#5lCKQ7!%?7&7LO2Q7RQ7!#8G&7SO2O<fJO4Q7T!#5l:|O2S7UO2S7VQ1[Q7U!#5l%W!#5l7UO1S7XO2S7YQ1aQ7X!#5l%!~w$[Q2QQ7VQ7WQ7YQ7Z!#5lLU!sp$!u'%!t+$\!#5l;!sQ$7\!#5l0hO4Q7[!#5l2}!#5l$]!#4</]!#5J0~O2S7^!sH0^!#5J0[O2S7_!sH0_!sH$5IQ!$9a5!#If%!~{$iO!$9dK7Q!$9d$Q5MfW!$+z$f3f1O@!yT&!$fA/7J!|r;7F!|k31!|k@Q!|f%>Q7OfX!|a'f~!|^->!|^+D!|^5O!$f~%g02J9S7`Q1C!s%$!#Hp$DQ!#rk$@O1Q1FQ1C!t/%Q1<Q3D!$-K/!$/T,p+01Cf3O3!vg$!u3%!#G[%4S7aO3Q70Q1;!#O%'AO2!sY$Q5sf3O1f2f1O5!#7Z,R!s+$Pi2Z3eff!s3$Z!vP$!$/u/!sz+A!u#%2S7b!t1$!#H~&S7cQ1oQ5c!#Vj+5cQ5sf0O1f4O3S7d!u=4Ef5!u=%DQ5`Q5cf0f3f2O4S7e!vc+Z!#9W/!t{&!s+$QQ1<g01AnS7f!t%4@f0O3f~g02NZS7g!xY$!$=-$!uM1c!wR-}f2O!%P'%1|f!$6v$7h!tL;!#7M$O2i2[2x8!tz$[Q1K!#SJ&DQ1Ef~O!&7F+!x@ABQ1K!v&%AQ7aO3S7iQ70Q!w'&!x&B!w{%S7j!w~>@f~!xw%A!wx,k!wx0!wg6D!td+CQ!wZIS7l!sr$!wX1f~!$7H$}Q!wQ+S7mO1S7n!t~3kQ!w9=S7oO2S7pO2S7qO2fwQ5{Q7jQ7q!v|27i!~l+1<Q3FfI!u:$!$8n$!#<k>JO2S7r!#5m$s!#<qL!#3+%DQ7Of^!#<g-E!#r98D!#;K$t!#3A'J!#3A$S7u!#3D-!u~%S7v!u'AI!zG%S7w!#5-SCQ7Of]!u$/D!#]S0!tn&I!tn'x!tn/Q3FfJ!s[$f!x@$y!$1h%7y!u#AK!#@q43!t|GEQ7Of_!t|/F!v~9E!#dR$!u3&K!#7>4!tw%f5f0O1f!#g$-120!#[B,!#9K+7v!zA$F!$?:&f4!#4Y$!$Y4$!uc-!wK0!sR&5f4f3O4Q!v\2!s]0s!s]56f5f4O4Q!y'/!~/,D!{9$!~2%EQ5sf6O1!sW$5!#}>'!w?4LO2S7z!wB2!t<&8f7f6O4!wNGFQ7Of`!wN/G!yL-!#zO&0fL!w?,!t]&!#}o&!t]%M!xv4!tZ&9f8f7!tZ/!#}{6!tZ%GQ7Ofaf1!tZ,H!y&9G!}&%{!#~%&fM!tl'!vr,H!sO&p+01IQ5sf:O1f9f8!vr$1<Q!#~:&!u5%O!u5;<f;f:!u50Y!u5;JQ7Ofd!$Og$!u5%K!u59J!u5%|!#~L&fP!u5'g02Q@Q3D!$%T1!#|p$7}!tH;KQ7Ofe!&Ip$O6S7~f<p+01L!$%a:K!tO$80!tO&5fQO3O4S81f0O!$<t&!tS$7~!#jj-!s{%!#o=0;Q8!#s8'!s^'>!u306!#Do$!u09LQ7Off!&G6$!$&&$!t;'=p+01M!t;1<!uE9L!#3%,6f!$&8+!xz+M!sL&p+01NQ5sf?O1f>f=!xz%!u&$!$'y08!w7$8!u,<NQ7Ofhf8!u,+3X!y5&!si+9!si%3!si;OQ7Ofi!&Dk$O6Q3D!uq,Ap!#wE$S84!ut/@!ut9P!ut-:fV!ut%S85!uw/Q!sO&S8!zV$RQ5sf1O1fBfA!#?k+0!#D\%!tS%@!sY%!wF0?!tP9O!ye%7!tS&9fU!wI+1<Q84Q85Q70Q!tJ,!vG0;!vG%8!vG;QQ7Ofkf;!w2&!u'&!#rv'Cp+01S!#rv-T!#rv1D!u+9!%N0$89!u+&>fZ!{k%:!#3L-U!sP&S8!s5$V!u33?!{C?UQ7Ofo!#f|$O6O1S8<f1fE!w80P!tx/C!tx9S!tx%=!tx&=fY!v~%!#sm-8:!#DV-!t|'8!}i$Vf0O5!t<$!#ru0!uS$UO3S8>!$Ra/Z!#mz$!#Ip,!uj0>!ww%?!um;TQ7Ofnf>!um,@Q!$S:1Q8!$B+,O2S8AO2S8B!#?Q@[!#AR%8C!ti,8<!#qA$8D!t+/!vd8U!vd%E!vd&?f[!x^%!#?^,!sC+0!sC'GO!#om,S8HO2S8I!#uE-UO2g04kgQ8BQ8IQ7`Q2SQ8Hf>Q!$PW%!$7>+>O2Q1[f>!uE&ZO2S8J!#68,5cQ8@Q5fQ8?O1S8KO3S8L!vS28:O3S8MO2f:Q5{Q8LQ8MQ!$A&$8K!$@i08:O2O4!#v\&!}@$>!#sY4!yv&S8N!xc%8AO!#s_F!{}+!#<#'<Q!wJ1!vv9Q8OO!#sc7e!}&,T!tb&!v}$Q8@!s-&:O5efD!#x:,D!#xrMA!#xr;0!sR,i2\2HspB212\!sR$!s+%!$,v20!$,vG0!$,v-!sx%2!sR'!s~%!#ub-ZQ5{Q7lQ7p!#M[4!#79'!v0$BO3S8P!wL,@O2!x;$!#zl$!$]L,4!}'%!$-#6!$\\,5!|N$!#43-3!#JT0r!wt5!u@$0S8Q!#U|<5O3!#Uy4!#Q8'!#Uz+4f3!#ID,Z!$U&-!sO$O3S8R!#8%+E!v9$!uq'DO2S8S!ut98!ut&AO2S8T!uw>9!#3G%U!uz/!$H=,7{!uz@V!uz=9O3S8W!u}4I!%dS$8Xp!#F_$!v$&2f7!v$1!#8s0!uj'C!x];7!ug&;O2S8Y!ug>8!ug&Z!ug/6!#Ik0!ug>[!#3J/8S!#3=%Y!#3=KEO2S8\!#3=,!tW?!#3<&\!#3<4!w?0!w-%!vr2!s3$!vu3f0!u4-\!u4&T!#7''!#5n-FO2S8]!#;S0f9!w-&D!tP2!xi0;!{e6K!{e+J!to/Jf9!to1S8^!{k&!tY-H!$+#&!tV+<!tV&GO2g01:bS8_!t^=>!t^6N!t^+M!t^/Mf<!t^1Q4qQ1:fQQ1:Q5!$'L$0f1!$#[%FfEO3S8`fD!$$:%:Q8`!tx%!s]$!sM&GfFO!$$}$2Q19p-0f0g019iS8aQ2fn10112Y0002!s%$!#73%]1!t<%]Q1SQ5Rf0O6Q8aQ8_Q8af0O2S8b!#6R$i2^4Hnil!s4$^!u0&T!s+$^!#8h10!$T6C!zw48]!zj-!#3+>!zj']!zj9!|%FGO2S8cO!$0<1:!#7I3!$T_9H!#@p$d!tY,c!tY3Q!ys$!tV46o!tA1<!tA4!$Tx,!#Qo'0Q6n!t/,!sy&!#Um/!uQ,JO2S8e!uQ3=Q5fQ6V!$1#&!t;'!#Qm,!#Q['1Q8e!#Ju+!{O;?!{O6O!{O+N!{O/Nf=!~x7!#Un/!u6,L!u1%!u3/@!u3$Y!u33!$Tq9N!#Ne,4!s~,MO2!#MC-!t$%AQ5fQ7}!t$3!#N=,!#N''5!sq,N!sq'!v==C!v=6S!v=+R!v=/RfA!#=065cfCQ5f!#J++7O!#}b$!$E8'fQ82!#kc%!#LH7!#L6'!v|-R!u1%S8f!u4?2!u46W!#<<%gp!#N]$!u7,VfE!#<?;!$cN/B!ww9R!ww-8!ty,Q!w++!#N<-f!s1+!u4;!v7$8!vG%FQ!t~81!t~3012RQ7`!sw=!wL+!%BC$8h!t-'!vB0V!xP+U!t?/U!wZ-!#Rd&:Q8N!wP%i!t[/Q5VQ!#Wq<SQ7Ofm!#Wq&S8j!#Pt%!ty$Q8j!us&3O1S8k!tn6U!tn+T!tn%Q8j!s4%8f!w0$!#LO%k!$+<,!#lz$[!se$!#lzD!#?U'!#ltQVQ7Ofp!#dL-W!yC9V!#ht/!#@<$!v^,NO2S8l!#jp%!tw/8CQ!#lUR!#VS%!ta-VQ8GO4S8mO!#l>1\!ym'3!#n<%8nQ8lQ3Ff]!uA$f2!s@'fG!|o$0!#j\E8n!#j\-5c!y1$h!#UbA:!y1'o!x^%8iO4S8p!#S5%!v&6!t&-8!v$B;!v$/!#Q%4;!#Q%&4Q!v@/!#SF$1!#TO/!&xR$f:Q!#TE&!t],8p!wb&!u8'!|I6!#\/$O4S8qO3f6Q2U!se,q!#T:%!#Gm$SO4O4fC!#R&A!#P|>!#QJe0!$XB20!$XBO!t@9!$Hn/Q5{Q7nQ7oQ7m!}o2Fp!#}o&!}oA!&aL$2S8r!}rTAQ7Of[!|7/!#879A!}r0G!x3'sO!#sk3S8t!t}AF!t}'u!~6T@Q7OfZ!t}/A!#Ly,R!tn+F!tn'v!~M3G!s[$f1O3S8w!#3s%8w!u#AHO!#weXBQ7Of\!t|/!#=x,6S!t|+H!#5`4!#3x%2!#wVK8t!#3x'!$#Y%!#wP3!w60!sL'Q!vA2!sW0r!sW8!xb-Q8a!#GP'!#xW0!sT'!#xQ$Q!#Fu0!$#X$!sU7!#uWE!$#[%!#uW,!$#[,!$#I'1!$#I&O3!ts%!#F4,!#x`4!tM5!#to;!#v~%!#to,H!#LP54!#vl,4q!t64!s6'!s-$p-0f0Q8aQ2fi2_1m!#OP$F00023012C12_12R!x`&!#ON$!tu'!#uD<HQ7Ofb!#uD&p!#x-$!#75'!#Ll&5fN!tu%!#PF'b!#_h3T!#`htQ7neQ!#`Q68PQ8!$d''DQ1}f3!$3h,3O1O2f0Q!#^'38V!sZ01!sZ-1O1!#FS/PQ8[!$3y,}p+01F!sV,!s5&fXfYO4!uu&!#8,_!#h'%4O4i2`5Hcha!&MP$`i2a4Hbs!&,Y$a!s+$L!s+$!$ZD$!$ZJ/i2b3bs!%47$bi2c2b!t>%c!t^&!#Uq%102!w<%?!$Y$$4f3!$mo%M!s+$Yi2d2CA!s2$d!t:'212Li2e4Him!&Q>$ei2f6Hcnt3!#<v$fi2g3Hs!sC%g!s+$0i2h1i!s1$hi2i2Hw!t]$ii2j4Hfd!$ZR$j!#VT<i2k1!ui%ki2l4Hleq!s4$li2m5Hlen!#W>$mi2n3Ho!$o#$n!wB?!sp%o2Hh!sR$oi2p5Hmin!'KI$pi2q5Hbuf!%/f$qi2r4H!'Kf&r!xBH2!#>cBi2s6Hioto!%1z$s!#j_'!s|:i2t4Hrom!s4$t!tRCi2u4Htot!s4$u!sTEv4Hcn!sT%v!tXEw3Ha!#7w$w!sSEx3Ha!s3%x!tVEy3Hfd!s3$y!sSEz4Hsvc!s4$z!tVE{4!x?+{i2|2!t6&|i2}2m!&,|$}i2~2m!sJ%~o").
Qed.

End PerNode3.

Section PerNode4.
Variable segs : list Segment.


Definition vm_only (m m' : Model) : Prop :=
  m_fds m' = m_fds m /\ m_fs m' = m_fs m /\ m_halted m' = m_halted m /\
  m_tid m' = m_tid m /\ m_stdin m' = m_stdin m /\ (m_vm_lazy m = [] -> m_vm_lazy m' = [])
  /\ (m_vm_materialized m = [] -> m_vm_materialized m' = [])
  /\ alloc_top (m_vmmaps m') = alloc_top (m_vmmaps m)
  (* the launch fact minv now carries (appended; prefix patterns keep their meaning) *)
  /\ m_channel_reader m' = m_channel_reader m
  (* the vDSO pair sits under vdso_top, read off the kernel build,
     vm_mmap_base and alloc_top (State.v l.3466-3483); the source carries the same two (l.1822-1823). *)
  /\ m_kernel m' = m_kernel m /\ vm_mmap_base (m_vmmaps m') = vm_mmap_base (m_vmmaps m).

Lemma vm_only_refl : forall m, vm_only m m.
Proof. intros m. repeat split; auto. Qed.

Lemma vm_only_trans : forall a b c, vm_only a b -> vm_only b c -> vm_only a c.
Proof.
  intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  unfold vm_only. rewrite B1, B2, B3, B4, B5, B8, B9, B10, B11. repeat split; auto.
Qed.

Lemma vm_only_alloc_top : forall m m', vm_only m m' -> alloc_top (m_vmmaps m') = alloc_top (m_vmmaps m).
Proof. intros m m' H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))). Qed.

(* the vDSO pair is the same before and after any vm_only step. *)
Lemma vm_only_with_vmmaps : forall h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) -> vm_only m (with_vmmaps h m).
Proof. intros h m H Hb. repeat split; auto. unfold alloc_top. rewrite m_vmmaps_with_vmmaps, H. reflexivity. Qed.

Lemma maps_subtract_nil : forall lo hi, maps_subtract [] lo hi = [].
Proof. reflexivity. Qed.

Lemma vm_only_vm_forget_range : forall lo hi m, vm_only m (vm_forget_range lo hi m).
Proof.
  intros lo hi m. unfold vm_only, vm_forget_range, with_vm_backing.
  cbn [m_fds m_fs m_halted m_tid m_stdin m_vm_lazy m_vm_materialized m_fd m_fsys m_proc m_io m_vm fdst_table vmst_lazy vmst_materialized].
  repeat split; try reflexivity.
  - intros H. change (vmst_lazy (m_vm m)) with (m_vm_lazy m). rewrite H. reflexivity.
  - intros H. change (vmst_materialized (m_vm m)) with (m_vm_materialized m). rewrite H. reflexivity.
Qed.

Lemma vm_only_forget_vm_ranges : forall rs m, vm_only m (forget_vm_ranges rs m).
Proof.
  induction rs as [|[a n] rs IH]; intros m; cbn [forget_vm_ranges].
  - apply vm_only_refl.
  - eapply vm_only_trans; [apply vm_only_vm_forget_range| apply IH].
Qed.

Lemma vm_only_with_brk_next : forall m req r, vm_only m (with_brk_next m req r).
Proof.
  intros m req r. unfold with_brk_next. eapply vm_only_trans; [apply vm_only_with_vmmaps| apply vm_only_forget_vm_ranges]. all: reflexivity.
Qed.

Lemma vm_only_with_mmap_backing : forall flags a n m,
  mmap_noreserve_b flags = false -> vm_only m (with_mmap_backing flags a n m).
Proof. intros flags a n m H. unfold with_mmap_backing. rewrite H. apply vm_only_refl. Qed.

Lemma vm_only_with_mmap_replacement : forall flags a n m,
  mmap_noreserve_b flags = false -> vm_only m (with_mmap_replacement flags a n m).
Proof.
  intros flags a n m H. unfold with_mmap_replacement.
  eapply vm_only_trans; [apply vm_only_vm_forget_range| apply vm_only_with_mmap_backing; exact H].
Qed.

Lemma vm_only_with_mmap_destroyed : forall a n h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m (with_mmap_destroyed a n h m).
Proof.
  intros a n h m H Hb. unfold with_mmap_destroyed.
  eapply vm_only_trans; [apply vm_only_with_vmmaps; [exact H| exact Hb]| apply vm_only_vm_forget_range].
Qed.

Lemma vm_only_mprotect_model_next : forall m a n, vm_only m (mprotect_model_next m a n).
Proof. intros m a n. unfold mprotect_model_next. apply vm_only_with_vmmaps; reflexivity. Qed.

Lemma minv_vm_only : forall mo mo', vm_only mo mo' -> minv mo -> minv mo'.
Proof.
  intros mo mo' (Hf & Hs & _ & Ht & _ & Hl & Hm & _ & Hrd & _ & _)
    (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd).
  unfold minv. rewrite Hf, Hs, Ht, Hrd.
  split; [exact M0|]. split; [exact M1|]. split; [exact M2|]. split; [exact MC|]. split; [exact MF|].
  split; [exact MW|]. split; [exact MA|]. split; [exact MR|]. split; [exact MT|]. split; [exact MS|]. split; [exact MP|]. split; [exact MN|]. split; [exact MU| split; [exact (Hl ML)| split; [exact (Hm MM)|
    split; [exact MSt| split; [exact MEv| split; [exact MDg| split; [exact MAn| exact MRd]]]]]]].
Qed.

Ltac crush_check H :=
  repeat (cbv zeta beta iota in H;
          lazymatch type of H with
          | CheckReject = _ => discriminate H
          | CheckUnmodeled = _ => discriminate H
          | CheckOk _ _ = CheckOk _ _ => fail
          | check_ret_only _ _ _ _ = CheckOk _ _ => apply check_ret_only_ok_iff in H as (? & ? & ?); subst
          | (match ?x with _ => _ end) = _ => destruct x eqn:?
          end);
  try (lazymatch goal with G : CheckOk _ _ = CheckOk _ _ |- _ => injection G as <- <- end).

Lemma vmo_with_vmmaps : forall m0 h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m0 m -> vm_only m0 (with_vmmaps h m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_vmmaps; assumption]. Qed.
Lemma vmo_vm_forget_range : forall m0 lo hi m, vm_only m0 m -> vm_only m0 (vm_forget_range lo hi m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_vm_forget_range]. Qed.
Lemma vmo_forget_vm_ranges : forall m0 rs m, vm_only m0 m -> vm_only m0 (forget_vm_ranges rs m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_forget_vm_ranges]. Qed.
Lemma vmo_with_brk_next : forall m0 m req r, vm_only m0 m -> vm_only m0 (with_brk_next m req r).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_brk_next]. Qed.
Lemma vmo_with_mmap_backing : forall m0 flags a n m,
  mmap_noreserve_b flags = false -> vm_only m0 m -> vm_only m0 (with_mmap_backing flags a n m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_backing; assumption]. Qed.
Lemma vmo_with_mmap_replacement : forall m0 flags a n m,
  mmap_noreserve_b flags = false -> vm_only m0 m -> vm_only m0 (with_mmap_replacement flags a n m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_replacement; assumption]. Qed.
Lemma vmo_with_mmap_destroyed : forall m0 a n h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m0 m -> vm_only m0 (with_mmap_destroyed a n h m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_destroyed; assumption]. Qed.
Lemma vmo_mprotect_model_next : forall m0 m a n, vm_only m0 m -> vm_only m0 (mprotect_model_next m a n).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_mprotect_model_next]. Qed.

Ltac vmo_sp :=
  cbv beta delta [mmap_fixed_destroyed_next mmap_fixed_noaccess_span_next mmap_fixed_rw_next
                  mmap_fixed_rw_span_next brk_model_next];
  cbn [vm_init_sp vm_mmap_base];
  first [ reflexivity
        | rewrite ?m_vmmaps_with_vmmaps; cbn [vm_init_sp vm_mmap_base]; reflexivity ].

Ltac vmo :=
  lazymatch goal with
  | |- vm_only ?m ?m => apply vm_only_refl
  | |- vm_only _ (with_vmmaps _ _) => apply vmo_with_vmmaps; [vmo_sp| vmo_sp| vmo]
  | |- vm_only _ (vm_forget_range _ _ _) => apply vmo_vm_forget_range; vmo
  | |- vm_only _ (forget_vm_ranges _ _) => apply vmo_forget_vm_ranges; vmo
  | |- vm_only _ (with_brk_next _ _ _) => apply vmo_with_brk_next; vmo
  | |- vm_only _ (with_mmap_backing _ _ _ _) => apply vmo_with_mmap_backing; [assumption| vmo]
  | |- vm_only _ (with_mmap_replacement _ _ _ _) => apply vmo_with_mmap_replacement; [assumption| vmo]
  | |- vm_only _ (with_mmap_destroyed _ _ _ _) => apply vmo_with_mmap_destroyed; [vmo_sp| vmo_sp| vmo]
  | |- vm_only _ (mprotect_model_next _ _ _) => apply vmo_mprotect_model_next; vmo
  | |- vm_only _ _ => apply vm_only_refl
  end.

Ltac vm_only_done := split; [ vmo | split; reflexivity ].

Lemma check_brk_shape : forall req eff m m' evs,
  check_brk req eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros req eff m m' evs H. unfold check_brk in H. crush_check H; vm_only_done. Qed.

Lemma check_mmap_shape : forall addr len prot flags fd off eff m m' evs,
  mmap_noreserve_b flags = false ->
  check_mmap addr len prot flags fd off eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros Hnr H. unfold check_mmap, check_mmap_fixed_overflow in H. crush_check H; vm_only_done. Qed.

Lemma check_munmap_shape : forall addr len eff m m' evs,
  check_munmap addr len eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros H. unfold check_munmap in H. crush_check H; vm_only_done. Qed.

Lemma check_mprotect_shape : forall addr len prot eff m m' evs,
  check_mprotect addr len prot eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros H. unfold check_mprotect in H. crush_check H; vm_only_done. Qed.

End PerNode4.

Ltac dispatch L :=
  rewrite L by reflexivity;
  rewrite ?in_a0_si, ?in_a1_si, ?in_a2_si, ?in_a3_si, ?in_a4_si, ?in_a5_si.

Ltac dispatch_pure L :=
  rewrite L by reflexivity; cbn [in_arg in_args nth pure_input].


Section PerNode5.
Variable segs : list Segment.

Ltac no_unm :=
  repeat first [ apply check_ret_only_no_unmodeled
               | discriminate
               | match goal with |- (match ?x with _ => _ end) <> _ => destruct x end
               | progress cbv zeta beta iota ].

Lemma munmap_safe_no_unmodeled : forall addr len eff m,
  munmap_safe_b addr len (m_vmmaps m) = true -> check_munmap addr len eff m <> CheckUnmodeled.
Proof.
  intros addr len eff m. unfold munmap_safe_b, check_munmap.
  destruct (negb _ || w_is0 len); [intros _; apply check_ret_only_no_unmodeled|]. cbv zeta.
  destruct (TASK_SIZE <? _); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (map_has _ _ _); [intros _; no_unm|]. cbn [orb]. intros ->. apply check_ret_only_no_unmodeled.
Qed.

Lemma mprotect_safe_no_unmodeled : forall addr len prot eff m,
  mprotect_safe_b addr len prot (m_vmmaps m) = true ->
  (* the source's vDSO premise (projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v l.1969) *)
  region_free (vdso_reserved (m_kernel m) (vdso_top (m_vmmaps m))) addr (Z_to_bv 64 (page_round_up_Z (bv_unsigned len))) = true ->
  check_mprotect addr len prot eff m <> CheckUnmodeled.
Proof.
  intros addr len prot eff m Hs Hv. revert Hs. unfold mprotect_safe_b, check_mprotect.
  destruct (mprotect_grows_conflict_b prot); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (negb (bv_unsigned addr mod page_size =? 0)); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (w_is0 len); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (two_pow_64 <=? _); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (mprotect_modeled_b prot); [|discriminate]. cbn [negb]. cbv zeta.
  rewrite Hv. cbn [negb].
  destruct (map_contains (vm_noaccess _) _ _ && map_contains _ _ _); [intros _; no_unm|].
  cbn [orb]. intros ->. no_unm.
Qed.

Lemma mmap_safe_no_unmodeled : forall addr len prot flags fd off eff m,
  (* the source's ARM-SPECIFIC decline premise (projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v l.2019-2027);
     LPS carries the guard in the [mmap_modeled_b] and [mmap_noaccess_b] arms only. *)
  (mmap_modeled_b prot flags off = true \/ mmap_noaccess_b prot flags off = true ->
   place_declined_b (m_kernel m) (m_vmmaps m) addr (page_round_up_Z (bv_unsigned len)) = false) ->
  mmap_safe_b addr len prot flags fd off (m_vmmaps m) = true ->
  check_mmap addr len prot flags fd off eff m <> CheckUnmodeled.
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#/r/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0010S10g001SS11g0021S12Q!s%1g002VO1O1O1S13!s/%O1S14O1S15Q!s%1g029^S16g01nIg03o^S17g0085S18g00MoS19g04lAS1:f5f4f2O3g00Z\S1;O3Q18Q!sF$mDS1<!sF'Q1;O3O2!sC+nHS1=g04oMS1>f1O1g050DS1?f1O1f8g051;S1@g00=GS1AQ14f7O2O1O4g00Z<S1BO3pB1000g0529f5O1Q19!s%$!t0%53>S1Cg00NlS1Df0!sF,Dg053\S1Ef5!u|%FQ1;!sC/4cS1Gf7!sC%HQ1B!sC%g04T3S1If9!t|$5cS1Jf7!s~,:f8f7f5O3S1K!sx-<!s=,L!s=+g056iS1M!sB,N!s?+83S1Og058PS1Pg00<jS1QQ!uz%:O2S1RQ1@!s6&9O2S1SO1S1TO2S1UO2S1V!uE/Q1OQ1Ug059IS1WQ1?f!xm%2O1S1X!uR+!uo$0NOS1Yg04XZS1ZQ1Rg05:AS1[O2g00BQS1\!s^%]!vO10UOS1^Q1\Q1R!sG%_Q1Bg03_ZS1`Q1`Q1Cg05;9S1ag05<3S1b!tX+S1cf:g008lS1dQ14Q!u@%eO3S1fg05<mS1gg05=hS1h!s\-if:Q1eO3O2S1jQ1ag01<XS1kg000PS1l!{2%O2S1mQ1cQ1iO3!sX&S1nO2Q1fO2n010!s#$20001!s4MQ1B!s7-100!so[S1o!s71O2!|7$g01AnS1pQ18g05>^S1q!w3$q!x@$Ef6!uz%rg05?hS1sf5g03EZS1tg05A2S1uO1f4g00T4S1vg0280S1wO1O4S1x!sp-Gf8!sp%yg003;S1zg01KcS1{Q1qg01MSS1|g01j4S1}f4O1g02jGS1~!|+$2g05AgS20Q1sf5Q1tg045mS21O1f4Q1vQ!tA%i201xi211fn10112!uc$1012100!tZ'If:!|W&qQ1Jf8O1Q1xQ2!vw1!sT+:f9f8f6O3S22!s:'=Q1>f4O1Q1?f4O1f;!|3$RO1S23O4S24Q20Q16Q1qf5g0000S25Q!y=%25Q10Q11Q!#5q'2S2!sP$4!sB$mQ1qf2Q25g0278S27Q1qf1Q!sf'g00BoO2S28Q1qf!ts&g05C1S29g05D9S2:f5O2S2;!sv,3g05E9S2<f:!vI+2S2=g05FCS2>i222zsi231pi241l!vZ%2!v%%20123124S2?!uv'C!|s%GMS2@Q1?f:O1g05HUS2AQ1>f:O1O1fA!#3@+@O2S2BO1S2Cf5O5S2Dg05IJS2Ef>f:Q2CO3S2F!xR$JWS2Gf3g00IKS2HQ1mg00STS2I!|s%f5Q!}q%2CO2S2JO4S2K!uK$mO1S2LO3S2MO2O2Q2<g05K]S2Nf>f5Q2Jg05LcS2Og05M]S2PQ!~x%!t|$S2QQ!t<$Q2KQ!~Z%!s>&RO3S2Sg05NTS2T!s?-Ug05ONS2V!s:-Wg05PIS2X!s:-Yg05Q>S2Z!s:-[g05R5S2\!s:-]g05S0S2^!s:-_O8f:O2O!{H,2Q2>!~n?Q2>i25;eff_copyins!x;%5!sU%!x;'!sM$6:!sM&iesi272m0!sR%6!sR,7!sR'8!sR$unmap!sx&8!sx69!sL$write!sL&9!sL1i2:3effi2;1rn0112:00016112;129122128126125!#5\2!z8%<!}D,`!s:&!||0Q25Q!|]43!s<$!|X,!|K0Q!|7/2Q2=!u?$<2u!u7&<!{l3a!{l,2DQ2Gf2Q!z0+Q!z'+Q2OQ2PQ2QQ2S!yp,2UO3Q2WQ2YQ2[Q2]Q!xPY!xA;!x,==9eff_zero!uM&=!sc:!wv2!wj7=12<!wj?M!wj,b!s:'OQ1PQ!#?@';O2S2cQ23O2S2dO2S2eg05SiS2ff;Q23f5f4O4S2g!#95,OQ2dQ!#?<$4!#?<'2h!xj$!sK+YQ1ZQ2cQ1[O2Q!#?$%2iQ!#9~/^Q1\Q2c!sB%j!sf-CQ1a!~r&!t0$S2kf;!#3t&!ty$lO3S2mQ1g!#3%%!sM&nf;Q2lO!sI$o!zHo!s=&Gf4!yY'!#5\&C!tf&!#6a'BO2S2pO1S2qO2S2rO4S2sQ!#5f$t!#5d&U>S2ufCQ2rg05VFS2vQ1?f<O1!s:$O3f<!zFA!{w01!{w'w!v_+g01I<S2xQ14f5fAO3S2y!|0&!u51AQ!#7`$z!tp&{O2O2S2|!tu%WTS2}f>!sL$!|V-R!sl'zg05X^S2~Q2U!uu&AO2S30Q1QQ30!s9%Q2JO2O2O3!}$b1!}$X!|sn!v|'aQ1k!uu$kQ2nO3!z2&S31!z0b!#4~&!wD$!#4o$!w?2!w<&Q2RO3S32!s7-!#4}~!#4}<!v{nS33!uu'm!vfbw!vf1!{#-g05YZS34!#=o%!{d%3!zC~!zCv!#GE/!tk4!s4<!#LYQ9!#FL$ZlS35!#9<&!vu'eQ!#8^'!#8E-!#8,-!#7u-!#70;!#6}G3Q2w!vH+2!vH1S36!#7N-!#5S&Q1CQ!#5E$3Q!#5#%37g05\0S38f>f:!#5L%!#>g%!y61]<S39!y6R!tn+<!x84!sL,!yN]!y6F2!#4S2!#4;A2!wFD!#K%,37Q2F!#B4,!#4C032Q2U!#4&~!#4&?8!sV:!vRI!#F`%S3:!#4&B!vJ?!zD:!z2$^CS3;!z2C_TS3<!z2~!z2~!z2%!#4B~!#4B3``S3=!#4Ba31Q33!#9]D!|;G1`!|>$!#BI$Q1tg05anO1O3O2S3>!#L5$!u@00!w[20!w[:0!{SL!#9O`!{k+?!worbcS3@!wof:Q!til!zgZ!s4M!#`{43A!tR4O3O1!#i=$f0!#i0$Q1CQ1DQ1;!#i#,Q1E!#LF$!#fX0G!#a>$!#fC,I!#^x$Jf6!#he-7f6f4O3!#hb/!s:5M!s:,!s7%!#P-'S!#LA+8O2O1S3BO2S3CO2!#h823C!#Ou%2!#Ou&!#h0-!#Or%1S!#Or-!si1!#gl$S!s`+!#gd%!#Ol+!t#$S3Df9!#N+%!tZ%EO3S3F!#Ol+!sM&Gf9Q3E!#n7$!#Hz&3DQ3GO3!s@,3F!#g0~!#g0I!yA3H!#g0%!y'$!#f{'FQ1sf4Q1tQ1uO1f3!#e;+S3I!sK'HQ1zQ1{!s2$|Q1}f3O1Q1~!yC$2!|^$!sj&21!sj1!#31$!tS$!#eu39!#eu-7O1Q3I!#eu;K!s/'=Q1>!tL%?f3O1f:Q1TO4S3J!#[d+4!#?{Y!#7C,<f9!#dp,3K!#5K'2!tg%!#5K&S3L!tg'!#DG$@Q1?!uO$!#dQ$9O1O1f@!{S,?!{S%Mf5O5S3NQ2Ef=f9Q3MO3S3OO2!#E-%!#SM0!#d:&3MO2S3PO4S3Q!#SX$3R!#]$,=f5Q3P!#Ar%!{A%!tN$S3!#]1&3Q!{2&!s>&TO3S3UQ!#cv$!s:&VQ!#cq$!s5&WQ!#cl$!s5&XQ!#cg$!s5&YQ!#cb$!s5&ZQ!#c]$!s5&[O8f9!#C0~!#C0q!}>3!xG%!xP'!yyE!#[=N!yj-!#bY23\!yj,3N!#YO$!xW=3SQ3U!xN,3VO3Q3WQ3XQ3YQ3ZQ!wL~!wL4!#bL}N!s/'VQ2f!~T$f4f3O4S3]!s@'X!#`s,]Q!#4k+_!s>-j!x/o!s=&!#`F5B!#`F+30O1S3^O2S3_O4S3`!}p&a!x=&ufBQ3_Q!#`2$;O1!s5$O3f;!#`2U3!#e_'C!#Db&f@O3S3c!#`,7@Q!#3S$d!ta&e!#R+$f!#Jc%=!sG$!y}-T!y}'dQ2~Q3VQ2BQ1Q!s+$AQ14Q3P!#_q'!z@_!#_q~!#_qOn!yCa!}~+!vp&N!vp4!vm+!#70$g!s7-!}}~!}}~!}}-S3h!vf'f!vfbb!vf1!zX/!#_T$9O1!{3%3!y~~!y~v!#R8~!#R80Q35!$26&!#6G+!#69h!#B2I3b!vC+2!vC1S3iQ!#_O9!#4g$3Q!#4I&jQ38f=f9!#4i%!#X>'!y#-9!y#R!td+!#_E~!#_EP!#4#A!#FHC!#Ek-3jQ!#E-$!#4/73gQ3V!#3n~!#3n?!#_Eik!#3nB!vJ@!z:93jQ3;!z$B<!z$~!z$~!z$%!#4%~!#4%2=!#4%bnQ3h!#9:D!|+G3>!#HH%!tw/!#^r~!#^r_l!wNq@!wNfkQ!tdl!#^m~!#^m8!tO4O3S3mg017fS3n!u\$!#^h3r!#\<,y!#^V/:!#^V$8!sR+2!#]S,2`!s2-b!s/'e!s;-h!ss,2i!s>-j!#]<+2oQ31O2Q2m!#\=~!#\=;S3!$D91S3p!s71O!#61$9p-0f0g019iS3qg0141S3ri2>1b!{I$>!sV&0i2?1epB012?S3sg01:FS3tQ1;f1O6Q!sa$:bQ3qf0O2S3ui2@2H1pB212@i2A2H0!sb$AQ1pQ3mO1S3vei2B1H!s=$B!#cZ%!vg&!#d%%!#a>%!$N+$;Q!u83!#^P%p!#^S0Df1O1Q1sf6!#^W'5!#^W-!$/2'DQ1G!#X=$!#^`25!#^`$8!#^`,6!#^`'5!#^`>S3!$46'If;!#^c-9O1Q3w!$EZ=:f9f7O3S3y!s:'=Q1>!tZ%?f5O1f<Q1@Q2cO1S3zO4S3{!#W{+6!#?TX!#^v0;!#^v-|!#5O'2!tz%!#5O&S3}!to'!#^v,;!#^v';O1!#Rh$^!#^g$~Q2Ef?f;Q3^O3S40O!#^g:3_O4S41!#R/$42!#Y',?!sD$!#^\/!t4$S4!sm'41!#^\%!s>&4O3S45!#^\%!s:&6!#^\%!s5&7!#^\%!s5&8!#^\%!s5&9!#^\%!s5&:!#^\%!s5&;O8f;!#^\~!#^\~!#^\'<!z2+4<!s:&!yjE!#Y^O|!#An1!y[,4=!y[,3~!#X1$!xb=43Q45!xY,46O3Q47Q48Q49Q4:Q!wW~!wW4!$B5~!wW,>!s:'!$B50<O2S4?Q3zO2S4@O2S4AQ2ff<Q3zf6f5O4S4B!#56,OQ4@!#q9%5O!$B0&4C!#>U,!#q<&4?!$B0/4DQ!#6#/^Q1\Q4!#ix$4E!sf-!#qB,!$^=$4Ff<!#ij&!tt$GO3S4H!#qB+!sM&If<Q4GO3O2S4J!z0o!s=&!#`h5D!$B02CO2S4KO1S4LO2S4MO4S4N!#4-%!#N7&ufDQ4M!#`r%=O1!s5$O3f=!#`rU4P!vU,!#`r&BO3S4Q!#gP%aO2O2S4R!#Kw%?!#b>%!{j+!uI'3`Q2~Q46Q2pQ1Q!s+$!#`T$_!#`T'!|,_!$AG~!$AGW4FQ4IO3!yI&S4S!yGa!#4''!w0&N!w04!w,+!#9@$T!s7-!#4&~!#4&~!#4&'S4U!uu'H!vfbP!vf1!zp/!#`l$!#j3/!#`l~!#`l~!#`l~qQ35!#8D&!vk'AQ!#7k'!#7R-!#7:-!#7&-!#6=;!#D$I4P!vC+2!vC1S4VQ!#`l9!#4a$3!#4a'WQ38f?f;!x\%!#Yj+!y#-9!y#R!td+!#`l~!#`lP!#4#A!#`lD!#Ga,4WQ!#G3$!#4/74TQ46!#3n~!#3n?!#`lh4X!#3nB!#3c?!z:94WQ3;!z$B<!z$~!z$~!z$%!#`l~!#`l4!#4%aSQ4U!#9:D!#`lJ|Q!#`l~!#`lm4Y!wNq@!wNfXQ!tdl!#`l~!#`l&S4Z!tRB!$@[0G!%%R-!#[e5!#`k,;!#`k$!$9Z&9Q3y!#`2+4<!s2->!s/'A!s;-C!ss,4D!s>-E!#`k+4JQ4SO2Q4H!$>&~!$>&I!#^E?!#]o06!#]o$9!#]o,7!#]o'6!#]o>!s}'If<!#]l-:!#_Q$7!#_Q'!sk-S4[!#^,=;f:f8O3S4!$5H'=Q1>!tp%?f6O1f=Q1@Q4?O1S4]O4S4^!#WA+7!#<mX!#^,0<!#^,,4_!~h+2!tz%!~h'S4!$t4&!#^,-<!#^,'<O1!$j{$qf5O5S4aQ2Ef@f<Q2qO3S4bO!#^,:2rO4S4c!#P}%d!#XI,@!sD$!#^,/!t4$S4e!#XR&c!#SS%!s>&fO3S4g!#^,%!s:&h!#^,%!s5&i!#^,%!s5&j!#^,%!s5&k!#^,%!s5&l!#^,%!s5&mO8f<!#^,~!#^,~!#^,,!z2+!#mF$qQ!yjE!#V{N!y[-!#^,3o!y[,4a!#^,%!xb<4eQ4g!xY,4hO3Q4iQ4jQ4kQ4lQ!wW~!wW4!#^,~!wW,p!s:'!#^,0=O2S4qQ4]O2S4rO2S4sQ2ff=Q4]f7f6O4S4t!#5G'Q1OQ4r!#^,%6!#^,+u!#^,6q!#^,0vQ4[!sJ-!#^,$q!sB%w!#^,8!%5K$4xf=!#\E%!tt%yO3S4z!#^,+!sM&{f=Q4y!#^,$|!z0o!s=&!#^,5E!#^,2DO2S4}O1S4~O2S50O4Q2LO3!zB&ufEQ50!#^#%>O1!s5$O3f>!#^#U5!xR+!#^#+CO3S52!$?s%tO2O2S53!#I2%@fC!{d1f!uC'sQ2~Q4hQ4KQ1Q!s+$!$xH$r!#^#+!|#^!#^#~!#^#XxQ4{O3!yC&S54!yAa!#3}'!w0&N!w04!w,+4fO3S55!s7-!#3|~!#3|~!#3|'S56!#86&z!vfa!{6+!zp6!#^#$!%&@/!#^#~!#^#~!#^#~qQ35!#8>&!w\'sQ!#7e'!#7L-!#74-!#6|-!#67;!#CzI5!w3,2!vC1S57Q!#^#95!#CF&!#4a%8Q38f@f<!x\%!#V}+!y#-9!y#R!td+!#^#~!#^#P!#4#A!#H8C!#G[-58Q!#G,$!#4/755Q4h!#3n~!#3n?!#^#h59!#3nB!#3c?!z:958Q3;!z$B<!z$~!z$~!z$%!#^#~!#^#4!#4%`54Q56!#9:D!#^#I!#JG$!tw/!#^#~!#^#^5:!wNq@!wNf9Q!tdl!$?m~!$?m8!#]n3!%Vi+!#]n/f0!#YU'!#\l$\!#\x,n!s2-p!s/'s!s;-u!#]Y,v!s>-w!#]Y,|Q54O2Q4z!#]Y~!#]Y;!#]K6f!#\G,;!#\G$8!#\G'7!#\G,5;!#\G=<f;f9O3S5!$4B&!#\G$7!#\G$7O1f>Q1@Q4qO1S5=O4S5>!#U[+8!#;5X!#\G0=!#\G,5?!}0+2!tz%!}0'S5@!to'!#\G,=!#\G'=O1!$,D$Lf5O5S5AQ2EfAf=Q4LO3S5B!#\G;4MO4S5C!#\G$5D!#Vc,A!sD$!#\G/!t4$S5E!sm&5C!#Qm%!s>&FO3S5G!#\G%!s:&H!#\G%!s5&I!#\G%!s5&J!#\G%!s5&K!#\G%!s5&L!#\G%!s5&MO8f=!#\G~!#\G~!#\G,!z2&!s7&!ygE!#U:N!yX-!#\D25!$p$'CQ5A!#Sa$!x_=5EQ5G!xV,5HO3Q5IQ5JQ5KQ5LQ!wT~!wT4!#\D~!wT2!#\A1>O2S5OQ5=O2S5PO2S5QQ2ff>Q5=f8f7O4S5R!s`'DQ1OQ5P!#\A%7!#\A'5S!#\A55O!#\A/5TQ5;!sJ-^Q1\Q5O!sB%U!#\A8!%rB$5Vf>!#ZY%!tt%WO3S5X!#\A+!sM&Yf>Q5WO3O2S5Z!z,o!s=&!#\A5F!#\A2EO2S5[O1S5\O2S5]!#\A2FQ5]!#\A%?O1!s5$O3f?!#\AV^!vO,!#\A&DO3S5_!#d|%O!#N^$`!#GL%A!$<f%!{a+F!#e#&NQ2~Q5HQ4}Q1Q!s+$AQ14Q4M!#\A'!{|_!#\A~!#\AW5VQ5YO3!yC&S5a!yAa!#3z'!w0&N!w04!w,+!#94$b!s7-!#3y~!#3y~!#3y'S5c!uu'X!vfb^!vf1!zp/!#\A$!$D[/!#\A~!#\A~!#\A~qQ35!#<i2QQ!#7e'!#7L-!#74-!#6|-!#67;!#\AJ^!vC+2!vC1S5dQ!#\A:_!#C@$!#4a&eQ38fAf=!x\%!#U?+!y#-9!y#R!td+!#\A~!#\AQa!#H2`!#GU-5eQ!#G#$!#4/75bQ5H!#3n~!#3n?!#\Aif!#3nB!vJ@!z:95eQ3;!z$B<!z$~!z$~!z$%!#\A~!#\A4!#4%aaQ5c!#9:D!#\AI!#JD$!tw/!#\A~!#\A_g!wNq@!wNffQ!tdl!#\A~!#\A&!%TX9!$:Q%;O3g00MQS5!%6D$!uk%!#Y`00Q!#Y:6!s}'012>g05ckS5i!$7B8!#]3%f0O6!$q6%3yQ19g00[<S5jQ19f0O2S5k!tj&4\f0!wh&!tz%:f=f<f:O3!s>%7!s>%f!u5%S5l!sN'<f>f=f!s:$m!sB&n!&BV&!#Zx%:!#Zx$!%c%%CO4Q!&B++!#_9/!%Uv-<f?f>f<O3S5o!s=-M!s='!s7'!#PK&30!&2m$5p!%Ve45p!#P0%:O!%Ve<30!%VeA30!%Ve62Q!%eN%S5qQ1gQ2R!s6&!%VB-2QQ2RO3!s@,5q!#`c~!#`c,!#`U7!#T$'=!$r-%Q!$Me+^O4S5r!#Xn+<!#>KX!#_W0A!#_W-s!#4F'2!tt%!#4F&S5!$2J'!#_W,A!#_W'AO1O1fH!#R;+GO2S5uO1S5v!#_i$wQ2EfEfAQ5vO3S5xO!%Sz@5vO2S5yO4S5!&$T%5{!#Z;,Ef5Q5y!#_t/!tQ$S5|!#ZD&z!#UH%!s>&}O3S5~!#_t%!s:%60!#_t%!s5&1!#_t%!s5&2!#_t%!s5&3!#_t%!s5&4!#_t%!s5&5O8fA!#A[~!#A[SS66!#A^A67!zO3!xP%<f@f?f=O3S6!~`%qQ!z5E!#XvOs!#A01!y~,69!y~,5w!#_}%!xh<5|Q5~!x_,60O3Q61Q62Q63Q64Q!w]~!w]4!#_}~!wW'!s7'!#6X&2pQ3^O2S6:O2S6;Q2f!$~;$<f;O4S6!#l4'DQ1OQ6:!#6i%;!#_s'6=!#_s52p!#_s/6>Q1sf<!#:h'!%$8+4S6?!sc-!&7`$p!s[%@!#`4243!$[X%S6AQ1gQ44!s6&O2S6B!yqo!s=&!#_i5J!#_i2I!t{%CO2S6D!#_f2JQ6D!#_f%CO1!s5$O3fC!#_fU6E!v%,!#_f&HO3S6FQ!%Uv6HQ5yO4S6G!#5O$6HO2O2S6I!#K7%E!sG$!{h-}!sg&6GQ2~Q6!&6`%fHO2S6JQ1QQ6J!#`6%5y!#`6'!|5_!$=Q~!$=QX3Q44O!yx,K!yfa!#43'!w:&N!w:4!w7+5}O3S6L!s7,!#42~!#42~!#42+S6M!uu'A!vfbE!vf1!zz/!#`6$AO1!{U%3!z>~!z>v!#`6~!#`64!#8L06;Q!#8$'!#7g-6>Q!#76'!#6~-!#6\;!#DSI6E!vC+2!vC1S6NQ!#`69!#51$3Q!#4k&OQ38fEfA!#53%!#Y4'!y#-9!y#R!td+!#`6~!#`6P!#4#A!#`6D!#H4,6OQ!#GL$!#4/76LQ60!#3n~!#3n?!#`6h6P!#3nB!#3c?!z:96OQ3;!z$B<!z$~!z$~!z$%!#`6~!#`64!#4%aKQ6M!#9:D!#`6JsQ!#`6~!#`6m6Q!wNq@!wNfPQ!tdl!#`6x!#`$/i2C5HdeclpB112Ci2D4Emod!s4$Df1!#]2%5<!#Y;%!#^B%Q1;!#^#$6R!#^C+!#^k%!s?&S!#^@19!#YY$!%b-%MO4S6TQ1BO3S6U!#^F%!#aB%BQ19Q6R!$<#420Q!#SQ3!uB/!#aK$!sa$6!sd-!{q$0Q!#TUB!sq&f;!&n^%26O1S6!%'#%O1S6WQ6W!|I%O!|F&O1S6X!|}'!t>'!}4+0Q!#CH62!}%,!z5'29Q2:f6O2S6Y!sZ,4Q2<fG!#[|,6Z!|4+!#>^$!}<,1!#7<&!#[y'G!#[y'GO1O1fN!#NK+MO2S6[O1S6\f6O5Q2EfKfGQ6\O3S6]!#[v$!#O936!#O9%6\O2S6^O4S6_!#O,%O2S6!$&F&Kf6Q6^!#[v/!tN$S6a!#I1&_!#[v%!s>&bO3!#[s%!s7&c!#[s%!s5&d!#[s%!s5&e!#[s%!s5&f!#[s%!s5&g!#[s%!s5&hO8fG!#=@OS6i!#9U:S6j!#9X:S6kQ!#=IQ!z+'!#7I'!yU-!xn%0Q!s|?!sd%!#7q'!z;/7!sd&!t}<!sd'!#8L'!sd/!#8[%!u~=!sd'0Q2!#gF'!#l#2!u;+5Q2<fH!{'/l!{'NH!{'+H!{'$O!{',NO2S6!}M$nf7!{'%LfHQ6n!#VW$Gf5!{$37!{$'nO2S6oO4S6p!{$+!z}&Lf7Q6o!z}0!tH$S6q!z}'p!z}&!s>&r!z}+!s7$!zz&!s2&X!s2-Z!s2-\!s2-^!s2+O8fH!zk1S6s!znB!wS-!y]=!w9=!zC+!s[%6Z!%gZ$6tQ3n!s7$l!wY$qp-0f0Q3rQ3qQ3qi2E1ci2F1mi2G3evsn0112E00032012F12G0!#75&?S6uQ3tQ20f0O6!sf$upB212A!%cZ&pQ6tO1e!v{$W!u4'>!tW&v!tW&2>!tW0q!tZ%!tF?!tCDvO1eS6w!s8$=!s+$3f1f0O2S6x!vL%4!vL&!#\M%Q6`!{V<!yT$Mf8!#^72OO2S6y!x:%z!yn0I!yV%{!ze38Q6zO4!y{&!sK&|!y{+I!y{-I!y{-I!y{-I!y{-I!y{-I!y{&I!y{3}!y{4!ym,!y/&s!wV&~!y/'}Q!xFF~O1eQ6w!wm$>01!t&%!sL$>!s:0!%iy$>Q28Q6XQ!wZ&5!wZ07!#a%%4!sY%!wZ+2!$]@$7O1!s^'!#x;$7!s^'1!s^1!y>%4!z+&!sY&8!t912!t9:6Q6V!sY'9!sY13!sY8!u>-6!t7-!z+%9i2H7eff_ret!s7$Hf5f4f3f2!s{$6i2I1!|h%I01!#@A$H!#F~1i2J2_!%m3$J!#Ah06Q1qf;Q2!#tfd@!#<&0!#7`I@!#7`'@O1O1fG!{y,FO2S74O1S75f5!#7`$Df@Q75!#7`&!#tZ;75O2S76O4S77!#7`2Df5Q76!|p0!tH$S78!su&77!|c&!s>&9!|c+@!|c-@!|c-@!|c-@!|c-@!|c-@!|c&@!#Ug~!#Ugq!#G[/eQ6Tf0g04g4Q6RQ5nQ5j!x?$;O2S7:O3O1!$%v%C!s+$D!#IL%5<Q1B!#J1/B!#Ip$7;Q6SO2Q!#IM+m!sV$!$&E&5o!$&E1<fAf@f>!$&E+7;Q5l!#J]1>!#J]$!%':$4~!$%wHMfCfBf@O3S7<!s:'!#r1&5[Q4~O2S7=!$%c47=!#qx%>O!$%c<5[!$%cA5[O!&YJ;!t#$S7>!%,W%S7?!$RY+!sB&@!sB&!$%{-7>Q7@O3!s@,7?!$%{{!$%mE?!w[%!$RT%\O!'3I,@!#4&7!#shN2<fE!#:D,7A!{S+!#zj27!%l='!#4,&E!#4,'EO1O1fL!#4,+KO2S7CO1S7D!#4,$!#rw5!#3w'DO2S7EO4S7F!#3w2If5Q7E!#3w/!t:$S7!$\n&7F!x?&!s>&HO3!s@,!#4$$!s@&IO3!#4,%!s7&J!#40%!s5&K!#43%!s5&L!#46%!s5&M!#49%!s5&NO8fE!#om~!#omSS7O!#opA7P!z:3!x>%MfDfCfA!#}#474Q5\O2S7QO2S7RQ2f!z@$f@f?O4S7S!sV'!~,%Q!~,&?!~,'S7T!#}#574!#}#/7UQ1sf@!#}#'?!vo+4S7V!sc-!~L$74!s[%W!#}#2!y2%!tI$S7X!$[e%S7Y!~O,!sB&Z!sB&O2S7[!|Ul7A!s='!#U+5NQ6^O4S7\!#{H$7]!{E&u!s@$!#}'%GO1!sO%3fG!#}'U7!$]k5!t;$_!}28LQ!}#%!&U^%7!%dj$7b!#h+%I!sG$!},&7GQ7H!|b'`Q2~Q7I!~E&LO2S7c!yA$c!#}'%7E!#}''7JQ7KQ7LQ7MQ!|?S!#uk~!#ukGS7d!vp'!#8f'XQ7ZO3!ys+e!yUa!#6O'!w=&N!w=4!w:+7HO3S7f!s7-I!v~b!#}-~!#}-H7!&uz&7Y!vfb^!vf1!z}/!#}-$EO1!{X%3!zA~!zAwh!#}1~!#}15!#8V07RQ!#82'!#7q-7UQ!#7@'!#70-!#6N;!#LvI7!$^A<7!&TK;!#57$3Q!#4q&jQ38fIfE!#59%!#6i%!y&09!y&R!td+!#}1~!#}1P!#4&A!#Q4N!#Cy,!#Q$;7jQ2EfIfEQ7D!$8b'!#4^47fQ7I!#4E~!#4E?!#}]h7k!#4EB!#4:?!zf97jQ3;!zTB<!zT~!zT~!zT%!#}]~!#}]4!#4UaeQ7g!#9iD!|XG3>!|M&!tw/!#}]~!#}]^7!&Tws!wNekQ7!&Tw~!&TwV!#{31!#}F$K4Enoa!s4$K!#}F'68!#}F'7;Q6R!#YC1=!#Tf$!$ix%LO4S7m!#|z$7n!#|zL!#Ns3!#|zL!#OwB!#hN&?Q15Q6VQ!#|j0!#|bH!#5h,!#|b5!#|X-3Q2<fK!#Vj-o!#4q1!|7,1!#67&!#Vg$K!#Vg'KO1O1f!'x6,Q!#Ov$p!#|R$!#c]5!#|A&7pO2S7qO4S7r!#|A+7s!#:i%Of6Q7q!#Vg/!t:$S7t!#HD&r!#PW%!s>$!#Vd+r!#Vd%!s=+V!s4+!#V^%!s2&Z!s2-\!s2-^!sd,8fK!#|7P7u!#8/:S7v!#82:S7w!#3aR!#|7F!s|?!sd%!#IA'!#|75!t}=!#|7F!u~=!#|7O4Q2<fL!zb/x!zbKL!zb+L!zb$!'>Z,!'~:$7y!#|1$!#Uw5!#{{&7yO2S7zO4S7{!#^H2Pf7Q7!#u30!t7$!zE'{!z\&L!z\1{!z\&L!z\0L!z\-L!z\-L!z\-L!z\-!sd%8fL!#u'17|Q!#|$d!w&>!yN+!s[%7o!#uw$7}!#uw%7x!#uwE7}O1eQ!#sv+!t1%!#sv&7s!y+<!w>$Q!#ye4SO2!ut%~!wU0M!wU-!#y_,7~O4S80!we&M!we080!we&M!we0M!we-M!we-M!we-M!we-!sd%8fM!we281Q!#yjB7|!vq%82!vq&81!vqF82!#yjQ!#yO:!#y/:!#~[+!sV2!#xQV!#xF6!#xA@!#x;;?Q2!#k7dD!#8-0!#3dFD!#3d'DO1O1fK!zL,JO2S83O1S84!#k1C84O2S85O4S86!#3g2Hf5Q85!{80D!{8-86!{$&D!{$16!{$&D!{$0D!{$-D!{$-D!{$-D!{$-!sd%8fD!#]X~!#]Xq!#x/17mf0g04kg!#D;$Q!#w|5K!#Dg,B!#Dg'7;O2Q!#DA'1q!s%'!z8&f2!t7&S87Q!s%%!#kg'83Q6C!x2$!#4r%!#wI,0!#vn2!#e|$7DO2!#ko%!#o1$88!#vy97!'z9089!#v|57!'z9$8:!#w#27G!#Q~%S8;Q1gQ7H!s6&!#vg/G!#c`$8<!sC,8;!#vj^!%Zi72ffMQ1@Q7cO1S8=fGfFO!|p+!v9'6[Q8=!v9+FO!#z1&!#o#46!#z1/S8>Q1sfG!#o#'F!#o#+!s`-!vL$6[!sX%?!#n|8!tC$S8@fM!}e'=O2S8AO3S8B!#o/+!sM&CfMQ8AO3O2S8Df!$tI&!vz+8@Q8CO3S8E!sN&S8Ff7!sL&8Bf6!%';3!s4>!#NT^O!%,6-6Rg05eBfLQ7DfFfEO!#7a$J!za-CQ84!wN+D!wN+1!{G7!zr'8>!zZ,8?!zJ,8DQ8FO2Q8B!ykO!y];!xx5m!$$'0sfH!xu+G!xu>m!xu%G!xu36a!#ra%S8HQ1gQ6b!s6&O2S8If9!xR36aQ6bO3!s[+J!xu+8Hf7!xOz!xA37;!#CY&!#?C$S8KQ!'$U%BQ3sQ!&|H-!#?1&@S8L!xg$AQ1pQ8KO!&|~%BS8MQ89!x[9!xO+G!xO-IQ8JO2Q8!&F=A!%fc:sfI!wx+H!wx>y!wx%N!wx4qfOQ6oO3S8O!wx$r!s6&O2S8Pf:!wx4qQ6rO3S8Q!s^+R!xF+8Of8!w{l!}05Q5i!z^9!}9&8?!w>9!w2+PQ8RO2Q8O!w23!|?D!vJ%{fPQ6zO3S8S!vJ$|!s6&O2f;!vG4{Q6|O3S8T!s[+U!vm+8Sf9!vG^!v938MQ8I!ur1`Q1`f0Q8UO2Q8SO2!uX9f<!u,3!#7o$J!#7H$V!#7W%!s5$O3fQ!#Jg2P!#Jg%8WO3!uy/8VfQQ8WO3S8Xf:!u`4S8Y!uc?!uU3!uI-Q1;!x2,!uJ$f8!xl'R!ux5Q1Bf0O2Q8X!uxG7tfRQ7q!+1d$!wc@!tp@BQ1;!w</!tp+!sL%8S!tX%!%?9>f!%?8Af7Q8X!%>p,!tN3B!xd98Y!#Cy0!#LX,0!#LX&!#Ll6!sNB!s:T!t~&6Cg003]S8Z!yn%f0O2S8[Q15!x8'!$1>'cf!y}$\O!$<338\Q!#D/2!#Co-!#C_8f0O3S8]!#C^&f0!#C]&8<!s4+8]!#CN\i2L1n!ub$Li2M2nZ!s2$M!wU34Q8Z!z='!ua-!u}$^O2Q2ffLf0!#?M$!sN'!uk%^!uk'!#4Q'89Q1sfF!#5u'E!#8[38:Q20Q!v~,!#5,&8@fM!v/%_Q1gQ8C!s5%O2!#Br-8E!s<%!#B`+_!#B`Q!v,%!vp[!v_&!z}/S8`ei2N2HZ!{l$Ni2O2HY!s2$Oi2P2HX!s2$Pi2Q1!sI%Qi2R1!sH%Ri2S1!sG%S!uY$!s%$!#Kg'8`!#j]'!s+/12Q!s+$R!s+$SQ!$Cv+!#9h0!z|15u!$Jr$8aO2S8b!{$4a!#DZ%@!#DZ&S8c!$D86u!#I,0d!$D;6u!sB%e!{\48fGQ76O3S8f!{]$9!s6&O2S8g!#8N+78Q79O3!sS+hO2Q8!+^On!#@W:!{l16J!%Cy$8iO2S8jQ2ffHQ5vfBfAO4S8!'Pz'!v_%i!v_&A!v_,l!#Fl6J!v_1mQ1sfB!|@+!%Fy+4S8n!sc-!#Ax$J!s[%o!#>T25|!$yn%S8pQ1gQ5}!s6&O2S8!#Ym&B!#Ymc6!#30&!#eV6P!$Zl$!%:N/PQ6z!$<I%IO1!#?k%fIO!$<IT8r!ug,!$<I&NO3S8s!#ZJ$7]O2O2S8t!#~R%K!$=m%OQ2P!#IY$!#fK&\Q2~Q6cQ6m!xS$m!$;y%6^!%9~+dQ6eQ6fQ6gQ!$jwR!$4^~!$4^%S8u!#YJA!vH&!%s9'|Q5}O3!y9+v!y#o!#_b@!wV&N!wV4!wS+6bO3S8w!s7-c!wIb!#]j~!#]j%S8x!wIAS8!'HE&8p!w4a!{_+!{A6!$<G$!$F3/!zg~!zgVz!#a3C!tn?!s4<!#8LQ!v]$35fFfEfC!$&H'8jQ!#7j'!#7Q-8mQ!#6x'!#6h-!#6F;!$81I8r!vF+2!vF3{!|c/!#5>'1CQ!#55$3!#55'|Q38fKfG!$L=%!$4q'!y&-9!y&R!}x2!#f6-!sL,!$<G~!$<G4!#4PA!$<GN!%#0F8|Q6!$Ou&!#4X48wQ6c!#4?~!#4??!$<>h8}!#4<B!#41?!z]98|Q3;!zKB<!zK~!zK~!zK%!$<>~!$<>4!#4LavQ8y!#9`D!|OG3>!|D&!tw/!$<>~!$<>^8~!wNq@!wNf}Q!tdl!$<>\!#[e1f1Q7dQ7gQ7!'pM%Q!#P|1!#[_%=Q8ZQ!#XN76yf1O2S90!#XN490!#Lk%!%+X$9!$m^:6y!#Lk/9!so-8N!#P<26qfOf0O3S93!#g;&!#Xr,Q!s4+93!#P$\!#Uf$!#Xg76\!#Xg56yf0O2S94!#Xg$Of0f8fH!#Xg194Q9!#uM192!&Qt0!#jD4!#j4$!#Xg46{fP!u|%5!#fm&!#Xg5T!s<%!#Xg'95!#Xg~!#XgF!#WaFS9!$Af31Q!#LKC!t4%i2T6Hfixe!%B^$Tf@!$Av:!{Q;!#gg'WO2S97O1S98!{c<!sP%ZO2S99!{m%:!{m6!%iD&S!{m%;!{m:99!{m1<!#Y;599!sB%=!{}3!#j;$!t0&>fZ!y3%!$vR,!sA&@!sA%O!#~h,9>Q9@O3!s?+9?!|Hx!vw+XO2S9AO1S9B!|Z69!&#:$9C!|Z%Zf0g026:S9Df!&0Z$:f9f8O6S9EfS!|q3CQ!v|&!|q,<Q1sQ9E!|r+S!|r49=!|r9!vq%T!vV%Ff[!vq%G!vq,!sA&H!sA%O2S9I!#~j49FQ9HO3!se'J!}C,G!}C~!}CnK!#>u'!|?BYO2S9LO1S9M!|?B\O2S9N!|?%O!|?6O!|?&U!w#%P!|?;N!|?1Q!|?7N!sB%R!|?9!t0&Sf\!we%T!xL,!sA&U!sA%O2S9V!xD-SQ9UO3!s]'WO2Q9T!|EnS9X!|H099O1S9Y!|>7N!|>%ZO2S9[Q2ff\f0Q9Df?f8!|@'O6S9\fU!|<3ZQ!vy%S9]!|?-Q!|?$\!|?+U!|?5R!|??V!vV%^f]!v:%_!vq,!sA&`!sA%O2S9a!|?6^Q9`O3!se'b!|?,!#lEfS9c!|B~!|B'd!x',!#HB'1!#H7+6!#H7+4!#H7+!#E2&!%R'$8O2S9e!sZ,5Q2<fN!#M:+S9!&D&&2Gf7!#eL2W!#{U2VO2S9g!s_%hO4S9i!#ei%S9j!#el%WQ9h!#el%PO1!s5$O3fP!#elU9!#i{'!#el&8fUO3!%Js7U!tx3TO!#}O$9lO4S9m!$Uf+9n!#PW%RfUQ9l!$AD/N!yp%o!z#&!s5&p!t;&9mQ2!&/w&!sA&q!t<&UO2S9r!|W$r!#fq%9l!#fq'!$Ag$!sY&s!$Aj%!s5&t!$Am%!s5&u!$Ap%!s5&v!$As%!s5&wO8fN!#_l~!#_lS!{<,12Tf5!#8,;!#=;$!#7s=[O2S9x!#7s$y!#7s5y!#7s%!#;t%z!#7s:x!#7s0{!#7s6x!sB%|!#7s+9IQ9JO2Q9G!#@Cw!#:i$1!#6q1x!#6q$}!#@1$[!#6n$>Q1v!%^1$9~!#@7&O6S:0fT!#6w2}Q!u}&!#6t+{Q1sQ:0!#6t'T!#6t4|!#6t29V!#6<'9W!#5}+T!#?>~!#?>k:!#5f+!z7:Y!z7B]O2S:2!z7$:3!z75:3!z7&!#9l$:4!z7::2!z70:5!z76:2!sB%6!z7-aQ9bO2Q9_!#>5n:7!#>50xO1S:8!zB6:2!zB$:9O2S::Q2ff]!zE%@Q9~!#>8&O6S:;fV!z=2:9Q!v'%S:<!z@,:5!z@$;!z@+V!z@4:6!#>6>W!w,%=f^f0O3S:>!#>6+!sA&?!sA%O2S:@!#>64:=Q:?O3!se'A!{7+:>!#>6f:B!{:~!{:'C!#>6/!#=O$1!#>'+5!#>'+!vr'!#>'$!x4$D!#>_/<fO!#>',:!&,v&2Gf8!#<12X!#<1%98O2S:FO4S:G!#=t&:H!#=t%XQ:F!#=t%QO1!s5$O3fQ!#=tU:!+I0'!#=t&9fV!#=t$6!ti3V!#=t+9r!u@%JO4S:K!#=m+:L!#=m%SfVQ:J!#=m/O!yO%M!y^&!s5&N!t4&:K!#=m+!sA&OQ9gQ1Q!s+$AQ14Q:J!#=c1!sO&P!#=c%!s5&Q!#=c%!s5&R!#=c%!s5&S!#=c%!s5&TO8fO!#=c~!#=c=!#=KB!#JV-!#JN-!#J90Q9~Q2L!#J;':U!#J;,!#J'4:U!#J'7!#Gp/!#cT>1!|`^V!|L+Q!#8t7:!#Z;B^O2S:W!#8t$X!#8t5X!#8t%!#4R%Y!#8t:W!#8t0Z!#8t6W!sB%[!#8t+:@Q:AO2Q:>!#8to\!#8t0NO1S:]!#8t6W!#8t$!u{$_Q2ff^!xp%A!xp&>f8f<O6S:`fW!#8u2^Q!v+%S:a!#8u,Z!y$$`!y$+W!#8u4[!#8u>X!w-%bf_!#86$c!#8u+!sA&d!sA%O2S:e!#8u5bQ:dO3!se'f!#8u+c!#8ugg!{;~!{;'h!#P,0!#q$2!vU'!#8j$:O2S:!%4%,7Q2<fP!#8j-j!sV'Gf9!#7#2Y!#8j&BO2S:kO4S:l!#8j'm!#8j%YQ:k!#8j%RO1!s5$O3fR!#8jV!$9S'!#8j&:fWO3Q9jO2S:o!#88%T!#Pz%!#88,P!xj%!%rz&!s5&!%s:&9i!#88+!sA&rQ97Q1Q!s+$!#Nu$h!#881!sO&!#Nu&!s5&!#Nu&!s5&!#Nu&!s5&!#Nu&!s5&wO8fP!#88~!#7x14!#5>5!#DA-!#D9-!#C|3Q2L!'>S$27O1!#D'$x!#D',!#Cs5x!#Cs7!#A`/!{i{y!{U+Q!#7~8]!#7~A_O2S:z!#7~${!#7~5{!#7~%!#3[%|!#7~:z!#7~0}!#7~6z!sB%~!#7~,eQ:fO2Q:c!#7~n;0!#7~/:2O1S;1!#7~6zf0O2S;2O2S;3Q2ff_!xv%B!xv&?!xv+8O6S;4fX!#8+1;2Q!v2%S;5!y--}Q1sQ;!,<[+X!#8+4~!#8+>Y!w4$;6f`f0O3S;7!#8++!sA&8!sA%O2S;9!#8+4;6Q;8O3!se':!#8+';7!#8+f;;!{A~!{A&;<!#8+08Q!$I|,!#7y$;O2S;=!#7y+8Q2<fQ!#7y,;!+S_&2Gf:!#7y2!$VQ%Q9MO2S;?O4S;@!$GF0ZQ;?!#7v%SO1!s5$O3!#p<$!#7vQ;A!xS,!#7v$;fXO3Q:HO2S;B!#7v%U!#J|%!#7v,Q!x\%!'I_&!s5&D!#I0&G!#7v+!sA&EQ9AQ1Q!s+$!#I0$F!#7v1!sO&F!#7v%!s5&G!#7v%!s5&H!#7v%!s5&I!#7v%!s5&JO8fQ!#7vi!#7^C!#C',!#B{-!#Bf8!}f'!s-$8O1S;KO6S;L!#Bu,!#Be4;L!#Be7!#@R~!#@R&;MQ:i!#6#&!$RP0!%6r,9Q2<fR!{?/N!{?,;!{?3[!{?'YO2S;O!$O\2[Q;O!{<&TO1!s5$O3!#_C$!{<S!+X03<fYO3Q:mO2S;Q!{<&V!#AN%!{<-R!y]%R!{<&!s5&!,5}&:l!{<,!sA&TQ9L!{<$L!{<'k!{<2!sO&U!{<&!s5&V!{<&!s5&W!{<&!s5&X!{<&!s5&YO8fR!%2}1;Z!{?D!xa$!wt-Q1!#x,9:WO1S;[!#=#AaO2S;\f!tK$]!#=#4;]!#=#%Z!u'%^!#=#9;\!#=#/;_!#=#5;!sB&`!#w{8!t0&afa!#9<$b!#9{+!sA&c!sA%O2S;d!#9s,aQ;cO3!s]'eO2Q;b!#=vof!#=v0zO1S;g!#=v5;\!#=v$hO2S;iQ2ffa!#36$D!#36%8!#36'!#3-$jfZ!#=w2hQ!w&%S;k!#3>+;_Q1sQ;j!#3>'Z!#=w3;`!#=w>[!v_%lfb!vC%!-#k,!sA&n!sA%O2S;o!#=w5lQ;nO3!se'p!#=w+m!#=wgq!#5Q~!#5Q%r!#`t8<!$,2,2S;!&qU,!%L#3\!#5@%:8O2S;t!#5@2\Q;t!#5@%UO1!s5$O3!#ZA$!#5@P!#:D0!#H<<!#E;$!~;>`O2S;u!~;%v!~;6v!~;&!#Ck%w!~;;!$ff0;x!~;7!$ff$;y!~;,;9Q;:O2Q;7!}Dpz!x6,!#54$!}<3u!}<%{O2S;|Q2ff`!}<%C!}<%Q2L!}=2}fY!}=3{Q!v+%S;~!}=-x!}=$}!}=+Y!}=5y!}=3;d!|]+;e!|F,b!|Fg<0!|F~!|F%!w0'N!s`$S<1!%Ek%;s!%EkE<1!%,]&TS<2Q!&F$%!#:Q<;\O!{9CdO2S<3!{9$<4!{95<4!{9&]!{9$<5!{9:<3!{90<6!{96<3!sB%7!#:N8!t0&8fdf!v8$9!#6R+!sA&:!sA%O!$<d,<8Q<:O3!s?+<9!$<d~4fbO2S<;O!#QD6<3!|6$<<!#{V$d!|3%G!|3'HQ1mf9f8O3S<=!|?1<>f]!|?2<<Q!w2&!|<+<6Q1sQ<>!|<+]!|<4<7!#:S>^!vd%?fe!w#%@!w#,!sA&A!sA%!$F~0!w/&?Q<AO3!sG%!},+<@!#|Tp!#:Jy<BQ2!&#R%f2f!%IQ+!#:$']!#:$&]O2!#9}+1!#IN9<Q2uf_!sY&;[O2S<C!#:G%XO1f_Q<CO3!#Vj$!#;O'<D!#:J3!#ER+!#<4%!s~$^!s~'!s\$E!s~&WO1f^Q<EO3!#Ly$!#;G+!x9$F!#3L%<D!#3LFF!%R9<!#3c$!s+$!&KS/!#<F$!%QJ1f!yK$GQ;B!vI?}fW!#T9%OQ2P!$GN$!wF&;@!#JI+!$H$$<HQ99Q1Q!s+$A!u~$?!#JI1!sO&!'ua&!s5&!'ua&!s5&!'ua&!s5&!'ua&!s5&MO8fS!#JI1<N!wgD;!&W=%<O!w5'N!w5GO!%VHP!wI%Q!&Q:$!#@9;g!#7~;<;!#7t$P!#7t5!'pm&!#E{$<Q!#7t:;!#7t0R!#7t6;!sB%S!#@/,oQ;pO2Q;m!#7'z;u!#6y8;!#6y$T!#6y$b!#6y$E!#JD%B!#6l'2HQ28!#7'$O6S<Uf[!#6u2TQ!v3&!#6u+RQ1sQ<!#xK+[!#6u4S!#6u>\!w2%Vfc!#6u$W!#6u+!sA&X!sA%!#6u7VQ<XO3!sG%!#6u+W!#6u~!#6uj!&WI&!#3U$!&Y=0<Y!#3X80O1!{f'!&YG+!{k5!#PQ-!#PI-!#P47A!xf$7!xf%f?O6S<Z!#P7,!#P#4<Z!#P#7!#Ml~!#Ml%!vQ1!&\00<[!vQ4F!vQ1!#D>:!#IY:!#ID4<!&~?$>O6S<\!#I<,!#I+4<\!#I+7!#Gh~!#Gh&!vB0!&d`0<]!ymD6Q6V!vB7!#n3,!#n'-!#mn12HQ26!y`&!vH$f=O6S<^!#mp,!#m`4<^!#m`7!#kM/!#5mF!vJc!&ab0<_!vJB!}m-!%hAg!+oK$6Q!$bw7x!$bwG!uL$!$bm=!$Y]'!$PJ`!$P@09f!#iu'!%0V8!$Mi%N!$Mi09o!#}M&mQ9p!#EJ'9mQ9qO3Q9sQ9tQ9uQ9vQ!$LGR0!$LG~!$LG8!$E?'!$=4U!$=&0:E!vmB!$:i%N!$:i0:M!#h-&KQ:N!vm+:KQ:OO3Q:PQ:QQ:RQ:SQ!$9QR0!$9Q|!$6x'!$-lJ!$-b0:j!vJC!$+{$N!$+{0:!$Ta'iQ:q!z9,iQ:rO3Q:sQ:tQ:uQ:vQ!$'cR0!$'cd!$%+'!#xr?!#xh0;>!v#B!#w+%N!#w+0;C!y='GQ;D!yK,GQ;EO3Q;FQ;GQ;HQ;IQ!#ulR0!#ulL!#s+J;N!u[C!#qK$N!#qK0;!-dx&:lQ;S!u[,lQ;TO3Q;UQ;VQ;WQ;XQ!#p37<`!u^D0!#p3/!#fy9;!'`4;!v/18Q!#]R'<B!#:@0!#Q&H!#Q#AN!#Q#3!#P|'9@!v=+;@Q<HO3Q<IQ<JQ<KQ<LQ!#P#8aQ!#P#B<`!#P#%b!#P#&a!#P#Fb!#P#W!#GaD!#DXD!#A^D!#>\~!#>\Tz!#>\~!#>\U!$eq'!$d|5!%C~$NO1!s8$O3!$c8~!$c8e!#=oa!$Q}'!$Q75!v$%OO1!s8$O3!$OU~!$OUM!#=&V!$Bp'!$B\5!u]%!$l[/!$@z~!$@z2!#<=K!$44'!$3x5!u:%!$Wy/!$2>v!#;P?!$,f'!$,R5!tn%!$G}/!#7L1cQ!$'pJ!#c8O!tG%!$8N/!tG2d!#8mDc!#8m%e!#8m&d!#8mFe!#8m~!#8m~!#8mzO6!%|y+!y@%35fEfDfB!%>P+bQ2ffGQ75fAf@O4S<!$x-&8c!#TE+8dQ1sfA!#TD'!'2z+4S<!&k;&8e!sW-!&X\&A!#8~+!%PmN!s1+2Q2<!&/f,2S<!-At&!%`D6OQ6o!$%L2OQ6o!#m'%HO1!%|R%!%;,$!}c=!wr$!$%L3!}j&2!}j1S<!&gp;!%`j&MO3S<j!$'Z7MQ8AO4S<k!&v5$<lO2O2S<mQ38fJfF!sF&!uD&}fJ!s7$Q!%Ry'FO1!&1C%fF!#40AQ!#EC0!u6+!#9;i!%RyWh!y=:!xk+!yHL<h!wf202!#J&01CQ<mQ2EfJfFQ8=!y8+N!vr-2PQ8!#pz&<k!&5D$<n!#q#%!&5{$<o!#pe%!s5&p!#pe%!s5&q!#pe%!s5&r!#pe%!s5&s!#pe%!s5&tO8!w|D!s4-!%T$~!%T$H<u!x#'f!~>V!|6:<mQ3;!{RB<!{R~!{R~!{R%!%T$~!%T$4!#8-3!#7x:!#7_8!}HA!%jmN!}H-!#TL81CQ!#5k$2Q!#5M$!}F:<n!}I,<oO3Q<pQ<qQ<rQ<sQ!|S~!|S4!&IZh!v~D!#5SF3>!v~&!uP/!%W}~!%W}^<v!{Kq@!{Ke<uQ!tdl!~>O!#FW%wQ!&@<-<w!&@<'!#F#82!#DO&!&O[%!sL1f0f2O2!sL$K!#FY,!'I,%!sR46!sR&D!#GA3!#pF&!&2m&1!$$P';!$%,$!-A-2!&#a6!sV+3xQ!,cM2!#LM+!&R>$!#Es&3x!v6&x!v61x!v6+!t`4B!t`RB!t`G!wD7!v&9;Q1!v&O1xQ!/#x?e!&B'%5!#H1'!#4}+!&L>'!ux7!tVNB!tVG!ux?C!vg,!-{y'3v!s_Dg05fdf8f7f6!#L/$Q!/mP$O7!ty1g05hFf9!sP/f2O8!tn1!{@-F!s+$:i2U3off!s3$Ui2V2fd!s2$Vi2W5flags!s5$Wi2X4pro!'Yi$Xi2Y3len!s3$Yi2Z4addr!s4$Zo").
Qed.

Lemma mmap_safe_noreserve : forall addr len prot flags fd off h,
  mmap_safe_b addr len prot flags fd off h = true -> mmap_noreserve_b flags = false.
Proof.
  intros. unfold mmap_safe_b in H. destruct (mmap_noreserve_b flags); [discriminate|reflexivity].
Qed.

Lemma strip_id : forall eff, eff_copyins eff = [] -> strip eff = eff.
Proof. intros [r ws zs us cs ci] H. cbn in H. subst. reflexivity. Qed.

Lemma mm_facts : forall ms mo n i x8 (chk : resp -> check_result),
  node_input n = Some i ->
  (forall eff mo' evs, nstep n mo eff mo' evs <-> (evs = [] /\ syscall_spec i mo (Ok eff mo' evs))) ->
  ms_svc_pending ms = Some x8 -> minv mo -> m_halted mo = None ->
  (forall eff, check_syscall (sys_input segs ms x8) eff mo = chk eff) ->
  (forall eff, check_syscall i eff mo = chk eff) ->
  (forall eff, chk eff <> CheckUnmodeled) ->
  (forall eff mo' evs, chk eff = CheckOk mo' evs -> vm_only mo mo' /\ evs = [] /\ eff_copyins eff = []) ->
  node_facts segs ms mo n.
Proof.
  intros ms mo n i x8 chk Hi Hn Hsvc Hminv Hh Hc1 Hc2 Hnu Hshape.
  exists x8. split; [exact Hsvc|]. split; [|split; [|split]].
  - intros eff mo' evs Hsp. apply check_syscall_ok_iff in Hsp. rewrite Hc1 in Hsp.
    destruct (Hshape _ _ _ Hsp) as (_ & -> & Hci). rewrite (strip_id _ Hci).
    apply Hn. split; [reflexivity|]. apply check_syscall_ok_iff. rewrite Hc2. exact Hsp.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> Hsp]. apply check_syscall_ok_iff in Hsp. rewrite Hc2 in Hsp.
    destruct (Hshape _ _ _ Hsp) as (_ & _ & Hci). exists rsp. split; [apply strip_id; exact Hci|].
    apply check_syscall_ok_iff. rewrite Hc1. exact Hsp.
  - intros Hsp. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hsp. rewrite Hc1 in Hsp.
    exact (Hnu _ Hsp).
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> Hsp]. apply check_syscall_ok_iff in Hsp. rewrite Hc2 in Hsp.
    destruct (Hshape _ _ _ Hsp) as (Hv & _ & _). split.
    + destruct Hv as (_ & _ & -> & _). exact Hh.
    + eapply minv_vm_only; eassumption.
Qed.

Lemma brk_facts : forall ms mo req,
  at_node segs (NBrk req) ms -> minv mo -> m_halted mo = None -> nsafe (NBrk req) mo -> node_facts segs ms mo (NBrk req).
Proof.
  intros ms mo req (Hsvc & Ha0) Hminv Hh _.
  eapply (mm_facts ms mo (NBrk req) _ _ (fun eff => check_brk (Z_to_bv 64 req) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh | | | |].
  - intros eff. dispatch check_syscall_brk. rewrite Ha0. reflexivity.
  - intros eff. dispatch_pure check_syscall_brk. reflexivity.
  - intros [r ws zs us cs ci]. unfold check_brk. destruct ws; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate]. destruct (_ && _); discriminate.
  - intros eff mo' evs. apply check_brk_shape.
Qed.

Lemma mmap_facts : forall ms mo addr len prot flags,
  at_node segs (NMmap addr len prot flags) ms -> minv mo -> m_halted mo = None -> nsafe (NMmap addr len prot flags) mo ->
  node_facts segs ms mo (NMmap addr len prot flags).
Proof.
  intros ms mo addr len prot flags (Hsvc & Ha0 & Ha1 & Ha2 & Ha3 & Ha4 & Ha5) Hminv Hh Hsafe.
  pose proof (mmap_safe_noreserve _ _ _ _ _ _ _ (proj1 Hsafe)) as Hnr.
  eapply (mm_facts ms mo (NMmap addr len prot flags) _ _
            (fun eff => check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                                   (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh | | | |].
  - intros eff. dispatch check_syscall_mmap. rewrite Ha0, Ha1, Ha2, Ha3, Ha4, Ha5. reflexivity.
  - intros eff. dispatch_pure check_syscall_mmap. reflexivity.
  - intros eff. exact (mmap_safe_no_unmodeled _ _ _ _ _ _ eff mo (proj2 Hsafe) (proj1 Hsafe)).
  - intros eff mo' evs. apply check_mmap_shape. exact Hnr.
Qed.
Lemma munmap_facts : forall ms mo addr len,
  at_node segs (NMunmap addr len) ms -> minv mo -> m_halted mo = None -> nsafe (NMunmap addr len) mo ->
  node_facts segs ms mo (NMunmap addr len).
Proof.
  intros ms mo addr len (Hsvc & Ha0 & Ha1) Hminv Hh Hsafe.
  eapply (mm_facts ms mo (NMunmap addr len) _ _
            (fun eff => check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh | | | |].
  - intros eff. dispatch check_syscall_munmap. rewrite Ha0, Ha1. reflexivity.
  - intros eff. dispatch_pure check_syscall_munmap. reflexivity.
  - intros eff. apply munmap_safe_no_unmodeled. exact Hsafe.
  - intros eff mo' evs. apply check_munmap_shape.
Qed.

Lemma mprotect_facts : forall ms mo addr len prot,
  at_node segs (NMprotect addr len prot) ms -> minv mo -> m_halted mo = None -> nsafe (NMprotect addr len prot) mo ->
  node_facts segs ms mo (NMprotect addr len prot).
Proof.
  intros ms mo addr len prot (Hsvc & Ha0 & Ha1 & Ha2) Hminv Hh [Hsafe Hv].
  eapply (mm_facts ms mo (NMprotect addr len prot) _ _
            (fun eff => check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh | | | |].
  - intros eff. dispatch check_syscall_mprotect. rewrite Ha0, Ha1, Ha2. reflexivity.
  - intros eff. dispatch_pure check_syscall_mprotect. reflexivity.
  - intros eff. apply mprotect_safe_no_unmodeled; [exact Hsafe | exact Hv].
  - intros eff mo' evs. apply check_mprotect_shape.
Qed.
End PerNode5.

Lemma nstep_brk_iff : forall req mo eff mo' evs,
  nstep (NBrk req) mo eff mo' evs <-> check_brk (Z_to_bv 64 req) eff mo = CheckOk mo' evs.
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_brk.
  split; [tauto|]. intros H. split; [exact (proj1 (proj2 (check_brk_shape _ _ _ _ _ H)))| exact H].
Qed.

Lemma nstep_mmap_iff : forall addr len prot flags mo eff mo' evs,
  mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  nstep (NMmap addr len prot flags) mo eff mo' evs <->
  check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
             (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo = CheckOk mo' evs.
Proof.
  intros until evs; intros Hnr. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mmap.
  split; [tauto|]. intros H. split; [exact (proj1 (proj2 (check_mmap_shape _ _ _ _ _ _ _ _ _ _ Hnr H)))| exact H].
Qed.

Lemma nstep_mmap_spec : forall addr len prot flags mo eff mo' evs,
  nstep (NMmap addr len prot flags) mo eff mo' evs <->
  (evs = [] /\ mmap_spec (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                         (Z_to_bv 64 (-1)) (Z_to_bv 64 0)
                         (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags; Z_to_bv 64 (-1); Z_to_bv 64 0])
                         mo (Ok eff mo' evs)).
Proof.
  intros. cbn [nstep node_input]. rewrite syscall_spec_222 by reflexivity. reflexivity.
Qed.

Lemma nstep_brk_spec : forall req mo eff mo' evs,
  nstep (NBrk req) mo eff mo' evs <->
  (evs = [] /\ brk_spec (Z_to_bv 64 req) (pure_input 214 [Z_to_bv 64 req]) mo (Ok eff mo' evs)).
Proof.
  intros. cbn [nstep node_input]. rewrite syscall_spec_214 by reflexivity. reflexivity.
Qed.

Lemma nstep_munmap_iff : forall addr len mo eff mo' evs,
  nstep (NMunmap addr len) mo eff mo' evs <->
  check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo = CheckOk mo' evs.
  (* no filter conjunct in this fork (its nstep has none) *)
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_munmap.
  split; [tauto|]. intros H. split; [exact (proj1 (proj2 (check_munmap_shape _ _ _ _ _ _ H)))| exact H].
Qed.
Lemma nstep_munmap_spec : forall addr len mo eff mo' evs,
  nstep (NMunmap addr len) mo eff mo' evs <->
  (evs = [] /\ munmap_spec (Z_to_bv 64 addr) (Z_to_bv 64 len) (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len]) mo (Ok eff mo' evs)).
Proof.
  intros. cbn [nstep node_input]. rewrite syscall_spec_215 by reflexivity. reflexivity.
Qed.

Lemma nstep_mprotect_iff : forall addr len prot mo eff mo' evs,
  nstep (NMprotect addr len prot) mo eff mo' evs <->
  check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo = CheckOk mo' evs.
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mprotect.
  split; [tauto|]. intros H. split; [exact (proj1 (proj2 (check_mprotect_shape _ _ _ _ _ _ _ H)))| exact H].
Qed.

Lemma nstep_mprotect_spec : forall addr len prot mo eff mo' evs,
  nstep (NMprotect addr len prot) mo eff mo' evs <->
  (evs = [] /\ mprotect_spec (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot)
                             (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot]) mo (Ok eff mo' evs)).
Proof.
  intros. cbn [nstep node_input]. rewrite syscall_spec_226 by reflexivity. reflexivity.
Qed.

Lemma nstep_mm_vm_only : forall n mo eff mo' evs,
  match n with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
             | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
  nstep n mo eff mo' evs -> vm_only mo mo' /\ evs = [] /\ eff_copyins eff = [].
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "##R<p%1p'2g05iLS10g01nIS11g02DVS12Q11g0000S13g0280S14O1Q10p-0f4g019iS15Q!s%4g0141S16g0085S17g00MoS18g0529S19g008lS1:g001SS1;g0021S1<Q!s%1g002VS1=O1O1O1S1>!s/%O1S1?f0O2O1g00Z<S1@O3S1AQ16Q16i201ni212fdi224bufsi234pathi243bufi255counti263reqi274codei284addri293leni2:4proti2;5flagsn01120000;20121122101233!s3%412510121!sC&60010127101264012812912:12!se$81293!s<,g02L8S1Bf5f4f3f2f1O5Q10!w1&0Q!w+7!uf$!ul&!tj~:Q1Bf1f7f6f5f4O5g007ZS1Cg05jiS1Df8f6O2Q1CQ17Q13Q14O1f5g00T4S1E!s5$O3!sB%g000Pg0010S1FQ1?!x/$BoO2S1GO1S1Hg05lGS1If7O1Q1EQ!s=%JO3O2O2i2<1HpB112<i2=2Hn!s2$=f6g003]S1K!tL$3Q1FQ1;Q!yD'S1LO1!vL$Bg04MJ!vz$2f:f9f8f7O5g01:bS1M!u7$Df;f9!uC48Q!u>1HQ1If:O1Q!th'f1O2S1NpB012<!s+$=!s+$2!s+$1f1f0O2Q1L!tU'2TKf1O1f8!vt%O5Q!tN+9f7!tN46!tN78!tN-S1O!tQ%P!tQ43f0O1Q1K!s%'!tO%3e2!y|&3f<f;f:f9!tS/=f;!tS4:!tS7<!u{2!tM45!s+$4!u~&2!v$$3!tW-5mA!v$3!u:51!u:/!s^&n^!x73Q!wG66!wG1!wD&0]!{2%f3!uk/7f5!uk44!uk76!uk>!tq-60;!xS6Of0!vE67!uX+6!sb%1XS1Q!se3KQ11Q12!s+$!to%!t}$BQ1Qf4O1!x@%f0O5Q17g05>^S1Rg0635S1SQ1:Q1?f5O2S1Tf3f4O3g05E9S1U!vg%S1VO3pB1000S1W!ud$RQ!s^+4O2S1Xf2f3O3Q1U!vo%S1YO3!tN&5O1!#4h+S1Z!sp%Q1Z!sp36O2S1[f4f5!sp%3f!{#$\!tK'g064:!sq'f0O5f1n20010!s#$!#5;$000i2>3evs!v\$>i2?3mo'!s3$?i2@3eff!s3$@i2A2mo!s2$A!y$%!ve9WpB112>!s+$?!s+$@!s+$A!s+$6f0f3!z$'f1O6!uK33O2S1]f9f:!uK%8f7O2O3g065^Q1Xf:f;!sc$0O6pB212<i2B2H0!s2$B!zt5!}j2KQ1A!y,%7DS1^!w-+4f>f=f<f;!y3&!s%+!uU47Q18Q19Q1XO1Q!#;u$_!yR'^!yy+4!#9r-7Q1Rg05hFS1`!u\&9O2S1a!s3&8O2S1b!s3&7O2S1cQ1[!s6%g00kdQ1=O!yn$d!s;+BQO2S1e!xk$8Q!xb,S1f!vp'`Q1bQ!sq&TQ1dQ1e!zl$8Q1V!z'&^!wN&6O4!#;u&O5S1g!z1'g!sr-!tl$:O2Q1a!t#'!sy$5f6O8Q1U!~c$2!z:-8a!v,'!zB-9f1n211!zB$1!zB,pB!s+&!yP$0!yP$0!yP$!z,+;!s+$:!s+$9!s+$8!wqB_Q1f!t\%!zQ@;!s+$:!s+$9!s+$8f0!u,+@f?!y2$2f1O:!v,-!vs%XQ1]!u~&?f@!u~%>f=!zp&:F!wF-X!sN&@fA!sy$3f0O<!{%%!z{:!uh6!vf+4!ul'!#5<%;mS1h!#7n4!v8:!zm%hf5f4O2!#5C/!zi$6=JS1i!u/%!yI$4Q!#5%-j!u}'i!uO%f2f3O4Q!#4q'h!{i$2!#4s-k!yh'k!sb-cQ!#4l%4Q!#4c/>R!yI06!#4e8!yC@!y72!uw4j!y$@!xt,4f!#=l'f1O7!u3-XQ1]f;f<O4Q1Uf:f9!xb&@9!v3&<f=!s_$0O7!xT@!xH'!#<G%K!xG2AbS1l!#?H6K!xLBl!#E<%3!xN6C?S1m!zZ+!xQ$5!xQ0n!u`'m!z}+!xT$5!xT,l!#5A%3!xV/o!xV'o!sg-b!xY-5!xY1DM!~~27!~~<!x[=!~r;!v74n!xd@!~`3!te%!#8f%f1O8!uI-!~Y&f=f>O5Q1Uf<f;!xo&F6!vQ,>f?!se$0O8!xr@!~B1!#Cb%!#KO%10;21!#KO%112331!#KO+1121!sC&601111271112641!#KO/!s4&3!s<,!z+%!tV4!w$;0o").
Qed.

(* the two lemmas take the decline as a premise, as the source's do
   (projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v); a NULL-hint caller discharges it with [place_declined_b_null]. *)
Lemma nsafe_mmap_rw : forall addr len mo,
  place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
    (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false ->
  nsafe (NMmap addr len (PROT_READ + PROT_WRITE) (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof.
  intros addr len mo Hdecl. cbn [nsafe]. split; [|intros _; exact Hdecl].
  unfold mmap_safe_b. destruct (w_is0 (Z_to_bv 64 len)); reflexivity.
Qed.

Lemma nsafe_mmap_none : forall addr len mo,
  place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
    (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false ->
  nsafe (NMmap addr len PROT_NONE (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof.
  intros addr len mo Hdecl. cbn [nsafe]. split; [|intros _; exact Hdecl].
  unfold mmap_safe_b. destruct (w_is0 (Z_to_bv 64 len)); reflexivity.
Qed.

(* the NULL-hint forms, which is what zlib's and musl's calls are. *)
Lemma alloc_fd_range : forall mo,
  minv mo -> fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  3 <= bv_unsigned (alloc_fd (m_fds mo)) <= 4096.
Proof.
  intros mo (M0 & M1 & M2 & _) Hfree. pose proof (alloc_fd_le (m_fds mo)) as Hle.
  set (fd := alloc_fd (m_fds mo)) in *.
  assert (H : forall z e, fd_lookup (m_fds mo) (Z_to_bv 64 z) = Some e -> 0 <= z < 2^64 -> bv_unsigned fd <> z).
  { intros z e Hz Hr E. rewrite <- (Z_to_bv_bv_unsigned fd), E in Hfree. congruence. }
  pose proof (H 0 _ M0 ltac:(lia)). pose proof (H 1 _ M1 ltac:(lia)). pose proof (H 2 _ M2 ltac:(lia)).
  pose proof (bv_unsigned_in_range 64 fd). lia.
Qed.

Definition no_noreserve (n : node) : Prop :=
  match n with NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => True end.

Lemma minv_preserved_gen : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> no_noreserve n -> nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh Hsafe H.
  assert (Hor : forall ent, open_result mo ent eff mo' ->
            match ent with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end ->
            m_halted mo' = None /\ minv mo').
  { intros ent [(e & _ & _ & ->) | (Hlk & _ & ->)] Hent; [auto|].
    split; [exact Hh|]. apply minv_open_insert; assumption. }
  assert (Hmm : forall n', match n' with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
                          | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
                nstep n' mo eff mo' evs -> m_halted mo' = None /\ minv mo').
  { intros n' Hn' H'. destruct (nstep_mm_vm_only n' mo eff mo' evs Hn' H') as [Hv _].
    split; [destruct Hv as (_ & _ & -> & _); exact Hh | eapply minv_vm_only; eassumption]. }
  destruct n; cbn [nstep] in H.
  - destruct H as (-> & _); auto.
  - destruct H as [_ H].
    destruct (path_max <=? length path)%nat. { destruct H as [_ ->]; auto. }
    destruct path as [|c path']. { destruct H as [_ ->]; auto. }
    destruct (path_eqb (c :: path') dot_path). { exact (Hor FdDir H I). }
    destruct (fs_lookup (m_fs mo) (c :: path')) eqn:E.
    + apply (Hor _ H). cbn. congruence.
    + destruct H as [_ ->]; auto.
  - destruct H as [_ H].
    (* the source's case split (14 fd kinds); nstep NRead has no position arm in the linux-process-semantics model *)
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off| |s|pi pw|rd wr| |si sside sst|ectx|fam|ai aaf]|] eqn:Hlk; try contradiction.
    + destruct (fs_lookup (m_fs mo) p); [|contradiction]. destruct H as [_ ->].
      split; [exact Hh|]. eapply minv_update_file; eassumption.
    + destruct H as [_ ->]. auto.
    + destruct H as [_ ->]. auto.
  - destruct H as (_ & Hfd & H). destruct (fd_lookup _ _); destruct H as [_ ->]; [|auto].
    split; [exact Hh|]. apply minv_remove; assumption.
  - destruct H as (_ & _ & ->); auto.
  - destruct H as (_ & t & _ & Ht). destruct (m_tid mo); destruct Ht as [Hr ->]; auto.
    split; [exact Hh|]. apply minv_with_tid; assumption.
  - destruct H.
  - apply (Hmm (NBrk req) I). cbn [nstep]. exact H.
  - apply (Hmm (NMmap addr len prot flags)); [| cbn [nstep]; exact H]. exact Hsafe.
  - apply (Hmm (NMunmap addr len) I). cbn [nstep]. exact H.
  - apply (Hmm (NMprotect addr len prot) I). cbn [nstep]. exact H.
Qed.
Lemma nsafe_no_noreserve : forall n mo, nsafe n mo -> no_noreserve n.
Proof.
  intros n mo H. destruct n; try exact I. cbn [nsafe] in H. eapply mmap_safe_noreserve. exact (proj1 H).
Qed.

Lemma minv_preserved : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> nsafe n mo -> nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh Hsafe H.
  exact (minv_preserved_gen n mo eff mo' evs Hminv Hh (nsafe_no_noreserve n mo Hsafe) H).
Qed.


Lemma all_facts : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo -> node_facts segs ms mo n.
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe. destruct n; try contradiction.
  - apply writev_facts; assumption.
  - apply open_facts; assumption.
  - apply read_facts; assumption.
  - apply close_facts; assumption.
  - apply ioctl_facts; assumption.
  - apply set_tid_facts; assumption.
  - apply brk_facts; assumption.
  - apply mmap_facts; assumption.
  - apply munmap_facts; assumption.
  - apply mprotect_facts; assumption.
Qed.


Definition exit_code (c : Z) : word := bv_and (Z_to_bv 64 c) (Z_to_bv 64 255).

Lemma exit_node_facts : forall segs ms mo c,
  at_node segs (NExit c) ms -> m_halted mo = None ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted (exit_code c) mo)) /\ evs = [ExitEv (exit_code c) (m_fs mo)])
  /\ sstep segs (mkCfg ms mo) [ExitEv (exit_code c) (m_fs mo)] (SNext (mkCfg ms (with_halted (exit_code c) mo))).
Proof.
  intros segs ms mo c Hat Hh.
  assert (Hx : exists x8, ms_svc_pending ms = Some x8).
  { destruct (proj1 Hat) as [H|H]; eexists; exact H. }
  destruct Hx as [x8 Hsvc].
  apply (exit_kit segs ms mo x8 (exit_code c) Hsvc Hh).
  exact (exit_char segs ms mo c x8 Hat Hsvc).
Qed.

Lemma nonexit_node_facts : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     exists eff mo', X = SNext (mkCfg (nret ms eff) mo') /\ nstep n mo eff mo' evs)
  /\ (forall eff mo' evs, nstep n mo eff mo' evs ->
        m_halted mo' = None /\ minv mo' /\ sstep segs (mkCfg ms mo) evs (SNext (mkCfg (nret ms eff) mo')))
  /\ (exists eff mo' evs, nstep n mo eff mo' evs).
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe.
  exact (node_kit segs ms mo n (all_facts segs n ms mo Hne Hat Hminv Hh Hsafe) Hh).
Qed.

Theorem nodes_sound : forall segs, node_sound node segs (at_node segs) nstep nexit minv nsafe.
Proof.
  intros segs. constructor.
  -
    intros mo Hminv. exact (minv_lazy mo Hminv).
  -
    intros n ms Hat.
    assert (Hx : exists x8, ms_svc_pending ms = Some x8).
    { destruct n as [| | | | | |c| | | |]; cbn [at_node] in Hat;
        first [ destruct Hat as [[H|H] _]; eexists; exact H
              | destruct Hat as [H _]; eexists; exact H
              | eexists; exact Hat ]. }
    destruct Hx as [x8 ->]. discriminate.
  -
    intros n ms mo evs X Hat Hh Hminv Hsafe Hst.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + destruct (exit_node_facts segs ms mo c Hat Hh) as [Hc _]. destruct (Hc _ _ Hst) as [-> ->].
      right. eexists _, _. split; [reflexivity|]. split; [split; reflexivity| reflexivity].
    + destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (Hc & _ & _). left. exact (Hc _ _ Hst).
  -
    intros n ms mo rsp mo' evs Hat Hh Hminv Hsafe HP.
    assert (Hne : match n with NExit _ => False | _ => True end) by (destruct n; first [exact I | destruct HP]).
    destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & Hs & _). exact (Hs _ _ _ HP).
  -
    intros n ms mo code mo' Hat Hh Hminv Hsafe HX.
    destruct n as [| | | | | |c| | | |]; try contradiction. cbn [nexit] in HX. destruct HX as [-> ->].
    split; [reflexivity|]. exact (proj2 (exit_node_facts segs ms mo c Hat Hh)).
  -
    intros n ms mo Hat Hh Hminv Hsafe.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + right. eexists _, _. split; reflexivity.
    + destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & _ & Hp). left. exact Hp.
Qed.
