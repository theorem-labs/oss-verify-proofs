(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Nodes.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 65 of its 1689 lines of code are new or changed and 311 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 6 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzFP.Lib Require Import PropExec MState Mem Exec ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzFP.Lib Require Export RelSpec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Nodes () := KReplay.lz_vm "#%nkI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00!smK5State5Model00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit4GzFP3Lib5Nodes7at_nodeK!szn4node06!tuo4minvI47Corelib4Init5Logic2eq00!s@29Datatypes6option00I45stdpp9bitvector;definitions2bv00K!sk+7Numbers7BinNums1N02!sD=8positive!sKI3C!xcP8m!v8$edK!uZC2!t#Q5m_ti!s|3!vr,1!x,o:node_facts!u=D1C;!{EnPerNode9!tJ$_detC!xw@7Z_to_bv!xz>Z!xUI1K!wTP=SyscallEffect01!vE<4list01!{X<4prod!{x>!sf%!#4$Q7MemCopy!s~>3na!s}T5even!s\OMonad7outcom!#6=S!w%20C!{a73iff!|VMpecs<s!s}%_spec!saK3Run9sys_inputC6!s\JSys6Kernel4ForkDset_tid_address!tQ&!z[+Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!{K%K!w~Y1!tq??eq_proper_proxy!#45h7RelSpec?!ws/_96I!~F?!#<WoE!wr'known_!v&&!t0jITree4resp!{;88!x\$d_r!#<073an!#374!#8W&x!u|q4eff0C56Stdlib6ZArith6BinInt1Z2lt!#6w?1!#7c@;bv_unsigned!|a[@PID_MAX_ENVELOPE!#=DQwith_tid!vSo5stripK!x&<1!#=[9x!#=[p>!tU$_mk!#6?$!uXpnstepC!#G{X>ms_svc_pending!#7}8not!#4\Y2!#40p!~f+fresh!~fq!t2'6Ok_inj!v$86!~j%!~M85False!~j:4True!#GL-!sB41!t?89!s{$_ind!#C_v=minv_!}+'!#L4t2!#5ToaregK!#KPC1!#5[?3!#6=;5ldiff!#5PN2Fs4OpenBopen_ignored_flagsC4!t4&5Lists4List2In!}ZZ6ms_romC9!vk^6Common8PropExec7seg!s{$!whh3Mem8bytes_at!u\^mem!{m2!#GJ,app!#IOA2!xL<3add!sC<6of_nat!tH<6length!#7Zqafe!#K-<bool00!zLR5Namei>path_has_slashK!t2A!#RVK2Fs8!t$$eqb!tfX;dotdot_pa!viq;!z6'_in!s~o!{6&i!}l[<ms_read_byte!#N'P<!#N'%Input!xuT4OpenEmodeled_open!#4C$_rd!#55W!sp5!#Dx@4BvWf!z5B1!tXW;openat!#Ng$5!sfM7!vm&4fd3!#[-Q6in_arg!uD<3na!#Vn>!sE$2!tzO4Uapi:AT_FDCWD32!#O$~56!#QkD;reflexivity!sTE=iff_R!sX&e!#@An8!#@A%2=!v:,_eq!~Opin_a2_si!s{t1!s{w0_si!{3Ume!#>1m2wa!#M:owa!#Q9'_i!#=F+5Arith8PeanoNat3Nat9leb!{'$0!#PqQpath_max!#<i;7!{W$ct!#I?4!tN$2le00!th?3leb!#8<P;cstr_result0!uFR=read_!sg$auxK!tF]!#HyoN!td0_toolong_!#<?+!v]&9micromega;Zify!#3K%7rew_iff!#X8=e!siB5mkrel!sg34Znat5Nat2Z6inj_le!sH>9is_nonnegI!t:5:ZM!tE,!s`$!vP$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eK!#TX4!#?m,uni!t\?4ki!#[c$!t|D4K!t|L!su77EnvRing5PExpr!y+F3Op203K!uOA!t8F3!t8I5!spE1!wK<8B!uq&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4find!#6QP9TASK_SIZE!#5in<!#5S&_app!t_R!#6L'!t_o!#w{-!#KbOwith_copyins!#Etp:open_reads!v@Rerrno_r!uBTENAMETOOLONG!uBqF!#Kr%!#;B&!#c1&!#`s66eq_sym!#?<>6leb_!#;=C;!#<$%_rev!yBo6efferr!#EDQENOENT!#LkS8!#U{w!yq&sult!#A\P7FdEntry06!#XxM9fs_looku!~IR4m_fs!tnZ2!yr87and_in!#paoB!#o2$!~g/!#EP]!#puoF!#EP0!#EH+!#IA7t!#DPCt!}$B9not!#~A$!#>hE7!~@Dgt!#44pD!#44%empty!#42+!{-L4!}>$!sVM;!#aX&_eq!#UTw>!#:T$!~+$ou!vLr8!s}+!{4P!#zU$f!#:SSfd_inser!t=R5m!t:$!uppB!y>&dot!#:H9!#]j,orb!#`LV!#hf$is_dirref!u7qC!u7&file!#<Z?8eq_tra!#@IrE!tN&absen!vb+!#vPt1!$,@8or!#Lx,!#sz,6conca!#ALRMAX_RW_COUNT!#p`<mul!#=8oiovec!#7X$I!uA67Forall2!$913!zX-snd!sC=fst!#4Av3=iovs_ok_of_a!#8~Cand!#8~$!vw<>pow_po!#V|&!wG=pow!sC<:pow!#We'!v0::comparison0!$2u<7!sL%e!#OmD7!#EIoiov_ok!{;7>!xx&_!#w=t8std_chanI!#BbX0!#8QT!#DU$!#CzY1!#omV5w_is!#s[R9ReadWrite;writev!#q<$!#6Co!#n\066!uSW7fd32_id!#G38iff!#N$/!#C}47inj_iff!#CUE6!#Y7H!#F^i6M!#7C$!#j?'lit!tOD!#aO%4!}s>3Pol!#]~G5!$%v<modulo!sF<9mod_small!t5F3!zW\8iovcnt32!}sQ:iov_impor!#kDT!s]%_iovec!#LrQ!tE/!#Lqp!tc0!#Lq'!yBK5!sOK7!#8`D5!uNo9!#tl$!#vIq!#=T$total_okC!x1T!sb&!yNRgather!wi&!uEo@!t$0!uHT!yR2accesse!#GRqH!#97%chan_zero!#I#4!#>+$7ListDef3ma!#;gQ!$X&%2!sx;6firstnK!#Gs:!$B'88!#_A$fl!#t+Dapp!#9[=8inj_succ!wdQCiov_prefix!wazC!wa/!w\'!#G[v;minv_reader!wL<2!#8YOMm4Mmap@mmap_noreserve_bI!skJ6Checks3Sys7Prelude<check!#}1+7!spT!td':!sp%mmapK!t^k1!#LZ;4negb!v[WB!v[$off_al!#?L$!smL!t}6>!t}'t_only!#geRINVAL!u<W;!u<$anon_b!w4l!$mPQ5EBADF!u4WA!u4$!|[%!u:%!slW>!sl$!$<i&!siX@place_decli!xy%!uxP8m_kernel!s]Tvmmap!#_4Q?page_round_up_Z!zu^<!#sT'_in!z>]!sl$s!z>l2!~L=andb!#MBJ!t6&9Placement>linux_!xZ%i!w<R6kb_thp!vCWH!#7N2acked_ok!x$^:listNN_eqb!$%V<prod!$DnQ!}P'with_!u-$backing!vLQ;!sf$!{D%!#@^P6VmMaps01!t?Rvm_!v~&!$%;Q7vm_!};U;vm_no!#@%$!s`Q<vm_start_br!#F2Q6vm!s[U8vm_limit!tuU!xn&se!saQ:vm_init_s!|=X?!|=&!v{%!#7wXE!sj$fixed!sp/!#b?;le!#8AQ:two_pow_64!tncerr_addr!#9l<5Riscv!~Y'6bv_eq!t~R6ENOMEM!s[Q9alloc_top!vX=!tXT9page_size!wU>t!s{R;region_fre!zkR<map_contains!x9WC!#6%+destroy!$rtP!sn'I!y%-!so+_next!ywX!td,rep!#;H&!v9Q=maps_subtrac!tTXM!}=7span!uN\?!sx-rw!~{YG!sj2udget!#<}M!sr/B!sr1!uM[L!sm1!vA$!tf`G!sw6!tk[I!#@N'!#Aq$!#6O,!#42QEXIST!|sX!tQ2!xi$!#T\u47vm!#O$U;eff!$>#'!#C[\E!#PT0_ok_iff!u^x<!u^&!#['%!#mX6f_equal!wuW=MAP_NORESERVE!#86;4of_NC5!tK'!$t'&6PosDef3Pos4land!sH6NatDef1N!$t9%!si?6pred!t58!sk'8succ_pos!sJ>3lor!t5@!#;OT;vm_add_lazy!xRxEvmo_!#I?4!t9w?!t9+!#IjV!%JO%!#IiQ4m_fd!#yDQVm!s-$!t9S9m_vm!wo%!$,Q6filte!$CzQBpage_outside_rang!#@GQA!tb$materializ!#LfR6m_vdso!w:Tio!t6Tfsy!#StRm_pro!#g[Q5m_lim!t7Tti!#fxx4G!}61!#DL+!tpP?vm_forget!y<&!tywI!ty1!#Da-!#g0\I!#g0+!#?p%overflow!#;j]K!#;j1no_un!#a3%!tz^V!tz<!t01!$7mn!t;$safe_bI!$;Es!%Ytp!#>l%!$=<t3!syu4!syu5!syu7!syu8!{f^9!{f%brk!$#Yonstep_br!#FG$!t$n?!t~+_shap!$Dnu9!t}o>!v#%!~P$!v$r@!#4h,!v%z:!yo^!#lI%munmap!unp!vq&!t#$!vssB!u+/!vu{;!vuY8Mprotect!#yk%m!s5&!uvp!v{&!t%&!v}sD!u01!w#%".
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
  intros iovs bufs mp a H HF Hn Ha Hmax. pose proof H as (Ha0 & _ & _).
  assert (HF' : Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63) iovs bufs).
  { clear -HF. induction HF as [|x y l l' (H1 & H2 & _) _ IH]; constructor; auto. }
  pose proof (copy_iovecs_aux_bytes_in iovs bufs mp a H HF') as Hcopy.
  unfold import_iovecs. unfold bv_eqb. rewrite !unsigned_lit by lia.
  destruct (Z.eqb_spec (Z.of_nat (length iovs)) 1) as [E1|N1].
  -
    replace (negb (access_okb (wa a) 16)) with false
      by (symmetry; rewrite (access_okb_of_le (wa a) 16); [reflexivity|lia|]; rewrite wa_unsigned by (unfold TASK_SIZE in *; lia); lia).
    destruct iovs as [|[b l] [|? ?]]; try (cbn in E1; lia).
    inversion HF as [|iov bs iovs' bufs' (Hl & Hlen & Hb) HF2 E2 E3]; subst.
    cbn [copy_iovecs_aux length] in Hcopy.
    destruct (read_iovec_entry mp (wa a)) as [b' l'| |] eqn:Er; try discriminate.
    cbn in Hcopy. injection Hcopy as <- <-.
    cbn [fst snd] in Hl, Hb |- *. subst. rewrite unsigned_lit by lia.
    inversion HF2; subst. cbn [concat] in Hmax. rewrite app_nil_r in Hmax.
    rewrite Z.min_l by lia.
    match goal with |- context [access_okb ?bb _] =>
      rewrite (access_okb_of_le bb (Z.of_nat (length bs))); [reflexivity|lia|exact Hb]
    end.
  - replace (Z.of_nat (length iovs) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (IOV_MAX <? Z.of_nat (length iovs)) with false by (symmetry; apply Z.ltb_ge; unfold IOV_MAX; lia).
    replace (negb (access_okb (wa a) (16 * Z.of_nat (length iovs)))) with false
      by (symmetry; rewrite (access_okb_of_le (wa a)); [reflexivity|lia|]; rewrite wa_unsigned by (unfold TASK_SIZE in *; lia); lia).
    rewrite word_to_nat_of_nat by lia. rewrite Hcopy. rewrite (iovs_access_okb_of iovs bufs HF). reflexivity.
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
         TASK_SIZE (appended, as in projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v) *)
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
     writes it), carried as projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v carries it. APPENDED, so every pattern
     that names a prefix of minv keeps its meaning. *)
  (forall k i s st, fd_lookup (m_fds mo) k <> Some (FdStream i s st)) /\
  (forall k c, fd_lookup (m_fds mo) k <> Some (FdEventfd c)) /\
  (forall k f, fd_lookup (m_fds mo) k <> Some (FdDgram f)) /\
  (forall k i af, fd_lookup (m_fds mo) k <> Some (FdAnon i af)) /\
  m_channel_reader mo = true.

(* the launch fact in_channel_reader inp = true is a premise now (Run.valid_input
   pins it, Run.v l.4606), as in projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v). *)
Lemma minv_init : forall reserved brk mbase sp lim inp,
  in_channel_reader inp = true ->
  minv (init_model reserved brk mbase sp lim inp).
Proof.
  intros reserved brk mbase sp lim inp Hrdr. unfold minv. rewrite m_fds_init_model, m_fs_init_model, m_tid_init_model.
  replace (m_channel_reader (init_model reserved brk mbase sp lim inp)) with (in_channel_reader inp) by reflexivity.
  repeat split; try reflexivity; try (intros; discriminate); try exact Hrdr.
  - intros k c H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k) eqn:E0. { apply bv_eqb_eq in E0. subst k. vm_compute. reflexivity. }
    destruct (bv_eqb (Z_to_bv 64 1) k) eqn:E1. { apply bv_eqb_eq in E1. subst k. vm_compute. reflexivity. }
    destruct (bv_eqb (Z_to_bv 64 2) k) eqn:E2. { apply bv_eqb_eq in E2. subst k. vm_compute. reflexivity. }
    discriminate.
  - intros k p off H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k p off H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k p off H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k p off H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k s H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k i w H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k rd wr H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  (* the four fd kinds *)
  - intros k i s st H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k c H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k f H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k i af H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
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

(* the terminus lemma of projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v, verbatim:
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#$Olp%1p%2p%3p'2g0000g0017S1!s-$mp,4segsg003AS11f1O3g004TS12f1O1g005eS13g006?S14g006aS15g007DS16g007bS17Q!s%1g008GS18O1O1O1S19!s/%O1S1:O1S1;O1S1<g008lS1=f2!t7$9cQ!s?%>O3S1?g00:ES1@f3O1Q!sS$;9S1AQ1<f0O2Q13Q1<Q1@f4O1f0O3Q14Q1;!s=,6!s=%g00;S!u[&f8f7Q11O4i204HtidpB1120f1!s_07!t[$<jS1BQ1;f0O2S1C!so$=Lf9f8Q11g00>jQ1:g00?P!uq5?nQ!uq'!un,DO2S1Eg00@SS1Ff1g00AQS1Gg00B1S1HQ1;g00BQS1IQ15Q16Q!vT+2O1S1JQ1GQ!sM$Q1;!s9%KQ1KQ!sh$C1S1LO1!sI+g00Ci!sK%MO6S1Nf8!sO%DHS1OO1f7g00E>S1Pg00F6S1Q!uk$G4S1Rg00GMS1Sg00HHS1T!v[':Q1EO3S1Uf9f0O3S1Vg00I>S1WQ!s:'O2g00JKS1Xp-0Q!sq$KES1YQ1SQ!so,;!so&Zf:f1O3S1[Q1WQ!s5'f0!wQ$PQ1QO1!vE$L6S1\Q1QQ1Ff3Q1JQ!uo'Q!uj%!uX$]f:!s8$OO1O4O3S1^Q1^g00LnS1_!t\$^O2O9i215lemmapB0121g00MZS1`!u8&Q1Ag00O8Q!wt%aO4g00OV!sD%2f0f1O5O2i221o!sf$2g00Q8S1bQ10Q1I!tL$g00RIS1c!yd$!yX$4O2!s3$Rg00RgS1d!uW$!sT%f1!u++3S1eg00SBS1f!xT%Q!sQ&bf4g00S\S1gf0!sP%h!{U%p-!z|$!sM%;f!{X$S1i!s5$0f4f!|X$jO2!sI$dg00TmS1kg00UIS1lg00UgS1mQ1:!{M%nO2Q1kQ1ng00VQS1oO2O2S1p!sv&3g00WZS1qf0f=O2S1rO3O2i231xi242t0n10112300021012400O2i251t!vL$5O2!tX&!uJ$3g00XQS1sQ1Ff5!xF;tO1O3!s['0f2f<O3S1uQ1eO2S1vO2O2!wQ%Q1cQ1bQ1Ff4!sr;w!sG$R!st$eQ!w+6Q1Ff0!sd;x!tV,;f0f6O3!v5'f=O3S1y!tZ+5O2S1zO2S1{!ue-!#4S$!u$$i261r!sQ$6g00YcS1|Q!y,10!y,/}!tz63Q!t_35O3Q1uO2S1~!tV,O2S20!s\0tO3S21!tW$pB100!sD-2Q1w!w3/1f;O3Q1}O2S2!sp$3Q1{!s[&!s|&eQ1z!v_26!v_:24!t&&y!u_/2!u_-!u#%!~_&!sF&3!sF,!xP$!s=%!s;'!s6,!v?48!v?4:!wx+7fAO3S26!wx,S27!zZ/8Q1Ff:!u?;8O3S29Q1dQ26!zG$!vi'i273evs!sy$7!tb67!tb49!tb+6f@O3S2:!y\/!si&27!t:$!t@+3!u}5!vb,;!vb'!tF-:!tF4<!tF+9fCO3!}P1;Q1N!sU/1f=!sU+:fDO3!sS/<Q1Ff>!vI;<!yf/;fEO3Q!tp,!sf$=Q1]!xJ&bQ!}Y&!tG'5!wn%=!sf&>fHO3S2>!tM/1Q1FfB!tM;?!tM/?fI!tM&S2@!wy,83rsp!w8$8!tH,4f@!ui+=fG!ui'2=Q2>!tK+Q24Q!t1$2@!uG+;f7fC!uF&;fD!#?@&0fBfL!t[,bQ1NQ1FfF!u/;A!u//CfM!vV+!u+%!y7%!sE&AfK!t?&0fLQ1!~/,Q2AQ!sp10!sp-i293mo'!sq$9Q1|!tg'FfE!td;BQ2B!su/LfLO3S2C!sx$Q1A!tB$BO2Q1|Q!s<$!s:$0fL!sD&!zt1O2S2DO4O4fBf0O6i2:1H!t\$:f8f0O6!s2&1f0O2n200100001012!s/$!u{&:f>!sR51!sR:!vU%!sx+1!sL,!#:T$!sl&4!tL61!sx9Q2!v,$21Q1v!s/$5!~U65!}547O3Q1j!~I/!{x-5Q1Ff7!wJ9!|8,Ff8!wm;E!|S&2:!sx$!#6H%5!#3+-F!|R,!sE&6!sE/G!u<62!u<4;!|1+8fBO3S2HO2S2I!uK/!zm-!|l+0f5f?!sa&!tK&4!tK/J!|z&:Q2F!s/$!t\6Q1Ff;!uv;K!tx%!tX1f0Q2H!|4&C!|4$!tM,9!#9[-!v40:!s@/!tS7?!tS;L!tS$S2M!vP/?O3S2N!u|&2fF!#6x$!vM89!tU/8!tU/!#;L=dQ!#>k1!tM%!tA+F!tA7!#:K$|!}e$!uY42<!xe4>!xe+EfE!su/S2OO2Q2Dg00Z>S2PQ1;Q2Of=!#3c/=!vO;QQ2Q!t7/=f=O3S2R!t:&DfDO3S2S!#3o+Q!#3o%RQ2S!s:$;f=!sD&0fDO2O4!s$%f9!~--9!#3`M6!#3`LO4Q1sQ1wO1S2Tg00ZXS2U!#E`&O3O6!#EN&!#CR9!#IO%Q!#CB0!sI,2Q2TO3Q!#Be$VO2eQ1@f;O1f!t%%g00\3S2WQ11f;f2!t|$5Q!sO$!xN%!yi%!}>%f5f6O<!s2$!u4%4f0O1!t7$<Q1@f5O1Q1>O3Q!x0%!tx,<g00]ES2Xf8O1Q1C!wt&Q!#Ll,!#OP1f3O3f:Q1\Q1Q!te&4S2YO3Q!tz&Q1sf3O1f2f1O5S2Z!{g'1!u&$1129i2;3eff!s3$!tX%!#N+-!sn&:!uj'S2[!w#$b!#?-,bQ1sf0O1f4O3S2\!tq1=f5O3f<!tq$bf0f3f2O4S2]O3!wO&;!}L,!tc,!s+$8!#Mi$^KS2^!s{18f0O3f7g00^dS2_Q1QO1O3O1!u23[!tq$?Q12f2!#;V$`!t:;S2aO2!s$%i2<2x8!tk$<Q1E!|l'<Q2Xf7O1!#Q+$Q1EO2!wg;Uf9Q!wL-:!wL0!tP:!wB<9!wB,b!wB0!w13<Q1EO3f;Q!v|LQ!vw37!si%6Q!vs>bQ!vd=!v_%f5!#V^&!}L$!x$0!#WB$2cf7f0O3S2dQ1WQ!s5'O2Q!#X%&Q!#W|29!s`&ef8f!~$$WQ!s2'f0!~S1!#SV$!#X0%2!|+%Q1xQ1qf0f9O!#M%+4!vF+5O2S2fQ2fQ!#Wt$2fO2O!~-%1Q1`!tp&Q!#WY%_\!s7&f1O4O!#S#'!uj,2d!t`>1!t`28!t`;!x&$!t$$|!y{6Zf:!y{$S2gQ!~77!yl<[!y\@=!w-&hf<!y_JS2i!yb,2cf7!yT,S2jO1S2kQ2aO2S2lO2!u?22g!vU,d!sf$hf<!#Tx$!x@L>!v^/S2m!va/!u&%S2n!wVJr!sp/o!sp/!vD1>!|7%=f!u[$p!#Tc&p!t5>3!u,2?!xe;!ss%f5f0O1f1n21!#GB+0!#;Z,!z/,2n!y>%f0!#8X%4!#6e$f1O2!t_=!sR&5f4f3O4Q!ud3!s]B6f5f4O4Q!w5/!#4_%>Q1sf6O1!sH$5!#S1+!sl68f7f6O4!v82@O2S2q!v;1!sh$dQ1kQ1lQ!#_9$1O2S2rO2Q1kQ2rQ!#_4%2s!t559f8f7!t5,NQ1qf1fA!wG1!u4&BQ1sf:O1f9f8!u4%!tD13O2S2t!tD&t!tD+u!tD5<f;f:!tD,wQ1qf4fD!tD1g00a@Q1Qf=Q1tf<Q1qf5fEO2S2vf;!sO'f0O!#IT'!sP%!#CO+0f<Q2v!#Ie0!s_+O!#Vx/Qf>Q!#[l'!#T%$Q1qf6fF!#:i$!sg,<!sg/!v7&GQ1sf?O1f>f=!v7%!sy$@Q2E!#G\%QQ1Ff9!#EV:w!sG$!tH'AQ1qf:fJO2O3S2x!tK/@!tK,S2y!tN+KQ1sf1O1fBfA!#<4+0!#5:&!s|$@Q1qf9fI!uF3?!uF01dQ2xQ2y!t#-Q2K!t$'!uP&0fCQ1qf<fL!ss%cQ10Q1qf=fMO2!#LN1D!t,,!sz&O!sz$LO1S2zf1fE!u#0!#KA/C!sb-!#KA=!s}'2zQ1qf?fOO2S2{f0O5!sy$7Q!#j0%>!s+$d!#K38!#g2$@!#RY91!#GM,!#is0!#ig%Q1qfAfQO2fQ!}I+p!sA,@fPO2!}x%PO2O3O2!#h~6!#:{-!#4t$!#M0:z!t^-!t8-2{!t2%!ux$|O!#M6/}O2Q2D!#H#%2}f>!#T|%2<!#F--f0Q1gf?!t$+!~?1?O2S2~!~?&~!~?&!tJ,2{!tA-6!#N9+2<Q!#_t'!sw1>O2S30!sw%30!#38&31!vX,>fNO2S32Q32O3S33O2S34!#NE&<O!vB$31Q33f:!#N=$Q32!#N>$!vM-<Q1gf>!uK$34O2e!z@$<O1S35Q2U!#ay&O3O6!s_%@fNO1fHO6!yr&NQ35Q3!#4K+5efD!#N_,D!#O?MA!#O?;0!sR,i2=3HsppB212=!sS$=i2>2H!#o3$>!#[`10!#\ZG0!#\Z-!s~%2!sR'!t2%!#Nh-;!z:$iQ2l!#AY3g00bUS36!#Nq%;O1!|f'!#\o9!#s@&37!|K:f5f>!|D3f4Q!#rB$S38!|:Gf0Q1>f5O6S39!sn$!#pt1h!t'03!|6%<O2S3:O!#W=1S3;!uE637Q38!sM,S3<!#OT<6O3!#AJ0?!#AJ$>!#OR'5f4!#@h,;!#[j$J!#m}P9!~c8f8!uR%A!#3n$!~_+3=!#@I%!u$8:O3S3>!u'1C!#Fm$3?fB!u-+9f2!u-1!#7b,!#n568!tr97Q2q!w=1S3@!se&3=!tu0!td%!tS1!#DK5;!#n83;!tI9:!v=%C!v='S3A!sZ,<Q1gf1!zl%B!xs$!#Ai$0f;Q1qf1fD!s]%S3C!vj=>!xl3G!xl%F!u7+=!u7=!tU$>Q1gf3!tU%D!#eL&gf4O1!t>'!#6E0!v^$E!#6E%E!#6E'F!u2&?!#Aq$HO2O3S3G!xv?2!u23K!u2%J!u2+A!u2/S3H!xy88!ts64O2S3I!ts&I!#93/f>Q1qf4fG!v|'J!xh$FQ3G!ty<Q1gf7!#7y$H!va1!tE17O2S3K!tE&K!v:+L!tH&BQ1qf8fK!v:%M!#@[+9fLO2S3N!s5$!tR>;!yx%!vR/O!|G&OfN!vU+1!xa9!s-$9Q2P!t/=:!t/5N!t/&PfM!t/'Q1qf:fMO2S3Q!t97Q2w!#d:,sQ2w!t+%9!t+5M!xa%L!t%%Q2wQ3N!sy/!#<l%!sc&2!#Q\13PfM!#Q\L2|!t{6!{5$R!#PG%1!#V'KNO!#RK-3SO!#QY13OfNf1O3!#RW%3TQ3!#Yy1P!up%Of2!sL'fF!{}$0!#PyE3T!#Py/bQ28Q!wR/S3U!#c]0!#O[3bQ2KQ1qf;!uA1Q!uA/f:Q!$'8%!{J-:O2S3V!{J&V!|i/!tj'U!vJ&!tb4WO3f!#i/$!sQ'W!#i5%2!#>_$O4O4fC!#@D+!s+$>!#@v1!#?i3f?!#AJ;!#@=U!sl$5!#uq;!#Ap/?2Hn!u0$?!sR$!s+%!#hS/Q1|Q2kQ2aQ2j!z{0V!zrI!z'$;!z'1XO!#YP43Y!z{N:!sv1Z!z{1[!{s'[!sy>!#Y<,3:!|e9!{;&2!#Y6K3Y!{;+!#]P%!#Y0A!sL&Q!u83!sWE!va-g00c1S3[!#Xo9!sY'!#Z6$Q!#==+!sF21!#Wz/!#^J/O3Q!t,$!#WC0!s_2!#W=%!#X[236!sW5P!s--p-0f0Q3[g00cNi2@1m!#F?$200023012312@12700i2A1!#p4$Ag00cj!tG't!#=G$B!tG/f0O6!s{%dF!u2$!}W'!sf$=i2B2_!$$R$B!#J>tQ2keQ1!#dZ239Q!#GQ'3<!#:Z&<Q1=!#@9$>O3Q12f4O1!#F^&!#Ck/!sU-8!sU-8!sU&1;Q!#By$3BQ3C!sU0<!sU-<!sU&3DQ!#>u/!sU-@!sU-@!sU'LQ!#>+'!#={%!sX-0!sX-0O1!#=>'!#oV'1=Q3N!sK,!s3$fIg00defLf9fJf1!#67X!s+%!#61h!sr2!x|6!#5}>!#z`$i2C5Hchar!sS$CO4O4!sE$0i2D1b!{?-1112D01f0O1!sQ$!t+%2i2E2Hh!sY$Ei2F5Hminv!s5$Fi2G4Hsvc!s4$Gi2H2m!$Er$Hi2I2m!$:&$Io").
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#%Xop%1p%2p%3p%4p%5p%6p'2g0000g0017S10g00BQS11g006aS12g007DS13g007bS14Q!s%$g008GS15O1O1S16O1S17O1S18O1S19O1S1:g001mp,4segsg00fGS1;f0O1f2O3g00RgS1<g005eS1=g006?S1>Q12Q13Q!t4'Q17O1!t1%?O1S1@O1S1AO1S1Bg00]ES1Cf3O1g00<jS1DQ1Ag00>jS1EQ1@g00?PS1FQ!u&-?nS1GQ1GQ!u0%!s$'S1HO2S1IO2S1JO3Q1<Q1=!st%gZS1Kf3g00hkS1L!tl$G!sv$!ur&MO1S1NQ!t6&MO1!t^$cjS1OO3S1PO2Q!t]'iN!tZ'G!s/-!tX&S1Q!t_+2S1R!tU'g00O8S1Sg00ilS1Tg00UgS1UQ1@Q1Kf3Q1LQ!tN&QO1S1VQ!tG%WO2O2g00jKS1X!s0$UIS1Y!s}$g00^KS1Zg00kRS1[Q19!ts$8Q1YO2S1\f1O3O1!u~+Q1>Q19O1pB1000S1]g00kiS1^!wD&lgS1_!xY&O1!t1'n<S1`!xo,oOS1af!s}$!u37G!v[&S1b!u8&cO2O2S1dg010MS1eQ19f1g010jS1f!u%$\g00AQS1g!tl$S1hO3S1iO3S1jO4g00TmS1kg011JS1lQ!sp$1gS1mg012GS1n!sx$O2O1S1oO2Q!yB-!s%~!s%<?!zQ/!s$kS1pO2!s$,g004TS1q!wN%=Q!|W$8lS1rf4!x9$9cS1sQ!|s%tO3g012gS1uQ1;f4O1f5!si$;SS1v!xH&f7f6Q1;f5O1O4!y7%!s+/f0!t5%Q1Cf5O1Q!|n0Q1Kf6Q!|2%!{W+Q1SQ1T!y;,6Q!{2%Q1XO2Q!{$&Q1ZQ!zv&\f4!zk/]Q1^f6O1Q!zP3Q!zK+Q1a!sH%!t1-!z'&wQ!y~%4Q1iO3O4Q1kQ1lQ1wQ1mQ!yG%4O2O1O2Q!vw1!uJ07!uJC7!uJD5!uJ47!uJD7!uJ/7!uJ+x!uJ&5!uJ$S1y!uM,x!uM,5!uM6Q1q!s{%!x0%rf8O1Q1tO3Q!y$%8O1f9O2Q!x{,;f:Q1;f9!x{@!vB$9!vBC:!vBD8!vB4:!vBD:!vB/:!vB+z!vB&8!xf2z!v?,8!v?8!u07;!u0D9!u04;!u0D;!u0/;!u0+{!u0&9!u02{!u0,9!u04Q1q!sv%!xG'<!xG1<O1f=!xG0?f>Q1;f=!xG@!u}1=!u}D<!u}4>!u}D>!u}/>!u}+|!u}&<!u}2|!u},<!u}6!t^1=!t^4?!t^D?!t^/?!t^+}!t^&=!t^2}!t^,=!t^2Q1q!st%!w['@!w[1@O1fA!w[0CfBQ1;fA!w[=!uS-?!uS4B!uSDB!uS/B!uS+~!uS&@!uS2~!uS,@!uS4!tG-C!tGDC!tG/C!tG'20!tG&A!tG120!tG,A!tG0Q1q!sr%!vr'D!vr1DO1fE!vr0GfFQ1;fE!{O@!u<$E!u<DF!u</F!u<+1!u<&D!u<21!u<,D!u<2!t#2G!t#/G!t#+2!t#&E!t#22!t#,E!t#-Q1q!sp%!v;'H!v;1HO1fI!v;0KfJQ1;fI!v;=!tt/I!tt/I!tt&!tq&G!yQ2!sM'J!sM+!u$'H!u$2J!u$/K!u$1KO1fL!z''g0149S23g014YS24fLO1g015]S25O3Q1=Q!sB$6=S26fLg0171S27O2Q!sE%!uk+OfNQ1;fMO1O4!xn%23Q24fNO1Q!sp,Q26fOQ!sf+g0182!sh'R!uV,R!ws+8!v$&P!#=,$29f<f8O6g019JS2:g01:_S2;fRO1Q28Q29O3g00HHS2<!s~'SQ1I!t9$;cg01<`Q1KfTQ1WO2fFO2!uX+=j!s?&!#H;$VQ1Og01?1S2=!s7%O2dO3S2>O2!v@$?TS2?!t<$E>S2@g00F6S2AO1g00G4S2Bg00GMS2CQ!tY,V!tY$S2DfUf0!tb$@4S2Eg01A4S2Fg01AmS2GQ2Dg01BbS2HO2S2IO1Q!s;'CAS2JQ2HO1O2S2K!s>%Q2JQ!s<'1S2LO2S2MQ!t4&6O2g00JKS2Np-0Q!tf$KES2OQ!ti0W!ti&PfVf1O3Q2EQ2F!t,$PQ2!yt$!s3'!tM,Q!s9'!t@$RQ!sc&6f0Q!uK$C`S2SQ1KfW!x>$S2T!s3&WO2S2U!sV+S2VQ2Vg00LnS2W!tt$VO2O9i205lemmapB0120g01D\!uM&g00;9S2XQ1SQ1HO2O4g00RIS2Y!#Ap%VQ1PO2S2ZQ1AQ2B!uF%f0O1Q2QQ!tz-!t9$i211b!t3$1Q!sh/!u'$[!sh/!u7&PO2O1S2\f0!sr4!sm6!ue$]!sm-\Q2Tf0!s^?R!u,5TQ!vQ-!sY52S!sY+f0!sT=g01F:S2^!xz'1FhS2_!t6$SQ2[Q2]!yO,4!ug$R!{U$GXO6Q2ZfLO6Q2Mg01I;!{<1O6Q2Kg01JP!s>5Ig01Ke!s>3O2i221o!tf$2Q2@Q2AO1!u8$Cf2!|0%!tf&!ve%!}O%bQ1OQ!}J&b!}J&`O2!sJ%2>O2!sb&6O2pB1!t$$XQ1]Q2;fV!#5y$=Q1]g01M:S2af!{?$!sA%3!vh'T!s+$!t^05fX!t^,f1Q1KfY!#3J$!s@%!t<+!w+%f1g01MoS2b!#5'%2T!#3=%O<Q2TO!wZ$!t/04fW!ug-!s^+1KfX!#5c%O1!s4&WO2!sU&!tD+g01PWg01Q=S2c!#8a%VO2S2dO2g01R4S2eg01RWS2fQ2cQ!s>&S1S2g!s6'O2Q!s3%!se%!#El$23Q2eQ!s[%!s>%X!#9o$!#8G'\f[Q1;fZO1O4f1!sQ0Y!#7j$h!vv$!wH$\O1Q1]!#9m$SQS2ig01TMf0!ug0]!#8L'jO1S2kQ2cO3S2lg01UIS2mO3!yI%g01VEQ2cfZ!t%+!si'\!si+nf0fJQ1Z!#[k$CiS2o!ug$HO3!wV$X0S2p!u+0[O2S2q!v>$XWS2rQ1mQ2cO1!s-$qO1S2sO2S2tg01Y3S2uQ2oQ1SQ2f!sG$rg01YXS2v!sw$!s`&!#4V%!s4%O2S2wQ2qQ2s!s?&2sO2O<f1O4Q!s}$Z:S2x!t\&\O2S2yO1Q2rQ1Y!sj$yO1S2zO2Q2x!t,&!sA+!t,&{!t=$!s%%fg01Z_S2|g01[Kg01\7S2}Q1Sg01\`S2~!tP$LO2Q!s<$Q!s7&!#84&!s6'HO2O3O3g01]IO2Q1gQ2|!#CU$1!s0$g01^5S30Q1SQ!s+$g01^SS31Q1Sf3O2f2g01_1S32Q1S!yB&!s2+g01_OS33!s5$g01_mS34g01`QS35!s;'a<S36g01a[S37Q37g01b;S38g01b[S39Q!sQ&Q36Q!sG$Q!sB$c?S3:!t^%cjS3;!v3$!#bx%2S3<g01dMS3=Q!sA&6O2S3>!tb$e4S3?O7Q1sQ37O1Q34!t27Q!tI9Q!tD'eTS3@!v5$!t/%5O2S3AQ3>!vl$f7S3Bg01f^!sC$pO2S3CO4Q!tG1!t0>Q!t'&AQ3<O3S3DQ3=Q!si+O8O8g01gA!sg,8O2S3Eg01gcf0f2Q2X!~D$?!#AB,hUf0f!~]$?O3dg01iA!tl$Yf1O3O4S3Fi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!}o$6i274__x!#6&$7i284__x!~3%8!zx,2rf1f2O2S3G!#F~$f1f3!#Fa&2rQ1lf2!s7+!#H61126!s+$7!s+$8f!#Li,_O2S3HO1S3I!~8,!#3>&a!#3>&3Jf3fFO5i297__arith!u@$9i2:5cstr0!s5$:i2;4cstr!s4$;i2<6Hlong!sD%<!tu%Q2j!}S,g01i`S3KO2ei2=2_H!um$!#MD$SQ1:!s%$<Q2:f3f!#I}&1f0O3!#MP$2:f4f3f2O3!s1$Q1lf3!uR,2O2O1S3LO2!wo$!v4&S3M!sy,!#Cc$:f3!v^$Q1oO2!t+$2!t%&!tA&!sg%3S3N!sj%Q3N!sj&5f4f3!sj%5Q1lf4!tM,3!#KK$f2!tJ,g01jX!tF%f0O4f1n20010!s#$12!s-%0i2>3bs!x}%>i2?3bs!y@%?i2@1!#D+$@i2A2mp!s2$A!vL03M!xS$>!s+$?!s+$@!s+$Af0Q2;f]O1Q2jf[Q1if:O5!u=%!s?/!uC$!s7'!wu%2sO2!#N:$2!sV,^!y@/^!y@+Of\!sh+!sI$lQ3OQ2z!sh&!s@&_!sc/_!sc+Pf]O3f0!sK&`!sK/`!sK+Qf^!sn+a!t0&JQ3I!t0&f!vK%=i2B3Hin!s3$B!w6$2n201!w4+!s/&!zY$Bi2C1H!s1$CO8Q2af8O1f5O6!~b$ig01l1S3R!s?&Q2bQ2n!#6/$SQ2mO3e!sN%Q!sI0!#<m,2`!#@A$O2S3T!sX$g01liS3U!#>v&]f\Q1;f[O1Q1Ig01n?S3Vg01o:S3Wf9Q2kO2g00@SS3Xg020SS3Yg021KS3ZO1Q1gg00B1S3[Q1AQ1:!{`%\Q1gQ!s9&A!s9%]Q3]!sT%C1S3!wg$!sI'2o!sI%_O6S3`O2f\!sO%DHS3aO1fW!#C&1:f]!#C&03OO1S3b!x~&WO2!sI&6O2Q!#N,&Q2OQ2Cf;f^!#Mn'!sb%PO1S3c!x}&WO2!sI&6!#SD%!tH%f1g00L6S3dQ2AQ3VQ3Wf;Q3cO2Q!u$$^!uD$aO1O4O3S3eQ3eQ!#MY$3eO2O9!x{$0f6f0O1g022F!#E42^!wq+!s4&>!u<&9f0f1O8O2!us%!#P9,^Q1IO3!v&&!ty-0Q!tt/:Q3b!tt']!tt/O2e!#CF&0Q8S3fQ10Q11!sF$g023kS3gQ23!#Ec/^O2S3hO2S3iQ2?Q2oQ2o!#^k%!sP$!{T%S3jQ2?O3Q2ff2f!z:$k!#4m%2f!sI%!sX,!sG&l!sX$!#6#&mQ3k!sI,3!#9u$n!sI-g024G!sq%f0!#4z8D1m!uV$Di2E1!}D%E!u$&3mpB112D!s+$Ef0Q2cQ3Hg024jS3o!#E\%3HO2S3pQ!#EP,3IO2S3qQ!#EC3Q!#E>1wQ3HQ3I!#E-%!s]%rO<S3sQ2pQ3pQ3qQ3sf5O4Q3qQ!#E;'`O2S3tO1S3u!#D{+3t!}u%v!#E>+!#E-'!#D+$!#D&&!#Cw$Q!#Cr$2O2!#Ca-S3wQ!#C_%!#AvVQ3AQ3=Q3<!#@^%S3x!#AL+xO8Q3EQ3F!#?l$!#?`$!#?W$!#?O$!#?G$!#?6+0f1O2Q3G!#>f4!#>`-c!~t%y!vu'f3O!t&%9!#>2$!#>&$!#=x$O4!sB&CO4!yO'?Q3iO3g00bUS3z!s9&23Q2B!#f^&!{S%f2!{}+3S3{Q23p-0f0!sK&3ff4g025US3|Q3Z!#H:$=Q10f3faO3S3}O2S3~Q11Q19p-0f`!s_-Q3|g026hS40!t+$41Q!sV$42!t4%Q26fbg027]S43O2g028WS44fcg029oS45f6!y;$1>Q1:p-0g02:gS46g02;\S47fcO1fbO2Q44fdg02<OS48fc!$'K$!$%V$49O2f7f6O4!tf,6Q3|Q!ta%!uB&5fcO3S4:O2i2F1xi2G1ln10112F00021012G00n!|u'!|t$i2H4path!sN%H!s=%2112112GS4;!sT01O2S4<!vr00XQS4=!#4U%>!#5d/b!#Sr'!#4i%!#i$&3}Q3{O2S4>O2!#Yo-3fQ4=Q3`O1S4?Q3f!xS&3{Q3~!#e9&!tE$f0O3Q!sd%i2I1r!si$IS4@!sl&3`Q4@g00YcS4A!y>21!y>-4B!s{,3Q3`O3S4C!vk&2f!s5$DO2O2S4E!x~0!s@$F!tP$S4!{g&Q1<Q4C!s+$DQ4B!s]%H!u6&1<Q4F!yL&IO2S4J!s[&4Eg02=GS4KQ3{Q4IQ4G!sV&!t;%5!t;$!ta&4fbO3S4LO2Q4K!xt,!t\$MQ4:!t5$M!s+$:!ui/4!ui/NO2O2!sM$!sz$6fdO3Q4A!su&8!su&O!vT'0f7feO3S4P!sx/6!sx/QO2f1Q4AQ4PQ4Qf0f3O4O4i2J2H!xK%J!s+$Cf0O5i2K2H!#BA$Ki2L2H0!s2$Lf0O!#3m$CQ4HQ4KQ!v}$Q4JQ4F!uG$L!tM/3!tM/R!v,%4:Q4N!sQ$!s+%MQ4:!ua%!v&05!sa/S!u+$Q!sV$OQ4PO2f0!s9$OQ4Pf3f1O4O4!u93!u3%!u,3O4!zl&!yj2!#3u'!y`%Q4HO2eQ4?g00ZXS4TQ3Y!sH$Q3\Q3]O3O6Q!|]+=Q2bQ3JO!},$U!|Q&g02=dS4VQ!s8'6!#=s%3HO2S4Wf0O6!#6C$!#hm$\3S4XQ1;f^O1f_!#JZ%5S4Y!tu,2!tA,<!tA$Q!}i4!xy%1f_O3S4Z!vo/0!vo/[!~N$2ei2M3evs!v9$Mi2N3mo'!s3$Ni2O3rs!#KA$Of@fAO=i2P2Hc!u&$Pi2Q5Hlong!sG$Qf0O1Q1ZQ2hO1!#^75Q2iQ2lg02?CS4\f[O1!#]e+2@?fZQ2c!sW'2nQ3og02AbS4]!#:;%ZO2S4^Q2cO2Q1kQ1mQ4^O1S4_!#Pq+!#>e+4]Q1mQ1kg02B:S4`Q4^Q4_!#>\%4_O2S4a!#>~0O<Q2p!u5$fQ2cQ4^O2S4b!uH&!#?w+!sb%cO1S4dg02B\S4eQ4bQ4c!#@2F!tT%4aO<O3f0O4Q4dQ2xQ2q!#]b'2s!#]u-!#?];!#?ABg02CE!#?ZU<Q3=Q3A!#Y:&6!#Z#IAQ3B!#@9+!#@'HS4f!#@-+1f0O2g00c1S4g!#7J&k!#XU$!#@B4S4h!#@E$!#b|&3h!#@;:i2R7Hshort!#Oe$RO4fJQ2x!yS$!w:&4_O2!w/[!v7BD!v7$!#]&&S4i!vo+4i!#CJO!#[N$!#CM$!#{1$!#[_%2!#[N2!#C`-2zQ3OfC!v70;!#~5&n!uo%3KO2ef9!#Rj5Q3SQ4\fZO1!#RU,T!s9+Q!#L//Q!#L&$3iQ25!#Km23j!#{P$4]!#]o%4j!#<A&]!uJ'!sO%l!sO$!#K[%4kQ4j!s@'n!s@-g02Ci!#KR@S1y!v^$S!s+$F!t`&4k!v9$S!s+$F!#KM&Q3oQ4]Q3H!#3c'!#^`+!#3[6Q4`!#K4%3r!#3K93p!#3@$3qO1S4lQ4e!#KJ'O3f5O4Q4lQ3uQ!#K&04fQ!{@03y!#HP=R!#HP65Q3iO3Q!#HK%5!#HK%!#D5$3{Q4;!#CK-!#ua%Q2_!#;R&!#Gx&_!#;]1!#Gs&mQ4DO!#Gp,aQ43!#G2$bQ45f5f4!#Ga,Q46Q47fbO1fa!sK%cQ48fbQ49O2!#H5&!#Ar,!#GG'4LO2!#G1B!#G%7O2O4Q!#<D1Q!#<'$4[!uT,^!#<<-!uT-nQ4Z!uT/`!uT+aQ4!#a4$!uT4aO1f`!uy+8fa!uT%!v$%4!u=\2S4o!#V'$M!#<y$!#<r$!}%24o!{/$!#a=$N!s+$O!u]%!$7A/0!$7A$!$0J-`O1Q3QQ1j!$01'3JQ3L!#3c'!$-C&3O!$-C24!$-C+!#`#%d!#`J-d!#`J&4pQ1yO3!#<@+!#=\$6!#Yi&!#_',B!#_'1f!#KR-4\f7!#3t52BQ!#A`$;O1fi!#A`&!xX3;!s7$n!#AH'iO3S4qO2S4r!xU,=!xU+k!xU<k!$@@%44flQ48f>!xU/1<Q4!$3;$0f3fkO3S4s!{$]2!xB7!#yk'hfg!$G$'i2T5Hcase!sL$T!s+$Pi2U6!#;7$!s6$U!s+$Bi2V3Hdd!s3$Vi2W3Hsl!s3$Wi2X3Hl!y_%Xi2Y2Hp!s2$Yi2Z3Hnz!s3$Zf\!yh/Q1h!yi5_O1Q3P!#jd$Q1h!$3}$4t!yw,Q!#Vg'Q1hO2S4uO1!z/3Q1h!z03Q1h!z14!#ny/c!z1+vQ4t!z1/4u!z&4A!z&2e!z&1!tN$!z'<!sD$S4wfh!z/3!y|0hO3!#H%$!x86!#g,+gffQ4wQ1I!#ID%C!tf0g!uK+x!#IV$XQ3YQ40!#KC&!#fZ$Q3^O1Q3_O6S4yO2ff!#IV&fa!#f@1Dfg!$&D9h!ux+S4z!s7&WO2!sX&!#fO5Efh!#fO0!sq+i!sq-{!s7&WO2!sX&!#f^2!#dc/EQ4{O2Q!u<$h!#fY/4|Q4|!#fY%4|!#fY,@!#fY%DLQ2SQ!u2'2>!u2&Cf0f2!#fE7h!#fE$g!#fE@DQ4z!t`'g!#fE7!y<84w!#4=34rO2S4}!vh2!sR%j!#tI%5!#<q&<Q4m!y`&2fjO3S4~!xv$5!#^_/3!#Ol+G!wI0k!{60y!#O{+4~Q4BO2S51O2S52Q52!vr&52!vr-!#t^&3S53!#[++4yO1S54!#[+%5!tV/!sR%5Q51!#?@'IS56!sb'yQ56Q!#Zu$!|5%!#Q{'yO3S57Q4q!uT%8!uR0!sC$9!s{$S5:!#ZR+57!sp$qQ!#Qs$S5;!vU,59Q4~O2S5<O2S5=!s[&58Q4KQ4BQ5<Q5:!#UG/4!t6&>Q4s!#ZD-5!s>&?!wM&4flO3S5@!t3$?!s+$@Q4RO2O2Q!sK+5fm!#Z9-7!sj&!#]g'0f6fnO3S5BQ4S!#Yz&!s3$!#Yz&!vZ$!#WaCQ5;Q4KQ!v;$Q5=Q59!ux$sQ3!|M$K!tj%!s:$R!u#&5@!ty%@Q4NQ4AQ4S!s?$AQ5B!#Y:&!s3$!#Y:V4}Q5;O2eQ54Q!#Xn$!#4Q+O3S5C!#Xq-F!zh0j!zh-S5D!zk&Q4VQ!s3'6!yg&!#A9/fJfKO=!s2$T!s+$P!s+$U!s+$B!s+$V!s+$W!s+$X!s+$Y!s+$ZQ19Q1:!#:h0f!$#N,!#:q2cO1Q4v!#:q&f!#~]'!$J{04p!#:w,!sK$3!#~G$!#:}6!sF$4f!t;%!#;-1!sB$5f4O3!#;73gO1Q4x!tX06f5!tX'!#BD2!sH&7f6!#:$%!#;J0EO1!#6l%!uv'8f7O3!#;??!sM$<f;O3S5EO1fl!#5:1!#B+&Q5EQ43O2S5F!#Ac%5!vR$!#B03lO1Q5E!#B1$mQ48!t1&=f<O3S5G!#B>$3f2!#B>%!#<L+lO3!#B;C1!#<l91=!xn$!t8$:f9O3Q1hO3S5HQ3z!s@,;f:O3S5I!s8$!#Dy&0Q4gg00cNS5J!tL%G!#CA%!tE%0i2[1!#8g$[Q1OQ1hf0O6!s[%dFQ4gf0O2S5KpB212L!|R%Q1ZQ5HO1S5LeQ5L!v]$I!#Ed$23!$3e$!#wa,5F!#=X$!yI4>f=O3!s]$!sG$!x1@BfAO3S5MO1fr!x17f4Q44fr!w}<rO1Q5MO2S5NQ44fs!x$,CfBO3S5O!x$=r!x$_!#G$'qfp!uE,@f?O3S5P!$V0%12Ti2\4Hdo!#F|$\f1!vK,5G!zX&Q!#{r$!vF@Af@O3S5RO1S5Sfq!#ea'5T!vL&44fq!vD+!u'9g02EoS5UQ5UQ!#XZ'26!#|~%!tR$1=Q5U!#3[$!#XC%5V!s;&1!#@,'!s[$2f1!s[&S5W!#:{&W!sR&3f2!#Xj,F_!#Xj%!$3:9]1q!z>$]i2^1!#f\$^Q!tu%5V!u1$]!s+$^f0Q5PQ4!$64$!t8$!s6%O3g02GVS5XfrfqQ5SQ1IQ3WfN!#8//r!#?q/5fl!#Ei1Ofr!#Ei9s!#Dv+5Y!s7&WO2S5Z!s[&!#El5Pfs!#El9t!st-[!s7&WO2!sX&6f0g02I:S5\Q3WfPQ5[O2fsQ1Ag02JQS5]g02KHS5^g02L@S5_ftO1f0Q45O3ftO2i2_2fd!vd$_f1O4S5`Q5`!#B;&`!#B;,K!#F/%M4Q2SQ5YQ!uF&NQ2X!$Q?$O2S5afef0Q2YQ2iQ4\Q5MO1Q2i!#7g$f0Q4\Q43O1O3i2`1c!t$$`Q2YQ5UQ43!z$$=!s`%f0O1!sT,!xT&2X!s}&!s<$2Q5Mf1O6!#8f%OO1Q5YO2f9O6O:!#G_5s!#G_$!w}%!vN%O!sX%rQ1AQ5]Q5^Q5_fs!v?,s!#=Z%_f0O4!#G`@!}2+DfCO3S5bO1S5cft!#Gt24ft!}/-S5d!#H#4!sq+EfDO3S5eO1S5ffu!#H;144fuQ45!#4[$O2S5gf0Q5gQ5g!x,'g!x,-5!#GB&!#^x/5dO4!#@67UfVQ1OO<pB212\!#\~$!sA$!#@E$\!#7|&Q!#=~$!v04!#3p'!#7$1qO1Q5RO2S5h!#7Q%8Q5M!#6t<q!#6t8!#6f92Y!#ap+!to$g02NUS5if!#=t$PQ27O2!#@'%!u?$1!sZ5Q5iQ25!#5<$!sM-!$GU$5O2!#:Y+?f>O3S5j!s|$f9O6!t3$j!#:k$1!#hW%3g02O2Q5j!#Ai%S5keQ5k!v-&pO1Q5PO2!vF%O1S5lQ2XQ5l!#<%&5lQ5h!#6K$>Q1:!s9&!sc%sO1Q5O!#<#FGfFO3S5mO1fw!#8\+n!wj2!#<,$x!#;\+HfGO3S5o!wf$S5p!wi8wO3S5qO2S5r!woL!#;W+vfuQ5f!#;F+a3Hfs!s3$af1!ug3tO1Q5bO2Q1DQ1:f0O2!uo=5oO1S5sfx!}85xQ5p!#;A>Q5Xfwfv!v],FfEO3S5tO1S5u!#8}%!#7M0w!#7M,vO2S5w!{@$t!{@%q!#931Tfw!#939x!sn-x!s7&WO2S5y!s[&!#935Ufx!#939y!st-z!s7&WO2!sX&6f0!#5^%UQ5zO2S5{fx!#5a/y!#5a$!x}'IfHO3S5|!x}&}O3fy!#5x'1O4S5~Q5~!#4+&~!#4+,P!#93%P5Q2SQ5xQ!uF&SQ5afjQ5mf3f0f>f<fBf7f2O@!#7f5x!#7f$w!#7f,TQ5xO2S60fw!u-0x!u-$5pO3fx!#7iO5|O1fy!yH5yQ5}!#7Z'61!#7Z=JfIO3S62O1fz!#7W4zQ48Q62!#5F,O2S63f0Q63Q63!vY&63!vY,Q5!#7X061!#7X9Zf[!|:0vO1Q5tO2Q1s!#3`$64O3S65g02QWQ5lQ64!sP&wO1Q5mO2S66!|g&3O2S67Q3g!sN$6Q64f0O4f2!#5%$!sb%67!#qa$!s4%5l!#3L+0Q4gQ!#K-&2!~k%!s#$!tx$!#J~$!t5$4O2!#K,%Q!#Jy&i2b3Heq!s3$!$ka$CQ1ZQ65O1S68eQ68eO<!#:#,ai2c1!#@N$c!$'I$!#61$NQ64!~z:5ufvf!#d0>v!#d0GuftQ5c!#d0+Q!}00u!#]`2ft!#cd'o!~l2Rfu!~l:v!}v,69!s7&WO2S6:!s[&!~l6Sfv!~l-5v!#4L%WO2!sA&!#cP<5w!ty%v!#cI/6;Q6;!zX';!~3-N!~3&R!~3$69Q!te&QQ5afhQ5ef0f<f:f@f5f2O?!~16v!~1%u!#cR@RQ69!vd'u!#cRI!#:z'5rO2S6<!}h55sfx!#cE?xO3S6=O2O2S6>!#cE65{!#c&/6=!#c&$6?O2S6@Q6@!vS'@!~,2YQ3fQ!#bp'6>Q1<Q55Q6?O!#bd+6A!#bd+6A!#bd/57Q5!#bW$6!#ar&!tB%C!#bJ25!#bJ'6D!uZ,59Q6=O2S6EO2S6F!s[&6B!#bJ%6EQ6C!sQ'>!v,&3fyO3S6G!#`5%!#b<+zO3S6HQ!#b<'6H!#b<5{!#b<$!#b/0|O3S6I!#b/,!s3$!#b/Q6D!#b/%6?Q6F!#b/%6G!#b/'!t]$!uq$!#b/&6H!tl$6H!#b/26I!#b/,6I!#b/V6<Q6D!#b/%!#at,60!#aV,!s3'!#aV8XfY!#aV/a!#6D&1021112G01!v@$2pB212a!s+$2i2d3Hnd!s3$d!sc-\n01121010201!s_0!#IH$1i2e3Hne!s3$e!s_-!#btMi2f5path!$;{$f!s+$`!#Tp$!#\W&!tM$!#xr&fLfDfCf=f<f;!#7+%!$+L$T!s+$!tH&f0O1n102!sZ$I00!us&1112E!u1%!s+$Ii2g3Hs!$hK$gi2h4Hmem!s4$h!s:'i3Hm!$h~$ii2j1i!s1$j!s+$!uQ0!u&&!#Vr-!#:U-Ci2k2Hh!s2$ki2l5Hminv!s5$l!v4/!sm'11!sm;m4Hro!$V&$m!tC+!sT:!w&%!sLCi2n3Hf!tU%n!sSEo3Ha!s3%o!t|Ep4Hsv!#TX$p!sTC!s+$Hi2q2m!$}u$qi2r2m!$B;$ro").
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
  intros ms mo fd buf count (Hsvc & Hfd & Ha0 & Ha1 & Ha2 & Hcnt & Hbuf & W) Hminv Hh.
  pose proof W as (Hb0 & Hc0 & _).
  set (i := sys_input segs ms (Z_to_bv 64 63)).
  assert (Hsp : forall o, syscall_spec i mo o <-> read_spec (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) i mo o).
  { intros o. subst i. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true).
  { apply access_okb_wr; unfold TASK_SIZE; lia. }
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - destruct (minv_fd_cases mo _ _ Hminv Hlk) as [(c & -> & Hk) | [-> | (p & off & d & -> & Hfs)]].
    + exfalso. rewrite unsigned_lit in Hk by lia. lia.
    +
      apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (errno_ret EISDIR) [] []) mo []);
        [exact Hsvc | | | exact Hh | exact Hminv].
      * intros o. fold i. rewrite Hsp. apply (read_dir_outcome _ _ _ _ _ _ Hlk Hacc).
      * intros rsp mo' evs. cbn [nstep]. rewrite Hlk. rewrite strip_mkEffect. unfold efferr, eff0. tauto.
    + (* The linux-process-semantics model reads at ANY offset (no position test on the scalar read) *)
      set (bs := file_read d off (Z_to_bv 64 count)).
      assert (Hcl : Z_to_bv 64 (rw_count_clamp (Z_to_bv 64 count)) = Z_to_bv 64 count).
      { rewrite rw_count_clamp_small by (unfold MAX_RW_COUNT; rewrite unsigned_lit; lia).
        apply Z_to_bv_bv_unsigned. }
      assert (Hlen : Z.of_nat (length bs) <= count).
      { subst bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
      destruct (wr_at_read_bytes_map ms buf count (len_word bs) W) as [w Hw].
      { unfold len_word. rewrite unsigned_lit; lia. }
      apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) [])
               (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo) []);
        [exact Hsvc | | | exact Hh | eapply minv_update_file; eassumption].
      * intros o. fold i. rewrite Hsp.
        pose proof (read_file_outcome_any (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) i mo o p off d w Hlk Hacc Hfs) as R.
        rewrite Hcl in R. apply R. subst i. rewrite in_wmem_si. exact Hw.
      (* NRead has no position arm (the merged nstep), so no Hpos here *)
      * intros rsp mo' evs. cbn [nstep]. rewrite Hlk, Hfs. rewrite strip_mkEffect. fold bs. tauto.
  -
    apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (errno_ret EBADF) [] []) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. fold i. rewrite Hsp. apply (read_ebadf_outcome _ _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. rewrite strip_mkEffect. unfold efferr, eff0. tauto.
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#+B=p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g0017S10g00O8S11g00BQS12Q12g006aS13g007DS14g007bS15Q!s%$g008GS16O1O1S17O1S18!s2%9O1S1:O1g001mp,4segsg02SYS1;f1f0O2f3O3g00RgS1<g005eS1=g006?S1>Q13Q14Q!t5'Q18O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Dg00]ES1Ef4!t@$<jS1FQ1Cg00>jS1GQ1Bg00?PS1H!u'%?nS1IQ1?O1!t|%JO2S1KO2S1LO3Q1<g02TlS1MQ1=Q11f2Q1HQ!u\$3!s805Q!uq'NO3O2Q1<!sE$Cg00gZS1Of4g00hkS1P!uD$I!sX/QO1S1R!sm'QO1!u0$cjS1SO3S1TO2Q!u/$f2O2!tb$!t%%Q1Of4Q1PQ!sb,5!t$$!s}&UO1O1Q!sj%V!sj'g011gS1Wg012GS1XQ1:f1O2S1YO1S1Z!t/+<g01RWS1[g01CAS1\g01BbS1]O1Q1YO2Q1[Q1YQ1\!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%G]!#K2$^O1S1_!#MZ$!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$ES1`O2O2!#an$XWS1aQ1WQ1XQ19g02UFS1bQ19f1O2O2O1g02UaS1c!#dV,Q1>Q19O1pB1000S1dg00kiS1e!#fF%lgS1f!#gc%!#eS$<Q1ag011JS1gg00UgS1hQ1B!#dD2I!#e$%S1i!#d:%jO2O2g02V\S1k!sJ$?O1S1lQ1Z!u:%H!#h<,!s%~!s%:A!vr,mO1!s$mS1nO2g00SBS1o!#l=$B1S1p!wC$CO2S1qO1S1rQ1r!x5$0n<S1s!#kv'0oOS1tf5O1Q!w-+5Q!vk+W9S1uf0O1O4g02XQS1vQ1qQ1:!s+'!#j-'2Xo!tA%f!x5$G!sr$!yB&f0O2O1S1wO2O3S1x!xT%Q1g!tB%g02YL!sc,O2S1yQ1wO2S1zQ1nO2S1{Q!u&+Q1tf7O1Q1yf0O4O2O2i202bspB0120i213iov!s3$1f0f2O5O2i224iov!sI%2O!s$2g004TS1|f4O1!uD$Dg008lS1}f5!zc$9cS1~Q1CO1S20O3g00;SS21!t^&f7f6Q1;f5f4O2O4!{P%!s+%f0!sv%Q1Ef6O1Q!#n:%Q!#n5'5!#n535Q!#n$1Q1Of7Q!#mD,5!#mD37Q!#lw+!w:':f4O2S22O1S23!#lm+Q1[!#IV&Q2!{|$[Q22Q!~E+Q!~@-Q!~;%!w%$O1Q!~6/dQ1e!wK%!}s5!xE+!ti&!ya$Q1kQ1lQ!tY$2!xB$Q1oQ!zT'!xK18!zJ/8!sg&S24Q!zH'Q!zC6!yj%!y=2:!y=0!y7%!y0+5O5!s:&!y$4!wj06!wj46!wj78!wj/6!wj48!wj85O2S25O1S26!wj:5!wj&5!wj@5!wj;8!wj=24!w['6!w[F9!w[/9!xD+!wXS;!wX?6!wX;Q1|!u@%!|[%}!t\$20O3Q!}<,;f:Q1;f9f8!}<7!x;'8!x;48!x;7;!x;/9!x;4;!x;88O2S27O1S28!x;:7!x;&7!x;@8!x;;;!}#F;!}#28!xJF<!xJ/<!}#+9!xMU>!xM?9!xM=!vz-<!wA/:!wA4<!wA89O2S2:O1S2;!wA::!wA&:!wA@9!wA;<!|V>9!w2';!w2F=!w2/=!|V\?!w/?:!w/9Q1|!u>%!|T'=!|T5?f>Q1;f=f<!#:j9!wK$>!wj/<!wj4?!wj8<O2S2<O1S2=!wj:<!wj&<!wj@<!wj;?!|,F?!|,2=!wyF@!wy/@!|,+>!w|UB!w|?=!w|;!vx-@!vx8=O2S2?O1S2@!vx:?!vx&?!vx@=!vx;@!{d>>!vi'@!viFA!vi/A!{d\C!vf?>!vf7Q1|!u<%!{b'A!{b5CfBQ1;fAf@!{b?B!wI8?O2O1!wC9!sG%@O2S2A!wM&A!wM@@!wM;C!{GFC!{G11WQ2A!th$!waCD!wa/D!{L+B!wdUF!wd?A!wd9!vS9AO2S2C!vS&C!vS@A!vS;D!zz>B!vD-C!vDHE!vD/E!{#\G!vA?B!vA5Q1|!u?%!z}'E!z}5GfFQ1;fEfD!z}7!v|6CO2S2D!v|&D!v|@D!v|;G!zQFG!zQ4!tN%D!|B&!w:CH!w:/H!zX+E!w=UJ!w=?E!w=7!v'7E!v';H!z%>E!ut3E!utJI!ut/I!z0\K!uq?F!uq3Q1|!uD%!z-'I!z-5KfJQ1;fIfH!z-7!vT4G!vT;K!yYFK!yY:H!vcJL!vc/L!yY+F!vfUN!vf?I!vf5!u_-L!y5>F!uP3I!uPJM!uP/M!y5\O!uM?J!uM1Q1|!uB%!y3'M!y35OfNQ1;fMfL!#<:9!v0$N!xiFO!xi:L!v?JP!v?/P!xi+G!vBUR!vB?M!vB3!xI+G!u03M!u0JQ!u0/Q!xI\S!u,?N!u,/Q1|!vM%!xG'Q!xG5SfRQ1;fQfP!~T:!x%-R!x%:O!uwJT!uw/T!uw\V!uw?Q!uw1!tY;U!tY/U!tY\W!tY?R!tY,Q1|!ut%!wP'U!wP5WfVQ1;fUfT!wP7!u95W!u9/W!u9\Y!u9?TO5!{b&!sY/X!tH/X!tH-1!tHPZ!tH=1fUO5Q1|!t9%!vS'Y!vS5[fZQ1;fYfX!vS7!t<4!u''Z!u'-3!u'P]!u'=4fX!u'%[!u'/\!u'&g02Yif^f7f[f?f2g01X0S2H!t2$!#CP2[O2S2IO2S2JQ1[Q2IQ1`O2S2K!#47+!#^4$Q1WQ2IO1S2LO2S2MQ1aQ2L!sD$mO1S2NO2S2OO2S2Pg02[LS2QQ2JQ2KQ2MQ2Og01Y3S2Rg00CiS2SQ11!t[$W!#qj$YXS2T!ti,!tA%g00;9S2U!sR$!#_b%2S2VQ2IQ2LQ!s?%!t]%WO<Q2RQ!s~1Q2T!sQ'WQ1`Q2N!sZ'!t{$XO<O6fGO4Q2Pg01Z:S2Y!#?^/\O2O2S2!x=$ag00UIS2!t%$2ZO1O2Q!sU&:f]O2S2\!sM$Q!sH&\O1O2g02\5S2]Q1N!#t$&!s%/6!#qA,2^O1S2_O2g00TmS2`!so$!tv$a!s}&2_O2Q!s?$g02\]S2bQ1N!s<$S2cO2!zJ%S2d!s/%!tZ'!si$eg00cNS2fg02]:S2g!s`%f1O3pB0000i232Ha!yt$3Q2eQ2f!tC'!t$+pB1123f1Q2Ug02]^g02^D!t1'O2Q2aeO1S2hQ2dQ11g00AQS2ig01Z_S2jO1Q12Q2jO1g01^SS2kQ11f!x>$lg01_OS2mQ11!sE$_mS2ng01`QS2o!s;'a<S2pg01a[S2qQ2qg01b;S2rg01b[S2sQ!sQ&Q2pQ!sG$Q!sB$c?S2t!t^$1cjS2u!y6$6O2S2vg01dMS2wg01f^S2x!y}'!#w9FI!s%H2^!#v{<!s$=S2yO2O4g01e4S2zO7S2{Q1~Q2qO1Q!u_9Q!uZ$Q!uJ$f7S2|g02^eS2}!s<$!uP%!xw$~Q14!te%3O4Q2zO7O8g01gA!s|,rO2S30g01gcf0f2!x]$149S31g01?TS32O2Q1=Q!s6$hUf0f2O2Q32O3dg01iA!tA$[f!t0$S33i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!zI$7!u/$af0Q2yO2S34Q2`f1!zR37f0!#JP2bO2O2O1fJO2i287__arith!t0$8i296__sat4!s6$9i2:!s6%3!s6$:!s<';5cstr0!s5$;i2<4cstr!s4$<i2=5Hcnt!sC%=O6Q1<!#7}'g02_HS35g01:_S36f!xs$f7f[O5!#8J;2`Q1w!uO$Q1aQ1zg01i`S37!u>$!#8J/S38!sr%!#7G%!sw'35Q36f_!t:$8f\!t:/38!s8&!#:k+`f_Q1;f^f]O2O4f0!sn3a!sn$:f^!sn2;f_O5g02`[!#:bHe!#:b<<f`f7O6Q1=Q2S!x+$qf<O2!#6Q%`O2O3g02a>fcfbf7fYO4!t/$=Q1>g02bSS39O1g02cKS3:g02L@S3;fcO1!#h'%bO2S3!sw$FQ39g02dCS3=Q3<!#_T&!{%%2e;S3>!s=$g015]S3?!#r2->Q39O1Q3:Q3;fd!t'+cO2S3@!t''Q3=Q3@!s~/Q3>!s8$Q3?!#?'/ffeQ1;fdfc!w>'!t23f!t2+eO2S3A!t20A!t23!sP%fO2!t9&g00HHS3B!t>'iQ1KO3g01;c!|%&gO2!zc$0E>S3Cg00F6S3DO1g00G4S3Eg00GMS3FQ!sk,l!sk$S3Gfkf!#?E$f5S3Hg01A4S3Ig01AmS3JQ3GQ1]O2S3KO1Q!s6&!$IG%2S3L!s9'^O2S3MQ!su&6O2g00JKS3Np-0Q!tO$KES3OQ!tR0m!tR&Pflf1O3Q3HQ3I!sx$P!tC$!t@&P!t@/Q!s9'!t@$RQ!sc&6f0Q3H!vY&kO2S3SQ1OfmQ1jO2S3T!#ew0qfF!#K:$S3U!sh+S3VQ3Vg00LnS3W!u-$VO2O9i2>5lemm!#<8$>g02g:!u_&!#?a%1J!#8&$0RIS3X!#g?%lQ1TO2S3YQ1CQ3E!uS%f0O1Q3QQ!u/-!t4$i2?1b!t-$?Q!sh/!u3$Z!sh/!uL&TO2O1S3[f0!sr4!sm6VO2S3\!sm-[Q3Tf0!s^?!vg$!tM$]!u75T!tT&VO2!sjC!#OM+iO2S3^O1S3_O2S3`!uL03SO1S3a!te@2SQ3^!s+$!s\%aQ!xF3:!u$%bO1S3!~+$d!sr-HQ3S!sX/f0!xp%e!sJ+O2i2@1n!t@$@!u;&!uu-f0Q3TQ!sz8!s;-!u$'g01F:!{d'1Fh!sS$]Q3ZQ3`!|6,4!us$]O1g02hX!sG$XQ11fjQ11Q2`f0Q!#D@$1HQ1@O1S3fO2S3gO2i2A1z!t8$AQ2H!#6o/EO2S3hQ3^!#3[$11Q1WQ3hO1S3iQ3_O3S3j!#H#,=Q2S!#J%$!sS$O1Q2SQ2Sg02iT!sf+f1!sI$!vR$!s|$2Sf1!#3?%j1!$}6$O3i2B1y!tc$Bi2C1x!s1$CS3kQ3hQ3i!|=&3iO2Q3^Q3_!s7'_O2O<f8O4S3lQ3jQ!#LF33bO2S3mQ1[Q3b!#L<$3n!#L<3!xb%oQ1aQ3c!#J/$3pO2S3qQ2QQ3mQ3nQ3oQ3p!#Ju8!#Kp1Q2VQ3b!sp$!tt%!t+$r!#K[:!sQ%3r!#K[&!#KP$VO4S3sQ3qQ!#KN1kO2O2S3tO1S3u!#K&+!s7%vO2S3w!#KR+lO2S3xO1S3y!sQ-!s7$zO2S3{!sQ'qfIO2S3|O1S3}!sQ-!s7$~O2S40Q!#L%$!y_$41Q!#KP'3f!#KP&Q3g!#K@'4!s/+!#Ja&!#K-$3f!#K-+!xT$3S44!#K'/!sk,!#K'$S45Q2hQ42!{@$iQ!#J]-Q2lQ!#JI%Q2n!#Il82jT!#GL8!#GcB2k8S46Q!#J&+!#Q%$47!#GS%!shCQ46Q2~!#H$&7S48!#I/JQ2|Q!#H}%~Q14!}x$!#Hr'S49O8Q30Q3!#Ez$!#F8$5!#GX$!vq$!#GP$!$3q&0!$3q30!$3q%S4:!#Gj$!w927f0fsfjO2S4;!#GM$!#G,$!#G90D5cstr1!s5$D!#G?$!#G7$!#G-$i2E5Hleq!#G=$E!#XR%3]O2g02k_S4<fjQ!}l%!{N%3uQ3wQ3yQ3{Q3}Q!z/+1HQ1AO1S4=O2S4>!z7,4=!z7+!#5B$!sH%?!zB,@!s/'A!zB04=!zB5B!zB0!sk,!zB'C!zB$@!#PK$0jS4DQ2jg01[KS4Eg01\7S4F!sD$2m9!s-&b!#RY$iN!yQ&g01\`S4G!we$!#@$'4HO3Q!s;&]O2S4IO3S4Jg01]IS4KO2S4LQ!t=$Q4L!{g'O3O3!{kMQ!z9,g02nCS4M!{yV!{n$2[O2S4NQ2wQ2v!zP+O!{8QB!#Q#+7S4P!{5G4!#Jv$a!#P\$2!zv%4?!#Jg$!zx,Q!zp=!zg;!z^%O2O6O2O6Q3hf8O6Q3\fYO6Q3Yf]O6Q3Mg01I;!#G&0O6Q3Lg01JP!s>5Kg01Ke!s>3O2i2F1o!uL$FQ3CQ3DO1Q3EQ3Ff2!#Gv$!#>+%!#B]$!$Pt$iQ1Sg01?1!s4%O2dO3S4QO!$+k&3iO2S4R!sh&6!v/$!t-$XQ11Q3i!yp$=!#B7'g02ngS4Sf0!~V$O2Q3U!{t$12A!sZ;f0!sM12UQ1CQ4RO2Q4SQ3i!sp$g02oG!s3%!~7B41Q43Q44Q!#8%&p-0!t@$1!{O'EQ!|\$!{~'^O2S4T!s:'HQ!|2%UO3Q4KO2!{{,S4V!#\H-5S4W!sX$!s+$!#\T$2O2f2g01_1S4X!zo$O4f1Q!s2+S4Y!|\DO!#7o+!sH:M!#:&9ojS4Z!sB7f4O6!|SB!#]E$7O2S4[!}6$!}G%NO2S4\!}A+]O7S4^!toC!#:YE4[!sz+_!su+!#3?94OQ49O7O8O8!~'Ci2G4__x!#Fk$Gi2H4__p!#[$$H!xu,!~G%0O2S4`Q1<f3Q1af2!uc&aO2S4b!#:k%2f3O3S4c!~},3O2S4dQ2`f3!{H&!#kf-!#34-!s+$G!s+$H!#s}%!#iV+!#Ax$rO2O1S4eO2Q4e!#Om+NO2O1f4f7f8O6S4f!#3{Y3O6!#;_%!|Z%<!|M$!|JA>Q4AQ4BQ!#:1&!|J-!{c+Q!{'h!y\D!y//P!xkG!xc%!x[34`Q4bQ!x1%!x#'!#8%1!x#>Q!wD\2!#\_$1Cg030NS4gQ4RO1Q4RO3S4heQ4h!#O2&UQ1CQ1=g031PS4ig032KS4jg01M:S4k!$ZP$Ofn!#T#$4l!#LO$33GS4mfGO!#?T$!#R?&dQ36fmO1Q1dQ1=Q4iQ4jf0Q4l!#Vj2GO2S4nO1S4oO2S4pO3Q!su0Fg00bUS4q!u9$1Mo!#BC&TO2S4rO1!u+%!t0%Q36fnO1f0Q!so5?g0182!#YT+4rQ1ufFO1fNfBO6g019J!u''!sB+!uX$4BfGfk!t&&!{1'lO2S4sf0f;g024jS4t!#NT14nO2S4uQ1[Q4n!#NT$4v!#NT3!ul%wQ1aQ4o!~Y&xO2Q2QQ4uQ4vQ4wQ4x!#NQK4n!sm$U!z0$!t%$y!#NQ:!sQ%4y!#NQ/!#S4+4n!~{&kO2S4z!#S4'4oQ1WQ4zO1S4{O3S4|!#S4?3k!t7,4zQ4{!tk'{O2O<f:O4S4}Q4|!#R45xO2S4~Q1[Q3x!v^%50!#R44zO2S51Q1aQ3z!v^%52O2S53!va$~Q50Q51Q52!#R4Lx!sp$!#R4$!t+$4!#R4;!sQ$54!#R40XO4S55Q53!#R42mO2S56O2S57O1S58Q!#Q9'57O1O2S59!#R4+nO2S5:O1S5;!sN-:!sN%<!#R1+KO2S5=O1S5>!sN-=!sN%?Q!#?W>_O2Q4J!#?F&4V!#H<,!#6YE!#H+U47Q2w!#<b+Q4]O7!#6}N!tA\!#I<'!#I9DwQ!#?N'!#>&$!#8;F!w,&!zY0f1O2Q1af!#@L$!#sH$11f1f2O3S5@!sS22O2Q4a!#8[3!#8U'!#rP+:fqO2O1S5A!#6C+M!s8%Bf4f5O4!#8x,!#8f<4Q!}-%!zh%58Q59Q5;Q5<Q5>Q!yO+!yR4g035e!s-%6N!sH$lO2Q4TO3Q!#F%5!yf,!#Ey33O2f2Q!#Et7!z9C!#DpF!%Zx%2S5C!#Cn/!#Db^g01eTS5D!yA%g0377S5EQ!#PE'1lO2S5FQ4[O3O3!#F<+1!~&$G!tP4!u=?!t4'Q!t/%5FQ5C!s|'!sq+!z]Ki2I4__x!#;N$I!xI,5@!zA$gf1!$9+$f3O2S5HO!$8z&!sB$2Q!s8+!#@2?If0Q5AQ5B!$2$+t!$2$%f5fQO5!zUG!tB%Q4s!$:e%4o!#N{$7O2e!zoE!#^wSQ!$#N-{!vkCS5!vZ$34!~5&y!#TE0S5J!#}-4q!#}-%YO2!uvK3vQ1cO2eO9i2J3Hin!sA$JQ3Tg01O<Q3TO1O6Q4kQ3PO1g037ZS5K!#s=0O6Q4gQ3UO1S5Lf0!#D2$!#AY$4kf3!#CP$mQ4QO2Q5L!#Aa$!#@}&90!#A}&Gfkf<O4!#4h$g03:JS5M!$Q=$!u\&f3O2!~G$!#Cz'o!#Cz'1>Q1:O1S5Ng03;CS5Of0fI!#x+$1:Q56O2!#Cj+3<?!sd&fHflf=O4!uW$!#ud'o!uM%1Q!u`,!s9&!uQ$5NQ5OQ4kf5O1fH!t2'f4!#|B$3=\Q4k!$xd$Ofp!um%4g!#VY&~!u:&12Q!$}a$2SO2S5PO1f6Q1:Q2UQ1:f0!#7i%:f7f0!sT&9!s8&9!s8%=!|c$M!$H9$!v@'1O2S5Q!#bx&!tw+<O1fO!tw+2O2!#{|/wfvQ1;fuftO2O4i2K2Hg!y|$Ki2L6Htotal!s6$Li2M3Ebs!s3$Mf!#Ww$:f8Q2iQ19O1S5R!th/M!th-Q5RO2S5SO1S5T!tl2;O1fN!wq,R!vf%1li!to'vfuQ1;ftfsO2Q1Kg01n?S5Uf5g00@SS5V!v{&2[O2S5W!t]$!%%]$:!#:J$X!s9$qO1S5YQ5YQ2ig00C1S5ZO!~#$5PO1S5[O6S5\O2fu!sG%DHS5]O1fo!#\G1=fv!#\G&!#Zj$uO2S5^Q1OfwQ!#\5,!#;x'P!#{%%5_!sb&6O2Q!#}#&Q3OQ3Ff>fw!#|h&!s{%vO2Q1OfxQ1j!sx5Q!sx%!s\&6!$$x$!tt&f1g00L6S5`Q3DQ5Uf7Q!uL$w!u`$]O1O4O3S5aQ5aQ!#|L$5aO2O9!|+$>f;f0!~G$>aQ!uJ'!tP$!u3'Q5^fPf?f>f9!#]s%5TQ!#H^$11f0Q2[!#]k/!#cg%5bQ5MfPO1f2O6O<O2!vj%!}'-w!|p$!vy&!uD-0Q!u?+6!u?%v!u?/O2e!#Ny'Q8S5cQ10Q12!sF$!tn$:Q5RQ1:Q3E!$,K&0f2fyO3S5dQ1M!s;':f0Q5RO3S5e!s9&5cf3g00S\S5fQ5WO1S5g!{E&!t,%f1!tW+3S5hO2S5iO2Q1o!#w]$!sm$!#K+-f0O2S5jQ1[f0Q5QO2O2S5k!t<,4Q5fQ3eO1S5lO3S5m!t:/2g03@HS5n!|[$]g03@dS5o!yC&y!{N%pg03AZS5qQ19f0f!tf$r!vD%O2i2N1k!vJ$NO!$Wj-!u^&XQS5sQ5Uf9!w+$!#3J$<Q5dQ!uQ%t!$3%+Q3XQ5cQ5sQ5\O1S5uQ5c!v~&!vr1Q5R!vs&vQ!v:7!v'+S!v'%w!s;$!un1Q!ui'Q5pQ!uP&!s{&x!{0%y!th+!uO5!yd$!u2%i2O1r!sM$OS5z!u:'\Q5zg00YcS5{!y7,1fxO3S5|!uC&5v!sy,2Q5\O3S5}!tt/0!xx/~!tR%!ua-!uO%!ta&Q5VQ3eQ5XQ!#4;&Q5ZO1Q5[O6S60!yy3!uu,!x['x!x[$61Q!uw&62!uw3S63!t?0\O3S64!u~$!#?'$!tc$}!s+$|Q5~O2S65O2S66!x20!um%64!xp$!uI>4Q!u,$!wO3S67!t>+6!yc'67!s^/!th%8!w?,3fzO3S69!xq1!v{,6:O2O2!$7@%0f4f{!#>N%0f|!~X$!wv47!t3$!sv/5!sv/;!tx%<!uS<8Q!wZ36!wZ6}O2S6=O1S6>!w]&!v&/S6?!zT/8!un&@!un,1f~!t33!ts-AO!#`I'i2P3mo'!t$$P!ue66!ue44!sp/B!x7@7!ub45!ub6|O2S6CO1!u_6O2Q1MQ6<Q6?!yQ$!uX-~!uX$!uA%!$nv$!yu&@!s;&!u@39!u@47!u@/D!vp/:!sR&!t;&p+01A!s'$!sg18!sg/E!xh%Ff0!tE0<!tE4:!s\/G!tE/=!sR4;!sR,!sM,>!tl5E!s'$!sb1<!sb,!ti%H!{N%5cf?!sh%!#4b+c!s_/?!tC71!y{&I!tF0I!s'$O3S6J!sh/@!tI1!z%'Q3rsp!xJ$Q!sT/>!t>-3X!s='!s;'!s6+!tY'!u#$!tZ$K!x_$JQ!#5y$i2R3e!%BZ%RQ5{Q!sF%!tz+H!s'$O3S6L!tL-!t5+!w[-MO2Q2U!t9%O2S6N!st$LQ6MQ2U!st'!sJ%!sl2O2S6OO4O4f?f0O6i2S1H!t_$Sf@f0O!#NK$!$5w$2n210100001012!s/$!$$|%Si2T2_!s^%T!sR'01!sR9f0O1!}7<9!}747!}76~!#8O$P!#8O'Q!}:/!t'<:!t'48!t'5p+01@!t-%R!~?4Q!|<$!t$5<!t$4:!t$9B!t$%S!t$$S6T!t'%!so$!#A`/!w^$UQ1[f1!#>[%!}'0!#Ig&!$:l$O2S6V!#<>8!}S3!tc8C!tc%W!#?D%1Q5RO3!uo%Q!}:%!tj03O2S6XQ1[f3!tj4@!tj04!tj%Y!tjG>!tj9F!tj%Z!tj&4!tj/!#i<2f5O2S6[Q1[f5!$-x$6\O!$a^4f5!te%]!s=$!s5$!#Hr$6^O2S6_Q2QQ6[Q6\Q6]Q6^!#iBJf5!ss+!$Gq$!t7+`!#iI9!sX,6`Q1]Q2[Q5bO<O6f1O4Q6_!$AD2bO2S6a!#bv$p+01GO2S6b!ve&1Q1WQ6aO1S6c!s1$bO1S6dO3S6e!#mKB6aQ6!$>Z&6cO2Q6bQ6d!s7'dO2O<fUO4Q6eQ!$e~8!#3f%S6fO2S6gQ1[Q6f!#m]$6h!wI6Q6fO1S6iO2S6jQ1aQ6i!#me$6kO2S6l!wI$gQ6hQ6jQ6k!#meK6f!sp$!u-%!t+$m!#me:!sQ%6m!#me0sO4Q6l!#mb1!#9%$2S6nO2S6oO!$dw,6oO!$eA$!%I}$!s=&f9!s<&Q5S!s=+5T!$ej,p+01LO2S6p!st0pO!$f7,qfhO2S6q!sH0qO1O!$-[&!#_h2!#fv-!#f^%f1Q2l!#foP!#lg]!#g4$UO2S6r!#lrG6rQ2wQ4N!#lr'!#n=+!$-R83O6!#e\G!#~J'!#lf/0O2!$`>%[O2O2f2!#e43!#5D&=Q5cfJ!#@E4Q!s'$!#4h0H!#>z0Q1Wf>O1f8O!tq%8i2U5cstr!s5%Ui2V!s5$!#c%$V!#c%@i2W3Hk!$@@$W!#<N$i2X2H!#Q~$X!#<ZB!#:T$!sL712C!#=$/n21!sD'2!s/$!s'$!sF&5!#>H4!t@;Q!#MY$64Q5t!s/$9!#Mb08Q!#L0$!#=;;5!#<933!#>@5zO2!#HN9!#M3&!sq$!#Dc4!x:&f6f}O3S6sQ6;!#:^'10f7f~O3S6t!u'1I!#Hp'!u':2!u'%!#?n0!#Dw+!s8$Q!t4,5f|O3Q6B!tH%!tS$!s/$!tE2K!tEBQ5\!tF$S6u!tI6!#P2'8!#@a$!#P5%p+01AQ10!w$/9!#Gf310f1!#>Y$3!tb4G!tb:6uQ!#?R86W!#@}%v!ws5!v?-PQ6E!#GuD!u8%C!tk:!#Vz;!tk11Q!tZ9!#HW&!t6+!#C;%!u{5MO2S6wO2S6x!t<C!u?+!#Cu&!tB'S6y!#Hb%!t:%O2g03B9Q6xQ6yQ5{Q5vQ6w!#j0$Q5RO2!#JB%6MQ6NQ!#I,$O3O4f9!}V-9!}b6!#I+9f6!#IXLO4!#]w&!#[Z9gO3!#Y?%zO!#[C?lO3S6{Q!#ZS4Q66O2eQ5ug00ZXQ5W!#De$O3O6Q!#`$$8Q!#`$$S6|g02=d!s7'6f>f5O6!tp31=Q1:!#ry%vO2Q5RO3Q!tm41!#_m+!#sR-!xJ$}O!#_6'6{!yW1!{D,1!#_|'6}!#Er&O!#_v92Q6!~Y$5O2S6~O2e!$gx$\3S70Q1;fwfvO2fxf2!wV$5Q!sJ$!zV%!|2%!#3Q$fHfIO=!s2$K!s+$L!s+$M!u5$:!uo%f<Q4DQ19!$]s$!#DT'5M!%6=$!#nV&!sJ%2!%mu$O!#pG2?O1fRO!#nY&!sR%3f2!sR$!#3W$!s<'4f!t2$:!se0AO1fT!se'!$_?&Y1l!t|$Yf0f?f2!#sZ1@O1fS!sY+?!t645f4!t6+!uE%UO1Q1w!#k;%Yf2f@f!#tW%!sF%T!ue-f@!#vA,!sy'6f5O3S71!s|$!#E},w!x4&0Q4t!#F>11\!sv&5O2S72O1S73O1S74O2!sP0gQ1WQ!sF%!%o8+2S76O2Q2RQ!#~[%aQ11f!|w%C!s4%!#xQ$BSQ1a!$bp%!$Eg$B!sK'!t/'!#Fz+74Q76g03C1S77Q!#Fo%!s%%W!s%$!t1-!s1,2S!#Ku+0O1!uh&CQ73Q76Q!so%!sr,\!sr+Q1g!$Zf,!s\&g03CVQ72Q75!s|&75O2O<O<O<!#L;2UO2S78!#G4$fyO2S79!#L8-78O1S7:!s1$9O1S7;O3S7<!#L8B78Q7:!tJ':O2Q79Q7;!s7';O2O<fHO4Q7<!#L89fzO2S7=O2S7>Q1[Q7=!#L5$7!#cG&!xu07=O1S7@O2S7AQ1aQ7@!#L5$7BO2S7CQ2QQ7>Q7?Q7AQ7B!#L5K7=!sp$!u'%!t+$D!#L5:!sQ%7D!#L50fO4Q7C!$:q2{O2O2S7E!#Jo-7E!#K9-9fDO2S7F!sH0F!sH/:f}O2S7G!sH0G!#K}0ZO2S7H!sH0H!t41;O2S7I!sH0I!sH$!$,-W!$JW-!#KlD!$1c'47!%,<,!$[6E`!~81f!$eY,O!#Jh/!$,o,f=O2!#Zm$!#J&$!#Iy$!#IpFO4!#3y2!x8$71!#{@$efAf4O6!sJ7fA!sI%!#}L1Df}f0O3S7JQ3HQ6CQ1Of~!#}E7WO2S7KO1S7LO2S7M!sa&!#}K5Ef~!#}K&6=Q1Op+01@!#}G7X!tb%!sX&6f0!#<r?!%VH%!%1?$!#{N%2!#{N&!#sD7g010MS7NQ5Pf?g03D:S7OfY!#9j$O6!tg%!#=J+P!#=J&fEO3!#A~%!#Bv+7PQ7P!#~Z%7P!#~Z,B!#~Z%E<!v_+!uc$!vB'Q6CfWfCfFfEg03F^f}fQO2f!$w$$!wh-!#_X$7Q!s;$af0Q1c!tM&!$uY,7K!}$&{O2S7!$,0+7L!|?$RO1S7SO3S7T!#5lCKQ7!%?7&7LO2Q7RQ7!#8G&7SO2O<fJO4Q7T!#5l:|O2S7UO2S7VQ1[Q7U!#5l%W!#5l7UO1S7XO2S7YQ1aQ7X!#5l%!~w$[Q2QQ7VQ7WQ7YQ7Z!#5lLU!sp$!u'%!t+$\!#5l;!sQ$7\!#5l0hO4Q7[!#5l2}!#5l$]!#4</]!#5J0~O2S7^!sH0^!#5J0[O2S7_!sH0_!sH$5IQ!$9a5!#If%!~{$iO!$9dK7Q!$9d$Q5MfW!$+z$f3f1O@!yT&!$fA/7J!|r;7F!|k31!|k@Q!|f%>Q7OfX!|a'f~!|^->!|^+D!|^5O!$f~%g00Z>S7`Q1C!s%$!#Hp$DQ!#rk$@O1Q1FQ1C!t/%Q1<Q3D!$-K/!$/T,p+01Cf3O3!vg$!u3%!#G[%4S7aO3Q70Q1;!#O%'AO2!sY$Q5sf3O1f2f1O5!#7Z,R!s+$Pi2Z3eff!s3$Z!vP$!$/u/!sz+A!u#%2S7b!t1$!#H~&S7cQ1oQ5c!#Vj+5cQ5sf0O1f4O3S7d!u=4Ef5!u=%DQ5`Q5cf0f3f2O4S7e!vc+Z!#9W/!t{&!s+$Q!&9q$^KS7f!t%4@f0O3f~g00^dS7g!xY$!$=-$!uM1c!wR-}f2O!%P'%1|f!$6v$7h!tL;!#7M$O2i2[2x8!tz$[Q1K!#SJ&DQ1Ef~O!&7F+!x@ABQ1K!v&%AQ7aO3S7iQ70Q!w'&!x&B!w{%S7j!w~>@f~!xw%A!wx,k!wx0!wg6D!td+CQ!wZIS7l!sr$!wX1f~!$7H$}Q!wQ+S7mO1S7n!t~3kQ!w9=S7oO2S7pO2S7qO2fwQ5{Q7jQ7q!v|27i!~l+1<Q3FfI!u:$!$8n$!#<k>JO2S7r!#5m$s!#<qL!#3+%DQ7Of^!#<g-E!#r98D!#;K$t!#3A'J!#3A$S7u!#3D-!u~%S7v!u'AI!zG%S7w!#5-SCQ7Of]!u$/D!#]S0!tn&I!tn'x!tn/Q3FfJ!s[$f!x@$y!$1h%7y!u#AK!#@q43!t|GEQ7Of_!t|/F!v~9E!#dR$!u3&K!#7>4!tw%f5f0O1f!#g$-120!#[B,!#9K+7v!zA$F!$?:&f4!#4Y$!$Y4$!uc-!wK0!sR&5f4f3O4Q!v\2!s]0s!s]56f5f4O4Q!y'/!~/,D!{9$!~2%EQ5sf6O1!sW$5!#}>'!w?4LO2S7z!wB2!t<&8f7f6O4!wNGFQ7Of`!wN/G!yL-!#zO&0fL!w?,!t]&!#}o&!t]%M!xv4!tZ&9f8f7!tZ/!#}{6!tZ%GQ7Ofaf1!tZ,H!y&9G!}&%{!#~%&fM!tl'!vr,H!sO&p+01IQ5sf:O1f9f8!vr$1<Q!#~:&!u5%O!u5;<f;f:!u50Y!u5;JQ7Ofd!$Og$!u5%K!u59J!u5%|!#~L&fP!u5'g00a@Q3D!$%T1!#|p$7}!tH;KQ7Ofe!&Ip$O6S7~f<p+01L!$%a:K!tO$80!tO&5fQO3O4S81f0O!$<t&!tS$7~!#jj-!s{%!#o=0;Q8!#s8'!s^'>!u306!#Do$!u09LQ7Off!&G6$!$&&$!t;'=p+01M!t;1<!uE9L!#3%,6f!$&8+!xz+M!sL&p+01NQ5sf?O1f>f=!xz%!u&$!$'y08!w7$8!u,<NQ7Ofhf8!u,+3X!y5&!si+9!si%3!si;OQ7Ofi!&Dk$O6Q3D!uq,Ap!#wE$S84!ut/@!ut9P!ut-:fV!ut%S85!uw/Q!sO&S8!zV$RQ5sf1O1fBfA!#?k+0!#D\%!tS%@!sY%!wF0?!tP9O!ye%7!tS&9fU!wI+1<Q84Q85Q70Q!tJ,!vG0;!vG%8!vG;QQ7Ofkf;!w2&!u'&!#rv'Cp+01S!#rv-T!#rv1D!u+9!%N0$89!u+&>fZ!{k%:!#3L-U!sP&S8!s5$V!u33?!{C?UQ7Ofo!#f|$O6O1S8<f1fE!w80P!tx/C!tx9S!tx%=!tx&=fY!v~%!#sm-8:!#DV-!t|'8!}i$Vf0O5!t<$!#ru0!uS$UO3S8>!$Ra/Z!#mz$!#Ip,!uj0>!ww%?!um;TQ7Ofnf>!um,@Q!$S:1Q8!$B+,O2S8AO2S8B!#?Q@[!#AR%8C!ti,8<!#qA$8D!t+/!vd8U!vd%E!vd&?f[!x^%!#?^,!sC+0!sC'GO!#om,S8HO2S8I!#uE-UO2g03H?Q8BQ8IQ7`Q2SQ8Hf>Q!$PW%!$7>+>O2Q1[f>!uE&ZO2S8J!#68,5cQ8@Q5fQ8?O1S8KO3S8L!vS28:O3S8MO2f:Q5{Q8LQ8MQ!$A&$8K!$@i08:O2O4!#v\&!}@$>!#sY4!yv&S8N!xc%8AO!#s_F!{}+!#<#'<Q!wJ1!vv9Q8OO!#sc7e!}&,T!tb&!v}$Q8@!s-&:O5efD!#x:,D!#xrMA!#xr;0!sR,i2\2HspB212\!sR$!s+%!$,v20!$,vG0!$,v-!sx%2!sR'!s~%!#ub-ZQ5{Q7lQ7p!#M[4!#79'!v0$BO3S8P!wL,@O2!x;$!#zl$!$]L,4!}'%!$-#6!$\\,5!|N$!#43-3!#JT0r!wt5!u@$0S8Q!#U|<5O3!#Uy4!#Q8'!#Uz+4f3!#ID,Z!$U&-!sO$O3S8R!#8%+E!v9$!uq'DO2S8S!ut98!ut&AO2S8T!uw>9!#3G%U!uz/!$H=,7{!uz@V!uz=9O3S8W!u}4I!%dS$8Xp!#F_$!v$&2f7!v$1!#8s0!uj'C!x];7!ug&;O2S8Y!ug>8!ug&Z!ug/6!#Ik0!ug>[!#3J/8S!#3=%Y!#3=KEO2S8\!#3=,!tW?!#3<&\!#3<4!w?0!w-%!vr2!s3$!vu3f0!u4-\!u4&T!#7''!#5n-FO2S8]!#;S0f9!w-&D!tP2!xi0;!{e6K!{e+J!to/Jf9!to1S8^!{k&!tY-H!$+#&!tV+<!tV&GO2g00dFS8_!t^=>!t^6N!t^+M!t^/Mf<!t^1Q4qQ1:fQQ1:Q5!$'L$0f1!$#[%FfEO3S8`fD!$$:%:Q8`!tx%!s]$!sM&GfFO!$$}$2Q19p-0f0g00c1S8aQ2fn10112Y0002!s%$!#73%]1!t<%]Q1SQ5Rf0O6Q8aQ8_Q8af0O2S8b!#6R$i2^4Hnil!s4$^!u0&T!s+$^!#8h10!$T6C!zw48]!zj-!#3+>!zj']!zj9!|%FGO2S8cO!$0<1:!#7I3!$T_9H!#@p$d!tY,c!tY3Q!ys$!tV46o!tA1<!tA4!$Tx,!#Qo'0Q6n!t/,!sy&!#Um/!uQ,JO2S8e!uQ3=Q5fQ6V!$1#&!t;'!#Qm,!#Q['1Q8e!#Ju+!{O;?!{O6O!{O+N!{O/Nf=!~x7!#Un/!u6,L!u1%!u3/@!u3$Y!u33!$Tq9N!#Ne,4!s~,MO2!#MC-!t$%AQ5fQ7}!t$3!#N=,!#N''5!sq,N!sq'!v==C!v=6S!v=+R!v=/RfA!#=065cfCQ5f!#J++7O!#}b$!$E8'fQ82!#kc%!#LH7!#L6'!v|-R!u1%S8f!u4?2!u46W!#<<%gp!#N]$!u7,VfE!#<?;!$cN/B!ww9R!ww-8!ty,Q!w++!#N<-f!s1+!u4;!v7$8!vG%FQ!t~81!t~3012RQ7`!sw=!wL+!%BC$8h!t-'!vB0V!xP+U!t?/U!wZ-!#Rd&:Q8N!wP%i!t[/Q5VQ!#Wq<SQ7Ofm!#Wq&S8j!#Pt%!ty$Q8j!us&3O1S8k!tn6U!tn+T!tn%Q8j!s4%8f!w0$!#LO%k!$+<,!#lz$[!se$!#lzD!#?U'!#ltQVQ7Ofp!#dL-W!yC9V!#ht/!#@<$!v^,NO2S8l!#jp%!tw/8CQ!#lUR!#VS%!ta-VQ8GO4S8mO!#l>1\!ym'3!#n<%8nQ8lQ3Ff]!uA$f2!s@'fG!|o$0!#j\E8n!#j\-5c!y1$h!#UbA:!y1'o!x^%8iO4S8p!#S5%!v&6!t&-8!v$B;!v$/!#Q%4;!#Q%&4Q!v@/!#SF$1!#TO/!&xR$f:Q!#TE&!t],8p!wb&!u8'!|I6!#\/$O4S8qO3f6Q2U!se,q!#T:%!#Gm$SO4O4fC!#R&A!#P|>!#QJe0!$XB20!$XBO!t@9!$Hn/Q5{Q7nQ7oQ7m!}o2Fp!#}o&!}oA!&aL$2S8r!}rTAQ7Of[!|7/!#879A!}r0G!x3'sO!#sk3S8t!t}AF!t}'u!~6T@Q7OfZ!t}/A!#Ly,R!tn+F!tn'v!~M3G!s[$f1O3S8w!#3s%8w!u#AHO!#weXBQ7Of\!t|/!#=x,6S!t|+H!#5`4!#3x%2!#wVK8t!#3x'!$#Y%!#wP3!w60!sL'Q!vA2!sW0r!sW8!xb-Q8a!#GP'!#xW0!sT'!#xQ$Q!#Fu0!$#X$!sU7!#uWE!$#[%!#uW,!$#[,!$#I'1!$#I&O3!ts%!#F4,!#x`4!tM5!#to;!#v~%!#to,H!#LP54!#vl,4q!t64!s6'!s-$p-0f0Q8aQ2fi2_1m!#OP$F00023012C12_12R!x`&!#ON$!tu'!#uD<HQ7Ofb!#uD&p!#x-$!#75'!#Ll&5fN!tu%!#PF'b!#_h3T!#`htQ7neQ!#`Q68PQ8!$d''DQ1}f3!$3h,3O1O2f0Q!#^'38V!sZ01!sZ-1O1!#FS/PQ8[!$3y,}p+01F!sV,!s5&fXfYO4!uu&!#8,_!#h'%4O4i2`5Hcha!&MP$`i2a4Hbs!&,Y$a!s+$L!s+$!$ZD$!$ZJ/i2b3bs!%47$bi2c2b!t>%c!t^&!#Uq%102!w<%?!$Y$$4f3!$mo%M!s+$Yi2d2CA!s2$d!t:'212Li2e4Him!&Q>$ei2f6Hcnt3!#<v$fi2g3Hs!sC%g!s+$0i2h1i!s1$hi2i2Hw!t]$ii2j4Hfd!$ZR$j!#VT<i2k1!ui%ki2l4Hleq!s4$li2m5Hlen!#W>$mi2n3Ho!$o#$n!wB?!sp%o2Hh!sR$oi2p5Hmin!'KI$pi2q5Hbuf!%/f$qi2r4H!'Kf&r!xBH2!#>cBi2s6Hioto!%1z$s!#j_'!s|:i2t4Hrom!s4$t!tRCi2u4Htot!s4$u!sTEv4Hcn!sT%v!tXEw3Ha!#7w$w!sSEx3Ha!s3%x!tVEy3Hfd!s3$y!sSEz4Hsvc!s4$z!tVE{4!x?+{i2|2!t6&|i2}2m!&,|$}i2~2m!sJ%~o").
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
Proof. ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#Ebyp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp'2g006aS10g007DS11g007bS12Q!s%1g008GO1O1O1S13!s/%O1S14O1S15Q!s%1g00F6S16g0017S17Q17g00BQS18g00DHS19O1g005eS1:g0149S1;g03HYf6O1g015]S1<O3Q1:g03I^S1=g03Jhf:f9f8f7f6f5f4f3O8g03KnS1>f2f1O2S1?O3g03M8S1@g03MVS1Af6O1O1Q1;g00;9S1BQ1;f0O2S1CQ1:Q1;Q1@Q1Af7O1O1f0O3!s9$!s?-9!s?,:Q1=!s?$=f1g03N]S1Df9g020SS1Eg03OgS1FO1f8g00AQS1GQ19O1O4S1H!s^%Q!tg$P\S1If<!va%Jg006?S1Kg02bSS1LQ1=g02cKS1Mg02L@S1Nf8!v6$A4S1Of;O1O2g03Q\S1PQ1Df9Q!tK$RfS1QO1f8Q!tF+i201xi211fn10112000021012100!t_%g02e;S1Rf>!vC$!s8$3SZS1Sf<O1Q1HQ1Pn010!s#$!sf$!sL+T`S1Tf=f<f:!vT&=g03UcS1Ug03VhS1V!u-%3W_S1Wf8O1f?g03XVS1Xg00UgS1YQ14f>O2S1ZO1S1[O4S1\Q1PQ16Q1=f9Q!yI$B1S1]!yr$8Q10Q11Q!zB+2S1^Q1=f4!sB$!sK%5O2S1_Q1=f2!sf%C1S1`!w|$!sL+g00CiO2S1aQ1=f!uK,YTS1bg03Z\S1cf!sp$d!s[$!sv$3Q1>f>!v~+2S1eg03[\S1fi222zsi231pi241l!w7%2!vT%20123124S1g!t8+\fS1hQ1hg03]DS1iQ1Wf>!vM$^LS1jQ1Vf>!z9$EQ1XQ!vH%DO2S1kO1S1lf5O5S1mg03_AS1nfBf>Q1lO3S1o!y4$`NS1pf3g010jS1qQ1_g03aTS1r!vB%f5g00>jS1sQ14Q1lO2S1tO4S1u!uU$_O1S1vO3S1wO2O2Q1>g03b4S1xfBf5Q1tg03c:S1yg03d4S1zg03dkS1{!u=&O1S1|Q!tF$Q1ug03eeS1}!sC-~O3S20g03f[S21!s?,22g03gUS23!s:-4g03hPS25!s:-6g03iES27!s:-8g03j<S29!s:-:g03k7S2;!s:-<O8f>O2O4!x9,Q1f!{N-100!{\01Q1fi25;eff_copyins!xO%5!sU%!xO'!sM$6:!sM&iesi272m0!sR%6!sR,7!sR'8!sR$unmap!sx&8!sx69!sL$write!sL&9!sL1i2:3effi2;1rn0112:00016112;129122128126125!uM3!zL&l0S2=!~'1Q!}@3Q!|y/!{v'8Q!|i/!|\/Q!|H/2Q1e!uA$<2u!u9&<!|&22>!s^'hQ1mQ1pf2Q!z<+Q!z7+Q1yQ1zQ1|Q20!yw+Q22O3Q24Q26Q28Q2:Q!xRY!xC;!x/==9eff_zero!uM&=!sc:!wx2!wl7=12<!wl@m4S2?!#6q3n>S2@g03n[S2Ag011JS2B!#38%?O2S2CQ1[O2S2DO2S2E!s^+oTS2Ff?!sC$!xUF!#6P'!x`<g02NUS2GQ1dg040^S2HQ14f5fEO3S2IO!xs&!#9F2!w<00!w<:0!w<-!|7;!wGg!|5&!#<F+41KS2J!#<F0!y\1S2K!#=t'Q2@Q2Dg042@S2LQ!#;=$O1O2O1S2M!|^$!#>F'438S2Ng02ngS2OQ2Cg043US2PO2g00UIS2Q!s^%RQ!#>~/44MS2SQ2QQ2C!sG%T!t#-hg044jS2UQ!#73$!tN$S2Vf?Q!#8:%!xz$WO3S2Xg045dS2YQ!#7B$!sR&Zf?Q2WO3O2S2[!~_p!s=%pf4!}p'!#:+&G!tk'!#;1&FO2S2\O1S2]O2S2^O4Q1vO3!#:%%46_S2_fGQ2^g047gS2`Q1Wf@O1!s:$O3f@!~WA!#40/1!#40&a!#40+2I!#40%!tv1EQ1tO4S2b!t\$S2cO2O2S2d!td%95S2efB!sL$!#4V+1~!sl&2bg04:?S2fQ22!u^&EO2S2gQ2BQ2g!s9%Q1tO2O2O3!#5$a1!#5$W!#4sm!vk&2Ug010MS2h!uz$VQ2ZO3!yx&S2i!yva!#9''!wI$!#8t$!wD2!wA&Q!#?Y$j!s7,!#9&~!#9&=!w$nS2k!uu'X!vfba!vf0!{+/g04;;S2l!#Av%!{i%3!zH~!zHwP!tk?!s4<0!s4L1!#=<+4<MS2m!#B&12EQ!#8t'!#8V-!#8&-!#7m-!#6v<!#6kF3!x>$!vH&2!vH1S2n!#7</!#5G&!#5J'3Q!#5+&og04=QS2pfBf>!#5Q%!#Bl$!y62>]S2q!y6R!tn+<!x84!vs0!yNZ!y6F2!#4X3!#4;@2!wFDg!vm,2oQ1o!#F9,!#4C02jQ22!#4&~!#4&?!#Ap:!vRI!#AX%S2r!#4&C!#3w>!zD9!z2$?dS2s!z2CA5S2t!z2~!z2~!z2&!#4B~!#4B2BAS2u!#4BbiQ2k!#JGgQ2G!xr$!#J=$!#H5$COS2vO1!#EL$w!#JH~!#JHpS2x!wrrDDS2y!wrfrQ!tim!zjY!s4M!t]BQ1>f7f6O2O3g00RgS2zg04ELS2{f9f8O2Q2zQ1:!z#$9O1f7!~c+3S2|!s@'aO1S2}g04FiS2~f:O1!sM$aO1S30O3O2O2i2>1HpB112>i2?4Heqb!s4$?f1!#g</!#M@$31g01?TS32!#gE+Df8Q1EQ1F!tU04S33Q1>f6f5O2S34O3!|W$5Q17!u''!s1/!uD&!su$5f4f3f2O4Q1>f1f0O2O3!sG'6f6g00@SS35f5!t;$^O1S36Q1v!s%$GQ1`O1Q30O6!s[,7f2f4!u#&!vN&1f3!uv%pB1000S37!t0,5Q35f4Q!s{D!sj$!s{/0f2!s{%!uB,!#l$&4Q1?O3S38!t>%Q38!t>,7Q35f6!t>E3f5!t>1!uL$!u;,g04Gc!v\'!vW$6f1n211!yo$10!#j,$000i2@3evspB012@i2A2m'!s2$Ai2B4evs1!s4$Bi2C2m!s2%C!s+$;!s+$:S39!x:@37!yX$@!s+$A!s+$B!s+$C!s+$;!s+$:S3:f0f:!yQ+9!yQ'f8f7f1O!wW-:Q35!sN'!vE9S3;!vH/8f9O3Q2|!wR$!sm+;Q!sL19!#3u$!vn,!#X?+3!s^%2{f;f:!|{4!ty+!se%2}Q2~f<!tY%!wV$f0!tA&=!tA2<f=!tA1;!}n-3<!t8,7f=f>!sQ1<!tD-!tj%?f>!tj4=!tj7@!tj57f?f@!t/1?!tZ/=g00RIS3>Q16Q3;Q16!tC&CfBO2S3?!tF2A!sc/@!tI,0!tI&S3A!zh%012:Q3>Q17fBQ17!s|+0!uA%!sb-Q3;!sc+B!sc+A!sc$!z4'!tB%!#3M-!ss$C!v640!tn/CQ3!u;$D!sz&@g00YcS3EQ2{fBfB!sd3!t6,!sj,F!sj&Gg04I4S3HfBO1Q3EQ!s@$Q1B!sc3O2S3IQ1BQ2}Q30O2S3JO4S3KO4f@!}b$Af1O6fCf5O6i2D2H!}1%Di2E2H0!s2$E!#5e$n200!~2+!#9+%!sF%!s+$!#63%n21!sL6212>!s+$!sR&!s+$?!ub$;Q31Q!#y~%Q1!#xG%Q1@Q1If;O1O1Q1KQ1L!s;$MQ1Nf7O1Q1Of:!#EQ$P!#8Y+Q!#8Y0!#?K$00!#w22Q1Rf=!#w,&Q1Sf!x^$3!#w$9Q1Tf<f;!~9$!s7&UQ1V!tT%Wf7O1f>!#_5+=O2O1S3LO4S3M!#lE+8!w\$!#LWT!#ug/=!xA/N!#A|'2!t~%!#A|&S3O!sg'h!s%$iQ1W!uf%jQ1Vf=O1O1fD!u%,CO2S3PO1S3Qf5O5S3RQ1nfAf=Q3QO3S3SO2!#Qe$!#`115!#b%%3QO2S3TO4S3U!#`<$3V!#md,Af5Q3T!#NQ&{!t[&O1S3W!sx&3U!#dE%!s>&XO3S3YQ!#t\$!s:&ZQ!#tW$!s5&[Q!#tR$!s5&\Q!#tM$!s5&]Q!#tH$!s5&^Q!#tC$!s5&_O8!wm$!#Og~!#Ogn!tZ3!#EN$=!zS2!z+E!#gjN!yu-!#sE23`!yu,3R!#f;$!x_=3WQ3Y!xV,3ZO3Q3[Q3\Q3]Q3^Q!wT~!wT4!#s8{Q2?!wT22@Q2AQ2BQ1ZQ3LO2S3aO2S3b!sE'Ff>!s>$!wwF!#OLRfDO3S3cO!x3'!#5%1!#OA~!#OAZ!#7h'2J!#7h1!xu0S3d!#8k+2@Q3aQ!#rY$7!#rY'3e!#rY-Q2NQ2OQ1ZQ2PO2Q!#rE%3fQ33!sJ-SQ2QQ1Z!sB%g!#r@-Q!#r;'!t0$S3hf>!#5K&!xC$iO3S3jQ!#r6'!sM&kf>Q3iO3O2S3l!}Jp!s=%!#r65F!#r6+2gO1S3mO2S3n!#r+-Q2_fFQ3nQ!#qz$?O1!s5$O3f?!#qzU3o!~e-c!#qz7DQ!#8d$p!#8d%qO2O2S3r!#\S%A!sG$!#3-,X!#3-&pQ2fQ3ZQ1k!|Q$k!#qf%3T!#qf'!#3I^!#qf~!#qfPQ!#qa$3hQ3kO3!yK&S3s!yIa!#7G'!w0%1x!w04!w,+!#<Y$t!s7-!#7F~!#7F~!#7F'S3u!uu'j!vfbo!vf0!zp0!#q\$=O1!{K%3!z>~!z>w!#d@~!#d@/Q2m!#@62bQ!#7m'!#7T-!#7<-!#7+-!#6?<!#G^H3o!vC+2!vC1S3v!#6]-!#4|'!#5#'3Q!#4a&wQ2pfAf=!#5%%!#jF'!y#-q!y#R!td+!#qM~!#qMP!#4#A!#KtC!#K?-3wQ!#JW$!#4/73tQ3Z!#3n~!#3n?!#qMh3x!#3nC!vJ?!z:93wQ2s!z$Bt!z$~!z$~!z$&!#4%~!#4%1u!#4%bsQ3u!#Hpiw!#H\~!#H\pS3y!wNqy!wNfxQ!tdm!#pr~!#pr7Q!#nF$J!uF$!$Wu-I!#Z+%!$Wu3If?O!$Wu7!#^J2<!#^J$?!#[[$z!#^M%=!#^M'<!#^MHB!#^M-@O1!sk,F!sk1S3{!#^f=Af@!#ge$!s7%UQ1V!tp%Wf<O1fC!#\c+BO2S3|O1S3}O4S3~!#Wc+=!#9sX!}J/>fB!#^i,4!|v,!#>@$!|v+S4!ul+!#^i,B!#^i'B!wJ$I!u+,HO2S42O1S43f5O5S44Q1nfFfBQ43O3S45O!#^i@43O2S46O4S47!#M'$48!#Y0,Ff5Q46!#^i/!tQ$S49!sx&47!#Px%!s>&:O3S4;!#^i%!s:&<!#^i%!s5&=!#^i%!s5&>!#^i%!s5&?!#^i%!s5&@!#^i%!s5&AO8fB!#^i~!#^i~!#^i,!zV1!z+E!#TEN4!#<O2!yu-B!yu,44!#S&$!x_=49Q4;!xV,4<O3Q4=Q4>Q4?Q4@Q!wT~!wT4!#^i~!wT2!#^i'3PQ3}O2S4CO2S4D!sE'FfC!s>$!wwF!#^iSIO3S4EO!x3'!#5+1!#=3~!#=3Z!#7?'2J!#8+1!xu0S4F!z9'@Q2@Q4C!#^i%<!#^i'4G!#^i53P!#^i/4HQ3{!sJ-SQ2QQ3P!sB%I!#^i8!$jM$4JfC!#^i&!xC$KO3S4L!#^i+!sM&MfCQ4KO3O2S4N!}Jp!s=%!#^i5K!$Qy2JO2S4OO1S4PO2S4Q!#^s2KQ4Q!#^s%DO1!s5$O3fD!#^sU4R!~o-E!#^s7IQ!#8n$S!#8n%TO2O2S4U!#I~%F!sG$!#38,:!#38&SQ2fQ4<!uJ&IO2S4VQ2BQ4V!#^}%46!#^}'!#3]^!#^}~!#^}W4JQ4MO3!y_&S4W!y]a!#7['!w:%1x!w:4!w7+!#<m$X!s7-!#7Z~!#7Z~!#7Z'S4Y!uu'L!vfbR!vf0!zz0!#^}$BO1!{U%3!z>~!z>w!#^}~!#^}3!#;t04DQ!#8%'!#7h-!#7P-!#7@-!#6S<!#GrH4R!vC+2!vC1S4Z!#6q-!#5-'!#51'3Q!#4k&[Q2pfFfB!#53%!#W{'!y#-q!y#R!td+!#^}~!#^}P!#4#A!#L0C!#KS-4[Q!#Jk$!#4/74XQ4<!#3n~!#3n?!#^}h4\!#3nC!vJ?!z:94[Q2s!z$Bt!z$~!z$~!z$&!#^}~!#^}3!#4%aWQ4Y!#I+iw!#Hp~!#HppS4]!wNqy!wNf\Q!tdm!#^}~!#^}81>!$FN$!$Dp'=f!$EJ%3<!$C9+>!$D\,!$P$&F5Heqb0!s5$Ff!$P%-I!%,:%4^Q!$O|-!#_D0;!#_D$>!~w%PQ1Df<!#_A';!#_A@>f:f9O2S4_O3Q3z!t%%O1Q1B!s1'f0O!$N1$!s@'!tB$=!tB%@O1O2!#a6$!tb%!sN3?!sN%B!sN,!u80f1!u#&A!u#+@!u#C?f>O2S4`!w-+Af@!w-&=!w-,B!w--S4a!w1'G4Heqo!s4$Gf1!u%8@!u%%CO1O2g00<jQ1L!$S-%!u3&PQ1>f@f?!$V?%bUS4b!s?'=Q1=p-0f0g00c1S4cQ4cg00cNS4di2H1ci2I1m!}S$H00032012I12@0000i2J1epB012JS4eg00cjS4fQ1>!uY%f0O6!st%dFS4g!uh$?!$IM1fD!un0hf0O2!$Eh3G!s+$1f0O1!uu5>!uu%A!uu&9c!sC$!us,Df@!wr+!$LC+4Q1>f>f=O2S4iO3Q39Q3:f0fB!sR+!$L2'f@f?!$Q90B!$Q9&Q!$Q9;4j!$OP-@fAO3Q3=O!$Q9/CQ!sL1AfBO!$NB/!yq,3O2Q4hf!$PX&E!s`2DfE!s`1C!s`,S4kO2S4l!sT,EfFO3S4m!sW/D!sW/n!zg&GfF!$MQ3E!sO,!x3,H!x30o!tv&7fGfH!tf1G!t5/pQ!$P_$4jQ!$P_'K!#V6$q!tD2I!s^/rQ!$PM5J!$PM+K!$PM&4r!tq+Q4j!$PM&4sO!$PMMKfK!}c&CQ!s`-@Q!$P-$JfJ!sE&F!sE$Q3HfJ!$Oa'4sQ3IQ3JO4O4fHf0O6fIf1O6fKf5O6!$O8$!$O2~2Gi2K1o!#4F$K0102111210!$]4$!|w%G!s+$K!s[-F!w@$;Q4^!$Og5RfAO!#o<,?O1!#7f+F!#7f0S4t!#o<=@f?!$XN$!s7%UQ1V!#8h$Wf;O1fB!#\8+A!#^X$uO4S4v!#h3+<!#A47!#o9Q!$WP+2S4w!#@&'2!t~%!#@&&S4!$#}&!#o9-!v#$jQ1VfAO1O1fH!u%,GO2S4yO1S4z!#o9${Q1nfEfAQ4zO3S4|O!#o9AzO2S4}O4S4~!#]I$50!#iX,Ef5Q4}!#o9/!tQ$S51!#Y,&~!#aH%!s>&2O3S53!#o9%!s:&4!#o9%!s5&5!#o9%!s5&6!#o9%!s5&7!#o9%!s5&8!#o9%!s5&9O8!wm$!#o9~!#o9~!#o9&!zS1!z+E!#dmOw!#Lc1!yu,5:!yu,4{!#cH$!x_=51Q53!xV,54O3Q55Q56Q57Q58Q!wT~!wT4!#o9~!wT2!#o9+|Q4uO2S5;O2S5<!sE'FfB!s>$!wwF!#o9SHO3S5=O!x3'!#5%1!#MG~!#MGZ!#7<'2J!#G|1!xu0S5!%JV'@Q2@Q5;!#o9%;!#o9'5?!#o96|!#o9/5@Q4t!sJ-!#o9$|!sB%A!#o98!t0$S5BfB!#5K&!xC$CO3S5D!#o9+!sM&EfBQ5CO3O2S5F!}Jp!s=%!#o95J!#o9+4VO1S5GO2S5H!#o/2JQ5H!#o/%CO1!s5$O3fC!#o/U5I!vE,5=!#o/7HQ4}O4S5J!#8d%KO2O2S5L!#Z0%E!sG$!#3-,!sg'5JQ2fQ54Q42Q2BQ4!%Aw%Q4}!#n}'!#3I^!#n}~!#n}W5BQ5EO3!yK&S5M!yIa!#7G'!w0%1x!w04!w,+!#<Y$N!s7-!#7F~!#7F~!#7F'S5!$Dr&5D!vfbI!vf0!zp0!#n}$AO1!{K%3!z>~!z>w!#n}~!#n}3!#;`05<Q!#7m'!#7T-!#7<-!#7+-!#6?<!#G^H5I!vC+2!vC1S5P!#6]-!#4|'!#5#'3Q!#4a&QQ2pfEfA!#5%%!#g{'!y#-q!y#R!td+!#n}~!#n}P!#4#A!#n}D!#K?,5QQ!#JW$!#4/75NQ54!#3n~!#3n?!#n}h5R!#3nC!#3c>!z:95QQ2s!z$Bt!z$~!z$~!z$&!#n}~!#n}3!#4%aMQ5O!#Hpiw!#H\~!#H\pS5S!wNqy!wNfRQ!tdm!#n}~!#n}%Q4_O3!$M,-!$Nr'RfC!$Nm3RfE!$Nh8!~u%SfD!#]P$A!#]P'!#l7,S5T!#]P=EfDfBO3S5U!s:'UQ1V!#kN$!%dt']O4S5V!#V>+A!#8NX!{}/>fF!#]D,5W!zI+!#<s$!{Q+S5X!sg'!#]D,F!#]D'FO1O1fM!#]D+LO2S5YO1S5Zf5O5S5[Q1nfJfFQ5ZO3S5\O!#]D@5ZO2S5!uh$^!#K^%_!#Wc,Jf5Q5]!#]D/!tQ$S5`!#GL&^!#OS%!s>&aO3S5b!#]D%!s:&c!#]D%!s5&d!#]D%!s5&e!#]D%!s5&f!#]D%!s5&g!#]D%!s5&hO8fF!#]D~!#]D~!#]D,!zG&!~1'!z+D!#RxN!yu-!#]D3i!yu,5[!#]D%!x_<5`Q5b!xV,5cO3Q5dQ5eQ5fQ5gQ!wT~!wT4!#]D~!wT2!#]D'4yQ2]O2S5jO2S5!%h@'F!#3'$2!wwF!#]DSMO3S5lO!x3'!#4u1!#;f~!#;fZ!#70'2J!#|A1!xu0S5m!z9'!#]D$j!#]D%@!#]D+n!#]D54y!#]D0oQ5T!sJ-SQ2QQ4y!sB%p!#]D8!t0$S5q!%ux%S5r!#]9+!sB&s!sB&O2S5t!}?p!s=%!#]95O!$ML2NO2S5uO1S5vO2S5w!#]C2OQ5w!#]C%HO1!s5$O3fH!#]CV!#K`-l!#]C7MQ!#8c$y!#8c%z!#O`${!#HN%J!sG$!#3,,a!#3,&yQ2fQ5c!uJ&MO2S5|Q2BQ5|!#]M%5]!#]M+!#3R]!#]M~!#]MXqQ5sO3!y{+}!y]a!#7P'!w:%1x!w:4!w7+!#<b$~!s7-!#7O~!#7O~!#7O'S6!v%'5r!vfbx!vf0!zz0!#]M$FO1!{U%3!z>~!z>w!#]M~!#]M3!#@?1kQ!#7v'!#7]-!#7E-!#75-!#6S<!#]MIx!vC+2!vC1S61!#6q-!#5-'!#51'3Q!#4k%62Q2pfJfF!#53%!#VK'!y#-q!y#R!td+!#]M~!#]MQ}!#K}`!#KH-62Q!#J`$!#4/75~Q5c!#3n~!#3n?!#]Mh63!#3nC!vJ>!z::62Q2s!z$Bt!z$~!z$~!z$&!#]M~!#]M3!#4%a}Q60!#Hyiw!#He~!#HepS64!wNqy!wNf3Q!tdm!#]M~!#]M'`O3Q!$H`+L5Heqb1!s5$Lf!$Lk'R!$FH$2!$;v2SfC!#]?$@!#]?'!$E\,S65!#]?44iO3!#]x'!#^f-S!#^R+!#^f'SfG!#^f8DfE!t@+D!t@/6!#^Y5>!%l8%67!$Kl'EfD!$A|%k!$Co+F!$Co-68!v2'M!v2$!$P-$M!v2,S!sV%!%xm/D!tc+C!tc/9Q1>fBfAO2S6:!$H^,F!sU+!$EO'fDfC!$H^0F!%pg$4l!$H+-G!%p|'4mQ4nO2Q!$Eo'6fI!%qA1HfIO3Q4p!sg,7fIfJO!$F;/H!u#+!s}%q!$E:1fL!%ph6KfL!sm1K!sm,S6;Q!%pc4OfN!$HE3M!s[/<!$G#6N!$G#+O!$G#&6<Q!%p;POfOO2Q!%oq+!$Fd%N!t`$3GQ3HfNO1Q3KO4fLf0O6fMf1O6fO!$FN~!$FN,M!yq1!$Eu-PQ!yO$!$R8'4eQ4fQ67!$Q<%Q4gQ68!$Pm7Mi2N1bn0112N01!~b%!$GG,M!s+$N!sW-L!tT'!~S%!$GK4T!zb$AO!$F\0?!#h/$!%[%%mO4S6=!#a%+@!#:57!#h/Q!$N\+2S6>!#9''!#GU$!#:3'S6?!sg'!#h/,E!#h/'EO1O1fL!#W<+KO2S6@O1S6Af5O5S6BQ1nfIfEQ6AO3S6CO!#h/@6!~6$DO4S6E!#VJ$6F!#bN,If5Q6D!#h//!tQ$S6G!sx&6E!#ZI%!s>&HO3S6I!#h/%!s:&J!#h/%!s5&K!#h/%!s5&L!#h/%!s5&M!#h/%!s5&N!#h/%!s5&OO8fE!#h/~!#h/~!#h/,!zD1!z+E!#]nN!yu-!#h/26!#_g,6B!#\I$!x_=6GQ6I!xV,6JO3Q6KQ6LQ6MQ6NQ!wT~!wT4!#h/~!wT2!#h/'2\Q3mO2S6QO2S6!$%x&2F!#3'$2!wwF!#h/SLO3S6SO!x3'!#>K1!#FH~!#FHZ!#Ax'2J!#Ax0!xu1S6!#g>-@Q6Q!#h/%?!#h/'6U!#h/52\!#h//6VQ65!sJ-!&ae$\!sB%W!#h/8!t0$S6X!%l,%S6Y!#h/+!sB&Z!sB&O2S6[!}?p!s=%!#h/5N!#h/+5|O1S6\O2S6]!#g}2NQ6]!#g}%GO1!s5$O3fG!#g}U6^!~Z-S!#g}7LQ!#8Y$_!#8Y%`!#D|$a!#R~%I!sG$!~{-H!~{'_Q2fQ6JQ5YQ2BQ5Y!#gs%6D!#gs'!#3>^!#gs~!#gsW6XQ6ZO3!yg+b!yIa!#7<'!w0%1x!w04!w,+!#<N$c!s7-!#7;~!#7;~!#7;'S6!%X'&6Y!vfb^!vf0!zp0!#gs$EO1!{K%3!z>~!z>w!#gs~!#gs3!#@'1RQ!#7b'!#7I-!#71-!#6y-!#6?<!#GSH6^!vC+2!vC1S6e!#6]-!#4|'!#5#'3Q!#4a&fQ2pfIfE!#5%%!#`q'!y#-q!y#R!td+!#gs~!#gsP!#4#A!#KiC!#K4-6fQ!#JL$!#4/76cQ6J!#3n~!#3n?!#gsig!#3nC!vJ?!z:96fQ2s!z$Bt!z$~!z$~!z$&!#gs~!#gs3!#4%abQ6d!#Heiw!#HQ~!#HQpS6h!wNqy!wNfgQ!tdm!#gsw!#fL$!$DY%!#fH'TfFfEfCO3!#fL1TfHfGfE!s>'!$F86UQ1V!#\e$!%XG'PO4S6i!#U3+E!#7NX!z}/>fJ!#\9-j!yI+!#;s$!zQ+S6!$:p&!#\9-J!#\9'JO1O1fQ!#\9+PO2S6lO1S6m!#\9$nQ1nfNfJQ6mO3S6oO!#\9AmO2S6pO4S6q!#J^%r!#VX,Nf5Q6p!#\9/!tQ$S6s!#FL&q!#NS%!s>&tO3S6u!#\9%!s:&v!#\9%!s5&w!#\9%!s5&x!#\9%!s5&y!#\9%!s5&z!#\9%!s5&{O8fJ!#\9~!#\9~!#\9,IfHfFO3S6|!}4'!z/D!#Q{Oj!#:,1!yx-}!yx,6n!#\<%!xb<6sQ6u!xY,6vO3Q6wQ6xQ6yQ6zQ!wW~!wW4!#\<~!wW'!s7'!#\<&6@Q4!|r$~O2S7!#9^'F!#3-$2!wwF!#\<SQO3S71O!x3'!t~/!#\<~!#\<aE!#\<'D!#\<;7!#Ba'!#\<$~!#\<%D!#\<'73!#\<56@!#\</74Q66!sJ-SQ2QQ6@!sB%5!#\<8!t0$S76!%iN%S77!#\<+!sB&8!sB&O2S79!}?p!s=%!#\<5S!$EE2RO2S7:O1S7;O2S7<!#\F2SQ7<!#\F%LO1!s5$O3fL!#\FU7!#pk'hQ71!#\F7QQ6pO4S7>!#8f$7?O2O2S7@!#GQ%N!sG$!#3,,!&GH&7>Q2fQ6v!uJ&QO2S7!|Z$7A!#\P&p!#\P+!#3R]!#\P~!#\PW76Q78O3!y{+B!y]a!#7P'!w:%1x!w:4!w7+6tO3S7C!s7-!#7O~!#7O~!#7O'S7!%{d&77!vfa!{R+!zz6!#\P$JO1!{U%3!z>~!z>w!#\P~!#\P3!#;i070Q!#7v'!#7]-!#7E-!#75-!#6S<!#GjH7=!vC+2!vC1S7E!#6q-!#5-'!#51'3Q!#4k&FQ2pfNfJ!#53%!#UN'!y#-q!y#R!td+!#\P~!#\PP!#4#A!#\PD!#KK,7FQ6!'>9+!#4/27CQ6v!#3n~!#3n?!#\Ph7G!#3nC!#3c>!z:97FQ2s!z$Bt!z$~!z$~!z$&!#\P~!#\P3!#4%aBQ7D!#Hyiw!#He~!#HepS7H!wNqy!wNfGQ!tdm!#\Px67O3Q!$B'&!$Az2TfGfFfDO3S7I!$E55UQ1V!$E8$!%ET'GO4S7J!#U3+D!#7:X!zi/>!%_g,2S7K!y5+!#;_$!z=+S7L!sg'!#\<,I!#\<'IO1O1fP!#KF+OO2S7MO1S7Nf5O5S7OQ1nfMfIQ7NO3S7PO!#\<@7NO2S7QO4S7R!#JT%S!#VX,Mf5Q7Q!#\</!tQ$S7T!#F8&R!#NS%!s>&UO3S7V!#\<%!s:&W!#\<%!s5&X!#\<%!s5&Y!#\<%!s5&Z!#\<%!s5&[!#\<%!s5&\O8fI!#\<~!#\<~1!$B@$6!$hc$!#d:'U!$>q%Q!#n}+AO4!#dG1!sK$G!sK%!$,x%\O4S7]!#dW6!zx'I!zxgN!zx/^!zx=_!zx6N!zx+N!zx$U!zx,TO2S7`O1S7a!zx%bQ1nfRfNQ7aO3S7c!zxCaO2S7dO4S7e!zx&f!zx-Rf5Q7d!zx0!tQ$S7g!zx'e!zx&!s>&hO3S7i!zx&!s:&j!zx&!s5&k!zx&!s5&l!zx&!s5&m!zx&!s5&n!zx&!s5&oO8fN!#d6~!#d6~1Q1>!%o4$S7p!$R@'IfH!$R@%p!$O&+J!$R@-7q!$R@&O5Heqb3!s5$O!#7D+U!%0^%Q!$`V+ZO4S7r!#7Q/PQ1>fFfEO2S7s!$Kj47p!$Kj,7q!$Kj7O!t@&7r!$K5/!|5$H!|5gM!|5/t!|5=u!|56M!|5+M!|5$T!|5,SO2S7vO1S7w!|5%xQ1nfQfMQ7wO3S7y!|5CwO2S7zO4S7{!|5&|!|5-Qf5Q7z!|50!tQ$S7}!|5'{!|5&!s>&~O3S80!|5&!s:%81!|5&!s5&2!|5&!s5&3!|5&!s5&4!|5&!s5&5!|5&!s5&6O8fM!|5~!|5sQ7sO3fI!y`$BQ16f0O2S87!yv$6fJ!#7D$6!s5&L!#7S-6!yp,!z9bR!z9-88!z9<89!z96R!z9+R!z9$Y!z9,XO2S8:O1S8;!z9$8<Q1nfVfRQ8;O3S8=!z9B8;O2S8>O4S8?!z9%8@!z9-Vf5Q8>!z90!tQ$S8A!sx&8?!z9&!s>&BO3S8C!z9&!s:&D!z9&!s5&E!z9&!s5&F!z9&!s5&G!z9&!s5&H!z9&!s5&IO8fR!z9~!z9t1>!%~,%8J!#7:'MfLO2S8KQ2zQ6;!#7=+2!%}T&8LO!&3P,P4Heqs!s4$Pf1!x/$8!'Zd$8M!y|%O1S8NQ8N!zQ%O1Q2}!{4&WQ35!'X/0S8O!{F,!{>'5!zl0!{>'2!{>,!#}p'bQ1cf6O2S8!%Q?,4Q1>fW!wY1!{E7!{B6W!{B+W!{B$^!{B,]O2S8QO1S8Rf6O5Q1nf[fWQ8R!#l&$!#li56!{<'RO2S8SO4S8T!#lZ%!{9+[f6Q8S!{90!tH$S8U!{9'T!{9&!s>&VO!%yJ&!s7$!{3&!s2&5!s2-7!s2-9!s2-;!s2+O8fW!z|~!z|UQ1>fVfUO2S8WO3f6Q8MQ1BQ8M!#5z$XQ1:Q8Mf7f!zU$Y!yH'!s;$9!s;%Z!z%&]Q35f;f1!+MX&O6S8[!z%52!yM,9!z%,8!z%,7!z%0<O2S8\!sZ,:Q1>f]!#6K-]!z+N]!z++]!z+$d!z+,cO2S8!|c$_f<!z+%af]Q8_O3S8`!z/%:!z/3<!z/'_O2S8aO4S8b!z/3af<Q8a!z/0!tK$S8!$KB&8b!z/&!s>&d!z/+!s7&e!z2&!s5&f!z5&!s5&g!z8&!s5&h!z;&!s5&i!z>&!s5&jO8f]!zA~!zAY\f[!&BB,^f]!$m23\!t~+3S8!$qc+Q35f=f3f;!+Th$O6!#6A'l!#6A+!#69$i2Q4Heql!s4$Q!#F]$8Mf8Q36O3S8!&88$6f\Q35f:Q36!+U^&O6S8n!{-0_!zp,`!zp&!z{'6!z{0;O2S8o!{W0>!u@-!#5~N\!zx+\!zx$c!zx,bO2S8pO1S8qf;!zx%`f\Q8q!#5~&9!zu3;!zu'qO2S8rO4S8s!zu3`f;Q8r!zu0!tH$S8!#z1&8s!zu&!s>&u!zu+!s7$!zr&!s2&5!s2-7!s2-9!s2-;!s2+O8f\!zc~!zc?>f[fZO2S8vO3f9Q8NQ1BQ8N!#5f$w!yK$Nf:!#5Q$x!xI'!s;$<!s;%y!y_&bQ35f@Q36f>f1f<f;O6S8z!y_5!#Dw,=!y_,<!y_0AO2S8{!sZ,?Q1>fb!#5\-|!ybNb!yb+b!yb$i!yb,hO2S8}O1S8~fA!yb%ffbQ8~O3S90!ye%?!ye3A!ye'~O2S91O4S92!ye3ffAQ91!ye0!tK$S9!#Er&92!ye&!s>&4!ye+!s7&5!yh&!s5&6!yk&!s5&7!yn&!s5&8!yq&!s5&9!yt&!s5&:O8fb!yw~!ywAaf`!#5D,c!}w$9;!#5G1a!#5G,9<!#5G/BQ36f@f3f>f=!#5H+9=!#5H4R5Heql!&Q;$R!#5I%Nf;!#I`$9>!zh&aQ35f?Q36f=Q1vf;f:O6S9?!zi0`Q!%iC'!z^$;!z^0@O2S9@!z^,>!u]$!z^-9A!z^Na!z^+a!wu%Bfh!za,gO2S9CO1S9Df@!za%efaQ9DO3S9E!za%>!za3@!za&9DO2S9FO4S9G!za3ef@Q9F!za0!tN&!$es&9G!za&!s>&I!za+!s7&!$wE&!s5&!$wE&!s5&!$wE&!s5&!$wE&!s5&!$wE&!s5&OO8fa!za~!zI%`f_O2S9PO3!#4'%`O1!'q@&`!&U~$S9Q!zV'`O1f>f!z'$R!y+'!s@,@!s@%S!yl&gQ35fEQ36fCQ1vf1f@O6S9T!yl5!#K,,A!yl0FO2S9U!yl,DQ1>fg!yl/V!ylNg!yl+gO1O1fn!yi,mO2S9WO1S9XfF!yi%kfgQ9X!#<0&D!yf3!']K&9XO2S9YO4S9Z!yf3kfFQ9Y!yf0!tH$S9[!yf'Z!yf&!s>&\!yf+!s7$!yc&!s2&5!s2-7!s2-9!s2-;!s2+O8fg!yT~!yT%ffeO2S9]!#4z'hfg!#C@3f!#4w+!#4t/GQ36fEQ1vf3fB!#4u,^!#4u4S5Heql!%9E$S!#bw%!z3&!$u|$`!#5}$_!z9&fQ35fDQ36fB!&Vs,f?O6S9`!z?0!z4$@!z40EO2S9a!z4,C!u`$!z4/b!z4Nf!z4+f!xR%cfm!z7,lO2S9dO1S9efE!z7%jffQ9eO3S9f!z:%C!z:3E!z:'!wC$gO4S9h!z:3jfEQ9g!z:0!tN&i!z:'h!z:&!s>&j!z:+!s7&k!z=&!s5&l!z@&!s5&m!zC&!s5&n!zF&!s5&o!zI&!s5&pO8ff!zLj>fefdO2S9qO3fAQ2}!'~_$!#4X$!%9^%fB!#49$s!xR'!s;$D!s;%t!y;&lQ35fJQ36fH!y;/1O6S9u!y;52!y;0KO2S9!'Rg,IQ1>fl!y;/w!y;Nl!y;+lO1O1fs!y8,rO2O1S9xfK!y5%pflQ9x!#4F&I!y23!'3$&9xO2S9yO4S9z!y23pfKQ9y!y20!tE$!y/'z!y/&!s;$S9{!y/+!sL%!y+%!s2&5!s2-7!s2-9!s2-;!s2+O8fl!xulkfjO2S9|!#4''m!|]%}!#4-1k!#B#-~!#41/LQ36fJ!xl/3!#47+:0!#474T5Heql!s;%T!#47$2}fC!sW&!#4G$6fkQ35fIQ36fG!&cz3:!$$l3!yf$JO2S:!$/V,H!uX$!yf-:4!yfNk!yf+k!x2$:5fr!yi,qO2S:6O1S:7fJ!yl%ofkQ:7!yl'H!yl3!&I[&:7O2S:8O4S:9!yl3ofJQ:8!yl0!tK&!#Y+&:9!yo&!s>&;!yo+!s7&!'Iu&!s5&!'Iu&!s5&!'Iu&!s5&!'Iu&!s5&!'Iu&!s5&AO8fk!z%R>fjfiO2S:BO3Q9v!vv$!#~?'!wl$L!&oV$S:C!s:$!s@-N!s@'D!xK/!#m0%!x@$MQ1>fp!x@/E!x@Np!x@+p!uW%Ffw!x@,vO2S:GO1S:HfO!x@%tfpQ:H!x@'M!x@3!%pb&:HO2S:IO4S:J!x@+S:K!xC&tfOQ:I!xC0!tN&L!xC'J!xC&!s>&M!xC+!s7&N!xC&!s5&O!xC&!s5&P!xC&!s5&Q!xC&!s5&R!xC&!s5&SO8fp!xCTofnO2S:T!#3-'qfpO2S:U!#3-1o!#3-,:V!#3-/PQ36fN!+DX3!#3/&W!#kt-U5Heqb4!s5$U!#|3+!y<$MO2S:XQ32O3S:Y!#9X,!y8$L!t|$!y8/Z!y8=>fnfmO2S:[O3fMQ8NQ!#WC'N!zH%!#dc'!s;$P!s;%]!#4Q%uQ35fSQ36f1!#4Q4^!#WK7>fu!tj/_!tj?tfsO2S:!&wu+vfuO2S:a!w:2t!w:/b!w:0UQ36f3!w:<c!#7C4V5Heql!$$M$V!#RK'O!#RK$:d!up&tQ35fR!&t@9:e!uq,>!tl-2S:fQ1>fsfrO2S:gO3g04JVS:h!vD'9O1!s1$!s4+f0f!+A8'!s-'n0!&xp6pB012JS:iQ:_Q:`f0O6!vB-!sb'fsO3Q!t>&7!t9'7f0f1fwfw!t$?Q1>fv!uA/j!x;$ftO2S:kf1!t=&7!wk$!uu%7fwfv!$'K%7fx!t@$!t`5wO3S:l!xP&zf1!#Iq3x!xM/m!xM0Y!+N<9!xN'n!xN&!u<'A!tO7!xG$o!tt$!%T`?zfz!&tN':!~l$p!%Tk1yfy!&tQ'!tu/X!tuBqO2S:rQ3HfyO!&u#&:q!&u#&S:sO4fwf0!%UN%>!s200O1!$/%$!s0,!$/3,P!s+$VQ1_Q8N!{2&S!#6s$f1!~'%tO3S:u!{>&xQ35fV!t}$!sJ$2f!w<$!{J6w!{J,!{;$w!#96$xO3S:y!$1-&f!yy%p-0f0Q4cQ4dQ4c!z~AzQ!'$f$xfwO2S:{f!t<$|!$1j%!wP'yO2S:}Q2zQ!y$8!u2$5f4O3S:~!w=;;0O2O2!$2b7!vU&!s+$4!s+$3!%Y7%101124!%Wb$!$eH&f0f7f2O3!sm$V!s+$4!ss-U!vF$;Q:XQ1<O3S;1!vW'!#=73o!#=7'oO1O1S;2fv!#=7+uO2O1S;3fN!#=4$sfoQ;3!#=4&L!#=42!%Eg&;3O2S;4O4S;5!#BN2sfNQ;4!#=1/!tH&!vd&Q;5!#=1%!s>&7!#=1'!s7&8!#=1%!s5&9!#=1%!s5&:!#=1%!s5&;!#=1%!s5&<!#=1%!s5&=O8fo!$S0B:[O3Q:K!#B70!vb-q!vb+qO1!#3E$!v_'w!v_%>fP!v_%ufqQ;>O3S;?!vb%N!vb3P!vb'>O2S;@O!$k{&!'3y&;!tO6s!tO+s!uM%Afz!tR,!&5R$;BfR!tR%wfsQ;B!x3'P!tO3R!tO'BO2S;CO4S;D!tR2!#DX0!xE$x!$n>4z!tF%EO2S;!#b}0t!tt%G!tI3SQ;FO4!xl&!sK&H!xl+!s7&I!xl&!s5&J!xl&!s5&K!xl&!s5&L!xl&!s5&M!xl&!s5&NO8ft!xl1S;O!xo6g!#>O'!#9u$;P!#9$1s!#9$,;Q!~~0TQ36fR!~q<RO2O2S;S!#Bf&W5Heqb5!s5$W!#Bf+!x\-r!x\+r!z,$y!w9,x!w9%TfQ!xY%vfrQ;TO3S;U!x\%O!w93Q!x\'TO2S;V!z,-S;W!$@w/!xU$wfRQ;C!x;0!z1&!'Z2&;D!x-&!s>&Y!x-+!s7&!+O~&!s5&!+O~&!s5&!+O~&!s5&!+O~&!s5&!+O~&!s5&_O8fs!}t3>frfqO2S;`!#?_+!#<D%:iQ;OQ:g!#@9:r!#@9:!wI$!$'g$;g00O8S;aQ1;Q;aQ;aQ10!v`$afzf1i2X;bv_unsignedi2Y8bv_is_w!#EL%N00!#Uf$X12YQ2Q!sj%g04K3S;bQ2Qg04L5S;cg04LS!+iL%1Q!s6$M5S;dQ11f1O1g04MVS;ef0O1O2!#C&%N0003!%k2$N!s'$S;f!ts&!t&$Q;cQ!sh%0O1Q;ef!${q%g00iNg04N:g04N^!s@&Q!t+,!t-=gi2Z1a!sD$Z!sD,Z!s'$!v;$;Q2QQ32Q1<Q1<i2[1y!sS$[!sS,3!s'$S;h!sV,1<g04O=!uu%S;i!sa$\1qi2]2p0!sg3\1012]S;j!sg/Q1<Q;i!sQ3]!sV$S;k!s?$0!tS3Q1<Q32!ub+!sG$g04O^S;lfU!#582|O2S;mO1S;nO2S;o!{~0v!zb%p!}$3UQ;o!#5;'!sK&q!|3+!s7&r!|3&!s5&s!|3&!s5&t!|3&!s5&u!|3&!s5&v!|3&!s5&wO8fvO2S;xO3Q;!+uM1S;yQ;y!#AV5101!#HT'Q1xfyfT!ut3{O2S;zO1S;!s0$|!ut0u!tK%}!ut3TQ;|!ut+!sK&~!ut+!s7%<0!ut&!s5&!#`>&!s5&2!ut&!s5&3!ut&!s5&4!ut&!s5&5O8fuO2O4S<6!#3+,:`!#J^+Q<6ft!#J_&Q1xfz!wj$Q;xO4fu!#Jl&Q1xf{fV!u{3}O2O1S<7O2S<!#\40w!tO%!$-C3VQ<8!ux+!sK&:!ux+!s7&;!ux&!s5&<!ux&!s5&=!ux&!s5&>!ux&!s5&?!ux&!s5&@O8fw!#5{$7Q:o!#:f%y!#Le5w!#:c,<AQ!#Jn2fV!#:c:<B!#LdF!vi'!#La?yQ1xf}fX!w-2p+01@O2O1O2S<!#9v0y!u]%!#uA3XQ<C!w-+!sK&E!w-+!s7&F!w-&!s5&G!w-&!s5&H!w-&!s5&I!w-&!s5&J!w-&!s5&KO8fyO2O4!#Nq'<BO2S<L!#Nq1xQ1xf|fW!y`3~!uU'M!uU0x!t+%!#DV3WQ<M!uU+!sK&O!uU+!s7&P!uU&!s5&Q!uU&!s5&R!uU&!s5&S!uU&!s5&T!uU&!s5&UO8S<VfxO2S<W!u[+!#Q+0WQ36fU!y<<XO2S<Yg04PXS<Zf!u|%<MQ<Wfug04RCS<[fxQ<VfxQ1BQ15Q<UO!'T^$5Q2;Q<VO1Q<UO3S<\eQ<\e!sL'T!sL,9!sL&TO3S<]eQ<]eQ3H!u;$6O7!#RH%<X!#RH'<^O4fv!#R<,v!#RHKW!#Bz%;W!$ZU/fQ;`O3S<_!#QI+!#Pq$!#?^$S<`!#Ph%;S!#Op7W!#9t%!&$;4W!&$;3U!sR<U!sR4!#Pp$TQ1a!$M=%2}f!#HP$a!#TG%<aO3S<b!u?$6foQ35fMQ36fK!x@/!sW%!#TT$<cO6S<d!ur/:[!$^B+!uo+T!$^B,2zQ!#cI$!#c2C!t8%!#SZ$<e!y^-f!#SLAT!s+$!#SLG3!#SL'T!#SL3!ss%SQ1`Q1!$,8&!#}W+!#z}$`!vY'gO3S<h!vY&jQ35fHQ36fF!uG$!sO$!vQ&ifCO6S<j!#Ws1ifhO2S<k!v\6B!v\12{flfkO2S<l!#7f1j!#7f-!#WK0KQ36fI!t[,!vt&nfF!vv-o!vvBS!vv-7!vv:I!vv3S!vv:R!#[h/?Q:tO3S<p!v`&eQ35fCQ36fAQ:vf?f>O6S<q!vS2dfcO2S<r!vS59q!vS4gffO2S<s!vS2e!vS/t!vS0FQ36fDQ:~fBfA!vF-u!vFBR!z>WR!vF:QQ1^Q8M!vF$Mf<!x-$^!z4%O3S<v!vO&`Q35!$8M%^!z%%f<!$J<$O6S<!#^y2_f^O2S<x!vW6P!vW4bfaO2S<y!vW2`!vW/z!vW0!$^c$^!y|%f?f>f=f<!v_-{!v_BQ!v_WQ!v_:5!s+$!#7y$8!s+$=!s+$9i2^7eff_ret!s7$^!$[w0i2_1sn0112_01!$]|$^!%%J1!#6n,P!s+$_!tL-O!#7B;O!#7B3!&:Y&7I!&9#42=!%[~&!s7&!$~>D!%J2N!$~/,!%TK2<!%Ue&1hQ7OQ1pf2Q!$|q<7TQ7V!#@4%7RQ7WO3Q7XQ7YQ7ZQ7[Q!${f~!${f2!%TK~!wT2!&rj+OQ5GO2S<}O2S<~!sE'F!%'=$2!wwF!$M,2!%2P6!%TK/PO3S=0O!x3'!t~/!%TK~!%TKaD!%TK'!&I\,!xu1S=!$eO'@Q2@Q<}!%TK%CO!%TK&=2!%TK54O!%TK/=3Q69!sJ-!&rj$O!sB%4!%TK8!t0$S=5!'Nj%S=6!%TK+!sB&7!sB&O2S=8!}?p!s=%!$f`5R!#JL+7AO1S=9O2S=:O!%TA1RQ=:!%TA%KO1!s5$O3fK!}%A!~Z0!%TA&=!$LW'hQ=0Q!%TA6PQ7QO4S=<!#zH$==O2O2S=>!tZ$efM!sG$!~{-!$h6&=<Q2fQ7WQ6lQ2BQ6l!#Lo$Q7QO!%T7&!#3>^!%T7~!%T7W=5Q=7O3!yg+?!yIa!#7<'!w0%1x!w04!w,+7UO3S=@!s7-!#7;~!#7;~!#7;'S=!$MB&=6!vfa!{H+!zp6!%T7$IO1!{K%3!z>~!z>w!%T7~!%T73!#;U0<~Q!#7b'!#7I-!#71-!#6y-!#6?<!%#IH=;!vC+2!vC1S=B!#6]-!#4|'!#5#'3Q!#4a&CQ2pfMfI!#5%%!#6M%!y#0q!y#R!td+!%T7~!%T7P!#4#A!%'_C!%CF-=CQ!%B^$!#4/7=@Q7W!#3n~!#3n?!%T7h=D!#3nC!#3c>!z:9=CQ2s!z$Bt!z$~!z$~!z$&!%T7~!%T73!#4%a?Q=A!#Heiw!#HQ~!#HQpS=E!wNqy!wNfDQ!tdm!%T7i!%L?%!#BL$!$1m&2=fJfIfG!&1S22=fLfKfI!&1SCHO1Q!'<N+vO4S=F!%LCB!#JdO^!~n2!z4+S=!%b9&1hQ7b!#T}%!%Jv;7gQ7!$^r&7eQ7jO3Q7kQ7lQ7mQ7nQ!%Ik~!%Ik2!#T}~fMfLfJO3S=!,rK'!#U$&7MQ5vO2S=IO2S=J!sE'F!x$%2!wzF!#U$SUO3S=KO!x6'!u%/!#U$~!#U$aI!#U$'H!#U$<!#>|'@Q2@Q=I!#U$%H!#U$+M!#U$57M!#U$0N!t>+1F!t>1S=O!sc-SQ2QQ7M!s[%P!#UA8!tI$S=Q!'Fh%S=R!#UA+!sB&S!sB&O2S=T!}[p!s=%!#UA5!#xg3VO2S=UO1S=!s0$W!#UK2WQ=W!#UK%PO1!s5$O3fP!#UKV!'7@,=K!#UK7UQ7dO4S=Y!#UK%Z!#Gh$[!#@V%R!sG$!#3I,h!#Q3&YQ2fQ7j!uJ&UO2S=\Q2BQ=\!#UU&d!#UU+!#3n]!#UU~!#UUXQQ=SO3!y{+]!y]a!#7l'!w:%1x!w:4!w7+7hO3S=^!s7-!#7k~!#7k~!#7k'S=!%_q&=R!vfbX!vf0!zz0!#UU$NO1!{U%3!z>~!z>w!#UU~!#UU3!#<,%!vk'JQ!#87'!#7v-=NQ!#7E'!#75-!#6S<!#UUIX!vC+2!vC1S=`!#6q-!#5-'!#51'3Q!#4k&aQ2pfRfN!#53%!#NS'!y#-q!y#R!td+!#UU~!#UUQ!#4#@!#UUD!%i{,=aQ!%i;$!#4/7=^Q7j!#3n~!#3n?!#UUib!#3nC!#3c>!z:9=aQ2s!z$Bt!z$~!z$~!z$&!#UU~!#UU3!#4%a]Q=_!#I:iw!#H~~!#H~pS=c!wNqy!wNfbQ!tdm!#UUj7pO3Q!%rC&!s+$!%r:+2=fKfJfHO3S=d!&&X47]!#U%+H!yq>!#JLIt!~B2!y`+S=!-f7'hQ7x!#U%%!%oj;7}Q8!-qO&7{Q81O3Q82Q83Q84Q85Q!%n_~!%n_2!#U%v7sO3Q=!+vg$!&#h0I!#Yl$!#e+%N!&#h8K!sK%!#|#%9!sK'!#Zi0!xE'M!xEd!%o4,!xE4f!xE,8<!xE%!%mv<8AQ8!%;3&8?Q8DO3Q8EQ8FQ8GQ8HQ!%lk~!%lk2!xEw!%lp&!%lg4N!$8`%!#CM$g!}a-!%#h,!xJ$J!xJ%!&@-%mO4S=h!%|u4JfIO2S=i!%|u48J!$:u,=g!$9r7!$pD&=h!%|u4L!yEd1>fQ!x-,S=!&dB<=!&k<-iQ1WfQ!$fp'QO1O1fX!#V[+WO2S=lO1S=mf5O5!#UJ7!%uK&=mO2S=nO4S=o!$qM2Uf5Q=nQ!$Q0-!t:$S=!$]W&=o!#YQ%!s>&qO3!s@,!$Q+$!s@&rO3!$Q-%!s7&!$]U&!s5&!$]U&!s5&!$]U&!s5&!$]U&!s5&wO8fQ!{c~!{csQ=iO3fMQ16Q!%|Y'Nf!%|Y/Pf!%|YH!yuRV!yu/x!yu=y!yu3V!yu+V!yu$]!yu,\O2S=zO1S={!yuE{O2S=|O4S=}!yu3Zf5Q=!$aX0!t:$S=!'z4&=}!yu&!s>%>0!yu,}!yu&!s@&1!yu+!s7&!&'Z&!s5&!&'Z&!s5&!&'Z&!s5&!&'Z&!s5&6O8fV!yu~!yut1>!'[J$S>!'_u+QfPO2S>8!$Hp1O!uJ+3S>9Q!%|L-!%3B$f1Q15Q8!%6E$!%|45[Q!%{{A!#M_,!%{{5!%{q-3Q1>f[!w'1!z]7!zZ3[!zZ+[!zZ$b!zZ,aO2S>:O1S>;!%{n$!&'v5!%{`&>;O2S><O4S>=!zZ3_f6Q><!zZ0!t:$S>!%_5&>=!zZ&!s>&?!zZ+>=!zZ&!s@$!zW+!s4$!zT&!s2&7!s2-9!s2-;!sd,8f[!zH~!zHUQ1>fZfYO2S>@!%{k&8XQ!%{U'!%{I'aQ!%{8A:!y>,!%{85!%{--9Q!%da,!y2BaO1Q9BfhQ9D!%zY$!%rQ5<Q9FO4S>A!xd3e!sA$!xd&!%cp'>AQ9I!xL,AQ9JO3Q9KQ9LQ9MQ9NQ!%c#~!%c#'!wnR9P!~i%!$TR$<zQ!%xT4!s+$Qf1Q!%x?'`Q!%x,6!&$&,!%x,5!%w{-8Q1>!$U[,!~0L`!~0+`!~0$g!~0,fO2S>BO1S>C!%wx$pf8!x?3!%wj&>CO2S>DO4S>E!xJ3df;Q>!'aj0!t:$S>F!xH'!'aj&!s>&G!xb,E!~0&`!~00`!~0-`!~0-`!~0-`!~0-!sd%8f`!y@~!y@><xO3f:!%GE/;f0O3S>H!x0'!s;$=!s;%I!y&&fQ!%wb&1f=!%wb%>J!y<5!%wb@!%wX->Q!%am,!y0BfO1Q9cfmQ9e!%w'$!%o75AQ9gO4S>K!xb3j!sA$!~-'!$%0&>KQ9j!xJ,KQ9kO3Q9lQ9mQ9nQ9oQ!%`3o!wlR9q!}n&s!s+$!$b\0BQ36f!$^|%!$^z+>L!~88!%u;+!$NL%>!$\A$!$dx%?!%CU$!$aI$O6S>N!xB0`Q!%u;8!%u1-=Q1>!$d[,2S>O!xFKe!~P+e!~P$l!~P,kO2S>PO1S>Q!%u'$pf=!xa3!%tr&>QO2S>RO4S>S!xl3if@Q>R!~P0!t:$S>!$L}&>S!~P&!s>&U!y+,S!~P&!s@&V!~S+!s7&W!~V&!s5&X!~Y&!s5&Y!~\&!s5&Z!~_&!s5&[O8fe!yt~24Q<r!%tt/9QQ!%tT'!%tC'kQ!%tC%Q1vfB!%tC%>\!xt5!%tC5!%t9-CQ!%_w,!xeBkO1Q:5frQ:7!%sd$!%lB5FQ:8O4S>]!x?3o!sA$!x?&!%_1'>]Q:;!x#,]Q:<O3Q:=Q:>Q:?Q:@Q!%^@W!w7R:B!}m&l!s+$!$px0G!w'&D!%r=0>^!}n8Sf1Q!%qu'jQ!%qu%Q1vf!,>{$!%qu&>_!wq0!wf$!%qu&!%qk-BQ1>!$rf,2S>`!wuKj!}\+j!}\$q!}\,pO2O1S>a!%qb$pfB!x53!%qQ&>aO2S>bO4S>c!x@3nfEQ>b!}Y0!t7$S>d!x>'c!}Y&!s>&e!xX,c!}Y&!s@&f!}Y+!s7&g!}Y&!s5&h!}Y&!s5&i!}Y&!s5&j!}Y&!s5&kO8fj!yHi<k!%qS&9rQ!%q='!%q1'pQ!%q1%Q1v!,Ku%!%q1&>l!xO5!#t$&!%q#-HQ!%dn,!x@BpO1Q:FfwQ:H!%pU$!%iY5KQ:IO4S>m!wu3t!sA$!}7'!%Ni&>mQ:M!w],mQ:NO3Q:OQ:PQ:QQ:RQ!%c4W!vm:!%cC&!$~o7L!vf&I!vf+!%o',>n!|}8Tf1Q!%nm'oQ!%nm%Q1v!+j\%!%V''>oO!#m%0!%nc-GQ!%c$,!wJBoO1Q;2fvQ;3!%n3$pf!%K}3JQ;4O4S>p!wJ3s!sA$!wJ&!%R>'>pQ;7!wJ,pQ;8O3Q;9Q;:Q;;Q;<Q!%QMG!wJ2:[!%ll-!%lX$!%lD<LQ:f!uyKt!#3_'tO1O1f{Q;E!%ku$!%UY5OQ;FO4S>q!v&+S>!-]k&x!sD$!v,'!ve'>qQ;H!v,,qQ;IO3Q;JQ;KQ;LQ;MQ!%Nf6!v,D!%Nq%!%Nh$!%NQ1P!yK&M!yK0!z:+s!z:2Wf1Q!%im4KQ1>!%O^,2S>!#s-;Q;`O3fL!#IE/M!#I0$u!sw'!%fs$!s;%!$~S&yQ!%id%Q1vf1!{H2w!#IM7>fy!ta/!#a};Q:{!}R&!%]j6U!tB&3!v?9y!}S8!%i2+N!#FB%!#]d$6fxQ!%ho0x!tq/{Q:x!%Nh6>xQ!%_r$Q:l!%gg9{f{n0!%gg@z!t9/|!v>$fxO2S>}!%gg,zfy!tm&7f{fz!%gg'|!%gg9{!#`H'~!%A}5|!tA+3S>~Q!%g9HzO3S?0!%AVD~f~O2Q!%g-3}f}O2Q!%fP$}O1Q:sO4f{!%:i,{!%f?_R!%1U$?!#6y&|Q!%f3'vQ:!%f#1?!#r5,fQ1>!vq$2S?3O3S?4!%-/21>f|f{O2S?5f!sd$!%-;0~f}O2S?7Q2zQ>!&%<0!%kQ&:~!zd8?8O!%eC~!%eC'WQ!%e55!%_}';AfzQ;B!%do$pfK!#6-2NQ;CO4S?!&#~3w!sA$!#6'&!%YT&?9Q;Y!#6''?9Q;ZO3Q;[Q;\Q;]Q;^Q!%Xc8!$3{2;`O3Q>!/Pu$!%cY-!u-$u!#8?'uO1!{7$;{!%cG$!%}$5P!%O7%!u4&!%c'4!sy$w!sy+w!sy$~Q<7!%bn$!%]&5RQ<8O4S?:!s|2!#:i0!vD$|fSQ!%GW'!%GK4SQ<MO4S?;Q<O!vT,;Q<PO3Q<QQ<RQ<SQ<TQ<UO8fx!vT1S?<!vW5:x!~Z+!#3O$?=Q2zQ!%ME1T!#6>%Q!zX9>O2O2S??!#6A$i2`5Heqb6!s5$`f1!v[3v!v[+v!v[$}Q;n!%`p$!%gf5Q!%V]%!#<l&?@!%`T4{!w%$!vT'!#eJ&?:Q<:!vD,:Q<;O3Q<<Q<=Q<>Q<?Q!%PZ-!yr,>!%{l%?A!#7m6?<Q:x!#7m$o!%_CDQ!%_>7~f1!}P%!%^{4fQ;gn0!%\k8hQ;jQ!%[0NQ!%['5p+01AO2S?B!y&%!%Q30zO1O1S?!%Q33UQ?!~5$!#c,&!sN&F!v},!#c,&!s@&G!#M$'!s7&H!#M$%!s5&I!#M$%!s5&J!#M$%!s5&K!#M$%!s5&LO8!#6q$MO3Q?M!{%01S?NQ?N!#;~5!%[92}fTQ!%Sr'!%Sf4TQ<!uY$OQ<E!uM,OQ<FO3Q<GQ<HQ<IQ<JQ!%Rx+S?P!yO-:{!%Yz,?Pfx!#<r&Q1xf~!va$Q?MO4fy!%Yz,p+01@!%Y}3p+01BO2S?QO1S?RO2S?!&oQ0{!v7%T!u;3VQ?SO4S?!/:-&!sN&V!uG,U!wn&!s@&W!wn+!s7&!'8@&!s5&!'8@&!s5&!'8@&!s5&!'8@&!s5&\O8f{!|]%7Q?0!#3^%}!#?:5{!#?:,?]Q!%Z92Q1vfU!#3r8^!#?dFy!%Z9F}!wE&B!%Z<7DO2O1S?_O2S?`!wB0}!uc%a!wB3XQ?`O4S?!&lt&!sN&c!wB,!,84&!s@&d!wB+!s7&e!wB&!s5&f!wB&!s5&g!wB&!s5&h!wB&!s5&iO8f}O!%ZM-?^O2S?j!#B81|!ul&A!$`g3p+01!/~d$?kO2S?l!ul0|!t5%m!ul3WQ?lO4S?n!ul&!sN&o!ul,n!ul&!s@&p!ul+!s7&q!ul&!s5&r!ul&!s5&s!ul&!s5&t!ul&!s5&uO8S?vf|O2S?w!%Zd=Q1vfT!yg9xO2S?yQ<Zf|!v6'?lQ?wfyQ<[f|Q?vf|!%Z7%?uO!%Z],?vO1Q?uO3S?zeQ?z!%Z]&?t!sL,9!sL&tO3S?{eQ?{eQ3H!u4$!%Z]+?x!%Z]'?|O4fz!#FZ,z!#FfK!&Zb$;Q?@!%Z]1?A!%T35x!$96,??!#E+7`!#9C%!%Ig4`!%Ig3!%['N!%ZW0!%Z>'sQ!%Z>%Q1v!'}g%`O1Q<cO6S?}O3Q<_Q!%\Z'!#RhL!%Y`-?~O!%Y`~!%Y`>!%YB'nQ!%YB%Q1vfEQ!%Y6%@0!#K&1!&Ls$@1!x%6[!%R03pfo!#6`3n!#6`+Q!%Y02Q1vfHQ!%X|0@2O!%X|~!%X|?@!#NM$@!uy%6fiQ!%X|%Q:vf@!%X|%@4!vA2hfgO2S@5!vA5<k!vA4!&Pt$@6!vD2i!#9~,@7Q!%X|2Q:~fC!%X|0@!#NEB!%X|w!%Xf'dQ!%XK3!&n7$@9!u~6r!u~4ffe!yA4d!u{/:Q!%Wu~!%WuM!s+$!%Wj1n0!%We[!%h%N!'EW&=d!%We5?!%&8&!s7'!$}5&5uQ6\O2S@;O2S@!,}A,N!s>$!$T-E!$$Z2!$}5CTO3S@=O!$TB&!#ai-!$}5~!$}5aH!$}5'!-;%+!$}52@!,}A0@!,}A&!0[a$2O1S@!,}A65u!$}5/@@!t>+1F!t>1S@A!sc-SQ2QQ5!&=u$@B!$}58!tI$S@C!+[x%S@!,}O,!sB&E!sB&O2S@F!$Ygo!s=%!$}55!#JY,=\O1S@GO2S@!,}O3VQ@!,}O&OO1!s5$O3fO!#hQ@!#e?/!$}'&@!,}O,@!,}O8TQ7zO4S@!,}O%@!,ol$@!,u]&Q!sG$!#E4%7}Q7!$GZ&@JQ2fQ81Q7`Q2BQ7`!$|y&zO!$|y&!$[f^!$|y~!$|yW@CQ@EO3!yg+M!yIa!$_d'@!,}O&!w03!w,+7~O3S@N!s7,!$_c~!$_c~!$_c+S@!$fL&@D!vfa!{H+!zp6!$|y$MO1!{K%3!z>~!z>w!$|y~!$|y3!#;n0@<Q!#7{'!#7b-@@Q!#71'!#6y-!#6?<!#64F3!x4$!vC&2!vC1S@!,}O;!#5#$3Q!#4a&QQ2pfQfM!#5%%!#6M%!y#0q!y#R!td+<!x%4!vd0!y?Z!$|yV!#4#A!$|yD!'^g,@QQ!'^#$!#4/7@NQ81!#3n~!#3n?!$|yh@R!#3nC!#3c>!z:9@QQ2s!z$Bt!z$~!z$~!z$&!$|y~!$|y3!#4%aMQ@O!#H~iw!#Hj~!#HjpS@!,}Os!wNeRQ@!,}O~!,}OH!$wq%!%Mh$!%SB'?fNfMfK!%SB3?fPfOfM!%SB=!%NQ+vQ7;O2S@TO2S@!,|R&2FfS!s>$!$x'E!#PBSYO3S@VO!$x?&!zV~!zVkQ1DfM!#PB'L!#PB<!,mT'!#PB$T!#PB%L!#PB+X!#PB57v!#PB0Y!t>+1F!t>1S@Z!sc-!%NQ$v!s[%[!#PB8!tI$S@\!+Ot%S@]!#PB+!sB&^!sB&O2S@_!$}do!s=%!#PB5[!%NQ2ZO2S@`O1S@aO2S@b!#PL2[Q@b!#PL%TO1!s5$O3fT!#PLVc!vD,@V!#PL7YQ8>O4S@d!#PL%e!#Bi$f!#;W%V!sG$!#?9%8AQ8!$I4&@dQ2fQ8D!uJ&YO2S@gQ2BQ@!0ie&8>!#PV+!%#w]!#PV~!#PVX\Q@^O3!y{+h!y]a!%'u'!w:%1x!w:4!w7+8BO3S@i!s7-!%'t~!%'t~!%'t'S@!+[\&@]!vfa!{R+!zz6!#PV$RO1!{U%3!z>~!z>w!#PV~!#PV3QfPfNO3S@!%+w&@UQ!#8:'!#7y-@YQ!#7H'!#78-!#6V<!#PYIc!vF+2!vF1S@l!#6t-!#51'!#54'3Q!#4n&mQ2pfVfR!#56%!#IW'!y&-q!y&R!td+!#PY~!#PYQ!#4&@!#PYC!+%/-@mQ!+$G$!#427@iQ8D!#3q~!#3q?!#PYin!#3qC!#3f>!z:9@mQ2s!z$Bt!z$~!z$~!z$&!#PY~!#PY3!#4+%!#4%ZhQ@j!#I=iw!#I%~!#I%pS@o!wNqy!wNfnQ!tdm!#PY\8JO3Q!%Cc92?fOfNfLO3S@p!%NF4!#PE+:Q=9O2S@qO2S@!0ut'F!%I_$!#PE&L!z-b!#PE/XO3S@sO2Q=!+{?~!+{?rL!#PE'K!#PE<!-w3-@Q@q!#PE%K!#PE+u!#PE6:!#PE0v!t>+1F!t>1S@w!sc-!#PE$:!s[%x!#PE8!tI$S@y!&Kx%S@z!#PE+!sB&{!sB&O2S@|!x_F!#PEH=!+{X>Z!#PE+@gO1S@}O2S@~!#P;2ZQ@~!#P;%SO1!s5$O3fS!#P;UA!ts+hQ@s!#P;7XQ=nO4SA1!#P;$A2O2O2SA3!#;9%U!sG$!#>s%=pQ=q!sg&A1Q2fQ=rQ8:Q2BQ8:!#P1%=n!#P1'=sQ=tQ=uQ=vQ!%HER!#P1~!#P1XyQ@{O3!yg'A4!yIa!%NR'!w0%1x!w04!w,+=qO3SA5!s7-r!v{b!#P1~!#P1HA!%8O&@z!vfa!{H+!zp6!#P1$QO1!{K%3!z>~!z>w!#C'~!#C'&=iO3Q@!,D^0!#;k+`Q7wO!$_j3!sF+=UQ@GO2SA7O2SA8!#f'<FfWQ=VO2SA!+{l&Q!x\>!#<HS]O3SA:O2Q!%Q[$0!#<H~!#<HlQ!#<H'P!#<H;A!&^s'!1P|$BQ=l!vh&<!#<S%P!#<S'A=!#<S5=l!#<S/A>!tI+1F!tI1SA?!sc-SQ2QQ=l!s[%@!#<S8!tI$SAA!&3$%SAB!#<S+!sB&C!sB&O2SAD!xjF!#<SI!-Ud'!#<S5_!#er2^O2SAEO1SAFO2SAG!#<]2_QAG!#<]%XO1!s5$O3fX!#<]V!1Ti'hQA:!#<]7]Q=|O4SAI!#<]%J!#<]$K!#4k%Z!sG$!#8S&~Q>!%ke&AIQ2fQ>1Q8QQ2BQ8Q!#<]&|!#<]'>2Q>3Q>4Q>5Q!%W,R!#<]~!#<]WAAQACO3!yq+L!ySa!%]:'A!'kX&!w03!w,+>0O3SAM!s7-1!v{b!#<]~!#<]I!0fv&AB!vfa!{H+!zp6!#<]$VO1!{K%3!z>~!z>w!#<]~!#<]&!%_I&!%_@$>9!$RN'fR!$R=%!~m%O!%+[1!#<g2\Q7a!sP%P!#RC5FfVQ@!&xp+P!xY>!#<ZS\O3SAQO2Q1>!$gG%!xJ$SARQ!#<i~!#<ipP!#<i'O!#<i<SQ1>fNfMO2SATO3QA!#e/$!#A\'FfXQ=m!#AS3FfZQ@}O2SAU!#AG6!wX$U!wXoaO3SAV!wX%Z!wX/!-O^~!-O^oAXQ1DfU!w[+T!#?{-Y!w^1Q1>fSfRO2SAZ!$|#'UfT!$YJ3S!sk+3SA[!|w,V!|w0\!|w-!${o+2FfY!+kX$A]!|n0!x+$T!x+o`O3SA^!x+%Y!x+/_!x+~!x+q`Q1>fRfQO2SAaO3fUQ!%tY-V!%tY0X!%tYO!vmTeO3SAb!vm%^!vm/c!vm~!vmQSAd!#4PB>fWfVO2SAe!{I+YfXO2SAf!{L2W!{L/g!%qHUc!%qHH!#>\2!%qS52GQ8P!wO&6fj!#H/%fc!#>?:!wI~!wICQ1>!'?'%Ah!%nF?i!%nFH!s1$!+jc@2GQ8\!v<&<fp!v<'i!zb/i!v?~!v?R@5!z8+!+72$Aj!z82h!z8/k!%m7Gh!%m7=_Q!+fIC2GQ8o!va&;fo!va'h!yw~!ywE>!'I=%Al!%j>,!%j2'!%i~'nQ!%il<!s1$>!uq,!%iw52GQ8{!uq&Afu!uq'n!yT/m!ut~!ut:@!1NO+!+8'$An!y<2m!y</oQ!%h;=!%h-'mQ!%gs1_!v3,`Q!%g~82GQ9@!v>&@ft!v>'m!v>/p!v>~>!'R`%AqO3f>!%Mm/?f0O3SAr!uA'!s;$A!s;%s!ui&sQ!%d{,1fAf@O6SAt!yG;!u|$B!u|,A!u|-U!u|&Ffz!u|$>!$Lj};!+9M+tfs!#B`3r!xj,Q!%cW63fC!%cW-AuO!%cW:!$zC&!#Y%$!$w0&rQ!%cd+Q1vf@f?O6SA!%Q=0`Q!-pS'!vJ$@!vJ-a!vJ&Efy!yH'r!yH/!#b+f>!+@t%AyO3f!+`]'Q!+`Y0C!x}%z!u$'!s@,E!s@%{!ui&xQ!%`~+!yB%EO6SA|!ui5!#=7,F!ui-v!ui&K!'i6$!y8${!u]e!%E[&!%ER7L!t~,3fG!x_-}O!%_9:!ux-!,v-$!+\F$A~!u~&wQ!%_P+!'`0,fDO6SB0!v+0!uy$E!uy,:3!uy&Jf~!xd'!'m~+2SB1!v,M?AO3fFQ!%et$!ui$fG!ww$B!wE+!s;$I!s;%!te%6f}Q35fO!u451O6SB4!u452!#Fi,bQ1cfPO2SB5!u>&Pp+01EO3O2SB6Q1>f}!uD/7!uDN!#>2%!%R:7Q!t}5!%dL,B8O!%Yw=2}fH!sN&9!uy&|Q35fN!sz4Q30O6SB:!#S>0!uo,OO2SB;!uo&O!%=|$!x2&|!ul/<!ul5?3O3QB!#?2$!#Tr'!s~'QO2SB=!s~&Qp+01FO3!#U13!sT'SO2SB>!sT&Sp+01H!sT,!#UE0>p+01!0y@-B?!wW6!sL$A!'sY%SB@!#6U&p+01C!%Dy&BA!#6^0!sZ$!#<M,BBQ!%^p5!v{3!wx+CO2O2SBD!w{%i2a5Heqb!1i6$a!#Rh+!uj'RO2SBE!uj&Rp+01G!z1%F!%O40!td12SBG!s;&@f~O2SBH!%NQ6B?QB@f!+/&8!#4W%!%Nh8!xp$!s'$n0!%_]?!vh$!te/I!wb'p!%Me%BJ!%Is+!w>-3!s8,!t7$C!%Iq&p+01E!%_u8!sS$O3SBK!x5,G!%Gj4!sh&!x/,L!%`%H!tU/!%GF>!tE$!s'$!%`/5p+01F!s'$!%`5&!s3%!%`8$!u8$!%@G+!s52!%@VAa!yR&BF!%@V1BHO3SBM!%5;2!xi%SBN!%5>%BD!%4i7!+1I$!%2^6a!%2^3!%ai'!'sa,LQ<aO3SB!%2z$6p!zg$!+Q98<cO6SBPO3QBMQ!tf+2zQ!}:%!|xE!%@B-BQO!%a,k3!%a,=!%Bt'!'r|7HQ<gO3SBR!ut%f{Q!%C3+Q1vQ<ifHO6SBS!ww/1>!+JF%BT!%::4?3!%::3}f|O2SBUQ2zQ!%O{1P!t9-nfK!v=-VO!%CYL!%@EK!%CY=!%@E,D!%@E$B!'|#$6fvQ!%Ca+Q:vfDfCO6SBX!v2/:!'uh5?A!v%4!+N:$BY!#G:1v!~N/ZQ!%C^5Q:~fG!%C^-B[O!%C^L!yVL!%C^B!%CQ'qQ!%C>3pfoO2SB\!v#5Ay!v#4!+ZH$B]!v#2q!v#/^Q!%Bs~!%BsEl!%Bs19|!uR6!'wh4!+a0$B_!uR2l!uR/`!%Bm~!%Bm~!%BmA!%Qd&A]!#84/DfT!#l6'!#kI+4SBaQAa!/5A,V!sL+!#sL'fTfS!/5A0V!0Vy%2JO!0Vy:Bb!#Ac$1:Q17fTfUO3QA!|@$!sm,WQ!sL1UfV!u#&!ww&!#n/+3!s^%2{!#eX$!xG2!#uG+3!}q+fX!#mg,f!/6q&Y!tA2XfYO3QAgO2SBc!s=,YfZO3SBd!t3/X!yT/e!t\&[fZ!t\4Y!t\7\!#oE-Bf!t_&7f[f\!uj1[!t5/g!/7?%BbQ!/7?'!'}%$Bh!tD2]!s^/i!/7B6^Q!/7B'_f!/7B%Bi!tq+QBb!#51'j!sc+!/7UE_f_!%^Y'BjO2SBk!#@b0f^f^!%\/'!sH%lQ3Hf^O!+aH&Bj!%ZG'BmO4f\f0O6f]f1O6f_!/7|~!/7|,!%Z4OQ!|s&P!2$+72@QA7!$7n%O!$7n'B!/g{6=U!$7n/Bo!#{N'1F!#{N0SBp!sc-!$7n$U!s[%q!$7n8!tI$SBr!%Ek%SBs!$7n+!sB&t!sB&O2SBu!$#~E!$7nHA!14z'!$7n5^Q8S!$7Q2^Q8S!$7Q%WO1!sI%3fW!$7QUBv!v#,AQ!$7Q7\!$9?2[O2SBwO1SBxO2SByO4SB!,+C$SB{!}g%|!$/|%Yf\QB!,+I0U!vh%!&hd&!s5&!$4#&BzQ2f!%e~%!sA%C0Q=zQ2BQ=z!$8:%ByO!2ac'3!sO-!&VE&!s5&!+KU&!s5&!+KU&!s5&!+KU&!s5&5O8fU!$8v~!$8v~1_QBrQBtO3!zy'C6!z[pf!yS1!u0+!sU$!x[%1x!x[1B}!x@,B~O3SC7!s7,C0O3QC1QC2QC3QC4Q!wFS!$9A~!$9AHC!%%N&Bs!w1a!}8+!|C6!$9A$UO1!s8$O3!za~!zaw!$9AwQ!$44$!#95$!1[H,!$J6$8:!&||$C9!#9F%Q!#9F&!#^C0!sW+@`!$4U$C:!sW&S!#9w'C;!#^I6!#:13Bw!#:1/C<!$1|'1F!$1|1C!#;;-SQ2QQB!+nG$C>!#:18T!#4L$?!%/P%SC@!#:1+!sB&A!sB&O2SCB!$6WE!~TJ!/{G>cQ8r!#:12cQ8r!#:1%\O1!sI%3f\!#:1UCC!v#,A!%1P8a!#:12`O2SCDO1SCEO2SCFO4SC!,SV$SCHO2O2SCI!|l&^faQC!+o]0Z!vh%!,3@&!s5&!&8a&CG!#:1+!sA&LQ>:Q2BQ>!$`|&CF!#:11!sO&M!#:1%!s5&N!#:1%!s5&O!#:1%!s5&P!#:1%!s5&QO8fZ!#:1~!#:1~1_QC?QCAO3!zy+R!z[p!#:1?!x[%1x!x[1CJ!x@,CKO3SCS!s7-LO3QCMQCNQCOQCPQ!wFS!#:1~!#:1I!-}^&C@!w1a!}8+!|C6!#:1$ZO1!s8$O3!za~!zaw!#:1yZO3Q!$A{9!#9`+g!$B&$CU!#9`%R!#9`+V!';z1Aa!';q4AZ!#ZW,A\!#Z#7!#Wt&CV!#N#8NQ2OQ@`!#:O0W!#X='1F!#X=1CX!#:O2@`!s[%Y!#:O8S!#4j$Z!$qd%SC[!#:O+!sB&\!sB&O2SC]!$DzE!~rJ_!#:O=bQ>!-p43bQ>!-p4&[O1!sI%3f[!#:OV!/MT,A^!#:O7`!#:O2_O2SC_O1SC`O2SCaO4SC!30/%C!2z%$C!3#|&]f`QC!,}F0Y!vh%!-D{&!s5&f!#4|&b!#:O+!sA&gQCDQ2BQC!%Ek%QCa!#:O1!sO&h!#:O%!s5&i!#:O%!s5&j!#:O%!s5&k!#:O%!s5&lO8fY!#:O~!#:O~1_QCZQC\O3!zy+m!z[p!#:O@!31A&!x[0Ce!x@,CfO3SCn!s7-gO3QChQCiQCjQCkQ!wFS!#:O~!#:OI!2=m&C[!w1a!}8+!|C6!#:O$YO1!s8$O3!za~!zaw!#:Oi!#9H$C!$B#$!#ML-!#_<$z!#8`-!#M@4!sK$AE!#9,0p!#M46DfY!#9?'X!#9?-q!#9?2C_!sm%r!#9?8X!#3Z$s!$nF%SCt!#9?+!sB&u!sB&O2SCv!yW&Y!}bec!#9?=gQ>D!#9?2gQ>D!#9?%`O1!sI%3f`!#9?Vw!#9?,b!#9?7e!#9?2dO2SCxO1SCyO2SCzO4SC!-N3%C|!#9?$}!{z&bfeQC!-N60^!vh%!19-&!s5%D!$p{&C{!#9?+!sA&1!tE&eO2SD2Q2BQD!1#|&Cz!#9I1!sY&3!#9I%!s5&4!#9I%!s5&5!#9I%!s5&6!#9I%!s5&7O8f^!#9I~!#9I~1_QCsQCuO3!{''D8!zep!#9I@}!#9I%!xe0C~!xJ,D0O3SD9!s7-1O3QD3QD4QD5QD6Q!wFS!#9I~!#9IHD:!uu't!w1a!}B+!|M6!#9I$^O1!s8$O3!za~!zaw!#9Ik!$_}%!$_t$Ag!#uq'fZ!#wd-D;!#M-,a!#M-/NQ2OQ8Q!#9N/D<!03C1X!#9G'!$`t+4SD=Q8W!#|w,Z!sL+!#yF'fXfW!#|w0Z!02`$Bc!#|E-[!02u'BdQBeO2SD>Q!#yi'6f]!03=1\f]O3QBgO2SD!2{J'7f]f^O3SD@Q8k!sr$h!#x~1f`!v30A!#zq'_f`O3SDB!s5$!#z<%_!u`+3SDC!0352!-6Z$9!02p0SDD!#zW%b!#zW+cf0O2SDE!sV'!02vOcfcO2SDF!02y4bfbO2SDG!02|%bO!02|%`f0O6faf1O6fc!#y~~!#y~,!$<U&D<!#RQ8SQ2QQAE!yr%H!#?S28U!#v<%SDIQ2YQ8V!s6&O2SDJ!#3I%X!#7Tc8]!#?;=f!#=j+D!tt$KO2SDL!#?N2fQDL!#?N%_O1!s5$O3f_!#?NUDM!uz-!$mH%dO3SDN!#?Z7dQ8aO4SD!,i0%DP!{$%Q!#5n%a!sG$!#9V%8cQ8!'9,&DOQ2fQ8eQCxQ2BQCx!%od&!#Q2+8fQ8gQ8hQ8iQ!-O1R!#>'~!#>'W8UQ8VO3!yg+R!yUp!#>'?!wS%1x!wS4!wP+8!xO$S!s7-e!wFb!#>'~!#>'I!#cw&DI!w1a!{w+!{;6!#>'$]O1!{n%3!za~!zaw!#>'[!#<M$C!'#q1!#N|'D!#P88!sC$8!'En$DU!#v>?!#6~$t!#s1%SDVQ2YQ8u!s6&O2SD!2+4&]!|Oe|!#6~=k!#Mj2jO2SDXO1O2SDY!#7,2kQDY!#7,%dO1!s5$O3fd!#7,VZ!#7,4iO3SD[!#7,7iQ91O4SD\!#7,%]!#7,$^!zp&f!sG$!~X&93Q9!u^'D\Q2fQ95!uS&iO2SD_Q2BQD_!#77%91!#77'96Q97Q98Q99Q!-PdR!#77~!#77XtQ8uO3!yx+`!yfp!#77@^!#77%!w]3!wZ+94O3SDa!s7-5!wFb!#77~!#77I!+B{&DV!w1a!|%+!{E6!#77$bO1!{x%3!za~!zaw!#77]v!$sn']f\O2SDcQ2zQB!#N7,^!#K&/d!$c[&b5Heqb!/?S$b!#N@/SQ2QQ>!%g'$De!#t41>@!+1#5v!#t4,Dd!#t42SDf!s/$b!#Hd&e!#Hd5hQ2UQ>>!#q&%SDgQ2YQ>?!s6&O2SD!%}S&\!}`d9A!#8H=j!#HH,_!#8>$i!#8>2jQDi!#8>%cO1!s5$O3fc!#8>Vj!#8>4hO3SDk!#8>7h!'ux$Dl!#8>%m!xC%n!{w&e!sG$!#3_&HQ9!-Gb&DlQ2fQ9JQ8}Q2BQ8}!#84&!$,z+!'v6^!#84~!#84W>>Q>?O3!yd+o!yRp!#84@n!#84%!wS3!wP+9IO3SDp!s7-!'zV~!'zVi!#84B!#l:&Dg!w1a!{w+!{;6!#84$aO1!{n%3!za~!zaw!#84M!#6e$D!$;w$!'I&,2UQ8c!#K;%Q2YQ8d!s3&!'H[5!#pE'_!#jV$r!#Uu%SD!$Q:,!sB&t!sB&O2SDuf!%Mr:a!|Leb!#6x=o!#HB2nO2SDv!#7&$!1:_3oQD!1:_&hO1!s5$O3fh!#7&Vx!#7&4mO3SDy!#7&7m!'zt$D!$QU%D!$QU$D!$H8&j!sG$!~U'iQ9!4/Q&DzQ2fQ9kQ9WQ2BQ9W!#7&&g!#7&+!'{2]!#7&~!#7&XFQ>GO3!#uS%SD}!y\p!#7&@!$PM&!wS3!wP+9jO3SD~!s7-!+#R~!+#RR!#7&XE0!wI,>F!w>'E!}tb!|++!{H6!#77$fO1!{{%3!zn~!znw!#77N<!'Ub+af`O2SE2Q2zQDC!#H7+b!#H7-E3!#H7&c5Heqb9!s5$c!#H7+hQ2UQC~!#s5%Q2YQD0!s3&O2SE4!%Xk4`!|Gd>O!#6}=nQ9!#X#3nQ9!#X#&gO1!sI%3fg!#6cUE5!#6c4lO3SE6!#6c7lQ>RO4SE!3&f%E8!vs%9!zA&i!sG$!~6&>TQ>!,Vn&E7Q2fQ>VQ9dQ2BQ9d!#6c%>R!#6c'>WQ>XQ>YQ>ZQ!+'yR!zs~!zsK>!/8I$SE:O3faQ!%[V-bf0O3SE;!yF$!s8$d!s8%<!y^01!y^e`!y^>sQ9y!y^3sQ9y!y^&lO1!sI%3fl!y^W=!y^5qO3SE>!y^8qQ>bO4SE!/Nw%E@!y^%A!y^&n!sG$!y^'dQ>!$;d&E?!y^$fQ:6Q2BQ:6!y^'b!y^,gQ>hQ>iQ>jQ!+#~R!y^~!y^J@9!#4~'!-sr$EBQ!$t|0!%\L+3SEC!%^>%SED!%?q-f!%^AAoQ8OO3SEE!z?'!z7'!+PfY:!#dM'pf5!xZ3xQ;@O4SEF!xZ&G!z=+xQ;@!z=&qO1!sO%3fq!wt/SEH!z@I!z=36f!t;$!4C:%!ta2v!'~l$E!'8;%EKO!'lc%2efs!sD$!z:&;6Q;!$iC&EJQ2fQ;8Q:G!z:$G!z:&;4!z:+!+##^!z:~!z:'Q:[!%a2?uQ8[O3SEL!y,3!%a53!y,$!+PUC:!$Ng,;!wJ3~!'mx$EM!wJ&N!y,+~Q<8!y,&w!'nf$8O3fw!#4DT!y&3<f|O3SEOQ!+Q\6|Q;|O4SEP!t^&Q!y&-y!sD$!y&'}Q;!#Ex&EPQ2fQ<0Q;mQ2BQ;m!y&'!&,z+<1Q<2Q<3Q<4Q!-@Y+!y&~!y&S!%Wy%!-j?$:b!%c^%SER!%LK3!%ca/tQ8nO3SES!yC-!xf&!y8+!+QuC:!+q\'!/QX5}Q;oO4SE!/XV$SEU!y8+}Q;o!y8&v!'qC$oO3fv!y8e;f{O3SEVQ!+RU6{!+/~$EW!t^&X!y8-x!sD$!y8'GQ;!#\G&EWQ2fQ;IQ;z!y8$!$zx&;!#`q+!+06^!y8o:g!%fO?zQ>JO3SE!+0T3!%`1,!%fG5!+Q@0>!#x+,@!w#2p+01D!'eq$E!/:0$SE[!xb'!sC'!xe&|!%K:%Q?lO3f|!xheAp!%Lk$SE\Q!+RS5!sD$!'sW$E!+GO$SE^!xn-~!sG'!xq&?DQ?!+X7&E]Q2fQ?GQ?QQ2BQ?!&:#&?C!xq+?HQ?IQ?JQ?KQ!'sA&!xq~!xq<>}!#?e'!++`$E!%>$2y!#?e-`!%iU%SEa!#333!%iX/yQ>NO3SEb!yR-`Q!+RPF>!&@G,?!w[6C!'sD$E!+Fj$SEd!yG/CQ?!%/c&{!%PT%Q?SO3f{!#?J0e!yJY@p+01AO3SEfQ!+S<5!%N-$<!yJ$g!tm&h!yJ-}!sG'!yJ&<DQ<E!yJ'gQ2fQ<FQ?B!yJ$!4t`%Q<!yJ,!'x-8!yJ}:{!+RBCp+01@Q!+R2W!%Y%%!w\/!2$U'pfE!vy6I!'rj5HO2O1SEjO2SEkO4SE!#qH%Em!y,/IQEk!y,%!~S%1!s;'O3!s7%!#3TcFp!%[u$SEnQ!+Sz5!sD$!u56FO2SEo!ut%pO4SE!0ja%E!0d}'2ep!%Z6&GQE!0jg/!v^$O1O1!#gj$!s5-!yh%q!$U8'!sA-!tH'GO2SEsQ2BQEs!z%&E!0YK+23!s\025!s517!s519!s51;!s5/O8!s1%!#54~Q1>!+9j%EtO!%b6,!%bM'Eu!#5'1~!#5'-vQ!+V#F~Q!+UfO~!{?/!2]',D!y06H!y0,EsO1SExO2SEyO4SE!#iS%E{!{5/HQEy!{5,A!{5%HQEy!{5%A!#5B0|!{8YEp!%gI$SE}Q!+V}5!sD$!{86EO!-X`$E~O4SF0!u5%F1!{51C!sd%E~!{5/f~O1O1SF!/_A&!s5&!#O2&F0!$]G+!sA&4QEo!{$$o!{$'~!{$1!sO'!2op&!s5&!2op&!s5&!2op&!s5&!2op&!s5&9O8f~!z}j>!%\,%F:!+WY>!ve$Q!+WCL!#6H$!1V$-F!&Xb'pfJ!x#6N!x#6!,f5$F<O2SF=O4SF!0f4%F?!z9/NQF=!z9,G!z9%NQF=!z9%G!#6HdKp+01LO3SF@Q!+Y35!sD$!u56KO2SFA!ut%BO4SFC!u5&D!z91I!sg%FB!#6H2E!#6H0E!#6H,FC!#6H/E!#6H0LO2SFEQ2BQFE!zF&FB!#6H4E!#6H0E!#6H0E!#6H0E!#6H0E!#6H+!1?fj!%ig$p!+/u$SFF!#66-F!t7&SFG!#660!sZ$!#69,FHQ!+[;E!s\%!+Z|A!t_&!{'/!'l2'!/PJ4p+01M!xt,FEO1SFJO2SFKO4SFL!xj&M!zy/MQFK!zy,F!uD%MQFK!zy%F!#64/FN!z|YJp!zJ$3SFOQ!+\e5!sD$!z|6J!#64%FPO4SFQ!u5&R!zy1H!sd%FP!zy3!0t-$FS!z|,!s8&!+<%&FQ!{#0!sD&UQFA!zu$!0pd&FP!zu5!sR&V!zx,!s8&W!z{,!s8&X!z~,!s8&Y!{%,!s8&Z!{+%D!{+R!%u3$p!%xu%F!+^uQ!se%!0RP-F\!yr,N!wj6R!wj6!$cI$F]O2SF^O4SF!1RM%F`O2SFa!z#,RQF^!z#,K!z#%RQF^!z#%!-IP/SFb!z#YOp+01PO3SFcQ!+`b5!sD$!u;6OO2SFd!tH%eO4SFf!u;&gO2O2SFh!z,,M!sj%Fe!z,3!0RY$Fi!z,,!s8&!$&@&Ff!z,0!sD&k!tT,PO2SFl!z:$!-Jg&Fe!z:5!s_&m!z:,!s8&n!z:,!s8&o!z:,!s8&p!z:,!s8&q!z:%I!z:W!}2$GO2SFr!#6$-J!sw&SFs!#6$4!1se,SFtQ!+c%-i2d6Heqb1!/uE$d!+c3;!sn12SF!'i<'!+U,4p+01Q!#5k,l!sX%vO!#rc$SFwO2SFx!zg,QQFv!zg,J!u+%QQFv!zg%J!zg1y!zgK!u'$Gp!#LM%Fz!+du,!+di'!+d]&p+01NQ!+dF:!sD%!tR-!3p4'!#uF4p+01!+Ct6VO2SF|O1SF}O2SF~O4SG!#Em%G1!#8n-WQF~!v+,P!v+%WQF~!v+%!,}r/SG2!v+P!|Z$LO2SG3!yU/!}{$NO2SG4!yU5!1xp-G5Q!+f?=!+f2&!s\%!+f5/!so12SG6!s;&Lp!#Ak%G7!&-,6F{QG3!&-,=LO3SG8!&-0<P!s'$n0!&-0CO!}@/!x_%!u&$O2SG9!&-,0!vL&3!s8,!t4$O!&-,-Q!&-,<PO3SG:!wC,S!&-,8Q!w=/;!&-,LOO3SG<!&-0GS!s'$!&-09R!s'$!&-0-R!&-0,P!&-00P!&-0FSG!%uu$!&+`'_Q8NQ?!#B|,QQ?!/fi3!$FV%!%w5$SG!#dN6!+Pa6WO2SG?O1SG@O2SGAO4SGB!|}&C!|}/XQGA!|},Q!vc%XQGA!|}%Q!#7J?!yA&!xn&2SGDO3!u%,4f3O3SG!#\26Y!u%6XO2SGFO1SGGO2SGHO4SG!&yr%GJO!#N2$!$CB'pQ:~!s~6Z!s~6YO2SGKO1SG!~X$MO4SG!+pt%GO!$Co3!u3'7f6O3SGP!t36\!t36[O2O1SGQO2SGRO4SG!3zp%GT!&<\9!wE&]!sr6\O2SGUO1SGVO2SGW!we,V!we%]QGW!we%V!#5d0X!wh;Up+01TO2SGY!#5O-!s{&2SGZ!}85!%yy,SG!&he+Q35f]!%{i&!vI$9f8O!+uD8G\O2O2SG]!#<]&e!#<]$!/},$e!$7d+!w<'6f5O3SG^!w<6[!vH6ZO2SG_O1SG`O2SGaO4SG!%Hq%GcO2SG!,n_0!w;'\QGR!vs,U!ue%\QGR!vs%U!vs1e!vb&Tp!#35$SGf!#7Q6GXQGY!#7Q=TO3SGg!#7Q8g04ShSGhg04T^SGiQ1!#\G,X!sf%_!uv6^!z4%jO2SGkO3SGlp!|W'mO1g04UQSGnQ1WQGmO1Q2fg04VISGo!s6%!sn+_O2SGpQ2BQGp!#D7%Gk!x%%qO3g04WASGrQ15g04W\SGsQGpQGqO2g04X]SGt!sv$O3Q1VQ!tH&Y]SGu!s=%5g04ZRSGv!sB'[ESGw!s3'\:SGx!s3+oSGy!s3']cSGz!si%7SG{QG!+zP6!+eP/!xM%^!vH6]!vH%|O2SG}!vz,W!vz%^QG}!xj%WO4SG!#ak-H!|Q'V!y1%2SH1!+eR,G~!sB$!#;T&!tP&_QGkQ!wS'4SH2!t%%!+ea&!sK%!%Q#,Gp!t:%3!th,Y!th%`QH3!th%YO4SH4!#<F<XO3SH5!~:,[f!sy$6!~75!&'T,SH!+Q?0a!~70=f<!~7:H8!#<}IWO3SH9!#<}G[!v6&b!x,6aO2SH:!vC%;!vC,[!t3%bQH;!vC%[O4SH!3jL&CQH8O2SH=!#=t4Z!t:&a!t:6`!#U[%H>!t7,Z!t7%aQH>O3SH?!s:%4SH!3gX&!+a=0`!ve0<f;!ve;AO2SHBg04^XSHC!s|$!t6'Q!t4&!+`x%!#M\'!%hI$HDO2SH!$8V$!sC%!#P$,!sI&FQ2f!#P'+!s;&GQH:Q2BQH!%j6&H!+vP$HHO3SHI!#P@/!sY&JQH:Q!sF%K!#O|+!sC&L!#O|+!s8&M!#O|+!s8&N!#O|+!s8&OQHDO8SHPO1QHDO3e!u?,H?!s:,!up$HOO2SHQ!sH'9Q!s\%O!s\-9!s\&!s:$!#C4$ZO1O8!&0Z%HA!&0Z'HR!#CG$X!#CG0X!&JQK!tB%;QG!+T^0fQGfO3SHS!&<z2!#8b$SHT!$l>%G]!%aL7en0!&0y9e!&0y3!&HZS!,&a>d!,&a5!#X%$Np!#IL%!,&Z5!sA$!|J6NO2O1SHUO2SHVO4SH!$1&%HX!#_&0L!sg%HV!#W{2!-PJ$HY!zv,!s8&Z!tP&HW!za0!sD&[QFdQ2BQF!$Kg&HV!#Wn4!sR&\!zp,!s8&]!zp,!s8&^!zp,!s8&_!}8,!s8&`!#Wn$H!#WnAQFzO3QFh!#F>0!w''Pp+01QO3SHaQFx!$bU6!sM$Rp+01SO3SHbQ!,'}5!sD$!wU6R!wU%cO2SHdO4SH!1%I%H!/CM&!#En6!wg$Qp+01T!sy6SO2SHgO1SHhO2SHi!x/3!0wV$Hj!x/,!s8&k!u&6TQHiO4SHl!xB0!sW&m!tC,TO2SHnQ2BQHn!xO'i!xO5!s_&o!xO,!s8&p!xO,!s8&q!xO,!s8&r!xO,!s8&s!xO%!+A11SHt!xR5G7!#G}-!#SA'Hu!#<l4L!#<l-vQ!,-O%Hw!#VQ,e!$W}/!xo$!wV$RO3SHxQFaO2SHy!#FY2!w~$!yf$SQHd!w^3!+2`$Hz!w^,!s8&{!|g'e!wK0!sD&|QHg!w>$!+/>&Hd!w>5!sR&}!w>,!s8&~!w>,!s8%I0!w>,!s8&!#pn,!s8&2!w>%L!|g3>p+01Kp!#kn$SI3!#HT6HtQG7!#HT=KO3SI4!,/sY!vz$!,/v~!,/v0p+01!,'46UO2SI5!zJ$I6g04`ESI7QF|Q2BQF!2}`&I6!yn$I8!xw3OO!#v_/!s5&!}Q4VQI6O4SI9!y+0!sT%F|QI8!xq1!s?%!xn+!s5&7!s519!s51;!s5/!xb%OO2SI:O3SI;O3QI;!#g'0SI<QI<!#I{C!{o$R!vH$!v\,Hn!vO%=!v-3N!v-1N!v-:UQI=O4SI>!v-0!sT%I5Q2BQI!%7e%QI=!|15N!v>1N!v>1N!v>1N!v>1N!v>,NO2O4SI!2H6+2QG3!#KU,I?p+01M!#KU+!v&$Sp!x?&QI:!#A5$N!#KR+!sH$Tp!#eP&!v<2!'X'$I@!v?,!s8&!+7?&G0!v/0!sD&BQG?Q2!s+$!v2%F~!v25!sR&C!v5,!s8&D!v8,!s8&E!v;,!s8&F!v>,!s8&G!vA%P!#3=$7QG<!#78+R!#bC8!'[Z+3SIHQ!,1gG!v]/!#LABR!v}&Vp+01YQGH!v}3!1,9$II!v},!s8&!$+]&G!#H`0!sD&KQGK!v}$K!#T\&H!v}5!sR&!#Ho,!s8&!#Ho,!s8&!#Ho,!s8&O!v},!s8&P!v}%RO!,1n$!,1c2p+01Q!ue&Up!#b7&!ue2!-9N$IQ!ue,!s8&R!ue'B!ue0!sD&SQGF!ue$F!ue'A!ue5!sR&T!ue,!s8&U!ue,!s8&V!ue,!s8&W!ue,!s8&XO8SIY!s7%2SIZ!uk%yg04aCSI[p!#AZ&!ub,IZp+01NQ<!sC%Q!sd&!#L4%IXO!,1F,IYO1QIXO3SI\eQI!/d}'IW!sL,9!sL&WO3SI]eQI]!#LJ&Q!,1I%?|!~+%O!#L;0O!#L;SHy!#L;1I3O3SI^!#L;37f0O6SI_!#L;%Hw!#L;cd!sR<d!#Lg9!,1D2p+01HQ?}!u6/FzO3SI`!u63Fr!u6%a!&dJ+!#y$$FtQ!,1#~!,1#Ip+01CQ!,0n0BJO3SIb!u@4[!u@%c!&fd-p+01Ep!$'^$SId!#5F4!495-IeQ!,0V~!,0V<!&kv'}!&kv1?!,0,5F:f!&iA1p!&}8'I!'JA2}!uU/g!&kpWSIh!xCE!&ksKx!&ks$:yQ!0?z-!,a,'!&k5VSIi!toE!&k8~!&k8Fc!#3^%E4!,-S5!%-O&DrQDtO3!%5]&Ij!$}-of!#~F00!$15/!${?$1x!${?3!#9|$E7Q>UO3SIk!s7-V!${2a!%-O~!%-OHIl!uu&Ds!w1a!%#c'!%##5!%-B$eO1!%#Z$3!$~M~!$~Mu!%-B?QE:O3QD!2&l$!'6X'!{6'9HQ9IO3!%AC&!'6O0!sK'!$M9$c!#?J$m!$M9%!s5&nO3!%L&%SIo!%>4;e!|,e!-$fB!$}f$1x!$}f3!{t&?Q>eO3SIp!s7-f!$}Ya!|,~!|,Kq!#4P+!wm%d!w^%r!%ax%SIs!wJa!%&K'!%%g5!|F%jO1!%&B$3!%%5~!%%5t!|FB!%%T&!%%K$E!%7K,f!%7K-It!#^C,d!#^C'!|p,3Q94O3!%\C%SIu!%7;4d!|+d!']2$!|+>!%/P,pO3SIvQ!%/P6p!#ZW1foO2O1SIwO2SIxO4SI!3Yt%I!3L/$I!3U`&mfpQIx!#MP-fi!zF%!6Nt&Iy!#3>%!s>&}O3SI~!sC,!$YS$!sC%J0!#M:&!s7'!&pQ&!s5&!&pQ&!s5&!&pQ&!s5&!&pQ&!s5&5O8fi!~2~!~2tJ6QAhO3fe!%7?/ff0O3SJ7!%7?+h!s8%8!yb0!%7?d!']@$!ybIuO3SJ9!yb8u!yb3t!yb$J:O2SJ;O4SJ!-EP%J!/_;$J!/hl&rfuQJ;!yb0n!x8%!$qI&J<!yb&!s>$O3SJ@!s@,!y_%!sX&A!y_+!s7&B!y_&!s5&C!y_&!s5&D!y_&!s5&E!y_&!s5&FO8fn!y_~!y_USJG!#5:AAl!#lR&!02P%JH!#KF1!186+3SJI!%7I&JJ!$Ct-f!%7IAs!%7I$JK!zI'!%7Ia!-/@=!zA26fzO3SJLQ!%686z!,{r$J!%1l%JNO2SJO!#wy$1xfw!sG$!z#&!,{x'JM!,{x-JM!,{xY!xw~!xw6!-2O$!%6'<y!%6'$JP!wg3!%6'Y!-2F=!wg2<p!$zU%JQQ1pf9Q!$z4+1x!$z46!#B|%g!,s+-Eg!,s+>!wL~!wLR!-5:3!%4M%J!%4MAx!%4M$J!%4M_!'a_$!wZG;p!'Tc$SJTQ!%3B5!sD$!-%?$J!60}%J!6'D-|!sG'!w{'!$]\&JU!-%m-JU!-%mH!w{~!w{0:x!%38?~Q!-]ObEw!wGKAp!$u6%JWQ1pf>Q!$tS+!,sC$!$tS2F!#<M&F0QF3O!$tF,F4O3QF5QF6QF7QF8Q!$s;R!w%oF:!{f%!#]{$Ig!'sWG}Q!-\LW!'di$!w4G@p+01EO3SJXQ!%/`9E!,yQ$J!/WL%JZ!wU1B!sJ'!wU&!,z:'JYQ?cO3SJ[!s7-dO3Q?eQ?fQ?gQ?hQ!,y1+!wX,SJ\!w[s?5!%/YGD!%/YXFI!w5KFp!$$A%J]Q1pfCQ!$mb+!vl%!$mb2F!&><&FQQFT!{C,QQFUO3QFVQFWQFXQFYQ!$l2U!viWF[!{-&d!s+$e!%''F!}m$!%'-MB!voLEp+01JO3SJ^Q!%%D9J!$&P5I!#H>$_O2SJ!{C$a!{C&b!wU1G!sg%J`!#uO2!09t$J!&C3&Ja!#uX+C!#HG&d!sC,!#uW'!s^&e!#u?-!s:&f!#u?+!s8&g!#u?+!s8&h!#u?+!s8&i!#u?+!s8&j!xu%C!|c3k!xx[BJ!%%LBI!%%LMF\!xJKKp!$aT$Q1pfHQFgO2SJl!wd/!$op2F!%n?&FfQF!-nh+FfQFkO3QFmQFnQFoQFpQ!$n3U!vA?!$n<&!#t''!$|mIH!$|mBFu!vLKJp!$cs%JmQ1pfGQ!$BA+!vL%!$BA2H!6DG&HWQHZO3SJn!s7-[O3QH\QH]QH^QH_Q!$@l9SJo!vRCFz!$xdPG6!uiKOp!$Y=%Jp!$vj-H!%>j%J!6,U$Jr!uz,!$@T%!$@4'Hj!sZ,HkO3SJs!s7-mO3QHoQHpQHqQHrQ!$>?:Jt!uzC!$>M&!$>>$HvQ!-W~3e!$sq?L!t</!y%=I3!$r2BRQ>wO3SJv!#CS5!t8$!282-J!#C;=>!vm+PO2SJ!%qt'p!$3e&RO2SJyQ2zQG;!$p3%SJz!{x4!$p62Q!$p64!/C1-J{QGD!$=~6JwQJ!-2v$G:!$oe<T!s'$!$oeES!~r/!v7%!tY$O2!$ob0!ua&3!s8,!$aL%!$ob,UQ17QG!#{4,W!$4'&G[!$o-LSO3SJ|!$3lGW!s'$!$o-9V!s'$!$o--V!$o-,T!$,P0Tf!-WPQSJ}Q!$o-4UQ?2O3SJ~QHSQ!$RX'2zQ!$h5$G[Q!-Uw~!-Uw-e!$R<@SO3SK0!$R?$Hf!#6>0!$Gp2Hz!#31&eQH{O3SK1!s7-|O3QH}QH~QI0QI1Q!$FC9SK!$P/5I3O3QJ!-Ug3!$P/,UO3SK3Q!%#S,I!%=m%K4O2SK5!$PG@WO3SK6!$PG$G1O!$Oa;!uo%!$7d2IQ!tB&GBQIRO3SK7!s7-SO3QITQIUQIVQIWQIX!uo%!+yw1SK8!uo5!~9$!$;s+!s]&SK9Q2zQIH!$M2&K:!#3M$i2f!$mU$!#6G$f!$M<9VO3SK;Q!%2q,I!-[$$SK<O2SK=O2SK>!-TH3p!$A=5I!#d{&G0QIAO3SK?!s7-BO3QICQIDQIEQIFQ!$?h1!uq,@!$|S&p!$CI$SK!-T]7K8QGD!#5&$<!$Kh]W!$Kh~!$Kh,SKB!$Kk%ZQGM!#GX2SO!$Gn+GN!#GU+!'T&$3!s@,!#GR'!s@'!#GO'!si%!#GL'!s5&7!s519!s51;!ss0!wU$SO2SKCO3QKC!z>01SKDQKD!$JmB!y0%!$CH2I!%@Y&GIQIJ!uF,IQIKO3QILQIMQINQIOQ!$Ap/SK!%IW,QJx!$I2,KEp!{g$!#9S%!tG&W!w#+KC!#7Z$R!$I2'!sH%Xp+01[QGa!wI3!'V<$K!%cU&Gb!wL,T!#K{%KG!sC,!wO+!s^&H!wR/!s:&I!wU,!s8&J!wX,!s8&K!w[,!s8&L!w^,!s8&M!v1%T!v1%NQ17QJ|!~i,Vf!|F$OQ!$:`3!'uV,SKP!$I$LRO3SKQ!#<=GV!vv&Zp!$|Y%!vv3!/Qu$K!$F2&!#Q3-]QGWO4SK!%CJ,V!w1'!$3d&KS!w1,!sq&U!w1/!s:&!%C1,!s8&!%C1,!s8&!%C1,!s8&!%C1,!s8&!#U}%V!w1%[!$I19U!uk&Yp!${f&!uk2!'jc$K\!yF'!uX-!sA&]O3SK^!sF,!u[+!sF&_!u[/!s:&`!u[,!s8&a!u[,!s8&b!u[,!s8&c!u[,!s8&dO8SK!$KB$O2SKfO4SKgO2Q?yQ<!x6$U!uS1Kfp+01R!$Hz%UQ!sb&!$HT%KdO2SK!$Bs$5Q2;QKeO1QKdO3SKieQKi!$H}&KcO2SKj!sO'9!sO&cO3SKkeQKk!$I$&U!$I$1S!#BV0S!#BVKf!#;9%K>!$I$1KAO3SKl!$I$3Df0O6SKm!#Bc%K:!#BS7f!$HT;f!s+$!$HT-!$niT!$I$6L!$I$$I^Q!$Jl'!#MG-!$H\~!$H\MG!$H\1!#=^$!%S_'KnO3SKo!$F33z!w;%p!$F62Ip!#SY$SKq!#514!5Y:-Kr!$Hk~!$HkEp+01B!$Hn1B@O3SKs!ud3BJ!ud%t!ud3!%W='K!$i}5B!ud/v!+5l~!+5lF|!$Hw$?4Q!-{J-!+P,'!$HwWKw!toE!$Hw~!$HwF!+1E$;QIu!$Hw7Im!$?w&Kx!$6_o!s=%!&@<5rQ:8O!&@<1rQ:!&2v&kO1!sI%3fk!#`W@!#Wm/!wA&SK!,52&I!4af&!$6l+!$<o$iO1!s8$O3!$5?N!$<o~!$<oXQAhO3QIs!#Pc/2UQ>T!$Hf&!$Ev29[!&Jn%SKz!#P,';Q1hf1!&]6+h!#<]${!&Z~%O2!yM4f!,0Z&j!y?d!&?D-4QEGO2Q!&>TZ5fvO3Q1pf2Q!&>39!xm%oO1!&>c$3!&=Y~!&=YU!xmS!+u+&!+t{$A!4OQ,k!$BP-K|!#`0,c!#bx'!y',i!&VI%SK}!#S8+;Q1hQ32Q2YQ9\!yL+~!x|2!xt$i!#35dm!#35=wQ:I!#352wQ:I!#35%pO1!sI%3fp!#35UL!t`'J!0zE&!$<?+!yF%nO1!s8$O3!$:mN!yF~!yFJAlO3fj!$AK/k!~S%!$AH&m!#[i-!&Q^j!-[c/EQ!wy+|Q;|!wy&u!/4c$|O3fu!#Y</L1!w|K2!~\5zO3SL!~_&JN!~_-!$:W+!x?%sO1!$;2$3!$:5N!x?~!x?K!/cU%!+N`$B`!,/FUx!/yhn>!%`q,5QE^!xY'p!&;u&!x\%z!#D;&?CO3fz!x_14Q!#8:W6p!$79$Q1pf3Q!$6m+2e!$6m0!x_%x!tP%@Q<MO3!$6NN!xb~!xb'!$6f$!$?q<~!/xJn!&-\-;QE{O2Q!&,JZ<p!$7:$Q1pf9Q!&+d?!wK%~!wK%FQE~O3!&',k!wKj!$703!,1wF}!/x0cB!2yK'pf:QEr!|P/GQEp!%J{+@!#PN&Ep!%L4$!8'l/SL5!x4Y;p!$8:$Q1pf8Q!$7n+!x4%!$7n/!x4%}!tV%EQ?`O3!$7L2!x4~!x40?5!$@%>p!$7\$!$@+a!&$a-@QFMO2Q!&#OZAp!$80$Q!$@J$!%~i>!w'$!u7$!%:%%QFP!x^%D!w1~!w1>!$8%4!$@1Dp!$8%$!$@4W!w<-?QFD!{w/LQFB!{w,E!%A`&FB!v?%E!{w16!wrY@p!$93$Q1pf=Q!$8J+!wr%!$8J/!wr+C!tY%JQJ`!tY%C!wr~!$6{&!$@HDI!$@HY!&&N,EQF`O2Q!&%/ZFp!$7T+CQ!&$F$!vk,!$7Q/!vk+I!%6t&Fe!vk%!1Ca~!$7M7!$@JHH!$@JM!%~H-DQFwO2Q!%}9L!vq1Ep+!%Sw'BQ!%S9?!vq+H!vq%OQHV!vq%H!vqiFz!$>CBN!$>CN!#D|,JQG1O2Q!%}PL!vC1Kp!$&-$Q1pfHQK4!vC1!%C|%!%Cl$!vC+N!vC%UQI!&@n%!0tBi!&#+&!%~u$G5!$>EJM!$>EBG!31J'pfIQK<!#6%-VQI6!#6%+O!uQ%VQI6!uQ%!/&E/SL7!w+YJp+01T!w+%GQ!$<H$!w+,!$<E/!w++M!#x0&Hi!tY%!-zMQG7!$>wPJ!#Fo,NQGcO2SL8!vF,[QGa!vF,T!tk%[QGa!tk%!-\?/SL9!vFYOp+01Y!vF%LQG!,u9$L:!vI,!$#^/!vI+R!t\%YQGH!t\%!-T@Q!$<n&!$<_+!$?F2f!$?F9J!}@-MQGOO2SL;!vS,ZQGM!vS,S!tu%ZQGM!tu%!-6W/SL<!vSJGD!$@6BW!&3B?!3Hu,SL!&%P+!&3B7`QH3O4SL!$5v%L!&Le%H!u/0@!u/JH1!$4O-Xp!$<V%!#os3!0UU+3!&2?JV!$A/4!0VC-LAQGY!$3'6L=QH1f!%X/<U!,97>Y!s'$!$AFEX!zJ/!wJ%!tp$O2SLB!$AI0!v4&3SLC!s;,!t7$X!$AL-Z!%th<YO3SLD!w-,\!%Nk8!,l`+3SLE!$B$6H5!$+OG\!s'$!$Af9[!s'$O2SLF!$Ai+[!$Ai,Y!#~90Yf!/r;X!$Af-Z!&1n7!&1b7aQH>O4SLG!#db,H!&eT-L!#k$4!x0&!wZ&2SLIO3!t/$!&0h6bQH;O4SL!2ka&!#75%1!#g]$!&0E9c!$Yj5b!%vE%LKO4SL!&O1$!&0<5!&007e!sv6d!sv'MO4SL!&17%LO!&0,@f!so6eO2SLP!sr%Q!#5C+_!y|%fQLQ!#5C$_O4SL!$M6-LS!vy;^p!&#I$SLT!#37-`!sm%!{26^!{2/UQ!&/N%LV!#3=$i2g!$@w$!'@C$g!$@w+pQ!&/B7d!u]6cO2SLW!u/%XO4SL!$fO%LZO2SL[!&/?7eQL!#8M,^!tz%eQLMO3SL!|E$^O4SL!3R&-L^!uz&]p!&4%%L_!#4f7SQLT!#4f=]O3SL`!$A,9GhQ!&/;1a!s\%h!uo6g!y?'aO3SLb!sT%2SLcO1Q!&/3$!s1$2fQGo!s1%!sa+hO2SLdQ2BQL!%sO&L!-#d$LeO3QG!w9$GsQLdQLeO2QGt!sg$O3Q1V!sq%Gu!s8%5QGv!s8&w!s-&x!s-&y!s-&z!sP%7SLfQLf!$?mB!wg%g!uf6f!uf'g!v=,`!v=%gQLg!{3%`O4SLh!#7|3!&/V$!$RD-QLh!s?$!y3&!&-'&hQLaQ!vk'!tE$`!&-M1i!ti,L!&QP$Li!t_,b!t_%iQL!#DK%bO4SLj!#8c<!x'$k!|Z,d!#8c8b!|W/lQ!&,nK`!%`PId!uT&k!w?6jO2SLm!ua%n!ua,d!t0%kQLn!ua%dO4SLoO2Q!&,`6c!t/&j!t/6i!xH'!#ac,c!t+%jQLpO3SLq!s:%4SLrO2QHBQ!&+t$c!sJ'Q!sH&!&+t2!%EI$LsO!%]',!$>,-!sF$!&+n/!s8%Lm!|+$!'5F&Lp!|+%tO3!%`G/!sS+!s@%3!s|15!s517!s519!tq1uQLsO8SLvO1QLs!&+Y/Lq!s:,!uU$L!/ik,9Q!sY%u!&+V/!sY%u!&+V+cO1O8Q!&+E&a!#=s0a!#=sKg!#7H%L[!$=-1L_!%W{4L!2B3-LV!$3^7g!$<T;g!s+$!&+?{f!$Y%@X!#L[$KQGC!#O{0!$V5/!#LX'!&J/5!#LX@!$Uk$L:!#?^0!$X\/ZO3QL;!$XA@\!tu%OQGTO!&$yA!$I^/!u/+!&GQ5!$U+0Lw!u26!&GD%!$]~+!$Wh$Lx!#J-,g!$W^9[O3QL8O2SL!%}q8!$Hi/!tv+!&ET5!w#1!&ED8Lw!&ED&!&E&:!to$!$VjB\!%{T~!%{T4_QGkQI7!&Dl$!u}0!&Fc'G!'+;%XO2SLzO3SL{O3QL{!#SH0SL|QL|!#<bC!w>$[p!&Ch%!t?0!&D$52O4SL!,ha,Q!&Cp/L}p+!&Cp/!t'$\!uM+Lz!#41$W!%wA1]p!#R4%!tM0!&Ce5!xe$7Q!&CJ$!&C>$H7!$S$6!&B-L!tO$!&B3%H;!tO0!&Aq5!%rw<Z!sq&^p!&@'&!sq/!&AS0L~!s:%2SM0!%q'%Q!%p~$Z!si1M0p+01W!$O&%ZQ!s_&Q!&@d1H!$XN&LGQH!0sf+LGQHKO3QHLQHMQHNQ!&?:&M1!&?:4L~!s:+!&?/-!sQ%!&?/0!sQ%!&?/1!$Oa-!&>x[!#9Y'!%qc%!$jz-Lx!#9;cf!$OiM!$O=<Q!%q?1GD!#;E4J!/}g-!#]\-!$O[~!$O[ML!$O[$!$QQ:!$NW~!$NWHG!$NW$KoQ!$Pq-!$Pb$Kr!$Mb~!$MbEp+01B!$Me$KsQ!$O|-!$Om$Kv!,[m~!,[m~!,[mAc!s+$!%|A&K}!#D7+!0D>$<Q!$AY3P!%Pc$4!+6~0@5!|--K|!vF8!t;&!}j4!#C`+!%|Y`c!sR<c!sR4!5e9<b!sR4!,oAN!01Kz!1D[&@p!$RS5m!/Ro&!s7&@rQ!-}K'!-}2-@vQ!-|Y'!-|I-!-{g<!$AZF3QA!-$D+2!#@<$!#su&SM!$8$,!/=V1sQ1pf3Q!-z1%M3Q2pfUfQ!-zQ%!#Hu&!-rO-qQ!-rOP!td+<!td1!#v%I!$,rB!$@|E!/=V3!-yOA2!w<N=!55_;!w-,M3Q1nfUfQQ=m!#eQ&!-z'5A5Q=r!-yj~!-yj?!/>&hM!um'!-yj<!vv>!zf:M3Q2s!zTBt!zT~!zT~!zT&!-dF~!-dF&!#4U%u!#4UaA4QA6!|M@3!|XK2w!/6f~!/6fpSM5!wNqy!wNeM4Q!tdm!+/jN!/$`$!/0+$!$aY'mfRfQfO!$aW3mfTfSfQ!/gOCA<O2SM6Q!-|~'!-|Z-A>Q!-|%'!-{q-!-{7<!#;{IHQ!#7e0!#;{,7!#4;7!-ym'3Q!-yO%M8Q2pfZfV!-yo%!#4M'!-qm,qQ!-qmP!#4M~!#4MT!w1%!-xm@!#;{O!6HF202!#;{48Q1nfZfVQ={!#;{,!-yI2AMQ>1!-y0~!-y0?!#;{i!/Ue&!-y0<!#;{>!zf9M8Q2s!zTBt!zT~!zT~!zT&!#;{~!#;{3UfTfRO3SM!#NT$=Q!#4XSLQAN!|P@!#;~O!/6D~!/6DnSM;!wQqy!wQ'!wN]M9Q!tdm!+T{O7O3Q!/#_:mfSfRfPO3SM<!/#W4A8QAS!s2&!-$K-BoQ!-#r'!-#b-!-#$<!#7IHBvQ!#7I0!#;_,=!#3w7!,}{'3Q!,}@%M>Q2pfYfU!,sh$!#41+!,t3,qQ!,t3P!#41~!#41T!ur$!,{VA!#;_NA!8'M202!#;_4>Q1nfYfUQBx!#;_,!,{g2C7QC0!,{N~!,{N?!#;_i!}w'!,{N<!#;_>!zf9M>Q2s!zTBt!zT~!zT~!zT&!#;_~!#;_&ATO3QM!-[11@Q2AQC9!#|O2!s>&:O2SM@!#I|<Ff[Q@aO2SMAQAXQ!/,l2SM!8M}'!,il&Bw!sW&!8Fu&!%J|$2O1SMD!#5b+C<Q!,{c'!,{S-!,zq<!}dICCQ!#5z;!5IF;!,yl$3Q!,y1%MFQ2pf^fZ!,oY$!zL,!,o|,qQ!,o|PQ!#5z~!#5zY!,wG@!#5zO!74U;!~B-FQ1nf^fZQCE!#5z,!,wX2CSQCL!,w?~!,w??!#5zi!2Uq&!,w?<!#5z>!zf9MFQ2s!zTBt!zT~!zT~!zT&!#5z~!#5z'!,w`=!#5j%UO2SMH!#Cu5UQA`QBa!#5Y2I!,eB$M!$k+$!#6w'Ff\QB!'7'32Ff^!4x,$MJ!#6u6!yD$YQ!/5BBSMK!,eR'2J!,eR1ML!xT2AeO3Q!,TE92Ff]!2+`$MM!&SH4!,B>>!#M+FGQ1dQDNO!,FQ&!wa/!#M4~!#M4_NQ8WO3fYQ!%5h-Z!%5h0\!%5hO!vIM[O!,9c&!vI~!vIMSMO!vLA!,4S'!,4J'!%3rTg!/<:ynO3O2Q!4_J$!vl~!vlMQ9]!%1y?m!/;}y!/27$!/2$~!v#S!%:@4!%0UEl!/;Nns!y3%!7VZ~!7VZ99|!&GV?r!/;9n!/1W$A!#]0~!#]09Ay!xP&]!s+$^!&F1Gq!/:bc!#T,&!-k/,2SMP!uv}B\!/:Y,!/:M'!/:A'wQ!/:-b!/0|$!/0mN!u9S?A!wq&Y!s+$ZQ!/9I=!/9<'vQ!/9$W}!uD$:!#yYe:k!/8h2!/8W'!/8F'|Q!/82Z!/0-$!//w6!tvS?!$~V%!-xm'!/7f=!/7O'{Q!/75Kp+01C!{\'{!{\/Q!u3MBT!/78,!/7+'!/6x&!$=\$!/6aA!/6W0IO3O2SMRQ!/1o7!tT;!/1x%!/#U'!/5v=!/5i&p+01AQ!/5Q6!/5G0!4\9$BG!t\5BHO3QM!-e%$!#I4'GQ!/5-0JO!/5-6!/4|0LO!/4|>!7`e-MS!v36!sL$!'6p'M!$mS/!+0H'M!y\$BLQ!/47%MV!v<-!,OQ+2GQ!/3|0!8x6$M!4=`/F;QFF!$Uf6MSQM!$]+$BK!$y6<H!s'$n0!$y6CG!up/XQKn!$y&0!uR&3!s8,!+6W%!$y#,I!$gB<HO3SMY!vI,K!$gB8!8J;-MZ!&<%LG!$gBIK!w+%!$y>8!}[$J!&;~-J!$y;,H!$Ok0H!$OkK!,S{&M!4$G2FFO3SM[!$N&2!xC%SM\!$D}%M!$bL8!$CIN!$zf'aQ2}Q!/3'-EQBPO3QM[Q!t>+2zQ!z~,!/2=~!/2=@!/2'&p+01@Q!/1q0Et!$QY4BHf!'>u5!/;H'M]!z+5!8TC,SM^Q!/1c~!/1c<!/1V'zQ!/1B0>}!u[6!4'b12{!1r,%M!+lk2z!uR/`Q!/0v~!/0vEu!%z61:`!uR5:!1M,4!4[z$M!4fN2u!uR/b!%z#~!%z#Fp!/0m1:!/9E5B\!uR4!4Le$Mc!uR2p!uR/d!$S~~!$S~~!$S~A!-+L&MM!#5i/!-2t%2J!-2t1Me!-2t5!sL$!-2t?Bb!-2t5!s;$!-2i2!s;%?Q2zQ!-2I$DAf0QDBQ!-1\'BbQ!-1@3!-17'!/+XMDFQ!/+G0DGQ!/+6$bO1QBm!-0}~!-0}>!#9C;!$U:5!x''H!$T:4C;!#s',WQ!-\W'!-\G-!-[e<!#sCI!6s5<Mf!sO,!#sC1^!#sC%!-Y}$MgQ2pf]fY!-PM$!#km+!-Pp,qQ!-PpP!td+!#sC~!#sCQ!-X;@!#sCO!4w0=!w-'MgQ1nf]fYQC`!#sC,!-XL2CnQCg!-X3~!-X3?!#sCih!w%'[!{4V!zf:MgQ2s!zTBt!zT~!zT~!zT&!#sCw!#r8%!3mX$!-/:-!0J2$zQBxO2SMi!$$y%UO!-~z@AE!#rY%!7zp&W!$%R+k!#PG6!#5/&!-Fz'C_!-Fz/MlQ!-Xw'!-Xg-!-X,<!#5_I!5=S2!#5_,m!#5_;b!#5_%!-VE$MnQ2pfbf^!,XG$!z1,!-M-,qQ!-M-PQ!#5_~!#5_X!-TQA!#5_O!0}D202!#5_4nQ1nfbf^QCy!#5_,!-Tb2D9QD1!-TI~!-TI?!#5_i!-fl't!{4V!zf:MnQ2s!zTBt!zT~!zT~!zT&!#5_y!$#%=!#56'8Q!$#0%p!#56%V!#56+q!-,B18W!$uB4Ae!#L:,D;!#Kb2SMr!#IZ0q!#DU5pQD!s2'!-N|-!-NZ<!}RIDMQ!#5h;s!#5h:!-M6$3Q!-Lp%MtQ2pfaf]!-M8%!z:+!-Dk,qQ!-DkPQ!#5h~!#5hY!-L6@!#5hN!5zzFMtQ!5z=$>Q!-L>5DSQ8e!-K}~!-K}?!#5_i!%rt&!-K}<!#5_>!z]9MtQ2s!zKBt!zK~!zK~!zK&!#5_i!#4X$M!'oU$!#D2-!#Bo$D!-u`E8p!#C<0v!#Cr6Df]!-bq'\!#WI-!0|r38!+_P$M!$mP,!-Li<!#55I!5H82!#55,y!#55;[!#55%!-Jx$MzQ2pfffb!-K@%!yh+!-Bi,qQ!-BiPQ!#55~!#55Y!-J4@!#55O!5zSEMzQ!5yn$>Q!-J<5DaQ95!-I{~!-I{?!#55i!%sL&!-I{<!#55>!z]9MzQ2s!zKBt!zK~!zK~!zK&!#55kvO3Q!-Iq&!#y=1!#4p'>!12R0M|!-q&1\!#4i'[!#4i-}!-:J$!#e4&^!sL+!%fs'f\f[!#e40^!-pM$D?!#e4-_!-pb'D@Q8kO2SM~Q!-oz'6fa!-q&1`faO3QDCO2SN0!s=,afbO3SN1Q<zQ!-o~-!&Wv'd!&Wv-N!7}6+cfdO3SN3QE!-pk3!31j'!-pk/N4!#fQ%fQ!-pk'gf0O2SN5!sV'!-pkOgfgO2SN6!-pk4fffO2SN7!-pk%f!-pk&df0O6fef1O6fg!#fl~!#fl,!#z0'|!#Hi4D!7H|,!-No<!#:NI!%6a2!#:N+N8!#:N;k!#:N%!-M0$N9Q2pfefa!-MP%!#3%'!-E',qQ!-E'PQ!#:N~!#:NY!-LN@!#:NN!6-CFN9Q!6,[$>Q!-LV5DpQ9J!-L=~!-L=?!#:NhN:!vx'g!{'V!z]:N9Q2s!zKBt!zK~!zK~!zK&!#:N[!#9:$M!,l1$!#HO-!-mo$xO!-mo<>BO2O1SN!/e/@hQE1Q2YQ>G!-AN%O2SN<!xJ&a!#4OY!8PU<N!$vj;!-Js$3Q!-JU%N>Q2pfjff!-Ju%!y&+!-BC,qQ!-BCPQ!#4O~!#4OY!-Is@!#4OO!6,pEN>Q!6,0$>Q!-I{5D~Q9k!-Ib~!-Ib?!#4Oi!$va&!-IU<!#4O>!z]9N>Q2s!zKBt!zK~!zK~!zK&!#4O\<xO3Q!-IK&!s+$c!#Gi/SQ2QQD2!#4:$!2w,0P!+CM$!#d71<!%c[-E3!#d73NA!s/$!+LH&N@!#BL5!%+[&`!#4oXE5Q!#4o;!4jn;!-I#$3Q!-Ha%NCQ2pfife!-I%%!yJ+!+Hp,qQ!+HpPQ!#4o~!#4oX!+P;A!#4oN!+P;,!#4o<CQ1nfifeQ>Q!#ra,!+PL2IkQ>V!+P3~!+P3?!#4xi!4kB&!+P3<!#4x>!zf9NCQ2s!zTBt!zT~!zT~!zT&!%9vNE:O3QN!/ZF1hQ2UQ9H!#E?%Q2YQ9I!s3&!&%`5KxQ2YQIn!'7E%!$Qz8!x+$e!#4:Y=Q!#4:;!%&s;!-O[$3Q!-O=%NFQ2pfnfj!-O]%!xd+!+Ld,qQ!+LdPQ!#4:~!#4:X!+Ke'Ir!'5|%dO1O1O3!+PE&NG!wR;!#4[T`Q!#4[DFQ1nfnfjQ>a!#4[,!+Tz2IpQ>f!+Ta~!+Ta?!#4[i!1H2&!+TH<!#4[>!{/9NFQ2s!zuBt!zu~!zu~!zu&!#4[N@9O3Q!+TG9!#4c%!+T?&Q2YQ94!s3&O2SNI!+TNE!{^IKyQ!#4=;J!#4=:!+TH$3Q!+Sh%NKQ2pfmfi!'Cg$!xF,!'D2,qQ!'D2P!xF~!xFU!+RH/!+R<$!+R0B!wDIL0!wD=L!wD;!+R&$3Q!+QJ%NMQ2pfrfn!';v$!wD,!'<A,!wD$!'<AM!wD~!wDVlO3Q!+ORJ!+OE:`Q!#8_'a!wa&!vq$!7-81!#8_,!'<A,5!'<A$!';oJ!xB;!t,/!x?0LQ1pf4!'<-&2pfwfs!+P#%!x<+!'<>,!x<$!'<>M!x<~!x<6!+OM<!+O@:!wb$!'6EA!%'t/!-L1-;QEdO2Q!-K8L!wbC!7;{0!+Ox$:!+Ox&2pf}fyp!-KN'!we+!+P3/!wh%y!$d,$!sO$3!+OlC!wk~!wk7:{O3Q!+OY<!+OL/`Q!'6UD!%,P/!'@2-:!'@2$!'?ZL!wfC8!wf1TQ1pf9!'?t&2pf|fxp!+P''!wf+!'@/0!wf$!'@/P!wfz:xO3!%0z&!17:3!75k$N!#57%!s@/!4-v$N!$my%f~Q!7#E+=f1f;O6SNP!#>`+!#5W5!'7#6?!s1,>!'@E/@!'@ER!x3C>!x31WQ!'4%$!'@_$2pp+01C!-[I$FQE~!x6,p!'@u3!x9$!'@uP!x9z!'@]3!,bW-!6}=%?f3!4-w-NQO!%1~:!x[-:!uB$!19u$N!0|k&}Q!6}>'f<!sG'f:O6SNS!xg0!x\$!'8G6>!s1,=!'AK/?!'AK$!'@mL!x\C=!x\1XQ1pf>!'A/&!x\%B!#6@$!+RB$!x\/!'AE0!x\$!'AEP!x\b?5O3f<Q!1<N-!48n$NT!v}'!s;$!1H2$N!&;I$6p+01DQ!6{:'!;1?%!1<O&NV!wh5!#Cj&!6{&1!s1'C!'AR/E!'ARR!whCC!wh1]Q!'63$R!wh-Hp!'n8&KQFP!wk1!'B,0q!&Q5%!'B,S!wqb!'Am3!}7/!6yX$!1CQ+!1>y-NWO!%7J:!xK%>!sN&X!xL,CQ!6yM'!4-U+Q30O6SNY!#i61!6y81!s1'B!'BX/D!'BX$!'AzL!xBCB!xB1^Q1pfC!'B<&!xB%Gp!#6N&JQJ!}/2!'BU0!xB'!'BUS!xBJBJO3!{b$!#`I-bQ1cfG!#_j$SN!'i'$!s@-I!s@'[!w4/!#N4%!uy$!4C^'!+O%&!w3'I!'>OR!w3CG!w31mQ1pfH!'>i&!w3%L!|8+OQHV!w31!'?&0!w3'!'?&S!w3JFz!|7%!&R7'!|7/!6%L$!5?'%!,un2N\!|82!,d@,!wZ$HO2SN!1no$SN^!#5;,!vD'!s1'FQM!$te&Jl!v#$_p!'Eq&!&qJ'!'En5!uu-SN_!x,bKnO3fHQ!1Xz-!1M>$N!5$z'!s;$K!s;%a!~],MQ!1J[%f!2I\&!~],b!#8+/_Q!#BW'!s1$L!'?'+K=Q!'>FL!u9:!+R03!x:/P!4GU$!4'Y8NcO!%Ar:!ul%!/1C%Nd!um,LQ!3YV7!un%e!un5KQJ!}+'K5!xT,UQI!-]|,!'D45!xT0f!vAJ!+S|;!+Sl6!'@3-4QGcO2Q!'?RKJxO3Q!+SJ9!+N6-J~!#8U/!'3A$GTO2QG!#Qe4!&mf$!'2\-K!-9a%NgO2!#5o0!'2L9^QG}O4SN!71x$SNi!#oG3pQGPQL?!#o=7!'4O6LI!%Ap-!&g6$O2SNj!z'$7!'0-&Nk!v&-!+Iu,!'/|9_QGkO4SN!+[f%NmO2SNn!#cZ-L!+Hh&!'=q&SNo!&p|7HQLIf0O6QH5!'-aK\!z-%cQLKO3SNp!s:%2SNq!'-G'!s1$!'-G$!s1$LWQ2BQL!/W1&L!3=p$Nr!'-:/WQNr!'-:$Nq!'-:&!sz%u!s8%5QGv!s8&w!s-&x!s-&y!s-&z!sP%7SNsQN!608$!&pV=H<!#8[-!vO$Zp!&nr$SNt!&p2,H<!x%%!v~%!',0&cQLKQ!uv'4p!&v%%!',R-dQLX!vW,]!vW%dQLX!}_%]O4SNu!%D~<\O3SNv!yW,_f!~/$wQ!%={3!17y-Nx!',EL[O3SNy!%E+G_QLR!'+Z9^QL]!''l-^p!'6r&!'6[%!''l2!0M9$NzO2SN!%S#$!''o3!sI&|!''r/!s;&}QLP!yg$P!yg'M!yg%~O3SO!,l#0!sY%O1QLPQ!sF%2!''~+!sC&3!'+%+!s8&4!'+++!s8&5!'+/+!s8&6QNzO8SO7O1QNz!&qN0\!s:,!up$O6O2SO8!sH'9Q!s\$O6!&qY0\!s:+!%Hh$^!'+2/\!%Hj0\f!+B:RNn!%Hj1NoO3SO9!'+53!~q$SO:!$3<%Nk!%=17f!|m$!&qON!%Gnr!1On,N!1On$O!#7Q$6p+01PQ!1c{&:v!80d%!#<['O<O3QKlQ!+Dn'2zQ!+Z='!#>A-T!sf$~!40D9O=O!&rwk7!%Gs=!&l'&N!1Hx$SO>!x3'!#D>+!#Gg-!%St$Ip!,r1%1pfGQF?!#Gs,Kp!#Ki&NQF=!#Gs0K!s='!#Gs/!-vJ5!#GsX!#Dd$G!#Dd/Hf!vl$?!#Dd/J!s;%@!x@,!#Dd+Lf1!x?2A!#Dd7!#Js-pQ1pfM!'[;&!u~%Qp!'fS&!-1%$O2SOB!v%,!'[W0!v%'!'[WS!v%<!#ETDNf!-AX8OC!#ETA!-Ux%OD!v],!#ET'!6SD0!v^%E!#S{1!vS%!+gk$L!+gk&!vS%Pp!#N1&SQHd!yS1!+h+/!vP+L!vP%!sU$!vP$L!vPCI3O3QOB!#C>0!ta%!{6$N!'dQ&!ta%Rp+!-3e%!-$^$!$3a51hQ!+gR$P!+gR%!sa&T!u,+WQF~!sa,!#Rq0>!'8\7!uV'!'8\BSOF!#F/5!+gL%!#3~'!6vv%OG!#D<8!u9%;Q1pfOQK<!u9-Sp!+e[&!--\$O2SOH!'6j7!+g//!u5+!-gs5!we1!+fV8OF!+fVI!+e#0I7QG_Q2BQG!0=[&GM!uC$!ta/!'`152SOIO3SOJO3QOJ!#TB0SOKQOK!#CvB!uz%!'cA0!t?'!'cA8SO!+zQ,!+c]0O!{h$!+c]+!t'%W!u]+OI!+c]2!sH%!+c]/!tM+!'fF5!wI$!+av&!+aj$KPQ!6iN5!+a6K!tO%!'>V0!tO'!'>V8O2Q!6gS2p!|s$!sq%!'=Q0!sq'!'=Q/SOM!s:%2SON!sw%Y!'5N%!+]R1O!}v$!+]R+!s_&Q!+]G-1zQK\QK]Q2fQK_QGU!y^$U!y^'!/kD%QK`QKaQKbQKcQKdO8SOO!+^#%!#C',OM!s:+!+^%-!sQ%c!#Bx/!sQ%c!#Bx+!+^6&<^!+^6iO!%Pv%!#?z-OG!#BVi!#Aa0M!#Aa%P!#8h+!#Aa'fO!4SA3OQ!#AaMfR!4RY:OR!#Aa~!#Aa,!v<<!+`T:SQ!1sj-B!1sj$O!+#{,GQ!6di'fE!uS+<cO6SOT!'4^=!#aM?!1sf-OUO!%c>~!%c>4!1sf7>!1sf$OV!up,BQ!6cy'f@Q<if>O6SOW!'5Y=!uj/!6c2$fCQ<n!414-OXO!%cPL!%hPK!%cP<!+]F~!+]FrN!6_S5Io!$?J:!#dJ,!$;7H!,lr,!$H5<KQ1nfmfiQIw!$H5,!,l,/I|QI~QJ0QJ1QJ2QJ3QJ4Q!,jd~!,jd2!$H5hO!;ht&!+a<<!$H5>!$C#8NKQ2s!$BmAt!$Bm~!$Bm~!$H5D!+`/$NG!#I0/!06k+TQ>UO3!+`:,SO!#tG,!,uh+[Q9\O3!+Yz&O[!sQ%\!|#/f!$Ua&i!{~em!{~FMQ1nfrfnQJ:!{~-!,nI/J?QJ@QJAQJBQJCQJDQJEQ!,m'~!,m'2!{~j!0rQ&!,~p'!+dN$O^!+dN%SO_!wB;!|??!$Gz8NMQ2s!$GhAt!$Gh~!$Gh~!|?G!,q6%!,q,$JI!#<2'f!;O%&!#O}$`!#y-7!|A,iQ9jO3!+c^&Oa!#y<$O!/hq'!wv$h!|:ep!|:E!#\q'5ftO3SO!<R#%!+ck1t!,xM2sO2O1SOdO2SOeO4SO!/CD%O!/CD$OhQ1nfqfmQOd!}8-qftQO!/CL/fm!zm%!,Rf&O!#gi%!s>%O3SOj!,xR%!sO&!7|N&!s5&!7|N&!s5&!7|N&!s5&!7|N&!s5&!7|N&!s5&pO8fm!~K~!~Kuq!&O2$iQ!&Uz-j!#6o$!:J>$!s8$l!s8%s!ye01!yeex!yePyO3SOt!ye8yQ;VO4SOu!yK&v!yK%wQ!7P7$!yB$v!sL$!yB0r!w~%x!yB'u!yB&r!yB'!-,O&!sO&z!yB&!s5&{!yB&!s5&|!yB&!s5&}!yB&!s5&~!yB&!s5%P0O8fr!yB~!yBUSP1!yEAQ!7}{&!7}r$9~!,~L&P!&XvOw!,~L$P!#f2-!$V,,!y2&18!$V8JB1!y\N6f~O3SP4!$$J$E!+jU%nf{fwQ<7!#3`,{!011$!yD%!4tB'EMQ<:O3SP5Q<;!4t:E!x?~!x?E!2WG$!&ZF<}!,~4$P6!wO3!$0A,!&Z>@!$U}0!,q%,!wOE<p!,q+%P7Q1pf:!+_s'np!$Ej$Q?_!wU,p!,pt8J[Q?d!,p[C!wM~!wMI!2YP2!,~5%P8!#l23!&[o/|!,~5$P9!wf-_Q!&[gC!$Ur0!&Ob$!w[J;p!&PB$SP:Q!-&l$[!w[-Af|Q?k!w[1A!sX$Q!4n''!4mw'EZQ?oO3SP;Q?pQ?qQ?rQ?sQ?tQ?uO8f|!wi~!wi>?3!8Ud&8wQ!8UN'!8UB&p+01CQ!8U3T!$Tw0BI!w8N!v^$JO3SP<Q1pf?!+_i'!w8$!$DS$QJ!{p2!,qI2JcQJdQJeQJfQJgQJhQJiQ!,ok9!w0~!w00B!6&D%!#[d'!8R64!s+$Rf1Q!8Qx&!#\e$!8QhI!$SV0!&TN$!w;J@p!&U1$SP=Q1pf>QEm!w;-F!tU%EjO3SP>!w>/!s@$IQEk!#?'-!sT$!#=j$!,XW&El!$-5+B!#?1%P@!$,n+!sU&A!$,c+!s8&B!$,c+!s8&C!$,c+!s8&D!$,c+!s8&E!$0'+!s8&F!xi%!<3_1SPG!xlsB@!+eqGHQ!8P?I!$T10!,rX,!xCE!wc$OO3SPHQ1pfD!+ac'!xC$!$Ix$QHU!|X1!,ro5JnQH[!,rVF!vjs!$J939!+epHGQ!8L{>!$R_0MX!vpNEp!$+r$SPIQ!+iH$?!vp-!$+u$QF<O3SPJ!vs/!$+s/!|5/!4e<$P!/;?&F>!|5,G!|5'L!|5,!sU&M!|5,!s8&N!|5,!s8&O!|5,!s8&P!|5,!s8&Q!|5,!s8&R!xF%!$-L1SPS!xI[Kn!+gHBMQ!8K[>!8KQ0!,xT,!wsE!w;$TO3SPTQ1pfI!+c#'!ws$!$-j$QHh!{e1!,xZ5JsQHm!,xAF!vB[!$-v3!8Ho4!s+$!+gG2LQ!8HB3!8H80J!#34NJp+!,oQ$PUQ!$V-$f!vM-!$-d$QHcO3SPV!vP/!,oh5K1QH|!,oOGPW!vSCI3!+fnNMQJ{!ujNOp!+@:$SPX!$4}$!+@=&!uj$U!y#$QG@O3SPYO2SPZ!um,!,of5K7QIS!,oMGP[!umC!$/53:!$aM2!+f:8!/{F&!5<u,SP\!v1<KA!8BC,!8B7'!8B'&p!+b`$!8Al7L!%bQ<!+@n3:!$U38Vf1Q:!$T~,U!+cs4!3Rp-P]!+@4:A!+@4Bp!$,@&X!$/;5!&iL+!+dd$!&i:/Wp!+<}%LC!&i'+YQ!+<04!+bG6!+<0BLF!&g{7Z!s'$!&g{-Z!&g{,!+8hVSP^!#wm$SP!#vf$!+b>&!8<S&!uL%:wO3QO9Q!$F&'2zQ!$Sd'!8:9~!8:9-!+Jx6!}g+Np!+gm%P`!$<9$!$9s%!}g%!$9s$QF}O3SPa!#4S-!,wY5K?QIB!,w@GP!,%34!$7j$P!#qc$!$<@0!tw%Pp!+i%%Pc!$<O$!+rT$!tw&Vp+01RQGG!%I,7!sk+Rp!$Pc%Pd!$<Y%c!sk-!{7$TQG`O3SPe!$<W:!,kw8K\QK^QK_!$2:3p!+J:4SP!$^24!}@%!$5c+!s]&SP!$%6$P!$<l&Ph!~T-g!$<l1!u[%Qp!$Uc$SPi!$<{$GO!u[-!}6$SQG!14U$Pj!,}#7!,u22KFQKGQKHQKIQKJQKKQKLQ!,sT/!uT/k!#3r%!-3g'Pl!#3l6PfQGff0O6QJ|!+Lz][!,|f~!,|f-Pm!$>e%!+K[&!#EN-!9=W$P!-=2&Nh!#EN+W!#EN&o!#EN+!sU&p!#EN+!s8&q!#EN+!s8&r!#EN+!s8&s!#EN+!s8&t!#EN+!s8&u!wb%WO2SPvO3QPv!z-01SPwQPw!$?xB!,w88KRQKTQKUQKVQKWQKXQKYQ!,uG0P!5h~,QGY!$?~,P!#>'$!$?~'!t1%!+OS+Pv!#7<$V!$?~'!sH%!+Np+!w@2!2-1$Py!w@'!#Rw,X!w@'z!w@,!sU&{!w@,!s8&|!w@,!s8&}!w@,!s8&~!w@,!s8%Q0!w@,!s8&!-%5%X!u~$Q2Q17QH9!~8,Zf1O2SQ!~J$1!$^c/!2qM-Q4Q!8+PG!vH&SQ!+w%HZ!vk&!+Ow/!+Nk2GO3SQ6QHJ!+Nc3!si$!uN%7!$BY9Y!t0&!+SE/!wu/!2?x$Q!-`@&L!#N_,Y!wu&Q9!wu,!sU&:!wu,!s8&;!wu,!s8&<!wu,!s8&=!wu,!s8&>!wu,!s8&?O8SQ@!s7%2SQAO4SQB!$D5$!,za$Y!uE1QAp+01V!$D5%YQ!sb&!$_/%Q?O2SQ!#:^$5Q2;QQ@O1QQ?O3SQDeQQD!$_X&Q>O2SQ!+S9'9!sO&>O3SQFeQQF!$CQ&Y!$CQ1W!#@<0Wf!+Q~RPj!$_M1PlO3SQG!$_M2!#7B$SQH!#@I%P!<Uc8!+RJ~!+RJ8PQ<d!$Cz=!8$z~!8$zA!+R+-KQ!8$?2p+!0@@,QIO3SQJ!w;3I3!w;%K!'%z2!0:a'QL!#3@4!;4q-QMQ!8#|~!8#|<!8#o&p+01FQ!8#_0MTO3SQN!ud3Kn!ud%O!ud3!'4E%2SQP!ud5F!ud/QQ!8#B~!8#B<!+S}-A!'#c$!3<x:!,zdWQR!trE!$DD~!$DDF!$fu&Oa!$fu$Q!%J5';Q1=QKz!$23:!$'AH!#Rz,A!2~o'pf4QEK!#KP$2_!,sM$2`Q!,sJ2!#\3?!vw$!%1zS!$8a,OhQ2sfqfmftQOe!$8a,!$2J+!$8a$mO1!sI%3!$1'C!tO+!$8a~!$8aZQ9]O3QO_!#N\/2UQI|!$DQ&!'C60UQ::!,~o&!#M[&!,zr+9{!1@I%O!,zf=n!yKYL2!x8P1hQL3QJOO2Q2s!%YOA!x@$!%YO~!%YO_!x@S!'[^3!$=m'o!$=m-QT!#P~,d!#^f'!xV+>d!%kR%SQU!,zH7:;!xw&SQVO!,zH5m!~{e!4Ab/EX!~{+{Q;F!~{&t!6<3$FO3ft!~{~!~{$wQ2sfvfr!$8@%!ya+!$8'+!ya%rO1!sI%3!$6dC!ya~!yaU9|O3fn!$<}/!/Le%!$<z&q!#Y0-!%ix^!v~-B1!xT0h!xT'!#<o%!,u0&!%_=2!xZ~!$>80~O!,uP%ENO2SQW!#3X${fw!1Ap%!xu+!$7\+!xu%!1Aj/!xu~!xusB\!#3G$!'A4$Md!'nMU|!'nM=!$<GH!yB-B!9]^'pf5QF1!y7/FQE!4bN&!%[S2!y7v3!y766p!$4e$!z}&!3Iv%s!zj$!%b]$!1<9$!y='p!$4g2!yC%!1<62!yF~!yFT!$4h$!$=b;p!$4h$!'q,;!$=WH!s1+9!%R}/;!%R}r9!x26<p!,nG+:!%S1'!x2$!%S1Lt!#V}%!%S1z!x;k!$5s3!'s>Ep+01B!'sA2!$>BH!s1+8QB!4ZD'pf:QFR!~#/KQFP!%?X+!%\15!~,v8!xy6;p!$7E$Q!$?i$m!xy-!$7B$p!$7,%!xy1!$7D/!xy+!1:p5!xy~!xy=B@!%n+2!%ms'N!'\],HQ!%mSb!%Yb-@!%Ybr>!wu6Ap!,qY+?!%Yn'!wu$!%YnL!wu'!%Ynz!wuS!$733!%mF=N!'_o,GQ!%lrW!%Z/'!%qC$gO2Q!%YXc!t,-!w{5@p!%=v+>!%=v'!w{$!%=vL!w{'!%=vk!w{JKn!%m/,!%l{'!%lo-MQ!%lWW!,sj-E!,sj$!%[lc!t,-!wM5Fp+!,sZ'D!%?E'!wM$!%?E4!wM,!%?B0!wM'!%?Bk!wMJ!$7p3!%l;=!%l--LQ!%kmLJ!-#1/K4O2Q!%]'K!wXDB!wX6Ep!$8g$Q1pfC!%@J'!wX$!%@JL!wX'!%@JT!wXI!$8u$!%ky&!%ke$!%kQI!,uC-IQGOO2Q!,tbK!voDG!vo6Jp+!,S$'H!$9i&!vo%!$9i$!sF$QGA!vo1!%Ac0!vo'!,SAT!voI!$9w3!%k43gf1Q!%jtAP!-2h,HQ!0v^$!#B:&YQGH!#B:+!%>o5!#B:lKA!%jx,!%jl'!%j`-VQ!%jGCL!2J^,NQN!1V1%H2!ttl!$;}3!%j2=!%i}-UQ!%ic8P!2n%,MQNiO2QH0!trJGf!,|zB[!,|z?!7I~,SQ!#=`,4QLZ!vW%Nu!vWTN!1T^/\!t6$O2Q2zQLE!,|?JZ!$?J4!4fb-QY!%h4$!$2\3QXQNtf0O6QLD!$?J<]!s'$!$?J?!tB%!:;1/!vP%!tY$!/>H2!u[&3SQZ!s;,!,pR%!+%|,^Q17QL`!v;,`!+%b&LU!$@$6Nv!$'FG`!s'$!+%19!}{$_O2SQ[!$@7+_!$@7,]!#~y0]f!,{Id^!,{I:LOO2QL^!#5C4L_O!,zd<fQL!>#?-!%o;EgQLg!sX+!%o56!sY5iQLi!sY2!#:30>QL!4M<-Q!/]>4!y9&!,tS'Q]!{o/dp+01!'ta%Ll!%ol&Q^!{r%i2h!,xt$!9f7$hf!%ovBhQLa!t~+SQ_!$<`1Lj!zy4a!y=&SQ!9Gw7Q\QQ!xk$QLk!%o}Ke!#8^$l!,oV5k!,oV%QaO3SQ!v3$eO2SQ!,w`+Q!,w`+Q!,w`/lO2SQdQ2BQQ!,w`&Q!,w`$Q!,w`/QdQQ!,w`%Q!,w`'!t/%u!s8%5QGv!s8&w!s-&x!s-&y!s-&z!sP%7SQfQQf!$:ZBLo!vv4c!xc$!,vu0o!x[%!wW%!%p#&lQQaQ!v$'!u_$d!%pI1m!vf,Q!,vu$Q!,xV,f!w3%mQQ!,xV%fO!0~A=e!z;/h!+6S8!:/A-!%pMKd!+6PIh!uK&o!y36nO2SQh!uX%!,yO,h!t0%oQQ!#J#%hO4!%q59g!t+&n!t+6m!z9'j!t%,g!t%%nQQjO3SQk!s:%4!%qx-g!sG'Q!sE&!%qx2!:5<$QlO!,vf9!:4s%!%qr,!s8%Qh!{2$h!{2'j!{2%mO!,vf0!sS+!s@%3!s|15!s517!s519!tq1nQQlO8SQoO1QQl!%UX/Qk!s:,!$9'$n!uF,9Q!sY%n!%U`/!sY%n!%U`+g!%qZ/e!#980e!#98K!$5/$;QQ_!$931Q!+2c5!#4K%!$/p$Q^!$/`7h!$8Y;h!s+$!%qT~!%qT,!%qG-YQO<!$T]=!%p[~!%p[-gQ!%pMMW!#Lc$G!%gZ'sp!%gZ7!#Lc+!%e90!#Lc&!%e9C!#LcJ!#J9$!%pM&!%pA'!%p5-VQ!%otD!$b+,]!uY%MQNg!uY-Zp!$S+&!/CB$O2SQp!u\,!%a{0!u\'!,ySB!u\M!#Jy3!%oW=!%oJ-UQ!%o09!$Z+,!,|2%L!,|2%!ug&Yp!#Qh&\QGR!xB1!%cn0!ud'!,zAC!ud4GfO3QQp!#C?0!$Yz2^!tm%NQNi!tm-[p!$VZ&!&3m$!$Y|C`!sm%!&3v$!sm+]!uE+!-J/$!%oT@!,u-0!un'!,u-/p!$Ky&!#D?-q!#FU5!&4y%!$`++!$Yf$Qr!xB-h!$Yf<!#G<$fOQN!#mb-\p!$YC&!&5'$O2SQs!%o`7!,ye0!uA'!,ye:!x1+!&5N8Qq!&5NC1!$YPE`!-#L~!-#L4cQLKQI7!&6$$!u}0!&79/!s7%2SQtO3SQuO3QQu!#Ya0SQvQQv!#DNB!w>%!,|T0!t?'!,|T8SQ!4kM,Q!&6@/Qwp+!&6@/!t'$`!uM+Qt!&6@3!sH$!w-$dQLX!tM0!&6H5!xe$7Q!&6,$!&5y$Nx!$Uz6!&5EK!tO%cp!#Nu%!tO0!-G{5!%p|<^!sq&!#GU$QLM!sq0!-Ed0Q!$V}$O2SQ!,93$!%p|'^!si1Qyp+01[!$Sm%^Q!s_&Q!&6N1N!0Ms&LNQO0O3QO2QO3QO4QO5Q!&4q&Qz!&4q4Qx!s:+!&4f-!sQ$!&4f1!sQ$!&4f2!$TA-!&4h[!#B4's!#B4$!#?a-Qr!#Ani!#@y'!%p_,YQOQ!#@y>!%os~!%os,!-;sT!%os&!%of-PQ!%oM$!$Uf9!%n|~!%n|A!%nj-KQOWO3QQJQ!$U3-!$T|$QMQ!%n4~!%n46!$Q|4F!$Q|$QNQ!$T>-!$T/$QQ!+Q{~!+Q{~!+Q{Ad!s+$!%{+&QU!#LL+!,~{&!$F43P!4_b/!+0_'!4_b-QT!vF8!t;&!{[4!|1,!/ZT`!-#O~!-#O~!-#OG!w[&M!3\:52u!,jC&!s7&!,UERC6QC!+?C&!5VJbwQ!5V#~!5V#oSQ!-B=1!u'0!s4K10!,\L,!wNdM?Q!tdm!%iOATO3Q!,bp%!$Wz'ufVfUfS!$Wx3ufXfWfU!,q>CMCO2SQ|Q!,N,'!,MaGRQC!8lD&U!z>e!5Xe~!5XeoQ}!z>sYfXfVO3SQ!9[S&!wQVMGQ!tgm!zAB!,Fb>ufWfVfTO3SR0!,Fb4M@QM!$G#&!+`@GmQC!&'0&T!yze!5Z[~!5Z[oR1!x9jAaO3QQ!9::1!~R%!&dx3!s>&jO2SR2!#38<Ff_QAFO2SR3QMKQ!,J+2SR!%AY'!+In&C!sW'5!+In%!%$q$2O1SR6!x[,!+WT:D8QD:!xs&Y!xsec!xs~!xsq7!xsk!,N^>!xc%pO2SR8!}g6JQMNQMe!xR39!+A,$R3!yp1Ff`QC`!yo4Ffb!8Mp$R:!yn7!xH$]Q!,J&BSR;!+A='2J!+A=1R<!tq1!+4f?2FfaQCEO2SR=!'PE4\!yzb!,N$$kO!3OW&!z&~!z&m>Q>@O3f]!$dP/^!$dP0`!$dPD!vIXyO!3Bv&!vI~!vIMSR?!vLA!3=g'!3=^'!$a|Tk!,QKyrO3O2!8<k%!vl~!vlMQ:B!%v'?q!,QKy!,Hx$!,Hi~!v#S!$hJ4!,QKEp!,QKn!&Dj$!88g$!v2~!v26:T!,QK?v!,QKn!,Izl!u\Tk!xP&a!s+$b!,QKGu!,QKc|!ug%!#F\}:`!,Q<?{!,Q<bp!,K''!,JtN!u<SB!,Fr%!,9i$M`!,Q?Gz!,Q?Wp+01!:d%$>!,eDe>}!,QBCp+01A!,QE[!,L+<!tySBH!w&&]!s+$^!,QEFp!,A_$0!u20!u#$!,QH;G!u#$E!5wAMEt!,Q9BF!,Q9PMO3O2SR@Q!,N+7!tT:!,N5&!,E~+!,Q9HE!,Q9EL!v2$F;!t\5FFO3QR!zg%!#Hz'!,Q92NO!,Q9DPO!,Q9>!<l\-R!#Fy6!sL$!0?>'RB!$>A-!1{r'RC!v?$Z!,Q9&R!3JT-!+67+!,Q93O!wV%E!,Q9/\!/_>$!$#S3RAQR!:Fn$MY!$NG<L!s'$n0!$NGCK!up/FQQI!$N>0!uR&3!s8,!2XY%!$N;,MQ17QG8!v/,O!0e`'5!$N;6I4!#{yG!y0$O!$N;9N!s'$!%gI-N!$N8,L!#xp0L!#xpK!+9n&RE!$;~1FrO3SR!%N33!wP%SR!%N3&R!5\X8!#llN!$Oc'!,PF3I!,PF$RGQ!t>+2zQ!z3,!,PF~!,PFLD!,PF1F!:RM5FFf!,Hi/!2v8$FH!,Ou~!,OuF~!,Ou1F:!u25Et!u21!3/T$Ev!,OU~!,OUFy!,OU2{!u25>}!u22_!s+$`!,O5~!,O5Ft!,O52g!u25!;5U%!u2+!3Mg'!#{p~!#{p~!#{p@!+bN&R=!#48/!+h_%2J!+h_1RI!+h_5!sL$!+h_?!,NC%O!+h_/!s;$!+hT2!s;$!+h@$!+h4$N2f0Q!+g^-BbQ!+gB3!+g9'!,NmMN6!,Nm1N7!,Nm%f!,Nm&!+g#~!+g#;!#}+N!x''8!#|+4Mk!#m;,!,1J:RQD!#tO&!-3/bw!-3#~!-3#qR!'0V1!u'0!s4@!#fS%!-Hq0!#l5+DQC`O2SRK!#l5%YO!,Ef@8p!#ft%L!sW&[!#lf+M!#Dt6!+_Y'!,%P'^!+s^/RNQ!,$}'!,$m/`QD!=DN&]!xXe|!xX~!xXqO!xX]!+w}A!x/$>:!#jD%P!x/&Z!x/,Q!#H6$!4B>1RQ!}b6vQM!<w{&!+rC/oQDq!#k:iw!#k2~!#k2rR!w|M!#:-$RN!}H4!,2|$x!,2|E>B!|R1S!}07Dfa!+|k'`!#;X-!>Ki39!8Ea$R!x7/}QE!>-W&a!x7eb!x7~!x7qV!x7N!+a;B!wr$D2!wr1!;:x0Df`!wk+_!wk/X!+TU$!#@E&b!sL+!;~a'f`f_!#@E0b!,%I$N0!#@E-c!,%^'N1Q<zO2SRYQ!,$v'6fe!,%~1dfeO3QECO2SR!2vT'7feffO3SR[Q@:Q!93}6fh!%_T-R\!t-&7fgfhO3SR]QJI!,%~2!8>a$@7!,%~0R^!#Ab%jQ!,%~'kf0O2SR_!sV'!,%~OkfkO2SR`!,%~4jfjO2SRa!,%~%jO!,%~%hf0O6fif1O6fk!#A}~!#A},!#Sh'W!#6m4N!$/~,IjQI!@LT&`!}Pd>O!}P~!}Pqb!}P?!|<%RU!#6S3!,A5$}!+y$=DX!}O%c!#@M>NGQI!#:w&e!w<e`!w<~!w<qd!w<@!+TL?!w#+!5<5$R!4[B2Ah!$KE4@9!#R',It!#Qs7!'<s&Re!'<s7J!-q?&d!wnd!6`v~!6`vQ!wnCf!wn1!'8,1!'7c$!'7>;!1yrC!sO'!vodm!vo~!voqg!vo3lO3Q!'2;3!'1mG3!v5@!%m@-2!'1m-<!v/3!sU%hQ!'1^$2QO!0K|'!'0m2OiQOj!'0d+OkO3QOlQOmQOnQOoQ!'/e~!'/e2!wVa!%qc'!'/b-!'/V$!'/JG!wBP!1{QE!'/;$2Q!'-u$Q!'-m5OxQOy!'-d+OzO3QO{QO|QO}QO~Q!',e~!',e2!wBj|O3Q!',OJ!',B?4!wT,!$4e5!0l10!',B,!wT<P4QQW!wM+!'+v2P5!'+y,!8z/H!wM~!wME!'+s<!'+f?:!vs,!0k+C!1viF!'+T$9!'+T&!1u5t!v5T5O3Q!''H<!'';4!0i^O<!v0F:Q1pf8!''%'!'&p=P;!'&s,pO3!'&m~!'&m?!v{3?3!0hgBC!46#$Rh!vm3!#=m,!$6h5!0hj0!1ubF!'&^$>!%t$&!1rI\!uzS!%rj3!42e%Ri!yr4!0g[2B!42h$Rj!v;-`Q!0g^G?!v0F=Q1pf=!'%S'!'%<:P?QP@!'%0+PAO3QPBQPCQPDQPEQ!'#t9!v~s!'#qK!0fdX!1sKE!'#_$C!%oi&!1r5D!uYS!%nS3!0eRIG!0eRM!&~`,!u_=IQ1pfB!&~N'!&~7:PKQPL!&~'+PMO3QPNQPOQPPQPQQ!&|o9!vU[!&|lF!0e6L!1vBF!&|Z$H!%l#&!1tsD!u1;!1u34!0c|HL!0c|BJ!zvGU!%@5$!%ic%K!wGD!&zDPL!&zD-!tS=X!%<F%!$6L%kQ!1iT5!tV2!%f43!0`AKP!2%x<KA!%aCBV!%aC9L!5%n<!%?y3!%`O@!&tf1!%[[-Y!%[[$!%,4:!1rc~!1rc-!&tf6!&tT$K!%Fm&K!0aH4!&sO$R!/e501hQ!&s=$M!&s=%!#^R1hQ!&ro$O!&ro%!$=n7QK!<aG-Rl!tI5!&qz&!&qk'!0?-%Rm!wL-!&qk/!&qY$N!&qY%SRn!%>[1K!3q6,Q!&pU8Rl!&pUI!&n~6PnQPo!&nr+PpO3QPqQPrQPsQPtQ!&m^-RoO3QR!8%U1SRpQRp!$>V5!%<Z/K!:45-!&l}/K!+&+$!uj&!&l}4Ro!&l}HPyQPz!&lq+P{O3QP|QP}QP~QQ0Q!&k]/Q!&kZ'!&kN$Q4!0<^6!&jrdQ6!&ju,J!0:T5p!%Et&!0<o9!&jl:Q8QQ9!&j`+Q:O3QQ;QQ<QQ=QQ>QQ?O8SRqp!&iL%Rr!t0%y!&iI8Rrp!&iI/!s_&Q!&i>-Rq!&i>&RseQRseQ!&i3-!sD%>O3SRteQRt!&i32!0<3&!&i3cR!+IZ%QGQ!&hg'Rm!#4:7!&hg~!&hg:?}!%:#=!0;m~!0;mMK!0;m$!%:#:!0;m~!0;mHF!$?_$!%:#:!3+MWRu!vhE!$?D<!&ec~!&ecl!&eU+!#ejC!#R=2!#i+9!/9}~!/9}P!#i+Bv!#dWa!v/J!/mN~!/mNPSRw!v2A!#cDs!vL-!#cO:!$q6/Q1EQ!B/&'Rx!/5n~!v[S!#bO_!s1$!$q5M!u~1yQ!7@?N!u~~!u~%!#b@X_Q!$p|P!uy1z!/7Sg!uyS!#a>;!#a-:!s1$!$p{M!u[1{!#aH%!u[~!u[6BJO3Q!#`d<!#`T/_Q!$pjP!uV1|!/8}O!uVSB@!$ps>p+01H!$pvb!uE1}!#_d%!uEy!#_;3!$p|Ep+01G!$q#W!uP1~!#_U%!uPaKn!$q,GM!$q,W!u#0S0!#^U%!u#a!#^+3!$q3IL!$q3L!u,11!#^F%!u,II3!$q9BR!$q9L!tW1!,$K$!tWK!1?93!$q<IQ!$q<A!tb13!#`-%!tb1GDO3QS!&860!$qB/!sk/f0O3SS!#`\$!sP+!$qH'!sP55!tj/f1!#^x%!tO2!#^q2!$pv%S6!uv-!&{5,!$pv-!uW17!+:+$S8Q!'U/%!%\A&S7!'/B$S9!0fw/S6!#L/7!#Q>T!$lF6U!$lF$!2T3:!$lF~!$lFMP!$lF$!#S4:!$l$~!$l$D!#S/$BX!#S/=!$ke~!$ke6!#Qy~!#Qy~!#QyM!{d<!%cr~!%cr~!%cr,!~n&R0!%cF5y!%\K&!s7&!%U2UMhQ!%RHk!'2J4aO3Q!%YI%!#7O'yfZfYfW!%^h3yf\f[fY!%^hCR5O2SS:Q!%RC'!%QwIMoQ!%O5k!u`5!%OF>yf[fZfXO3SS;!%OF4R2QR!&y+&!$kZIMuQ!$hp\!uA28WO3QS:!wj1!w/%K!#oV2!s>&L!#oO8!wj%Ffc!=eK$S<QR;Q!%O{3!sM%!$iW+^!sT$!$dK%\!$dK'S!0DC,!$i&=M{Q!$f@\!v$3!%Qe>!up%PO2SS>!x26:QR>QRI!ub2>@O3QS!-1p02FfdQ8_!vy4FffQDK!vx9!$aM%!%M'C!$bb&2J!$bb0!te2!$_->2FfeQCyO2SS?!%TF4!$XObGQ1dQE6O2!$XW~!$XWpQ!5`8/!5`+$!5_xM!v4M>O2!$WO~!$WOp!$W0$!5\<J!5\/E!#a\KEIO!2Cq$!#^J~!#^JN!5X{;!5XnE!#aJKEO!%J}~!ulW`O3Q!5UR<!5UE:!#a8KEVO2!:]O%!ug~!ug6!5R<;!5R/:!#`~KE\!%KRi!uIS>}O3Q!5N9<!5N+/!#`lKEfO2!3QC%!uDy:{!#`ZB@!#`Z[En!%L%Q!u3S!5E$&!%<C'!%RFF~!#`EPE}O2!3Lh%!u;aF:!#`3GE!#`3PF@!%Ly9!tmT!59\%!%B;'!#_yID!#_yEFOO2!3H/%!tsIF[!#_gBJ!#_gEHaO2SS@QR!%&PM!%Nj&!%GN+!#_XHI!#_X:FcO2!3Af%!tP1FrO3QS!%Qb6H!0F+4!%QV2TO!%QV8F!#`W6!2%G2!#_-&A!uL-d!#_-1HbO2SSB!#Es$!4{&%!$na&SB!%L]1G7O3SSC!%Bb2!5$s$SSD!#_=&A!#Z-7!48{T!#_=6M!#_=$SCQ!t>+!uj0!#_=~!#_=LH!#_=$I`Q!4:M7!#_=~!#_=HC!#_=$IbQ!49|-!,|D'!#_=~!#_=6!47_`!46T~!46TrS?!%I01`!#Pr'!%/i,!%/f5!sI$!%/f?!%H[%!%/f0!s;$!%/[2!s;%ZQ2zQ!%/;$R\f0Q!%-e-BbQ!%-I3!%-@'!%I,MR`!%I,1Ra!%I,%j!%I,&!%--~!%--;!#bkN!x$'>!#ak4R!;rF,!%>U=N:Q!%;kN!s41!#XG%=!#98/!%FC+xQ8_!#[9']!%F@A>BQDK!sT+_!sT1!#9X/!%F:49C!%7r/SEQ!%<;'!%<'1N?Q!%9AN!ue2!%9OB!u?$D2QCy!u?+^!#^$+!8Cn%!-s81SF!x&6SQR!#fF&!%3j1NDQ!%1$@!u%2!}d$SE!wh4!%Ij$}!%@cEDX!sK5!wV1DfeQ!%;M&!:M_+!&9R-!/+1$!B3y$SG!%1u/NHQ!%/3@!uG2!%/AB!u&%!/j{0S!,Zl0Dfd!t~+!65U+4!%'b$!#50&f!sI+!;GH'fdfc!#500f!%=;$R!8,q,6fg!%=P'R[Q@:O2Q!%<e'6fi!%=m1hfiO3QJI!sg,7fifjO3QAkQ!%<z-!%=g'l!%=g,!%=d'kflO3Q9~!%=a2!8b,$Ao!8,|6n!%=^+of!#7B%Ao!%=[Qofo!@>@6nfn!@>@'n!%=U&lf0O6fmf1O6fo!#6M~!#6M,!#D`'!0#o5Rc!|i-oQOYQ!%1e2!z:2!y7$SG!|[4!%H|$d!%:k>v!#4{B!,:#'O^QK{O3!,>i&SIQO]Q!%/]2!tg3!%/k7!to3W!{s%J!%8>19]!&\]5l!%8>,O`!#BM7!+0m&SJ!vy5O[QOqQR!+IK1!t9%SI!v_0!-p6+|QI}O3!+'x:!sK%::Q:;O3!++'2!#jc2mQ!,1@C!sO'!$FgB!u93!,1w2!}O+n!}O-!wP-!+$]/!,I=%dQ>eO3!+$h&SK!#kH4!9j6$!#h:2!#h/@!'zz0!&6N$10!+`>5!sU&!'yV/xO!'yV&GO2O2Q!=h\$>Q1xfu!6B8$!+GO,!=iL$!$v/&F!,8A%!s;$O!=K6&!sI%!,8;$q!'4#+!s2'7!s2-9!s2-;!sp,8fq!$}j~!$}j+!#_G:!#jIE!yg-:BO3fmQ!&Bt-nf0O3SS!1H&$!s8$p!s8%M!x[01!x[d:j!x[P}!x[+U!x[$1nfzfvQ;!0jF$!xd%z!6;]$!xd%!=]J'ETQ;qO3Q;rQ;sQ;tQ;uQ;vQ!=\A&!wt~!wts!&+M%!;KO'!,<w%SN!#Y`-f!&DJA{!,<w$SO!x>'!#o_5!#oT@!+#V0!&6R$!x6J!#S5$!x9%4QEd!x9&p+01@f{Q?RO!+u@/@!#Sd$!;%}'!;%q'EcQ?VO3Q?WQ?XQ?YQ?ZQ?[Q!;$Z-!xB~!xBO!0]4$!'~A?B!,=$$S!4<6>!,=$O!,/|N<p!'w]+:!%,L&P>O2Q!,,Nt!vYT!0_92!,<1%SQ!#b93!'|b2A!,<4$SR!vr-!#r@E!,<41G!vgN;p!&;1$Q!'{F${!{A-E!t`%Ex!{D1!s=$HQE!8Cy/!sQ$!#:I-!53n,A!#:L-!sO,!'GS'AO!'GS/AO!'GS/AO!'GS/A!#:[+!t&,8!s1%!|O~!|O=BH!,=<BG!,=<c!,/pOAp!'vl+?!%0E&PJO2Q!,,B\!v3SKn!{i%!$lZ'!,<?IF!,<?X!&?T$!v>J@p!&@7$Q!'z+$M!{X-J!tR%FJ!{X1!s=$MQFK!{X3F!{X-FL!{X,F!{X3F!{X1F!{X1F!{X1F!{X1F!{X1F!{X,!@}b~!&Bv%!%;'EL!,;vXJ!,;vS!'v#%D!%3B&PVO2Q!,-eD!umSI!#pR%!$J>'!,:yIK!,:yMRF!usNEp!-0l%!,:v$`!zo-O!tG%F]!zo1!s=$RQF^!zo3K!zo/_!zo,K!zo3K!zo1K!zo1K!zo1K!zo1K!zo1K!zo,K!zoiQI!%<jBQ!,:XM!,4EOKp!'yW+I!'yW&PYO2Q!,3?D!uE;!,3W4!,9[HP!,9[B!,3d=!uP5Jp!'VD+H!%6U&PaO2Q!,''5!uP2KA!,8XPP]!tgN!{3$!'Ri%M!'Ri&!{e%!'Ri$QG!@'3$SSQ!,&-5!ty2!%7@3!,7d3g!,7d?T!z}1!u:8Pl!,7aBZ!,7a9QY!s{<!'QN3!,7aIY!'w=4!9Ys,!'PF:Y!'PFBp!%6y&\n0!&Oq=!'x'$!&O_/!'w5%3QQZ!&OP+]!'LB5!'v\6!'LBBQ[!&O;7^!s'$!&O;-^!&O;,!'I,VSS!#}6$!$$4'!,7[3]Q!>Ld2!vR+!?9/$!$%y1L_f0!0uI4_!u0'!v2%!,89~!,89-g!,89C[O!']3&!,5P$PeO2QP!%Wp4!%@;$S!'8L$!%Be,!'\:0!'`j%N!'`j&!~>%!'`j$QGVO!,73D!'Yn%P!'Yn&!sh%!'Yn$QGjO!'xq;Q!9:R-SU!u75!|1$!%=|+p!%<:$!z+$4!'[d&S!1+B-!'[d=!'^r%O!'^r&!tt%!'^r$QG|!#4v$!>CB2Q!+/0-LB!}g7SUQNo!}g%9!'[/]_!'[/~!'[/4!'Ye&!#@1-[!#@1,LJ!#@1+[!#@12[!#@10[!#@10[!#@10[!#@10[!#@10[!#@1+[O2SSXO3QSX!xu01SSYQS!3&Y6!%F^/Q7!wq/!&^1,QQ!,Ev$!xF&!%F<&!'\d+SX!#4;$Z!%F^1!'\%+!vG2\!vG/!#KC,\!vG3\!vG1\!vG1\!vG1\!vG1\!vG1\!vG,\!'\x'y!|',^!'zR8!?G/,!,4<LZ!'zRI^!vG&!'\d/!'[X1N}O3QO1!'[X3!sf$!']h=]!t&&!'`+/!wK/]!wK/!5ns,]!wK3]!wK1]!wK1]!wK1]!wK1!?Lu$SZ!wN,!s8&[O8SS\!s7%2SS]!'_/&!%IS$]!u01S!s6$Z!%IS%]Q!s_&!'yH%S[O!'{h,S\O1QS[O3SS^eQS^!'yn&SZ!sL,9!sL&ZO3SS_eQS_!%Ic&]!'^U1[!#<N0[f!'^URS!16'2LB!#<-4!#5V%!$>~%!15}8!'^sN!']&T!%J%6T!,3j$!%Km-!#ET-!,3j~!,3jMO!,3j1G9O3SS!5SE3KA!$C+$a!#@42!4Uo'Sb!~\5!<d9-Sc!,3[~!,3[IJ!,3[1RBO3SSd!ud3Q!-r}$Se!ud3!6HB'Sf!ud5J!ud/g!,3[~!,3[IE!&d1$!1=k:!,3[WS!$BJE!$Ad~!$AdF!%'?'K!#3C/!#~3=!%IxN!'5[~!'5[Q!$g?A!#{t/!#{h$!#{\G!v+O:!:`6~!:`6o:TO3Q!#yqJ!#yd?!$jEKRx!'18~!v>S!#x$<S!55$D!s1$!#w{@Ry!%D?~!udU@O3Q!#vx<!#vh4!$j5KRz!'2;g!u_SBH!&-EBG!'>7`R{!%DWg!uNS!#s93!3nKIF!'>%UR|!'3gO!uYSMT!$jGBL!$jGUR}!%E/O!u'S!#o]3!%KaIK!$jBJR~!#o]%!u6aQI!$j:GQ!$j:JS0!%Ei7!teS!#l33!$j2IP!$j2?S1!#l3%!tkIKA!$j&BV!$j&?S2!%GD7!t=;!%G\4!$iwHU!$iw4S3!#m'%!tH1Gf!%J7-!%Ik$!%IG3!#jS$!s_1!#jL3!$i?&!%Xa-gf1QS8Q!#fH%gQS9!&$y/Si!#G<7!3BwUQ!$hR4Y!$hR$!&&9:!$hR~!$hRMT!$hR$!#Qt:!$hR~!$hRHO!$hR$S`Q!#QK-!#Q<$Sc!'5P~!'5PE!#Ou$@4O3QSdQ!#PV-!#PG$Sg!'55~!'557!#Nw~!#Nwk!|o<!+/<~!+/<~!+/<,!y0$;QS;!#QK$!1;e&!si<!3/|~!3/|1!sR<!<,K5!sR<!>^^5!sR<!Aq75!sR<L!sR4F!sR<F!sR4?!sR<?!sR/i2i3Hn!wY%i!s+$@!s+$!$g/$I!s+$:i2j3of!''i$ji2k2f!+75$ki2l5flag!DpA$li2m4pro!>b~$mi2n3len!s3$ni2o4add!t7%oo").
Qed.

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
  (* the vDSO premise of projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v *)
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
  (* the ARM-SPECIFIC decline premise of projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v;
     LPS carries the guard in the [mmap_modeled_b] and [mmap_noaccess_b] arms only. *)
  (mmap_modeled_b prot flags off = true \/ mmap_noaccess_b prot flags off = true ->
   place_declined_b (m_kernel m) (m_vmmaps m) addr (page_round_up_Z (bv_unsigned len)) = false) ->
  mmap_safe_b addr len prot flags fd off (m_vmmaps m) = true ->
  check_mmap addr len prot flags fd off eff m <> CheckUnmodeled.
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#/r/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g006aS10g007DS11g007bS12Q!s%1g008GO1O1O1S13!s/%O1S14O1S15Q!s%1g00F6S16g0017g02TlS17g005eS18g0149S19g03T`S1:f5f4f2O3g01?TS1;O3Q18Q!sF$l0S1<!sF'Q1;O3O2!sC+UcS1=g03VhS1>f1O1g03W_S1?f1O1f8g03XVS1@g00UgS1AQ14f7O2O1O4g015]S1BO3pB1000g03HYf5O1Q19!s%$!t0&\fS1Cg03M8S1Df0!sF,Dg03MVS1Ef5!u|%FQ1;!sC/P\S1Gf7!sC%HQ1B!sC%g02e;S1If9!t|$SZS1Jf7!s~,:f8f7f5O3S1K!sx-<!s=,L!s=+g03m4S1M!sB,N!s?+n>S1Og03n[S1Pg011JS1QQ!uz%:O2S1RQ1@!s6&9O2S1SO1S1TO2S1UO2S1V!uE/Q1OQ1Ug042@S1WQ1?f!xm%2O1S1X!uR+!uo$438S1Yg02ngS1ZQ1Rg043US1[O2g00UIS1\!s^%]!vO144MS1^Q1\Q1R!sG%_Q1Bg02NUS1`Q1`Q1Cg044jS1ag03dkS1b!tX+S1cf:g00>jS1dQ14Q!u@%eO3S1fg045dS1gg03eeS1h!s\-if:Q1eO3O2S1jQ1ag010MS1kg00B1S1l!{2%O2S1mQ1cQ1iO3!sX&S1nO2Q1fO2n010!s#$20001!s4MQ1B!s7-100!so[S1o!s71O2!|7$g00^KS1pQ18g03I^S1q!w3$q!x@$Ef6!uz%rg03N]S1sf5g020SS1tg03OgS1uO1f4g00AQS1vg00DHS1wO1O4S1x!sp-Gf8!sp%yg006?S1zg02bSS1{Q1qg02cKS1|g02L@S1}f4O1g01A4S1~!|+$2g03Q\S20Q1sf5Q!tK$RfS21O1f4Q1vQ!tA%i201xi211fn10112!uc$1012100!tZ'If:!|W&qQ1Jf8O1Q1xQ2!vw1!sT+:f9f8f6O3S22!s:'=Q1>f4O1Q1?f4O1f;!|3$RO1S23O4S24Q20Q16Q1qf5g00BQS25Q!y=%25Q10Q11Q!#5q'2S2!sP$4!sB$mQ1qf2Q25g00C1S27Q1qf1Q!sf'g00CiO2S28Q1qf!ts&g03YTS29g03Z\S2:f5O2S2;!sv,3g03KnS2<f:!vI+2S2=g03[\S2>i222zsi231pi241l!vZ%2!v%%20123124S2?!uv'C!|s$3]DS2@Q1?f:O1g03^LS2AQ1>f:O1O1fA!#3@+@O2S2BO1S2Cf5O5S2Dg03_AS2Ef>f:Q2CO3S2F!xR$`NS2Gf3g010jS2HQ1mg03aTS2I!|s%f5Q!}q%2CO2S2JO4S2K!uK$mO1S2LO3S2MO2O2Q2<g03b4S2Nf>f5Q2Jg03c:S2Og03d4S2PQ!~x%!t|$S2QQ!t<$Q2KQ!~Z%!s>&RO3S2Sg03f[S2T!s?-Ug03gUS2V!s:-Wg03hPS2X!s:-Yg03iES2Z!s:-[g03j<S2\!s:-]g03k7S2^!s:-_O8f:O2O!{H,2Q2>!~n?Q2>i25;eff_copyins!x;%5!sU%!x;'!sM$6:!sM&iesi272m0!sR%6!sR,7!sR'8!sR$unmap!sx&8!sx69!sL$write!sL&9!sL1i2:3effi2;1rn0112:00016112;129122128126125!#5\2!z8%<!}D,`!s:&!||0Q25Q!|]43!s<$!|X,!|K0Q!|7/2Q2=!u?$<2u!u7&<!{l3a!{l,2DQ2Gf2Q!z0+Q!z'+Q2OQ2PQ2QQ2S!yp,2UO3Q2WQ2YQ2[Q2]Q!xPY!xA;!x,==9eff_zero!uM&=!sc:!wv2!wj7=12<!wj?M!wj,b!s:'OQ1PQ!#?@';O2S2cQ23O2S2dO2S2eg04c2S2ff;Q23f5f4O4S2g!#95,OQ2dQ!#?<$4!#?<'2h!xj$!sK+YQ1ZQ2cQ1[O2Q!#?$%2iQ!#9~/^Q1\Q2c!sB%j!sf-CQ1a!~r&!t0$S2kf;!#3t&!ty$lO3S2mQ1g!#3%%!sM&nf;Q2lO!sI$o!zHo!s=&Gf4!yY'!#5\&C!tf&!#6a'BO2S2pO1S2qO2S2rO4S2sQ!#5f$t!#5d%46_S2ufCQ2rg047gS2vQ1?f<O1!s:$O3f<!zFA!{w01!{w'w!v_+g040^S2xQ14f5fAO3S2y!|0&!u51AQ!#7`$z!tp&{O2O2S2|!tu%95S2}f>!sL$!|V-R!sl'zg04:?S2~Q2U!uu&AO2S30Q1QQ30!s9%Q2JO2O2O3!}$b1!}$X!|sn!v|'aQ1k!uu$kQ2nO3!z2&S31!z0b!#4~&!wD$!#4o$!w?2!w<&Q2RO3S32!s7-!#4}~!#4}<!v{nS33!uu'm!vfbw!vf1!{#-g04;;S34!#=o%!{d%3!zC~!zCv!#GE/!tk4!s4<!#LYQ9Q1qg04<MS35!#9<&!vu'eQ!#8^'!#8E-!#8,-!#7u-!#70;!#6}G3Q2w!vH+2!vH1S36!#7N-!#5S&Q1CQ!#5E$3Q!#5#%37g04=QS38f>f:!#5L%!#>g%!y61>]S39!y6R!tn+<!x84!sL,!yN]!y6F2!#4S2!#4;A2!wFD!#K%,37Q2F!#B4,!#4C032Q2U!#4&~!#4&?8!sV:!vRI!#F`%S3:!#4&B!vJ?!zD:!z2$?dS3;!z2CA5S3<!z2~!z2~!z2%!#4B~!#4B3BAS3=!#4Ba31Q33!#9]D!|;G1`!|>$!#BI$Q1tg04COO1O3O2S3>!#L5$!u@00!w[20!w[:0!{SL!#9O`!{k+?!worDDS3@!wof:Q!til!zgZ!s4M!#`{43A!tR4O3O1!#i=$f0!#i0$Q1CQ1DQ1;!#i#,Q1E!#LF$!#fX0G!#a>$!#fC,I!#^x$Jf6!#he-7f6f4O3!#hb/!s:5M!s:,!s7%!#P-'S!#LA+8O2O1S3BO2S3CO2!#h823C!#Ou%2!#Ou&!#h0-!#Or%1S!#Or-!si1!#gl$S!s`+!#gd%!#Ol+!t#$S3Df9!#N+%!tZ%EO3S3F!#Ol+!sM&Gf9Q3E!#n7$!#Hz&3DQ3GO3!s@,3F!#g0~!#g0I!yA3H!#g0%!y'$!#f{'FQ1sf4Q1tQ1uO1f3!#e;+S3I!sK'HQ1zQ1{!s2$|Q1}f3O1Q1~!yC$2!|^$!sj&21!sj1!#31$!tS$!#eu39!#eu-7O1Q3I!#eu;K!s/'=Q1>!tL%?f3O1f:Q1TO4S3J!#[d+4!#?{Y!#7C,<f9!#dp,3K!#5K'2!tg%!#5K&S3L!tg'!#DG$@Q1?!uO$!#dQ$9O1O1f@!{S,?!{S%Mf5O5S3NQ2Ef=f9Q3MO3S3OO2!#E-%!#SM0!#d:&3MO2S3PO4S3Q!#SX$3R!#]$,=f5Q3P!#Ar%!{A%!tN$S3!#]1&3Q!{2&!s>&TO3S3UQ!#cv$!s:&VQ!#cq$!s5&WQ!#cl$!s5&XQ!#cg$!s5&YQ!#cb$!s5&ZQ!#c]$!s5&[O8f9!#C0~!#C0q!}>3!xG%!xP'!yyE!#[=N!yj-!#bY23\!yj,3N!#YO$!xW=3SQ3U!xN,3VO3Q3WQ3XQ3YQ3ZQ!wL~!wL4!#bL}N!s/'VQ2f!~T$f4f3O4S3]!s@'X!#`s,]Q!#4k+_!s>-j!x/o!s=&!#`F5B!#`F+30O1S3^O2S3_O4S3`!}p&a!x=&ufBQ3_Q!#`2$;O1!s5$O3f;!#`2U3!#e_'C!#Db&f@O3S3c!#`,7@Q!#3S$d!ta&e!#R+$f!#Jc%=!sG$!y}-T!y}'dQ2~Q3VQ2BQ1Q!s+$AQ14Q3P!#_q'!z@_!#_q~!#_qOn!yCa!}~+!vp&N!vp4!vm+!#70$g!s7-!}}~!}}~!}}-S3h!vf'f!vfbb!vf1!zX/!#_T$9O1!{3%3!y~~!y~v!#R8~!#R80Q35!$26&!#6G+!#69h!#B2I3b!vC+2!vC1S3iQ!#_O9!#4g$3Q!#4I&jQ38f=f9!#4i%!#X>'!y#-9!y#R!td+!#_E~!#_EP!#4#A!#FHC!#Ek-3jQ!#E-$!#4/73gQ3V!#3n~!#3n?!#_Eik!#3nB!vJ@!z:93jQ3;!z$B<!z$~!z$~!z$%!#4%~!#4%2=!#4%bnQ3h!#9:D!|+G3>!#HH%!tw/!#^r~!#^r_l!wNq@!wNfkQ!tdl!#^m~!#^m8!tO4O3S3mg00bUS3n!u\$!#^h3r!#\<,y!#^V/:!#^V$8!sR+2!#]S,2`!s2-b!s/'e!s;-h!ss,2i!s>-j!#]<+2oQ31O2Q2m!#\=~!#\=;S3!$D91S3p!s71O!#61$9p-0f0g00c1S3qg00cNS3ri2>1b!{I$>!sV&0i2?1epB012?S3sg00cjS3tQ1;f1O6Q!sa$dFQ3qf0O2S3ui2@2H1pB212@i2A2H0!sb$AQ1pQ3mO1S3vei2B1H!s=$B!#cZ%!vg&!#d%%!#a>%!$N+$;Q!u83!#^P%p!#^S0Df1O1Q1sf6!#^W'5!#^W-!$/2'DQ1G!#X=$!#^`25!#^`$8!#^`,6!#^`'5!#^`>S3!$46'If;!#^c-9O1Q3w!$EZ=:f9f7O3S3y!s:'=Q1>!tZ%?f5O1f<Q1@Q2cO1S3zO4S3{!#W{+6!#?TX!#^v0;!#^v-|!#5O'2!tz%!#5O&S3}!to'!#^v,;!#^v';O1!#Rh$^!#^g$~Q2Ef?f;Q3^O3S40O!#^g:3_O4S41!#R/$42!#Y',?!sD$!#^\/!t4$S4!sm'41!#^\%!s>&4O3S45!#^\%!s:&6!#^\%!s5&7!#^\%!s5&8!#^\%!s5&9!#^\%!s5&:!#^\%!s5&;O8f;!#^\~!#^\~!#^\'<!z2+4<!s:&!yjE!#Y^O|!#An1!y[,4=!y[,3~!#X1$!xb=43Q45!xY,46O3Q47Q48Q49Q4:Q!wW~!wW4!$B5~!wW,>!s:'!$B50<O2S4?Q3zO2S4@O2S4AQ2ff<Q3zf6f5O4S4B!#56,OQ4@!#q9%5O!$B0&4C!#>U,!#q<&4?!$B0/4DQ!#6#/^Q1\Q4!#ix$4E!sf-!#qB,!$^=$4Ff<!#ij&!tt$GO3S4H!#qB+!sM&If<Q4GO3O2S4J!z0o!s=&!#`h5D!$B02CO2S4KO1S4LO2S4MO4S4N!#4-%!#N7&ufDQ4M!#`r%=O1!s5$O3f=!#`rU4P!vU,!#`r&BO3S4Q!#gP%aO2O2S4R!#Kw%?!#b>%!{j+!uI'3`Q2~Q46Q2pQ1Q!s+$!#`T$_!#`T'!|,_!$AG~!$AGW4FQ4IO3!yI&S4S!yGa!#4''!w0&N!w04!w,+!#9@$T!s7-!#4&~!#4&~!#4&'S4U!uu'H!vfbP!vf1!zp/!#`l$!#j3/!#`l~!#`l~!#`l~qQ35!#8D&!vk'AQ!#7k'!#7R-!#7:-!#7&-!#6=;!#D$I4P!vC+2!vC1S4VQ!#`l9!#4a$3!#4a'WQ38f?f;!x\%!#Yj+!y#-9!y#R!td+!#`l~!#`lP!#4#A!#`lD!#Ga,4WQ!#G3$!#4/74TQ46!#3n~!#3n?!#`lh4X!#3nB!#3c?!z:94WQ3;!z$B<!z$~!z$~!z$%!#`l~!#`l4!#4%aSQ4U!#9:D!#`lJ|Q!#`l~!#`lm4Y!wNq@!wNfXQ!tdl!#`l~!#`l&S4Z!tRB!$@[0G!%%R-!#[e5!#`k,;!#`k$!$9Z&9Q3y!#`2+4<!s2->!s/'A!s;-C!ss,4D!s>-E!#`k+4JQ4SO2Q4H!$>&~!$>&I!#^E?!#]o06!#]o$9!#]o,7!#]o'6!#]o>!s}'If<!#]l-:!#_Q$7!#_Q'!sk-S4[!#^,=;f:f8O3S4!$5H'=Q1>!tp%?f6O1f=Q1@Q4?O1S4]O4S4^!#WA+7!#<mX!#^,0<!#^,,4_!~h+2!tz%!~h'S4!$t4&!#^,-<!#^,'<O1!$j{$qf5O5S4aQ2Ef@f<Q2qO3S4bO!#^,:2rO4S4c!#P}%d!#XI,@!sD$!#^,/!t4$S4e!#XR&c!#SS%!s>&fO3S4g!#^,%!s:&h!#^,%!s5&i!#^,%!s5&j!#^,%!s5&k!#^,%!s5&l!#^,%!s5&mO8f<!#^,~!#^,~!#^,,!z2+!#mF$qQ!yjE!#V{N!y[-!#^,3o!y[,4a!#^,%!xb<4eQ4g!xY,4hO3Q4iQ4jQ4kQ4lQ!wW~!wW4!#^,~!wW,p!s:'!#^,0=O2S4qQ4]O2S4rO2S4sQ2ff=Q4]f7f6O4S4t!#5G'Q1OQ4r!#^,%6!#^,+u!#^,6q!#^,0vQ4[!sJ-!#^,$q!sB%w!#^,8!%5K$4xf=!#\E%!tt%yO3S4z!#^,+!sM&{f=Q4y!#^,$|!z0o!s=&!#^,5E!#^,2DO2S4}O1S4~O2S50O4Q2LO3!zB&ufEQ50!#^#%>O1!s5$O3f>!#^#U5!xR+!#^#+CO3S52!$?s%tO2O2S53!#I2%@fC!{d1f!uC'sQ2~Q4hQ4KQ1Q!s+$!$xH$r!#^#+!|#^!#^#~!#^#XxQ4{O3!yC&S54!yAa!#3}'!w0&N!w04!w,+4fO3S55!s7-!#3|~!#3|~!#3|'S56!#86&z!vfa!{6+!zp6!#^#$!%&@/!#^#~!#^#~!#^#~qQ35!#8>&!w\'sQ!#7e'!#7L-!#74-!#6|-!#67;!#CzI5!w3,2!vC1S57Q!#^#95!#CF&!#4a%8Q38f@f<!x\%!#V}+!y#-9!y#R!td+!#^#~!#^#P!#4#A!#H8C!#G[-58Q!#G,$!#4/755Q4h!#3n~!#3n?!#^#h59!#3nB!#3c?!z:958Q3;!z$B<!z$~!z$~!z$%!#^#~!#^#4!#4%`54Q56!#9:D!#^#I!#JG$!tw/!#^#~!#^#^5:!wNq@!wNf9Q!tdl!$?m~!$?m8!#]n3!%Vi+!#]n/f0!#YU'!#\l$\!#\x,n!s2-p!s/'s!s;-u!#]Y,v!s>-w!#]Y,|Q54O2Q4z!#]Y~!#]Y;!#]K6f!#\G,;!#\G$8!#\G'7!#\G,5;!#\G=<f;f9O3S5!$4B&!#\G$7!#\G$7O1f>Q1@Q4qO1S5=O4S5>!#U[+8!#;5X!#\G0=!#\G,5?!}0+2!tz%!}0'S5@!to'!#\G,=!#\G'=O1!$,D$Lf5O5S5AQ2EfAf=Q4LO3S5B!#\G;4MO4S5C!#\G$5D!#Vc,A!sD$!#\G/!t4$S5E!sm&5C!#Qm%!s>&FO3S5G!#\G%!s:&H!#\G%!s5&I!#\G%!s5&J!#\G%!s5&K!#\G%!s5&L!#\G%!s5&MO8f=!#\G~!#\G~!#\G,!z2&!s7&!ygE!#U:N!yX-!#\D25!$p$'CQ5A!#Sa$!x_=5EQ5G!xV,5HO3Q5IQ5JQ5KQ5LQ!wT~!wT4!#\D~!wT2!#\A1>O2S5OQ5=O2S5PO2S5QQ2ff>Q5=f8f7O4S5R!s`'DQ1OQ5P!#\A%7!#\A'5S!#\A55O!#\A/5TQ5;!sJ-^Q1\Q5O!sB%U!#\A8!%rB$5Vf>!#ZY%!tt%WO3S5X!#\A+!sM&Yf>Q5WO3O2S5Z!z,o!s=&!#\A5F!#\A2EO2S5[O1S5\O2S5]!#\A2FQ5]!#\A%?O1!s5$O3f?!#\AV^!vO,!#\A&DO3S5_!#d|%O!#N^$`!#GL%A!$<f%!{a+F!#e#&NQ2~Q5HQ4}Q1Q!s+$AQ14Q4M!#\A'!{|_!#\A~!#\AW5VQ5YO3!yC&S5a!yAa!#3z'!w0&N!w04!w,+!#94$b!s7-!#3y~!#3y~!#3y'S5c!uu'X!vfb^!vf1!zp/!#\A$!$D[/!#\A~!#\A~!#\A~qQ35!#<i2QQ!#7e'!#7L-!#74-!#6|-!#67;!#\AJ^!vC+2!vC1S5dQ!#\A:_!#C@$!#4a&eQ38fAf=!x\%!#U?+!y#-9!y#R!td+!#\A~!#\AQa!#H2`!#GU-5eQ!#G#$!#4/75bQ5H!#3n~!#3n?!#\Aif!#3nB!vJ@!z:95eQ3;!z$B<!z$~!z$~!z$%!#\A~!#\A4!#4%aaQ5c!#9:D!#\AI!#JD$!tw/!#\A~!#\A_g!wNq@!wNffQ!tdl!#\A~!#\A&!%TX9!$:Q%!&6o$RIS5!%6D$!uk%!#Y`00Q!#Y:6!s}'012>g04dGS5i!$7B8!#]3%f0O6!$q6%3yQ19g00;9S5jQ19f0O2S5k!tj&4\f0!wh&!tz%:f=f<f:O3!s>%7!s>%f!u5%S5l!sN'<f>f=f!s:$m!sB&n!&BV&!#Zx%:!#Zx$!%c%%CO4Q!&B++!#_9/!%Uv-<f?f>f<O3S5o!s=-M!s='!s7'!#PK&30!&2m$5p!%Ve45p!#P0%:O!%Ve<30!%VeA30!%Ve62Q!%eN%S5qQ1gQ2R!s6&!%VB-2QQ2RO3!s@,5q!#`c~!#`c,!#`U7!#T$'=!$r-%Q!$Me+^O4S5r!#Xn+<!#>KX!#_W0A!#_W-s!#4F'2!tt%!#4F&S5!$2J'!#_W,A!#_W'AO1O1fH!#R;+GO2S5uO1S5v!#_i$wQ2EfEfAQ5vO3S5xO!%Sz@5vO2S5yO4S5!&$T%5{!#Z;,Ef5Q5y!#_t/!tQ$S5|!#ZD&z!#UH%!s>&}O3S5~!#_t%!s:%60!#_t%!s5&1!#_t%!s5&2!#_t%!s5&3!#_t%!s5&4!#_t%!s5&5O8fA!#A[~!#A[SS66!#A^A67!zO3!xP%<f@f?f=O3S6!~`%qQ!z5E!#XvOs!#A01!y~,69!y~,5w!#_}%!xh<5|Q5~!x_,60O3Q61Q62Q63Q64Q!w]~!w]4!#_}~!wW'!s7'!#6X&2pQ3^O2S6:O2S6;Q2f!$~;$<f;O4S6!#l4'DQ1OQ6:!#6i%;!#_s'6=!#_s52p!#_s/6>Q1sf<!#:h'!%$8+4S6?!sc-!&7`$p!s[%@!#`4243!$[X%S6AQ1gQ44!s6&O2S6B!yqo!s=&!#_i5J!#_i2I!t{%CO2S6D!#_f2JQ6D!#_f%CO1!s5$O3fC!#_fU6E!v%,!#_f&HO3S6FQ!%Uv6HQ5yO4S6G!#5O$6HO2O2S6I!#K7%E!sG$!{h-}!sg&6GQ2~Q6!&6`%fHO2S6JQ1QQ6J!#`6%5y!#`6'!|5_!$=Q~!$=QX3Q44O!yx,K!yfa!#43'!w:&N!w:4!w7+5}O3S6L!s7,!#42~!#42~!#42+S6M!uu'A!vfbE!vf1!zz/!#`6$AO1!{U%3!z>~!z>v!#`6~!#`64!#8L06;Q!#8$'!#7g-6>Q!#76'!#6~-!#6\;!#DSI6E!vC+2!vC1S6NQ!#`69!#51$3Q!#4k&OQ38fEfA!#53%!#Y4'!y#-9!y#R!td+!#`6~!#`6P!#4#A!#`6D!#H4,6OQ!#GL$!#4/76LQ60!#3n~!#3n?!#`6h6P!#3nB!#3c?!z:96OQ3;!z$B<!z$~!z$~!z$%!#`6~!#`64!#4%aKQ6M!#9:D!#`6JsQ!#`6~!#`6m6Q!wNq@!wNfPQ!tdl!#`6x!#`$/i2C5HdeclpB112Ci2D4Emod!s4$Df1!#]2%5<!#Y;%!#^B%Q1;!#^#$6R!#^C+!#^k%!s?&S!#^@19!#YY$!%b-%MO4S6TQ1BO3S6U!#^F%!#aB%BQ19Q6R!$<#420Q!#SQ3!uB/!#aK$!sa$6!sd-!{q$0Q!#TUB!sq&f;!&n^%26O1S6!%'#%O1S6WQ6W!|I%O!|F&O1S6X!|}'!t>'!}4+0Q!#CH62!}%,!z5'29Q2:f6O2S6Y!sZ,4Q2<fG!#[|,6Z!|4+!#>^$!}<,1!#7<&!#[y'G!#[y'GO1O1fN!#NK+MO2S6[O1S6\f6O5Q2EfKfGQ6\O3S6]!#[v$!#O936!#O9%6\O2S6^O4S6_!#O,%O2S6!$&F&Kf6Q6^!#[v/!tN$S6a!#I1&_!#[v%!s>&bO3!#[s%!s7&c!#[s%!s5&d!#[s%!s5&e!#[s%!s5&f!#[s%!s5&g!#[s%!s5&hO8fG!#=@OS6i!#9U:S6j!#9X:S6kQ!#=IQ!z+'!#7I'!yU-!xn%0Q!s|?!sd%!#7q'!z;/7!sd&!t}<!sd'!#8L'!sd/!#8[%!u~=!sd'0Q2!#gF'!#l#2!u;+5Q2<fH!{'/l!{'NH!{'+H!{'$O!{',NO2S6!}M$nf7!{'%LfHQ6n!#VW$Gf5!{$37!{$'nO2S6oO4S6p!{$+!z}&Lf7Q6o!z}0!tH$S6q!z}'p!z}&!s>&r!z}+!s7$!zz&!s2&X!s2-Z!s2-\!s2-^!s2+O8fH!zk1S6s!znB!wS-!y]=!w9=!zC+!s[%6Z!%gZ$6tQ3n!s7$l!wY$qp-0f0Q3rQ3qQ3qi2E1ci2F1mi2G3evsn0112E00032012F12G0!#75&?S6uQ3tQ20f0O6!sf$upB212A!%cZ&pQ6tO1e!v{$W!u4'>!tW&v!tW&2>!tW0q!tZ%!tF?!tCDvO1eS6w!s8$=!s+$3f1f0O2S6x!vL%4!vL&!#\M%Q6`!{V<!yT$Mf8!#^72OO2S6y!x:%z!yn0I!yV%{!ze38Q6zO4!y{&!sK&|!y{+I!y{-I!y{-I!y{-I!y{-I!y{-I!y{&I!y{3}!y{4!ym,!y/&s!wV&~!y/'}Q!xFF~O1eQ6w!wm$>01!t&%!sL$>!s:0!%iy$>Q28Q6XQ!wZ&5!wZ07!#a%%4!sY%!wZ+2!$]@$7O1!s^'!#x;$7!s^'1!s^1!y>%4!z+&!sY&8!t912!t9:6Q6V!sY'9!sY13!sY8!u>-6!t7-!z+%9i2H7eff_ret!s7$Hf5f4f3f2!s{$6i2I1!|h%I01!#@A$H!#F~1i2J2_!%m3$J!#Ah06Q1qf;Q2!#tfd@!#<&0!#7`I@!#7`'@O1O1fG!{y,FO2S74O1S75f5!#7`$Df@Q75!#7`&!#tZ;75O2S76O4S77!#7`2Df5Q76!|p0!tH$S78!su&77!|c&!s>&9!|c+@!|c-@!|c-@!|c-@!|c-@!|c-@!|c&@!#Ug~!#Ugq!#G[/eQ6Tf0g03B9Q6RQ5nQ5j!x?$;O2S7:O3O1!$%v%C!s+$D!#IL%5<Q1B!#J1/B!#Ip$7;Q6SO2Q!#IM+m!sV$!$&E&5o!$&E1<fAf@f>!$&E+7;Q5l!#J]1>!#J]$!%':$4~!$%wHMfCfBf@O3S7<!s:'!#r1&5[Q4~O2S7=!$%c47=!#qx%>O!$%c<5[!$%cA5[O!&YJ;!t#$S7>!%,W%S7?!$RY+!sB&@!sB&!$%{-7>Q7@O3!s@,7?!$%{{!$%mE?!w[%!$RT%\O!'3I,@!#4&7!#shN2<fE!#:D,7A!{S+!#zj27!%l='!#4,&E!#4,'EO1O1fL!#4,+KO2S7CO1S7D!#4,$!#rw5!#3w'DO2S7EO4S7F!#3w2If5Q7E!#3w/!t:$S7!$\n&7F!x?&!s>&HO3!s@,!#4$$!s@&IO3!#4,%!s7&J!#40%!s5&K!#43%!s5&L!#46%!s5&M!#49%!s5&NO8fE!#om~!#omSS7O!#opA7P!z:3!x>%MfDfCfA!#}#474Q5\O2S7QO2S7RQ2f!z@$f@f?O4S7S!sV'!~,%Q!~,&?!~,'S7T!#}#574!#}#/7UQ1sf@!#}#'?!vo+4S7V!sc-!~L$74!s[%W!#}#2!y2%!tI$S7X!$[e%S7Y!~O,!sB&Z!sB&O2S7[!|Ul7A!s='!#U+5NQ6^O4S7\!#{H$7]!{E&u!s@$!#}'%GO1!sO%3fG!#}'U7!$]k5!t;$_!}28LQ!}#%!&U^%7!%dj$7b!#h+%I!sG$!},&7GQ7H!|b'`Q2~Q7I!~E&LO2S7c!yA$c!#}'%7E!#}''7JQ7KQ7LQ7MQ!|?S!#uk~!#ukGS7d!vp'!#8f'XQ7ZO3!ys+e!yUa!#6O'!w=&N!w=4!w:+7HO3S7f!s7-I!v~b!#}-~!#}-H7!&uz&7Y!vfb^!vf1!z}/!#}-$EO1!{X%3!zA~!zAwh!#}1~!#}15!#8V07RQ!#82'!#7q-7UQ!#7@'!#70-!#6N;!#LvI7!$^A<7!&TK;!#57$3Q!#4q&jQ38fIfE!#59%!#6i%!y&09!y&R!td+!#}1~!#}1P!#4&A!#Q4N!#Cy,!#Q$;7jQ2EfIfEQ7D!$8b'!#4^47fQ7I!#4E~!#4E?!#}]h7k!#4EB!#4:?!zf97jQ3;!zTB<!zT~!zT~!zT%!#}]~!#}]4!#4UaeQ7g!#9iD!|XG3>!|M&!tw/!#}]~!#}]^7!&Tws!wNekQ7!&Tw~!&TwV!#{31!#}F$K4Enoa!s4$K!#}F'68!#}F'7;Q6R!#YC1=!#Tf$!$ix%LO4S7m!#|z$7n!#|zL!#Ns3!#|zL!#OwB!#hN&?Q15Q6VQ!#|j0!#|bH!#5h,!#|b5!#|X-3Q2<fK!#Vj-o!#4q1!|7,1!#67&!#Vg$K!#Vg'KO1O1f!'x6,Q!#Ov$p!#|R$!#c]5!#|A&7pO2S7qO4S7r!#|A+7s!#:i%Of6Q7q!#Vg/!t:$S7t!#HD&r!#PW%!s>$!#Vd+r!#Vd%!s=+V!s4+!#V^%!s2&Z!s2-\!s2-^!sd,8fK!#|7P7u!#8/:S7v!#82:S7w!#3aR!#|7F!s|?!sd%!#IA'!#|75!t}=!#|7F!u~=!#|7O4Q2<fL!zb/x!zbKL!zb+L!zb$!'>Z,!'~:$7y!#|1$!#Uw5!#{{&7yO2S7zO4S7{!#^H2Pf7Q7!#u30!t7$!zE'{!z\&L!z\1{!z\&L!z\0L!z\-L!z\-L!z\-L!z\-!sd%8fL!#u'17|Q!#|$d!w&>!yN+!s[%7o!#uw$7}!#uw%7x!#uwE7}O1eQ!#sv+!t1%!#sv&7s!y+<!w>$Q!#ye4SO2!ut%~!wU0M!wU-!#y_,7~O4S80!we&M!we080!we&M!we0M!we-M!we-M!we-M!we-!sd%8fM!we281Q!#yjB7|!vq%82!vq&81!vqF82!#yjQ!#yO:!#y/:!#~[+!sV2!#xQV!#xF6!#xA@!#x;;?Q2!#k7dD!#8-0!#3dFD!#3d'DO1O1fK!zL,JO2S83O1S84!#k1C84O2S85O4S86!#3g2Hf5Q85!{80D!{8-86!{$&D!{$16!{$&D!{$0D!{$-D!{$-D!{$-D!{$-!sd%8fD!#]X~!#]Xq!#x/17mf0g03H?!#D;$Q!#w|5K!#Dg,B!#Dg'7;O2Q!#DA'1q!s%'!z8&f2!t7&S87Q!s%%!#kg'83Q6C!x2$!#4r%!#wI,0!#vn2!#e|$7DO2!#ko%!#o1$88!#vy97!'z9089!#v|57!'z9$8:!#w#27G!#Q~%S8;Q1gQ7H!s6&!#vg/G!#c`$8<!sC,8;!#vj^!%Zi72ffMQ1@Q7cO1S8=fGfFO!|p+!v9'6[Q8=!v9+FO!#z1&!#o#46!#z1/S8>Q1sfG!#o#'F!#o#+!s`-!vL$6[!sX%?!#n|8!tC$S8@fM!}e'=O2S8AO3S8B!#o/+!sM&CfMQ8AO3O2S8Df!$tI&!vz+8@Q8CO3S8E!sN&S8Ff7!sL&8Bf6!%';3!s4>!#NT^O!%,6-6Rg04e^fLQ7DfFfEO!#7a$J!za-CQ84!wN+D!wN+1!{G7!zr'8>!zZ,8?!zJ,8DQ8FO2Q8B!ykO!y];!xx5m!$$'0sfH!xu+G!xu>m!xu%G!xu36a!#ra%S8HQ1gQ6b!s6&O2S8If9!xR36aQ6bO3!s[+J!xu+8Hf7!xOz!xA37;!#CY&!#?C$S8KQ!'$U%BQ3sQ!&|H-!#?1&@S8L!xg$AQ1pQ8KO!&|~%BS8MQ89!x[9!xO+G!xO-IQ8JO2Q8!&F=A!%fc:sfI!wx+H!wx>y!wx%N!wx4qfOQ6oO3S8O!wx$r!s6&O2S8Pf:!wx4qQ6rO3S8Q!s^+R!xF+8Of8!w{l!}05Q5i!z^9!}9&8?!w>9!w2+PQ8RO2Q8O!w23!|?D!vJ%{fPQ6zO3S8S!vJ$|!s6&O2f;!vG4{Q6|O3S8T!s[+U!vm+8Sf9!vG^!v938MQ8I!ur1`Q1`f0Q8UO2Q8SO2!uX9f<!u,3!#7o$J!#7H$V!#7W%!s5$O3fQ!#Jg2P!#Jg%8WO3!uy/8VfQQ8WO3S8Xf:!u`4S8Y!uc?!uU3!uI-Q1;!x2,!uJ$f8!xl'R!ux5Q1Bf0O2Q8X!uxG7tfRQ7q!+1d$!wc@!tp@BQ1;!w</!tp+!sL%8S!tX%!%?9>f!%?8Af7Q8X!%>p,!tN3B!xd98Y!#Cy0!#LX,0!#LX&!#Ll6!sNB!s:T!t~&6Cg00O8S8Z!yn%f0O2S8[Q15!x8'!$1>'cf!y}$\O!$<338\Q!#D/2!#Co-!#C_8f0O3S8]!#C^&f0!#C]&8<!s4+8]!#CN\i2L1n!ub$Li2M2nZ!s2$M!wU34Q8Z!z='!ua-!u}$^O2Q2ffLf0!#?M$!sN'!uk%^!uk'!#4Q'89Q1sfF!#5u'E!#8[38:Q20Q!v~,!#5,&8@fM!v/%_Q1gQ8C!s5%O2!#Br-8E!s<%!#B`+_!#B`Q!v,%!vp[!v_&!z}/S8`ei2N2HZ!{l$Ni2O2HY!s2$Oi2P2HX!s2$Pi2Q1!sI%Qi2R1!sH%Ri2S1!sG%S!uY$!s%$!#Kg'8`!#j]'!s+/12Q!s+$R!s+$SQ!$Cv+!#9h0!z|15u!$Jr$8aO2S8b!{$4a!#DZ%@!#DZ&S8c!$D86u!#I,0d!$D;6u!sB%e!{\48fGQ76O3S8f!{]$9!s6&O2S8g!#8N+78Q79O3!sS+hO2Q8!+^On!#@W:!{l16J!%Cy$8iO2S8jQ2ffHQ5vfBfAO4S8!'Pz'!v_%i!v_&A!v_,l!#Fl6J!v_1mQ1sfB!|@+!%Fy+4S8n!sc-!#Ax$J!s[%o!#>T25|!$yn%S8pQ1gQ5}!s6&O2S8!#Ym&B!#Ymc6!#30&!#eV6P!$Zl$!%:N/PQ6z!$<I%IO1!#?k%fIO!$<IT8r!ug,!$<I&NO3S8s!#ZJ$7]O2O2S8t!#~R%K!$=m%OQ2P!#IY$!#fK&\Q2~Q6cQ6m!xS$m!$;y%6^!%9~+dQ6eQ6fQ6gQ!$jwR!$4^~!$4^%S8u!#YJA!vH&!%s9'|Q5}O3!y9+v!y#o!#_b@!wV&N!wV4!wS+6bO3S8w!s7-c!wIb!#]j~!#]j%S8x!wIAS8!'HE&8p!w4a!{_+!{A6!$<G$!$F3/!zg~!zgVz!#a3C!tn?!s4<!#8LQ!v]$35fFfEfC!$&H'8jQ!#7j'!#7Q-8mQ!#6x'!#6h-!#6F;!$81I8r!vF+2!vF3{!|c/!#5>'1CQ!#55$3!#55'|Q38fKfG!$L=%!$4q'!y&-9!y&R!}x2!#f6-!sL,!$<G~!$<G4!#4PA!$<GN!%#0F8|Q6!$Ou&!#4X48wQ6c!#4?~!#4??!$<>h8}!#4<B!#41?!z]98|Q3;!zKB<!zK~!zK~!zK%!$<>~!$<>4!#4LavQ8y!#9`D!|OG3>!|D&!tw/!$<>~!$<>^8~!wNq@!wNf}Q!tdl!$<>\!#[e1f1Q7dQ7gQ7!'pM%Q!#P|1!#[_%=Q8ZQ!#XN76yf1O2S90!#XN490!#Lk%!%+X$9!$m^:6y!#Lk/9!so-8N!#P<26qfOf0O3S93!#g;&!#Xr,Q!s4+93!#P$\!#Uf$!#Xg76\!#Xg56yf0O2S94!#Xg$Of0f8fH!#Xg194Q9!#uM192!&Qt0!#jD4!#j4$!#Xg46{fP!u|%5!#fm&!#Xg5T!s<%!#Xg'95!#Xg~!#XgF!#WaFS9!$Af31Q!#LKC!t4%i2T6Hfixe!%B^$Tf@!$Av:!{Q;!#gg'WO2S97O1S98!{c<!sP%ZO2S99!{m%:!{m6!%iD&S!{m%;!{m:99!{m1<!#Y;599!sB%=!{}3!#j;$!t0&>fZ!y3%!$vR,!sA&@!sA%O!#~h,9>Q9@O3!s?+9?!|Hx!vw+XO2S9AO1S9B!|Z69!&#:$9C!|Z%Zf0g00@SS9Df!&0Z$:f9f8O6S9EfS!|q3CQ!v|&!|q,<Q1sQ9E!|r+S!|r49=!|r9!vq%T!vV%Ff[!vq%G!vq,!sA&H!sA%O2S9I!#~j49FQ9HO3!se'J!}C,G!}C~!}CnK!#>u'!|?BYO2S9LO1S9M!|?B\O2S9N!|?%O!|?6O!|?&U!w#%P!|?;N!|?1Q!|?7N!sB%R!|?9!t0&Sf\!we%T!xL,!sA&U!sA%O2S9V!xD-SQ9UO3!s]'WO2Q9T!|EnS9X!|H099O1S9Y!|>7N!|>%ZO2S9[Q2ff\f0Q9Df?f8!|@'O6S9\fU!|<3ZQ!vy%S9]!|?-Q!|?$\!|?+U!|?5R!|??V!vV%^f]!v:%_!vq,!sA&`!sA%O2S9a!|?6^Q9`O3!se'b!|?,!#lEfS9c!|B~!|B'd!x',!#HB'1!#H7+6!#H7+4!#H7+!#E2&!%R'$8O2S9e!sZ,5Q2<fN!#M:+S9!&D&&2Gf7!#eL2W!#{U2VO2S9g!s_%hO4S9i!#ei%S9j!#el%WQ9h!#el%PO1!s5$O3fP!#elU9!#i{'!#el&8fUO3!%Js7U!tx3TO!#}O$9lO4S9m!$Uf+9n!#PW%RfUQ9l!$AD/N!yp%o!z#&!s5&p!t;&9mQ2!&/w&!sA&q!t<&UO2S9r!|W$r!#fq%9l!#fq'!$Ag$!sY&s!$Aj%!s5&t!$Am%!s5&u!$Ap%!s5&v!$As%!s5&wO8fN!#_l~!#_lS!{<,12Tf5!#8,;!#=;$!#7s=[O2S9x!#7s$y!#7s5y!#7s%!#;t%z!#7s:x!#7s0{!#7s6x!sB%|!#7s+9IQ9JO2Q9G!#@Cw!#:i$1!#6q1x!#6q$}!#@1$[!#6n$>Q1v!%^1$9~!#@7&O6S:0fT!#6w2}Q!u}&!#6t+{Q1sQ:0!#6t'T!#6t4|!#6t29V!#6<'9W!#5}+T!#?>~!#?>k:!#5f+!z7:Y!z7B]O2S:2!z7$:3!z75:3!z7&!#9l$:4!z7::2!z70:5!z76:2!sB%6!z7-aQ9bO2Q9_!#>5n:7!#>50xO1S:8!zB6:2!zB$:9O2S::Q2ff]!zE%@Q9~!#>8&O6S:;fV!z=2:9Q!v'%S:<!z@,:5!z@$;!z@+V!z@4:6!#>6>W!w,%=f^f0O3S:>!#>6+!sA&?!sA%O2S:@!#>64:=Q:?O3!se'A!{7+:>!#>6f:B!{:~!{:'C!#>6/!#=O$1!#>'+5!#>'+!vr'!#>'$!x4$D!#>_/<fO!#>',:!&,v&2Gf8!#<12X!#<1%98O2S:FO4S:G!#=t&:H!#=t%XQ:F!#=t%QO1!s5$O3fQ!#=tU:!+I0'!#=t&9fV!#=t$6!ti3V!#=t+9r!u@%JO4S:K!#=m+:L!#=m%SfVQ:J!#=m/O!yO%M!y^&!s5&N!t4&:K!#=m+!sA&OQ9gQ1Q!s+$AQ14Q:J!#=c1!sO&P!#=c%!s5&Q!#=c%!s5&R!#=c%!s5&S!#=c%!s5&TO8fO!#=c~!#=c=!#=KB!#JV-!#JN-!#J90Q9~Q2L!#J;':U!#J;,!#J'4:U!#J'7!#Gp/!#cT>1!|`^V!|L+Q!#8t7:!#Z;B^O2S:W!#8t$X!#8t5X!#8t%!#4R%Y!#8t:W!#8t0Z!#8t6W!sB%[!#8t+:@Q:AO2Q:>!#8to\!#8t0NO1S:]!#8t6W!#8t$!u{$_Q2ff^!xp%A!xp&>f8f<O6S:`fW!#8u2^Q!v+%S:a!#8u,Z!y$$`!y$+W!#8u4[!#8u>X!w-%bf_!#86$c!#8u+!sA&d!sA%O2S:e!#8u5bQ:dO3!se'f!#8u+c!#8ugg!{;~!{;'h!#P,0!#q$2!vU'!#8j$:O2S:!%4%,7Q2<fP!#8j-j!sV'Gf9!#7#2Y!#8j&BO2S:kO4S:l!#8j'm!#8j%YQ:k!#8j%RO1!s5$O3fR!#8jV!$9S'!#8j&:fWO3Q9jO2S:o!#88%T!#Pz%!#88,P!xj%!%rz&!s5&!%s:&9i!#88+!sA&rQ97Q1Q!s+$!#Nu$h!#881!sO&!#Nu&!s5&!#Nu&!s5&!#Nu&!s5&!#Nu&!s5&wO8fP!#88~!#7x14!#5>5!#DA-!#D9-!#C|3Q2L!'>S$27O1!#D'$x!#D',!#Cs5x!#Cs7!#A`/!{i{y!{U+Q!#7~8]!#7~A_O2S:z!#7~${!#7~5{!#7~%!#3[%|!#7~:z!#7~0}!#7~6z!sB%~!#7~,eQ:fO2Q:c!#7~n;0!#7~/:2O1S;1!#7~6zf0O2S;2O2S;3Q2ff_!xv%B!xv&?!xv+8O6S;4fX!#8+1;2Q!v2%S;5!y--}Q1sQ;!,<[+X!#8+4~!#8+>Y!w4$;6f`f0O3S;7!#8++!sA&8!sA%O2S;9!#8+4;6Q;8O3!se':!#8+';7!#8+f;;!{A~!{A&;<!#8+08Q!$I|,!#7y$;O2S;=!#7y+8Q2<fQ!#7y,;!+S_&2Gf:!#7y2!$VQ%Q9MO2S;?O4S;@!$GF0ZQ;?!#7v%SO1!s5$O3!#p<$!#7vQ;A!xS,!#7v$;fXO3Q:HO2S;B!#7v%U!#J|%!#7v,Q!x\%!'I_&!s5&D!#I0&G!#7v+!sA&EQ9AQ1Q!s+$!#I0$F!#7v1!sO&F!#7v%!s5&G!#7v%!s5&H!#7v%!s5&I!#7v%!s5&JO8fQ!#7vi!#7^C!#C',!#B{-!#Bf8!}f'!s-$8O1S;KO6S;L!#Bu,!#Be4;L!#Be7!#@R~!#@R&;MQ:i!#6#&!$RP0!%6r,9Q2<fR!{?/N!{?,;!{?3[!{?'YO2S;O!$O\2[Q;O!{<&TO1!s5$O3!#_C$!{<S!+X03<fYO3Q:mO2S;Q!{<&V!#AN%!{<-R!y]%R!{<&!s5&!,5}&:l!{<,!sA&TQ9L!{<$L!{<'k!{<2!sO&U!{<&!s5&V!{<&!s5&W!{<&!s5&X!{<&!s5&YO8fR!%2}1;Z!{?D!xa$!wt-Q1!#x,9:WO1S;[!#=#AaO2S;\f!tK$]!#=#4;]!#=#%Z!u'%^!#=#9;\!#=#/;_!#=#5;!sB&`!#w{8!t0&afa!#9<$b!#9{+!sA&c!sA%O2S;d!#9s,aQ;cO3!s]'eO2Q;b!#=vof!#=v0zO1S;g!#=v5;\!#=v$hO2S;iQ2ffa!#36$D!#36%8!#36'!#3-$jfZ!#=w2hQ!w&%S;k!#3>+;_Q1sQ;j!#3>'Z!#=w3;`!#=w>[!v_%lfb!vC%!-#k,!sA&n!sA%O2S;o!#=w5lQ;nO3!se'p!#=w+m!#=wgq!#5Q~!#5Q%r!#`t8<!$,2,2S;!&qU,!%L#3\!#5@%:8O2S;t!#5@2\Q;t!#5@%UO1!s5$O3!#ZA$!#5@P!#:D0!#H<<!#E;$!~;>`O2S;u!~;%v!~;6v!~;&!#Ck%w!~;;!$ff0;x!~;7!$ff$;y!~;,;9Q;:O2Q;7!}Dpz!x6,!#54$!}<3u!}<%{O2S;|Q2ff`!}<%C!}<%Q2L!}=2}fY!}=3{Q!v+%S;~!}=-x!}=$}!}=+Y!}=5y!}=3;d!|]+;e!|F,b!|Fg<0!|F~!|F%!w0'N!s`$S<1!%Ek%;s!%EkE<1!%,]&TS<2Q!&F$%!#:Q<;\O!{9CdO2S<3!{9$<4!{95<4!{9&]!{9$<5!{9:<3!{90<6!{96<3!sB%7!#:N8!t0&8fdf!v8$9!#6R+!sA&:!sA%O!$<d,<8Q<:O3!s?+<9!$<d~4fbO2S<;O!#QD6<3!|6$<<!#{V$d!|3%G!|3'HQ1mf9f8O3S<=!|?1<>f]!|?2<<Q!w2&!|<+<6Q1sQ<>!|<+]!|<4<7!#:S>^!vd%?fe!w#%@!w#,!sA&A!sA%!$F~0!w/&?Q<AO3!sG%!},+<@!#|Tp!#:Jy<BQ2!&#R%f2f!%IQ+!#:$']!#:$&]O2!#9}+1!#IN9<Q2uf_!sY&;[O2S<C!#:G%XO1f_Q<CO3!#Vj$!#;O'<D!#:J3!#ER+!#<4%!s~$^!s~'!s\$E!s~&WO1f^Q<EO3!#Ly$!#;G+!x9$F!#3L%<D!#3LFF!%R9<!#3c$!s+$!&KS/!#<F$!%QJ1f!yK$GQ;B!vI?}fW!#T9%OQ2P!$GN$!wF&;@!#JI+!$H$$<HQ99Q1Q!s+$A!u~$?!#JI1!sO&!'ua&!s5&!'ua&!s5&!'ua&!s5&!'ua&!s5&MO8fS!#JI1<N!wgD;!&W=%<O!w5'N!w5GO!%VHP!wI%Q!&Q:$!#@9;g!#7~;<;!#7t$P!#7t5!'pm&!#E{$<Q!#7t:;!#7t0R!#7t6;!sB%S!#@/,oQ;pO2Q;m!#7'z;u!#6y8;!#6y$T!#6y$b!#6y$E!#JD%B!#6l'2HQ28!#7'$O6S<Uf[!#6u2TQ!v3&!#6u+RQ1sQ<!#xK+[!#6u4S!#6u>\!w2%Vfc!#6u$W!#6u+!sA&X!sA%!#6u7VQ<XO3!sG%!#6u+W!#6u~!#6uj!&WI&!#3U$!&Y=0<Y!#3X80O1!{f'!&YG+!{k5!#PQ-!#PI-!#P47A!xf$7!xf%f?O6S<Z!#P7,!#P#4<Z!#P#7!#Ml~!#Ml%!vQ1!&\00<[!vQ4F!vQ1!#D>:!#IY:!#ID4<!&~?$>O6S<\!#I<,!#I+4<\!#I+7!#Gh~!#Gh&!vB0!&d`0<]!ymD6Q6V!vB7!#n3,!#n'-!#mn12HQ26!y`&!vH$f=O6S<^!#mp,!#m`4<^!#m`7!#kM/!#5mF!vJc!&ab0<_!vJB!}m-!%hAg!+oK$6Q!$bw7x!$bwG!uL$!$bm=!$Y]'!$PJ`!$P@09f!#iu'!%0V8!$Mi%N!$Mi09o!#}M&mQ9p!#EJ'9mQ9qO3Q9sQ9tQ9uQ9vQ!$LGR0!$LG~!$LG8!$E?'!$=4U!$=&0:E!vmB!$:i%N!$:i0:M!#h-&KQ:N!vm+:KQ:OO3Q:PQ:QQ:RQ:SQ!$9QR0!$9Q|!$6x'!$-lJ!$-b0:j!vJC!$+{$N!$+{0:!$Ta'iQ:q!z9,iQ:rO3Q:sQ:tQ:uQ:vQ!$'cR0!$'cd!$%+'!#xr?!#xh0;>!v#B!#w+%N!#w+0;C!y='GQ;D!yK,GQ;EO3Q;FQ;GQ;HQ;IQ!#ulR0!#ulL!#s+J;N!u[C!#qK$N!#qK0;!-dx&:lQ;S!u[,lQ;TO3Q;UQ;VQ;WQ;XQ!#p37<`!u^D0!#p3/!#fy9;!'`4;!v/18Q!#]R'<B!#:@0!#Q&H!#Q#AN!#Q#3!#P|'9@!v=+;@Q<HO3Q<IQ<JQ<KQ<LQ!#P#8aQ!#P#B<`!#P#%b!#P#&a!#P#Fb!#P#W!#GaD!#DXD!#A^D!#>\~!#>\Tz!#>\~!#>\U!$eq'!$d|5!%C~$NO1!s8$O3!$c8~!$c8e!#=oa!$Q}'!$Q75!v$%OO1!s8$O3!$OU~!$OUM!#=&V!$Bp'!$B\5!u]%!$l[/!$@z~!$@z2!#<=K!$44'!$3x5!u:%!$Wy/!$2>v!#;P?!$,f'!$,R5!tn%!$G}/!#7L1cQ!$'pJ!#c8O!tG%!$8N/!tG2d!#8mDc!#8m%e!#8m&d!#8mFe!#8m~!#8m~!#8mzO6!%|y+!y@%35fEfDfB!%>P+bQ2ffGQ75fAf@O4S<!$x-&8c!#TE+8dQ1sfA!#TD'!'2z+4S<!&k;&8e!sW-!&X\&A!#8~+!%PmN!s1+2Q2<!&/f,2S<!-At&!%`D6OQ6o!$%L2OQ6o!#m'%HO1!%|R%!%;,$!}c=!wr$!$%L3!}j&2!}j1S<!&gp;!%`j&MO3S<j!$'Z7MQ8AO4S<k!&v5$<lO2O2S<mQ38fJfF!sF&!uD&}fJ!s7$Q!%Ry'FO1!&1C%fF!#40AQ!#EC0!u6+!#9;i!%RyWh!y=:!xk+!yHL<h!wf202!#J&01CQ<mQ2EfJfFQ8=!y8+N!vr-2PQ8!#pz&<k!&5D$<n!#q#%!&5{$<o!#pe%!s5&p!#pe%!s5&q!#pe%!s5&r!#pe%!s5&s!#pe%!s5&tO8!w|D!s4-!%T$~!%T$H<u!x#'f!~>V!|6:<mQ3;!{RB<!{R~!{R~!{R%!%T$~!%T$4!#8-3!#7x:!#7_8!}HA!%jmN!}H-!#TL81CQ!#5k$2Q!#5M$!}F:<n!}I,<oO3Q<pQ<qQ<rQ<sQ!|S~!|S4!&IZh!v~D!#5SF3>!v~&!uP/!%W}~!%W}^<v!{Kq@!{Ke<uQ!tdl!~>O!#FW%wQ!&@<-<w!&@<'!#F#82!#DO&!&O[%!sL1f0f2O2!sL$K!#FY,!'I,%!sR46!sR&D!#GA3!#pF&!&2m&1!$$P';!$%,$!-A-2!&#a6!sV+3xQ!,cM2!#LM+!&R>$!#Es&3x!v6&x!v61x!v6+!t`4B!t`RB!t`G!wD7!v&9;Q1!v&O1xQ!/#x?e!&B'%5!#H1'!#4}+!&L>'!ux7!tVNB!tVG!ux?C!vg,!-{y'3v!s_Dg04g!-Mx$6!#L/$Q!/mP$O7!ty1g03Jhf9!sP/f2O8!tn1!{@-F!s+$:i2U3off!s3$Ui2V2fd!s2$Vi2W5flags!s5$Wi2X4pro!'Yi$Xi2Y3len!s3$Yi2Z4addr!s4$Zo").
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "##R<p%1p'2g04hXS10g0017S11g00Q8S12Q!s1$BQS13g00DHS14O1Q10p-0f4g00c1S15Q!s%4g00cNS16g005eS17g0149S18g03HYS19g00>jS1:g007DS1;g007bS1<Q!s%1g008GS1=O1O1O1S1>!s/%O1S1?f0O2O1g015]S1@O3S1AQ16Q16i201ni212fdi224bufsi234pathi243bufi255counti263reqi274codei284addri293leni2:4proti2;5flagsn01120000;20121122101233!s3%412510121!sC&60010127101264012812912:12!se$81293!s<,g00\3S1Bf5f4f3f2f1O5Q10!w1&0Q!w+7!uf$!ul&!tj~:Q1Bf1f7f6f5f4O5g00RgS1Cg04ikS1Df8f6O2Q1CQ17Q13Q14O1f5g00AQS1E!s5$O3!sB%g00B1g006aS1FQ1?O1g00CiO2S1GO1S1Hg04FiS1If7O1Q1EQ!s=%JO3O2O2i2<1HpB112<i2=2Hn!s2$=f6g00O8S1K!tL$3Q1FQ1;Q!yD'S1LO1!vL$Bg02SY!vz$2f:f9f8f7!uE$dFS1M!u7$Df;f9!uC48Q!u>1HQ1If:O1Q!th'f1O2S1NpB012<!s+$=!s+$2!s+$1f1f0O2Q1L!tU'0fGf1O1f8!vt%O5Q!tN+9f7!tN46!tN78!tN-S1O!tQ%P!tQ43f0O1Q1K!s%'!tO%4k?!y|&3f<f;f:f9!tS/=f;!tS4:!tS7<!u{2!tM45!s+$4!u~&2!v$$3!tW/lR!v$3!u:51!u:/!s^&me!x73Q!wG66!wG1!wD&3A!{2%f3!uk/7f5!uk44!uk76!uk>!tq/o8!xS6Of0!vE67!uX+6!sb$50KS1Q!se3KQ11Q12!s+$!to%!t}$BQ1Qf4O1!x@%f0O5Q17g03I^S1Rg051^S1SQ1:Q1?f5O2S1Tf3f4O3g03KnS1U!vg%S1VO3pB1000S1W!ud$RQ!s^+4O2S1Xf2f3O3Q1U!vo%S1YO3!tN&5O1!#4h+S1Z!sp%Q1Z!sp36O2S1[f4f5!sp%3f!{#$\!tK'g052c!sq'f0O5f1n20010!s#$!#5;$000i2>3evs!v\$>i2?3mo'!s3$?i2@3eff!s3$@i2A2mo!s2$A!y$%!ve9WpB112>!s+$?!s+$@!s+$A!s+$6f0f3!z$'f1O6!uK33O2S1]f9f:!uK%8f7O2O3g054=Q1Xf:f;!sc$0O6pB212<i2B2H0!s2$B!zt5!}j2KQ1A!y,%5YS1^!w-+4f>f=f<f;!y3&!s%+!uU47Q18Q19Q1XO1Q!#;u$_!yR'^!yy+4!#9r-7Q1Rg03JhS1`!u\&9O2S1a!s3&8O2S1b!s3&7O2S1cQ1[!s6%g00iNQ1=O!yn$d!s;+UIO2S1e!xk$8Q!xb,S1f!vp'`Q1bQ!sq&TQ1dQ1e!zl$8Q1V!z'&^!wN&6O4!#;u&O5S1g!z1'g!sr-!tl$:O2Q1a!t#'!sy$5f6O8Q1U!~c$2!z:-6l!v,'!zB-9f1n211!zB$1!zB,pB!s+&!yP$0!yP$0!yP$!z,+;!s+$:!s+$9!s+$8!wqB_Q1f!t\%!zQ@;!s+$:!s+$9!s+$8f0!u,+@f?!y2$2f1O:!v,-!vs%XQ1]!u~&?f@!u~%>f=!zp&8G!wF-X!sN&@fA!sy$3f0O<!{%%!z{:!uh6!vf+4!ul'!#5<%9dS1h!#7n4!v8:!zm%hf5f4O2!#5C/!zi$5;7S1i!u/%!yI$4Q!#5%-j!u}'i!uO%f2f3O4Q!#4q'h!{i$2!#4s-k!yh'k!sb-cQ!#4l%4Q!#4c/<?!yI06!#4e8!yC@!y72!uw4j!y$@!xt,4f!#=l'f1O7!u3-XQ1]f;f<O4Q1Uf:f9!xb&=\!v3&<f=!s_$0O7!xT@!xH'!#<G%K!xG2?;S1l!#?H6K!xLBl!#E<%3!xN6@NS1m!zZ+!xQ$5!xQ0n!u`'m!z}+!xT$5!xT,l!#5A%3!xV/o!xV'o!sg-b!xY-5!xY1A\!~~27!~~<!x[=!~r;!v74n!xd@!~`3!te%!#8f%f1O8!uI-!~Y&f=f>O5Q1Uf<f;!xo&C;!vQ,>f?!se$0O8!xr@!~B1!#Cb%!#KO%10;21!#KO%112331!#KO+1121!sC&601111271112641!#KO/!s4&3!s<,!z+%!tV4!w$;0o").
Qed.

(* the two lemmas take the decline as a premise, as those of
   projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v do; a NULL-hint caller discharges it with [place_declined_b_null]. *)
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
