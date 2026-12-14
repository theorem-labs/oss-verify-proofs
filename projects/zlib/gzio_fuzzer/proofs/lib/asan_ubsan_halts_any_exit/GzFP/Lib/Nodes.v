(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Nodes.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 65 of its 1689 lines of code are new or changed and 311 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import PropExec MState Mem Exec ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Export RelSpec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Nodes () := KReplay.lz_vm "#$tjI47Corelib4Init9Datatypes4list00!sF=prod00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3I!t6=Z00I4ELinuxProcessSemantics?!s<25State9ProcInpu!uy55Logic2eq!v;?bool00C!tBPAin_channel_readerK!t-A1C!th78eq_ind_r!uhQ7FdEntry!wv/!y%82K!y%A1C!y%@7Z_to_bv!y+>Z01K!u2Y1!s|@2!uPB1!xX83and!xY>6option!x[S9fd_lookupK!t$C1C56Stdlib6ZArith6BinInt1Z2lt!w3A;bv_unsigned!|RG1!u;K2Fs4path!wnZ2!zx83not!tON9fs!va&!wAQ4m_fs!sYQ:init_model!wuD2!v2Z3!s^Z4!s^Z5!uyQ5m_tidC6!sZI3Sys6Kernel4Fork@PID_MAX_ENVELOPE!#75QSock!s0$00!ueZ7!s^Z8!s^Z9!s^Z:!#3NQm_vm_lazy!#9cQ!s^$materialized!wXStreamEnd!wX\;!t@Q:EventfdCtx!tA\<!s^Z=!tyQ8AnonFil!zl]>!x<Q@m!#>x1!#6EM2F!#5cQ5in_fsK!#AL:!#?|86!#?|$K!#<P;!#9q;5Riscv7Prelude6bv_eqb!#8uN!sX%_eq!#=Z;:comparison!#A5=!sL/2!#ByA2!#?175False!#E$94True!tM4!sB/!vx99!s{$_ind!yJTtid_!#:x+!seQ?m_fs!sd\5m_fds!u#Tfd!tA0:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit4GzFP3Lib5Nodes4minv!~IK>!zV$!sE+=machine_state!#K6R5Model00!uIt7at_nodeK!vJtnode06!x1Q8m!s{$ed!u^t:node_factsC;!vbsPerNode9!t,$_det!#7|P=SyscallEffect01!#NWQMemCopy!#KJ=3nat!z0Teven!s\OMonad7outcom!{FT!uy20!#Iv8iff!yfMpecs<s!s}%_spec!saK3Run9sys_input!#FPZDset_tid_address!tQ&!#Mz'Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#Nj$K!w~Y1!tq??eq_proper_proxy!}\n7RelSpec?!wx/_96!~gtE!w^'known_!un&!t5oITree4resp!#[`9x!#7nu4eff!#VaQ8with_ti!#6kt5strip!#D09x01!t?t>!t?$_mk!#3F$!uGunste!#VEK!#>81>ms_svc_pending!}OZ2!|{v!{r+fresh!{rv!t7'6Ok_inj!#<h{=minv_!{6'!#@Zy!#a582or!~,waregK!#jZC!#a1<6of_natC!#>Q:6length!uI3Peano2le!#LU=3na!#fc>!sE$!#bq>eC4!sB&5Lists4List6concat!#4oP<MAX_RW_COUNT!}SZ6ms_romC9!x/c6Common8PropExec7seg!t$$!v$;3add!sC=mu!#L,n3Mem8bytes_!w'M!vH6mem!{Qt;iovec_!tl$I!y167Forall2!#DC3!z2-snd!sC=fst!#4#s8!#4#%3=iovs_ok_of!vy$!u6&9micromega;Zify!#B$%7rew_iff!sMB9and!#D#$!sOB5mkrel!y[34Znat5Nat2Z6inj_le!sH>9is_nonneg!zJ<>pow_po!sND3pow!sC<:pow!sgC7!#Y7$eI!ul5:ZM!uw,!s\$!x4$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#x[<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op203!spE1K!urA1!t8I5!t8E7!wK<8B!uq&C!yt@CZ!sT$Checker_sound!sXA=!sX0C!z0<4fin!#H9t6iov_ok!#7zY<ms_read_byte!#<kP9TASK_SIZE!#=f6>!#7[%_!#?M$!umt8std_chanC5!#TML7!#Vc%5w_is!#WGQ<!sb&!$'z%!#UlN2Fs9ReadWrite;writev!#Ud$!u2V4fd32!wpQ6in_arg!#T[~spec_66!#WKD;reflexivity!sTE=iff_R!sX&e!vMW7fd32_id!#\>77iff_sym!#;e=7inj_iff!#6{E6!#4sH!#R[n6M!zZ%!$'I&_litK!#4[?!#<'/!#8/D5Psatz!uQF!sO&4!#7H=3Pol!$0OA3!t6K2!u\N!#<#F5!#4Otin_a2_si!t$y1!t$|0_si!$2S@4BvWf!#Q/<modulo!sF<9mod_smallK!#;q;1t!xy8!sD,!xBG3!#7J[8iovcnt32!$#gQiov_import!$7TR=!s]%_iovecs!#8,TmemK!tz\1!#Pwq2wa!#P3t!#Qs&_in!{^u!t'%!t$vF!xF0_!t6+!z|5!#O=-;!#P5%_rev!#5hJ5!sOK7!#GkD!#IHE!#6/t>wa!$?1'_!#hbu9!|5%!#66v!#UZ$total!#HYM!}?,!sb&!#39Qgather!#39&!uJs@!t,0!uMT!{_2accesse!tuu!#|a+!#aqQwith_copyins!#G@uH!#I]%chan_zero!#j{'!#A6'!#MD$7ListDef3map!#7iP!#}7%2!sx;6firstnK!#i':!#q<tB!#q<$!vy0!tL78!#52$fl!#]uDapp!#Hl=8inj_succ!#a3<ap!$I4QCiov_prefix!zuw!y7'C!y7/!y2'!#c+{;minv!$UK8!y#,2I!y#s!#pF$!#S3PMm4Mmap@mmap_noreserve_b!zlt7vm_onl!$FVQ;eff!{C'!#sny2!s~z3!s~z4!s~z5!s~z7!s~z8I!{NJ6Checks3Sys!$EM&<check_result00C7!spT!|G'9!sp%brkK!t]k!#8xt=nstep_brk_iff!t,t?!uz+_shap!$@'z9!wm^:!tq%mmap!#Gqt!v|%mmap!v}x@!u2,!v~~e0:!v~^!{$&mun!w$w@!w$&!t+$!w&xB!u6/!w+~e0;!w+Y8Mprotect>!tx&!s5&!v$u!w2&!t-&!w4xD!u:1!w6%".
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#$~Hp%1p%2p%3p%4p'2g0000S10g000PS11g0010S12g001SS13g0021S14Q!s%1g002VS15O1O1O1S16!s/%O1S17O1S18Q18O2S19O1S1:Q!s6$Q18g003;S1;g003Yg004SS1<g004mS1=g005MS1>f0O1g006MS1?O3g006mS1@Q10Q11!sj%7KS1AO2S1BO1S1Cg008CS1DQ1Bg008cS1E!t=$Ag009CS1FQ17g009iS1GO2S1Hg00:GS1IQ1HO1S1JO4Q!sd$Q!s_'Q!sZ';?S1KQ!u^$2S1LQ1IQ1LO1S1M!sZ:Q1K!v@$!v8%2S1N!sZ$NO1S1OO4g00;]S1PQ1BO1O3O3O3S1QQ!u:$<=S1RQ!v-$<XS1SQ1A!v#$=:S1Tf0Q1HO2g00>2S1U!t>$JO2S1VO3Q!s]$Q!sX&Q!sS%LO2Q!sN&MO2S1W!sN:N!sN,OO2S1X!sN&!wx%!sT02f!uH$Y!sV'If0!uZ%Z!wm$>TS1[g00?0S1\Q17f2O2S1]Q1Kg00?Z!v2&S1^O2S1_pB1000i201cpB1120i211k!s1$1!tO%g00@?S1`!tW53!t%%a!tW%g00@oS1bf1f0O!s?$c!t^$AgS1d!s`'0Q12Q13Q!zh'S1eO1S1fg00B@S1gg00C5S1hg00ChS1if;f:f9f8f7f6O6O1f2!wC$DaS1jQ!sb%kO3O1!u='23off!u4$2i231p!s1$3!uE/Q!u@&d!uC0!u:,ECS1l!u:,m!t+&122!srUF;S1n!sr,o!sr_G3S1p!sr,q!srA!si%8O1S1rg00GkS1sQ1i!vg%f5f4f3O6S1tO1!t/$8f0O2S1u!z3&[Q1GQ!yS%!yo$vO2S1w!s>$vg00H_S1xO2S1yO2S1z!wB'41t!tS$4S1{!yQ+IhS1|!uL3Y!uL+JbS1}!z~'~O3O1i251s!sn$5!uI18Q1=!v==KZS20!v=+21!sq%61w!sk$6i271i!s1$7!s|1=!s|@LRS22!s|,3!s|%82wr!sl$8i292rd!s2$9!s~1!sx1T!sj%!s~+MJO2S24!x2+1!~r':g00NBS25Q1i!wq,f2O6S26O1Q1PQ19O1S27O3S28!s]'0!xZ%29g00O:S2:Q!sT+!s>$;O3S2<!vh/g00P:S2!ur4T!y1$!tx,Q4S2>f!uz%3O2S2?!uz%:2s!x\%:!wr-!vz0g00QlS2@!xk=RgS2A!xk&2B!v'+0!vh1;!sg=S_S2C!sg'D!tg%;1!~^%;!yT2g00TWS2E!x[=UPS2F!x[,G!sv%<2a!sw%<!uY1<!vc%VHS2H!w4$S2IQ1?O3S2JO2!s$Gi2=1lpB012=Q1@g00WGS2Kg00X5S2Lf1O1Q2K!xP'!wf+Q1QQ1HO2Q1VO3S2M!sG9LO2Q1WO3S2N!sG9NO2Q1XO3S2O!y,-!sM2!~\$2PQ1ZO3S2QQ!#8}&!wm/S2R!sg'`!sj8!vk$SQ1cO3S2T!wE'fQ1gf4f2O2Q!#7h-!sz$!#5tJ2SQ1mO3S2UO1S2V!sb5S2W!seBoO3S2XO1S2Y!se7Z!seBqO3S2[O1S2\!se7]!se$!#5c%Q!#5^32PQ1~O3S2^O1S2_!s\$!#5K%S2`!}d/!tI521O3S2aO1S2b!sY$6!s+$!z]&S2c!se'=!se93O3S2dO1S2e!sY$8!s+$!#4s%S2f!se'd!x?50O2Q24O3S2gO1S2h!sZ'iQ1RQ!#4B$!#3r0Q!#3m5Q1Qf3O2Q2!|@$jO1S2!#?\$!#3V5S2l!su&!#3T32PQ2BO3S2mO1S2n!sV$!zW+o!tS';!s\6DO3S2pO1S2q!sV$!#36%S2r!u1,!#3432SQ2GO3S2sO1S2!#5W$!~v0S2uQ!~^9S2v!s;5!~\$;Q1@Q1rQ1j!#7T%w!s4$RQ!~;%!}x%!}]%!|z2!|]1Q2Lf!#AY%!|bBS2x!st$!|+$!{K%!zj&!}v%rf1Q!#>K$z!si-4Q!u97i2>1o!u>$>g00XiS2y!xa$HQ1i!#:^+f1O6S2zO1S2{O2!t3$=Q1>!#5;${O3g00YCS2|!s=&2O1!s0$!uzX7!uzH!uwAQ2w!ux$S2}!u{2S2~!sU$!}V$!|u%!|<%!{f%1<Q1:Q25Q1tO1Q27!#Ie'29Q2:!s<&;!s<%!{=%!ze%!z5%2u!v9%f0Q1?O3!w45!s$7i2?1b!wH$?g00Y_S30!vU<!xg;!uKA!~3/!u'=!x#+?O3S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2Q2y!#3M+VO2Q30Q2NQ3B!s?0W!s?&OQ3A!s?0X!s?&RQ3@!~D'Qg00Z:S3CQ17Q1Hf2O3S3D!{+$y!wS$O2S3E!u[&!sL+3O3S3Ff0O3!ur$!sC15O3!s@%!#5J,=!s1'f1Q1V!s6-!s]'Lf6O3S3GQ1W!sD6N!sD%HQ1XQ1j!sA$n010!s#$20000S3I!s701S3J!s71!#P@+5O1O2O3Q1[!#I^%7O2Q1^O2i2@1H!{P$@i2A2E!{\%Af1!uX34O3S3K!x[$!u\0V!t3,4O!xs$LO3!#8Y&R!sl/!#E&$!sh,8f2f1O3!|{%S3M!s;&1!vg+!s^'!sM$!y}&N!sU%Q3N!sU&3f2!sj'g00Zg!t7+f1n20!v,'1!vP$!~3$012?i2B1a!s1$BS3O!t|&3M!ur$?!s+$BS3Pf0Q1Hf7f2!u#'!s5$O3Q2|!s3%!s+$!vp'0!vp&!s}$1Q2yg00[\g00\BO2S3Q!sP+!#CU%^O2df8f0O6pB212Ai2C2H0!s2$C!sj$@!s+$A!v%'Kg00\hS3R!y};!ym,5O3S3S!ym;!sD$T!ym>U!ym3VQ!xC$3G!tW$!|$2Lf7!{c'!{}2Lf9!{}C!tp9:O3S3W!tp<!{K;9!{K3;!wY+!{F%D2E!#K9$D!{F3Lf8O3S3X!{F5W!t-,8!{F%YO3Q3OQ!y6%Lf;!y6/Lf;!y6,L!#9U&!|U-0O3Q3RO3S3Z!#Sf$!to,A!yP&!sX1Q1L!sY&Q!yZ0L!yZ'!y<%f<f0f7O7!yV$D!y\4D!s|'XQ!yWENf9O3!wD<Q!uw%W!xz7Nf;!xz:Nf=!xzC!t>;!wF+=!wF%[!xQ/?!u}&S3\!xT'E2E!vo%E!xT3Nf<O3S3]!xT5X!t4,<!t4%^!xT/Nf?!xT/Nf?!xT,NQ18Q3Z!yf31!w|'1!#I_$D!xR@N!sT+!sl0!s?-!xk0N!xk0D!xq&@f0f;f7O8!xm$E!xs4!ws+]!xs5!w@%Q!um$2|!s>4!s6+SQ1Ap-0f0g00]HS3_g00]eS3`n10112>0002!x+&i2F1e!tG$FS3ag00^AS3bQ3[f0O6Q!s`$^]S3cQ3\f0O2!t}5n0112?01020101f0f2!sL&!uQ%?!{F/!sR<D!sR4A!sR<A!sR4!#8~$1Q30Q2xQ3?Q!#E^-3F!{$$=!{9:0Q1VQ3V!#6K2d!z%'b!#Yq$!#4a$!#FQ09O1f5!#FQ-12@f0!t60!#<f'b!#en$O2S3e!xC&!sm'8O1f4!sm&S3f!xG0V!xB6!s-+3`Q3_!s%Gi2G4chani2H6offseti2I2ski2J2idi2K6writeri2L4sidei2M3ctxi2N6family!wR$;000>1012G2012312H!s-;001012I2012J12K20129128003!s8%L12:1012M1012N!sM&<Q3_!z]0!t@$!zX'gQ3b!vj,5f4!vj%hf1!zd$Q3cQ3_!#DB$ii2O2H1!y<$O!sf$CQ1dQ3fO!{O&@!#6W@L!#A|$j!#;>:4!#6u=S3k!y`3lQ!x`$3S!zEC!t<97O3S3m!t?>n!t?3o!vF,6f5!zy9;O1!#E3$!zy=WQ3h!zh2:O1f6!zh+p!zh0WQ!wj27f6!wj%q!wj+i!wZ4p!wZ83I!tJ%3m!vRC!v4<r!tW,8f7!u{9=O1f9!u{AXQ3q!u{2<O1f8!u{+s!u{0X!u{39f8!u{%t!u{>sO1S3u!zZ7!#8>&qO3Q!t92!sA'aQ3bQ!t,<!s}+!#6L11O1!#6D-!sD_!s+$!#Gv$3!#7-,WQ3>!#7-,U!#7-7!#6e+l!#6e&S3vO3Q3_!#6M@l!#6M+w!#;R1V!wJ&3v!#:`%!v2'C!z#6lQ!sf$!}S7!|V,l!|V'S3x!tj=!#EY'l!#4M+y!tj2!|3'3x!tjFIQ!sf$!{k7!{E,l!{E'S3z!tj=!#Ao'l!}M,{!tj2!zz'3z!tjE!z<+{!#?o8!zT&!sp:!yf&0!yf$0!zJoQ2Ve!zN:ZQ3=!zN-X!zNBn!zN,|!zNFn!zN,}!zN;|!zNI}!zNDn!zN,~!zNFn!zN+40!zN;~!zNH!sf$!zNAn!zN+41!zNFn!zN+42!zN:41!zNM!sk4!zN0!sp;!zN~2Y!zN;]Q3<!zN-[!zNBp!zN+43!zNFp!zN+44!zN:43!zNH!sf$!zNAp!zN+45!zNFp!zN,6!zN:45!zNI6!zNDp!zN,7!zNFp!zN,8!zN;7!zNN8!zN@7!zN~!zN:\!zN;~Q3;!zH$}Q30Q1wQ1y!u0$!#k;$r!u9$8!#K>%_Q!#PX6!ss$F!#A5&8f1O2f0O6S49!sX$c!$-@&]!s>$!#PX%Q!sD0]Q1x!sD/O4pB!t%+4!tv$`Q3!$;9$|Q2^Q!#g7$1!#OC@l!#GH14:!x]'}f3O1O2S4;!|bF}f2!sS%<!|`;;!y0F!#K553O3S4=!#Iw:3!#K5=!uO3>Q!tk$3j!v4CWQ!#he34?!u_,!$=%$4@!~+F}!#gw%4A!~&;@!~&FUQ!sf$3H!~&?}f7!t9%B!~$F}f6!sS%C!}~;B!}~NC!}~@B!}~~!}~:_!}~%5!}x-cQ39Q1!#}t'a!#9H@20!#9H+D!{dE20!#9H+E!{f;D!#9HHE!#9HB20!#9H+F!zBE20!#9H+G!zD;F!#9HHG!#9HB20!#9H+H!zFE20!#9H+I!zH;H!zHNI!zH@H!zH~!zH:b!zH%6!s+$7!zN-fQ3!$/O'=Q2d!zNB2!zN,J!zNF2!zN,K!zN;J!zNIK!zND2!zN,L!zNF2!zN,M!zN;L!zNIM!zND2!zN,N!zNF2!zN,O!zN;N!zNNO!zN@N!zN~!zN:e!zN%8!s+$9!zN-iQ37Q18Q2g!#rG+1!#ok%!#?#?4>!#tz124!z_?2!#H@:24!#>^X2O3!#>[:2!#>[K!te%4=!ueCWQ!#yP2!ue@W!ue5W!ueN3k!t+&T!{I8!tH?X!tH5X!w/O!zg&!sk4!{#0!sp;!{#~2he!zs-8Q36Q2yQ1:Q27!$/L%<Q35Q2yQ29Q2;!s:&lQ34!#>;,=Q2jQ3K!{BE!$,c92>!$P]%3O2S4P!#76E>!$LA%!sW$Q!#78:P!y%FVQ!sf$!$$V$!ziA!{y78O3S4RQ!$#}O2>!$NU$!u4%S!#81E>!$;L$!sW%T!#83:S!ueFnQ!sf$4R!{h8!t=+9f8f7!t=%U!#85E>!$YT%!sW$V!#87:U!#87MV!#87?U!|6~!|6:k!|6%:!s+$!#G/$!#?e-oQ33Q!$E4$2m!#P77!#On'2A!#On&W!{PFA!#On&X!{L;W!vuE4>Q!sf$!#Ni6!#NH'2A!#NH&Y!zQFA!#NH&Z!zM;Y!zMFUQ!sf$!#NH?2A!#NH&[!zIFA!#NH&\!zE;[!zEN\!zE@[!zE~!zE:n!zE%!$#j-rQ32Q18Q1;Q2p!z9BC!z9']!z9FC!z9'^!z9;]!z9I^!z9DC!z9'_!z9FC!z9'`!z9;_!z9I`!z9DC!z9'a!z9FC!z9'b!z9;a!z9Nb!z9@a!z9~!z9:q!z9%;!z9-uQ31!#>F%2EQ2s!#N3AF!#N3+c!z>FF!#N3+d!z@;c!xXFlQ!sf$!#N3@F!#N3+e!zBFF!#N3+f!zD;e!tjFIQ!sf$!#N3@F!#N3+g!zFFF!#N3+h!zH;g!zHNh!zH@g!zH~!zH:t!zH%<!s+$!#<t%f1O4!s$GQ2If!$GF&@Q1sQ2zO1g00_<!$Vh0O6Q1h!sC'`;!sC3g00a9!sE'am!sE6bl!sE$ei2P4Hrdr!tu$Pi2Q3inp!s3$Qi2R3lim!s3$Ri2S2s!s?%Si2T5mbas!u^%Ti2U3brk!s3$Ui2V8reserve!$=A$Vo").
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#$Olp%1p%2p%3p'2g00dBg00eIS10g00f?p,4segsg00gXS11f1O3g00blS12f1O1g004SS13g00<XS14g0010S15g001SS16g0021S17Q!s%1g002VS18O1O1O1S19!s/%O1S1:O1S1;O1S1<g00i0S1=f2!t7$DaQ!s?%>O3S1?g00GkS1@f3O1Q!sS$XiS1AQ1<f0O2Q13Q1<Q1@f4O1f0O3Q14Q1;!s=,6!s=%g00ig!u[&f8f7Q11O4i204HtidpB1120f1!s_07!t[$>2S1BQ1;f0O2S1C!so$kCf9f8Q11g009CQ1:g00;?!uq5?ZQ!uq'!un,DO2S1Eg00lfS1Ff1g00;]S1Gg000PS1HQ1;g0000S1IQ15Q16Q!vT+2O1S1JQ1GQ!sM$Q1;!s9%KQ1KQ!sh$mdS1LO1!sI+g00n\!sK%MO6S1Nf8!sO%o;S1OO1f7g0101S1Pg010iS1QO1g011gS1Rg012@S1Sg013;S1T!v[':Q1EO3S1Uf9f0O3S1Vg0141S1WQ!s:'O2g015>S1Xp-0Q!sq$68S1YQ1SQ!so,;!so&Zf:f1O3S1[Q1WQ!s5'f0!wQ$PQ1QO1f1g016iS1\Q1QQ1Ff3Q1JQ!uo'Q!uj%!uX$]f:!s8$OO1O4O3S1^Q1^g017aS1_!t\$^O2O9i215lemmapB0121g018MS1`!u8&Q1Ag003;Q!wt%aO4g01:0!sD%2f0f1O5O2i221o!sf$2g01;WS1bQ10Q1I!tL$g006mS1c!yd$!yX$4O2!s3$Rg00<=S1d!uW$!sT%f1!u++3S1eg01<mS1f!xT%Q!sQ&bf4g01=GS1gf0!sP%h!{U%p-!z|$!sM%;f!{X$S1i!s5$0f4f!|X$jO2!sI$dg00>TS1kg009iS1lg00?0S1mQ1:!{M%nO2Q1kQ1ng00H_S1oO2O2S1p!sv&3g01>]S1qf0f=O2S1rO3O2i231xi242t0n10112300021012400O2i251t!vL$5O2!tX&!uJ$3g01?TS1sQ1Ff5!xF;tO1O3!s['0f2f<O3S1uQ1eO2S1vO2O2!wQ%Q1cQ1bQ1Ff4!sr;w!sG$R!st$eQ!w+6Q1Ff0!sd;x!tV,;f0f6O3!v5'f=O3S1y!tZ+5O2S1zO2S1{!ue-!#4S$!u$$i261r!sQ$6g00Y_S1|Q!y,10!y,/}!tz63Q!t_35O3Q1uO2S1~!tV,O2S20!s\0tO3S21!tW$pB100!sD-2Q1w!w3/1f;O3Q1}O2S2!sp$3Q1{!s[&!s|&eQ1z!v_26!v_:24!t&&y!u_/2!u_-!u#%!~_&!sF&3!sF,!xP$!s=%!s;'!s6,!v?48!v?4:!wx+7fAO3S26!wx,S27!zZ/8Q1Ff:!u?;8O3S29Q1dQ26!zG$!vi'i273evs!sy$7!tb67!tb49!tb+6f@O3S2:!y\/!si&27!t:$!t@+3!u}5!vb,;!vb'!tF-:!tF4<!tF+9fCO3!}P1;Q1N!sU/1f=!sU+:fDO3!sS/<Q1Ff>!vI;<!yf/;fEO3Q!tp,!sf$=Q1]!xJ&bQ!}Y&!tG'5!wn%=!sf&>fHO3S2>!tM/1Q1FfB!tM;?!tM/?fI!tM&S2@!wy,83rsp!w8$8!tH,4f@!ui+=fG!ui'2=Q2>!tK+Q24Q!t1$2@!uG+;f7fC!uF&;fD!#?@&0fBfL!t[,bQ1NQ1FfF!u/;A!u//CfM!vV+!u+%!y7%!sE&AfK!t?&0fLQ1!~/,Q2AQ!sp10!sp-i293mo'!sq$9Q1|!tg'FfE!td;BQ2B!su/LfLO3S2C!sx$Q1A!tB$BO2Q1|Q!s<$!s:$0fL!sD&!zt1O2S2DO4O4fBf0O6i2:1H!t\$:f8f0O6!s2&1f0O2n200100001012!s/$!u{&:f>!sR51!sR:!vU%!sx+1!sL,!#:T$!sl&4!tL61!sx9Q2!v,$21Q1v!s/$5!~U65!}547O3Q1j!~I/!{x-5Q1Ff7!wJ9!|8,Ff8!wm;E!|S&2:!sx$!#6H%5!#3+-F!|R,!sE&6!sE/G!u<62!u<4;!|1+8fBO3S2HO2S2I!uK/!zm-!|l+0f5f?!sa&!tK&4!tK/J!|z&:Q2F!s/$!t\6Q1Ff;!uv;K!tx%!tX1f0Q2H!|4&C!|4$!tM,9!#9[-!v40:!s@/!tS7?!tS;L!tS$S2M!vP/?O3S2N!u|&2fF!#6x$!vM89!tU/8!tU/!#;L=dQ!#>k1!tM%!tA+F!tA7!#:K$|!}e$!uY42<!xe4>!xe+EfE!su/S2OO2Q2Dg01@kS2PQ1;Q2Of=!#3c/=!vO;QQ2Q!t7/=f=O3S2R!t:&DfDO3S2S!#3o+Q!#3o%RQ2S!s:$;f=!sD&0fDO2O4!s$%f9!~--9!#3`M6!#3`LO4Q1sQ1wO1S2Tg01AES2U!#E`&O3O6!#EN&!#CR9!#IO%Q!#CB0!sI,2Q2TO3Q!#Be$VO2eQ1@f;O1f!t%%g01BeS2WQ11f;f2!t|$5Q!sO$!xN%!yi%!}>%f5f6O<!s2$!u4%4f0O1!t7$<Q1@f5O1Q1>O3Q!x0%!tx,<g01D<S2Xf8O1Q1C!wt&Q!#Ll,!#OP1f3O3f:Q1\Q1Q!te&4S2YO3Q!tz&Q1sf3O1f2f1O5S2Z!{g'1!u&$1129i2;3eff!s3$!tX%!#N+-!sn&:!uj'S2[!w#$b!#?-,bQ1sf0O1f4O3S2\!tq1=f5O3f<!tq$bf0f3f2O4S2]O3!wO&;!}L,!tc,!s+$8!#Mi$AgS2^!s{18f0O3f7g01EBS2_Q1QO1O3O1!u23[!tq$?Q12f2!#;V$`!t:;S2aO2!s$%i2<2x8!tk$<Q1E!|l'<Q2Xf7O1!#Q+$Q1EO2!wg;Uf9Q!wL-:!wL0!tP:!wB<9!wB,b!wB0!w13<Q1EO3f;Q!v|LQ!vw37!si%6Q!vs>bQ!vd=!v_%f5!#V^&!}L$!x$0!#WB$2cf7f0O3S2dQ1WQ!s5'O2Q!#X%&Q!#W|29!s`&ef8f!~$$WQ!s2'f0!~S1!#SV$!#X0%2!|+%Q1xQ1qf0f9O!#M%+4!vF+5O2S2fQ2fQ!#Wt$2fO2O!~-%1Q1`!tp&Q!#WY%F:!s7&f1O4O!#S#'!uj,2d!t`>1!t`28!t`;!x&$!t$$|!y{6Zf:!y{$S2gQ!~77!yl<[!y\@=!w-&hf<!y_JS2i!yb,2cf7!yT,S2jO1S2kQ2aO2S2lO2!u?22g!vU,d!sf$hf<!#Tx$!x@L>!v^/S2m!va/!u&%S2n!wVJr!sp/o!sp/!vD1>!|7%=f!u[$p!#Tc&p!t5>3!u,2?!xe;!ss%f5f0O1f1n21!#GB+0!#;Z,!z/,2n!y>%f0!#8X%4!#6e$f1O2!t_=!sR&5f4f3O4Q!ud3!s]B6f5f4O4Q!w5/!#4_%>Q1sf6O1!sH$5!#S1+!sl68f7f6O4!v82@O2S2q!v;1!sh$dQ1kQ1lQ!#_9$1O2S2rO2Q1kQ2rQ!#_4%2s!t559f8f7!t5,NQ1qf1fA!wG1!u4&BQ1sf:O1f9f8!u4%!tD13O2S2t!tD&t!tD+u!tD5<f;f:!tD,wQ1qf4fD!tD1g01GcQ1Qf=Q1tf<Q1qf5fEO2S2vf;!sO'f0O!#IT'!sP%!#CO+0f<Q2v!#Ie0!s_+O!#Vx/Qf>Q!#[l'!#T%$Q1qf6fF!#:i$!sg,<!sg/!v7&GQ1sf?O1f>f=!v7%!sy$@Q2E!#G\%QQ1Ff9!#EV:w!sG$!tH'AQ1qf:fJO2O3S2x!tK/@!tK,S2y!tN+KQ1sf1O1fBfA!#<4+0!#5:&!s|$@Q1qf9fI!uF3?!uF01dQ2xQ2y!t#-Q2K!t$'!uP&0fCQ1qf<fL!ss%cQ10Q1qf=fMO2!#LN1D!t,,!sz&O!sz$LO1S2zf1fE!u#0!#KA/C!sb-!#KA=!s}'2zQ1qf?fOO2S2{f0O5!sy$7Q!#j0%>!s+$d!#K38!#g2$@!#RY91!#GM,!#is0!#ig%Q1qfAfQO2fQ!}I+p!sA,@fPO2!}x%PO2O3O2!#h~6!#:{-!#4t$!#M0:z!t^-!t8-2{!t2%!ux$|O!#M6/}O2Q2D!#H#%2}f>!#T|%2<!#F--f0Q1gf?!t$+!~?1?O2S2~!~?&~!~?&!tJ,2{!tA-6!#N9+2<Q!#_t'!sw1>O2S30!sw%30!#38&31!vX,>fNO2S32Q32O3S33O2S34!#NE&<O!vB$31Q33f:!#N=$Q32!#N>$!vM-<Q1gf>!uK$34O2e!z@$<O1S35Q2U!#ay&O3O6!s_%@fNO1fHO6!yr&NQ35Q3!#4K+5efD!#N_,D!#O?MA!#O?;0!sR,i2=3HsppB212=!sS$=i2>2H!#o3$>!#[`10!#\ZG0!#\Z-!s~%2!sR'!t2%!#Nh-;!z:$iQ2l!#AY3g00YCS36!#Nq%;O1!|f'!#\o9!#s@&37!|K:f5f>!|D3f4Q!#rB$S38!|:Gf0Q1>f5O6S39!sn$!#pt1h!t'03!|6%<O2S3:O!#W=1S3;!uE637Q38!sM,S3<!#OT<6O3!#AJ0?!#AJ$>!#OR'5f4!#@h,;!#[j$J!#m}P9!~c8f8!uR%A!#3n$!~_+3=!#@I%!u$8:O3S3>!u'1C!#Fm$3?fB!u-+9f2!u-1!#7b,!#n568!tr97Q2q!w=1S3@!se&3=!tu0!td%!tS1!#DK5;!#n83;!tI9:!v=%C!v='S3A!sZ,<Q1gf1!zl%B!xs$!#Ai$0f;Q1qf1fD!s]%S3C!vj=>!xl3G!xl%F!u7+=!u7=!tU$>Q1gf3!tU%D!#eL&gf4O1!t>'!#6E0!v^$E!#6E%E!#6E'F!u2&?!#Aq$HO2O3S3G!xv?2!u23K!u2%J!u2+A!u2/S3H!xy88!ts64O2S3I!ts&I!#93/f>Q1qf4fG!v|'J!xh$FQ3G!ty<Q1gf7!#7y$H!va1!tE17O2S3K!tE&K!v:+L!tH&BQ1qf8fK!v:%M!#@[+9fLO2S3N!s5$!tR>;!yx%!vR/O!|G&OfN!vU+1!xa9!s-$9Q2P!t/=:!t/5N!t/&PfM!t/'Q1qf:fMO2S3Q!t97Q2w!#d:,sQ2w!t+%9!t+5M!xa%L!t%%Q2wQ3N!sy/!#<l%!sc&2!#Q\13PfM!#Q\L2|!t{6!{5$R!#PG%1!#V'KNO!#RK-3SO!#QY13OfNf1O3!#RW%3TQ3!#Yy1P!up%Of2!sL'fF!{}$0!#PyE3T!#Py/bQ28Q!wR/S3U!#c]0!#O[3bQ2KQ1qf;!uA1Q!uA/f:Q!$'8%!{J-:O2S3V!{J&V!|i/!tj'U!vJ&!tb4WO3f!#i/$!sQ'W!#i5%2!#>_$O4O4fC!#@D+!s+$>!#@v1!#?i3f?!#AJ;!#@=U!sl$5!#uq;!#Ap/?2Hn!u0$?!sR$!s+%!#hS/Q1|Q2kQ2aQ2j!z{0V!zrI!z'$;!z'1XO!#YP43Y!z{N:!sv1Z!z{1[!{s'[!sy>!#Y<,3:!|e9!{;&2!#Y6K3Y!{;+!#]P%!#Y0A!sL&Q!u83!sWE!va-g00]HS3[!#Xo9!sY'!#Z6$Q!#==+!sF21!#Wz/!#^J/O3Q!t,$!#WC0!s_2!#W=%!#X[236!sW5P!s--p-0f0Q3[g00]ei2@1m!#F?$200023012312@12700i2A1!#p4$Ag00^A!tG't!#=G$B!tG/f0O6!s{%^]!u2$!}W'!sf$=i2B2_!$$R$B!#J>tQ2keQ1!#dZ239Q!#GQ'3<!#:Z&<Q1=!#@9$>O3Q12f4O1!#F^&!#Ck/!sU-8!sU-8!sU&1;Q!#By$3BQ3C!sU0<!sU-<!sU&3DQ!#>u/!sU-@!sU-@!sU'LQ!#>+'!#={%!sX-0!sX-0O1!#=>'!#oV'1=Q3N!sK,!s3$fIg01I=fLf9fJf1!#67X!s+%!#61h!sr2!x|6!#5}>!#z`$i2C5Hchar!sS$CO4O4!sE$0i2D1b!{?-1112D01f0O1!sQ$!t+%2i2E2Hh!sY$Ei2F5Hminv!s5$Fi2G4Hsvc!s4$Gi2H2m!$Er$Hi2I2m!$:&$Io").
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
  intros ms mo path (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo) Hminv Hh [Hsl Hdd].
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 56)).
  assert (Hmf : modeled_open_flags (areg ms 12) = true) by (apply modeled_open_flags_rd; exact Hfl).
  assert (Hsp : forall o, syscall_spec i mo o <-> openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) i mo o).
  { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  assert (Hmem : in_mem i = ms_read_byte ms) by reflexivity.
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp.
  destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hshort].
  -
    assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrTooLong).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_toolong_bytes_in path_max path); [exact Hlong|exact Hnz|intros _; unfold TASK_SIZE; lia|].
      apply bytes_in_app in Hin as [Hin _]. exact Hin. }
    apply (facts_det segs ms mo _ (Z_to_bv 64 56)
             (with_copyins (open_reads i (wa (bv_unsigned (areg ms 11)))) (mkEffect (errno_ret ENAMETOOLONG) [] [])) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. fold i. rewrite Hsp. apply (openat_toolong_outcome _ _ _ _ _ Hmf _ Hc).
    + intros rsp mo' evs. cbn [nstep]. replace (path_max <=? length path)%nat with true by (symmetry; apply Nat.leb_le; lia).
      rewrite strip_with_copyins, strip_mkEffect. unfold efferr, eff0. tauto.
  - assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
    assert (Hcase : forall rsp mo' evs, nstep (NOpen path) mo rsp mo' evs <->
              (evs = [] /\ match path with
                           | [] => rsp = efferr ENOENT /\ mo' = mo
                           | _ => if path_eqb path dot_path then open_result mo FdDir rsp mo'
                                  else match fs_lookup (m_fs mo) path with
                                       | None => rsp = efferr ENOENT /\ mo' = mo
                                       | Some _ => open_result mo (FdFile path (Z_to_bv 64 0)) rsp mo'
                                       end
                           end)).
    { intros rsp mo' evs. cbn [nstep]. replace (path_max <=? length path)%nat with false by (symmetry; apply Nat.leb_gt; lia).
      reflexivity. }
    destruct path as [|c path'].
    +
      apply (facts_det segs ms mo _ (Z_to_bv 64 56)
               (with_copyins (open_reads i (wa (bv_unsigned (areg ms 11)))) (mkEffect (errno_ret ENOENT) [] [])) mo []);
        [exact Hsvc | | | exact Hh | exact Hminv].
      * intros o. fold i. rewrite Hsp. apply (openat_empty_outcome _ _ _ _ _ Hmf _ Hc).
      * intros rsp mo' evs. rewrite Hcase. rewrite strip_with_copyins, strip_mkEffect. unfold efferr, eff0. tauto.
    + assert (Hne : c :: path' <> []) by discriminate.
      destruct (path_eqb (c :: path') dot_path) eqn:Hdot.
      *
        apply path_eqb_eq in Hdot.
        apply (facts_open_out ms mo _ (Z_to_bv 64 56) (open_reads i (wa (bv_unsigned (areg ms 11)))) FdDir);
          [exact Hsvc | | | exact Hh | exact Hminv | exact I].
        -- intros o. fold i. rewrite Hsp. apply (openat_dot_outcome _ _ _ _ _ Hmf eq_refl Hfl). rewrite Hc, Hdot. reflexivity.
        -- intros rsp mo' evs. rewrite Hcase. reflexivity.
      * assert (Hnd : path_is_dirref (c :: path') = false).
        { unfold path_is_dirref. rewrite Hdot, Hdd. reflexivity. }
        destruct (fs_lookup (m_fs mo) (c :: path')) as [d|] eqn:Hfs.
        -- apply (facts_open_out ms mo _ (Z_to_bv 64 56) (open_reads i (wa (bv_unsigned (areg ms 11)))) (FdFile (c :: path') (Z_to_bv 64 0)));
             [exact Hsvc | | | exact Hh | exact Hminv | cbn; congruence].
           ++ intros o. fold i. rewrite Hsp. apply (openat_file_outcome _ _ _ _ _ Hmf eq_refl Hfl _ d); assumption.
           ++ intros rsp mo' evs. rewrite Hcase. reflexivity.
        -- apply (facts_det segs ms mo _ (Z_to_bv 64 56)
                   (with_copyins (open_reads i (wa (bv_unsigned (areg ms 11)))) (mkEffect (errno_ret ENOENT) [] [])) mo []);
             [exact Hsvc | | | exact Hh | exact Hminv].
           ++ intros o. fold i. rewrite Hsp. apply (openat_absent_outcome _ _ _ _ _ Hmf eq_refl Hfl (c :: path')); assumption.
           ++ intros rsp mo' evs. rewrite Hcase. rewrite strip_with_copyins, strip_mkEffect. unfold efferr, eff0. tauto.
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#+B=p%1p%2p%3p%4p%5p%6p%7p%8p'2g00dBg00eIS10g003;S11g0000S12Q12g0010S13g001SS14g0021S15Q!s%$g002VS16O1O1S17O1S18!s2%9O1S1:O1g00f?p,4segsg01JdS1;f1f0O2f3O3g00<=S1<g004SS1=g00<XS1>Q13Q14Q!t5'Q18O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Dg01D<S1Ef4!t@$>2S1FQ1Cg009CS1GQ1Bg00;?S1H!u'%?ZS1IQ1?O1!t|%JO2S1KO2S1LO3Q1<g01L<S1MQ1=Q11f2Q1HQ!u\$3!s805Q!uq'NO3O2Q1<!sE$Cg01LVS1Of4g01MlS1P!uD$I!sX/QO1S1R!sm'QO1!u0$^AS1SO3S1TO2Q!u/$f2O2!tb$!t%%Q1Of4Q1PQ!sb,5!t$$!s}&UO1O1Q!sj%V!sj'g01NOS1Wg01NoS1XQ1:f1O2S1YO1S1Z!t/+<g01OOS1[g01OiS1\g01PHS1]O1Q1YO2Q1[Q1YQ1\!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%G]!#K2$^O1S1_!#MZ$!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$ES1`O2O2!#an$PgS1aQ1WQ1XQ19g01QCS1bQ19f1O2O2O1g01Q^S1c!#dV,Q1>Q19O1pB1000S1dg01RYS1e!#fF$1SWS1f!#gc%!#eS$<Q1ag01U1S1gg00?0S1hQ1B!#dD2I!#e$%S1i!#d:%jO2O2g01UNS1k!sJ$?O1S1lQ1Z!u:%H!#h<,!s%~!s%:A!vr,mO1!s$mS1n!um$<mS1o!#l=$0PS1p!wC$CO2S1qO1S1rQ1r!x5%UkS1s!#kv+WCS1tf5O1Q!w-+5Q!vk+XAS1uf0O1O4g01Y^S1vQ1qQ1:!s+'!#j-+Z<!tA%f!x5$G!sr$!yB&f0O2O1S1wO2O3S1x!xT%Q1g!tB%g01ZY!sc,O2S1yQ1wO2S1zQ1nO2S1{Q!u&+Q1tf7O1Q1yf0O4O2O2i202bspB0120i213iov!s3$1f0f2O5O2i224iov!sI%2O!s$2g00blS1|f4O1!uD$Dg00i0S1}f5O1g00DaS1~Q1CO1S20O3g00igS21!t^&f7f6Q1;f5f4O2O4!{P%!s+%f0!sv%Q1Ef6O1Q!#n:%Q!#n5'5!#n535Q!#n$1Q1Of7Q!#mD,5!#mD37Q!#lw+!w:':f4O2S22O1S23!#lm+Q1[!#IV&Q2!{|$[Q22Q!~E+Q!~@-Q!~;%!w%$O1Q!~6/dQ1e!wK%!}s5!xE+!ti&!ya$Q1kQ1lQ!tY$2!xB$Q1oQ!zT'!xK18!zJ/8!sg&S24Q!zH'Q!zC6!yj%!y=2:!y=0!y7%!y0+5O5!s:&!y$4!wj06!wj46!wj78!wj/6!wj48!wj85O2S25O1S26!wj:5!wj&5!wj@5!wj;8!wj=24!w['6!w[F9!w[/9!xD+!wXS;!wX?6!wX;Q1|!u@%!|[%}!t\$20O3Q!}<,;f:Q1;f9f8!}<7!x;'8!x;48!x;7;!x;/9!x;4;!x;88O2S27O1S28!x;:7!x;&7!x;@8!x;;;!}#F;!}#28!xJF<!xJ/<!}#+9!xMU>!xM?9!xM=!vz-<!wA/:!wA4<!wA89O2S2:O1S2;!wA::!wA&:!wA@9!wA;<!|V>9!w2';!w2F=!w2/=!|V\?!w/?:!w/9Q1|!u>%!|T'=!|T5?f>Q1;f=f<!#:j9!wK$>!wj/<!wj4?!wj8<O2S2<O1S2=!wj:<!wj&<!wj@<!wj;?!|,F?!|,2=!wyF@!wy/@!|,+>!w|UB!w|?=!w|;!vx-@!vx8=O2S2?O1S2@!vx:?!vx&?!vx@=!vx;@!{d>>!vi'@!viFA!vi/A!{d\C!vf?>!vf7Q1|!u<%!{b'A!{b5CfBQ1;fAf@!{b?B!wI8?O2O1!wC9!sG%@O2S2A!wM&A!wM@@!wM;C!{GFC!{G11WQ2A!th$!waCD!wa/D!{L+B!wdUF!wd?A!wd9!vS9AO2S2C!vS&C!vS@A!vS;D!zz>B!vD-C!vDHE!vD/E!{#\G!vA?B!vA5Q1|!u?%!z}'E!z}5GfFQ1;fEfD!z}7!v|6CO2S2D!v|&D!v|@D!v|;G!zQFG!zQ4!tN%D!|B&!w:CH!w:/H!zX+E!w=UJ!w=?E!w=7!v'7E!v';H!z%>E!ut3E!utJI!ut/I!z0\K!uq?F!uq3Q1|!uD%!z-'I!z-5KfJQ1;fIfH!z-7!vT4G!vT;K!yYFK!yY:H!vcJL!vc/L!yY+F!vfUN!vf?I!vf5!u_-L!y5>F!uP3I!uPJM!uP/M!y5\O!uM?J!uM1Q1|!uB%!y3'M!y35OfNQ1;fMfL!#<:9!v0$N!xiFO!xi:L!v?JP!v?/P!xi+G!vBUR!vB?M!vB3!xI+G!u03M!u0JQ!u0/Q!xI\S!u,?N!u,/Q1|!vM%!xG'Q!xG5SfRQ1;fQfP!~T:!x%-R!x%:O!uwJT!uw/T!uw\V!uw?Q!uw1!tY;U!tY/U!tY\W!tY?R!tY,Q1|!ut%!wP'U!wP5WfVQ1;fUfT!wP7!u95W!u9/W!u9\Y!u9?TO5!{b&!sY/X!tH/X!tH-1!tHPZ!tH=1fUO5Q1|!t9%!vS'Y!vS5[fZQ1;fYfX!vS7!t<4!u''Z!u'-3!u'P]!u'=4fX!u'%[!u'/\!u'&g01[6f^f7f[f?f2g01\^S2H!t2$!#CP2[O2S2IO2S2JQ1[Q2IQ1`O2S2K!#47+!#^4$Q1WQ2IO1S2LO2S2MQ1aQ2L!sD$mO1S2NO2S2OO2S2Pg01]ES2QQ2JQ2KQ2MQ2Og01]nS2Rg00n\S2SQ11!t[$W!#qj$^SS2T!ti,!tA%g00XiS2U!sR$!#_b%2S2VQ2IQ2LQ!s?%!t]%WO<Q2RQ!s~1Q2T!sQ'WQ1`Q2N!sZ'!t{$XO<O6fGO4Q!u%$_5S2Y!#?^/\O2O2S2!x=$ag009iS2!t%$2ZO1O2Q!sU&:f]O2S2\!sM$Q!sH&\O1O2g01_ZS2]Q1N!#t$&!s%/6!#qA,2^O1S2_O2g00>TS2`!so$!tv$a!s}&2_O2Q!s?$g01`BS2bQ1N!s<$S2cO2!zJ%S2d!s/%!tZ'!si$eg00]eS2fg01`_S2g!s`%f1O3pB0000i232Ha!yt$3Q2eQ2f!tC'!t$+pB1123f1Q2Ug00[\g01aC!t1'O2Q2aeO1S2hQ2dQ11g00;]S2ig01adS2jO1Q12Q2jO1g01bPS2kQ11f!x>$lg01bnS2mQ11!sE$cLS2ng01d0S2o!s;'d[S2pg01e:S2qQ2qg01eZS2rg01f:S2sQ!sQ&Q2pQ!sG$Q!sB%^S2t!t^$1gIS2u!y6$6O2S2vg01glS2wg01hSS2x!y}'!#w9FI!s%H2^!#v{<!s$=S2yO2O4g01i6S2zO7S2{Q1~Q2qO1Q!u_9Q!uZ$Q!uJ$iVS2|g01j=S2}!s<$!uP%!xw$~Q14!te%3O4Q2zO7O8g01j`!s|,rO2S30g01kBf0f2!x]%4mS31g006MS32O2Q1=Q31g01l4f0f2O2Q32O3dg01l`!tA$[f!t0$S33i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!zI$7!u/$af0Q2yO2S34Q2`f1!zR37f0!#JP2bO2O2O1fJO2i287__arith!t0$8i296__sat4!s6$9i2:!s6%3!s6$:!s<';5cstr0!s5$;i2<4cstr!s4$<i2=5Hcnt!sC%=O6Q1<!#7}'g01m?S35g01nWS36f!xs$f7f[O5!#8J;2`Q1w!uO$Q1aQ1zg01o[S37!u>$!#8J/S38!sr%!#7G%!sw'35Q36f_!t:$8f\!t:/38!s8&!#:k+`f_Q1;f^f]O2O4f0!sn3a!sn$:f^!sn2;f_O5g020S!#:bHe!#:b<<f`f7O6Q1=Q2S!x+$qf<O2!#6Q%`O2O3g0216fcfbf7fYO4!t/$=Q1>g007KS39O1g00=:S3:g00a9S3;fcO1!#h'%bO2S3!sw$FQ39g00:GS3=Q3<!#_T&!{%%22PS3>!s=$g00\hS3?!#r2->Q39O1Q3:Q3;fd!t'+cO2S3@!t''Q3=Q3@!s~/Q3>!s8$Q3?!#?'/ffeQ1;fdfc!w>'!t23f!t2+eO2S3A!t20A!t23!sP%fO2!t9&g013;S3B!t>'iQ1K!vf$3J!|%&gO2!zc%01S3Cg010iS3DO1g011gS3Eg012@S3FQ!sk,l!sk$S3Gfkf0!st$4GS3Hg025LS3Ig026ES3JQ3GQ1]O2S3KO1Q!s6&!$IG%2S3L!s9'^O2S3MQ!su&6O2g015>S3Np-0Q!tO$68S3OQ!tR0m!tR&Pflf1O3Q3HQ3I!sx$P!tC$!t@&P!t@/Q!s9'!t@$RQ!sc&6f0Q3H!vY&kO2S3SQ1OfmQ1jO2S3T!#ew0qfF!#K:$S3U!sh+S3VQ3Vg017aS3W!u-$VO2O9i2>5lemm!#<8$>g027:!u_&!#?a%1J!#8&$06mS3X!#g?%lQ1TO2S3YQ1CQ3E!uS%f0O1Q3QQ!u/-!t4$i2?1b!t-$?Q!sh/!u3$Z!sh/!uL&TO2O1S3[f0!sr4!sm6VO2S3\!sm-[Q3Tf0!s^?!vg$!tM$]!u75T!tT&VO2!sjC!#OM+iO2S3^O1S3_O2S3`!uL03SO1S3a!te@2SQ3^!s+$!s\%aQ!xF3:!u$%bO1S3!~+$d!sr-HQ3S!sX/f0!xp%e!sJ+O2i2@1n!t@$@!u;&!uu-f0Q3TQ!sz8!s;-!u$'g028]!{d'29K!sS$]Q3ZQ3`!|6,4!us$]O1g02:;!sG$XQ11fjQ11Q2`f0Q!#D@$1HQ1@O1S3fO2S3gO2i2A1z!t8$AQ2H!#6o/EO2S3hQ3^!#3[$11Q1WQ3hO1S3iQ3_O3S3j!#H#,=Q2S!#J%$!sS$O1Q2SQ2Sg02;7!sf+f1!sI$!vR$!s|$2Sf1!#3?%;T!$}6$O3i2B1y!tc$Bi2C1x!s1$CS3kQ3hQ3i!|=&3iO2Q3^Q3_!s7'_O2O<f8O4S3lQ3jQ!#LF33bO2S3mQ1[Q3b!#L<$3n!#L<3!xb%oQ1aQ3c!#J/$3pO2S3qQ2QQ3mQ3nQ3oQ3p!#Ju8!#Kp1Q2VQ3b!sp$!tt%!t+$r!#K[:!sQ%3r!#K[&!#KP$VO4S3sQ3qQ!#KN1kO2O2S3tO1S3u!#K&+!s7%vO2S3w!#KR+lO2S3xO1S3y!sQ-!s7$zO2S3{!sQ'qfIO2S3|O1S3}!sQ-!s7$~O2S40Q!#L%$!y_$41Q!#KP'3f!#KP&Q3g!#K@'4!s/+!#Ja&!#K-$3f!#K-+!xT$3S44!#K'/!sk,!#K'$S45Q2hQ42!{@$iQ!#J]-Q2lQ!#JI%Q2n!#Il82<7!#GL8!#GcB2<[S46Q!#J&+!#Q%$47!#GS%!shCQ46Q2~!#H$&7S48!#I/JQ2|Q!#H}%~Q14!}x$!#Hr'S49O8Q30Q3!#Ez$!#F8$5!#GX$!vq$!#GP$!$3q&0!$3q30!$3q%S4:!#Gj$!w927f0fsfjO2S4;!#GM$!#G,$!#G90D5cstr1!s5$D!#G?$!#G7$!#G-$i2E5Hleq!#G=$E!#XR%3]O2g02=BS4<fjQ!}l%!{N%3uQ3wQ3yQ3{Q3}Q!z/+1HQ1AO1S4=O2S4>!z7,4=!z7+!#5B$!sH%?!zB,@!s/'A!zB04=!zB5B!zB0!sk,!zB'C!zB$@!#R'$8CS4DQ2jg02>aS4Eg02?MS4F!sD$2@6!s-&_!s-%A@!yQ&g02A^S4G!we$!#@$'4HO3Q!s;&]O2S4IO3S4Jg02BGS4KO2S4LQ!t=$Q4L!{g'O3O3!{kMQ!z9,g02C3S4M!{yV!{n$2[O2S4NQ2wQ2v!zP+O!{8QB!#Q#+7S4P!{5G4!#Jv$a!#P\$2!zv%4?!#Jg$!zx,Q!zp=!zg;!z^%O2O6O2O6Q3hf8O6Q3\fYO6Q3Yf]O6Q3Mg02CW!#G&0O6Q3Lg02E1!s>5Kg02FK!s>3O2i2F1o!uL$FQ3CQ3DO1Q3EQ3Ff2!#Gv$!#>+%!#B]$!$Pt$iQ1Sg02Ge!s4%O2dO3S4QO!$+k&3iO2S4R!sh&6!v/$!t-$XQ11Q3i!yp$=!#B7'g02HHS4Sf0!~V$O2Q3U!{t$12A!sZ;f0!sM12UQ1CQ4RO2Q4SQ3i!sp$g02Hh!s3%!~7B41Q43Q44Q!#8%&p-0!t@$1!{O'EQ!|\$!{~'^O2S4T!s:'HQ!|2%UO3Q4KO2!{{,S4V!#\H+2IKS4W!sX$!s+$!#\T$2O2f2g02IiS4X!zo$O4f1Q!s2+S4Y!|\DO!#7o+!sH:M!#:&9JGS4Z!sB7f4O6!|SB!#]E$7O2S4[!}6$!}G%NO2S4\!}A+]O7S4^!toC!#:YE4[!sz+_!su+!#3?94OQ49O7O8O8!~'Ci2G4__x!#Fk$Gi2H4__p!#[$$H!xu,!~G%0O2S4`Q1<f3Q1af2!uc&aO2S4b!#:k%2f3O3S4c!~},3O2S4dQ2`f3!{H&!#kf-!#34-!s+$G!s+$H!#s}%!#iV+!#Ax$rO2O1S4eO2Q4e!#Om+NO2O1f4f7f8O6S4f!#3{Y3O6!#;_%!|Z%<!|M$!|JA>Q4AQ4BQ!#:1&!|J-!{c+Q!{'h!y\D!y//P!xkG!xc%!x[34`Q4bQ!x1%!x#'!#8%1!x#>Q!wD\2!#\_$1Cg02JkS4gQ4RO1Q4RO3S4heQ4h!#O2&UQ1CQ1=g02KmS4ig02LhS4jg02MdS4k!$ZP$Ofn!#T#$4l!#LO%NYS4mfGO!#?T$!#R?&dQ36fmO1Q1dQ1=Q4iQ4jf0Q4l!#Vj2GO2S4nO1S4oO2S4pO3Q!su0Fg00YCS4q!u9%OT!#BC&TO2S4rO1!u+%!t0%Q36fnO1f0Q!so5?g02Pf!#YT+4rQ1ufFO1fNfBO6g02RC!u''!sB+!uX$S]fGfk!t&&!{1'lO2S4sf0f;g02UES4t!#NT14nO2S4uQ1[Q4n!#NT$4v!#NT3!ul%wQ1aQ4o!~Y&xO2Q2QQ4uQ4vQ4wQ4x!#NQK4n!sm$U!z0$!t%$y!#NQ:!sQ%4y!#NQ/!#S4+4n!~{&kO2S4z!#S4'4oQ1WQ4zO1S4{O3S4|!#S4?3k!t7,4zQ4{!tk'{O2O<f:O4S4}Q4|!#R45xO2S4~Q1[Q3x!v^%50!#R44zO2S51Q1aQ3z!v^%52O2S53!va$~Q50Q51Q52!#R4Lx!sp$!#R4$!t+$4!#R4;!sQ$54!#R40XO4S55Q53!#R42mO2S56O2S57O1S58Q!#Q9'57O1O2S59!#R4+nO2S5:O1S5;!sN-:!sN%<!#R1+KO2S5=O1S5>!sN-=!sN%?Q!#?W>_O2Q4J!#?F&4V!#H<,!#6YE!#H+U47Q2w!#<b+Q4]O7!#6}N!tA\!#I<'!#I9DwQ!#?N'!#>&$!#8;F!w,&!zY0f1O2Q1af!#@L$!#sH$11f1f2O3S5@!sS22O2Q4a!#8[3!#8U'!#rP+:fqO2O1S5A!#6C+M!s8%Bf4f5O4!#8x,!#8f<4Q!}-%!zh%58Q59Q5;Q5<Q5>Q!yO+!yR4g02V0!s-&Y!sH$lO2Q4TO3Q!#F%5!yf,!#Ey33O2f2Q!#Et7!z9C!#DpF!%Zx%2S5C!#Cn/!#Db^g02WBS5DQ!#Y2&WeS5EQ!#PE'1lO2S5FQ4[O3O3!#F<+1!~&$G!tP4!u=?!t4'Q!t/%5FQ5C!s|'!sq+!z]Ki2I4__x!#;N$I!xI,5@!zA$gf1!$9+$f3O2S5HO!$8z&!sB$2Q!s8+!#@2?If0Q5AQ5B!$2$+t!$2$%f5fQO5!zUG!tB%Q4s!$:e%4o!#N{$7O2e!zoE!#^wSQ!$#N-{!vkCS5!vZ$34!~5&y!#TE0S5J!#}-4q!#}-%YO2!uvK3vQ1cO2eO9i2J3Hin!sA$JQ3Tg02XHQ3TO1O6Q4kQ3PO1g02YhS5K!#s=0O6Q4gQ3UO1S5Lf0!#D2$!#AY$4kf3!#CP$mQ4QO2Q5L!#Aa$!#@}&[C!#A}&Gfkf<O4!#4h$g02\bS5M!$Q=$!u\&f3O2!~G$!#Cz'o!#Cz'1>Q1:O1S5Ng02][S5Of0fI!#x+$1:Q56O2!#Cj+2^W!sd&fHflf=O4!uW$!#ud'o!uM%1Q!u`,!s9&!uQ$5NQ5OQ4kf5O1fH!t2'f4!#|B%`9Q4k!$xd$Ofp!um%4g!#VY&~!u:&12Q!$}a$2SO2S5PO1f6Q1:Q2UQ1:f0!#7i%:f7f0!sT&9!s8&9!s8%=!|c$M!$H9$!v@'1O2S5Q!#bx&!tw+<O1fO!tw+2O2!#{|/wfvQ1;fuftO2O4i2K2Hg!y|$Ki2L6Htotal!s6$Li2M3Ebs!s3$Mf!#Ww$:f8Q2iQ19O1S5R!th/M!th-Q5RO2S5SO1S5T!tl2;O1fN!wq,R!vf&a>!to'vfuQ1;ftfsO2Q1Kg02bYS5Uf5g00lfS5V!v{&2[O2S5W!t]$!%%]$:!#:J$X!s9$qO1S5YQ5YQ2ig00mdS5ZO!~#$5PO1S5[O6S5\O2fu!sG%o;S5]O1fo!#\G1=fv!#\G&!#Zj$uO2S5^Q1OfwQ!#\5,!#;x'P!#{%%5_!sb&6O2Q!#}#&Q3OQ3Ff>fw!#|h&!s{%vO2Q1OfxQ1j!sx5Q!sx%!s\&6!$$x$!tt&f1g016iS5`Q3DQ5Uf7Q!uL$w!u`$]O1O4O3S5aQ5aQ!#|L$5aO2O9!|+$>f;f0!~G$cTQ!uJ'!tP$!u3'Q5^fPf?f>f9!#]s%5TQ!#H^$11f0Q2[!#]k/!#cg%5bQ5MfPO1f2O6O<O2!vj%!}'-w!|p$!vy&!uD-0Q!u?+6!u?%v!u?/O2e!~5'1;WS5cQ10Q12!sF$!tn$:Q5RQ1:Q3E!$,K&0f2fyO3S5dQ1M!s;':f0Q5RO3S5e!s9&5cf3g01=GS5fQ5WO1S5g!{E&!t,%f1!tW+3S5hO2S5iO2Q1o!#w]$!sm$!#K+-f0O2S5jQ1[f0Q5QO2O2S5k!t<,4Q5fQ3eO1S5lO3S5m!t:/2g02e@S5n!|[$]g02e\S5o!yC&y!{N%pg02fRS5qQ19f0f!tf$r!vD%O2i2N1k!vJ$NO!$Wj-!u^&?TS5sQ5Uf9!w+$!#3J$<Q5dQ!uQ%t!$3%+Q3XQ5cQ5sQ5\O1S5uQ5c!v~&!vr1Q5R!vs&vQ!v:7!v'+S!v'%w!s;$!un1Q!ui'Q5pQ!uP&!s{&x!{0%y!th+!uO5!yd$!u2%i2O1r!sM$OS5z!u:'\Q5zg00Y_S5{!y7,1fxO3S5|!uC&5v!sy,2Q5\O3S5}!tt/0!xx/~!tR%!ua-!uO%!ta&Q5VQ3eQ5XQ!#4;&Q5ZO1Q5[O6S60!yy3!uu,!x['x!x[$61Q!uw&62!uw3S63!t?0\O3S64!u~$!#?'$!tc$}!s+$|Q5~O2S65O2S66!x20!um%64!xp$!uI>4Q!u,$!wO3S67!t>+6!yc'67!s^/!th%8!w?,3fzO3S69!xq1!v{,6:O2O2!$7@%0f4f{!#>N%0f|!~X$!wv47!t3$!sv/5!sv/;!tx%<!uS<8Q!wZ36!wZ6}O2S6=O1S6>!w]&!v&/S6?!zT/8!un&@!un,1f~!t33!ts-AO!#`I'i2P3mo'!t$$P!ue66!ue44!sp/B!x7@7!ub45!ub6|O2S6CO1!u_6O2Q1MQ6<Q6?!yQ$!uX-~!uX$!uA%!$nv$!yu&@!s;&!u@39!u@47!u@/D!vp/:!sR&!t;&p+01A!s'$!sg18!sg/E!xh%Ff0!tE0<!tE4:!s\/G!tE/=!sR4;!sR,!sM,>!tl5E!s'$!sb1<!sb,!ti%H!{N%5cf?!sh%!#4b+c!s_/?!tC71!y{&I!tF0I!s'$O3S6J!sh/@!tI1!z%'Q3rsp!xJ$Q!sT/>!t>-3X!s='!s;'!s6+!tY'!u#$!tZ$K!x_$JQ!#5y$i2R3e!%BZ%RQ5{Q!sF%!tz+H!s'$O3S6L!tL-!t5+!w[-MO2Q2U!t9%O2S6N!st$LQ6MQ2U!st'!sJ%!sl2O2S6OO4O4f?f0O6i2S1H!t_$Sf@f0O!#NK$!$5w$2n210100001012!s/$!$$|%Si2T2_!s^%!$6@%n201!sR9f0O1!}7<9!}747!}76~!#8O$P!#8O'Q!}:/!t'<:!t'48!t'5p+01@!t-%R!~?4Q!|<$!t$5<!t$4:!t$9B!t$%S!t$$S6T!t'%!so$!#A`/!w^$UQ1[f1!#>[%!}'0!#Ig&!$:l$O2S6V!#<>8!}S3!tc8C!tc%W!#?D%1Q5RO3!uo%Q!}:%!tj03O2S6XQ1[f3!tj4@!tj04!tj%Y!tjG>!tj9F!tj%Z!tj&4!tj/!#i<2f5O2S6[Q1[f5!$-x$6\O!$a^4f5!te%]!s=$!s5$!#Hr$6^O2S6_Q2QQ6[Q6\Q6]Q6^!#iBJf5!ss+!$Gq$!t7+`!#iI9!sX,6`Q1]Q2[Q5bO<O6f1O4Q6_!$AD2bO2S6a!#bv$p+01GO2S6b!ve&1Q1WQ6aO1S6c!s1$bO1S6dO3S6e!#mKB6aQ6!$>Z&6cO2Q6bQ6d!s7'dO2O<fUO4Q6eQ!$e~8!#3f%S6fO2S6gQ1[Q6f!#m]$6h!wI6Q6fO1S6iO2S6jQ1aQ6i!#me$6kO2S6l!wI$gQ6hQ6jQ6k!#meK6f!sp$!u-%!t+$m!#me:!sQ%6m!#me0sO4Q6l!#mb1!#9%$2S6nO2S6oO!$dw,6oO!$eA$!%I}$!s=&f9!s<&Q5S!s=+5T!$ej,p+01LO2S6p!st0pO!$f7,qfhO2S6q!sH0qO1O!$-[&!#_h2!#fv-!#f^%f1Q2l!#foP!#lg]!#g4$UO2S6r!#lrG6rQ2wQ4N!#lr'!#n=+!$-R83O6!#e\G!#~J'!#lf/0O2!$`>%[O2O2f2!#e43!#5D&=Q5cfJ!#@E4Q!s'$!#4h0H!#>z0Q1Wf>O1f8O!tq%8i2U5cstr!s5%Ui2V!s5$!#c%$V!#c%@i2W3Hk!$@@$W!#<N$i2X2H!#Q~$X!#<ZB!#:T$!sL712C!#=$/n21!sD'2!s/$!s'$!sF&5!#>H4!t@;Q!#MY$64Q5t!s/$9!#Mb08Q!#L0$!#=;;5!#<933!#>@5zO2!#HN9!#M3&!sq$!#Dc4!x:&f6f}O3S6sQ6;!#:^'10f7f~O3S6t!u'1I!#Hp'!u':2!u'%!#?n0!#Dw+!s8$Q!t4,5f|O3Q6B!tH%!tS$!s/$!tE2K!tEBQ5\!tF$S6u!tI6!#P2'8!#@a$!#P5%p+01AQ10!w$/9!#Gf310f1!#>Y$3!tb4G!tb:6uQ!#?R86W!#@}%v!ws5!v?-PQ6E!#GuD!u8%C!tk:!#Vz;!tk11Q!tZ9!#HW&!t6+!#C;%!u{5MO2S6wO2S6x!t<C!u?+!#Cu&!tB'S6y!#Hb%!t:%O2g02g1Q6xQ6yQ5{Q5vQ6w!#j0$Q5RO2!#JB%6MQ6NQ!#I,$O3O4f9!}V-9!}b6!#I+9f6!#IXLO4!#]w&!#[Z9gO3!#Y?%zO!#[C?lO3S6{Q!#ZS4Q66O2eQ5ug01AEQ5W!#De$O3O6Q!#`$$8Q!#`$$S6|g02gK!s7'6f>f5O6!tp31=Q1:!#ry%vO2Q5RO3Q!tm41!#_m+!#sR-!xJ$}O!#_6'6{!yW1!{D,1!#_|'6}!#Er&O!#_v92Q6!~Y$5O2S6~O2e!$gx$BeS70Q1;fwfvO2fxf2!wV$5Q!sJ$!zV%!|2%!#3Q$fHfIO=!s2$K!s+$L!s+$M!u5$:!uo%f<Q4DQ19!$]s$!#DT'5M!%6=$!#nV&!sJ%2!%mu$O!#pG2?O1fRO!#nY&!sR%3f2!sR$!#3W$!s<'4f!t2$:!se0AO1fT!se'!$_?&Y1l!t|$Yf0f?f2!#sZ1@O1fS!sY+?!t645f4!t6+!uE%UO1Q1w!#k;%Yf2f@f!#tW%!sF%T!ue-f@!#vA,!sy'6f5O3S71!s|$!#E},w!x4&0Q4t!#F>11\!sv&5O2S72O1S73O1S74O2!sP0gQ1WQ!sF%!%o8+2S76O2Q2RQ!#~[%aQ11f!|w%C!s4%!#xQ$hoQ1a!$bp%!$Eg$B!sK'!t/'!#Fz+74Q76g02iMS77Q!#Fo%!s%%W!s%$!t1-!s1,2S!#Ku+0O1!uh&CQ73Q76Q!so%!sr,\!sr+Q1g!$Zf,!s\&g02j2Q72Q75!s|&75O2O<O<O<!#L;2UO2S78!#G4$fyO2S79!#L8-78O1S7:!s1$9O1S7;O3S7<!#L8B78Q7:!tJ':O2Q79Q7;!s7';O2O<fHO4Q7<!#L89fzO2S7=O2S7>Q1[Q7=!#L5$7!#cG&!xu07=O1S7@O2S7AQ1aQ7@!#L5$7BO2S7CQ2QQ7>Q7?Q7AQ7B!#L5K7=!sp$!u'%!t+$D!#L5:!sQ%7D!#L50fO4Q7C!$:q2{O2O2S7E!#Jo-7E!#K9-9fDO2S7F!sH0F!sH/:f}O2S7G!sH0G!#K}0ZO2S7H!sH0H!t41;O2S7I!sH0I!sH$!$,-W!$JW-!#KlD!$1c'47!%,<,!$[6E`!~81f!$eY,O!#Jh/!$,o,f=O2!#Zm$!#J&$!#Iy$!#IpFO4!#3y2!x8$71!#{@$efAf4O6!sJ7fA!sI%!#}L1Df}f0O3S7JQ3HQ6CQ1Of~!#}E7WO2S7KO1S7LO2S7M!sa&!#}K5Ef~!#}K&6=Q1Op+01@!#}G7X!tb%!sX&6f0!#<r?!%VH%!%1?$!#{N%2!#{N&!#sD7g02jVS7NQ5Pf?g02k3S7OfY!#9j$O6!tg%!#=J+P!#=J&fEO3!#A~%!#Bv+7PQ7P!#~Z%7P!#~Z,B!#~Z%l5!v_+!uc$!vB'Q6CfWfCfFfEg02m\f}fQO2f!$w$$!wh-!#_X$7Q!s;$af0Q1c!tM&!$uY,7K!}$&{O2S7!$,0+7L!|?$RO1S7SO3S7T!#5lCKQ7!%?7&7LO2Q7RQ7!#8G&7SO2O<fJO4Q7T!#5l:|O2S7UO2S7VQ1[Q7U!#5l%W!#5l7UO1S7XO2S7YQ1aQ7X!#5l%!~w$[Q2QQ7VQ7WQ7YQ7Z!#5lLU!sp$!u'%!t+$\!#5l;!sQ$7\!#5l0hO4Q7[!#5l2}!#5l$]!#4</]!#5J0~O2S7^!sH0^!#5J0[O2S7_!sH0_!sH$5IQ!$9a5!#If%!~{$iO!$9dK7Q!$9d$Q5MfW!$+z$f3f1O@!yT&!$fA/7J!|r;7F!|k31!|k@Q!|f%>Q7OfX!|a'f~!|^->!|^+D!|^5O!$f~%g01@kS7`Q1C!s%$!#Hp$DQ!#rk$@O1Q1FQ1C!t/%Q1<Q3D!$-K/!$/T,p+01Cf3O3!vg$!u3%!#G[%4S7aO3Q70Q1;!#O%'AO2!sY$Q5sf3O1f2f1O5!#7Z,R!s+$Pi2Z3eff!s3$Z!vP$!$/u/!sz+A!u#%2S7b!t1$!#H~&S7cQ1oQ5c!#Vj+5cQ5sf0O1f4O3S7d!u=4Ef5!u=%DQ5`Q5cf0f3f2O4S7e!vc+Z!#9W/!t{&!s+$QQ1<g00AgS7f!t%4@f0O3f~g01EBS7g!xY$!$=-$!uM1c!wR-}f2O!%P'%1|f!$6v$7h!tL;!#7M$O2i2[2x8!tz$[Q1K!#SJ&DQ1Ef~O!&7F+!x@ABQ1K!v&%AQ7aO3S7iQ70Q!w'&!x&B!w{%S7j!w~>@f~!xw%A!wx,k!wx0!wg6D!td+CQ!wZIS7l!sr$!wX1f~!$7H$}Q!wQ+S7mO1S7n!t~3kQ!w9=S7oO2S7pO2S7qO2fwQ5{Q7jQ7q!v|27i!~l+1<Q3FfI!u:$!$8n$!#<k>JO2S7r!#5m$s!#<qL!#3+%DQ7Of^!#<g-E!#r98D!#;K$t!#3A'J!#3A$S7u!#3D-!u~%S7v!u'AI!zG%S7w!#5-SCQ7Of]!u$/D!#]S0!tn&I!tn'x!tn/Q3FfJ!s[$f!x@$y!$1h%7y!u#AK!#@q43!t|GEQ7Of_!t|/F!v~9E!#dR$!u3&K!#7>4!tw%f5f0O1f!#g$-120!#[B,!#9K+7v!zA$F!$?:&f4!#4Y$!$Y4$!uc-!wK0!sR&5f4f3O4Q!v\2!s]0s!s]56f5f4O4Q!y'/!~/,D!{9$!~2%EQ5sf6O1!sW$5!#}>'!w?4LO2S7z!wB2!t<&8f7f6O4!wNGFQ7Of`!wN/G!yL-!#zO&0fL!w?,!t]&!#}o&!t]%M!xv4!tZ&9f8f7!tZ/!#}{6!tZ%GQ7Ofaf1!tZ,H!y&9G!}&%{!#~%&fM!tl'!vr,H!sO&p+01IQ5sf:O1f9f8!vr$1<Q!#~:&!u5%O!u5;<f;f:!u50Y!u5;JQ7Ofd!$Og$!u5%K!u59J!u5%|!#~L&fP!u5'g01GcQ3D!$%T1!#|p$7}!tH;KQ7Ofe!&Ip$O6S7~f<p+01L!$%a:K!tO$80!tO&5fQO3O4S81f0O!$<t&!tS$7~!#jj-!s{%!#o=0;Q8!#s8'!s^'>!u306!#Do$!u09LQ7Off!&G6$!$&&$!t;'=p+01M!t;1<!uE9L!#3%,6f!$&8+!xz+M!sL&p+01NQ5sf?O1f>f=!xz%!u&$!$'y08!w7$8!u,<NQ7Ofhf8!u,+3X!y5&!si+9!si%3!si;OQ7Ofi!&Dk$O6Q3D!uq,Ap!#wE$S84!ut/@!ut9P!ut-:fV!ut%S85!uw/Q!sO&S8!zV$RQ5sf1O1fBfA!#?k+0!#D\%!tS%@!sY%!wF0?!tP9O!ye%7!tS&9fU!wI+1<Q84Q85Q70Q!tJ,!vG0;!vG%8!vG;QQ7Ofkf;!w2&!u'&!#rv'Cp+01S!#rv-T!#rv1D!u+9!%N0$89!u+&>fZ!{k%:!#3L-U!sP&S8!s5$V!u33?!{C?UQ7Ofo!#f|$O6O1S8<f1fE!w80P!tx/C!tx9S!tx%=!tx&=fY!v~%!#sm-8:!#DV-!t|'8!}i$Vf0O5!t<$!#ru0!uS$UO3S8>!$Ra/Z!#mz$!#Ip,!uj0>!ww%?!um;TQ7Ofnf>!um,@Q!$S:1Q8!$B+,O2S8AO2S8B!#?Q@[!#AR%8C!ti,8<!#qA$8D!t+/!vd8U!vd%E!vd&?f[!x^%!#?^,!sC+0!sC'GO!#om,S8HO2S8I!#uE-UO2g02oBQ8BQ8IQ7`Q2SQ8Hf>Q!$PW%!$7>+>O2Q1[f>!uE&ZO2S8J!#68,5cQ8@Q5fQ8?O1S8KO3S8L!vS28:O3S8MO2f:Q5{Q8LQ8MQ!$A&$8K!$@i08:O2O4!#v\&!}@$>!#sY4!yv&S8N!xc%8AO!#s_F!{}+!#<#'<Q!wJ1!vv9Q8OO!#sc7e!}&,T!tb&!v}$Q8@!s-&:O5efD!#x:,D!#xrMA!#xr;0!sR,i2\2HspB212\!sR$!s+%!$,v20!$,vG0!$,v-!sx%2!sR'!s~%!#ub-ZQ5{Q7lQ7p!#M[4!#79'!v0$BO3S8P!wL,@O2!x;$!#zl$!$]L,4!}'%!$-#6!$\\,5!|N$!#43-3!#JT0r!wt5!u@$0S8Q!#U|<5O3!#Uy4!#Q8'!#Uz+4f3!#ID,Z!$U&-!sO$O3S8R!#8%+E!v9$!uq'DO2S8S!ut98!ut&AO2S8T!uw>9!#3G%U!uz/!$H=,7{!uz@V!uz=9O3S8W!u}4I!%dS$8Xp!#F_$!v$&2f7!v$1!#8s0!uj'C!x];7!ug&;O2S8Y!ug>8!ug&Z!ug/6!#Ik0!ug>[!#3J/8S!#3=%Y!#3=KEO2S8\!#3=,!tW?!#3<&\!#3<4!w?0!w-%!vr2!s3$!vu3f0!u4-\!u4&T!#7''!#5n-FO2S8]!#;S0f9!w-&D!tP2!xi0;!{e6K!{e+J!to/Jf9!to1S8^!{k&!tY-H!$+#&!tV+<!tV&GO2g00^]S8_!t^=>!t^6N!t^+M!t^/Mf<!t^1Q4qQ1:fQQ1:Q5!$'L$0f1!$#[%FfEO3S8`fD!$$:%:Q8`!tx%!s]$!sM&GfFO!$$}$2Q19p-0f0g00]HS8aQ2fn10112Y0002!s%$!#73%]1!t<%]Q1SQ5Rf0O6Q8aQ8_Q8af0O2S8b!#6R$i2^4Hnil!s4$^!u0&T!s+$^!#8h10!$T6C!zw48]!zj-!#3+>!zj']!zj9!|%FGO2S8cO!$0<1:!#7I3!$T_9H!#@p$d!tY,c!tY3Q!ys$!tV46o!tA1<!tA4!$Tx,!#Qo'0Q6n!t/,!sy&!#Um/!uQ,JO2S8e!uQ3=Q5fQ6V!$1#&!t;'!#Qm,!#Q['1Q8e!#Ju+!{O;?!{O6O!{O+N!{O/Nf=!~x7!#Un/!u6,L!u1%!u3/@!u3$Y!u33!$Tq9N!#Ne,4!s~,MO2!#MC-!t$%AQ5fQ7}!t$3!#N=,!#N''5!sq,N!sq'!v==C!v=6S!v=+R!v=/RfA!#=065cfCQ5f!#J++7O!#}b$!$E8'fQ82!#kc%!#LH7!#L6'!v|-R!u1%S8f!u4?2!u46W!#<<%gp!#N]$!u7,VfE!#<?;!$cN/B!ww9R!ww-8!ty,Q!w++!#N<-f!s1+!u4;!v7$8!vG%FQ!t~81!t~3012RQ7`!sw=!wL+!%BC$8h!t-'!vB0V!xP+U!t?/U!wZ-!#Rd&:Q8N!wP%i!t[/Q5VQ!#Wq<SQ7Ofm!#Wq&S8j!#Pt%!ty$Q8j!us&3O1S8k!tn6U!tn+T!tn%Q8j!s4%8f!w0$!#LO%k!$+<,!#lz$[!se$!#lzD!#?U'!#ltQVQ7Ofp!#dL-W!yC9V!#ht/!#@<$!v^,NO2S8l!#jp%!tw/8CQ!#lUR!#VS%!ta-VQ8GO4S8mO!#l>1\!ym'3!#n<%8nQ8lQ3Ff]!uA$f2!s@'fG!|o$0!#j\E8n!#j\-5c!y1$h!#UbA:!y1'o!x^%8iO4S8p!#S5%!v&6!t&-8!v$B;!v$/!#Q%4;!#Q%&4Q!v@/!#SF$1!#TO/!&xR$f:Q!#TE&!t],8p!wb&!u8'!|I6!#\/$O4S8qO3f6Q2U!se,q!#T:%!#Gm$SO4O4fC!#R&A!#P|>!#QJe0!$XB20!$XBO!t@9!$Hn/Q5{Q7nQ7oQ7m!}o2Fp!#}o&!}oA!&aL$2S8r!}rTAQ7Of[!|7/!#879A!}r0G!x3'sO!#sk3S8t!t}AF!t}'u!~6T@Q7OfZ!t}/A!#Ly,R!tn+F!tn'v!~M3G!s[$f1O3S8w!#3s%8w!u#AHO!#weXBQ7Of\!t|/!#=x,6S!t|+H!#5`4!#3x%2!#wVK8t!#3x'!$#Y%!#wP3!w60!sL'Q!vA2!sW0r!sW8!xb-Q8a!#GP'!#xW0!sT'!#xQ$Q!#Fu0!$#X$!sU7!#uWE!$#[%!#uW,!$#[,!$#I'1!$#I&O3!ts%!#F4,!#x`4!tM5!#to;!#v~%!#to,H!#LP54!#vl,4q!t64!s6'!s-$p-0f0Q8aQ2fi2_1m!#OP$F00023012C12_12R!x`&!#ON$!tu'!#uD<HQ7Ofb!#uD&p!#x-$!#75'!#Ll&5fN!tu%!#PF'b!#_h3T!#`htQ7neQ!#`Q68PQ8!$d''DQ1}f3!$3h,3O1O2f0Q!#^'38V!sZ01!sZ-1O1!#FS/PQ8[!$3y,}p+01F!sV,!s5&fXfYO4!uu&!#8,_!#h'%4O4i2`5Hcha!&MP$`i2a4Hbs!&,Y$a!s+$L!s+$!$ZD$!$ZJ/i2b3bs!%47$bi2c2b!t>%c!t^&!#Uq%102!w<%?!$Y$$4f3!$mo%M!s+$Yi2d2CA!s2$d!t:'212Li2e4Him!&Q>$ei2f6Hcnt3!#<v$fi2g3Hs!sC%g!s+$0i2h1i!s1$hi2i2Hw!t]$ii2j4Hfd!$ZR$j!#VT<i2k1!ui%ki2l4Hleq!s4$li2m5Hlen!#W>$mi2n3Ho!$o#$n!wB?!sp%o2Hh!sR$oi2p5Hmin!'KI$pi2q5Hbuf!%/f$qi2r4H!'Kf&r!xBH2!#>cBi2s6Hioto!%1z$s!#j_'!s|:i2t4Hrom!s4$t!tRCi2u4Htot!s4$u!sTEv4Hcn!sT%v!tXEw3Ha!#7w$w!sSEx3Ha!s3%x!tVEy3Hfd!s3$y!sSEz4Hsvc!s4$z!tVE{4!x?+{i2|2!t6&|i2}2m!&,|$}i2~2m!sJ%~o").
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
  intros addr len prot flags fd off eff m Hdecl. unfold mmap_safe_b, check_mmap.
  destruct (mmap_noreserve_b flags); [discriminate|]. cbn [negb andb].
  destruct (mmap_off_aligned_b off); cbn [negb].
  2:{ intros _. apply check_ret_only_no_unmodeled. }
  destruct (mmap_anon_b flags); cbn [negb]; [|discriminate].
  destruct (w_is0 len).
  { intros ->. apply check_ret_only_no_unmodeled. }
  destruct (mmap_modeled_b prot flags off) eqn:Emod;
    [rewrite (Hdecl (or_introl eq_refl)); cbv iota beta; intros _; no_unm|].
  destruct (mmap_noaccess_b prot flags off) eqn:Enoa;
    [rewrite (Hdecl (or_intror eq_refl)); cbv iota beta; intros _; no_unm|].
  assert (Hfixed : forall X Y Z : check_result,
    X <> CheckUnmodeled -> Y <> CheckUnmodeled -> Z <> CheckUnmodeled ->
    (let nZ := page_round_up_Z (bv_unsigned len) in
     let n := Z_to_bv 64 nZ in
     if two_pow_64 <=? bv_unsigned addr + nZ then true
     else if negb (bv_unsigned addr + nZ <=? alloc_top (m_vmmaps m)) then false
     else if negb (bv_unsigned addr mod page_size =? 0) then true
     else if negb (0 <? bv_unsigned addr) then false
     else region_free (vm_reserved (m_vmmaps m)) addr n && map_contains (vm_maps (m_vmmaps m)) addr n
          || region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) addr n
          || region_free (vm_reserved (m_vmmaps m)) addr n) = true ->
    (let nZ := page_round_up_Z (bv_unsigned len) in
     if two_pow_64 <=? bv_unsigned addr + nZ then check_mmap_fixed_overflow addr nZ eff m
     else if negb (bv_unsigned addr + nZ <=? alloc_top (m_vmmaps m)) then CheckUnmodeled
     else if negb (bv_unsigned addr mod page_size =? 0) then check_ret_only eff (errno_ret EINVAL) m []
     else if negb (0 <? bv_unsigned addr) then CheckUnmodeled
     else let n := Z_to_bv 64 nZ in
          if region_free (vm_reserved (m_vmmaps m)) addr n && map_contains (vm_maps (m_vmmaps m)) addr n then X
          else if region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) addr n then Y
          else if region_free (vm_reserved (m_vmmaps m)) addr n then Z
          else CheckUnmodeled) <> CheckUnmodeled).
  { intros X Y Z HX HY HZ. cbv zeta.
    destruct (two_pow_64 <=? _); [intros _; apply check_mmap_fixed_overflow_no_unmodeled|].
    destruct (negb (_ <=? alloc_top _)); [discriminate|].
    destruct (negb (bv_unsigned addr mod page_size =? 0)); [intros _; apply check_ret_only_no_unmodeled|].
    destruct (negb (0 <? bv_unsigned addr)); [discriminate|].
    destruct (region_free (vm_reserved (m_vmmaps m)) addr _ && map_contains _ _ _); [intros _; exact HX|].
    destruct (region_free (vm_reserved (m_vmmaps m) ++ _) addr _); [intros _; exact HY|].
    cbn [orb]. intros ->. exact HZ. }
  destruct (mmap_fixed_noaccess_b prot flags off); [|discriminate].
  apply Hfixed; no_unm.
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "##R<p%1p'2g02o\S10g00eIS11g01;WS12Q11g0000S13g00o;S14O1Q10p-0f4g00]HS15Q!s%4g00]eS16g004SS17g004mS18g0314S19g009CS1:g001SS1;g0021S1<Q!s%1g002VS1=O1O1O1S1>!s/%O1S1?f0O2O1g00\hS1@O3S1AQ16Q16i201ni212fdi224bufsi234pathi243bufi255counti263reqi274codei284addri293leni2:4proti2;5flagsn01120000;20121122101233!s3%412510121!sC&60010127101264012812912:12!se$81293!s<,g01BeS1Bf5f4f3f2f1O5Q10!w1&0Q!w+7!uf$!ul&!tj~:Q1Bf1f7f6f5f4O5g00<=S1Cg0329S1Df8f6O2Q1CQ17Q13Q14O1f5g00;]S1E!s5$O3!sB%g000Pg0010S1FQ1?!x/$n\O2S1GO1S1Hg033RS1If7O1Q1EQ!s=%JO3O2O2i2<1HpB112<i2=2Hn!s2$=f6g003;S1K!tL$3Q1FQ1;Q!yD'S1LO1!vL$Bg01Jd!vz$2f:f9f8f7!uE$^]S1M!u7$Df;f9!uC48Q!u>1HQ1If:O1Q!th'f1O2S1NpB012<!s+$=!s+$2!s+$1f1f0O2Q1L!tU'34Lf1O1f8!vt%O5Q!tN+9f7!tN46!tN78!tN-S1O!tQ%P!tQ43f0O1Q1K!s%'!tO&5d!y|&3f<f;f:f9!tS/=f;!tS4:!tS7<!u{2!tM45!s+$4!u~&2!v$$3!tW/7<!v$3!u:51!u:/!s^&8T!x73Q!wG66!wG1!sb%0gX!{2%f3!uk/7f5!uk44!uk76!uk>!tq/9l!xS6Of0!vE67!uX+6!sb%;DS1Q!se3KQ11Q12!s+$!to%!t}$BQ1Qf4O1!x@%f0O5Q17g03<\S1Rg03=fS1SQ1:Q1?f5O2S1Tf3f4O3g03>kS1U!vg%S1VO3pB1000S1W!ud$RQ!s^+4O2S1Xf2f3O3Q1U!vo%S1YO3!tN&5O1!#4h+S1Z!sp%Q1Z!sp36O2S1[f4f5!sp%3f!{#$\!tK'g03@!#5['f0O5f1n20010!s#$!#5;$000i2>3evs!v\$>i2?3mo'!s3$?i2@3eff!s3$@i2A2mo!s2$A!y$%!ve9WpB112>!s+$?!s+$@!s+$A!s+$6f0f3!z$'f1O6!uK33O2S1]f9f:!uK%8f7O2!w$$ATQ1Xf:f;!sc$0O6pB212<i2B2H0!s2$B!zt5!}j2KQ1A!y,%C5S1^!w-+4f>f=f<f;!y3&!s%+!uU47Q18Q19Q1XO1Q!#;u$_!yR'^!yy+4!#9r-7Q!yS$DMS1`!u\&9O2S1a!s3&8O2S1b!s3&7O2S1cQ1[!s6%g02A@Q1=O!yn$d!s;'09iO2S1e!xk$8Q!xb,S1f!vp'`Q1bQ!sq&TQ1dQ1e!zl$8Q1V!z'&^!wN&6O4!#;u&O5S1g!z1'g!sr-!tl$:O2Q1a!t#'!sy$5f6O8Q1U!~c$2!z:-ES!v,'!zB-9f1n211!zB$1!zB,pB!s+&!yP$0!yP$0!yP$!z,+;!s+$:!s+$9!s+$8!wqB_Q1f!t\%!zQ@;!s+$:!s+$9!s+$8f0!u,+@f?!y2$2f1O:!v,-!vs%XQ1]!u~&?f@!u~%>f=!zp&G3!wF-X!sN&@fA!sy$3f0O<!{%%!z{:!uh6!vf+4!ul'!#5<%HUS1h!#7n4!v8:!zm%hf5f4O2!#5C/!zi%ImS1i!u/%!yI$4Q!#5%-j!u}'i!uO%f2f3O4Q!#4q'h!{i$2!#4s-k!yh'k!sb-cQ!#4l%4Q!#4c/K5!yI06!#4e8!yC@!y72!uw4j!y$@!xt,4f!#=l'f1O7!u3-XQ1]f;f<O4Q1Uf:f9!xb&LW!v3&<f=!s_$0O7!xT@!xH'!#<G%K!xG2N;S1l!#?H6K!xLBl!#E<%3!xN6OSS1m!zZ+!xQ$5!xQ0n!u`'m!z}+!xT$5!xT,l!#5A%3!xV/o!xV'o!sg-b!xY-5!xY1Pa!~~27!~~<!x[=!~r;!v74n!xd@!~`3!te%!#8f%f1O8!uI-!~Y&f=f>O5Q1Uf<f;!xo&RE!vQ,>f?!se$0O8!xr@!~B1!#Cb%!#KO%10;21!#KO%112331!#KO+1121!sC&601111271112641!#KO/!s4&3!s<,!z+%!tV4!w$;0o").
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
