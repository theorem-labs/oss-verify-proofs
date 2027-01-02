(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Nodes.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 833 of its 2631 lines of code are new or changed and 53 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITreeFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Export RelSpec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Export RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Nodes () := KReplay.lz_vm "#%REI47Corelib4Init9Datatypes4list00!sF=prod00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3I!t6=Z00I4ELinuxProcessSemantics?!s<25State9ProcInpu!uy55Logic2eq!v;?bool00C!tBPAin_channel_readerK!t-A1C!th78eq_ind_r!uhQ7FdEntry!wv/!y%82K!y%A1C!y%@7Z_to_bv!y+>Z01K!u2Y1!s|@2!uPB1!xX83and!xY>6option!x[S9fd_lookupK!t$C1C56Stdlib6ZArith6BinInt1Z2lt!w3A;bv_unsigned!|RG1!u;K2Fs4path!wnZ2!zx83not!tON9fs!va&!wAQ4m_fs!sYQ:init_model!wuD2!v2Z3!s^Z4!s^Z5!uyQ5m_tidC6!sZI3Sys6Kernel4Fork@PID_MAX_ENVELOPE!#75QSock!s0$00!ueZ7!s^Z8!s^Z9!s^Z:!#3NQm_vm_lazy!#9cQ!s^$materialized!wXStreamEnd!wX\;!t@Q:EventfdCtx!tA\<!s^Z=!tyQ8AnonFil!zl]>!x<Q@m!#>x1!#6EM2F!#5cQ5in_fsK!#AL:!#?|86!#?|$K!#<P;!#9q;5Riscv7Prelude6bv_eqb!#8uN!sX%_eq!#=Z;:comparison!#A5=!sL/2!#ByA2!#?175False!#E$94True!tM4!sB/!vx99!s{$_ind!yJTtid_!#:x+!seQ?m_fs!sd\5m_fds!u#Tfd!tA099OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Nodes4minv!~IK>!zV$!sE+=machine_state!#K6R5Model00!uIt7at_nodeK!vJtnode06!x1Q8m_halted!u^t:node_factsC:!vbsPerNode9!t,$_det!#7|P=SyscallEffect01!#NWQMemCopy!#KJ=3nat!z0Teven!s\OMonad7outcom!{FT!uy20!#Iv8iff!yfMpecs<s!s}%_spec!saK3Run9sys_input!#FPZDset_tid_address!tQ&!#Mz'Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#Nj$K!w~Y1!tq??eq_proper_proxy!}\n7RelSpec?!wx/_96!~gtE!w^'known_!un&!t5oITree4resp!#[`9x!#7nu4eff!#VaQ8with_ti!#6kt5strip!#D09x01!t?t>!t?$_mk!#3F$!uGunste!#VEK!#>81>ms_svc_pending!}OZ2!|{v!{r+fresh!{rv!t7'6Ok_inj!#<h{=minv_!{6'!#@Zy!#a582or!~,waregK!#jZC!#a1<6of_natC!#>Q:6length!uI3Peano2le!#LU=3na!#fc>!sE$!#bq>eC4!sB&5Lists4List6concat!#4oP<MAX_RW_COUNT!}SZ6ms_rom!x/j6Common8PropExec7seg!t,$!v,;3add!sC=mu!#L2n3Mem8bytes_!w0M!vM6mem!{Vt;iovec_!tl$I!y667Forall2!#DH3!z7-snd!sC=fst!#4+s8!#4+%3=iovs_ok_of!vy$!u6&9micromega;Zify!#B,%7rew_iff!sMB9and!#D+$!sOB5mkrel!y[34Znat5Nat2Z6inj_le!sH>9is_nonneg!zJ<>pow_po!sND3pow!sC<:pow!sgC7!#Y<$eI!ul5:ZM!uw,!s\$!x4$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#x`<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op203!spE1K!urA1!t8I5!t8E7!wK<8B!uq&C!yt@CZ!sT$Checker_sound!sXA=!sX0C!z0<4fin!#H>t6iov_ok!#7zY<ms_read_byte!#<pP9TASK_SIZE!#=k6>!#7[%_!#?R$!umt8std_chanC5!#TRL7!#Vh%5w_is!#WLQ<!sb&!$+#%!#UqN2Fs9ReadWrite;writev!#Ui$!u2V4fd32!wpQ6in_arg!#T`~spec_66!#WPD;reflexivity!sTE=iff_R!sX&e!vMW7fd32_id!#\C77iff_sym!#;e=7inj_iff!#6{E6!#4sH!#R`n6M!zZ%!$'N&_litK!#4[?!#<'/!#8/D5Psatz!uQF!sO&4!#7H=3Pol!$0TA3!t6K2!u\N!#<#F5!#4Otin_a2_si!t$y1!t$|0_si!$2X@4BvWf!#Q4<modulo!sF<9mod_smallK!#;q;1t!xy8!sD,!xBG3!#7J[8iovcnt32!$#lQiov_import!$7YR=!s]%_iovecs!#8,TmemK!tz\1!#Pwq2wa!#P3t!#Qs&_in!{^u!t'%!t$vF!xF0_!t6+!z|5!#O=-;!#P5%_rev!#5hJ5!sOK7!#GkD!#IHE!#6/t>wa!$?6'_!#hgu9!|5%!#66v!#UZ$total!#HYM!}?,!sb&!#39Qgather!#39&!uJs@!t,0!uMT!{_2accesse!tuu!#|f+!#avQwith_copyins!#G@uH!#I]%chan_zero!#k$'!#A6'!#MD$7ListDef3map!#7iP!#}<%2!sx;6firstnK!#i0:!#qAtB!#qA$!vy0!tL78!#52$fl!#]uDapp!#Hl=8inj_succ!#a3<ap!$I9QCiov_prefix!zuw!y7'C!y7/!#z$u!#;|$minv!$UG8!xv,2!#A^OMm4Mmap>mmap!$6%$ed_b!siW?!si$no!w'%!sjY@place_declin!tW$!xZP8m_kern!$9XR8m_vmmap!#C/Q?page_round_up_Z!ugX!vS&reserve_b!{`<4and!sD>neg!w8XB!tO$off_al!#=B$!smX;!sm$anon!sfYA!sf$plain!sl^E!sl$fixed!zG/!#iW;le!ywR:two_pow_64!#_DQ!~4%top!t\=!$F&M!s{&!z?$size!uY>t!yK=3or!t@R;region_fre!#b=Q;vm_!{K&!$ESQ<map_contain!}XR7vm_mapsI!ybJ6Checks3Sys!$Jc&<check_resul!#a^M!sp6>!sp't_onl!$T2Q9errno_r!#ANR6EINVALK!uwk3!tMQ5EBADF!vS^<!un+_in!#4G\!sl$s!u|l1!spl2!#d3J!sp&9Placement>linux_!#;w$i!#VbRkb_thp!voWH!#:P2acked_ok!xT^:listNN_eq!#93Xwith_!tf$backing!#4JQ!sf$!#>A$!#I&P6VmMaps!$j'L!#5c+!#:>&!#5cQvm_start_br!#O%Q6vm!s[U8vm_limit!tuU!wV&s!#8wQ:vm!$Tf$spC7!yhT!y%'I!|t%!#>N,overflow!ywWC!yw,destroyed!snWI!t^-!so+_next!#@|W!td,rep!~v'!w4Q=maps_subtrac!tTXM!#BR6span!uN\?!sx-rw!#D8XG!sj2udget!#4SM3!#GI3!sr+!uM[L!sm1!vA$!tf`G!sw6!tk[I!#7|'!#9G$!#Gd,!#?VQEXIST!|sX!tQ2!xiO!#9J5K!#BM0_no_un!#R?%!#3_]V!#3_;!t01!#UQtmap_safe_b!u5^:!u5,I!tqs!$GA$!$bvuvm!#GXU;eff!#]L&!$I|y2!s~z3!s~z4!s~z5!s~z7!s~z8!|O^9!|O%!#B#M3RunDspurious_refusal_cf!$17j2FO6FOCore@!sB0!t0m!v^,:pure!$d;%!t&s=nstep_brk_iff!t,t?!x#+_shap!$oLz9!#vGt!v6%mmap!v7x@!#:p,!v8~0:!}+^!#S;%munmap!uxu!w$&!t+$!w&xB!u6/!w+~e0;!w+Y8Mprotect!#]<%m!s5&!v$u!w2&!t-&!w4xD!u:1!w6~e0<!s~z=!s~z>!s~z?!s~z@!s~zA!s~zB".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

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

(** R1: the prefix an append cut at lps's size cap copies ([RelSpecF.append_cut]). *)
Lemma bytes_in_firstn : forall mp a bs k, bytes_in mp a bs -> bytes_in mp a (firstn k bs).
Proof.
  intros mp a bs k (Ha & Hl & H). pose proof (firstn_le_length k bs).
  split; [lia|]. split; [rewrite length_firstn; lia|].
  intros i Hi. rewrite length_firstn in Hi. rewrite (H i) by lia.
  rewrite <- (firstn_skipn k bs) at 1. rewrite nth_error_app1 by (rewrite length_firstn; lia). reflexivity.
Qed.

(* LPS read_cstr_aux tests access_okb a 1 at EVERY byte (State.v l.1551-1566),
   so both lemmas take the TASK_SIZE bound; the two texts are the simdjson source's (projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v l.139-180)
   verbatim. *)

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
| NMprotect (addr len prot : Z)
| NOpenF (path : list byte) (fl : Z)
| NWriteF (fd : Z) (bs : list byte)
| NLseek (fd off whence : Z)
| NFcntl (fd : Z)
| NUnlinkat (path : list byte) (rmdir : bool)
| NCloseNeg
(* [NWriteR fd n]: write(fd, buf, n) that lps refuses from the fd entry
   and the count alone, before it reads a byte (EBADF; an append fd's EINVAL position or EFBIG cap): no bytes, so
   no buffer contents and no mapping are needed (gzclose_w's retry on a stale buffer).  Last
   in the type, so proofs with one bullet per constructor gain one bullet at the end. *)
| NWriteR (fd n : Z).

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
  | NOpenF path fl =>
      ms_svc_pending ms = Some (Z_to_bv 64 56) /\
      areg ms 10 = Z_to_bv 64 (-100) /\
      areg ms 12 = Z_to_bv 64 fl /\
      ~ In (Z_to_bv 8 0) path /\
      ms_rom ms = seg_rom segs /\
      bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]) /\
      (* the NOpen arm conjunct above (in the linux-process-semantics model, read_cstr_aux tests access_okb at every byte),
         APPENDED here too *)
      bv_unsigned (areg ms 11) + Z.of_nat (length path) < 0x800000000000
  | NWriteF fd bs =>
      ms_svc_pending ms = Some (Z_to_bv 64 64) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 12 = Z_to_bv 64 (Z.of_nat (length bs)) /\
      (1 <= length bs)%nat /\ Z.of_nat (length bs) <= MAX_RW_COUNT /\
      ms_rom ms = seg_rom segs /\
      exists buf, areg ms 11 = Z_to_bv 64 buf /\
        0 <= buf /\ buf + Z.of_nat (length bs) <= 0x800000000000 /\
        bytes_at segs (ms_mem ms) buf bs
  | NLseek fd off whence =>
      ms_svc_pending ms = Some (Z_to_bv 64 62) /\
      3 <= fd < 2^32 /\ 0 <= whence <= 2 /\
      areg ms 10 = Z_to_bv 64 fd /\ areg ms 11 = Z_to_bv 64 off /\ areg ms 12 = Z_to_bv 64 whence
  | NFcntl fd =>
      ms_svc_pending ms = Some (Z_to_bv 64 25) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\ areg ms 11 = F_SETFD
  | NUnlinkat path rmdir =>
      ms_svc_pending ms = Some (Z_to_bv 64 35) /\
      areg ms 10 = Z_to_bv 64 (-100) /\
      areg ms 12 = Z_to_bv 64 (if rmdir then AT_REMOVEDIR else 0) /\
      ~ In (Z_to_bv 8 0) path /\
      ms_rom ms = seg_rom segs /\
      bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]) /\
      (* as the NOpen arm (the linux-process-semantics model's read_cstr_aux), APPENDED *)
      bv_unsigned (areg ms 11) + Z.of_nat (length path) < 0x800000000000
  | NCloseNeg =>
      ms_svc_pending ms = Some (Z_to_bv 64 57) /\
      areg ms 10 = Z_to_bv 64 (-1)
  | NWriteR fd n =>
      ms_svc_pending ms = Some (Z_to_bv 64 64) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 12 = Z_to_bv 64 n /\
      1 <= n <= MAX_RW_COUNT /\
      exists buf, areg ms 11 = Z_to_bv 64 buf /\ 0 <= buf /\ buf + n <= 0x800000000000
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

(** the bytes an append of [bs] delivers on a file of [data] bytes, below the
    size cap: all of them, or the prefix that ends at the cap ([ReadWrite.append_count] at the count |bs|). *)
(* the linux-process-semantics model has no append size cap, so an append delivers ALL of [bs]; the name stays so the
   statements that use it keep their text. *)
Definition append_cut (data bs : list byte) : list byte := bs.

Lemma append_cut_fits : forall data bs,
  (Z.of_nat (length data) + Z.of_nat (length bs) <= append_max_bytes)%Z -> append_cut data bs = bs.
Proof. intros data bs H. reflexivity. Qed.

Lemma append_cut_nonempty : forall data bs,
  length bs <> 0%nat -> length (append_cut data bs) <> 0%nat.
Proof. intros data bs Hne. exact Hne. Qed.

(** gzio: write(fd, buf, |bs|) ([RelSpecF.write_filew_outcome], [RelSpecF.write_filea_outcome]); a closed,
    read-only or directory fd is -EBADF.  R1: an append on a file at lps's size cap
    is -EFBIG, and one that straddles it delivers the prefix that ends there ([RelSpecF.append_cut]); the node
    takes 1 <= |bs| ([at_node]). *)
Definition write_res (fd : Z) (bs : list byte) (mo : Model) (eff : resp) (mo' : Model) : Prop :=
  let k := Z_to_bv 64 fd in
  match fd_lookup (m_fds mo) k with
  | None | Some (FdFile _ _) | Some FdDir => eff = efferr EBADF /\ mo' = mo
  | Some (FdFileW p off) =>
      match fs_lookup (m_fs mo) p with
      | Some data =>
          eff = eff0 (len_word bs) /\
          mo' = with_fds (fd_insert (m_fds mo) k (FdFileW p (off + len_word bs)))
                         (with_fs (fs_set (m_fs mo) p (file_write data off bs)) mo)
      | None => False
      end
  | Some (FdFileA p off) =>
      match fs_lookup (m_fs mo) p with
      | Some data =>
          (* The linux-process-semantics model keeps the append position test and has no -EFBIG *)
          if rw_pos_einvalb off (Z.of_nat (length bs)) then eff = efferr EINVAL /\ mo' = mo
          else eff = eff0 (len_word (append_cut data bs)) /\
               mo' = with_fds (fd_insert (m_fds mo) k (FdFileA p (append_new_pos data (append_cut data bs) off)))
                              (with_fs (fs_set (m_fs mo) p (file_write data (len_word data) (append_cut data bs))) mo)
      | None => False
      end
  | Some _ => False
  end.

(** the errno lps answers an [n]-byte write on [fd] with, when it refuses it from the fd entry
    and the count alone ([write_res]'s refused arms, before any byte is read); [None] when lps would write. *)
Definition wref_errno (fd n : Z) (mo : Model) : option Z :=
  match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
  | None | Some (FdFile _ _) | Some FdDir => Some EBADF
  | Some (FdFileA p off) =>
      match fs_lookup (m_fs mo) p with
      | Some data =>
          (* The linux-process-semantics model refuses an append only by the position test *)
          if rw_pos_einvalb off n then Some EINVAL
          else None
      | None => None
      end
  | Some _ => None
  end.

(** gzio: lseek on a file fd ([RelSpecF.lseek_file_outcome]); a closed fd is -EBADF. *)
Definition lseek_res (fd off whence : Z) (mo : Model) (eff : resp) (mo' : Model) : Prop :=
  let k := Z_to_bv 64 fd in
  match fd_lookup (m_fds mo) k with
  | None => eff = efferr EBADF /\ mo' = mo
  | Some e =>
      match fe_file e with
      | Some (p, cur) =>
          match fs_lookup (m_fs mo) p with
          | Some data =>
              match lseek_base (Z_to_bv 64 whence) cur (len_word data) with
              | Some base =>
                  match lseek_dest base (Z_to_bv 64 off) with
                  | None => eff = efferr EINVAL /\ mo' = mo
                  | Some r => eff = eff0 r /\ mo' = with_fds (fd_insert (m_fds mo) k (fe_at e r)) mo
                  end
              | None => False
              end
          | None => False
          end
      | None => False
      end
  end.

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
      | Some (FdFileW _ _) | Some (FdFileA _ _) => eff = efferr EBADF /\ mo' = mo  (* gzio: write-only fds *)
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
      | Some i => syscall_spec i mo (Ok eff mo' evs) /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff
      | None => False
      end
  | NOpenF path fl => wcreate_res (Z.ldiff fl open_ignored_flags) path mo (Ok eff mo' evs)
  | NWriteF fd bs => evs = [] /\ write_res fd bs mo eff mo'
  | NLseek fd off whence => evs = [] /\ lseek_res fd off whence mo eff mo'
  | NFcntl fd =>
      evs = [] /\ mo' = mo /\
      eff = match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
            | None => efferr EBADF
            | Some _ => eff0 (Z_to_bv 64 0)
            end
  | NUnlinkat path rmdir => unlink_res rmdir path mo (Ok eff mo' evs)
  | NCloseNeg =>
      evs = [] /\
      match fd_lookup (m_fds mo) (Z_to_bv 64 (2^32 - 1)) with
      | None => eff = efferr EBADF /\ mo' = mo
      | Some _ => eff = eff0 (Z_to_bv 64 0) /\ mo' = with_fds (fd_remove (m_fds mo) (Z_to_bv 64 (2^32 - 1))) mo
      end
  | NWriteR fd n => evs = [] /\ mo' = mo /\ exists e, wref_errno fd n mo = Some e /\ eff = efferr e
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
  (* gzio: write-only and append fds, as files are (the source had none) *)
  (forall k p off, fd_lookup (m_fds mo) k = Some (FdFileW p off) -> fs_lookup (m_fs mo) p <> None) /\
  (forall k p off, fd_lookup (m_fds mo) k = Some (FdFileA p off) -> fs_lookup (m_fs mo) p <> None) /\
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#%%ep%1p%2p%3p%4p'2g0000S10g000PS11g0010S12g001SS13g0021S14Q!s%1g002VS15O1O1O1S16!s/%O1S17O1S18Q18O2S19O1S1:Q!s6$Q18g003;S1;g003Yg004SS1<g004mS1=g005MS1>f0O1g006MS1?O3g006mS1@Q10Q11!sj%7KS1AO2S1BO1S1Cg008CS1DQ1Bg008cS1E!t=$Ag009CS1FQ17g009iS1GO2S1Hg00:GS1IQ1HO1S1JO4Q!sd$Q!s_'Q!sZ';?S1KQ!u^$2S1LQ1IQ1LO1S1M!sZ:Q1K!v@$!v8%2S1N!sZ$NO1S1OO4g00;]S1PQ1BO1O3O3O3S1QQ!u:$<=S1RQ!v-$<XS1SQ1A!v#$=:S1Tf0Q1HO2g00>2S1U!t>$JO2S1VO3Q!s]$Q!sX&Q!sS%LO2Q!sN&MO2S1W!sN:N!sN,OO2S1X!sN&!wx%!sT02f!uH$Y!sV'If0!uZ%Z!wm$>TS1[g00?0S1\Q17f2O2S1]Q1Kg00?Z!v2&S1^O2S1_pB1000i201cpB1120i211k!s1$1!tO%g00@?S1`!tW53!t%%a!tW%g00@oS1bf1f0O!s?$c!t^$AgS1d!s`'0Q12Q13Q!zh'S1eO1S1fg00B@S1gg00C5S1hg00ChS1if;f:f9f8f7f6O6O1f2!wC$DaS1jQ!sb%kO3O1S1l!u@'23off!u7$2i231p!s1$3!uH/Q!uC5!u:,ECS1m!u:,nO3Q!t&'!s{%!svRF;S1o!sv,p!svNd!sy:G3S1q!sy,rO3O1!sr=!si%8O1S1sg00GkS1tQ1i!vr%f5f4f3O6S1uO1!t/$8f0O2S1v!z>&[Q1GQ!y^%!yz$wO2S1x!s>$wg00H_S1yO2S1zO2S1{!wJ'41t!tS$4S1|!y\+IhS1}!uL3Y!uL+JbS1~!{1&20O3O1i251s!sn$5!uI18Q1=!v==KZS21!v=+22!sq%61w!sk$6i271i!s1$7!s|1=!s|@LRS23!s|,4!s|%82wr!sl$8i292rd!s2$9!s~1!sx1T!sj%!s~+MJO2S25!x2+1!~}':g00NBS26Q1i!wq,f2O6S27O1Q1PQ19O1S28O3S29!s]'0!xZ%2:g00O:S2;Q!sT+!s>$<O3S2=!vh/g00P:S2>!tx54f3!tx-Q4S2?f2!u6$3O2S2@!uz%:2s!x\%:!wr-!vz0g00QlS2A!xk=RgS2B!xk'C!v'+0!vh1;!sg=S_S2D!sg'E!tg%;1!~f%;!yT2g00TWS2F!x[=UPS2G!x[,H!sv%<2a!sw%<!uY1<!vc%VHS2I!w4$S2JQ1?O3S2KO2!s$Gi2=1lpB012=Q1@g00WGS2Lg00X5S2Mf1O1Q2L!xP'!wf+Q1QQ1HO2Q1VO3S2N!sG9LO2Q1WO3S2O!sG9NO2Q1XO3S2P!y,-!sM2!~\$2QQ1ZO3S2RQ!#90&!wm/S2S!sg'`!sj8!vk$TQ1cO3S2U!wE'fQ1gf4f2O2Q!#7s%2V!#6oR2TQ1nO3S2WQ!scYpO3S2X!scLd!sf3rO3S2YO1S2Z!sb5S2[!se$!#5b%Q!#5]32QQ20O3S2\O1S2]!s\$!#5J%S2^!}c/!tI522O3S2_O1S2`!sY$6!s+$!z\&S2a!se'=!se94O3S2bO1S2!#>@$8!s+$!#4r%S2d!se'd!x>50O2Q25O3S2eO1S2f!sZ'gQ1RQ!#4A$!#3q0Q!#3l5Q1Qf3O2Q2@O3S2hO1S2!#7E$!#3U5S2j!su&!#3S32QQ2CO3S2kO1S2l!sV$!zV+m!tS';!s\6EO3S2nO1S2o!sV$!#35%S2p!u1,!#3332TQ2HO3S2qO1S2!#8R$!~u0S2sQ!~]9S2t!s;5!~[$;Q1@Q1sQ1j!#7S%u!s4$RQ!~:%!}w%!}\%!|y2!|\1Q2Mf!#Ac%!|a+v!{?;S2w!sq1WQ!sS?x!sS1X!sS@y!ty$[!sY'<Q1sf1Q!#?C${!s]-4Q!v27i2>1o!v7$>g00XiS2z!yZ$IQ1i!#;V+f1O6S2{O1S2|O2!t3$=Q1>!#63$|O3g00YCS2}!s=&2O1!s0$!vsX7!vs2~!#34G2WQ!sPKX!sPB!vj1Q2u!vk$S30!vn2S3!sU%^!s+$!~a$!~$%!}R%1<Q1:Q26Q1uO1Q28!#K['2:Q2;!s<&<!s<%!}%%!|Q%!{y%2s!w+%f0Q1?O3!x#5!s$7i2?1b!x;$?g00Y_S32!wH<!zP%!z%%!yZ/!uKA!#3w-!u'=!xr+?O3S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2Q2z!#59+VO2Q32Q2OQ3D!s?0W!s?&PQ3C!s?0X!s?&SQ3B!#40&Rg00Z:S3EQ17Q1Hf2O3S3F!{w$z!wS$O2S3G!u[&!sL+3O3S3Hf0O3!ur$!sC15O3!s@%!#76,=!s1'f1Q1V!s6-!s]'Lf6O3S3IQ1W!sD6N!sD%JQ1XQ1j!sA$n010!s#$20000S3K!s701S3L!s71!#R6+5O1O2O3Q1[!#KI%7O2Q1^O2i2@1H!{P$@i2A2E!{\%Af1!uX34O3S3M!x[$!u\0V!t3,4O1O2S3NO3!w0&!|-&!sl&!#Fm$!sh,8f2f1O3!|{%S3O!s;&1!vg+!s^'!sM$!y}&P!sU%Q3P!sU&3f2!sj'g00Zg!t7+f1n20!v,'1!vP$!~3$012?i2B1a!s1$BS3Q!t|&3O!ur$?!s+$BS3Rf0Q1Hf7f2!u#'!s5$O3Q2}!s3%!s+$!vp'0!vp&!s}$1Q2zg00[\g00\!{6$S!sP+!#E@%^O2df8f0O6pB212Ai2C2H0!s2$C!sj$@!s+$A!v%'Mg00\hS3T!y};!ym,5O3S3U!ym;!sD$V!ym>W!ym3XQ!xC$3I!tW$!|$2Lf7!{c'!{}2Lf9!{}C!tp9:O3S3Y!tp<!{K;9!{K3;!wY+!{F%D2E!#L|$D!{F3Lf8O3S3Z!{F5W!t-,8!{F%[O3Q3QQ!y6%Lf;!y6/Lf;!y6,L!#9U&!|U-0O3Q3TO3S3\!#UQ$!to,A!yP&!sX1Q1L!sY&Q!yZ0L!yZ'!y<%f<f0f7O7!yV$D!y\4D!s|'ZQ!yWENf9O3!wD<Q!uw%Y!xz7Nf;!xz:Nf=!xzC!t>;!wF+=!wF%]!xQ/?!u}&S3^!xT'E2E!vo%E!xT3Nf<O3S3_!xT5X!t4,<!t4%`!xT/Nf?!xT/Nf?!xT,NQ18Q3\!yf31!w|'1_!z1%!xR@N!sT+!sl0!s?-!xk0N!xk0D!xq&@f0f;f7O8!xm$E!xs4E!t+'_!xs5!w@%Q!um$2}!s>4!s6+SQ1Ap-0f0g00]HS3ag00]eS3bn10112>0002!x+&i2F1e!tG$FS3cg00^AS3dQ3]f0O6Q!s`$^]S3eQ3^f0O2!t}5n0112?01020101f0f2!sL&!uQ%?!{F/!sR<D!sR4A!sR<A!sR4!#8~$1Q32Q2wQ3AQ!#FQ-3H!{$$=!{9:0Q1VQ3X!#6K2f!z%'b!#[\$!#4a$!#GD09O1f5!#GD+3g!{B%f0!t90!#<i'b!#gg$O2S3h!xF&!sp'8O1f4!sp&S3i!xJ0V!xE6!s-+3bQ3a!s%Gi2G4chani2H6offseti2I2ski2J2idi2K6writeri2L4sidei2M3ctxi2N6family!wU$;000>1012G2012312H!s-;001012I2012J12K20129128003!s8%L12:1012M1012N!sM&<Q3a!z`0!t@$!z['jQ3d!vj,5f4!vj%kf1!zg$Q3eQ3a!#DE$li2O2H1!y?$O!sf$CQ1dQ3iO1S3m!{U%@!#6]@L!#B&$n!#;D:4!#6{=S3o!yf3pQ!xc$3U!zKC!t<97O3S3q!t?>r!t?3s!vI,6f5!{#9;O1!#E9$!{#&t!{#8WQ3k!zn2:O1f6!zn+u!zn0WQ!wp27f6!wp%v!wp+l!w`4uO1S3w!w`63K!tM%3q!vXC!v:<x!tZ,8f7!v%9=O1f9!v%-y!v%8XQ3v!v%2<O1f8!v%+z!v%0X!v%39f8!v%%{!v%>zO1S3|!zc7!#8M&vO3Q!t92!sA'cQ3dQ!t,<!s}+!#6[11O1!#6S-!sD_!s+$!#H,$3!#7=,xQ3@!#7=,W!#7=7!#6t+m!#6t,!#6VBm!#6V+}O3Q!#6=3!wJ0m!#3?+~!vC;!#3#63pQ!t+%!}w6!|z,m!|z-!|\=~O3Q!|CAm!|C+40!tt;!|;;~!|;:!{m,m!{m-!{O<40!y{5!{62m!{6+41!z/C!{-7!t17!{-0!s}E!{-~!{-9yQ3?!{--X!{-Bo!{-No!{-+42!{-Do!{-+43!{-R!t+%!{-@o!{-G43!{-Do!{-,4!{-R!t+%!{-@o!{-H4!{-Do!{-,5!{-X4!{-C5!{-~!{-Y[Q3>!{--Y!{-Bq!{-'S46O3Q3a!{1Aq!{1,7!#Kq1!{-'46!#K#%!v2'C!zk97!zkDq!zk'S48!tj=!#Ux'q!|H,9!tj2!z|'48!tjFKQ!sf$!zaAq!za'S4:!tj=!#R6'q!|>,;!tj2!zr'4:!tjE!zW+;!#P68!zT&!sp:!yf&0!yf$0!zJoQ2Ze!zN931Q3=Q18Q30Q32Q1xQ1!|^%!#lb$s!u9$8!#Lb%aQ!#R#6!ss$F!~5'8f1O2f0O6S4<!sX$e!$1R&]!s>$!#R#%Q!sD0]Q1y!sD/O4pB!t%+4!|F$^Q3!#V\$}Q2\Q!#h^$1!#Pj@p!#Hi14=!x]'~f3O1O2S4>!|bF~f2!sS%?!|`;>!y0F!#LV53O3S4@!#K@:3!#LV=!uO3AQ!tk$3n!v4CWQ!#j434B!u_,!$@F$4C!~+F~!#iF%4D!~&;C!~&FWQ!sf$3J!~&?~f7!t9%E!~$F~f6!sS%F!}~;E!}~NF!}~@E!}~~!}~:]!}~%5!}x,2aQ3;Q1!$%/'_!#9H@21!#9H+G!{dE21!#9H+H!{f;G!#9HHH!#9HB21!#9H+I!zBE21!#9H+J!zD;I!#9HHJ!#9HB21!#9H+K!zFE21!#9H+L!zH;K!zHNL!zH@K!zH~!zH:`!zH%6!s+$7!zN-dQ3!$O$$!vj$2b!zNB3!zN,M!zNF3!zN,N!zN;M!zNIN!zND3!zN,O!zNF3!zN,P!zN;O!zNIP!zND3!zN,Q!zNF3!zN,R!zN;Q!zNNR!zN@Q!zN~!zN:c!zN%8!s+$9!zN-gQ39Q18Q2e!#sn+1!#q:%!#?#?4A!#vI125!z_?!sD$!zN725!#>^X2O3!#>[:2!#>[K!te%4@!ueCWQ!#zw2!ue@W!ue5W!ueN3o!t+&V!{I8!tH?X!tH5X!w/O!zg&!sk4!{#0!sp;!{#~2fe!zs-9Q38Q2zQ1:Q28!$0s%=Q37Q2zQ2:Q2<!s:&jQ36!#>;,>Q2hQ3M!{BE!$/292?!$So%3O2S4S!#76E?!$OS%!sW$T!#78:S!y%FXQ!sf$!$%}$!ziA!{y78O3S4UQ!$%LO2?!$Qg$!u4%V!#81E?!$=f$!sW%W!#83:V!ueFrQ!sf$4!#9w6!#83'?!$\B$!t=%X!#85E?!$\q%!sW$Y!#87:X!#87MY!#87?X!|6~!|6:i!|6%:!s+$!#G/$!#?e-mQ35Q!$HG$2k!#P77!#On'2B!#On&Z!{PFB!#On&[!{L;Z!vuE4AQ!sf$!#Ni6!#NH'2B!#NH&\!zQFB!#NH&]!zM;\!zMFWQ!sf$!#NH?2B!#NH&^!zIFB!#NH&_!zE;^!zEN_!zE@^!zE~!zE:l!zE%!$%9-pQ34Q18Q1;Q2n!z9BD!z9'`!z9FD!z9'a!z9;`!z9Ia!z9DD!z9'b!z9FD!z9'c!z9;b!z9Ic!z9DD!z9'd!z9FD!z9'e!z9;d!z9Ne!z9@d!z9~!z9:o!z9%;!z9-sQ3!$DE&2FQ2q!#N3AG!#N3+f!z>FG!#N3+g!z@;f!xXFpQ!sf$!#N3@G!#N3+h!zBFG!#N3+i!zD;h!tjFKQ!sf$!#N3@G!#N3+j!zFFG!#N3+k!zH;j!zHNk!zH@j!zH~!zH:r!zH%<!s+$!#<t%f1O4!s$GQ2Jf!$Hm&@Q1tQ2{O1g00_<!$Y&0O6Q1h!sC'`;!sC3g00a9!sE'am!sE6bl!sE$ei2P4Hrdr!tu$Pi2Q3inp!s3$Qi2R3lim!s3$Ri2S2s!s?%Si2T5mbas!u^%Ti2U3brk!s3$Ui2V8reserve!$>h$Vo").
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

(* LPS answers EINVAL to a misaligned offset
   unconditionally (Checks/Sys/Mm/Mmap.v check_mmap l.92-93; mmap_pglen_ok_b is gone from lps), so that arm is [true].
   The decline premise of the modeled / noaccess arms is carried by [nsafe] (below), as in the simdjson source
   (the proof repository, projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v l.798-822). *)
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
Lemma place_declined_b_null : forall kb h nZ,
  place_declined_b kb h (Z_to_bv 64 0) nZ = false.
Proof.
  intros kb h nZ. unfold place_declined_b. cbv zeta.
  assert (G0 : hint_address (Z_to_bv 64 0) = 0%Z).
  { unfold hint_address, page_round_down_Z. rewrite unsigned_lit by lia. reflexivity. }
  rewrite G0. reflexivity.
Qed.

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
  (* gzio: a plain name, and nothing lps declines *)
  | NOpenF path fl =>
      0 <= fl < 2^64 /\ wcreate_word (Z.ldiff fl open_ignored_flags) = true /\
      path <> [] /\ (length path <= NAME_MAX)%nat /\ path_has_slash path = false /\ path_is_dirref path = false
  | NWriteF fd bs =>
      match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
      | Some (FdFileW p off) =>
          match fs_lookup (m_fs mo) p with Some data => modeled_file_gap data off bs = true | None => True end
      | _ => True
      end
  | NLseek fd _ _ => fd_lookup (m_fds mo) (Z_to_bv 64 fd) <> Some FdDir
  | NUnlinkat path rmdir =>
      path <> [] /\ (length path <= NAME_MAX)%nat /\ path_has_slash path = false /\ path_is_dirref path = false /\
      fs_under (m_fs mo) path = false /\
      (if rmdir then True else fd_names_path (m_fds mo) path = false)
  (* the node is issued only where lps refuses the write *)
  | NWriteR fd n => wref_errno fd n mo <> None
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
Lemma minv_reader : forall mo, minv mo -> m_channel_reader mo = true.
Proof. intros mo H. unfold minv in H. tauto. Qed.

Definition vm_backed_bytes (h : VmMaps) : Z := live_bytes (vm_backed_maps h).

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

(* -------------------------------------------------------------------------
   The same kits over the filtered relation [Run.sstep_cfg] (forced-only port).  A syscall step of
   [sstep_cfg] is an [sstep] step whose outcome is not a spurious refusal; soundness is therefore only
   asked of non-spurious outcomes, and progress picks a non-spurious outcome by excluded middle
   ([FOCore.nonspurious_outcome_exists]).
   ------------------------------------------------------------------------- *)

Lemma in_sysno_si : forall ms x8, in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.

Lemma sstep_cfg_svc_inv : forall cfg ms mo x8 evs X,
  ms_svc_pending ms = Some x8 -> sstep_cfg segs cfg (mkCfg ms mo) evs X ->
  (exists eff mo' mo'', syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) /\
     ~ spurious_refusal_cfg cfg (sys_input segs ms x8) mo eff /\ m_halted mo' = None /\
     materialize_model_accesses mo' (syscall_effect_accesses eff) = Some mo'' /\
     X = SNext (mkCfg (nret ms eff) mo''))
  \/ (exists eff mo' evs0, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     ~ spurious_refusal_cfg cfg (sys_input segs ms x8) mo eff /\ m_halted mo' = None /\
     materialize_model_accesses mo' (syscall_effect_accesses eff) = None /\ evs = [] /\ X = SError)
  \/ (exists eff mo' evs0 code, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     m_halted mo' = Some code /\ m_killed mo' = None /\
     evs = evs0 ++ [ExitEv code (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (exists eff mo' evs0 sig, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     m_killed mo' = Some sig /\ evs = evs0 ++ [KillEv sig (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (syscall_spec (sys_input segs ms x8) mo Unmodeled /\ evs = [] /\ X = SError).
Proof.
  intros cfg ms mo x8 evs X Hsvc Hst. inversion Hst; subst; try congruence;
    match goal with H : ms_svc_pending ms = Some ?x |- _ => rewrite Hsvc in H; inversion H; subst end.
  - left. eexists _, _, _. eauto 7.
  - right; left. eexists _, _, _. eauto 7.
  - right; right; left. eexists _, _, _, _. eauto 6.
  - right; right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; right. auto.
Qed.

(** [node_facts] over the filtered relation at the zlib re-issue's configuration: soundness is asked of
    non-spurious outcomes only, completeness also returns that the outcome is not spurious, and every
    outcome keeps the process running (so an exit or kill arm cannot hide behind the filter). *)
Definition node_facts_fo (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff -> nstep n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)
                  /\ ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> m_halted mo' = None) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

Lemma node_kit_cfg : forall ms mo n,
  node_facts_fo ms mo n -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs)
  /\ (forall rsp mo' evs, nstep n mo rsp mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')))
  /\ (exists rsp mo' evs, nstep n mo rsp mo' evs).
Proof.
  intros ms mo n (x8 & Hsvc & Hc & Hs & Hnu & Hh0 & Hpres) Hh. split; [|split].
  - intros evs X Hst. destruct (sstep_cfg_svc_inv _ _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hns & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hns & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code & Hsp & Hh' & Hk' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + pose proof (Hc _ _ _ Hsp Hns) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. inversion Hmat; subst.
      exists (strip eff), mo''. split; [reflexivity| exact Hn].
    + exfalso. pose proof (Hc _ _ _ Hsp Hns) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. discriminate.
    + exfalso. pose proof (Hh0 _ _ _ Hsp) as Hh''. congruence.
    + exfalso. pose proof (Hh0 _ _ _ Hsp) as Hh''. exact (killed_not_running _ _ Hk' Hh'').
    + exfalso. exact (Hnu Hsp).
  - intros rsp mo' evs Hn. destruct (Hpres _ _ _ Hn) as [Hh' Hminv']. split; [exact Hh'|]. split; [exact Hminv'|].
    destruct (Hs _ _ _ Hn) as (eff & <- & Hsp & Hns). rewrite nret_strip.
    eapply sstep_cfg_syscall; [exact Hh | exact Hsvc | exact Hsp | exact Hns | exact Hh' |].
    apply materialize_model_accesses_no_lazy. exact (minv_lazy _ Hminv').
  - pose proof (receptive (sys_input segs ms x8) mo) as Hr.
    destruct (syscall_spec_witness (sys_input segs ms x8) mo) as [eff mo' evs|] eqn:E.
    + destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hs2 & Hns2).
      exists (strip eff2), mo2, evs2. exact (Hc _ _ _ Hs2 Hns2).
    + exfalso. exact (Hnu Hr).
Qed.

Lemma exit_kit_cfg : forall cfg ms mo x8 code,
  ms_svc_pending ms = Some x8 -> m_halted mo = None ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
     o = Ok (eff0 (Z_to_bv 64 0)) (with_halted code mo) []) ->
  (forall evs X, sstep_cfg segs cfg (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted code mo)) /\ evs = [ExitEv code (m_fs mo)])
  /\ sstep_cfg segs cfg (mkCfg ms mo) [ExitEv code (m_fs mo)] (SNext (mkCfg ms (with_halted code mo))).
Proof.
  intros cfg ms mo x8 code Hsvc Hh Hchar. split.
  - intros evs X Hst.
    exact (proj1 (exit_kit ms mo x8 code Hsvc Hh Hchar) evs X (sstep_cfg_sub segs cfg _ _ _ Hst)).
  - change [ExitEv code (m_fs mo)] with ([] ++ [ExitEv code (m_fs (with_halted code mo))]).
    eapply sstep_cfg_exit; [exact Hh|exact Hsvc| |reflexivity|reflexivity].
    apply Hchar. reflexivity.
Qed.

(** A node whose syscall the forced-only configuration does not filter keeps its unfiltered facts. *)
Lemma node_facts_fo_of_node_facts : forall ms mo n,
  (forall x8, ms_svc_pending ms = Some x8 -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = false) ->
  node_facts ms mo n -> node_facts_fo ms mo n.
Proof.
  intros ms mo n Hon (x8 & Hsvc & Hsnd & Hcpl & Hnu & Hpres).
  pose proof (Hon x8 Hsvc) as Hoff.
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hc _. exact (Hsnd _ _ _ Hc).
  - intros rsp mo' evs HP. destruct (Hcpl _ _ _ HP) as (eff & Hst & Hc).
    exists eff. split; [exact Hst|]. split; [exact Hc|]. apply spurious_refusal_family_on. exact Hoff.
  - exact Hnu.
  - intros eff mo' evs Hc. exact (proj1 (Hpres _ _ _ (Hsnd _ _ _ Hc))).
  - exact Hpres.
Qed.

End Generic.

(** The filter reads the input through its number, its first argument and the outcomes the spec
    admits: two inputs that agree on those (the machine's and the node's) filter alike. *)
Lemma spurious_iff_of_checks : forall cfg i1 i2 m eff,
  in_sysno i1 = in_sysno i2 -> in_arg i1 0 = in_arg i2 0 ->
  (forall e, check_syscall i1 e m = check_syscall i2 e m) ->
  spurious_refusal_cfg cfg i1 m eff <-> spurious_refusal_cfg cfg i2 m eff.
Proof.
  intros cfg i1 i2 m eff Hno Ha0 Hc.
  unfold spurious_refusal_cfg, injected_family_off, refusal_b. rewrite Hno, Ha0.
  split; intros (H1 & H2 & (eff' & m' & evs' & Hs & Hr)); (split; [exact H1|]); (split; [exact H2|]);
    exists eff', m', evs'; (split; [| exact Hr]); apply check_syscall_ok_iff;
    [rewrite <- Hc | rewrite Hc]; apply check_syscall_ok_iff; exact Hs.
Qed.

Lemma w_is0_lit : forall z, 0 <= z < 2^64 -> w_is0 (Z_to_bv 64 z) = (z =? 0).
Proof. intros z Hz. unfold w_is0, bv_eqb. rewrite unsigned_lit by lia. reflexivity. Qed.

(** a read or append at a literal position that ends by 2^63 - 1 is not -EINVAL. *)
Lemma rw_pos_lit_false : forall off count, 0 <= off -> 0 <= count -> off + count <= 2^63 - 1 ->
  rw_pos_einvalb (Z_to_bv 64 off) count = false.
Proof. intros off count H1 H2 H3. unfold rw_pos_einvalb. rewrite unsigned_lit by lia. apply Z.ltb_ge. lia. Qed.

Lemma close_ebadf_outcome : forall fd i m o,
  fd_lookup (m_fds m) fd = None ->
  close_spec fd i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd i m o Hlk. unfold close_spec. sys_unfold.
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
     match e with
     | FdDir => True
     | FdFile p _ | FdFileW p _ | FdFileA p _ => fs_lookup (m_fs mo) p <> None
     | _ => False
     end) ->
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
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MW _ _ _ H)|exact H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MA _ _ _ H)|exact H].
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
  - intros H. injection H as <-. right. destruct ent; first [exact Hent | destruct Hent].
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

(* ------------------------------------------------------------------------- *)
(* gzio: the invariant under the file nodes (create, write, unlink)          *)
(* ------------------------------------------------------------------------- *)

Lemma fs_lookup_set : forall fs p d q,
  fs_lookup (fs_set fs p d) q = if path_eqb q p then Some d else fs_lookup fs q.
Proof.
  induction fs as [|[q0 d0] r IH]; intros p d q; cbn [fs_set fs_lookup].
  - reflexivity.
  - destruct (path_ltb p q0); [reflexivity|].
    destruct (path_eqb p q0) eqn:Heq.
    + apply path_eqb_eq in Heq. subst q0. cbn [fs_lookup]. destruct (path_eqb q p); reflexivity.
    + cbn [fs_lookup]. destruct (path_eqb q q0) eqn:E1.
      * apply path_eqb_eq in E1. subst q0.
        destruct (path_eqb q p) eqn:E2; [|reflexivity].
        apply path_eqb_eq in E2. subst p. rewrite path_eqb_refl in Heq. discriminate Heq.
      * rewrite IH. reflexivity.
Qed.

Lemma fs_lookup_remove_other : forall fs p q, path_eqb q p = false ->
  fs_lookup (fs_remove fs p) q = fs_lookup fs q.
Proof.
  induction fs as [|[q0 d0] r IH]; intros p q Hne; cbn [fs_remove fs_lookup]; [reflexivity|].
  destruct (path_eqb p q0) eqn:E.
  - apply path_eqb_eq in E. subst q0. rewrite Hne. reflexivity.
  - cbn [fs_lookup]. destruct (path_eqb q q0); [reflexivity| apply IH; exact Hne].
Qed.

(** The path of a file fd of the three kinds the invariant admits. *)
Definition fe_path3 (e : FdEntry) : option path :=
  match e with FdFile p _ | FdFileW p _ | FdFileA p _ => Some p | _ => None end.

Lemma fd_names_path_false : forall fds p k e q,
  fd_names_path fds p = false -> fd_lookup fds k = Some e -> fe_path3 e = Some q -> path_eqb p q = false.
Proof.
  induction fds as [|[k0 e0] r IH]; intros p k e q Hn Hk He; cbn [fd_lookup] in Hk; [discriminate|].
  destruct (bv_eqb k0 k).
  - injection Hk as <-. destruct e0; cbn [fe_path3] in He; try discriminate He; injection He as <-;
      cbn [fd_names_path] in Hn; apply Bool.orb_false_iff in Hn; exact (proj1 Hn).
  - apply (IH p k e q); [| exact Hk | exact He].
    destruct e0; cbn [fd_names_path] in Hn; first [exact Hn | exact (proj2 (proj1 (Bool.orb_false_iff _ _) Hn))].
Qed.

(** The invariant over a new fd table and file system: the standard channels stay, every channel was there,
    and every file fd names a file of the new file system. *)
Lemma minv_fds_fs : forall mo fds' fs',
  minv mo ->
  fd_lookup fds' (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  fd_lookup fds' (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  fd_lookup fds' (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  (forall k e, fd_lookup fds' k = Some e ->
     match e with
     | FdChannel _ => fd_lookup (m_fds mo) k = Some e
     | FdDir => True
     | FdFile p _ | FdFileW p _ | FdFileA p _ => fs_lookup fs' p <> None
     | _ => False
     end) ->
  minv (with_fds fds' (with_fs fs' mo)).
Proof.
  intros mo fds' fs' (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM) H0 H1 H2 Hnew.
  unfold minv.
  change (m_fds (with_fds fds' (with_fs fs' mo))) with fds'. change (m_fs (with_fds fds' (with_fs fs' mo))) with fs'.
  change (m_tid (with_fds fds' (with_fs fs' mo))) with (m_tid mo).
  change (m_vm_lazy (with_fds fds' (with_fs fs' mo))) with (m_vm_lazy mo).
  change (m_vm_materialized (with_fds fds' (with_fs fs' mo))) with (m_vm_materialized mo).
  split; [exact H0|]. split; [exact H1|]. split; [exact H2|].
  (* the merged minv adds the four new fd kinds (none) and the channel reader *)
  destruct MM as (MMm & _ & _ & _ & _ & MMr).
  assert (MM' : m_vm_materialized mo = []
     /\ (forall k i0 s st, fd_lookup fds' k <> Some (FdStream i0 s st))
     /\ (forall k c, fd_lookup fds' k <> Some (FdEventfd c))
     /\ (forall k f, fd_lookup fds' k <> Some (FdDgram f))
     /\ (forall k i0 af, fd_lookup fds' k <> Some (FdAnon i0 af))
     /\ m_channel_reader (with_fds fds' (with_fs fs' mo)) = true).
  { split; [exact MMm|]. split; [intros k i0 s st Hk; exact (Hnew _ _ Hk)|].
    split; [intros k c Hk; exact (Hnew _ _ Hk)|]. split; [intros k f Hk; exact (Hnew _ _ Hk)|].
    split; [intros k i0 af Hk; exact (Hnew _ _ Hk)| exact MMr]. }
  split; [|split; [|split; [|split; [|split; [|split; [exact MT|split; [|split; [|split; [|split; [|split; [exact ML| exact MM']]]]]]]]]]].
  - intros k c Hk. exact (MC _ _ (Hnew _ _ Hk)).
  - intros k p off Hk. exact (Hnew _ _ Hk).
  - intros k p off Hk. exact (Hnew _ _ Hk).
  - intros k p off Hk. exact (Hnew _ _ Hk).
  - intros k p off Hk. exact (Hnew _ _ Hk).
  - intros k s Hk. exact (Hnew _ _ Hk).
  - intros k i w Hk. exact (Hnew _ _ Hk).
  - intros k rd wr Hk. exact (Hnew _ _ Hk).
  - intros k Hk. exact (Hnew _ _ Hk).
Qed.

Lemma minv_with_fs : forall mo fs',
  minv mo ->
  (forall k e q, fd_lookup (m_fds mo) k = Some e -> fe_path3 e = Some q -> fs_lookup fs' q <> None) ->
  minv (with_fs fs' mo).
Proof.
  intros mo fs' (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM) Hfs.
  unfold minv.
  change (m_fds (with_fs fs' mo)) with (m_fds mo). change (m_fs (with_fs fs' mo)) with fs'.
  change (m_tid (with_fs fs' mo)) with (m_tid mo).
  change (m_vm_lazy (with_fs fs' mo)) with (m_vm_lazy mo).
  change (m_vm_materialized (with_fs fs' mo)) with (m_vm_materialized mo).
  split; [exact M0|]. split; [exact M1|]. split; [exact M2|]. split; [exact MC|].
  split; [intros k p off Hk; exact (Hfs _ _ _ Hk eq_refl)|].
  split; [intros k p off Hk; exact (Hfs _ _ _ Hk eq_refl)|].
  split; [intros k p off Hk; exact (Hfs _ _ _ Hk eq_refl)|].
  split; [exact MR|]. split; [exact MT|]. split; [exact MS|]. split; [exact MP|]. split; [exact MN|].
  split; [exact MU|]. split; [exact ML| exact MM].
Qed.

Lemma m_fds_with_tid : forall mo t, m_fds (with_tid t mo) = m_fds mo. Proof. reflexivity. Qed.
Lemma m_fs_with_tid : forall mo t, m_fs (with_tid t mo) = m_fs mo. Proof. reflexivity. Qed.
Lemma m_tid_with_tid : forall mo t, m_tid (with_tid t mo) = Some t. Proof. reflexivity. Qed.
Lemma m_vm_lazy_with_tid : forall mo t, m_vm_lazy (with_tid t mo) = m_vm_lazy mo. Proof. reflexivity. Qed.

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
  (exists p off d, e = FdFile p off /\ fs_lookup (m_fs mo) p = Some d) \/
  (exists p off d, (e = FdFileW p off \/ e = FdFileA p off) /\ fs_lookup (m_fs mo) p = Some d).
Proof.
  intros mo k e (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & _) Hk.
  destruct e as [c|p off|p off|p off|p off| |s|i w|rd wr| |si sside sst|ectx|fam|ai aaf].
  - left. exists c. split; [reflexivity| exact (MC _ _ Hk)].
  - right; right; left. destruct (fs_lookup (m_fs mo) p) as [d|] eqn:E.
    + exists p, off, d. auto.
    + exfalso. exact (MF _ _ _ Hk E).
  - right; right; right. destruct (fs_lookup (m_fs mo) p) as [d|] eqn:E.
    + exists p, off, d. auto.
    + exfalso. exact (MW _ _ _ Hk E).
  - right; right; right. destruct (fs_lookup (m_fs mo) p) as [d|] eqn:E.
    + exists p, off, d. auto.
    + exfalso. exact (MA _ _ _ Hk E).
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

(** An fd of the old table, read against a file system that keeps every file the old one had. *)
Lemma minv_old_entry : forall mo fs' k e,
  minv mo -> fd_lookup (m_fds mo) k = Some e ->
  (forall q, fs_lookup (m_fs mo) q <> None -> fs_lookup fs' q <> None) ->
  match e with
  | FdChannel _ => fd_lookup (m_fds mo) k = Some e
  | FdDir => True
  | FdFile p _ | FdFileW p _ | FdFileA p _ => fs_lookup fs' p <> None
  | _ => False
  end.
Proof.
  intros mo fs' k e Hminv Hk Hfs.
  destruct (minv_fd_cases mo k e Hminv Hk)
    as [(c & -> & _) | [-> | [(p & off & d & -> & Hd) | (p & off & d & [-> | ->] & Hd)]]];
    first [exact Hk | exact I | apply Hfs; congruence].
Qed.

Lemma minv_create : forall mo fs' ent p,
  minv mo -> fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  (forall q, fs_lookup (m_fs mo) q <> None -> fs_lookup fs' q <> None) ->
  fe_path3 ent = Some p -> fs_lookup fs' p <> None ->
  minv (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) (with_fs fs' mo)).
Proof.
  intros mo fs' ent p Hminv Hfree Hfs Hent Hp. pose proof Hminv as (M0 & M1 & M2 & _).
  set (fd := alloc_fd (m_fds mo)) in *.
  assert (Hne : forall k e, fd_lookup (m_fds mo) k = Some e -> bv_eqb fd k = false).
  { intros k e Hk. destruct (bv_eqb fd k) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k. congruence. }
  apply minv_fds_fs; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k e. rewrite fd_lookup_insert. destruct (bv_eqb fd k).
  - intros H. injection H as <-. destruct ent; cbn [fe_path3] in Hent; try discriminate Hent;
      injection Hent as ->; exact Hp.
  - intros H. exact (minv_old_entry mo fs' k e Hminv H Hfs).
Qed.

Lemma minv_set_file : forall mo k e0 e fs' p,
  minv mo -> fd_lookup (m_fds mo) k = Some e0 -> fe_path3 e0 <> None ->
  (forall q, fs_lookup (m_fs mo) q <> None -> fs_lookup fs' q <> None) ->
  fe_path3 e = Some p -> fs_lookup fs' p <> None ->
  minv (with_fds (fd_insert (m_fds mo) k e) (with_fs fs' mo)).
Proof.
  intros mo k e0 e fs' p Hminv Hk0 He0 Hfs He Hp. pose proof Hminv as (M0 & M1 & M2 & _).
  assert (Hne : forall k' c, fd_lookup (m_fds mo) k' = Some (FdChannel c) -> bv_eqb k k' = false).
  { intros k' c Hk'. destruct (bv_eqb k k') eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k'.
    rewrite Hk0 in Hk'. injection Hk' as ->. exfalso. apply He0. reflexivity. }
  apply minv_fds_fs; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k' e'. rewrite fd_lookup_insert. destruct (bv_eqb k k').
  - intros H. injection H as <-. destruct e; cbn [fe_path3] in He; try discriminate He;
      injection He as ->; exact Hp.
  - intros H. exact (minv_old_entry mo fs' k' e' Hminv H Hfs).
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

(** gzio: close(-1), whose fd the kernel reads as the 32-bit 0xffffffff. *)
Lemma closeneg_facts : forall ms mo,
  at_node segs NCloseNeg ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo NCloseNeg.
Proof.
  intros ms mo (Hsvc & Ha0) Hminv Hh.
  assert (Hd : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 57)) mo o <->
                         close_spec (Z_to_bv 64 (2^32 - 1)) (sys_input segs ms (Z_to_bv 64 57)) mo o).
  { intros o. rewrite syscall_spec_57 by reflexivity. rewrite in_a0_si, Ha0.
    replace (fd32 (Z_to_bv 64 (-1))) with (Z_to_bv 64 (2^32 - 1)) by (apply bv_eq; vm_compute; reflexivity).
    reflexivity. }
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 (2^32 - 1))) as [e|] eqn:Hlk.
  - apply (facts_det ms mo _ (Z_to_bv 64 57) (mkEffect (Z_to_bv 64 0) [] [])
             (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 (2^32 - 1))) mo) []);
      [exact Hsvc | | | exact Hh | apply minv_remove; [exact Hminv| lia]].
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
  - destruct (minv_fd_cases mo _ _ Hminv Hlk) as [(c & -> & Hk) | [-> | [(p & off & d & -> & Hfs) | (p & off & d & Hwa & Hfs)]]].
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
      * intros rsp mo' evs. cbn [nstep]. rewrite Hlk, Hfs. rewrite strip_mkEffect. fold bs. tauto.
    + (* gzio: a write-only or append fd *)
      apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (errno_ret EBADF) [] []) mo []);
        [exact Hsvc | | | exact Hh | exact Hminv].
      * intros o. fold i. rewrite Hsp. apply (read_wronly_outcome _ _ _ _ _ _ p off).
        destruct Hwa as [-> | ->]; [left | right]; exact Hlk.
      * intros rsp mo' evs. cbn [nstep]. rewrite Hlk. rewrite strip_mkEffect. unfold efferr, eff0.
        destruct Hwa as [-> | ->]; tauto.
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

Lemma writev_facts : forall ms mo fd bufs,
  at_node segs (NWritev fd bufs) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NWritev fd bufs).
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#+B{p%1p%2p%3p%4p%5p%6p%7p%8p'2g00dBg00eIS10g003;S11g0000S12Q12g0010S13g001SS14g0021S15Q!s%$g002VS16O1O1S17O1S18!s2%9O1S1:O1g00f?p,4segsg01JdS1;f1f0O2f3O3g00<=S1<g004SS1=g00<XS1>Q13Q14Q!t5'Q18O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Dg01D<S1Ef4!t@$>2S1FQ1Cg009CS1GQ1Bg00;?S1H!u'%?ZS1IQ1?O1!t|%JO2S1KO2S1LO3Q1<g01L<S1MQ1=Q11f2Q1HQ!u\$3!s805Q!uq'NO3O2Q1<!sE$Cg01LVS1Of4g01MlS1P!uD$I!sX/QO1S1R!sm'QO1!u0$^AS1SO3S1TO2Q!u/$f2O2!tb$!t%%Q1Of4Q1PQ!sb,5!t$$!s}&UO1O1Q!sj%V!sj'g01NOS1Wg01NoS1XQ1:f1O2S1YO1S1Z!t/+<g01OOS1[g01OiS1\g01PHS1]O1Q1YO2Q1[Q1YQ1\!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%G]!#K2$^O1S1_!#MZ$!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$ES1`O2O2!#an$PgS1aQ1WQ1XQ19g01QCS1bQ19f1O2O2O1g01Q^S1c!#dV,Q1>Q19O1pB1000S1dg01RYS1e!#fF$1SWS1f!#gc%!#eS$<Q1ag01U6S1gg00?0S1hQ1B!#dD2I!#e$%S1i!#d:%jO2O2g01USS1k!sJ$?O1S1lQ1Z!u:%H!#h<,!s%~!s%:A!vr,mO1!s$mS1n!um$<mS1o!#l=$0PS1p!wC$CO2S1qO1S1rQ1r!x5%V0S1s!#kv+WHS1tf5O1Q!w-+5Q!vk+XFS1uf0O1O4g01YcS1vQ1qQ1:!s+'!#j-+ZA!tA%f!x5$G!sr$!yB&f0O2O1S1wO2O3S1x!xT%Q1g!tB%g01Z^!sc,O2S1yQ1wO2S1zQ1nO2S1{Q!u&+Q1tf7O1Q1yf0O4O2O2i202bspB0120i213iov!s3$1f0f2O5O2i224iov!sI%2O!s$2g00blS1|f4O1!uD$Dg00i0S1}f5O1g00DaS1~Q1CO1S20O3g00igS21!t^&f7f6Q1;f5f4O2O4!{P%!s+%f0!sv%Q1Ef6O1Q!#n:%Q!#n5'5!#n535Q!#n$1Q1Of7Q!#mD,5!#mD37Q!#lw+!w:':f4O2S22O1S23!#lm+Q1[!#IV&Q2!{|$[Q22Q!~E+Q!~@-Q!~;%!w%$O1Q!~6/dQ1e!wK%!}s5!xE+!ti&!ya$Q1kQ1lQ!tY$2!xB$Q1oQ!zT'!xK18!zJ/8!sg&S24Q!zH'Q!zC6!yj%!y=2:!y=0!y7%!y0+5O5!s:&!y$4!wj06!wj46!wj78!wj/6!wj48!wj85O2S25O1S26!wj:5!wj&5!wj@5!wj;8!wj=24!w['6!w[F9!w[/9!xD+!wXS;!wX?6!wX;Q1|!u@%!|[%}!t\$20O3Q!}<,;f:Q1;f9f8!}<7!x;'8!x;48!x;7;!x;/9!x;4;!x;88O2S27O1S28!x;:7!x;&7!x;@8!x;;;!}#F;!}#28!xJF<!xJ/<!}#+9!xMU>!xM?9!xM=!vz-<!wA/:!wA4<!wA89O2S2:O1S2;!wA::!wA&:!wA@9!wA;<!|V>9!w2';!w2F=!w2/=!|V\?!w/?:!w/9Q1|!u>%!|T'=!|T5?f>Q1;f=f<!#:j9!wK$>!wj/<!wj4?!wj8<O2S2<O1S2=!wj:<!wj&<!wj@<!wj;?!|,F?!|,2=!wyF@!wy/@!|,+>!w|UB!w|?=!w|;!vx-@!vx8=O2S2?O1S2@!vx:?!vx&?!vx@=!vx;@!{d>>!vi'@!viFA!vi/A!{d\C!vf?>!vf7Q1|!u<%!{b'A!{b5CfBQ1;fAf@!{b?B!wI8?O2O1!wC9!sG%@O2S2A!wM&A!wM@@!wM;C!{GFC!{G11WQ2A!th$!waCD!wa/D!{L+B!wdUF!wd?A!wd9!vS9AO2S2C!vS&C!vS@A!vS;D!zz>B!vD-C!vDHE!vD/E!{#\G!vA?B!vA5Q1|!u?%!z}'E!z}5GfFQ1;fEfD!z}7!v|6CO2S2D!v|&D!v|@D!v|;G!zQFG!zQ4!tN%D!|B&!w:CH!w:/H!zX+E!w=UJ!w=?E!w=7!v'7E!v';H!z%>E!ut3E!utJI!ut/I!z0\K!uq?F!uq3Q1|!uD%!z-'I!z-5KfJQ1;fIfH!z-7!vT4G!vT;K!yYFK!yY:H!vcJL!vc/L!yY+F!vfUN!vf?I!vf5!u_-L!y5>F!uP3I!uPJM!uP/M!y5\O!uM?J!uM1Q1|!uB%!y3'M!y35OfNQ1;fMfL!#<:9!v0$N!xiFO!xi:L!v?JP!v?/P!xi+G!vBUR!vB?M!vB3!xI+G!u03M!u0JQ!u0/Q!xI\S!u,?N!u,/Q1|!vM%!xG'Q!xG5SfRQ1;fQfP!~T:!x%-R!x%:O!uwJT!uw/T!uw\V!uw?Q!uw1!tY;U!tY/U!tY\W!tY?R!tY,Q1|!ut%!wP'U!wP5WfVQ1;fUfT!wP7!u95W!u9/W!u9\Y!u9?TO5!{b&!sY/X!tH/X!tH-1!tHPZ!tH=1fUO5Q1|!t9%!vS'Y!vS5[fZQ1;fYfX!vS7!t<4!u''Z!u'-3!u'P]!u'=4fX!u'%[!u'/\!u'&g01[;f^f7f[f?f2g01\cS2H!t2$!#CP2[O2S2IO2S2JQ1[Q2IQ1`O2S2K!#47+!#^4$Q1WQ2IO1S2LO2S2MQ1aQ2L!sD$mO1S2NO2S2OO2S2Pg01]JS2QQ2JQ2KQ2MQ2Og01^3S2Rg00n\S2SQ11!t[$W!#qj$^XS2T!ti,!tA%g00XiS2U!sR$!#_b%2S2VQ2IQ2LQ!s?%!t]%WO<Q2RQ!s~1Q2T!sQ'WQ1`Q2N!sZ'!t{$XO<O6fGO4Q!u%$_:S2Y!#?^/\O2O2S2!x=$ag009iS2!t%$2ZO1O2Q!sU&:f]O2S2\!sM$Q!sH&\O1O2g01__S2]Q1N!#t$&!s%/6!#qA,2^O1S2_O2g00>TS2`!so$!tv$a!s}&2_O2Q!s?$g01`GS2bQ1N!s<$S2cO2!zJ%S2d!s/%!tZ'!si$eg00]eS2fg01`dS2g!s`%f1O3pB0000i232Ha!yt$3Q2eQ2f!tC'!t$+pB1123f1Q2Ug00[\g01aH!t1'O2Q2aeO1S2hQ2dQ11g00;]S2ig01aiS2jO1Q12Q2jO1g01bUS2kQ11f!x>$lg01c3S2mQ11!sE$cQS2ng01d5S2o!s;'d`S2pg01e?S2qQ2qg01e_S2rg01f?S2sQ!sQ&Q2pQ!sG$Q!sB%cS2t!t^$1gNS2u!y6$6O2S2vg01h1S2wg01hXS2x!y}'!#w9FI!s%H2^!#v{<!s$=S2yO2O4g01i;S2zO7S2{Q1~Q2qO1Q!u_9Q!uZ$Q!uJ$i[S2|g01jBS2}!s<$!uP%!xw$~Q14!te%3O4Q2zO7O8g01je!s|,rO2S30g01kGf0f2!x]%4mS31g006MS32O2Q1=Q31g01l9f0f2O2Q32O3dg01le!tA$[f!t0$S33i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!zI$7!u/$af0Q2yO2S34Q2`f1!zR37f0!#JP2bO2O2O1fJO2i287__arith!t0$8i296__sat4!s6$9i2:!s6%3!s6$:!s<';5cstr0!s5$;i2<4cstr!s4$<i2=5Hcnt!sC%=O6Q1<!#7}'g01mDS35g01n\S36f!xs$f7f[O5!#8J;2`Q1w!uO$Q1aQ1zg01o`S37!u>$!#8J/S38!sr%!#7G%!sw'35Q36f_!t:$8f\!t:/38!s8&!#:k+`f_Q1;f^f]O2O4f0!sn3a!sn$:f^!sn2;f_O5g020X!#:bHe!#:b<<f`f7O6Q1=Q2S!x+$qf<O2!#6Q%`O2O3g021;fcfbf7fYO4!t/$=Q1>g007KS39O1g00=:S3:g00a9S3;fcO1!#h'%bO2S3!sw$FQ39g00:GS3=Q3<!#_T&!{%%22US3>!s=$g00\hS3?!#r2->Q39O1Q3:Q3;fd!t'+cO2S3@!t''Q3=Q3@!s~/Q3>!s8$Q3?!#?'/ffeQ1;fdfc!w>'!t23f!t2+eO2S3A!t20A!t23!sP%fO2!t9&g013;S3B!t>'iQ1K!vf$3O!|%&gO2!zc%01S3Cg010iS3DO1g011gS3Eg012@S3FQ!sk,l!sk$S3Gfkf0!st$4LS3Hg025QS3Ig026JS3JQ3GQ1]O2S3KO1Q!s6&!$IG%2S3L!s9'^O2S3MQ!su&6O2g015>S3Np-0Q!tO$68S3OQ!tR0m!tR&Pflf1O3Q3HQ3I!sx$P!tC$!t@&P!t@/Q!s9'!t@$RQ!sc&6f0Q3H!vY&kO2S3SQ1OfmQ1jO2S3T!#ew0qfF!#K:$S3U!sh+S3VQ3Vg017aS3W!u-$VO2O9i2>5lemm!#<8$>g027?!u_&!#?a%1J!#8&$06mS3X!#g?%lQ1TO2S3YQ1CQ3E!uS%f0O1Q3QQ!u/-!t4$i2?1b!t-$?Q!sh/!u3$Z!sh/!uL&TO2O1S3[f0!sr4!sm6VO2S3\!sm-[Q3Tf0!s^?!vg$!tM$]!u75T!tT&VO2!sjC!#OM+iO2S3^O1S3_O2S3`!uL03SO1S3a!te@2SQ3^!s+$!s\%aQ!xF3:!u$%bO1S3!~+$d!sr-HQ3S!sX/f0!xp%e!sJ+O2i2@1n!t@$@!u;&!uu-f0Q3TQ!sz8!s;-!u$'g028b!{d'29P!sS$]Q3ZQ3`!|6,4!us$]O1g02:@!sG$XQ11fjQ11Q2`f0Q!#D@$1HQ1@O1S3fO2S3gO2i2A1z!t8$AQ2H!#6o/EO2S3hQ3^!#3[$11Q1WQ3hO1S3iQ3_O3S3j!#H#,=Q2S!#J%$!sS$O1Q2SQ2Sg02;<!sf+f1!sI$!vR$!s|$2Sf1!#3?%;Y!$}6$O3i2B1y!tc$Bi2C1x!s1$CS3kQ3hQ3i!|=&3iO2Q3^Q3_!s7'_O2O<f8O4S3lQ3jQ!#LF33bO2S3mQ1[Q3b!#L<$3n!#L<3!xb%oQ1aQ3c!#J/$3pO2S3qQ2QQ3mQ3nQ3oQ3p!#Ju8!#Kp1Q2VQ3b!sp$!tt%!t+$r!#K[:!sQ%3r!#K[&!#KP$VO4S3sQ3qQ!#KN1kO2O2S3tO1S3u!#K&+!s7%vO2S3w!#KR+lO2S3xO1S3y!sQ-!s7$zO2S3{!sQ'qfIO2S3|O1S3}!sQ-!s7$~O2S40Q!#L%$!y_$41Q!#KP'3f!#KP&Q3g!#K@'4!s/+!#Ja&!#K-$3f!#K-+!xT$3S44!#K'/!sk,!#K'$S45Q2hQ42!{@$iQ!#J]-Q2lQ!#JI%Q2n!#Il82<<!#GL8!#GcB2<`S46Q!#J&+!#Q%$47!#GS%!shCQ46Q2~!#H$&7S48!#I/JQ2|Q!#H}%~Q14!}x$!#Hr'S49O8Q30Q3!#Ez$!#F8$5!#GX$!vq$!#GP$!$3q&0!$3q30!$3q%S4:!#Gj$!w927f0fsfjO2S4;!#GM$!#G,$!#G90D5cstr1!s5$D!#G?$!#G7$!#G-$i2E5Hleq!#G=$E!#XR%3]O2g02=GS4<fjQ!}l%!{N%3uQ3wQ3yQ3{Q3}Q!z/+1HQ1AO1S4=O2S4>!z7,4=!z7+!#5B$!sH%?!zB,@!s/'A!zB04=!zB5B!zB0!sk,!zB'C!zB$@!#R'$8CS4DQ2jg02>fS4Eg02?RS4F!sD$2@;!s-&!#RY$2AE!yQ&g02AcS4G!we$!#@$'4HO3Q!s;&]O2S4IO3S4Jg02BLS4KO2S4LQ!t=$Q4L!{g'O3O3!{kMQ!z9,g02C8S4M!{yV!{n$2[O2S4NQ2wQ2v!zP+O!{8QB!#Q#+7S4P!{5G4!#Jv$a!#P\$2!zv%4?!#Jg$!zx,Q!zp=!zg;!z^%O2O6O2O6Q3hf8O6Q3\fYO6Q3Yf]O6Q3Mg02C\!#G&0O6Q3Lg02E6!s>5Kg02FP!s>3O2i2F1o!uL$FQ3CQ3DO1Q3EQ3Ff2!#Gv$!#>+%!#B]$!$Pt$iQ1Sg02Gj!s4%O2dO3S4QO!$+k&3iO2S4R!sh&6!v/$!t-$XQ11Q3i!yp$=!#B7'g02HMS4Sf0!~V$O2Q3U!{t$12A!sZ;f0!sM12UQ1CQ4RO2Q4SQ3i!sp$g02Hm!s3%!~76!#9_'HO2S4TO1S4U!#9_+4T!{r%V!#:Z+mO2S4WO1S4X!sN-W!sN%YQ41Q43Q44Q!#8m&p-0!u+$1!|;'EQ!}H$!|j'^O2S4Z!s:'HQ!|v%[O3Q4KO2!|g,S4\!#]4+2IPS4]!sX$!s+$!#]@$2O2f2g02InS4^!{[$O4f1Q!s2+S4_!}HDO!#8[+!sH:M!#:n9JLS4`!sB7f4O6!}?B!#^1$7O2S4a!}z$!~3%NO2S4b!~,+cO7S4d!toC!#;EE4a!sz+e!su+!#4'94OQ49O7O8O8!~oCi2G4__x!#GW$Gi2H4__p!#[l$H!xu,!#33$0O2S4fQ1<f3Q1af2!uc&gO2S4h!#;W%2f3O3S4i!#3i+3O2S4jQ2`f3!|4&!#lR-!#3x-!s+$G!s+$H!#ti%!#jB+!{0%rO2O1S4kO2Q4k!#PY+NO2O1f5f7f8O6S4l!#4gY3O6!#<K%!}F%<!}9$!}644UQ4VQ4XQ4YQ4>Q4AQ4BQ!#:u&!|J-!{c+Q!{'h!y\D!y//P!xkG!xc%!x[34fQ4hQ!x1%!x#'!#8m1!x#>Q!wD\2!#]K$1Cg02K0S4mQ4RO1Q4RO3S4neQ4n!#Ov&UQ1CQ1=g02L2S4og02LmS4pg02MiS4q!$[<$Ofn!#Tk$4r!#M;%N^S4sfGO!#@@$!#S'&dQ36fmO1Q1dQ1=Q4oQ4pf0Q4r!#WV2GO2S4tO1S4uO2S4vO3Q!su0Fg00YCS4w!u9%OY!#C/&TO2S4xO1!u+%!t0%Q36fnO1f0Q!so5?g02Pk!#Z@+4xQ1ufFO1fNfBO6g02RH!u''!sB+!uX$SbfGfk!t&&!{1'rO2S4yf0f;g02UJS4z!#O@14tO2S4{Q1[Q4t!#O@$4|!#O@3!ul%}Q1aQ4u!~Y&~O2Q2QQ4{Q4|Q4}Q4~!#O=K4t!sm$U!z0$uO2S50!#O=:!sQ%50!#O=/!#Sx+4t!~{&kO2S5!#Hj'Q4uQ1WQ51O1S52O3S53!#Sx?3k!t7,51Q52!tk&52O2O<f:O4S54Q53!#Rx5xO2S55Q1[Q3x!v^%56!#Rx4zO2S57Q1aQ3z!v^%58O2S59Q2QQ55Q56Q57Q58!#RxLx!sp$!#Rx$!t+$:!#Rx;!sQ$5:!#Rx0XO4S5;Q59!#Rx2mO2S5<O2S5=O1S5>!#>t+5=O1O2S5?!#?l+JO2S5@O1S5A!sN-@!sN%B!#?l+oO2S5CO1S5D!sN-C!sN%EQ!#?W>_O2Q4J!#?F&4\!#I$,!#6YE!#HpU47Q2w!#<b+Q4cO7!#6}N!tA\!#J$'!#I}DwQ!#?N'!#>&$!#8;F!w,&!zY0f1O2Q1af!#@L$!#t4$11f1f!|D$F!sS22O2Q4g!#8[3!#8U'!#s<+:fqO2O1S5G!#6C+M!s8%Hf4f5O4!#8x,!#8f<4Q!}-%!zh%5>Q5?Q5AQ5BQ5DQ!yO+!yR4g02V5!s-&^!sH$lO2Q4ZO3Q!#F%5!yf,!#Ey33O2f2Q!#Et7!z9C!#DpF!%[d%2S5I!#Cn/!#Db^g02WGS5JQ!#Yv&WjS5KQ!#Q1'1lO2S5LQ4aO3O3!#F<+1nO2S5M!tP4!u=?!t4'Q!t/%5LQ5I!s|'!sq+!z]Ki2I4__x!#;N$I!xI,5F!zA$gf1!$9p$f3O2S5NO!$9f&!sB$2Q!s8+!#@2?If0Q5GQ5H!$2l+t!$2l%f5fQO5!zUG!tB%Q4y!$;Q%4u!#Og$7O2e!zoE!#_cSQ!$$:-{!vkCS5OQ11Q34!~5&y!#U10S5P!#}r4q!#}r%YO2!uvK3vQ1cO2eO9i2J3Hin!sA$JQ3Tg02XMQ3TO1O6Q4qQ3PO1g02YmS5Q!#t%0O6Q4mQ3UO1S5Rf0!#D2$!#AY$4qf3!#CP$mQ4QO2Q5R!#Aa$!#@}&[H!#A}&Gfkf<O4!#4h$g02\gS5S!$R%$!u\&f3O2!~G$!#Cz'o!#Cz'1>Q1:O1S5Tg02]`S5Uf0fI!#xp$1:Q5<O2!#Cj+2^\!sd&fHflf=O4!uW$!#vP'o!uM%1Q!u`,!s9&!uQ$5TQ5UQ4qf5O1fH!t2'f4!#}-%`>Q4q!$yP$Ofp!um%4m!#WE&~!u:&12Q!$~M$2SO2S5VO1f6Q1:Q2UQ1:f0!#7i%:f7f0!sT&9!s8&9!s8%=!|c$S!$H}$!v@'1O2S5W!#cd&!tw+<O1fO!tw+2O2!#|h/wfvQ1;fuftO2O4i2K2Hg!y|$Ki2L6Htotal!s6$Li2M3Ebs!s3$Mf!#Xc$:f8Q2iQ19O1S5X!th/M!th-Q5XO2S5YO1S5Z!tl2;O1fN!wq,X!vf&aC!to'vfuQ1;ftfsO2Q1Kg02b^S5[f5g00lfS5\!v{&2[O2S5]!t]$!%&I$:!#:J$^!s9$qO1S5_Q5_Q2ig00mdS5`O!~#$5VO1S5aO6S5bO2fu!sG%o;S5cO1fo!#]31=fv!#]3&!#[V$uO2S5dQ1OfwQ!#\y,!#;x'P!#{m%5e!sb&6O2Q!#}k&Q3OQ3Ff>fw!#}T&!s{%vO2Q1OfxQ1j!sx5Q!sx%!s\&6!$%d$!tt&f1g016iS5fQ3DQ5[f7Q!uL$w!u`$cO1O4O3S5gQ5gQ!#}8$5gO2O9!|+$>f;f0!~G$cYQ!uJ'!tP$!u3'Q5dfPf?f>f9!#^_%5ZQ!#H^$11f0Q2[!#^W/!#dS%5hQ5SfPO1f2O6O<O2!vj%!}'-w!|p$!vy&!uD-0Q!u?+6!u?%v!u?/O2e!~5'1;WS5iQ10Q12!sF$!tn$:Q5!s+$3E!$-7&0f2fyO3S5jQ1M!s;':f0Q5XO3S5k!s9&5if3g01=GS5lQ5]O1S5m!{E&!t,%f1!tW+3S5nO2S5oO2Q1o!#xI$!sm$!#K+-f0O2S5pQ1[f0Q5WO2O2S5q!t<,4Q5lQ3eO1S5rO3S5s!t:/2g02eES5t!|[$cg02eaS5u!yC&y!{N%vg02fWS5wQ19f0f!tf$x!vD%O2i2N1k!vJ$NO!$XV-!u^&?TS5yQ5[f9!w+$!#3J$<Q5jQ!uQ%z!$3m+Q3XQ5iQ5yQ5bO1S5{Q5i!v~&!vr1Q5X!vs&|Q!v:7!v'+Y!v'%}!s;$!un1Q!ui'Q5vQ!uP&!s{&~!{0$60!th+!uO5!yd$!u2%i2O1r!sM$OS61!u:'bQ61g00Y_S6!$4H'0f1fxO3S63!uC&5|!sy,2Q5bO3S64!tt/0!xx-65!tR%!ua-!uO%!ta&Q5\Q3eQ5^Q!#4;&Q5`O1Q5aO6S66!yy3!uu,!x['x!x[$67Q!uw'8!uw3S69!t?0!u#$:!u~$!#?'$Q1<Q64!s+$3Q65O2S6;O2S6<!x20!um%6:!xp$!uI>4Q!u,$!wO3S6=!t>+!t_%5jQ6=!s^/!th%>!w?,3fzO3S6?!xq1!v{-@O2O2!$8+%0f4f{!#>N%0f|!~X$!wv47!t3$!sv/5!sv/A!tx%B!uS<8Q!wZ36!wZ6}O2S6CO1S6D!w]&!v&/S6E!zT/8!un&F!un,1f~!t33!ts-GO!#`I'i2P3mo'!t$$P!ue66!ue44!sp/H!x7@7!ub45!ub6|O2S6IO1!u_6O2Q1MQ6BQ6!~l$!uX/~!uX$!uA%!$ob$!yu&F!s;&!u@39!u@47!u@/J!vp/:!sR&!t;&p+01A!s'$!sg18!sg/K!xh%Lf0!tE0<!tE4:!s\/M!tE/=!sR4;!sR,!sM,>!tl5E!s'$!sb1<!sb,!ti%N!{N%5if?!sh%!#4b'5i!s_/?!tC71!y{&O!tF0I!s'$O3S6P!sh/@!tI1!z%'Q3rsp!xJ$Q!sT/>!t>-3X!s='!s;'!s6+!tY'!u#$!tZ$Q!x_$PQ!#5y$i2R3e!%CF%RQ62Q!sF%!tz+H!s'$O3S6R!tL-!t5+!w[-SO2Q2U!t9%O2S6T!st$RQ6SQ2U!st'!sJ%!sl2O2S6UO4O4f?f0O6i2S1H!t_$Sf@f0O!#NK$!$6c$2n210100001012!s/$!$%h%Si2T2_!s^%T!sR'01!sR9f0O1!}7<9!}747!}76~!#8O$V!#8O'W!}:/!t'<:!t'48!t'5p+01@!t-%X!~?4Q!|<$!t$5<!t$4:!t$9B!t$%Y!t$$S6Z!t'%!so$!#A`/!w^$[Q1[f1!#>[%!}'0!#Ig&!$;X$O2S6\!#<>8!}S3!tc8C!tc%]!#?D%1Q5XO3!uo%Q!}:%!tj03O2S6^Q1[f3!tj4@!tj04!tj%_!tjG>!tj9F!tj%`!tj&4!tj/!#i<2f5O2S6aQ1[f5!$/d$6bO!$bJ4f5!te%c!s=$!s5$!#Hr$6dO2S6eQ2QQ6aQ6bQ6cQ6d!#iBJf5!ss+!$H]$!t7+f!#iI9!sX,6fQ1]Q2[Q5hO<O6f1O4Q6e!$B02!~9$g!#bv$p+01GO2S6h!ve&1Q1WQ6gO1S6i!s1$hO1S6jO3S6k!#mKB6gQ6!$AM&6iO2Q6hQ6j!s7'jO2O<fUO4Q6kQ!$fj8!#3f%S6lO2S6mQ1[Q6l!#m]$6!$AW41WQ6lO1S6oO2S6pQ1aQ6o!#me$6qO2S6r!wI$mQ6nQ6pQ6q!#meK6l!sp$!u-%!t+$s!#me:!sQ%6s!#me0sO4Q6r!#mb1!#9%$2S6tO2S6uO!$ec,6uO!$f,$!%Ji$!s=&f9O!$fC,qffO2S6v!s^0v!sH'5Y!s>+5Z!$fx,p+01MO2S6w!s^0wO1O!$-[&!#_h2!#fv-!#f^%f1Q2l!#foP!#lg]!#g4$UO2S6x!#lrG6xQ2wQ4N!#lr'!#n=+!$-R83O6!#e\G!#~J'!#lf/0O2!$a&%[O2O2f2!#e43H!#5D%=Q5ifJ!#@E4Q!s'$!#4h0H!#>z0Q1Wf>O1f8O!tq%8i2U5cstr!s5%Ui2V!s5$!#c%$V!#c%@i2W3Hk!$A+$W!#<N$i2X2H!#Q~$X!#<ZB!#:T$!sL712C!#=$/n21!sD'2!s/$!s'$!sF&5!#>H4!t@;Q!#MY$6:Q5z!s/$?!#Mb0>Q!#L0$!#=;;5!#<933!#>@5zO2!#HN9!#M3&!sq$!#Dc4!x:&f6f}O3S6yQ6AO!#RV,7f~O3S6z!u'1O!#Hp'!u':2!#Og%W!tZ3!yw'!#Dp$!t4'5f|O3Q6H!tH%!tS$!s/$!tE2Q!tEBQ5b!tF$S6{!tI6!#P2'8!#@a$!#P5%p+01AQ10!w$/9!#Gf310f1!#>Y$3!tb4M!tb:6{Q!#?R86]!#@}%|!ws5!v?-PQ6K!#GuD!u8%C!tk;5!tkH1Q!tZ9!#HW&!t6+!#C;%!t65SO2S6}O2S6~!t<C!u?+!#Cu&!tB'S70!#Hb%!t:%O2g02g6Q6~Q70Q62Q5|Q6}!#j0$Q5XO2!#JB%6SQ6TQ!#I,$O3O4f9!}V-9!}b6!#I+9f6!#IXLO4!#]w%!#[Z:mO!#Y?%71O!#[C?rO3S72Q!#ZS4Q6<O2eQ5{g01AEQ5]!#De$O3O6Q!#`$$8Q!#`$$S73g02gP!s7'6f>f5O6!tp31=Q1:!#ry%vO2Q5XO3Q!tm41!#_m+!#sR-wO2S74O!#_6'72!yW1!{D,7!#_|'74!#Er&O!#_v92Q73O3Q6;O2S75O2e!$hd$BeS76Q1;fwfvO2fxf2!wV$5Q!sJ$!zV%!|2%!#3Q$fHfIO=!s2$K!s+$L!s+$M!u5$:!uo%f<Q4DQ19!$^_$!#DT'5S!%7%$!#nV&!sJ%2!%na$O!#pG2?O1fRO!#nY&!sR%3f2!sR$!#3W$!s<'4f!t2$:!se0AO1fT!se'!$`'&Y1l!t|$Yf0f?f2!#sZ1@O1fS!sY+?!t645f4!t6+!uE%UO1Q1w!#k;%Yf2f@f!#tW%!sF%T!ue-f@!#vA,!sy'6f5O3S77!s|$!#E},w!x4&0Q4z!#F>11\!sv&!{X$8O1S79O1S7:O2!sP0gQ1WQ!sF%;!s<'O2S7<O2Q2RQ!#~[%aQ11f!|w%C!s4%!#xQ$i!#{C$!%so$!sE$B!sK'!t/'!#Fz+7:Q7<g02iRS7!#JS$!$#`&1W!s%$!t1-!s1,2S!#Ku+0O1!uh&CQ79Q7<Q!so%!sr,\!sr+Q1g!$[R,!s\&g02j7Q78Q7;!s|&7;O2O<O<O<!#L;2UO2S7>!#Fj$fyO2S7?!#L8-7>O1S7@!s1$?O1S7AO3S7B!#L8B7>Q7@!tJ'@O2Q7?Q7!#q?&7AO2O<fHO4Q7B!#L89fzO2S7CO2S7DQ1[Q7!%TO$S7!#cG&!xu07CO1S7FO2S7GQ1aQ7F!#L5$7HO2S7IQ2QQ7DQ7EQ7GQ7H!#L5K7C!sp$!u'%!t+$J!#L5:!sQ%7J!#L50fO4Q7I!$:q2{O2O2S7K!#Jo-7K!#Kq0XO2S7L!sH0LO1S7M!sK,9fEO2S7N!sK0N!sm/:f~O2S7O!sH0O!sH/9f;O2S7P!sH0P!sH$!$,1W!$JZ-!#KoD!$1f'47!%-',!$[}Ef!~;1f!$fH,O!#Jk/!$,r,f=O2!#Zp$!#J,$!#I|$!#IsFO4!#3|2!x;$77!#{C$efAf4O6!sJ7fA!sI%!#}O1Df}f0O3S7QQ3HQ6IQ1Of~!#}H7WO2S7RO1S7SO2S7T!sa&!#}N5Ef~!#}N&6CQ1Op+01@!#}J-7MO2!sL&6f0!#<i:7!$<e'!#{>&2!#{>&!#s47g02j[S7UQ5Vf?g02k8S7VfY!#9Z$O6!tT%!#=:+V!#=:&fEO3!#An%!#Bf,WQ7W!#~J%7W!#~J,B!#~J%l:!vL+!uP$!v/'Q6IfWfCfFfEg02maf}fQO2f!$w\$!wU-!#_H$7!s;%af0Q1c!tM&!$v5,7R!|K&{O2S7Y!#5d'7S!|+$YO1S7ZO3S7[!#5\CRQ7!#7~&7SO2Q7YQ7Z!s7'ZO2O<fJO4Q7[!#5\:|O2S7\O2S7]Q1[Q7\!#5\%^!#5\7\O1S7_O2S7`Q1aQ7_!#5\%aO2S7bQ2QQ7]Q7^Q7`Q7a!#5\L\!sp$!u'%!t+$c!#5\;!sQ$7c!#5\0hO4Q7b!#5\2}!#5\$d!#4%/d!#5\0ZO2S7e!sH0e!#57/!#Mi$2S7f!sK0f!sK$5OQ!$9T5!#IY%!~k$iO!$9WK7X!$9W$Q5SfW!$+m$f3f1O@!yW&!$fx/7Q!#FY?!%cx%!|u01!|u@Q!|p%>Q7VfX!|k'f~!|h-D!|h+D!|h5O!$gd%g01@kS7gQ1C!s%$!#Hj$DQ!#re$@O1Q1FQ1C!t/%Q1<Q3D!$-E/!$/N,p+01Cf3O3!vn$!u3%!#GU%4S7hO3Q76Q1;!#N{'AO2!sY$Q5yf3O1f2f1O5!#7Q,R!s+$Pi2Z3eff!s3$Z!vW$!$/o/!sz+A!xh+i!t1$!#Hx&S7jQ1oQ5i!#Vd+5iQ5yf0O1f4O3S7k!u=4Ef5!u=%DQ5fQ5if0f3f2O4S7l!vc+Z!#9N/!t{&!s+$QQ1<g00AgS7m!t%4@f0O3f~g01EBS7n!xY$!$=$$!uM1j!wR-}f2O!%Pi%1|f!$6p$7o!tL;!y`%O2i2[2x8!tz$[Q1K!#SD&DQ1Ef~O!&8++!x@ABQ1K!v&%AQ7hO3S7pQ76Q!w'&!x&B!w{%S7q!w~>@f~!xw%A!wx,r!wx0!wg6D!td+CQ!wZIS7s!sr$!wX1f~!$7B$}Q!wQ+S7tO1S7u!t~3rQ!w9=S7vO2S7wO2S7xO2fwQ62Q7qQ7x!v|27p!~s+1<Q3FfI!u:$!$8h$!~~?JO2S7y!#5w$z!#<{L!#3+%DQ7Vf^!#<q-E!#r38D!#;U${!#3A'J!#3A$S7|!#3D-!u~%S7}!u'AI!zG%S7~!#5-SCQ7Vf]!u$/D!#]M0!tn&I!tn&80!tn/Q3FfJ!s[$f1O3S8!&IF%Q81!u#AK!#7+43!t|GEQ7Vf_!t|/F!v~9E!#dL$!u3&K!#7>4!tw%f5f0O1f!#fz-120!#[<,!#9R+7}!zA$F!$?4&f4!#4Y$f!#YD2!wK0!sR&5f4f3O4Q!v\2!s]0z!s]56f5f4O4Q!y'/!~/,D!{9$!~2%EQ5yf6O1!sW$5!#}8'!w?4LO2S8!wB3!t<&8f7f6O4!wNGFQ7Vf`!wN/G!yL-!#zI&0fL!w?,!t]&!#}i&!t]%MO!tZ:9f8f7!tZ/!#}u6!tZ%GQ7Vfaf1!tZ,H!y&9G!}&$83!#}{&fM!tl'!vr,H!sO&p+01IQ5yf:O1f9f8!vr$1<Q!#~4&!u5%O!u5;<f;f:!u50_!u5;JQ7Vfd!$Oa$!u5%K!u59J!u5%4!#~F&fP!u5'g01GcQ3D!$%N1!#|j$85!tH;KQ7Vfe!&JV$O6S86f<p+01L!$%[:K!tO%!#`{&5fQO3O4S88f0O8!xM$=!tS%86!#jd-!s{%!#o70;Q88O!$+#+!s^$>!u306!#Dv$!u09LQ7Vff!&Gt$O!t;0=p+01M!t;1<!uE9L!#3%,6fR!$&2'!xz+M!sL&p+01NQ5yf?O1f>f=!xz%!u&$!$'s08!w7%9!u,;NQ7Vfhf8!u,+3X!y5&!si+9!si%:!si;OQ7Vfi!&EQ$O6Q3D!uq,Ap!#w?$S8;!ut/@!ut9P!ut-:fV!ut%S8<!uw/Q!sO&S8!vu$RQ5yf1O1fBfA!#?k+0!#D\%!tS%@!sY%!wF0?!tP9O!ye%>!tS&9fU!wI+1<Q8;Q8<Q76Q!tJ,!vG0;!vG%?!vG;QQ7Vfkf;!w2&!u'&!#rp'Cp+01S!#rp-T!#rp1D!u+9!%Nn$8@!u+&>fZ!{k%A!#3L-U!sP&S8!sZ$V!u33?!{C?UQ7Vfo!#fv$O6O1S8Cf1fE!w80!$<h/C!tx9S!tx%!#Kd&=fY!v~%!#sg-8A!#DV-!t|'8!v<$Vf0O5!t<$!#ro0!uS$UO3S8E!$R[/Z!#mt$!#Ip,!uj0>!ww%F!um;TQ7Vfnf>!um,GQ!$S41Q8AQ2!$#O+S8HO2S8I!#?Q@[!#AR%8J!ti,8C!#q;$8K!t+/!vd8U!vd%L!vd&?f[!x^%M!sU,!sC+0!sC'NO!#og,S8OO2S8P!#u?-UO2g02o>Q8IQ8PQ7gQ2SQ8Of>Q!$PQ%!$78+>O2Q1[f!#gN$9fZO2S8Q!#68,5iQ8GQ5lQ8FO1S8RO3S8S!vS28AO3S8TO2f:Q62Q8SQ8TQ!$@|$8R!$@c08AO2O4!#vV&!}@$E!#sS4!yv&S8U!xc%8HO!#sYF!{}+V!#<#&<Q!wJ1!vv9Q8!#4O%O!#s]1e!}&,T!tb&!v}$Q8G!s-&AO5efD!#x4,D!#xlMA!#xl;0!sR,i2\2HspB212\!sR$!s+%!$,p20!$,pG0!$,p-!sx%2!sR'!s~%!#u\-ZQ62Q7sQ7w!#M[4!#79'!v0$BO3S8W!wL,@O2!x;$!#zf$!$]F,4!#zf%!$,y5!$\V,5!|N$!#43-3!#JT0x!wt5!u@$0S8X!#U|<5O3!#Uy4!#Q8'!#Uz+4f3!#ID,Z!$T|-!sO$O3S8Y!#8%+E!v9$!uq'DO2S8Z!ut98!ut&GO2S8[!uw>9!#3G%\!uz/!$H7,83!uz@]!uz=9O3S8^!u}4I!%e9$8_p!#F_$!v$&2f7!v$1!#8s0!uj'C!x];7!ug&AO2S8`!ug>8!ug&a!ug/6!#Ik0!ug>b!#3J/8!#8z%!t@4!#3=<EO2S8c!#3=,!tW?!#3<&c!#3<4!w?0!w-%!vr2!s3$!vu3f0!u4-c!u4&[!#7''!#5n-FO2S8d!#;S0f9!w-&J!tP2!xi0;!{e6K!{e+J!to/Jf9!to1S8e!{k&!tY-H!$'y&!tV+<!tV&MO2g00^]S8f!t^=>!t^6N!t^+M!t^/Mf<!t^1Q4wQ1:fQQ1:Q5!$<Z$0f1!$#U%FfEO3S8gfD!$$4%:Q8g!tx%!s]$!sM&GfFO!$$w$2Q19p-0f0g00]HS8hQ2fn10112Y0002!s%$!#73%]1!$+\$]Q1SQ5Xf0O6Q8hQ8fQ8hf0O2S8i!#6R$i2^4Hni!%?O$^!u0&T!s+$^!#8h10!$T0C!zw48d!zj-!#3+>!zj'd!zj9!|%FGO2S8jO!$061:!#7I3!$TY9H!#@p$k!tY,j!tY3Q!ys$!tV46u!tA1<!tA4!$Tr,!#Qo'0Q6t!t/,!sy&!#Um/!uQ,JO2S8l!uQ3=Q5lQ6\!$0y&!t;'!#Qm,!#Q['1Q8l!#Ju+!{O;?!{O6O!{O+N!{O/Nf=!~x7!#Un/!u6,L!u1%!u3/@!u3$_!u33!$Tk9N!#Ne,4!s~,MO2!#MC-!t$%AQ5lQ85!t$3!#N=,!#N''5!sq,N!sq'!v==C!v=6S!v=+R!v=/RfA!#=065ifCQ5l!#J++7O1O!$3M'5i!u0$9!#kc%!#LH7!#L6'!v|-R!u1%S8m!u4?2!u46W!#<<%np!#N]$!u7,VfE!#<?;!$cH/B!ww9R!ww-8!ty,Q!w++!#N<-m!s1+!u4;!v7$?!vG%FQ!t~81!t~3012RQ7g!sw=!wL+:!#NR$o!t-'!vB0V!xP+U!t?/U!wZ-!#Rd&:Q8U!wP%p!t[/Q5\Q!#Wq<SQ7Vfm!#Wq&S8q!#Pt%!ty$Q8q!us&:O1S8r!tn6U!tn+T!tn%Q8q!s4%8m!w0$!#LO%r!$+3,!#lz$[!se$!#lzD\O!#ht3!#ltGVQ7Vfp!#dL-W!yC9V!#ht/\O3!$&v38s!#jp%!tw/8JQ!#lUR!#VS%!ta-VQ8NO4S8tO!#l>1\!ym'3!#n<%8uQ8sQ3Ff]!uA$f2!s@'fG!|o$0!#j\E8u!#j\-5i!y1$o!#UbA:!y1'v!x^%8pO4S8w!#S5%!v&6!t&-?!v$B;!v$/!#Q%4;!#Q%&4Q!v@/!#SF$1!#TO/!&y8$f:Q!#TE&!t],8w!wb&!u8'!|I6!#\/$O4S8xO3f6Q2U!se,x!#T:%!#Gm$SO4O4fC!#R&A!#P|>!#QJe0!$X<20!$X<O!t@9!$Hh/Q62Q7uQ7vQ7t!}o2Fp!#}o&!}oA!&b2$2S8y!}rTAQ7Vf[!|7/!#879A!}r0G!x3'zO!#sk3S8{!t}AF!t}'|!~6T@Q7VfZ!t}/A!#Ly,X!tn+F!tn'}!~M3G!s[$!#we$~!#we&~!u#AHO!#weXBQ7Vf\!t|/!#=x,6Y!t|+H!#5`4!#3x%2!#wVK8{!#3x'!$#Y%!#wP3!w60!sL'Q!vA2!sW0y!sW8!xb-Q8h!#GP'!#xW0!sT+0O!#ud4!$#X$!sU7!#uWE!$#[%!#uW,!$#[,!$#I'1!$#I&O3!ts%!#F4,!#x`4!tM5!#to;!#v~%!#to,H!#LP54!#vl,4w!t64!s6'!s-$p-0f0Q8hQ2fi2_1m!#OP$F00023012C12_12R!x`&!#ON$!tu'!#uD<HQ7Vfb!#uD&p!#x-$!tu+!#Ll&5fN!tu%!#PF'i!#_h3T!#`htQ7ueQ!#`Q68WQ8X!yC$!$3h&3!$3h,3O1O2f0Q!#^'38]!sZ01!sZ-1O1!#FS/PQ8b!$3y,}p+01F!sV,!s5&fXfYO4!uu&!#8,_!#h'%4O4i2`5Hcha!&N6$`i2a4Hbs!&-?$a!s+$L!s+$!$Z>$!$ZD/i2b3bs!%41$bi2c2b!t>%c!t^&!#Uq%102!w<%?!$Xz$4f3!$mi%M!s+$Yi2d2CA!s2$d!t:'212Li2e4Him!&Q|$ei2f6Hcnt3!#<v$fi2g3Hs!sC%g!s+$0i2h1!y@%hi2i2Hw!t]$ii2j4Hfd!$ZL$j!#VT<i2k1!ui%ki2l4Hleq!s4$li2m5Hlen!#W>$mi2n3Ho!#YE$n!wB?!sp%o2Hh!sR$oi2p5Hmin!'L/$pi2q5Hbuf!%/`$qi2r4H!'LL&r!xBH2!#>cBi2s6Hioto!%1t$s!#j_'!s|:i2t4Hrom!s4$t!tRCi2u4Htot!s4$u!sTEv4Hcn!sT%v!tXEw3Ha!#7w$w!sSEx3Ha!s3%x!tVEy3Hfd!s3$y!sSEz4Hsvc!s4$z!tVE{4!x?+{i2|2!t6&|i2}2m!&-b$}i2~2m!sJ%~o").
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
Lemma vm_only_vdso : forall m m', vm_only m m' ->
  m_kernel m' = m_kernel m /\ vdso_top (m_vmmaps m') = vdso_top (m_vmmaps m).
Proof.
  intros m m' (_ & _ & _ & _ & _ & _ & _ & HA & _ & HK & HB). split; [exact HK|].
  unfold vdso_top, mmap_top. rewrite HA, HB. reflexivity.
Qed.

Lemma vm_only_with_vmmaps : forall h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) -> vm_only m (with_vmmaps h m).
Proof. intros h m H Hb. repeat split; auto. unfold alloc_top. rewrite m_vmmaps_with_vmmaps, H. reflexivity. Qed.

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

(* also closes the vm_mmap_base side condition (same shape as vm_init_sp). *)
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#/r/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0010S10g001SS11g0021S12Q!s%1g002VO1O1O1S13!s/%O1S14O1S15Q!s%1g010iS16g00eIg01L<S17g004SS18g004mS19g02oXS1:f5f4f2O3g006MS1;O3Q18Q19g030[S1<!sF'Q1;O3O2!sC+1_S1=g032dS1>f1O1g033[S1?f1O1f8g034RS1@g00?0S1AQ14f7O2O1O4g00\hS1BO3pB1000g035Pf5O1Q19!s%$!t0&6US1Cg0373S1Df0!sF,Dg037QS1Ef5!u|%FQ1;!sC/8XS1Gf7!sC%HQ1B!sC%g022US1If9!t|$9XS1Jf7!s~,:f8f7f5O3S1K!sx-<!s=,L!s=+g03:^S1M!sB,N!s?+;hS1Og03<ES1Pg01U6S1QQ!uz%:O2S1RQ1@!s6&9O2S1SO1S1TO2S1UO2S1V!uE/Q1OQ1Ug03=>S1WQ1?f!xm%2O1S1X!uR+!uo%>6S1Yg02HMS1ZQ1Rg03>SS1[O2g009iS1\!s^%]!vO2?KS1^Q1\Q1R!sG%_Q1Bg03?hS1`Q1`Q!wO$@ES1ag03A?S1b!tX+S1cf:g009CS1dQ14Q!u@%eO3S1fg03B9S1gg03C4S1h!s\-if:Q1eO3O2S1jQ1ag02j[S1kg000PS1l!{2%O2S1mQ1cQ1iO3!sX&S1nO2Q1fO2n010!s#$20001!s4MQ1B!s7-100!so[S1o!s71O2!|7$g00AgS1pQ18g03CjS1q!w3$q!x@$Ef6!uz%rg03E4S1sf5g03F>S1tg03G6S1uO1f4g00;]S1vg00o;S1wO1O4S1x!sp-Gf8!sp%yg00<XS1zg007KS1{Q1qg00=:S1|g00a9S1}f4O1g025QS1~!|+$2g03GkS20Q1sf5Q!tK$I5S21O1f4Q1vQ!tA%i201xi211fn10112!uc$1012100!tZ'If:!|W&qQ1Jf8O1Q1xQ2!vw1!sT+:f9f8f6O3S22!s:'=Q1>f4O1Q1?f4O1f;!|3$RO1S23O4S24Q20Q16Q1qf5g0000S25Q!y=%25Q10Q11Q!#5q'2S2!sP$4!sB$mQ1qf2Q25g00mdS27Q1qf1Q!sf'g00n\O2S28Q1qf!ts&g03IiS29g03K1S2:f5O2S2;!sv,3g03L1S2<f:!vI+2S2=g03M;S2>i222zsi231pi241l!vZ%2!v%%20123124S2?!uv'C!|s%NES2@Q1?f:O1g03OMS2AQ1>f:O1O1fA!#3@+@O2S2BO1S2Cf5O5S2Dg03PBS2Ef>f:Q2CO3S2F!xR$QOS2Gf3g008CS2HQ1mg008cS2I!|s%f5Q!}q%2CO2S2JO4S2K!uK$mO1S2LO3S2MO2O2Q2<g03RUS2Nf>f5Q2Jg03S[S2Og03TUS2PQ!~x%!t|$S2QQ!t<$Q2KQ!~Z%!s>&RO3S2Sg03ULS2T!s?-Ug03VFS2V!s:-Wg03WAS2X!s:-Yg03X6S2Z!s:-[g03XmS2\!s:-]g03YhS2^!s:-_O8f:O2O!{H,2Q2>!~n?Q2>i25;eff_copyins!x;%5!sU%!x;'!sM$6:!sM&iesi272m0!sR%6!sR,7!sR'8!sR$unmap!sx&8!sx69!sL$write!sL&9!sL1i2:3effi2;1rn0112:00016112;129122128126125!#5\2!z8%<!}D,`!s:&!||0Q25Q!|]43!s<$!|X,!|K0Q!|7/2Q2=!u?$<2u!u7&<!{l3a!{l,2DQ2Gf2Q!z0+Q!z'+Q2OQ2PQ2QQ2S!yp,2UO3Q2WQ2YQ2[Q2]Q!xPY!xA;!x,==9eff_zero!uM&=!sc:!wv2!wj7=12<!wj?M!wj,b!s:'OQ1PQ!#?@';O2S2cQ23O2S2dO2S2eg03ZaS2ff;Q23f5f4O4S2g!#95,OQ2dQ!#?<$4!#?<'2h!xj$!sK+YQ1ZQ2cQ1[O2Q!#?$%2iQ!#9~/^Q1\Q2c!sB%j!sf-CQ1a!~r&!t0$S2kf;!#3t&!ty$lO3S2mQ1g!#3%%!sM&nf;Q2lO!sI$o!zHo!s=&Gf4!yY'!#5\&C!tf&!#6a'BO2S2pO1S2qO2S2rO4S2sQ!#5f$t!#5d&\6S2ufCQ2rg03]>S2vQ1?f<O1!s:$O3f<!zFA!{w01!{w'w!v_+g00Z:S2xQ14f5fAO3S2y!|0&!u51AQ!#7`$z!tp&{O2O2S2|!tu%^LS2}f>!sL$!|V-R!sl'zg03_VS2~Q2U!uu&AO2S30Q1QQ30!s9%Q2JO2O2O3!}$b1!}$X!|sn!v|'aQ1k!uu$kQ2nO3!z2&S31!z0b!#4~&!wD$!#4o$!w?2!w<&Q2RO3S32!s7-!#4}~!#4}<!v{nS33!uu'm!vfbw!vf1!{#-g03`RS34!#=o%!{d%3!zC~!zCv!#GE/!tk4!s4<!#LYQ9!#FL$adS35!#9<&!vu'eQ!#8^'!#8E-!#8,-!#7u-!#70;!#6}G3Q2w!vH+2!vH1S36!#7N-!#5S&Q1CQ!#5E$3Q!#5#%37g03bhS38f>f:!#5L%!#>g%!y61d4S39!y6R!tn+<!x84!sL,!yN]!y6F2!#4S2!#4;A2!wFD!#K%,37Q2F!#B4,!#4C032Q2U!#4&~!#4&?8!sV:!vRI!#F`%S3:!#4&B!vJ?!zD:!z2$e;S3;!z2CfLS3<!z2~!z2~!z2%!#4B~!#4B3gXS3=!#4Ba31Q33!#9]D!|;G1`!|>$!#BI$!#X]$hfO1O3O2S3>!#L5$!u@00!w[20!w[:0!{SL!#9O`!{k+?!wori[S3@!wof:Q!til!zgZ!s4M!#`{43A!tR4O3O1!#i=$f0!#i0$Q1CQ1DQ1;!#i#,Q1E!#LF$!#fX0G!#a>$!#fC,I!#^x$Jf6!#he-7f6f4O3!#hb/!s:5M!s:,!s7%!#P-'S!#LA+8O2O1S3BO2S3CO2!#h823C!#Ou%2!#Ou&!#h0-!#Or%1S!#Or-!si1!#gl$S!s`+!#gd%!#Ol+!t#$S3Df9!#N+%!tZ%EO3S3F!#Ol+!sM&Gf9Q3E!#n7$!#Hz&3DQ3GO3!s@,3F!#g0~!#g0I!yA3H!#g0%!y'$!#f{'FQ1sf4Q1tQ1uO1f3!#e;+S3I!sK'HQ1zQ1{!s2$|Q1}f3O1Q1~!yC$2!|^$!sj&21!sj1!#31$!tS$!#eu39!#eu-7O1Q3I!#eu;K!s/'=Q1>!tL%?f3O1f:Q1TO4S3J!#[d+4!#?{Y!#7C,<f9!#dp,3K!#5K'2!tg%!#5K&S3L!tg'!#DG$@Q1?!uO$!#dQ$9O1O1f@!{S,?!{S%Mf5O5S3NQ2Ef=f9Q3MO3S3OO2!#E-%!#SM0!#d:&3MO2S3PO4S3Q!#SX$3R!#]$,=f5Q3P!#Ar%!{A%!tN$S3!#]1&3Q!{2&!s>&TO3S3UQ!#cv$!s:&VQ!#cq$!s5&WQ!#cl$!s5&XQ!#cg$!s5&YQ!#cb$!s5&ZQ!#c]$!s5&[O8f9!#C0~!#C0q!}>3!xG%!xP'!yyE!#[=N!yj-!#bY23\!yj,3N!#YO$!xW=3SQ3U!xN,3VO3Q3WQ3XQ3YQ3ZQ!wL~!wL4!#bL}N!s/'VQ2f!~T$f4f3O4S3]!s@'X!#`s,]Q!#4k+_!s>-j!x/o!s=&!#`F5B!#`F+30O1S3^O2S3_O4S3`!}p&a!x=&ufBQ3_Q!#`2$;O1!s5$O3f;!#`2U3!#e_'C!#Db&f@O3S3c!#`,7@Q!#3S$d!ta&e!#R+$f!#Jc%=!sG$!y}-T!y}'dQ2~Q3VQ2BQ1Q!s+$AQ14Q3P!#_q'!z@_!#_q~!#_qOn!yCa!}~+!vp&N!vp4!vm+!#70$g!s7-!}}~!}}~!}}-S3h!vf'f!vfbb!vf1!zX/!#_T$9O1!{3%3!y~~!y~v!#R8~!#R80Q35!$26&!#6G+!#69h!#B2I3b!vC+2!vC1S3iQ!#_O9!#4g$3Q!#4I&jQ38f=f9!#4i%!#X>'!y#-9!y#R!td+!#_E~!#_EP!#4#A!#FHC!#Ek-3jQ!#E-$!#4/73gQ3V!#3n~!#3n?!#_Eik!#3nB!vJ@!z:93jQ3;!z$B<!z$~!z$~!z$%!#4%~!#4%2=!#4%bnQ3h!#9:D!|+G3>!#HH%!tw/!#^r~!#^r_l!wNq@!wNfkQ!tdl!#^m~!#^m8!tO4O3S3mg00YCS3n!u\$!#^h3r!#\<,y!#^V/:!#^V$8!sR+2!#]S,2`!s2-b!s/'e!s;-h!ss,2i!s>-j!#]<+2oQ31O2Q2m!#\=~!#\=;S3!$D91S3p!s71O!#61$9p-0f0g00]HS3qg00]eS3ri2>1b!{I$>!sV&0i2?1epB012?S3sg00^AS3tQ1;f1O6Q!sa$^]Q3qf0O2S3ui2@2H1pB212@i2A2H0!sb$AQ1pQ3mO1S3vei2B1H!s=$B!#cZ%!vg&!#d%%!#a>%!$N+$;Q!u83!#^P%p!#^S0Df1O1Q1sf6!#^W'5!#^W-!$/2'DQ1G!#X=$!#^`25!#^`$8!#^`,6!#^`'5!#^`>S3!$46'If;!#^c-9O1Q3w!$EZ=:f9f7O3S3y!s:'=Q1>!tZ%?f5O1f<Q1@Q2cO1S3zO4S3{!#W{+6!#?TX!#^v0;!#^v-|!#5O'2!tz%!#5O&S3}!to'!#^v,;!#^v';O1!#Rh$^!#^g$~Q2Ef?f;Q3^O3S40O!#^g:3_O4S41!#R/$42!#Y',?!sD$!#^\/!t4$S4!sm'41!#^\%!s>&4O3S45!#^\%!s:&6!#^\%!s5&7!#^\%!s5&8!#^\%!s5&9!#^\%!s5&:!#^\%!s5&;O8f;!#^\~!#^\~!#^\'<!z2+4<!s:&!yjE!#Y^O|!#An1!y[,4=!y[,3~!#X1$!xb=43Q45!xY,46O3Q47Q48Q49Q4:Q!wW~!wW4!$B5~!wW,>!s:'!$B50<O2S4?Q3zO2S4@O2S4AQ2ff<Q3zf6f5O4S4B!#56,OQ4@!#q9%5O!$B0&4C!#>U,!#q<&4?!$B0/4DQ!#6#/^Q1\Q4!#ix$4E!sf-!#qB,!$^=$4Ff<!#ij&!tt$GO3S4H!#qB+!sM&If<Q4GO3O2S4J!z0o!s=&!#`h5D!$B02CO2S4KO1S4LO2S4MO4S4N!#4-%!#N7&ufDQ4M!#`r%=O1!s5$O3f=!#`rU4P!vU,!#`r&BO3S4Q!#gP%aO2O2S4R!#Kw%?!#b>%!{j+!uI'3`Q2~Q46Q2pQ1Q!s+$!#`T$_!#`T'!|,_!$AG~!$AGW4FQ4IO3!yI&S4S!yGa!#4''!w0&N!w04!w,+!#9@$T!s7-!#4&~!#4&~!#4&'S4U!uu'H!vfbP!vf1!zp/!#`l$!#j3/!#`l~!#`l~!#`l~qQ35!#8D&!vk'AQ!#7k'!#7R-!#7:-!#7&-!#6=;!#D$I4P!vC+2!vC1S4VQ!#`l9!#4a$3!#4a'WQ38f?f;!x\%!#Yj+!y#-9!y#R!td+!#`l~!#`lP!#4#A!#`lD!#Ga,4WQ!#G3$!#4/74TQ46!#3n~!#3n?!#`lh4X!#3nB!#3c?!z:94WQ3;!z$B<!z$~!z$~!z$%!#`l~!#`l4!#4%aSQ4U!#9:D!#`lJ|Q!#`l~!#`lm4Y!wNq@!wNfXQ!tdl!#`l~!#`l&S4Z!tRB!$@[0G!%%R-!#[e5!#`k,;!#`k$!$9Z&9Q3y!#`2+4<!s2->!s/'A!s;-C!ss,4D!s>-E!#`k+4JQ4SO2Q4H!$>&~!$>&I!#^E?!#]o06!#]o$9!#]o,7!#]o'6!#]o>!s}'If<!#]l-:!#_Q$7!#_Q'!sk-S4[!#^,=;f:f8O3S4!$5H'=Q1>!tp%?f6O1f=Q1@Q4?O1S4]O4S4^!#WA+7!#<mX!#^,0<!#^,,4_!~h+2!tz%!~h'S4!$t4&!#^,-<!#^,'<O1!$j{$qf5O5S4aQ2Ef@f<Q2qO3S4bO!#^,:2rO4S4c!#P}%d!#XI,@!sD$!#^,/!t4$S4e!#XR&c!#SS%!s>&fO3S4g!#^,%!s:&h!#^,%!s5&i!#^,%!s5&j!#^,%!s5&k!#^,%!s5&l!#^,%!s5&mO8f<!#^,~!#^,~!#^,,!z2+!#mF$qQ!yjE!#V{N!y[-!#^,3o!y[,4a!#^,%!xb<4eQ4g!xY,4hO3Q4iQ4jQ4kQ4lQ!wW~!wW4!#^,~!wW,p!s:'!#^,0=O2S4qQ4]O2S4rO2S4sQ2ff=Q4]f7f6O4S4t!#5G'Q1OQ4r!#^,%6!#^,+u!#^,6q!#^,0vQ4[!sJ-!#^,$q!sB%w!#^,8!%5K$4xf=!#\E%!tt%yO3S4z!#^,+!sM&{f=Q4y!#^,$|!z0o!s=&!#^,5E!#^,2DO2S4}O1S4~O2S50O4Q2LO3!zB&ufEQ50!#^#%>O1!s5$O3f>!#^#U5!xR+!#^#+CO3S52!$?s%tO2O2S53!#I2%@fC!{d1f!uC'sQ2~Q4hQ4KQ1Q!s+$!$xH$r!#^#+!|#^!#^#~!#^#XxQ4{O3!yC&S54!yAa!#3}'!w0&N!w04!w,+4fO3S55!s7-!#3|~!#3|~!#3|'S56!#86&z!vfa!{6+!zp6!#^#$!%&@/!#^#~!#^#~!#^#~qQ35!#8>&!w\'sQ!#7e'!#7L-!#74-!#6|-!#67;!#CzI5!w3,2!vC1S57Q!#^#95!#CF&!#4a%8Q38f@f<!x\%!#V}+!y#-9!y#R!td+!#^#~!#^#P!#4#A!#H8C!#G[-58Q!#G,$!#4/755Q4h!#3n~!#3n?!#^#h59!#3nB!#3c?!z:958Q3;!z$B<!z$~!z$~!z$%!#^#~!#^#4!#4%`54Q56!#9:D!#^#I!#JG$!tw/!#^#~!#^#^5:!wNq@!wNf9Q!tdl!$?m~!$?m8!#]n3!%Vi+!#]n/f0!#YU'!#\l$\!#\x,n!s2-p!s/'s!s;-u!#]Y,v!s>-w!#]Y,|Q54O2Q4z!#]Y~!#]Y;!#]K6f!#\G,;!#\G$8!#\G'7!#\G,5;!#\G=<f;f9O3S5!$4B&!#\G$7!#\G$7O1f>Q1@Q4qO1S5=O4S5>!#U[+8!#;5X!#\G0=!#\G,5?!}0+2!tz%!}0'S5@!to'!#\G,=!#\G'=O1!$,D$Lf5O5S5AQ2EfAf=Q4LO3S5B!#\G;4MO4S5C!#\G$5D!#Vc,A!sD$!#\G/!t4$S5E!sm&5C!#Qm%!s>&FO3S5G!#\G%!s:&H!#\G%!s5&I!#\G%!s5&J!#\G%!s5&K!#\G%!s5&L!#\G%!s5&MO8f=!#\G~!#\G~!#\G,!z2&!s7&!ygE!#U:N!yX-!#\D25!$p$'CQ5A!#Sa$!x_=5EQ5G!xV,5HO3Q5IQ5JQ5KQ5LQ!wT~!wT4!#\D~!wT2!#\A1>O2S5OQ5=O2S5PO2S5QQ2ff>Q5=f8f7O4S5R!s`'DQ1OQ5P!#\A%7!#\A'5S!#\A55O!#\A/5TQ5;!sJ-^Q1\Q5O!sB%U!#\A8!%rB$5Vf>!#ZY%!tt%WO3S5X!#\A+!sM&Yf>Q5WO3O2S5Z!z,o!s=&!#\A5F!#\A2EO2S5[O1S5\O2S5]!#\A2FQ5]!#\A%?O1!s5$O3f?!#\AV^!vO,!#\A&DO3S5_!#d|%O!#N^$`!#GL%A!$<f%!{a+F!#e#&NQ2~Q5HQ4}Q1Q!s+$AQ14Q4M!#\A'!{|_!#\A~!#\AW5VQ5YO3!yC&S5a!yAa!#3z'!w0&N!w04!w,+!#94$b!s7-!#3y~!#3y~!#3y'S5c!uu'X!vfb^!vf1!zp/!#\A$!$D[/!#\A~!#\A~!#\A~qQ35!#<i2QQ!#7e'!#7L-!#74-!#6|-!#67;!#\AJ^!vC+2!vC1S5dQ!#\A:_!#C@$!#4a&eQ38fAf=!x\%!#U?+!y#-9!y#R!td+!#\A~!#\AQa!#H2`!#GU-5eQ!#G#$!#4/75bQ5H!#3n~!#3n?!#\Aif!#3nB!vJ@!z:95eQ3;!z$B<!z$~!z$~!z$%!#\A~!#\A4!#4%aaQ5c!#9:D!#\AI!#JD$!tw/!#\A~!#\A_g!wNq@!wNffQ!tdl!#\A~!#\A&!%TX9!$:Q%!&6o$6mS5!%6D$!uk%!#Y`00Q!#Y:6!s}'012>g03jcS5i!$7B8!#]3%f0O6!$q6%3yQ19g00XiS5jQ19f0O2S5k!tj&4\f0!wh&!tz%:f=f<f:O3!s>%7!s>%f!u5%S5l!sN'<f>f=f!s:$m!sB&n!&BV&!#Zx%:!#Zx$!%c%%CO4Q!&B++!#_9/!%Uv-<f?f>f<O3S5o!s=-M!s='!s7'!#PK&30!&2m$5p!%Ve45p!#P0%:O!%Ve<30!%VeA30!%Ve62Q!%eN%S5qQ1gQ2R!s6&!%VB-2QQ2RO3!s@,5q!#`c~!#`c,!#`U7!#T$'=!$r-%Q!$Me+^O4S5r!#Xn+<!#>KX!#_W0A!#_W-s!#4F'2!tt%!#4F&S5!$2J'!#_W,A!#_W'AO1O1fH!#R;+GO2S5uO1S5v!#_i$wQ2EfEfAQ5vO3S5xO!%Sz@5vO2S5yO4S5!&$T%5{!#Z;,Ef5Q5y!#_t/!tQ$S5|!#ZD&z!#UH%!s>&}O3S5~!#_t%!s:%60!#_t%!s5&1!#_t%!s5&2!#_t%!s5&3!#_t%!s5&4!#_t%!s5&5O8fA!#A[~!#A[SS66!#A^A67!zO3!xP%<f@f?f=O3S6!~`%qQ!z5E!#XvOs!#A01!y~,69!y~,5w!#_}%!xh<5|Q5~!x_,60O3Q61Q62Q63Q64Q!w]~!w]4!#_}~!wW'!s7'!#6X&2pQ3^O2S6:O2S6;Q2f!$~;$<f;O4S6!#l4'DQ1OQ6:!#6i%;!#_s'6=!#_s52p!#_s/6>Q1sf<!#:h'!%$8+4S6?!sc-!&7`$p!s[%@!#`4243!$[X%S6AQ1gQ44!s6&O2S6B!yqo!s=&!#_i5J!#_i2I!t{%CO2S6D!#_f2JQ6D!#_f%CO1!s5$O3fC!#_fU6E!v%,!#_f&HO3S6FQ!%Uv6HQ5yO4S6G!#5O$6HO2O2S6I!#K7%E!sG$!{h-}!sg&6GQ2~Q6!&6`%fHO2S6JQ1QQ6J!#`6%5y!#`6'!|5_!$=Q~!$=QX3Q44O!yx,K!yfa!#43'!w:&N!w:4!w7+5}O3S6L!s7,!#42~!#42~!#42+S6M!uu'A!vfbE!vf1!zz/!#`6$AO1!{U%3!z>~!z>v!#`6~!#`64!#8L06;Q!#8$'!#7g-6>Q!#76'!#6~-!#6\;!#DSI6E!vC+2!vC1S6NQ!#`69!#51$3Q!#4k&OQ38fEfA!#53%!#Y4'!y#-9!y#R!td+!#`6~!#`6P!#4#A!#`6D!#H4,6OQ!#GL$!#4/76LQ60!#3n~!#3n?!#`6h6P!#3nB!#3c?!z:96OQ3;!z$B<!z$~!z$~!z$%!#`6~!#`64!#4%aKQ6M!#9:D!#`6JsQ!#`6~!#`6m6Q!wNq@!wNfPQ!tdl!#`6x!#`$/i2C5HdeclpB112Ci2D4Emod!s4$Df1!#]2%5<!#Y;%!#^B%Q1;!#^#$6R!#^C+!#^k%!s?&S!#^@19!#YY$!%b-%MO4S6TQ1BO3S6U!#^F%!#aB%BQ19Q6R!$<#420Q!#SQ3!uB/!#aK$!sa$6!sd-!{q$0Q!#TUB!sq&f;!&n^%26O1S6!%'#%O1S6WQ6W!|I%O!|F&O1S6X!|}'!t>'!}4+0Q!#CH62!}%,!z5'29Q2:f6O2S6Y!sZ,4Q2<fG!#[|,6Z!|4+!#>^$!}<,1!#7<&!#[y'G!#[y'GO1O1fN!#NK+MO2S6[O1S6\f6O5Q2EfKfGQ6\O3S6]!#[v$!#O936!#O9%6\O2S6^O4S6_!#O,%O2S6!$&F&Kf6Q6^!#[v/!tN$S6a!#I1&_!#[v%!s>&bO3!#[s%!s7&c!#[s%!s5&d!#[s%!s5&e!#[s%!s5&f!#[s%!s5&g!#[s%!s5&hO8fG!#=@OS6i!#9U:S6j!#9X:S6kQ!#=IQ!z+'!#7I'!yU-!xn%0Q!s|?!sd%!#7q'!z;/7!sd&!t}<!sd'!#8L'!sd/!#8[%!u~=!sd'0Q2!#gF'!#l#2!u;+5Q2<fH!{'/l!{'NH!{'+H!{'$O!{',NO2S6!}M$nf7!{'%LfHQ6n!#VW$Gf5!{$37!{$'nO2S6oO4S6p!{$+!z}&Lf7Q6o!z}0!tH$S6q!z}'p!z}&!s>&r!z}+!s7$!zz&!s2&X!s2-Z!s2-\!s2-^!s2+O8fH!zk1S6s!znB!wS-!y]=!w9=!zC+!s[%6Z!%gZ$6tQ3n!s7$l!wY$qp-0f0Q3rQ3qQ3qi2E1ci2F1mi2G3evsn0112E00032012F12G0!#75&?S6uQ3tQ20f0O6!sf$upB212A!%cZ&pQ6tO1e!v{$W!u4'>!tW&v!tW&2>!tW0q!tZ%!tF?!tCDvO1eS6w!s8$=!s+$3f1f0O2S6x!vL%4!vL&!#\M%Q6`!{V<!yT$Mf8!#^72OO2S6y!x:%z!yn0I!yV%{!ze38Q6zO4!y{&!sK&|!y{+I!y{-I!y{-I!y{-I!y{-I!y{-I!y{&I!y{3}!y{4!ym,!y/&s!wV&~!y/'}Q!xFF~O1eQ6w!wm$>01!t&%!sL$>!s:0!%iy$>Q28Q6XQ!wZ&5!wZ07!#a%%4!sY%!wZ+2!$]@$7O1!s^'!#x;$7!s^'1!s^1!y>%4!z+&!sY&8!t912!t9:6Q6V!sY'9!sY13!sY8!u>-6!t7-!z+%9i2H7eff_ret!s7$Hf5f4f3f2!s{$6i2I1!|h%I01!#@A$H!#F~1i2J2_!%m3$J!#Ah06Q1qf;Q2!#tfd@!#<&0!#7`I@!#7`'@O1O1fG!{y,FO2S74O1S75f5!#7`$Df@Q75!#7`&!#tZ;75O2S76O4S77!#7`2Df5Q76!|p0!tH$S78!su&77!|c&!s>&9!|c+@!|c-@!|c-@!|c-@!|c-@!|c-@!|c&@!#Ug~!#Ugq!#G[/eQ6Tf0g02g6Q6RQ5nQ5j!x?$;O2S7:O3O1!$%v%C!s+$D!#IL%5<Q1B!#J1/B!#Ip$7;Q6SO2Q!#IM+m!sV$!$&E&5o!$&E1<fAf@f>!$&E+7;Q5l!#J]1>!#J]$!%':$4~!$%wHMfCfBf@O3S7<!s:'!#r1&5[Q4~O2S7=!$%c47=!#qx%>O!$%c<5[!$%cA5[O!&YJ;!t#$S7>!%,W%S7?!$RY+!sB&@!sB&!$%{-7>Q7@O3!s@,7?!$%{{!$%mE?!w[%!$RT%\O!'3I,@!#4&7!#shN2<fE!#:D,7A!{S+!#zj27!%l='!#4,&E!#4,'EO1O1fL!#4,+KO2S7CO1S7D!#4,$!#rw5!#3w'DO2S7EO4S7F!#3w2If5Q7E!#3w/!t:$S7!$\n&7F!x?&!s>&HO3!s@,!#4$$!s@&IO3!#4,%!s7&J!#40%!s5&K!#43%!s5&L!#46%!s5&M!#49%!s5&NO8fE!#om~!#omSS7O!#opA7P!z:3!x>%MfDfCfA!#}#474Q5\O2S7QO2S7RQ2f!z@$f@f?O4S7S!sV'!~,%Q!~,&?!~,'S7T!#}#574!#}#/7UQ1sf@!#}#'?!vo+4S7V!sc-!~L$74!s[%W!#}#2!y2%!tI$S7X!$[e%S7Y!~O,!sB&Z!sB&O2S7[!|Ul7A!s='!#U+5NQ6^O4S7\!#{H$7]!{E&u!s@$!#}'%GO1!sO%3fG!#}'U7!$]k5!t;$_!}28LQ!}#%!&U^%7!%dj$7b!#h+%I!sG$!},&7GQ7H!|b'`Q2~Q7I!~E&LO2S7c!yA$c!#}'%7E!#}''7JQ7KQ7LQ7MQ!|?S!#uk~!#ukGS7d!vp'!#8f'XQ7ZO3!ys+e!yUa!#6O'!w=&N!w=4!w:+7HO3S7f!s7-I!v~b!#}-~!#}-H7!&uz&7Y!vfb^!vf1!z}/!#}-$EO1!{X%3!zA~!zAwh!#}1~!#}15!#8V07RQ!#82'!#7q-7UQ!#7@'!#70-!#6N;!#LvI7!$^A<7!&TK;!#57$3Q!#4q&jQ38fIfE!#59%!#6i%!y&09!y&R!td+!#}1~!#}1P!#4&A!#Q4N!#Cy,!#Q$;7jQ2EfIfEQ7D!$8b'!#4^47fQ7I!#4E~!#4E?!#}]h7k!#4EB!#4:?!zf97jQ3;!zTB<!zT~!zT~!zT%!#}]~!#}]4!#4UaeQ7g!#9iD!|XG3>!|M&!tw/!#}]~!#}]^7!&Tws!wNekQ7!&Tw~!&TwV!#{31!#}F$K4Enoa!s4$K!#}F'68!#}F'7;Q6R!#YC1=!#Tf$!$ix%LO4S7m!#|z$7n!#|zL!#Ns3!#|zL!#OwB!#hN&?Q15Q6VQ!#|j0!#|bH!#5h,!#|b5!#|X-3Q2<fK!#Vj-o!#4q1!|7,1!#67&!#Vg$K!#Vg'KO1O1f!'x6,Q!#Ov$p!#|R$!#c]5!#|A&7pO2S7qO4S7r!#|A+7s!#:i%Of6Q7q!#Vg/!t:$S7t!#HD&r!#PW%!s>$!#Vd+r!#Vd%!s=+V!s4+!#V^%!s2&Z!s2-\!s2-^!sd,8fK!#|7P7u!#8/:S7v!#82:S7w!#3aR!#|7F!s|?!sd%!#IA'!#|75!t}=!#|7F!u~=!#|7O4Q2<fL!zb/x!zbKL!zb+L!zb$!'>Z,!'~:$7y!#|1$!#Uw5!#{{&7yO2S7zO4S7{!#^H2Pf7Q7!#u30!t7$!zE'{!z\&L!z\1{!z\&L!z\0L!z\-L!z\-L!z\-L!z\-!sd%8fL!#u'17|Q!#|$d!w&>!yN+!s[%7o!#uw$7}!#uw%7x!#uwE7}O1eQ!#sv+!t1%!#sv&7s!y+<!w>$Q!#ye4SO2!ut%~!wU0M!wU-!#y_,7~O4S80!we&M!we080!we&M!we0M!we-M!we-M!we-M!we-!sd%8fM!we281Q!#yjB7|!vq%82!vq&81!vqF82!#yjQ!#yO:!#y/:!#~[+!sV2!#xQV!#xF6!#xA@!#x;;?Q2!#k7dD!#8-0!#3dFD!#3d'DO1O1fK!zL,JO2S83O1S84!#k1C84O2S85O4S86!#3g2Hf5Q85!{80D!{8-86!{$&D!{$16!{$&D!{$0D!{$-D!{$-D!{$-D!{$-!sd%8fD!#]X~!#]Xq!#x/17mf0g02o>!#D;$Q!#w|5K!#Dg,B!#Dg'7;O2Q!#DA'1q!s%'!z8&f2!t7&S87Q!s%%!#kg'83Q6C!x2$!#4r%!#wI,0!#vn2!#e|$7DO2!#ko%!#o1$88!#vy97!'z9089!#v|57!'z9$8:!#w#27G!#Q~%S8;Q1gQ7H!s6&!#vg/G!#c`$8<!sC,8;!#vj^!%Zi72ffMQ1@Q7cO1S8=fGfFO!|p+!v9'6[Q8=!v9+FO!#z1&!#o#46!#z1/S8>Q1sfG!#o#'F!#o#+!s`-!vL$6[!sX%?!#n|8!tC$S8@fM!}e'=O2S8AO3S8B!#o/+!sM&CfMQ8AO3O2S8Df!$tI&!vz+8@Q8CO3S8E!sN&S8Ff7!sL&8Bf6!%';3!s4>!#NT^O!%,6-6Rg03l:fLQ7DfFfEO!#7a$J!za-CQ84!wN+D!wN+1!{G7!zr'8>!zZ,8?!zJ,8DQ8FO2Q8B!ykO!y];!xx5m!$$'0sfH!xu+G!xu>m!xu%G!xu36a!#ra%S8HQ1gQ6b!s6&O2S8If9!xR36aQ6bO3!s[+J!xu+8Hf7!xOz!xA37;!#CY&!#?C$S8KQ!'$U%BQ3sQ!&|H-!#?1&@S8L!xg$AQ1pQ8KO!&|~%BS8MQ89!x[9!xO+G!xO-IQ8JO2Q8!&F=A!%fc:sfI!wx+H!wx>y!wx%N!wx4qfOQ6oO3S8O!wx$r!s6&O2S8Pf:!wx4qQ6rO3S8Q!s^+R!xF+8Of8!w{l!}05Q5i!z^9!}9&8?!w>9!w2+PQ8RO2Q8O!w23!|?D!vJ%{fPQ6zO3S8S!vJ$|!s6&O2f;!vG4{Q6|O3S8T!s[+U!vm+8Sf9!vG^!v938MQ8I!ur1`Q1`f0Q8UO2Q8SO2!uX9f<!u,3!#7o$J!#7H$V!#7W%!s5$O3fQ!#Jg2P!#Jg%8WO3!uy/8VfQQ8WO3S8Xf:!u`4S8Y!uc?!uU3!uI-Q1;!x2,!uJ$f8!xl'R!ux5Q1Bf0O2Q8X!uxG7tfRQ7q!+1d$!wc@!tp@BQ1;!w</!tp+!sL%8S!tX%!%?9>f!%?8Af7Q8X!%>p,!tN3B!xd98Y!#Cy0!#LX,0!#LX&!#Ll6!sNB!s:T!t~&6Cg003;S8Z!yn%f0O2S8[Q15!x8'!$1>'cf!y}$\O!$<338\Q!#D/2!#Co-!#C_8f0O3S8]!#C^&f0!#C]&8<!s4+8]!#CN\i2L1n!ub$Li2M2nZ!s2$M!wU34Q8Z!z='!ua-!u}$^O2Q2ffLf0!#?M$!sN'!uk%^!uk'!#4Q'89Q1sfF!#5u'E!#8[38:Q20Q!v~,!#5,&8@fM!v/%_Q1gQ8C!s5%O2!#Br-8E!s<%!#B`+_!#B`Q!v,%!vp[!v_&!z}/S8`ei2N2HZ!{l$Ni2O2HY!s2$Oi2P2HX!s2$Pi2Q1!sI%Qi2R1!sH%Ri2S1!sG%S!uY$!s%$!#Kg'8`!#j]'!s+/12Q!s+$R!s+$SQ!$Cv+!#9h0!z|15u!$Jr$8aO2S8b!{$4a!#DZ%@!#DZ&S8c!$D86u!#I,0d!$D;6u!sB%e!{\48fGQ76O3S8f!{]$9!s6&O2S8g!#8N+78Q79O3!sS+hO2Q8!+^On!#@W:!{l16J!%Cy$8iO2S8jQ2ffHQ5vfBfAO4S8!'Pz'!v_%i!v_&A!v_,l!#Fl6J!v_1mQ1sfB!|@+!%Fy+4S8n!sc-!#Ax$J!s[%o!#>T25|!$yn%S8pQ1gQ5}!s6&O2S8!#Ym&B!#Ymc6!#30&!#eV6P!$Zl$!%:N/PQ6z!$<I%IO1!#?k%fIO!$<IT8r!ug,!$<I&NO3S8s!#ZJ$7]O2O2S8t!#~R%K!$=m%OQ2P!#IY$!#fK&\Q2~Q6cQ6m!xS$m!$;y%6^!%9~+dQ6eQ6fQ6gQ!$jwR!$4^~!$4^%S8u!#YJA!vH&!%s9'|Q5}O3!y9+v!y#o!#_b@!wV&N!wV4!wS+6bO3S8w!s7-c!wIb!#]j~!#]j%S8x!wIAS8!'HE&8p!w4a!{_+!{A6!$<G$!$F3/!zg~!zgVz!#a3C!tn?!s4<!#8LQ!v]$35fFfEfC!$&H'8jQ!#7j'!#7Q-8mQ!#6x'!#6h-!#6F;!$81I8r!vF+2!vF3{!|c/!#5>'1CQ!#55$3!#55'|Q38fKfG!$L=%!$4q'!y&-9!y&R!}x2!#f6-!sL,!$<G~!$<G4!#4PA!$<GN!%#0F8|Q6!$Ou&!#4X48wQ6c!#4?~!#4??!$<>h8}!#4<B!#41?!z]98|Q3;!zKB<!zK~!zK~!zK%!$<>~!$<>4!#4LavQ8y!#9`D!|OG3>!|D&!tw/!$<>~!$<>^8~!wNq@!wNf}Q!tdl!$<>\!#[e1f1Q7dQ7gQ7!'pM%Q!#P|1!#[_%=Q8ZQ!#XN76yf1O2S90!#XN490!#Lk%!%+X$9!$m^:6y!#Lk/9!so-8N!#P<26qfOf0O3S93!#g;&!#Xr,Q!s4+93!#P$\!#Uf$!#Xg76\!#Xg56yf0O2S94!#Xg$Of0f8fH!#Xg194Q9!#uM192!&Qt0!#jD4!#j4$!#Xg46{fP!u|%5!#fm&!#Xg5T!s<%!#Xg'95!#Xg~!#XgF!#WaFS9!$Af31Q!#LKC!t4%i2T6Hfixe!%B^$Tf@!$Av:!{Q;!#gg'WO2S97O1S98!{c<!sP%ZO2S99!{m%:!{m6!%iD&S!{m%;!{m:99!{m1<!#Y;599!sB%=!{}3!#j;$!t0&>fZ!y3%!$vR,!sA&@!sA%O!#~h,9>Q9@O3!s?+9?!|Hx!vw+XO2S9AO1S9B!|Z69!&#:$9C!|Z%Zf0g00lfS9Df!&0Z$:f9f8O6S9EfS!|q3CQ!v|&!|q,<Q1sQ9E!|r+S!|r49=!|r9!vq%T!vV%Ff[!vq%G!vq,!sA&H!sA%O2S9I!#~j49FQ9HO3!se'J!}C,G!}C~!}CnK!#>u'!|?BYO2S9LO1S9M!|?B\O2S9N!|?%O!|?6O!|?&U!w#%P!|?;N!|?1Q!|?7N!sB%R!|?9!t0&Sf\!we%T!xL,!sA&U!sA%O2S9V!xD-SQ9UO3!s]'WO2Q9T!|EnS9X!|H099O1S9Y!|>7N!|>%ZO2S9[Q2ff\f0Q9Df?f8!|@'O6S9\fU!|<3ZQ!vy%S9]!|?-Q!|?$\!|?+U!|?5R!|??V!vV%^f]!v:%_!vq,!sA&`!sA%O2S9a!|?6^Q9`O3!se'b!|?,!#lEfS9c!|B~!|B'd!x',!#HB'1!#H7+6!#H7+4!#H7+!#E2&!%R'$8O2S9e!sZ,5Q2<fN!#M:+S9!&D&&2Gf7!#eL2W!#{U2VO2S9g!s_%hO4S9i!#ei%S9j!#el%WQ9h!#el%PO1!s5$O3fP!#elU9!#i{'!#el&8fUO3!%Js7U!tx3TO!#}O$9lO4S9m!$Uf+9n!#PW%RfUQ9l!$AD/N!yp%o!z#&!s5&p!t;&9mQ2!&/w&!sA&q!t<&UO2S9r!|W$r!#fq%9l!#fq'!$Ag$!sY&s!$Aj%!s5&t!$Am%!s5&u!$Ap%!s5&v!$As%!s5&wO8fN!#_l~!#_lS!{<,12Tf5!#8,;!#=;$!#7s=[O2S9x!#7s$y!#7s5y!#7s%!#;t%z!#7s:x!#7s0{!#7s6x!sB%|!#7s+9IQ9JO2Q9G!#@Cw!#:i$1!#6q1x!#6q$}!#@1$[!#6n$>Q1v!%^1$9~!#@7&O6S:0fT!#6w2}Q!u}&!#6t+{Q1sQ:0!#6t'T!#6t4|!#6t29V!#6<'9W!#5}+T!#?>~!#?>k:!#5f+!z7:Y!z7B]O2S:2!z7$:3!z75:3!z7&!#9l$:4!z7::2!z70:5!z76:2!sB%6!z7-aQ9bO2Q9_!#>5n:7!#>50xO1S:8!zB6:2!zB$:9O2S::Q2ff]!zE%@Q9~!#>8&O6S:;fV!z=2:9Q!v'%S:<!z@,:5!z@$;!z@+V!z@4:6!#>6>W!w,%=f^f0O3S:>!#>6+!sA&?!sA%O2S:@!#>64:=Q:?O3!se'A!{7+:>!#>6f:B!{:~!{:'C!#>6/!#=O$1!#>'+5!#>'+!vr'!#>'$!x4$D!#>_/<fO!#>',:!&,v&2Gf8!#<12X!#<1%98O2S:FO4S:G!#=t&:H!#=t%XQ:F!#=t%QO1!s5$O3fQ!#=tU:!+I0'!#=t&9fV!#=t$6!ti3V!#=t+9r!u@%JO4S:K!#=m+:L!#=m%SfVQ:J!#=m/O!yO%M!y^&!s5&N!t4&:K!#=m+!sA&OQ9gQ1Q!s+$AQ14Q:J!#=c1!sO&P!#=c%!s5&Q!#=c%!s5&R!#=c%!s5&S!#=c%!s5&TO8fO!#=c~!#=c=!#=KB!#JV-!#JN-!#J90Q9~Q2L!#J;':U!#J;,!#J'4:U!#J'7!#Gp/!#cT>1!|`^V!|L+Q!#8t7:!#Z;B^O2S:W!#8t$X!#8t5X!#8t%!#4R%Y!#8t:W!#8t0Z!#8t6W!sB%[!#8t+:@Q:AO2Q:>!#8to\!#8t0NO1S:]!#8t6W!#8t$!u{$_Q2ff^!xp%A!xp&>f8f<O6S:`fW!#8u2^Q!v+%S:a!#8u,Z!y$$`!y$+W!#8u4[!#8u>X!w-%bf_!#86$c!#8u+!sA&d!sA%O2S:e!#8u5bQ:dO3!se'f!#8u+c!#8ugg!{;~!{;'h!#P,0!#q$2!vU'!#8j$:O2S:!%4%,7Q2<fP!#8j-j!sV'Gf9!#7#2Y!#8j&BO2S:kO4S:l!#8j'm!#8j%YQ:k!#8j%RO1!s5$O3fR!#8jV!$9S'!#8j&:fWO3Q9jO2S:o!#88%T!#Pz%!#88,P!xj%!%rz&!s5&!%s:&9i!#88+!sA&rQ97Q1Q!s+$!#Nu$h!#881!sO&!#Nu&!s5&!#Nu&!s5&!#Nu&!s5&!#Nu&!s5&wO8fP!#88~!#7x14!#5>5!#DA-!#D9-!#C|3Q2L!'>S$27O1!#D'$x!#D',!#Cs5x!#Cs7!#A`/!{i{y!{U+Q!#7~8]!#7~A_O2S:z!#7~${!#7~5{!#7~%!#3[%|!#7~:z!#7~0}!#7~6z!sB%~!#7~,eQ:fO2Q:c!#7~n;0!#7~/:2O1S;1!#7~6zf0O2S;2O2S;3Q2ff_!xv%B!xv&?!xv+8O6S;4fX!#8+1;2Q!v2%S;5!y--}Q1sQ;!,<[+X!#8+4~!#8+>Y!w4$;6f`f0O3S;7!#8++!sA&8!sA%O2S;9!#8+4;6Q;8O3!se':!#8+';7!#8+f;;!{A~!{A&;<!#8+08Q!$I|,!#7y$;O2S;=!#7y+8Q2<fQ!#7y,;!+S_&2Gf:!#7y2!$VQ%Q9MO2S;?O4S;@!$GF0ZQ;?!#7v%SO1!s5$O3!#p<$!#7vQ;A!xS,!#7v$;fXO3Q:HO2S;B!#7v%U!#J|%!#7v,Q!x\%!'I_&!s5&D!#I0&G!#7v+!sA&EQ9AQ1Q!s+$!#I0$F!#7v1!sO&F!#7v%!s5&G!#7v%!s5&H!#7v%!s5&I!#7v%!s5&JO8fQ!#7vi!#7^C!#C',!#B{-!#Bf8!}f'!s-$8O1S;KO6S;L!#Bu,!#Be4;L!#Be7!#@R~!#@R&;MQ:i!#6#&!$RP0!%6r,9Q2<fR!{?/N!{?,;!{?3[!{?'YO2S;O!$O\2[Q;O!{<&TO1!s5$O3!#_C$!{<S!+X03<fYO3Q:mO2S;Q!{<&V!#AN%!{<-R!y]%R!{<&!s5&!,5}&:l!{<,!sA&TQ9L!{<$L!{<'k!{<2!sO&U!{<&!s5&V!{<&!s5&W!{<&!s5&X!{<&!s5&YO8fR!%2}1;Z!{?D!xa$!wt-Q1!#x,9:WO1S;[!#=#AaO2S;\f!tK$]!#=#4;]!#=#%Z!u'%^!#=#9;\!#=#/;_!#=#5;!sB&`!#w{8!t0&afa!#9<$b!#9{+!sA&c!sA%O2S;d!#9s,aQ;cO3!s]'eO2Q;b!#=vof!#=v0zO1S;g!#=v5;\!#=v$hO2S;iQ2ffa!#36$D!#36%8!#36'!#3-$jfZ!#=w2hQ!w&%S;k!#3>+;_Q1sQ;j!#3>'Z!#=w3;`!#=w>[!v_%lfb!vC%!-#k,!sA&n!sA%O2S;o!#=w5lQ;nO3!se'p!#=w+m!#=wgq!#5Q~!#5Q%r!#`t8<!$,2,2S;!&qU,!%L#3\!#5@%:8O2S;t!#5@2\Q;t!#5@%UO1!s5$O3!#ZA$!#5@P!#:D0!#H<<!#E;$!~;>`O2S;u!~;%v!~;6v!~;&!#Ck%w!~;;!$ff0;x!~;7!$ff$;y!~;,;9Q;:O2Q;7!}Dpz!x6,!#54$!}<3u!}<%{O2S;|Q2ff`!}<%C!}<%Q2L!}=2}fY!}=3{Q!v+%S;~!}=-x!}=$}!}=+Y!}=5y!}=3;d!|]+;e!|F,b!|Fg<0!|F~!|F%!w0'N!s`$S<1!%Ek%;s!%EkE<1!%,]&TS<2Q!&F$%!#:Q<;\O!{9CdO2S<3!{9$<4!{95<4!{9&]!{9$<5!{9:<3!{90<6!{96<3!sB%7!#:N8!t0&8fdf!v8$9!#6R+!sA&:!sA%O!$<d,<8Q<:O3!s?+<9!$<d~4fbO2S<;O!#QD6<3!|6$<<!#{V$d!|3%G!|3'HQ1mf9f8O3S<=!|?1<>f]!|?2<<Q!w2&!|<+<6Q1sQ<>!|<+]!|<4<7!#:S>^!vd%?fe!w#%@!w#,!sA&A!sA%!$F~0!w/&?Q<AO3!sG%!},+<@!#|Tp!#:Jy<BQ2!&#R%f2f!%IQ+!#:$']!#:$&]O2!#9}+1!#IN9<Q2uf_!sY&;[O2S<C!#:G%XO1f_Q<CO3!#Vj$!#;O'<D!#:J3!#ER+!#<4%!s~$^!s~'!s\$E!s~&WO1f^Q<EO3!#Ly$!#;G+!x9$F!#3L%<D!#3LFF!%R9<!#3c$!s+$!&KS/!#<F$!%QJ1f!yK$GQ;B!vI?}fW!#T9%OQ2P!$GN$!wF&;@!#JI+!$H$$<HQ99Q1Q!s+$A!u~$?!#JI1!sO&!'ua&!s5&!'ua&!s5&!'ua&!s5&!'ua&!s5&MO8fS!#JI1<N!wgD;!&W=%<O!w5'N!w5GO!%VHP!wI%Q!&Q:$!#@9;g!#7~;<;!#7t$P!#7t5!'pm&!#E{$<Q!#7t:;!#7t0R!#7t6;!sB%S!#@/,oQ;pO2Q;m!#7'z;u!#6y8;!#6y$T!#6y$b!#6y$E!#JD%B!#6l'2HQ28!#7'$O6S<Uf[!#6u2TQ!v3&!#6u+RQ1sQ<!#xK+[!#6u4S!#6u>\!w2%Vfc!#6u$W!#6u+!sA&X!sA%!#6u7VQ<XO3!sG%!#6u+W!#6u~!#6uj!&WI&!#3U$!&Y=0<Y!#3X80O1!{f'!&YG+!{k5!#PQ-!#PI-!#P47A!xf$7!xf%f?O6S<Z!#P7,!#P#4<Z!#P#7!#Ml~!#Ml%!vQ1!&\00<[!vQ4F!vQ1!#D>:!#IY:!#ID4<!&~?$>O6S<\!#I<,!#I+4<\!#I+7!#Gh~!#Gh&!vB0!&d`0<]!ymD6Q6V!vB7!#n3,!#n'-!#mn12HQ26!y`&!vH$f=O6S<^!#mp,!#m`4<^!#m`7!#kM/!#5mF!vJc!&ab0<_!vJB!}m-!%hAg!+oK$6Q!$bw7x!$bwG!uL$!$bm=!$Y]'!$PJ`!$P@09f!#iu'!%0V8!$Mi%N!$Mi09o!#}M&mQ9p!#EJ'9mQ9qO3Q9sQ9tQ9uQ9vQ!$LGR0!$LG~!$LG8!$E?'!$=4U!$=&0:E!vmB!$:i%N!$:i0:M!#h-&KQ:N!vm+:KQ:OO3Q:PQ:QQ:RQ:SQ!$9QR0!$9Q|!$6x'!$-lJ!$-b0:j!vJC!$+{$N!$+{0:!$Ta'iQ:q!z9,iQ:rO3Q:sQ:tQ:uQ:vQ!$'cR0!$'cd!$%+'!#xr?!#xh0;>!v#B!#w+%N!#w+0;C!y='GQ;D!yK,GQ;EO3Q;FQ;GQ;HQ;IQ!#ulR0!#ulL!#s+J;N!u[C!#qK$N!#qK0;!-dx&:lQ;S!u[,lQ;TO3Q;UQ;VQ;WQ;XQ!#p37<`!u^D0!#p3/!#fy9;!'`4;!v/18Q!#]R'<B!#:@0!#Q&H!#Q#AN!#Q#3!#P|'9@!v=+;@Q<HO3Q<IQ<JQ<KQ<LQ!#P#8aQ!#P#B<`!#P#%b!#P#&a!#P#Fb!#P#W!#GaD!#DXD!#A^D!#>\~!#>\Tz!#>\~!#>\U!$eq'!$d|5!%C~$NO1!s8$O3!$c8~!$c8e!#=oa!$Q}'!$Q75!v$%OO1!s8$O3!$OU~!$OUM!#=&V!$Bp'!$B\5!u]%!$l[/!$@z~!$@z2!#<=K!$44'!$3x5!u:%!$Wy/!$2>v!#;P?!$,f'!$,R5!tn%!$G}/!#7L1cQ!$'pJ!#c8O!tG%!$8N/!tG2d!#8mDc!#8m%e!#8m&d!#8mFe!#8m~!#8m~!#8mzO6!%|y+!y@%35fEfDfB!%>P+bQ2ffGQ75fAf@O4S<!$x-&8c!#TE+8dQ1sfA!#TD'!'2z+4S<!&k;&8e!sW-!&X\&A!#8~+!%PmN!s1+2Q2<!&/f,2S<!-At&!%`D6OQ6o!$%L2OQ6o!#m'%HO1!%|R%!%;,$!}c=!wr$!$%L3!}j&2!}j1S<!&gp;!%`j&MO3S<j!$'Z7MQ8AO4S<k!&v5$<lO2O2S<mQ38fJfF!sF&!uD&}fJ!s7$Q!%Ry'FO1!&1C%fF!#40AQ!#EC0!u6+!#9;i!%RyWh!y=:!xk+!yHL<h!wf202!#J&01CQ<mQ2EfJfFQ8=!y8+N!vr-2PQ8!#pz&<k!&5D$<n!#q#%!&5{$<o!#pe%!s5&p!#pe%!s5&q!#pe%!s5&r!#pe%!s5&s!#pe%!s5&tO8!w|D!s4-!%T$~!%T$H<u!x#'f!~>V!|6:<mQ3;!{RB<!{R~!{R~!{R%!%T$~!%T$4!#8-3!#7x:!#7_8!}HA!%jmN!}H-!#TL81CQ!#5k$2Q!#5M$!}F:<n!}I,<oO3Q<pQ<qQ<rQ<sQ!|S~!|S4!&IZh!v~D!#5SF3>!v~&!uP/!%W}~!%W}^<v!{Kq@!{Ke<uQ!tdl!~>O!#FW%wQ!&@<-<w!&@<'!#F#82!#DO&!&O[%!sL1f0f2O2!sL$K!#FY,!'I,%!sR46!sR&D!#GA3!#pF&!&2m&1!$$P';!$%,$!-A-2!&#a6!sV+3xQ!,cM2!#LM+!&R>$!#Es&3x!v6&x!v61x!v6+!t`4B!t`RB!t`G!wD7!v&9;Q1!v&O1xQ!/#x?e!&B'%5!#H1'!#4}+!&L>'!ux7!tVNB!tVG!ux?C!vg,!-{y'3v!s_Dg03m\f8f7f6!#L/$Q!/mP$O7!ty1g03o9f9!sP/f2O8!tn1!{@-F!s+$:i2U3off!s3$Ui2V2fd!s2$Vi2W5flags!s5$Wi2X4pro!'Yi$Xi2Y3len!s3$Yi2Z4addr!s4$Zo").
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
  (forall eff mo' evs, nstep n mo eff mo' evs <->
     (evs = [] /\ (syscall_spec i mo (Ok eff mo' evs) /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff))) ->
  ms_svc_pending ms = Some x8 -> minv mo -> m_halted mo = None ->
  in_sysno (sys_input segs ms x8) = in_sysno i -> in_arg (sys_input segs ms x8) 0 = in_arg i 0 ->
  (forall eff, check_syscall (sys_input segs ms x8) eff mo = chk eff) ->
  (forall eff, check_syscall i eff mo = chk eff) ->
  (forall eff, chk eff <> CheckUnmodeled) ->
  (forall eff mo' evs, chk eff = CheckOk mo' evs -> vm_only mo mo' /\ evs = [] /\ eff_copyins eff = []) ->
  node_facts_fo segs ms mo n.
Proof.
  intros ms mo n i x8 chk Hi Hn Hsvc Hminv Hh Hno Ha0 Hc1 Hc2 Hnu Hshape.
  assert (Hsp : forall eff, spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff
                            <-> spurious_refusal_cfg alloc_forced_cfg i mo eff).
  { intros eff. apply spurious_iff_of_checks; [exact Hno | exact Ha0 |]. intros e. rewrite Hc1, Hc2. reflexivity. }
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hs0 Hns. apply check_syscall_ok_iff in Hs0. rewrite Hc1 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (_ & -> & Hci). rewrite (strip_id _ Hci).
    apply Hn. split; [reflexivity|]. split.
    + apply check_syscall_ok_iff. rewrite Hc2. exact Hs0.
    + intros Hs. apply Hns. apply Hsp. exact Hs.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [Hs0 Hnsp]]. apply check_syscall_ok_iff in Hs0. rewrite Hc2 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (_ & _ & Hci). exists rsp. split; [apply strip_id; exact Hci|]. split.
    + apply check_syscall_ok_iff. rewrite Hc1. exact Hs0.
    + intros Hs. apply Hnsp. apply Hsp. exact Hs.
  - intros Hs0. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hs0. rewrite Hc1 in Hs0.
    exact (Hnu _ Hs0).
  - intros eff mo' evs Hs0. apply check_syscall_ok_iff in Hs0. rewrite Hc1 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (Hv & _ & _). destruct Hv as (_ & _ & -> & _). exact Hh.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [Hs0 _]]. apply check_syscall_ok_iff in Hs0. rewrite Hc2 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (Hv & _ & _). split.
    + destruct Hv as (_ & _ & -> & _). exact Hh.
    + eapply minv_vm_only; eassumption.
Qed.

Lemma brk_facts : forall ms mo req,
  at_node segs (NBrk req) ms -> minv mo -> m_halted mo = None -> nsafe (NBrk req) mo -> node_facts_fo segs ms mo (NBrk req).
Proof.
  intros ms mo req (Hsvc & Ha0) Hminv Hh _.
  eapply (mm_facts ms mo (NBrk req) _ _ (fun eff => check_brk (Z_to_bv 64 req) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_brk. rewrite Ha0. reflexivity.
  - intros eff. dispatch_pure check_syscall_brk. reflexivity.
  - intros [r ws zs us cs ci]. unfold check_brk. destruct ws; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate]. destruct (_ && _); discriminate.
  - intros eff mo' evs. apply check_brk_shape.
Qed.

Lemma mmap_facts : forall ms mo addr len prot flags,
  at_node segs (NMmap addr len prot flags) ms -> minv mo -> m_halted mo = None -> nsafe (NMmap addr len prot flags) mo ->
  node_facts_fo segs ms mo (NMmap addr len prot flags).
Proof.
  intros ms mo addr len prot flags (Hsvc & Ha0 & Ha1 & Ha2 & Ha3 & Ha4 & Ha5) Hminv Hh Hsafe.
  pose proof (mmap_safe_noreserve _ _ _ _ _ _ _ (proj1 Hsafe)) as Hnr.
  eapply (mm_facts ms mo (NMmap addr len prot flags) _ _
            (fun eff => check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                                   (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_mmap. rewrite Ha0, Ha1, Ha2, Ha3, Ha4, Ha5. reflexivity.
  - intros eff. dispatch_pure check_syscall_mmap. reflexivity.
  - intros eff. exact (mmap_safe_no_unmodeled _ _ _ _ _ _ eff mo (proj2 Hsafe) (proj1 Hsafe)).
  - intros eff mo' evs. apply check_mmap_shape. exact Hnr.
Qed.

Lemma munmap_facts : forall ms mo addr len,
  at_node segs (NMunmap addr len) ms -> minv mo -> m_halted mo = None -> nsafe (NMunmap addr len) mo ->
  node_facts_fo segs ms mo (NMunmap addr len).
Proof.
  intros ms mo addr len (Hsvc & Ha0 & Ha1) Hminv Hh Hsafe.
  eapply (mm_facts ms mo (NMunmap addr len) _ _
            (fun eff => check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_munmap. rewrite Ha0, Ha1. reflexivity.
  - intros eff. dispatch_pure check_syscall_munmap. reflexivity.
  - intros eff. apply munmap_safe_no_unmodeled. exact Hsafe.
  - intros eff mo' evs. apply check_munmap_shape.
Qed.

Lemma mprotect_facts : forall ms mo addr len prot,
  at_node segs (NMprotect addr len prot) ms -> minv mo -> m_halted mo = None -> nsafe (NMprotect addr len prot) mo ->
  node_facts_fo segs ms mo (NMprotect addr len prot).
Proof.
  intros ms mo addr len prot (Hsvc & Ha0 & Ha1 & Ha2) Hminv Hh [Hsafe Hv].
  eapply (mm_facts ms mo (NMprotect addr len prot) _ _
            (fun eff => check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_mprotect. rewrite Ha0, Ha1, Ha2. reflexivity.
  - intros eff. dispatch_pure check_syscall_mprotect. reflexivity.
  - intros eff. apply mprotect_safe_no_unmodeled; [exact Hsafe | exact Hv].
  - intros eff mo' evs. apply check_mprotect_shape.
Qed.

End PerNode5.

(* ------------------------------------------------------------------------- *)
(* gzio: the facts of the file nodes                                         *)
(* ------------------------------------------------------------------------- *)

(** Case analysis on every [if] and [option] match of a hypothesis, reducing as it goes. *)
Ltac split_res H :=
  repeat (match type of H with
          | context [if ?b then _ else _] => destruct b
          | context [match ?x with Some _ => _ | None => _ end] => destruct x
          end; cbv iota in H).

Section PerNodeF.
Variable segs : list Segment.

(** A node whose spec is a body under a copy-in ledger (openat, unlinkat): the node relation is the body. *)
Lemma facts_body : forall ms mo n x8 R (body : outcome SyscallEffect -> Prop),
  ms_svc_pending ms = Some x8 ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <-> after_copyins R body o) ->
  ~ body Unmodeled ->
  (forall eff mo' evs, body (Ok eff mo' evs) -> eff_copyins eff = []) ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs <-> body (Ok rsp mo' evs)) ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> m_halted mo' = None /\ minv mo') ->
  node_facts segs ms mo n.
Proof.
  intros ms mo n x8 R body Hsvc Hchar Hnu Hci Hn Hpres. exists x8. split; [exact Hsvc|].
  split; [|split; [|split]].
  - intros eff mo' evs Hsp. apply Hchar in Hsp. destruct Hsp as (core & Hc & ->).
    rewrite strip_with_copyins, (strip_id _ (Hci _ _ _ Hc)). apply Hn. exact Hc.
  - intros rsp mo' evs Hns. apply Hn in Hns. exists (with_copyins (R ++ eff_copyins rsp) rsp).
    split; [rewrite strip_with_copyins; apply strip_id; exact (Hci _ _ _ Hns)|].
    apply Hchar. exists rsp. split; [exact Hns|reflexivity].
  - intros Hsp. apply Hchar in Hsp. exact (Hnu Hsp).
  - exact Hpres.
Qed.

Lemma m_halted_fds_fs : forall mo fds fs, m_halted (with_fds fds (with_fs fs mo)) = m_halted mo.
Proof. reflexivity. Qed.

Lemma m_halted_fs : forall mo fs, m_halted (with_fs fs mo) = m_halted mo.
Proof. reflexivity. Qed.

Lemma m_halted_fds : forall mo fds, m_halted (with_fds fds mo) = m_halted mo.
Proof. reflexivity. Qed.

Lemma create_res_shape : forall mo fs' ent o, create_res mo fs' ent o ->
  exists eff mo' evs, o = Ok eff mo' evs /\ eff_copyins eff = [].
Proof. intros mo fs' ent o [(e & _ & ->) | (_ & ->)]; eexists _, _, _; split; reflexivity. Qed.

Lemma wcreate_res_shape : forall fl p mo o, wcreate_res fl p mo o ->
  exists eff mo' evs, o = Ok eff mo' evs /\ eff_copyins eff = [].
Proof.
  intros fl p mo o H. unfold wcreate_res in H. cbv zeta in H. split_res H;
    first [ subst o; eexists _, _, _; split; reflexivity | exact (create_res_shape _ _ _ _ H) ].
Qed.

Lemma create_res_pres : forall mo fs' ent p rsp mo' evs,
  create_res mo fs' ent (Ok rsp mo' evs) ->
  minv mo -> m_halted mo = None ->
  (forall q, fs_lookup (m_fs mo) q <> None -> fs_lookup fs' q <> None) ->
  fe_path3 ent = Some p -> fs_lookup fs' p <> None ->
  m_halted mo' = None /\ minv mo'.
Proof.
  intros mo fs' ent p rsp mo' evs [(e & _ & H) | (Hfree & H)] Hminv Hh Hfs Hent Hp;
    apply Ok_inj in H as (_ & -> & _); [auto|].
  split; [rewrite m_halted_fds_fs; exact Hh|]. eapply minv_create; eassumption.
Qed.

Lemma fs_set_keeps : forall fs p d q, fs_lookup fs q <> None -> fs_lookup (fs_set fs p d) q <> None.
Proof. intros fs p d q H. rewrite fs_lookup_set. destruct (path_eqb q p); [discriminate| exact H]. Qed.

Lemma fs_set_has : forall fs p d, fs_lookup (fs_set fs p d) p <> None.
Proof. intros fs p d. rewrite fs_lookup_set, path_eqb_refl. discriminate. Qed.

Lemma append_open_keeps : forall fs p q, fs_lookup fs q <> None -> fs_lookup (append_open_fs fs p) q <> None.
Proof. intros fs p q H. unfold append_open_fs. destruct (fs_lookup fs p); [exact H| apply fs_set_keeps; exact H]. Qed.

Lemma append_open_has : forall fs p, fs_lookup (append_open_fs fs p) p <> None.
Proof.
  intros fs p. unfold append_open_fs. destruct (fs_lookup fs p) eqn:E; [rewrite E; discriminate| apply fs_set_has].
Qed.

Lemma wcreate_res_pres : forall fl p mo rsp mo' evs,
  minv mo -> m_halted mo = None -> wcreate_res fl p mo (Ok rsp mo' evs) -> m_halted mo' = None /\ minv mo'.
Proof.
  intros fl p mo rsp mo' evs Hminv Hh H. unfold wcreate_res in H. cbv zeta in H. split_res H;
    first [ apply Ok_inj in H as (_ & -> & _); auto
          | refine (create_res_pres _ _ _ p _ _ _ H Hminv Hh _ eq_refl _);
            first [ intros q; apply append_open_keeps | intros q; apply fs_set_keeps
                  | apply append_open_has | apply fs_set_has ] ].
Qed.

Lemma openf_facts : forall ms mo path fl,
  at_node segs (NOpenF path fl) ms -> minv mo -> m_halted mo = None -> nsafe (NOpenF path fl) mo ->
  node_facts segs ms mo (NOpenF path fl).
Proof.
  intros ms mo path fl (Hsvc & Ha0 & Ha2 & Hnz & Hrom & Hp & Hlo) Hminv Hh (Hfl & Hw & Hne & Hlen & Hsl & Hnd).
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 56)).
  assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
  { unfold read_cstr. change (in_mem i) with (ms_read_byte ms).
    apply (read_cstr_aux_bytes_in path path_max);
      [unfold NAME_MAX, path_max in *; lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
  assert (Hfl' : Z.ldiff (bv_unsigned (Z_to_bv 64 fl)) open_ignored_flags = Z.ldiff fl open_ignored_flags)
    by (rewrite unsigned_lit by lia; reflexivity).
  assert (Hsp : forall o, syscall_spec i mo o <-> openat_spec AT_FDCWD32 (areg ms 11) (Z_to_bv 64 fl) i mo o).
  { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha2.
    rewrite AT_FDCWD32_eq. reflexivity. }
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp.
  apply (facts_body ms mo _ (Z_to_bv 64 56) (open_reads i (wa (bv_unsigned (areg ms 11))))
           (wcreate_res (Z.ldiff fl open_ignored_flags) path mo)); [exact Hsvc | | | | |].
  - intros o. fold i. rewrite Hsp. rewrite <- Hfl'.
    apply openat_wcreate_outcome; [reflexivity | rewrite Hfl'; exact Hw | exact Hc | exact Hne | exact Hsl | exact Hnd | exact Hlen].
  - intros H. destruct (wcreate_res_shape _ _ _ _ H) as (eff & mo' & evs & E & _). discriminate E.
  - intros eff mo' evs H. destruct (wcreate_res_shape _ _ _ _ H) as (eff' & mo'' & evs' & E & Hci).
    apply Ok_inj in E as (-> & _ & _). exact Hci.
  - intros rsp mo' evs. reflexivity.
  - intros rsp mo' evs H. exact (wcreate_res_pres _ _ _ _ _ _ Hminv Hh H).
Qed.

Lemma fcntl_facts : forall ms mo fd,
  at_node segs (NFcntl fd) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NFcntl fd).
Proof.
  intros ms mo fd (Hsvc & Hfd & Ha0 & Ha1) Hminv Hh.
  assert (Hd : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 25)) mo o <->
                         fcntl_spec (Z_to_bv 64 fd) F_SETFD (in_arg (sys_input segs ms (Z_to_bv 64 25)) 2)
                           (sys_input segs ms (Z_to_bv 64 25)) mo o).
  { intros o. rewrite syscall_spec_25 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - apply (facts_det segs ms mo _ (Z_to_bv 64 25) (mkEffect (Z_to_bv 64 0) [] []) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. rewrite Hd. apply (fcntl_setfd_outcome _ _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold eff0. rewrite strip_mkEffect. tauto.
  - apply (facts_det segs ms mo _ (Z_to_bv 64 25) (mkEffect (errno_ret EBADF) [] []) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. rewrite Hd. apply (fcntl_ebadf_outcome _ _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.

Lemma whence32_small : forall w, 0 <= w <= 2 -> whence32 (Z_to_bv 64 w) = Z_to_bv 64 w.
Proof.
  intros w Hw. unfold whence32. change (abi_low32 (Z_to_bv 64 w)) with (fd32 (Z_to_bv 64 w)).
  apply fd32_id. rewrite unsigned_lit; lia.
Qed.

Lemma lseek_base_some : forall w cur len, 0 <= w <= 2 -> exists base, lseek_base (Z_to_bv 64 w) cur len = Some base.
Proof.
  intros w cur len Hw. unfold lseek_base. rewrite unsigned_lit by lia.
  assert (w = 0 \/ w = 1 \/ w = 2) as [-> | [-> | ->]] by lia; eexists; reflexivity.
Qed.

Lemma fd_ne_std : forall fd z, 3 <= fd < 2^32 -> 0 <= z < 3 -> bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 z) = false.
Proof. intros fd z Hfd Hz. unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia. Qed.

(** The fd table with one file fd (at [fd >= 3]) replaced by another of the three admitted kinds, on a file
    of the file system. *)
Lemma minv_set_fd : forall mo fd e p,
  minv mo -> 3 <= fd < 2^32 -> fe_path3 e = Some p -> fs_lookup (m_fs mo) p <> None ->
  minv (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) e) mo).
Proof.
  intros mo fd e p Hminv Hfd He Hp. pose proof Hminv as (M0 & M1 & M2 & _).
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(fd_ne_std fd 0), ?(fd_ne_std fd 1), ?(fd_ne_std fd 2) by lia; try assumption.
  intros k e'. rewrite fd_lookup_insert. destruct (bv_eqb _ k).
  - intros H. injection H as <-. right. destruct e; cbn [fe_path3] in He; try discriminate He;
      injection He as ->; exact Hp.
  - intros H. left. exact H.
Qed.

Lemma fe_at_path3 : forall e p cur r, fe_file e = Some (p, cur) -> fe_path3 e = Some p -> fe_path3 (fe_at e r) = Some p.
Proof. intros e p cur r H1 H2. destruct e; cbn in *; congruence. Qed.

Lemma lseek_file_facts : forall ms mo fd off whence e p cur d,
  ms_svc_pending ms = Some (Z_to_bv 64 62) -> minv mo -> m_halted mo = None ->
  (forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 62)) mo o <->
             lseek_spec (Z_to_bv 64 fd) (Z_to_bv 64 off) (Z_to_bv 64 whence) (sys_input segs ms (Z_to_bv 64 62)) mo o) ->
  3 <= fd < 2^32 -> 0 <= whence <= 2 ->
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some e -> fe_file e = Some (p, cur) -> fe_path3 e = Some p ->
  fs_lookup (m_fs mo) p = Some d ->
  node_facts segs ms mo (NLseek fd off whence).
Proof.
  intros ms mo fd off whence e p cur d Hsvc Hminv Hh Hd Hfd Hwh Hlk Hfe He3 Hfs.
  destruct (lseek_base_some whence cur (len_word d) Hwh) as [base Hb].
  assert (Hwm : (bv_unsigned (Z_to_bv 64 whence) <= SEEK_MAX)%Z) by (rewrite unsigned_lit by lia; unfold SEEK_MAX; lia).
  destruct (lseek_dest base (Z_to_bv 64 off)) as [r|] eqn:Hdst.
  - apply (facts_det segs ms mo _ (Z_to_bv 64 62) (mkEffect r [] [])
             (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (fe_at e r)) mo) []);
      [exact Hsvc | | | exact Hh | ].
    + intros o. rewrite Hd. rewrite (lseek_file_outcome _ _ _ _ _ _ _ _ _ _ _ Hlk Hfe Hfs Hwm Hb). rewrite Hdst.
      reflexivity.
    + intros rsp mo' evs. cbn [nstep]. unfold lseek_res. cbv zeta. rewrite Hlk, Hfe, Hfs, Hb, Hdst.
      unfold eff0. rewrite strip_mkEffect. tauto.
    + apply (minv_set_fd mo fd (fe_at e r) p Hminv Hfd); [exact (fe_at_path3 e p cur r Hfe He3) | congruence].
  - apply (facts_det segs ms mo _ (Z_to_bv 64 62) (mkEffect (errno_ret EINVAL) [] []) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. rewrite Hd. rewrite (lseek_file_outcome _ _ _ _ _ _ _ _ _ _ _ Hlk Hfe Hfs Hwm Hb). rewrite Hdst.
      reflexivity.
    + intros rsp mo' evs. cbn [nstep]. unfold lseek_res. cbv zeta. rewrite Hlk, Hfe, Hfs, Hb, Hdst.
      unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.

Lemma writef_facts : forall ms mo fd bs,
  at_node segs (NWriteF fd bs) ms -> minv mo -> m_halted mo = None -> nsafe (NWriteF fd bs) mo ->
  node_facts segs ms mo (NWriteF fd bs).
Proof.
  intros ms mo fd bs (Hsvc & Hfd & Ha0 & Ha2 & Hn1 & Hmax & Hrom & buf & Ha1 & Hb0 & Hbe & Hbs) Hminv Hh Hsafe.
  set (i := sys_input segs ms (Z_to_bv 64 64)).
  set (cnt := Z_to_bv 64 (Z.of_nat (length bs))).
  assert (Hsp : forall o, syscall_spec i mo o <-> write_spec (Z_to_bv 64 fd) (Z_to_bv 64 buf) cnt i mo o).
  { intros o. subst i cnt. rewrite syscall_spec_64 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  assert (Hcnt : bv_unsigned cnt = Z.of_nat (length bs)) by (subst cnt; apply unsigned_lit; unfold MAX_RW_COUNT in Hmax; lia).
  assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned cnt) = true).
  { subst cnt. apply access_okb_wr; unfold TASK_SIZE; lia. }
  assert (Hrg : modeled_rw_range (Z_to_bv 64 buf) cnt = true).
  { unfold modeled_rw_range. rewrite Hacc. apply Bool.orb_true_r. }
  assert (H0 : w_is0 cnt = false).
  { subst cnt. rewrite w_is0_lit by (unfold MAX_RW_COUNT in Hmax; lia). apply Z.eqb_neq. lia. }
  assert (Hsrc : write_source (in_mem i) (Z_to_bv 64 buf) cnt = bs).
  { rewrite write_source_small by (rewrite Hcnt; exact Hmax).
    apply readable_bytes_full. subst i cnt. rewrite in_mem_si.
    change (Z_to_bv 64 buf) with (wa buf). apply read_bytes_map_bytes_in; [|lia].
    exact (bytes_at_in _ _ _ _ Hrom Hbs). }
  assert (Hne : length bs <> 0%nat) by lia.
  assert (Hk : forall z, 0 <= z < 3 -> bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 z) = false) by (intros z Hz; apply fd_ne_std; lia).
  cbn [nsafe] in Hsafe.
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - destruct (minv_fd_cases mo _ _ Hminv Hlk)
      as [(c & -> & Hc) | [-> | [(p & off & d & -> & Hfs) | (p & off & d & [-> | ->] & Hfs)]]].
    + exfalso. rewrite unsigned_lit in Hc by lia. lia.
    + apply (facts_det segs ms mo _ (Z_to_bv 64 64) (mkEffect (errno_ret EBADF) [] []) mo []);
        [exact Hsvc | | | exact Hh | exact Hminv].
      * intros o. fold i. rewrite Hsp. apply write_ebadf_outcome. rewrite Hlk. exact I.
      * intros rsp mo' evs. cbn [nstep]. unfold write_res. cbv zeta. rewrite Hlk. unfold efferr, eff0.
        rewrite strip_mkEffect. tauto.
    + apply (facts_det segs ms mo _ (Z_to_bv 64 64) (mkEffect (errno_ret EBADF) [] []) mo []);
        [exact Hsvc | | | exact Hh | exact Hminv].
      * intros o. fold i. rewrite Hsp. apply write_ebadf_outcome. rewrite Hlk. exact I.
      * intros rsp mo' evs. cbn [nstep]. unfold write_res. cbv zeta. rewrite Hlk. unfold efferr, eff0.
        rewrite strip_mkEffect. tauto.
    + try rewrite Hlk in Hsafe. cbv iota in Hsafe. rewrite Hfs in Hsafe. cbv iota in Hsafe.
      apply (facts_det segs ms mo _ (Z_to_bv 64 64)
               (with_copyins [(Z_to_bv 64 buf, length bs)] (mkEffect (len_word bs) [] []))
               (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFileW p (off + len_word bs)))
                         (with_fs (fs_set (m_fs mo) p (file_write d off bs)) mo)) []);
        [exact Hsvc | | | rewrite m_halted_fds_fs; exact Hh | ].
      * intros o. fold i. rewrite Hsp. apply (write_filew_outcome _ _ _ _ _ _ p off d bs Hlk Hfs Hrg H0 Hacc Hsrc Hne Hsafe).
      * intros rsp mo' evs. cbn [nstep]. unfold write_res. cbv zeta. rewrite Hlk, Hfs. unfold eff0.
        rewrite strip_with_copyins, strip_mkEffect. tauto.
      * apply (minv_set_file mo _ (FdFileW p off) _ _ p Hminv Hlk); [discriminate | intros q; apply fs_set_keeps
                                                                   | reflexivity | apply fs_set_has].
    + (* the linux-process-semantics model's append (no cap, no cut: [append_cut d bs] is [bs], [append_count d cnt] is
         [cnt], [append_efbigb] is false) *)
      set (cs := append_cut d bs).
      assert (Hcs : write_source (in_mem i) (Z_to_bv 64 buf) (append_count d cnt) = cs)
        by (subst cs; unfold append_count, append_cut; exact Hsrc).
      assert (Hout : forall o, write_spec (Z_to_bv 64 fd) (Z_to_bv 64 buf) cnt i mo o <->
                 if rw_pos_einvalb off (Z.of_nat (length bs)) then o = Ok (mkEffect (errno_ret EINVAL) [] []) mo []
                 else o = Ok (with_copyins [(Z_to_bv 64 buf, length cs)] (mkEffect (len_word cs) [] []))
                             (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFileA p (append_new_pos d cs off)))
                                       (with_fs (fs_set (m_fs mo) p (file_write d (len_word d) cs)) mo)) []).
      { intros o. rewrite <- Hcnt.
        exact (write_filea_outcome _ _ _ _ _ o p off d cs Hlk Hfs Hrg H0 Hacc Hcs (append_cut_nonempty d bs Hne)). }
      destruct (rw_pos_einvalb off (Z.of_nat (length bs))) eqn:Hpos; try rewrite Hpos in Hout.
      * apply (facts_det segs ms mo _ (Z_to_bv 64 64) (mkEffect (errno_ret EINVAL) [] []) mo []);
          [exact Hsvc | | | exact Hh | exact Hminv].
        -- intros o. fold i. rewrite Hsp. apply Hout.
        -- intros rsp mo' evs. cbn [nstep]. unfold write_res. cbv zeta. rewrite Hlk, Hfs, Hpos. unfold efferr, eff0.
           rewrite strip_mkEffect. tauto.
      * apply (facts_det segs ms mo _ (Z_to_bv 64 64)
                 (with_copyins [(Z_to_bv 64 buf, length cs)] (mkEffect (len_word cs) [] []))
                 (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFileA p (append_new_pos d cs off)))
                           (with_fs (fs_set (m_fs mo) p (file_write d (len_word d) cs)) mo)) []);
           [exact Hsvc | | | rewrite m_halted_fds_fs; exact Hh | ].
        -- intros o. fold i. rewrite Hsp. apply Hout.
        -- intros rsp mo' evs. cbn [nstep]. unfold write_res. cbv zeta. rewrite Hlk, Hfs, Hpos. cbv iota.
           unfold eff0. rewrite strip_with_copyins, strip_mkEffect. tauto.
        -- apply (minv_set_file mo _ (FdFileA p off) _ _ p Hminv Hlk); [discriminate | intros q; apply fs_set_keeps
                                                                     | reflexivity | apply fs_set_has].
  - apply (facts_det segs ms mo _ (Z_to_bv 64 64) (mkEffect (errno_ret EBADF) [] []) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. fold i. rewrite Hsp. apply write_ebadf_outcome. rewrite Hlk. exact I.
    + intros rsp mo' evs. cbn [nstep]. unfold write_res. cbv zeta. rewrite Hlk. unfold efferr, eff0.
      rewrite strip_mkEffect. tauto.
Qed.

(** a write lps refuses from the fd entry and the count: lps's answer is
    the node's errno, whatever the buffer holds (RelSpecF's [write_ebadf_outcome] / [write_filea_refused_outcome]:
    both arms answer before the copy), and the model does not move. *)
Lemma writer_facts : forall ms mo fd n,
  at_node segs (NWriteR fd n) ms -> minv mo -> m_halted mo = None -> nsafe (NWriteR fd n) mo ->
  node_facts segs ms mo (NWriteR fd n).
Proof.
  intros ms mo fd n (Hsvc & Hfd & Ha0 & Ha2 & Hn & buf & Ha1 & Hb0 & Hbe) Hminv Hh Hsafe.
  cbn [nsafe] in Hsafe.
  set (i := sys_input segs ms (Z_to_bv 64 64)).
  set (cnt := Z_to_bv 64 n).
  assert (Hsp : forall o, syscall_spec i mo o <-> write_spec (Z_to_bv 64 fd) (Z_to_bv 64 buf) cnt i mo o).
  { intros o. subst i cnt. rewrite syscall_spec_64 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  assert (Hcnt : bv_unsigned cnt = n) by (subst cnt; apply unsigned_lit; unfold MAX_RW_COUNT in Hn; lia).
  assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned cnt) = true).
  { subst cnt. apply access_okb_wr; unfold TASK_SIZE; lia. }
  assert (Hrg : modeled_rw_range (Z_to_bv 64 buf) cnt = true).
  { unfold modeled_rw_range. rewrite Hacc. apply Bool.orb_true_r. }
  assert (H0 : w_is0 cnt = false).
  { subst cnt. rewrite w_is0_lit by (unfold MAX_RW_COUNT in Hn; lia). apply Z.eqb_neq. lia. }
  assert (EB : forall e, wref_errno fd n mo = Some e ->
     forall rsp mo' evs, nstep (NWriteR fd n) mo rsp mo' evs <->
       (rsp = strip (mkEffect (errno_ret e) [] []) /\ mo' = mo /\ evs = [])).
  { intros e He rsp mo' evs. cbn [nstep]. rewrite He. unfold efferr, eff0. rewrite strip_mkEffect. split.
    - intros (-> & -> & e' & He' & ->). injection He' as <-. split; [reflexivity|]. split; reflexivity.
    - intros (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|]. exists e. split; reflexivity. }
  unfold wref_errno in EB, Hsafe.
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk; try rewrite Hlk in EB; try rewrite Hlk in Hsafe.
  - destruct (minv_fd_cases mo _ _ Hminv Hlk)
      as [(c & -> & Hc) | [-> | [(p & off & d & -> & Hfs) | (p & off & d & [-> | ->] & Hfs)]]].
    + exfalso. rewrite unsigned_lit in Hc by lia. lia.
    + apply (facts_det segs ms mo _ (Z_to_bv 64 64) (mkEffect (errno_ret EBADF) [] []) mo []);
        [exact Hsvc | | | exact Hh | exact Hminv].
      * intros o. fold i. rewrite Hsp. apply write_ebadf_outcome. rewrite Hlk. exact I.
      * apply EB. reflexivity.
    + apply (facts_det segs ms mo _ (Z_to_bv 64 64) (mkEffect (errno_ret EBADF) [] []) mo []);
        [exact Hsvc | | | exact Hh | exact Hminv].
      * intros o. fold i. rewrite Hsp. apply write_ebadf_outcome. rewrite Hlk. exact I.
      * apply EB. reflexivity.
    + exfalso. apply Hsafe. reflexivity.
    + cbv iota in EB, Hsafe. try rewrite Hfs in EB. try rewrite Hfs in Hsafe. cbv iota in EB, Hsafe.
      (* in the linux-process-semantics model only the position test refuses an append *)
      destruct (rw_pos_einvalb off n) eqn:Hpos.
      * apply (facts_det segs ms mo _ (Z_to_bv 64 64) (mkEffect (errno_ret EINVAL) [] []) mo []);
          [exact Hsvc | | | exact Hh | exact Hminv].
        -- intros o. fold i. rewrite Hsp.
           rewrite (write_filea_refused_outcome _ _ _ _ _ o p off d Hlk Hfs Hrg Hacc
                      (or_introl (eq_trans (f_equal (rw_pos_einvalb off) Hcnt) Hpos))).
           rewrite Hcnt, Hpos. reflexivity.
        -- apply EB. reflexivity.
      * exfalso; apply Hsafe; reflexivity.
  - apply (facts_det segs ms mo _ (Z_to_bv 64 64) (mkEffect (errno_ret EBADF) [] []) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. fold i. rewrite Hsp. apply write_ebadf_outcome. rewrite Hlk. exact I.
    + apply EB. reflexivity.
Qed.

(** lps's removal of an implied directory keeps every key not under it. *)
Lemma strip_dir_prefixb : forall p q,
  path_strip_prefix (p ++ [slash_byte]) q <> None -> dir_prefixb p q = true.
Proof.
  induction p as [|a p IH]; intros q H; destruct q as [|b q]; cbn [app path_strip_prefix dir_prefixb] in *.
  - congruence.
  - destruct (bv_eqb slash_byte b) eqn:E; [|congruence]. unfold bv_eqb in *. rewrite Z.eqb_sym. exact E.
  - congruence.
  - destruct (bv_eqb a b); [|congruence]. rewrite Bool.andb_true_l. apply IH. exact H.
Qed.


Lemma existsb_key_false : forall (fs : Fs.Fs) q (f : path -> bool),
  fs_lookup fs q <> None -> existsb (fun qd => f (fst qd)) fs = false -> f q = false.
Proof.
  induction fs as [|[q0 d0] r IH]; intros q f Hq Hex; cbn [fs_lookup existsb fst] in Hq, Hex; [congruence|].
  apply Bool.orb_false_iff in Hex as [H0 Hr].
  destruct (path_eqb q q0) eqn:E.
  - apply path_eqb_eq in E. subst q0. exact H0.
  - exact (IH q f Hq Hr).
Qed.

(* the safe-name premise is the linux-process-semantics model's one: no key lives under the name (an implied directory
   is declined for every flags value), and for a plain unlink no fd names it. *)
Lemma unlink_res_ok : forall (rmdir : bool) p mo o,
  fs_under (m_fs mo) p = false /\ (if rmdir then True else fd_names_path (m_fds mo) p = false) ->
  unlink_res rmdir p mo o -> exists eff mo' evs, o = Ok eff mo' evs /\ eff_copyins eff = [].
Proof.
  intros rmdir p mo o (Hu & Hs) H. unfold unlink_res in H. cbv beta zeta in H. rewrite Hu in H.
  destruct (fs_lookup (m_fs mo) p).
  - destruct rmdir; cbv iota in Hs, H.
    + destruct H as [(e & _ & ->) | ->]; eexists _, _, _; split; reflexivity.
    + rewrite Hs in H. destruct H as [(e & _ & ->) | ->]; eexists _, _, _; split; reflexivity.
  - subst o. eexists _, _, _; split; reflexivity.
Qed.

Lemma unlink_res_pres : forall rmdir p mo rsp mo' evs,
  minv mo -> m_halted mo = None ->
  (rmdir = false -> fd_names_path (m_fds mo) p = false) ->
  fs_under (m_fs mo) p = false ->
  unlink_res rmdir p mo (Ok rsp mo' evs) -> m_halted mo' = None /\ minv mo'.
Proof.
  intros rmdir p mo rsp mo' evs Hminv Hh Hfd Hu H. unfold unlink_res in H. cbv zeta in H. rewrite Hu in H.
  - destruct (fs_lookup (m_fs mo) p) as [d|].
    + destruct rmdir; cbv iota in H;
        [destruct H as [(e & _ & H) | H]; apply Ok_inj in H as (_ & -> & _); auto|].
      specialize (Hfd eq_refl). rewrite Hfd in H.
      destruct H as [(e & _ & H) | H]; apply Ok_inj in H as (_ & -> & _); [auto|].
      split; [rewrite m_halted_fs; exact Hh|]. apply minv_with_fs; [exact Hminv|].
      intros k e q Hk Hq.
      assert (Hpq : path_eqb q p = false).
      { destruct (path_eqb q p) eqn:E; [|reflexivity]. apply path_eqb_eq in E. subst q.
        pose proof (fd_names_path_false _ _ _ _ _ Hfd Hk Hq) as F. rewrite path_eqb_refl in F. discriminate F. }
      rewrite (fs_lookup_remove_other _ _ _ Hpq).
      pose proof (minv_old_entry mo (m_fs mo) k e Hminv Hk (fun q0 H0 => H0)) as Ho.
      destruct e; cbn [fe_path3] in Hq; try discriminate Hq; injection Hq as ->; exact Ho.
    + apply Ok_inj in H as (_ & -> & _); auto.
Qed.

Lemma unlinkat_facts : forall ms mo path rmdir,
  at_node segs (NUnlinkat path rmdir) ms -> minv mo -> m_halted mo = None -> nsafe (NUnlinkat path rmdir) mo ->
  node_facts segs ms mo (NUnlinkat path rmdir).
Proof.
  intros ms mo path rmdir (Hsvc & Ha0 & Ha2 & Hnz & Hrom & Hp & Hlo) Hminv Hh (Hne & Hlen & Hsl & Hnd & Hu & Hs').
  assert (Hs : fs_under (m_fs mo) path = false /\ (if rmdir then True else fd_names_path (m_fds mo) path = false))
    by (split; [exact Hu | exact Hs']).
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 35)).
  assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
  { unfold read_cstr. change (in_mem i) with (ms_read_byte ms).
    apply (read_cstr_aux_bytes_in path path_max);
      [unfold NAME_MAX, path_max in *; lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
  set (flw := Z_to_bv 64 (if rmdir then AT_REMOVEDIR else 0)).
  assert (Hfl : modeled_unlink_flags flw = true) by (subst flw; destruct rmdir; vm_compute; reflexivity).
  assert (Hrm : unlink_rmdir flw = rmdir) by (subst flw; destruct rmdir; vm_compute; reflexivity).
  assert (Hsp : forall o, syscall_spec i mo o <-> unlinkat_spec AT_FDCWD32 (areg ms 11) flw i mo o).
  { intros o. subst i flw. rewrite syscall_spec_35 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha2.
    rewrite AT_FDCWD32_eq. reflexivity. }
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp.
  apply (facts_body ms mo _ (Z_to_bv 64 35) (open_reads i (wa (bv_unsigned (areg ms 11))))
           (unlink_res rmdir path mo)); [exact Hsvc | | | | |].
  - intros o. fold i. rewrite Hsp. rewrite <- Hrm.
    apply unlinkat_plain_outcome; [reflexivity | exact Hfl | exact Hc | exact Hne | exact Hsl | exact Hnd | exact Hlen].
  - intros H. destruct (unlink_res_ok rmdir path mo Unmodeled Hs H) as (eff & mo' & evs & E & _). discriminate E.
  - intros eff mo' evs H. destruct (unlink_res_ok rmdir path mo _ Hs H) as (eff' & mo'' & evs' & E & Hci).
    apply Ok_inj in E as (-> & _ & _). exact Hci.
  - intros rsp mo' evs. reflexivity.
  - intros rsp mo' evs H. apply (unlink_res_pres rmdir path mo rsp mo' evs Hminv Hh); [| exact Hu | exact H].
    intros ->. exact Hs'.
Qed.

Lemma lseek_facts : forall ms mo fd off whence,
  at_node segs (NLseek fd off whence) ms -> minv mo -> m_halted mo = None -> nsafe (NLseek fd off whence) mo ->
  node_facts segs ms mo (NLseek fd off whence).
Proof.
  intros ms mo fd off whence (Hsvc & Hfd & Hwh & Ha0 & Ha1 & Ha2) Hminv Hh Hnd.
  assert (Hd : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 62)) mo o <->
                         lseek_spec (Z_to_bv 64 fd) (Z_to_bv 64 off) (Z_to_bv 64 whence)
                           (sys_input segs ms (Z_to_bv 64 62)) mo o).
  { intros o. rewrite syscall_spec_62 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia). rewrite whence32_small by exact Hwh. reflexivity. }
  cbn [nsafe] in Hnd.
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - destruct (minv_fd_cases mo _ _ Hminv Hlk)
      as [(c & -> & Hk) | [-> | [(p & cur & d & -> & Hfs) | (p & cur & d & Hwa & Hfs)]]].
    + exfalso. rewrite unsigned_lit in Hk by lia. lia.
    + exfalso. first [exact (Hnd eq_refl) | exact (Hnd Hlk)].
    + exact (lseek_file_facts ms mo fd off whence _ p cur d Hsvc Hminv Hh Hd Hfd Hwh Hlk eq_refl eq_refl Hfs).
    + destruct Hwa as [-> | ->];
        exact (lseek_file_facts ms mo fd off whence _ p cur d Hsvc Hminv Hh Hd Hfd Hwh Hlk eq_refl eq_refl Hfs).
  - apply (facts_det segs ms mo _ (Z_to_bv 64 62) (mkEffect (errno_ret EBADF) [] []) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. rewrite Hd. apply (lseek_ebadf_outcome _ _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. unfold lseek_res. cbv zeta. rewrite Hlk. unfold efferr, eff0.
      rewrite strip_mkEffect. tauto.
Qed.

End PerNodeF.

(** The allocation nodes read through their checkers.  Since the forced-only port the node relation also
    says the outcome is not a spurious refusal of the node's input ([munmap] injects nothing, so its
    reading is unchanged). *)
Lemma nstep_brk_iff : forall req mo eff mo' evs,
  nstep (NBrk req) mo eff mo' evs <->
  (check_brk (Z_to_bv 64 req) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 214 [Z_to_bv 64 req]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_brk.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_brk_shape _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mmap_iff : forall addr len prot flags mo eff mo' evs,
  mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  nstep (NMmap addr len prot flags) mo eff mo' evs <->
  (check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
              (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg
          (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                           Z_to_bv 64 (-1); Z_to_bv 64 0]) mo eff).
Proof.
  intros until evs; intros Hnr. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mmap.
  split; [tauto|]. intros [H Hns].
  split; [exact (proj1 (proj2 (check_mmap_shape _ _ _ _ _ _ _ _ _ _ Hnr H)))| auto].
Qed.

(* at LPS munmap (215) has an injected arm in the alloc family
   (Run.v alloc_mark_sysnos_dispatched, munmap_budget_refused_b), so under alloc_forced_cfg its node
   relation carries the not-spurious conjunct like brk / mmap / mprotect (the source's shape, simdjson
   l.2237-2244). *)
Lemma nstep_munmap_iff : forall addr len mo eff mo' evs,
  nstep (NMunmap addr len) mo eff mo' evs <->
  (check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_munmap.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_munmap_shape _ _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mprotect_iff : forall addr len prot mo eff mo' evs,
  nstep (NMprotect addr len prot) mo eff mo' evs <->
  (check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg
          (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mprotect.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_mprotect_shape _ _ _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mm_vm_only : forall n mo eff mo' evs,
  match n with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
             | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
  nstep n mo eff mo' evs -> vm_only mo mo' /\ evs = [] /\ eff_copyins eff = [].
Proof.
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "##q;p%1p%2p'2g040?S10g00eIS11g01;WS12Q11g0000S13g00o;S14O1Q10p-0f4g00]HS15Q!s%4g00]eS16g004SS17g004mS18g035PS19g009CS1:g001SS1;g0021S1<Q!s%1g002VS1=O1O1O1S1>!s/%O1S1?f0O2O1g00\hS1@O3S1AQ16!s%$!t_6i201ni212fdi224bufsi234pathi243bufi255counti263reqi274codei284addri293leni2:4proti2;5flagsi2<2fli2=2bsi2>3offi2?6whencei2@5rmdiri2A2n0n01120000B20121122101233!s3%412510121!sC&60010127101264012812912:12;2!s4&3!s<,2012312<!sc&=!s{&>12?!s{+312@00!sH&Ag01BeS1Bf5f4f3f2f1O5Q10!xL&0!vf8!v~$!w/?!uY~!uYVQ1Bf1f7f6f5f4O5g00<=S1Cg041WS1Df8f6O2Q1CQ17Q13Q14O1f5g00;]S1E!s5$O3!sB%g000Pg0010S1FQ1?O1S1Gg00n\O2S1HO1S1Ig0430S1Jf7O1Q1EQ!s=%KO3O2O2i2B1HpB112Bi2C2Hn!s2$Cf6g003;S1L!tO$3Q1FQ1;Q!{Q'S1MO1!vx$Bg01Jd!wl$2f:f9f8f7!uH$^]S1N!u:$Df;f9!uF48Q!uA1IQ1Jf:O1Q!th'f1O2S1OpB012B!s+$C!s+$2!s+$1f1f0O2Q1M!tU'43jf1O1f8!vw%O5Q!tN+9f7!tN46!tN78!tN-S1P!tQ%Q!tQ43f0O1Q1L!s%'!tO&5B!zn&3f<f;f:f9!tS/=f;!tS4:!tS7<!u{4R!tP45!s+$4!v%&2!v'$3!tZ/6Z!v'3!u=51!u=/!s^&82!x:3Q!wJ66!wJ1!sb%0gX!{8%f3!un/7f5!un44!un76!un4S!tG/!tt/9J!xY6Pf0O2!ty47!u[+6!sb%:bS1T!se3LQ11Q12!s+$!tr%!u$$BQ1Tf4O1!xF%f0O5!u?%g03CjS1Ug04<:S1VQ1:Q1?f5O2S1Wf3f4O3g03L1S1X!vm%S1YO3g00AgS1Zg04=?S1[g04>@S1\g04?bS1]g00;?S1^!#9Y$?ZS1_Q1_Q1<!s+-!#9k'`!s/'a!s,%bg008CS1cQ1GQ1W!w#$GO1S1dO3S1eO2!w^$4O1O2pB1000S1f!w\'UQ!u9+4O2S1gf2f3O3Q1X!xP%S1hO3Q1ZQ1[Q1\Q1]Q1bQ!t8&gQ!t0%iO2S1jf3f2!t3%!v[&5O1!#7m+S1k!tJ%Q1k!tJ66O2S1lf4f5!tJ%3f!}=$m!tJ<l!tJ&nO2f5f4!uT/g04A>!tH'f0O5f1n211100!#8&$0!s#%i2D3evs!y@$Di2E3mo'!s3$Ei2F3eff!s3$Fi2G2mo!s2$G!{g%!yI9fpB112D!s+$E!s+$F!s+$G!s+$6f0f3!|g'f1O6!uz63O2S1of9f:!uz%8f7O2!uw<o!uw&p!}g%!w@'!s|/gf:f;!sr%9f8!sr2jf;f:O!{T'Df<f:!}b49!}b7;!}b/0!t=-lf<f=!t=%;f:O2S1q!u4<!ug$7O2S1r!u>&sO2f>f=O4O1g04B]!sJ&8O2S1tf>f?f=f<f1O6i2H2_H!wQ$!s+%B!zh%n20!xR,!s/$00pB212Bi2I2H!s2%I!#4~4!#7w1LQ1A!#34$D>S1u!{$+4f>!tP$;!#3:%!s%+!xx47Q18Q19Q1gO1Q!#D7$v!#3Y&u!#4$'4!#@q-!w|&g03o9S1w!ur&9O2S1xQ1tQ1r!{X$:Q1?g02AE!~k%2S1y!s;'09!}<$z!|Q$8Q!|H5^!#3M&!s%%!#3J%!#3G${!w]'x!s/'t!s/'r!}#-!s/%y!s/'z!x$$O3S1|O3!s$&!}C4S1}!zS-w!uC-W!sq$zf3f4O8Q1Y!u#3{!tZFWQ!tJ0!#5='!w2&!||%6O4!#E#&O5S1~!#46&~!tg1!w9$:O2S20Q!w<,!tq$5f6O8Q1X!t/$2!tw;20!ve@!tw-S21!xr%!#4c/EV!y3'!#4k,9!#4k8pB!s+&12D!#4c$!#4\$!#4V,;!s+$:!s+$9!s+$8!zwBvQ1}!t\%!#4z?;!s+$:!s+$9!s+$8f0!u,+@f?!|8$2f1O:!w$1!xc%gQ1o!vv&?f@!vv%>f=!vv=!x]0!s/%g!s/'o!xo1@f?!#5_3w!z/-g!tG&@fA!tG%?f>O2S2!tJ=r!tS@!tJ/Af@!#6M,Bf@!#6M3?!#6M6A!#6M7wQ!~W0!u'$BfC!u'%Af@!vL121fDfC!#69%G6!{2&;O2Q!{2,!si$DfEfCfBf7f1O<!#6A61!#6A9!#6;9!yz6!zx+4!y~'!#B[%HXS23!#E84!zJ:CQ1BQ23f5f4O2!#Bb2Q1Ug04J0S24!xH%f3f4O4!#3K5^Q1_Q!#A^%25!x:-eO3S26!#AQ527!yR,24!yL%f2f3O4Q!#AA3!sx,WQ1iO3S28O2S29!#AA023!~K$2!#AC,!|L$000Q2:!t<1rQ!#A<%4!#7i4!t<,rQ1nO3S2;!#A37K8!#3H/6!#3H;!#3B<!#361!wd327!#3#?!~s,4f!#L~'f1O!vx2gQ1of;f<O4Q1Xf:f9!~a4!uh,gQ1pO3S2<O2f<f;!~C3!wo+<f=O4Q!#?_029f=f<!}R->f<!}R4;!}R7=!}R7!wm+>f?!u1%=f<O2S2=!u4<tQ1sO3S2>!#4Q+g04LZ!}R%f@fAf?f>f1O7!}J70!}JQ!}>'!#N_%L!}=2N>S2?!#Qc6L!}BB?!#WZ%3!}D9OVS2@!#6i'!}G$5!}G9!#LB'<!#?y,=!#?v+!#?|%2A!{U,26!#=v0!}b'B!xq-@!#83'!}e$5!}e6!sx+lQ28!#<w$C!}b2?!#B}%3!}d/D!}d'D!t>1t!}g-5!}g6!t>+tQ2;!#AT6g04Pd!#>017!}fV!#=|:!}o4B!}o@!#=j2!te%!#Fv%f1O8!uu1!#=c%f=f>O5Q1X!}P$2!u{<WQ2<!u{$!#I]%!}w0!x+->f?O5Q!|]12Cf?f>!}z-@f>!}z4=!}z7?!}z8!x'-@fAO5Q2!u-=xQ2>!u-$BfA!}q&RH!#<H'fBfCfAf@f1O8!}t7!#<@Q!#<:0!#Z|'M!x=$!#XQ%Snf!#ZGE!#=v$3!~f-!#^n+UF!shG=!s+$1!#3P3!sk&V^!#3M6!#]G4?!s+$>!ss&!#]G5X6!#]GKMQ18!s^+YN!u<G@!u~1!sb&Zf!#]G-!#\\4!tl,\>!t4G!}V%!vJ&!#hA%10B21!#hA%112331!#hA+1121!sC&601111271112641!#hA/!s4&3!s<,21!#hA%!sc%=!s{&>12?!s{+312@0!t,'0!tb%!u$4!#3R:0o").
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
Lemma nsafe_mmap_rw_null : forall len mo,
  nsafe (NMmap 0 len (PROT_READ + PROT_WRITE) (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof. intros len mo. apply nsafe_mmap_rw. apply place_declined_b_null. Qed.

Lemma nsafe_mmap_none_null : forall len mo,
  nsafe (NMmap 0 len PROT_NONE (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof. intros len mo. apply nsafe_mmap_none. apply place_declined_b_null. Qed.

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

(** gzio: an fd replaced by one of the same path, on the same file system. *)
Lemma minv_set_file0 : forall mo k e0 e p,
  minv mo -> fd_lookup (m_fds mo) k = Some e0 -> fe_path3 e0 <> None ->
  fe_path3 e = Some p -> fs_lookup (m_fs mo) p <> None ->
  minv (with_fds (fd_insert (m_fds mo) k e) mo).
Proof.
  intros mo k e0 e p Hminv Hk0 He0 He Hp. pose proof Hminv as (M0 & M1 & M2 & _).
  assert (Hne : forall k' c, fd_lookup (m_fds mo) k' = Some (FdChannel c) -> bv_eqb k k' = false).
  { intros k' c Hk'. destruct (bv_eqb k k') eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k'.
    rewrite Hk0 in Hk'. injection Hk' as ->. exfalso. apply He0. reflexivity. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k' e'. rewrite fd_lookup_insert. destruct (bv_eqb k k').
  - intros H. injection H as <-. right. destruct e; cbn [fe_path3] in He; try discriminate He;
      injection He as ->; exact Hp.
  - intros H. left. exact H.
Qed.

Lemma minv_preserved_gen : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> no_noreserve n ->
  (forall p, n = NUnlinkat p false -> fd_names_path (m_fds mo) p = false) ->
  (* The linux-process-semantics model declines unlinkat of an implied directory, so the unlink node needs no key under it *)
  (forall p rm, n = NUnlinkat p rm -> fs_under (m_fs mo) p = false) ->
  nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh Hsafe Hun Hrm H.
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
  - exact (wcreate_res_pres _ _ _ _ _ _ Hminv Hh H).
  - destruct H as [_ H]. unfold write_res in H. cbv zeta in H.
    (* 14 fd kinds in the linux-process-semantics model; the append has no -EFBIG arm *)
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off| |s|pi pw|rd wr| |si sside sst|ectx|fam|ai aaf]|] eqn:Hlk;
      try contradiction; try (destruct H as [_ ->]; auto; fail).
    + destruct (fs_lookup (m_fs mo) p) as [d|]; [|contradiction]. destruct H as [_ ->].
      split; [rewrite m_halted_fds_fs; exact Hh|].
      apply (minv_set_file mo _ (FdFileW p off) _ _ p Hminv Hlk); [discriminate | intros q; apply fs_set_keeps
                                                                   | reflexivity | apply fs_set_has].
    + destruct (fs_lookup (m_fs mo) p) as [d|]; [|contradiction].
      destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [destruct H as [_ ->]; auto|].
      destruct H as [_ ->].
      split; [rewrite m_halted_fds_fs; exact Hh|].
      apply (minv_set_file mo _ (FdFileA p off) _ _ p Hminv Hlk); [discriminate | intros q; apply fs_set_keeps
                                                                   | reflexivity | apply fs_set_has].
  - destruct H as [_ H]. unfold lseek_res in H. cbv zeta in H.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk; [|destruct H as [_ ->]; auto].
    destruct (fe_file e) as [[p cur]|] eqn:Hfe; [|contradiction].
    destruct (fs_lookup (m_fs mo) p) as [d|] eqn:Hfs; [|contradiction].
    destruct (lseek_base (Z_to_bv 64 whence) cur (len_word d)) as [base|]; [|contradiction].
    destruct (lseek_dest base (Z_to_bv 64 off)) as [r|]; destruct H as [_ ->]; [|auto].
    split; [rewrite m_halted_fds; exact Hh|].
    assert (He3 : fe_path3 e = Some p).
    { pose proof Hminv as (_ & _ & _ & _ & _ & _ & _ & MR & _).
      destruct e; cbn [fe_file] in Hfe; try discriminate Hfe; injection Hfe as -> ->; try reflexivity.
      exfalso. exact (MR _ _ _ Hlk). }
    apply (minv_set_file0 mo _ e _ p Hminv Hlk); [congruence | exact (fe_at_path3 e p cur r Hfe He3) | congruence].
  - destruct H as (_ & -> & _). auto.
  - apply (unlink_res_pres rmdir path mo eff mo' evs Hminv Hh); [| exact (Hrm path rmdir eq_refl) | exact H].
    intros ->. exact (Hun path eq_refl).
  - destruct H as (_ & H). destruct (fd_lookup _ _); destruct H as [_ ->]; [|auto].
    split; [exact Hh|]. apply minv_remove; [assumption | lia].
  - (* NWriteR moves nothing *) destruct H as (_ & -> & _). auto.
Qed.

Lemma nsafe_no_noreserve : forall n mo, nsafe n mo -> no_noreserve n.
Proof.
  intros n mo H. destruct n; try exact I. cbn [nsafe] in H. eapply mmap_safe_noreserve. exact (proj1 H).
Qed.

Lemma minv_preserved : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> nsafe n mo -> nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh Hsafe H.
  refine (minv_preserved_gen n mo eff mo' evs Hminv Hh (nsafe_no_noreserve n mo Hsafe) _ _ H).
  - intros p ->. cbn [nsafe] in Hsafe. destruct Hsafe as (_ & _ & _ & _ & _ & Hs). exact Hs.
  - intros p rm ->. cbn [nsafe] in Hsafe. destruct Hsafe as (_ & _ & _ & _ & Hu & _). exact Hu.
Qed.

(* no node step changes the kernel build (the malloc ledger reads it
   through the vDSO pair). Same case split as minv_preserved_gen. *)
(** The non-allocation nodes' syscalls are not filtered under the forced-only configuration: none is an
    injecting arm except [openat], whose family (fs) stays may-fail. *)
Lemma nonalloc_family_on : forall segs n ms x8,
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NExit _ => False | _ => True end ->
  at_node segs n ms -> ms_svc_pending ms = Some x8 ->
  injected_family_off alloc_forced_cfg (sys_input segs ms x8) = false.
Proof.
  intros segs n ms x8 Hn Hat Hsvc. unfold injected_family_off. rewrite in_sysno_si.
  destruct n; try contradiction; cbn [at_node] in Hat;
    first [ rewrite (proj1 Hat) in Hsvc | rewrite Hat in Hsvc ]; injection Hsvc as <-; reflexivity.
Qed.

Lemma nonalloc_facts_fo : forall segs n ms mo,
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NExit _ => False | _ => True end ->
  at_node segs n ms -> node_facts segs ms mo n -> node_facts_fo segs ms mo n.
Proof.
  intros segs n ms mo Hn Hat Hf. apply node_facts_fo_of_node_facts; [| exact Hf].
  intros x8 Hsvc. exact (nonalloc_family_on segs n ms x8 Hn Hat Hsvc).
Qed.

Lemma all_facts : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo -> node_facts_fo segs ms mo n.
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe. destruct n; try contradiction.
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply writev_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply open_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply read_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply close_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply ioctl_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply set_tid_facts; assumption].
  - apply brk_facts; assumption.
  - apply mmap_facts; assumption.
  - apply munmap_facts; assumption.
  - apply mprotect_facts; assumption.
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply openf_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply writef_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply lseek_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply fcntl_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply unlinkat_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply closeneg_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply writer_facts; assumption].
Qed.

Definition exit_code (c : Z) : word := bv_and (Z_to_bv 64 c) (Z_to_bv 64 255).

Lemma exit_node_facts_fo : forall segs ms mo c,
  at_node segs (NExit c) ms -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted (exit_code c) mo)) /\ evs = [ExitEv (exit_code c) (m_fs mo)])
  /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) [ExitEv (exit_code c) (m_fs mo)]
       (SNext (mkCfg ms (with_halted (exit_code c) mo))).
Proof.
  intros segs ms mo c Hat Hh.
  assert (Hx : exists x8, ms_svc_pending ms = Some x8).
  { destruct (proj1 Hat) as [H|H]; eexists; exact H. }
  destruct Hx as [x8 Hsvc].
  apply (exit_kit_cfg segs alloc_forced_cfg ms mo x8 (exit_code c) Hsvc Hh).
  exact (exit_char segs ms mo c x8 Hat Hsvc).
Qed.

Lemma nonexit_node_facts : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     exists eff mo', X = SNext (mkCfg (nret ms eff) mo') /\ nstep n mo eff mo' evs)
  /\ (forall eff mo' evs, nstep n mo eff mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms eff) mo')))
  /\ (exists eff mo' evs, nstep n mo eff mo' evs).
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe.
  exact (node_kit_cfg segs ms mo n (all_facts segs n ms mo Hne Hat Hminv Hh Hsafe) Hh).
Qed.

(** The node relation is sound and complete for the FILTERED step relation at the zlib re-issue's
    configuration (memory forced-only); it replaces the unfiltered [nodes_sound] of the patch-04 tree. *)
Theorem nodes_sound_fo : forall segs,
  node_sound_cfg alloc_forced_cfg node segs (at_node segs) nstep nexit minv nsafe.
Proof.
  intros segs. constructor.
  -
    intros mo Hminv. exact (minv_lazy mo Hminv).
  -
    intros n ms Hat.
    assert (Hx : exists x8, ms_svc_pending ms = Some x8).
    { destruct n as [| | | | | |c| | | | | | | | | | |]; cbn [at_node] in Hat;
        first [ destruct Hat as [[H|H] _]; eexists; exact H
              | destruct Hat as [H _]; eexists; exact H
              | eexists; exact Hat ]. }
    destruct Hx as [x8 ->]. discriminate.
  -
    intros n ms mo evs X Hat Hh Hminv Hsafe Hst.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + destruct (exit_node_facts_fo segs ms mo c Hat Hh) as [Hc _]. destruct (Hc _ _ Hst) as [-> ->].
      right. eexists _, _. split; [reflexivity|]. split; [split; reflexivity| reflexivity].
    + destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (Hc & _ & _). left. exact (Hc _ _ Hst).
  -
    intros n ms mo rsp mo' evs Hat Hh Hminv Hsafe HP.
    assert (Hne : match n with NExit _ => False | _ => True end) by (destruct n; first [exact I | destruct HP]).
    destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & Hs & _). exact (Hs _ _ _ HP).
  -
    intros n ms mo code mo' Hat Hh Hminv Hsafe HX.
    destruct n as [| | | | | |c| | | | | | | | | | |]; try contradiction. cbn [nexit] in HX. destruct HX as [-> ->].
    split; [reflexivity|]. exact (proj2 (exit_node_facts_fo segs ms mo c Hat Hh)).
  -
    intros n ms mo Hat Hh Hminv Hsafe.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + right. eexists _, _. split; reflexivity.
    + destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & _ & Hp). left. exact Hp.
Qed.

(** Forced-only port: a refusal outcome of an allocation node, beside a non-refusal outcome of the same
    input, is not a node step — the node relation removes it as a spurious refusal.  This is the one fact
    the patch-04 proofs read off the patched errno lists ([mmap_errnos_when] of a [*_refusable] test);
    each use supplies the non-refusal outcome (the GRANT) of its arm. *)
Lemma nstep_refusal_no_grant : forall n i mo eff mo' evs eff2 mo2 evs2,
  node_input n = Some i -> nstep n mo eff mo' evs ->
  injected_family_off alloc_forced_cfg i = true ->
  refusal_b i mo (eff_ret eff) = true ->
  syscall_spec i mo (Ok eff2 mo2 evs2) -> refusal_b i mo (eff_ret eff2) = false -> False.
Proof.
  intros n i mo eff mo' evs eff2 mo2 evs2 Hi Hst Hoff Hr Hs2 Hnr2.
  destruct n; cbn [node_input] in Hi; try discriminate; injection Hi as <-; cbn [nstep node_input] in Hst;
    destruct Hst as (_ & _ & Hns);
    apply Hns; (split; [exact Hoff|]); (split; [exact Hr|]); exists eff2, mo2, evs2; split; assumption.
Qed.
