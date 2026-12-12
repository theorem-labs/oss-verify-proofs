(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Nodes.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 65 of its 1689 lines of code are new or changed and 311 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import PropExec MState Mem Exec ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Export RelSpec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Nodes () := KReplay.lz_vm "#%C&I47Corelib4Init9Datatypes4list00!sF=prod00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty<6option!uC/!tX4Z00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4GzFP3Lib5Nodes8bytes_in!szn;iovec_!t$$I46Stdlib5Lists4List7Forall2!wz45Logic3and!sA:2eq00C!v\;3sndC!xT@7Z_to_bvC5!td&6ZArith6BinInt1Z6of_nat!t1<6length!sf<2lt!sB<3pow!yx>Z!ySI1!tJ>e!tJ=ad!v9B;bv_unsigned!w$=fstC4ELinuxProcessSemantics?!s<25State9TASK_SIZE!x?3Peano2le!},/!t=3nat!v4/!sE7!v-=3mulC!z=66conca!u>R<MAX_RW_COUNT!x4@1I!t~@!z}3!u~'t!}7h3Mem2wa!um79nth_errorI!upP:iov_impor!u3$!saO=!s]%_!~n$sK!tE\1!uF7;!#3L%_indK!#3l>1!yW<!#90$2!sd@!z=3!#4R,1!#62mHcopy!vG&_aux_!#7>'!vTP?!sm2C!u378eq_ind_r!#;y<bool00!|i=eqb!#3';4negb!u,Q:access_okb!y<]2!{>Q9iov_entry!{=S@read!w'%!sg%!#41=in!z<=prod!z\D1!v/]3!tf=lt!whR7IOV_MAX!s\K6BvBase;word_to!#<C$!{0Piovs_!y-,!uB<8eqb_spec!{4<7reflec!#6z5!{u$6eq_symK!{sA2!sFB1!#3-72eq!#3,i7RelSpec@!v1,_of_le!#5r'9micromega;ZifyClass!us$w_iff!sMB9and_morph!sOB5mkrel!wT34Znat5Nat2Z6inj_!#?q4!sH-9is_nonnegI!t:5:ZM!tE,!s`$!vP$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#6U<uni!t\?4kin!~p$!tXK!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4f!#>@-!y`E2!v0D5Psatz06!sOK4!wM>3P!~{1!#D`53!t6K2!u\N1!|>@3!sD@2!|>F8!z9E2!z9I!#;H<!#Rm&2!t:E3!sIE5!#H0k;wa!#MB+!#:6:>pow_po!#5A+!#8m54True!#BF=:pow!sf9!vC,:comparison!sp>7!sL%e!xHF5!w}I5!w8E7!#<^;ind!#Eq8iff_refl!#9|Dapp!uCF3!w>85Fals!#Q04!w[/1!tn89!s_$!u5<7f_equalK!#E`Z1!#T%<app!#O=7app_nil_r!xj<5min_l!{dh6M!#Rl$!{d'_lit!uc\2!s`\3!#?D=8inj_succ!wh83no!#Z@<7eqb_neq!ynF7!sk<6ltb_ge!#7QM!#8NK5!sOK7!#QPmB!#HW1_of!t+o!#J?,_!#_c&!y+95Riscv7Prelude6bv_eqb!#OZJ>!sc$!sE+=machine_state00!#PIP5Model!#e^o7at_nodeK!sym4node06!tsn4minv!#O,P8m!sy$ed!s]Q5m_tid!u1n:node_facts!#?UC1C;!xFmPerNode9!tI$_de!#6,Q=SyscallEffect01!zgQ7MemCopy!{GTevent!s\NMonad7outcom!|]T!uZ2!#TT83iff!yZMpecs<s!s}%_spec!saK3Run9sys_inputC6!s\JSys6Kernel4ForkDset_tid_address!tQ&!#Iz'!#S{&MorphismsMtrans_co_eq_inv_impl!#T>$ism!s`5?Relation!s6&>iff_Tran!#m<$K!w~Y1!tq??eq_proper_proxy!#W|o?!wr/_9!#4cnE!wR'known_!ub&!t/iITree4resp!#t]9x!#8so4eff0!zR[@PID_MAX_ENVELOPE!#7oQwith!#7;q5strip!#^w9x!#j~o>!t9$_mk!#3k$!u;onstepC!#?nX>ms_svc_pending!}nZ2!}Bp!|?+fresh!|?p!t1'6Ok_inj!#<Vu=minv_!zj'!#B+s1!~F9or!~FqaregK!$--C1!z3Z6ms_romC9!u#]6Common8PropExec7seg!sz$!u{g3Mem!$,n%!#mLL!uZ6mem!yxn8!yx&3=iovs_ok_of_a!#3Pn6iov_ok!uhZ<ms_read_byte!#V$6>!#{w&!$-B%!u/m8std_chan!#EtQFdE!#v~V9fd_lookup!#JsSfd!$#mQ!tr+1C5!#<fL7!#FP%5w_is!#G4Q<!sb&Input0!#>,O2Fs9ReadWrite;writev!#EQ$!u2V4fd32!w#Q6in_arg!#DH}66!#G2D;reflexivity!sTE=iff_R!sX&e!vGW7fd32_i!#aH9iff_sym!#]G=7inj_iff!#\dE!#G>n8in_a2_si!szs1!szv0_si!$9v@4BvWf!#_{<modulo!sF<9mod_small!|~\8iovcnt!|BWmem!vOn;!#<%&!$BtpF!$73/!$3f,!#ko?;!$#e%_rev!#IEn!#q8,_!#KZo9!wV%!{&q!#>q$total!#=wM!y7%:!sb,!s_Q=gather!ww&!uDn@!t#0!uGT!y_2!#h$$e!too!#_S+!thQ<with_copyins!#:doH!#<{%chan_zero!#Mm'!#9''!#C0$7ListDef3map!#@8P!#`B%2!sx;6firstnK!#L/:!#StnB!#St$!vm0!uCPCiov_prefix!y7q!wW'C!wW/!wR'!#JKu;minv_reader!wA<2!#9kOMm4Mmap>mmap_modeled_b!siW?!si$no!#r;%!sjX@place_declin!tW$!xWP8m_kernel!s]Tvmmap!ymR?page_round_up_Z!ugX!vS&reserve_!$FG=and!vrXB!t1$off_al!#;%$!smX;!sm$anon!sfYA!sf$plain!sl^E!sl$fixed!z%/!$E1<e!$IsRtwo_pow_64!#PVQalloc_to!#PVQ9!y\$size!$'4<or!u<R;region_free!s`Rvm_!zK&!#vdQ<map_conta!#7GS7vm_mapsI!y$J6Checks3Sys!#}X&<check_resul!#RGM!sp6>!sp't_only!x<Rerrno_r!#>kR6EINVALK!uwk3!tMQ5EBADF!vS^<!un+_in!#3e\!sl$s!u|l1!spl2!#TzJ!sp&9Placement>linux_!#:w$i!|#R6kb_thp!voWH!#9P2acked_ok!xT^:listNN_eq!#8QXwith_!tf$backing!#4JQ!sf$!#=A$!#FMP6VmMaps!#i[L!#5c+!#9\&!#5cQvm_start_br!#L@Q6vm!s[U8vm_limit!tuU!wV&s!#8wQ:vm_init_spC7!yhT!y%'I!|t%!#=l,overflow!ywWC!yw,destroyed!snWI!t^-!so+_next!#@BW!td,rep!~v'!w4Q=maps_subtrac!tTXM!#Ap6span!uN\?!sx-rw!#CVXG!sj2udget!#4SM3!#Fg3!sr+!uM[L!sm1!vA$!tf`G!sw6!tk[I!#7|'!#9G$!#G&,!#?VQEXIST!|sX!tQ2!xiO!#9J5K!#BM0_no_un!#Q?%!#3_]V!#3_;!t01!#dXm!t:$safe_b!u/^:!u/,I!tkm!$#W$!$DRovm!#GFU;eff!#Zc&!$&-s2!sxt3!sxt4!sxt5!sxt7!sxt8!{w^9!{w%brk!#jbnnstep_brk_if!$PQn?!t|+_shap!$MYt9!#o_n!u|%mmap!u}r@!#6},!u~y:!yi^!#OB%munmap!ulo!vn&!s~$!vprB!u&/!vrz;!vrY8Mprotect!#Y1%m!s5&!uto!vx&!t$&!vzrD!u-1!v|%".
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#'N}p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000PS11g0010S12g001SS13g0021S14Q!s%1g002VS15O1O1O1S16O1S17!s2%8O1S19O1S1:Q1:O2S1;O1S1<Q10!s%$2Q13Q16!sS%=O1S1>O1S1?Q1:g003;Q!s;%@pB1000g003]S1Ag004;S1Bf1f0g005OS1Cf3O1O3g006fS1DQ1;Q1>!s+%g007DS1Eg007_S1F!t&%89S1GQ!te$f!s_%8VS1HQ19g009<S1Ig009\S1JQ1=f0O2O1S1KO2O3S1LQ!st$:<S1MQ1Kg00:XS1Ng00;5S1O!v5$!v,$S1PQ1Og00;SS1QQ!s%0!vN&!sM%RO1S1SO2S1TO2S1Ug00<8S1Vg00<TS1Wg00=1S1X!tm%=[S1Y!u2,O2Q1KO2g00>8S1ZO2O2O2i202bspB0120i213iov!s3$1S1[f4f3O5!u;%?0S1\g00?JS1]g00?iS1^O1Q1JQ1;f5O2S1_O2Q1\Q1_Q1]!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%G^!#Ku$`O1S1a!#L/+!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$AS1bO2O2Q1VQ1Wf3g00@HS1cQ1OQ17O1S1dQ1I!#ay%6!#di$e!sW%Z!s\&!sD%=g00@eS1fQ1=!sO$2O1g00A@S1gO2f4Q1Bf6f5Q1Cf8O1O3Q1EQ1Vg00B;S1hf6O2!s8%Q1Wf6!s{+Q1Cf9O1O2O1O2Q1NQ1P!th$8O1S1iO2S1jO2g00BYS1kg00C8S1lf0!sc,:!sc$2Q1FQ1@f9g00CPS1mQ1Wf8Q1If1!t'&1g00D\S1n!s^&;O1f1O3O3!#h}$i221ipB112!ss%g00E:S1og00F5S1pf8Q1mf7O1Q1HQ19!vQ,:!u1%O3g00G1S1q!t`$3f0!ua$hf8!un/9!un0<!un,jO2Q1kQ!uQ1=O1O2S1r!uT+<Q!uO%;!uO0Q!uJ+>!uJ1!uE,!tN':!tN$r!tB>>!vm0=!t?&<!t?:?!t?7!sb$oQ1p!t~$f;!vR5>!vR'Q1q!t@$!vM'!t8%!t\,?!v@BA!t|0@!t|&?!t|:B!t|7g00Gl!#nA&[Q1<Q1?Q!#nS0!v^$LQ1UO2!#kj$!#kc&sf1f0O5i234buf!#l/$3i244iov!s4%4g00HL!sm'sO3!s1'!t5%E!u0$:Q!#oD'3O3!vK1=f!|w$S1t!vN%EQ1MQ1tQ1T!}S&WQ1X!sV$Y!si,O2Q1tO!}x%O2O2S1u!t:64!t:53!t:%v!#pI$w!t='v!t=>4O3O2S1xQ1v!t@+S1y!va-[f3f2O5S1z!s;-s!#o>&!s8,g00HjS1{Q1;f7f5O3S1|Q1{Q1>f6f4O3S1}O5!x%+000f0!uI36!uI55!z&'S1~!uF'!sB'!#5E$20!uU>7!vl$20!uR,21!sm37!sm%2!sm$S23!sp98!sp%!#6X&S24!vB07f6O5S2!v00f8f7!vB1!v-$;f;f9O3!v:&!t$$S26!v:5!tq-9!tq%7!tq&8!tq9;!yQ%!s['!#51%!t}&9!t}0:f9O5S2:!t}0;f:O5g00IJ!s:,>f=f<f;g00Ih!wu3>!wu5=!tw%;!{T%MQ2;!u%$f7f3O4f0O9i252IH!|k$5i263_H!}E%6i272_!s?%7i282H!}c%8!}Z$2n201100001012!s/$00i291!sW%9i2:2H1!s2$:!sW'1!sW4!sR';2l'!s2$;i2<1l!s1$<i2=1y!s1$=i2>1x!s1$>fAf@f<O!v[/sfAf@!vF$JCfB!sG$?f>f0O6!#68$g00KgS2<f@Q1mf?!#x-'B!#60&B!#|+%LeS2=Q1A!#6W+CO2S2>O1S2?!s>$!su&MCS2@!s1&cS2Af0!xh'!wC%O!#{$$2S2BO2S2CO2Q!sV'N@S2Dg00N^S2EQ1mfAO1Q1dO!#>;$OWS2Fg00PRS2G!sW%QLS2HfB!sQ&!sp'Q2DQ2Ef1g00RKS2I!tN%f!|e$g!#?2$Q2FQ1q!{G%g00RhS2J!#{~&f0O4g00SHS2KQ1;O1S2LO3O1S2Mn0!wc&20001S2NQ!t`$ShS2Oi2?4basei2@3lenn0112>00032112?12@0000!sg3P!u$'!vE4hO2S2QO2S2RO2Q1qQ2LO1S2S!vK+TcS2Tg00U@S2U!uS$2O!uv/!v^+cQ1df0!un-o!sJ$<!vV+g00V6S2V!#<$2D!|,%W!}P$3!tG+W1S2Xf0O1Q1q!s,$2F!uM00S2YQ2FQ2O!uz,10124!sB%Z!uz1!s4J10!t=$DO1O3i2A1z!{X$AQ!zR&!yk%!zE+!vt+Q2Wf0O2S2[Q!w2-Q2WQ!vu$!vm'Q2TQ2UQ2W!vdA!sG$!ve'!u?AS2\!uBH!u=1h!u88!|B/]!u>-[!u6$!t6Og00WoQ2?!sx,g00XQS2^!tD$A!sA/3!tK$!sQ-O2Q2]Q2@Q!sT+!y@+EO2S2_O1S2`!sf-!u?-f1!vs3D!~9&S2aO1S2b!vq$G!sI$Hf!sH'O2Q!|r$!yb0!|^=!vS,!th+GO2S2cO1S2d!|b&e!xd4d!xd8D!xd,d!|K6!sJ+!|F+!sM$!vV$!{e=!{b_GO1O3f1!wB3F!ti$!w<+S2fg00Y4S2g!wr$bg00YPS2hQ2=Q2@g00Z0S2i!ud$F!sH$D!}{%hO3i2B1b!y@$BS2jg00ZPS2k!sK$!vY$lQ2ag00ZjS2m!x2,g00\HS2nQ1EQ1\!#g4&Q2cO2S2oQ1\Q2cQ1bO2S2pO!#J>'!}h&2!xq$qQ1VQ2dQ!$59%!s%+8!#Pf'2rO1S2sO2S2tO2S2ug00\oS2vQ2oQ2pQ2qQ2tg00]XS2wQ1k!vA$\!vD$Vg00^=S2x!ti+!tK+k!#3C,O2S2yQ2cQ2d!s?&!tj%zO<Q!sy4Q2x!sQ'zQ1bQ2s!sZ'!tq${O<O6fAO4S2|Q!tz$^_S2}!#Jj&fQ1=fG!#Cg$~O1S3!#N~%Q1IQ2~!tY$31Q!sV&;fIO2S32O1S33!sN,!s7%4O2S35Q2Kg00_DS36O1Q10Q36O1g00`0S37Q1!#81$`NS38!s3+lS39g00aPS3:!s;'b;S3;g00bZS3<Q3<g00c:S3=g00cZS3>Q1Ag00dES3!#>/$hO2S3@g00dhS3AQ!s<&dO2S3BO4g00eOS3CO7g00eoQ!t6&Q3=O2S3Dg00fQf0f2Q!yx&i!#Mq$!za$gCf0f2O2Q2iO3dg00go!t@%f1O3O4S3Ei2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$E!vV'dO2f0i2F7__arith!sD$Fi2G5cstr0!s5$Gi2H4cstr!s4$Hi2I3Hn!sA%I!#7O$fD!t\$VQ1Wf0!s{$Q1Z!#Nn%AQ!xa$Q30Q31Q33Q35!sS$!s%%{Q36g00hNS3Fg00i:S3G!vu%icS3H!s1%jL!s-&mQ17!x|%Ig00kKS3J!sl$`O2S3KO3Q!sc$Q!s<&!#q<%2!s6'^O2S3LO3S3MO3g00l4S3NO2Q2K!y6$O3!y@-l`S3O!tD%m>S3PQ1Af2O2S3Qf1Q!s5%3O2O4S3RQ!y\,m\S3S!xG,;Q!yM$Q3=Q39!s=9!yZ&n@S3T!ts$!$@>%2S3Ug00ncS3V!y_'!}M+3WO4Q!y_&oJS3XQ3<O1Q!tIYolS3Y!vT$!tO%5O2S3Zg010OS3[!s?$BQ3UO3O3Q3!sL+4!tZ+\!tZ&Q!tU+!t>>Q!t9&ZQ3B!sv&!sf'O8O8Q3DQ3E!{%%!zu%!zl%i2J4__x!#JA$Ji2K4__x!yu%Ki2L4__x!#=g$L!yq-F!wz$!#<m-!z^$!#D/&3O2S3]O2f!#`,+2!{v%3O2!#O3-pB112J!s+$K!s+$Lf0!#9d+KO2S3^O1S3_Q1ZfHf4fDO5!|U%!|L%!|D%!|=&!#FQ%!#=c%g0112S3`fD!|35g012GS3aQ1PQ1iO2S3bQ1M!}k$PO2S3c!}y'iO2!s?'jO2S3d!u,%S3e!s/'f!sQ'!s_$gg012oS3hg013KS3i!t0%f!#AK$000i2M2Ha!vn$MS3jQ3gQ3h!si'j!v;-!sF$kf1Q2kg013og014U!t7'O2Q3ceS3lO1S3mQ3eQ!~Q-Q3F!}b'H!s+$I!}['aO2S3nO3Q3MO3Q!}V9Q!}Q$Q!}B%!#7v$O4S3o!}@'!{pWQ3\Q3VQ!|i+Q!|d^Q3@!{A$Z!sr&S3p!sua!|C+!}F+\O3O3S3qQ!#9^+!#>i1!s%~!s%&2rO1!s$mS3rO2!wC2g0156S3s!v:9p!vTBZg015ZS3tg016AS3u!s<$!vK%!{p$vQ19O3S3w!wn+xO7S3yO8O8S3z!#4><!#46$!#4-$Q!#3u-1!#3u1hf1O2S3{!#3g'3]O2Q3r!#C}+hf3!}v$f3!|j$!#4%0S3|!#424!#4+-NO2O1fKf7fBfG!#3}&i2N6__sat3!s6$Ni2O!s6%2!s6$O!s<%!#4K6!ta'D!ta%D!ta&eO2O6O4O6O4!#GJ&hQ2bO3g016dS3}!s9'@!#LQ/0!#L1/GQ1mfF!#L1T1qfI!#No'BQ10Q1;Q1BfGfFQ1Cf0!w2%!#^[,1fIO5!#HJ1!vL%2O2S3~O2Q1\Q3~Q!#qQ/I!#LJ%!vy+3!#cA%!#qA&!#dk/LO5!ua'<fLQ1mfKO1Q1_!#[i$!#OT+AQ1e!#Og4!v1'NQ1mfM!v1FQ1qf7!#U@$P2E1!xv$Pi2Q5Hcopy!s5$Qi2R3HF'!s3$R!#7C$i2S2Hn!s2$Si2T2HF!s2$T!s+$9fHQ1BfFfEQ1CQ2L!vf3Q2LfHO5S40!vj7Q2LO2S41O2S4!vn$41!#LA$43O2S44!vt&H!vt,41O1S45!vp8Q2LfK!vq/KQ1mfJO1Q41O3Q2S!vm+45!#T>-n!#Ob,!#L6,!wC,h!#On,46Q2w!}d/O1Q1Af!#b6$>!s9-Q1Ag017@!~2'f0O3S47O!#?e$=!sV%S48!tE,!sl-hO1g017^S49!#M9&A!tq'I!sP0!s1-k!#N8&I!{6$2!t1':Q1^Q1h!sD'hO2O<!#Nk'!#Ns'yO<f0O4Q46Q2nQ44!#P`145O2S4;Q1VQ45!#NN$4<O2S4=Q2vQ42Q43Q4;Q4!#O<9!#P23yQ41!sp$!sQ$!t+%>!#Oz:!sQ%4>!#Oz&!#Oo$5O4Q4=Q!#Og1PO2O2S4?O1!#?S&IQ4?!|,%}!yV$!s>&45O2p-0!#>W&!#>U+!#>J$!#>E`@!#>E7g018CS4@!s`7f2O6!#F:>U4__p!yS%Up-0Q46f1!#7},U!#pX%!~w-RQ1mfQ!~wFS4A!|+$f4O!#8'$!#EJ5i2V2E!#Nm$V!tS$P!s+$Q!s+$R!#Cm$!s+$S!s+$T!s+$9!}R$1!#g%$Q1<Q1BfKfJQ1C!#ok%!{|&B!#3=3!sE%2f!}%$CfM!#728!sM&3f2O3S4DO2S4E!#7?$4E!#7?0M!#7?1!s`&4f3O3S4F!#7L;!sN&5f4O3S4GfP!#3f-PQ1mfO!t[26f5O3S4H!#lX%Q4H!#3Q-!tM17f6O3S4I!#\Z0!t/&4A!#jj'f8f7O3!#:^$1!wA$1!wA$!#7K+!#7E$!#7?-!s+$<f0!wC-!#;;&OfN!wI+Q!#kh'3f2O4S4Jf0!t9%!wV5!sR,4f3O4S4Kf1O3fQ!wc?!sZ,5f4O4S4Lf2O3O2S4M!wp&M!wp1Q!wp8!sm,!~V$S4N!#{k$!w}@!s[,7f6O4S4Of4O3fT!x2/TQ1mfS!u&;8f7O4S4P!xB%Q!xB+Q!xB<!sb,9f8O4S4Rf6!tw%!#=X<VQ1mfU!#=XH!t43:f9O4S4S!y7Uf0Q1BfNfM!xz62f1O4Q2LO3S4T!x{:4J!sG&U!{|%!xp<4K!sO&VO2S4W!xe&W!xe1P!xe94L!sb$!xWC4N!sM$fS!xI/SQ1mfR!t[3O!t[&X!x;+X!x;=4P!tM+!x,/!v&/FQ1<f2!v_3<f;O4S4Y!t;&Z!t/&?f2fZ!xo5ZQ1mfY!xoY>f=O4S4[!tw%1O3S4\!$#+/!v0%<Q2L!uK'R!td&]!td'Q2KQ1>O1S4^fW!s;&!sW-!t:+;f:O4S4_!sf&`O3Q3}!sQ'!#3g%p-0f0Q3hg018gS4an10112<!#HX$2!#Hb$0i2W1epB012Wg019DS4bQ4Zf0O6Q4ag019`S4c!tj&4^!vQ$!uL$12:f0!#:C%:i2X2!#~x%X!#~/$!s2$:!s8%!wi'!$0t$!$/c$wQ1yQ1z!uV&!uS$!$,n$!u_3FfEO4S4d!vs%!vD'1}fd!x'5dQ1mfc!x'YHfG!|v&O1S4e!$4E,!$+4/~Q!$-0$23Q24Q25!u70:f8!u75JfI!t#'!xR+6fh!u45hQ1mfg!u4YLfK!u4+!u1:28Q29Q2:!u$0=f;!u$5MfL!u$31{Q1>!sT%fk!zU+!sj%?f=!sj5OfN!sj+g01:?S4f!sY$<!#;F,<f0f?f0i2Y1p!z[212Y12<!zV%!t6&@!$-`$!t61PfO!t6&!$'y'<f>!s7$Q!t@&;!t@-;f0fBf1!t;EAf?!t;5QfPO4S4g!t>%1!t>&;fAQ4g!v3&;fB!sV,RfQO4!$<=$!sA$C!sA,SfRO4O3Q2=!t00TfSO4!tx$!u?$C!~=&h!wM0EfCO3fsO3S4i!s?$!$1{,2O!$1{3!#B1&3!$42/GO2O1S4j!$6l/x!sF,H!sF%k!#884[!|:$5!z}3wQ1mfv!z}Y[fZO4S4l!{$+i2Z3HF2pB112Zi2[2Hb!s2$[i2\4Hle!#Rc$\i2]2Hl!s2$]!#4B$!{['012Y!vc&B!y5&Q4h!w5$!#5z'!vq-FfDO3ftO3S4m!vq2!tt,XfWO!$==+4jO2O3S4nQ1MQ4k!$7r$4o!vi'!$7r/!sj,ZfYO4!$8#0I!w0%p!w0&S4q!w304fH!w35xQ1mfw!w3Y\f[!#?8'r!#@7'Z!v~%!vv%!vp1012<Q4if0Q4mQ3}!vT,GfEO3!s5$!vP:YfX!vP/k!zD'4p!$={<Q4l!v>1JO!$;?+!#Ww2I!v95yQ1mfx!v9Y]f\!v9+s!v9A!v3%nQ4oQ4qQ40!v70KfIO3S4t!$F<0[Q4sf0O5!um$!uT&!#S1%1!$&_%1g!#Gd@_f^!#5E&2!uq5|Q1mf{O1O2S4u!utU`f_!#9;012Ri2^4Hmax!s4$^!s+$!#P_$!#BZ04rQ4t!uP7!v/&LfJO3!uZJ^f]!tU&!sc&MfKO3O5Q2Hf{Q1mfz!xK%GQ2kQ2G!$:U$FQ2GQ4uf0O3!v-$!s6$2Hf~Q1mf}O1O2!sA$!vO-f1Q2M!v@Rcfb!#>c,v!sw2!z/Vdfc!sw-w!w<&Qi2_2Er!s2$_f!#Tc'!uJ&p+01BQ1mp+01AO!#s|$:\S4x!#BX$!tc+1qQ4TO1!tD6ffe!xW-Q4f!sU$:!s+$oQ1:f0!#;v&:f0f4!#V6,:f1f0n200112Y00012012B12B!#<@7f3f3!v%$2000311!$2B%!#<W&qQ4U!tn8gff!tn+!#=m':f2ff!t|E6!t|21!t|M5f5!t|AV!t|8hfg!t|,!#>S&:f4!#Cj':f5fi!#Ho%:f6!s]$Bp+01!x9$G!#O[50fj!wg/!#UU=1fk!|;1[fY!|;$!#U]E2fl!t4'2S4y!#Ot%y!#Ot/p+01J!#U^A3fm!sn+!#U\I4fn!u,1^f\!u,%!#Tw?5fo!t8-!#Tu1!#9w66fpO!$S`5`!#<a$z!|<%!#=G?7fq!#=G2a!#://!xO$>fr!~k,!$;m+f@Q!$H+'?O!$H+8!t9,@f?O4S4{!#9w%|O1!#pI3!sY39fs!#7Y0!#bc&[!#=Y,!#W&$!#]5=!#q?$!zQ$Gp+01F!zQ66fi!zQJ7!z{+!xJ&ZfX!zQK8!{5+O2S4}!zQ&}!zQ4I!zQB9!{A-!zQJ:!{++!u,&]f[!zQF;!{0+!zQJ<fo!zQ7_!#Ht+!zN@=!{8%O2Q4z!zB1=fq!#3k'>!sT$!x@$Qp+01P!x@6@f0!x@0!vz'!#a,BA!#]$'!vz2!xMEBf2!xM-!#w`%4!#w`+!yk=Cf3!wd1ffdO3S50O5!xC?Df4!s]1gfe!xC+!wd7Ef5!wd7h!wd,!x|@Ff6!x|:!xC@Gf7!#3k2jO2O1S5!#3n/!#3b0H!#3b+G!#3b14e!#3@CHf8!#3@0!#3:&P!#3@,R!#3-,S!#3F,!#3:$<!yx&Pp+01O!yx6?f>!yx8!#b@34|!yaTAf@!ya,5!s`$\Q52!yaFBfA!y&1efcO3!y^ACfBO4S53!s]%!z4%!yX:DfC!yX7g!yXJEfD!yXN4d!yL1i!#:9-2=!sL$!tV$51O2S54!s7$!w{$Yp+01X!w{6H!~u2!vg=I!~g+!vg&lfj!#87JJ!~h/55!x,&5!#873[!#4;AK!~v+!#87KL!~r3ofm!~r'!#H/'^!#H/%]!vm$4xfMf5!x+FN!~^<!}u4O!}u,7O!#>YBOf7!w[+S56!~<256!#n+/_!#>-E;!xu&Xp+01W!xu6GQ54!xvJH!{R3k!wR&!w+0kfi!y3KI!sw3l!sw0O2S57!yH&7!yH4Z!yHBJ!t'3m!t'2!y]JK!sn3n!ul7nfl!yr4]!yr&\!yr'L!sq3o!tT'!z/DM!sa3p!uD4!$0/-!$ho-=fqO2O1S58!s;$!z_8f0!zWC!tN3rO2S59O1S5:!tT,1S5;!zr3;!$`j'!yq0!#q{%!va%!#q^%s!|O8S!|O$!tF'v!uB%<!t~BS!#5f&<!tl+S5=O1S5>!to3>!#jg0fV!tk%Q2!#u_$S5!#^6$?Q4^fpO3Q!s6/r!#ft'!s5$s!#Bw%?Q4^!#^n&!uC1T!uC0w!uC%@!uCBT!uC'@!uC-AO1S5B!uC3B!w4&<!tV1!w@-5A!zq&wf0!zq%!#Zj9x!%ip$O!#ZjF!$jQ1=fy!|37yf2!#<o1[Q2Lf3!#]x+!vH-X!vH0{!vH%C!tX$S5D!vK=X!vK'C!vK-EO1S5F!vK3F!#a//!#6G$!#^:%i2`5bufs!$sx$`!v`1!v@'vQ4^!va@w!sG%!vbIU!vb3x!vb7x!tB+!vc0Q4^O5!xb$>g01;VQ1=fzQ2KQ1=!#7}$>!ts$K!tT$!y8%f2fzg01<3!sR$O2O6!u>/!s8$!u'&!#3U$5C!#3F8Y!%qr$!wT9Y!uK3|O2S5GO1S5H!#3>/I!wc3IO!$m&,2@Q!$f%'!tM-!$q+%Q!sd=BQ2kQ1oQ5FO2!yl%5CO2Q2m!s0$Q!$f'3!#6{$5EO2S5JO2S5KQ1\Q5J!$@s$5LO!$f621IQ5JO1S5MO2S5NQ1VQ5M!$<\$5OO2S5PQ2vQ5KQ5LQ5NQ5O!$<\K5J!sp$!sQ$!t+%Q!$<\:!sQ%5Q!$<\0>O4S5RQ5PQ2}Q!w:%S!u1$hQ5HO2S5T!$e1'!w}3Z!w}3}!#9e1S5UO1S5V!sv&1IQ5UO1O2S5WQ!$Wb%SO2S5XQ!$WW+SO!$WW'T!$L^&S5Y!s/'Z!$Vo%!$W?%S!$W?+!x8$MS5[!$W90T!$W915\Q3mQ5YQ1A!$>a4PQ1Af!to$]!$>fC!$Td,p!$OsB!wQ$VQ1hf0O2S5^Q3{!tc-J!$Ns+=p+01C!#4u$_f5!$=N/!$NS$!$N_;fAO4O6Q5Dg01<Q!}?$gQ!xH%5SQ5TQ5VQ5WQ5XQ5ZQ5[Q!v#/!v&7!$Y#aZ!$`N/S5`!vM+5`!$SBPVf0!wZ%aQ1Vf1f2O2S5b!v^/!s+$Kf0!uh$_f7O3!vUMO3O6!s0$^!tD$Z!s+$!$A/$!s8%Tftf1f:fYf7f[O:ftf0!sX&X!sF$!$-V%!$-hE!#72+f2f1O!$+]05f3O3!#@x,!#7p%!s=$f|!s<&<Q1|!sJ%!$1V$!sa%8!%5s$!$1_/4aQ3h!$1Z7!tk$WQ4bQ2L!$1P%Q!$1K'!tC%!sw$p+01@O!%:6$!$#=0:O!#R/&27!#El$EQ!%3~::O3O2!sN$Q1!%:Q%!v#09f8!#=o7a!#=o-p+01E!{{%c!#A<Aa!#=o&c!#9//d!#8I2d!#=l%:!s+$Xi2a2H!s8%a!$48'!xN%8f1f0!$A|$!s6$!$d&$8!xX/!s+$;!s+$!$+g$!$Om%f5f4f3f2!y2$6i2b2l0n3001312<12b0000102016112>12=!s=$;!tw%!yO'FQ1<f1!#G&-1!#h-9R!#AC/u!vO%e!vOBR!vO'e!vO0f!vO3f!#G#0!uc-<Q2LfoO2f0Q2k!#G:$O2!s1$?fpO2!vk'!%1#/58O2S5gO2g01=0S5hQ58!#<V:!u#2NQ5g!#9X,iO2S5jQ1\Q5i!#<n%k!#<n7iO1S5lO2S5mQ1VQ5l!#<n%nO2S5oQ2vQ5jQ5kQ5mQ5n!#<nLi!sp$!#<n$!t+$p!#<n;!sQ$5p!#<n04O4Q5oQ2}Q59O!$Qz&5:!$R5$!#D[4sfq!#DZ$S5qO!$Ri,5qO1!sZ,!vS4Q!#=A2t!#=A3r!su0!%Jg$!#8{/bQ3fQ3jQ3kQ3mQ3ef4Q3lO1!#<:9!#<0P!#9XYtQ!$f6%vQ13Q1RO1O3!$ki3y!$sC>!{$$J!x+$^Q1Mf1!$,b%!$cs&2O2Q1Mf2!$eV5!#=R'5Hf9fc!#9k&i2c!$e#$!$eG$c!#9{4i2d!sH%4!s6$d!sN%i2e5cstr1!s5$e!s+$!#:H02O6!t}$!$TQ$_!s+$!$TQ;fFf2f7f4f5f6f3fEf1O=!#3:5G!#\g+F!#\gCGfF!#3%,s!#3%2sO3!$D'$[!tu-]!tu-T!tu-!u%%9frf0f8!ts$7f4f2f3f1O>!sB$X!sr-]!sx-!ui=jf0fgf=fefdf;fafAf?!sr'f0O!vw%!s0-!s@$!$X8$!vk%;i2f2b!#O4$f!#=g$Q!$+k'}Q1mf|!#F=$tg01>I!#7'+!vK7bfa!vK-u!#=J%!sS%oQ1o!#=>,Q4a!$#R,0!$#R04bQ4v!#=?1!sl$4wO3!#:J1!uC&!u'&!tu$?C!tu,OQ!tV/O!tV2!#>q$!tVSO!tV>!ss&1!$-x,101f0fY!sT&_!s+$2!xE-!#BR&yf5fXfrfUO!#c%$!#Bv$!x{%\!s+$]fu!#Bh':i2g2E!#O3$gfD!s>,!s8$X!s8-Xi2h2E!t@%h!y'<hf1!zU$4f3f!}+'!#>&-!t\0!%KL<!sX-]!%KAA!sL%`i2i5iov!#VP%i!s+$!sG%1!#?30!#?,Z4`!#?,,Y!y1,!$8D&YQ1mfXO!$;7W=f<!{X+!#>l=4]fV!#>l,!sk%4S!#:#%!#>w%W!#>w+!s]$!$buL<Q1BfRfQ!#i=+4NQ4B!#i0;4OQ4C!$\,&!$X;<PQ4D!#;o$v!#h<%v!$X80T!$X89RQ4F!#gpD4SQ4GO3fW!#G4+<fWQ1mfV!tX3_Q4HO3S5w!$X8&5w!#ml'!$X84YQ4I!#fy4!$p&-!&#9$JQ1;f7O2S5xO1S5yO1S5zO1S5{!#nw1AQ1W!s%$IQ!sQ%|!sG+2!s063S5}!$piG48Q5{!$oj0!%8@%!sz'!s>%S5~Q5~Q5|O1S60O1S61O1Q!$p_M4:Q5zQ6!sZ+!s]+]!s]&5~g01@=S62Q5yQ60!sO>Q62Q5xQ5|!#D1&|O2O<O<!$q@>5}!#Fh@4!$jE&9f8O3!z2$6!s'$4Q1\Q63!#Fd$65!#Fd663O1S66O2S67Q1VQ66!#Fd$68O2S69Q2vQ64Q65Q67Q68!#FdK63!sp$!sQ$!t+%:!#Fd:!sQ%6:!$r2469!$r22\O2O2S6;!#EP-6;!#FG64{!v2&;f:!v2'<!s]0<!s]0f;O2S6=!sH0=!yZ$-0Q!#X<6!%2R$!s+%!$s/$f1Q5]O4!%2d-!$sBc!%;$-!&V:'2S6>!%2vgY!s+,6>Q3WO3!s'&!%4$6!$t\93O6S6?!#GXD!s+$U!vl&5^!~x/!%-f,!~o8f3!#Gl4!s+$!$uB5_Q1mf^!#:,O5!$Y`%f>f=!yA$1O3!#5l'!%bc$f1f5O!#HK$!#[j$!#H<5!s+$!$uiM!s+$!%O5$Y!#>&%!#Yt%1020121!$[^,!sM%!s2%B!#>}'!$E/$1!sR%B12B!ssDfDf!%bE$6f5f1O7!%SU+EO!%`Y&!#]D1Pf0O1g01@aS6@Q2fO1Q!%Qq%eQ2h!#57&EQ!%1@%!%$o$2Q2hO3Q6!%%'&2f1O3O1S6A!x2%Q6@Q47O1!s\,2f1!s\&!#f7%6BQ6A!sF,3!%K6$!sF+g01A!%et%!$J1%!#@L$1!#]L/!#YM%!tt&6B!yL$=!s+$>!%4g-HO2S6CO1S6DQ1h!#6l46CO2S6!s9$6C!#6M%F!#6M36DO2S6GQ1VQ6D!#6E%!t$$IQ2vQ6EQ6FQ6GQ6H!#6ELC!sp$!#6E$!t+$J!#6E;!sQ$6J!#6E0BO4Q6I!#6E2H!#6E$K!#5D/K!#5f0JO2S6L!sH0LO1S6M!#5i;!#ToEs!#4SUW!%@K06NQ6?O7S6O!%&',A[!#UeXVQ3@!%Ig&6!#4pO!xh0f0O2S6Pf1O2S6Q!{Z&1Q1hO3Q4a!#4k>!#up';fLO2S6RO1S6S!yR$Q6Sf3!#hg/!#hU1!}[%!%;K/e!#Nk$!%;F:!%_?034O2S6T!%_B5FO!%_B&!sJ%UO2S6VO1S6WQ!%_K-!%<3&!%_K+34O2!#D_$!%_Kf!%<\2!#4#%!u4$!{u%X!#426T!#42-!#lg&Q5a!sF,!#3t4YQ5b!sF,!#3t5B?!#3tRY!#3t1!w9$!#3b43!}B$ZQ1\Q3!$?#$S6[!#3b3!wO%\Q1V!sk$sO2S6]O2S6^Q2vQ6ZQ6[Q6\Q6]!#3bK32!sp$!sQ$!t+%_!#3b:!sQ%6_!#3b0CO4S6`Q6^!#3e2I!#3e$aO1S6b!#3F,a!#@J$cQ2}Q3^O1S6d!sD&3_O2S6e!#3_r6?!#szG?Q!%aP%!#3j'fO7S6g!#A1'6f!~zRf1Q1Vf0!wn&hO2S6iQ1Vf1!s8$!~i<!#He+!~q%MO2O1S6jO2Q6j!~k?!y,'UO2e!~w76X!~wA!~`4G!~`+6MO2S6k!tX%l!~]0H!sP'!~]+6!u$&m!~`]Q1qfJ!~R46WQ!%jA&Q2iQ2jQ2lQ6VQ!%i_$FO1Q6UQ!zK%6bQ6cQ6dQ!yf+!%`e%1B_Q3L!%UB,LQ!%`4$NO!~L$!%U-3!z6E!#9{+!#IAG!%S6'Z!#hD'!yoP6Q!|\'cQ1d!#9e$n!yf=6j!#9?%!yRA!%db$!#H]$V!#SH$6!$vw&!tM$A!vx5!#5:%!#M/6R!#Lc`!%VB$U!}A+o!}<,o!#~EH!s+$!%_a-!uK'n!%_E/!%_`&2O2!%_L1!%_F5ZQ6jfJfF!#I{/!%_29!%Pd$3`fF!vV6!#o{3!zb'!%\y2g01CK!s-%D4!sE$dO2Q!%\zDo!#Bc}!%e3'!#Or94O6!#QI-z!wvNU!u~-!#B9/1!w{&!%Vz6!#A~7P!#41$p!{b&pfMf6fDfI!#LD%!x%%Oi2j!#pa$!#fD$j!s<%!xE7!#r7&F!#r7$F!%W+>6W!#6f@!#6;,IQ1mfH!#Ar/_!#ArRQ1qfK!#6&-=Q1kQ6LQ1k!tH&!t=4!$tQ$!t/=!sy+i2k1n!s~$k!s~$o!#7?%!s0$!t&,f0!stH!so$2!$;z:f!sO'!&-&3!uX4k!tX,O2Q2XfJO1g01D]fJfIfEO3O6!#:9/6LO3f7O6Q6mg01F;Q6L!#OE5LO2S6qQ1\!v[$bO2S6r!#OE4MO2S6sQ1VQ6!$<:%6tO2S6uQ2vQ6qQ6rQ6sQ6t!#OELL!sp$!#OE$!t+$v!#OE;!sQ$6v!#Ba0DO4Q6u!#B^2J!#B^$w!#N{/!%'5%}Q6R!s>+6SO2!#4@;!#BdT!#Ah,3x!#:wPi!#|9%jO2S6x!#AWKQ!~J%yO2Q6yf6!#;'/O!~7AO2O6Q6l!#X<+Q6T!s3-2AQ6DQ1hO2!#rh-l2N!%S@$lf0O1i2m1rn10212B12m01021112W1112k!sY$B!s+$mQ2RQ5h!#VX72>O2S6zQ1\Q2>!z9&{!z942?O2S6|!xz$?!z9&}O2S6~!z9$zQ6{Q6|Q6}!z9L2>!sp$!sQ$!t+$70!&&#;!sQ$70!z91=O4S71Q6~!z<3C!z<$72O1S7!&%G,72O1O2S74Q2}Q2_O1S7!$Kh$hQ2`O2S76!zH5!%YID!#:jV!#Bj$!#UN&!sSEtQ!%kY'O7!{;;!#8v'!yJ$Q3dO2f0!zLR2C!y<$!wk&!v{%73Q74Q75Q!v>~!v>8W!v>IW!v>U!#f_+M!~0,jO2!vPV!$80-!{+%7O2S78Q5h!zr$!vaF!#P~oNQ6f!$2h1!$HvEEQ6PQ6h!~T%3{Q6x!#Ec0f0Q6Mf6!$Hj/!v<H!#<P+g01GYS79Q19Q77Q2B!&Cw&!#OY+@O!#g$&Q2!%p7,A!sB&O!&=BW!t@,QO3!#\o278O!&=06@!#Q2'78!$2{,!#@X&!t_'Q2VQ77!#\[l!s4-!&=$%CO1O3e!#@|&p!tH,77O3!sG,!w8$Q!s+$!#l[$!$+,$7!$'mBi2n3Ha!s3%n!sS?!#kR'!$-j$!#mb5i2o1!$DU$oi2p2mp!s2$!s+%!#Aq$4o").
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#$Olp%1p%2p%3p'2g01HFg01IMS10g01JCp,4segsg01KVS11f1O3g01LhS12f1O1g007_S13g003;S14g0010S15g001SS16g0021S17Q!s%1g002VS18O1O1O1S19!s/%O1S1:O1S1;O1S1<g01N8S1=f2!t7$oJQ!s?%>O3S1?g01NoS1@f3O1Q1<g00ZPS1AQ1<f0O2Q13Q1<Q1@f4O1f0O3Q14Q1;!s=,6!s=%g01Oc!u[&f8f7Q11O4i204HtidpB1120f1!s_07O1g01Q9S1BQ1;f0O2S1C!so$Q[f9f8Q11g008VQ1:g00;5!uq5;SQ!uq'!un,DO2S1Eg01S8S1Ff1g00SHS1Gg000PS1HQ1;g0000S1IQ15Q16Q!vT+2O1S1JQ1GQ!sM$Q1;!s9%KQ1KQ1Gg01T6S1LO1!sI+g00BY!sK%MO6S1Nf8!sO&nS1OO1f7g01UdS1Pg01V\S1Q!uk$WZS1Rg01X3S1Sg01XnS1T!v[':Q1EO3S1Uf9f0O3S1Vg01YdS1WQ!s:'O2g01[1S1Xp-0Q!sq$[kS1YQ1SQ!so,;!so&Zf:f1O3S1[Q1WQ!s5'f0!wQ$PQ1QO1f1g01\\S1\Q1QQ1Ff3Q1JQ!uo'Q!uj%!uX$]f:!s8$OO1O4O3S1^Q1^g01]TS1_!t\$^O2O9i215lemmapB0121g01^@S1`!u8&Q1Ag003]Q!wt%aO4g01_]!sD%2f0f1O5O2i221o!sf$2g01a>S1bQ10Q1I!tL$g00LeS1c!yd$!yX$4O2!s3$Rg007DS1d!uW$!sT%f1!u++3S1eg01bNS1f!xT%Q!sQ&bf4g01bhS1gf0!sP%h!{U%p-!z|$!sM%;f!{X$S1i!s5$0f4f!|X$jO2!sI$dg00:<S1kg00B;S1lg00=1S1mQ1:!{M%nO2Q1kQ1ng01d8S1oO2O2S1p!sv&3g01eAS1qf0f=O2S1rO3O2i231xi242t0n10112300021012400O2i251t!vL$5O2!tX&!uJ$3g01f8S1sQ1Ff5!xF;tO1O3!s['0f2f<O3S1uQ1eO2S1vO2O2!wQ%Q1cQ1bQ1Ff4!sr;w!sG$R!st$eQ!w+6Q1Ff0!sd;x!tV,;f0f6O3!v5'f=O3S1y!tZ+5O2S1zO2S1{!ue-!#4S$!u$$i261r!sQ$6g00IhS1|Q!y,10!y,/}!tz63Q!t_35O3Q1uO2S1~!tV,O2S20!s\0tO3S21!tW$pB100!sD-2Q1w!w3/1f;O3Q1}O2S2!sp$3Q1{!s[&!s|&eQ1z!v_26!v_:24!t&&y!u_/2!u_-!u#%!~_&!sF&3!sF,!xP$!s=%!s;'!s6,!v?48!v?4:!wx+7fAO3S26!wx,S27!zZ/8Q1Ff:!u?;8O3S29Q1dQ26!zG$!vi'i273evs!sy$7!tb67!tb49!tb+6f@O3S2:!y\/!si&27!t:$!t@+3!u}5!vb,;!vb'!tF-:!tF4<!tF+9fCO3!}P1;Q1N!sU/1f=!sU+:fDO3!sS/<Q1Ff>!vI;<!yf/;fEO3Q!tp,!sf$=Q1]!xJ&bQ!}Y&!tG'5!wn%=!sf&>fHO3S2>!tM/1Q1FfB!tM;?!tM/?fI!tM&S2@!wy,83rsp!w8$8!tH,4f@!ui+=fG!ui'2=Q2>!tK+Q24Q!t1$2@!uG+;f7fC!uF&;fD!#?@&0fBfL!t[,bQ1NQ1FfF!u/;A!u//CfM!vV+!u+%!y7%!sE&AfK!t?&0fLQ1!~/,Q2AQ!sp10!sp-i293mo'!sq$9Q1|!tg'FfE!td;BQ2B!su/LfLO3S2C!sx$Q1A!tB$BO2Q1|Q!s<$!s:$0fL!sD&!zt1O2S2DO4O4fBf0O6i2:1H!t\$:f8f0O6!s2&1f0O2n200100001012!s/$!u{&:f>!sR51!sR:!vU%!sx+1!sL,!#:T$!sl&4!tL61!sx9Q2!v,$21Q1v!s/$5!~U65!}547O3Q1j!~I/!{x-5Q1Ff7!wJ9!|8,Ff8!wm;E!|S&2:!sx$!#6H%5!#3+-F!|R,!sE&6!sE/G!u<62!u<4;!|1+8fBO3S2HO2S2I!uK/!zm-!|l+0f5f?!sa&!tK&4!tK/J!|z&:Q2F!s/$!t\6Q1Ff;!uv;K!tx%!tX1f0Q2H!|4&C!|4$!tM,9!#9[-!v40:!s@/!tS7?!tS;L!tS$S2M!vP/?O3S2N!u|&2fF!#6x$!vM89!tU/8!tU/!#;L=dQ!#>k1!tM%!tA+F!tA7!#:K$|!}e$!uY42<!xe4>!xe+EfE!su/S2OO2Q2Dg01gIS2PQ1;Q2Of=!#3c/=!vO;QQ2Q!t7/=f=O3S2R!t:&DfDO3S2S!#3o+Q!#3o%RQ2S!s:$;f=!sD&0fDO2O4!s$%f9!~--9!#3`M6!#3`LO4Q1sQ1wO1S2Tg01gcS2U!#E`&O3O6!#EN&!#CR9!#IO%Q!#CB0!sI,2Q2TO3Q!#Be$VO2eQ1@f;O1f!t%%g01i=S2WQ11f;f2!t|$5Q!sO$!xN%!yi%!}>%f5f6O<!s2$!u4%4f0O1!t7$<Q1@f5O1Q1>O3Q!x0%!tx,<g01jNS2Xf8O1Q1C!wt&Q!#Ll,!#OP1f3O3f:Q1\Q1Q!te&4S2YO3Q!tz&Q1sf3O1f2f1O5S2Z!{g'1!u&$1129i2;3eff!s3$!tX%!#N+-!sn&:!uj'S2[!w#$b!#?-,bQ1sf0O1f4O3S2\!tq1=f5O3f<!tq$bf0f3f2O4S2]O3!wO&;!}L,!tc,!s+$8Q1dg01@aS2^!s{18f0O3f7g01kTS2_Q1QO1O3O1!u23[!tq$?Q12f2!#;V$`!t:;S2aO2!s$%i2<2x8!tk$<Q1E!|l'<Q2Xf7O1!#Q+$Q1EO2!wg;Uf9Q!wL-:!wL0!tP:!wB<9!wB,b!wB0!w13<Q1EO3f;Q!v|LQ!vw37!si%6Q!vs>bQ!vd=!v_%f5!#V^&!}L$!x$0!#WB$2cf7f0O3S2dQ1WQ!s5'O2Q!#X%&Q!#W|29!s`&ef8f!~$$WQ!s2'f0!~S1!#SV$!#X0%2!|+%Q1xQ1qf0f9O!#M%+4!vF+5O2S2fQ2fQ!#Wt$2fO2O!~-%1Q1`!tp&Q!#WY%lL!s7&f1O4O!#S#'!uj,2d!t`>1!t`28!t`;!x&$!t$$|!y{6Zf:!y{$S2gQ!~77!yl<[!y\@=!w-&hf<!y_JS2i!yb,2cf7!yT,S2jO1S2kQ2aO2S2lO2!u?22g!vU,d!sf$hf<!#Tx$!x@L>!v^/S2m!va/!u&%S2n!wVJr!sp/o!sp/!vD1>!|7%=f!u[$p!#Tc&p!t5>3!u,2?!xe;!ss%f5f0O1f1n21!#GB+0!#;Z,!z/,2n!y>%f0!#8X%4!#6e$f1O2!t_=!sR&5f4f3O4Q!ud3!s]B6f5f4O4Q!w5/!#4_%>Q1sf6O1!sH$5!#S1+!sl68f7f6O4!v82@O2S2q!v;1!sh$dQ1kQ1lQ!#_9$1O2S2rO2Q1kQ2rQ!#_4%2s!t559f8f7!t5,NQ1qf1fA!wG1!u4&BQ1sf:O1f9f8!u4%!tD13O2S2t!tD&t!tD+u!tD5<f;f:!tD,wQ1qf4fD!tD1g01moQ1Qf=Q1tf<Q1qf5fEO2S2vf;!sO'f0O!#IT'!sP%!#CO+0f<Q2v!#Ie0!s_+O!#Vx/Qf>Q!#[l'!#T%$Q1qf6fF!#:i$!sg,<!sg/!v7&GQ1sf?O1f>f=!v7%!sy$@Q2E!#G\%QQ1Ff9!#EV:w!sG$!tH'AQ1qf:fJO2O3S2x!tK/@!tK,S2y!tN+KQ1sf1O1fBfA!#<4+0!#5:&!s|$@Q1qf9fI!uF3?!uF01dQ2xQ2y!t#-Q2K!t$'!uP&0fCQ1qf<fL!ss%cQ10Q1qf=fMO2!#LN1D!t,,!sz&O!sz$LO1S2zf1fE!u#0!#KA/C!sb-!#KA=!s}'2zQ1qf?fOO2S2{f0O5!sy$7Q!#j0%>!s+$d!#K38!#g2$@!#RY91!#GM,!#is0!#ig%Q1qfAfQO2fQ!}I+p!sA,@fPO2!}x%PO2O3O2!#h~6!#:{-!#4t$!#M0:z!t^-!t8-2{!t2%!ux$|O!#M6/}O2Q2D!#H#%2}f>!#T|%2<!#F--f0Q1gf?!t$+!~?1?O2S2~!~?&~!~?&!tJ,2{!tA-6!#N9+2<Q!#_t'!sw1>O2S30!sw%30!#38&31!vX,>fNO2S32Q32O3S33O2S34!#NE&<O!vB$31Q33f:!#N=$Q32!#N>$!vM-<Q1gf>!uK$34O2e!z@$<O1S35Q2U!#ay&O3O6!s_%@fNO1fHO6!yr&NQ35Q3!#4K+5efD!#N_,D!#O?MA!#O?;0!sR,i2=3HsppB212=!sS$=i2>2H!#o3$>!#[`10!#\ZG0!#\Z-!s~%2!sR'!t2%!#Nh-;!z:$iQ2l!#AY3g016dS36!#Nq%;O1!|f'!#\o9!#s@&37!|K:f5f>!|D3f4Q!#rB$S38!|:Gf0Q1>f5O6S39!sn$!#pt1h!t'03!|6%<O2S3:O!#W=1S3;!uE637Q38!sM,S3<!#OT<6O3!#AJ0?!#AJ$>!#OR'5f4!#@h,;!#[j$J!#m}P9!~c8f8!uR%A!#3n$!~_+3=!#@I%!u$8:O3S3>!u'1C!#Fm$3?fB!u-+9f2!u-1!#7b,!#n568!tr97Q2q!w=1S3@!se&3=!tu0!td%!tS1!#DK5;!#n83;!tI9:!v=%C!v='S3A!sZ,<Q1gf1!zl%B!xs$!#Ai$0f;Q1qf1fD!s]%S3C!vj=>!xl3G!xl%F!u7+=!u7=!tU$>Q1gf3!tU%D!#eL&gf4O1!t>'!#6E0!v^$E!#6E%E!#6E'F!u2&?!#Aq$HO2O3S3G!xv?2!u23K!u2%J!u2+A!u2/S3H!xy88!ts64O2S3I!ts&I!#93/f>Q1qf4fG!v|'J!xh$FQ3G!ty<Q1gf7!#7y$H!va1!tE17O2S3K!tE&K!v:+L!tH&BQ1qf8fK!v:%M!#@[+9fLO2S3N!s5$!tR>;!yx%!vR/O!|G&OfN!vU+1!xa9!s-$9Q2P!t/=:!t/5N!t/&PfM!t/'Q1qf:fMO2S3Q!t97Q2w!#d:,sQ2w!t+%9!t+5M!xa%L!t%%Q2wQ3N!sy/!#<l%!sc&2!#Q\13PfM!#Q\L2|!t{6!{5$R!#PG%1!#V'KNO!#RK-3SO!#QY13OfNf1O3!#RW%3TQ3!#Yy1P!up%Of2!sL'fF!{}$0!#PyE3T!#Py/bQ28Q!wR/S3U!#c]0!#O[3bQ2KQ1qf;!uA1Q!uA/f:Q!$'8%!{J-:O2S3V!{J&V!|i/!tj'U!vJ&!tb4WO3f!#i/$!sQ'W!#i5%2!#>_$O4O4fC!#@D+!s+$>!#@v1!#?i3f?!#AJ;!#@=U!sl$5!#uq;!#Ap/?2Hn!u0$?!sR$!s+%!#hS/Q1|Q2kQ2aQ2j!z{0V!zrI!z'$;!z'1XO!#YP43Y!z{N:!sv1Z!z{1[!{s'[!sy>!#Y<,3:!|e9!{;&2!#Y6K3Y!{;+!#]P%!#Y0A!sL&Q!u83!sWE!va-g018gS3[!#Xo9!sY'!#Z6$Q!#==+!sF21!#Wz/!#^J/O3Q!t,$!#WC0!s_2!#W=%!#X[236!sW5P!s--p-0f0Q3[g012oi2@1m!#F?$200023012312@12700i2A1!#p4$Ag019D!tG't!#=G$B!tG/f0O6!s{%9`!u2$!}W'!sf$=i2B2_!$$R$B!#J>tQ2keQ1!#dZ239Q!#GQ'3<!#:Z&<Q1=!#@9$>O3Q12f4O1!#F^&!#Ck/!sU-8!sU-8!sU&1;Q!#By$3BQ3C!sU0<!sU-<!sU&3DQ!#>u/!sU-@!sU-@!sU'LQ!#>+'!#={%!sX-0!sX-0O1!#=>'!#oV'1=Q3N!sK,!s3$fIg01oCfLf9fJf1!#67X!s+%!#61h!sr2!x|6!#5}>!#z`$i2C5Hchar!sS$CO4O4!sE$0i2D1b!{?-1112D01f0O1!sQ$!t+%2i2E2Hh!sY$Ei2F5Hminv!s5$Fi2G4Hsvc!s4$Gi2H2m!$Er$Hi2I2m!$:&$Io").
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#+B=p%1p%2p%3p%4p%5p%6p%7p%8p'2g01HFg01IMS10g003]S11g0000S12Q12g0010S13g001SS14g0021S15Q!s%$g002VS16O1O1S17O1S18!s2%9O1S1:O1g01JCp,4segsg020dS1;f1f0O2f3O3g007DS1<g007_S1=g003;S1>Q13Q14Q!t5'Q18O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Dg01jNS1Ef4!t@$Q9S1FQ1Cg008VS1GQ1Bg00;5S1H!u'%;SS1IQ1?O1!t|%JO2S1KO2S1LO3Q1<g0226S1MQ1=Q11f2Q1HQ!u\$3!s805Q!uq'NO3O2Q1<!sE$Cg022PS1Of4g023`S1P!uD$I!sX/QO1S1R!sm'QO1!u0$9DS1SO3S1TO2Q!u/$f2O2!tb$!t%%Q1Of4Q1PQ!sb,5!t$$!s}&UO1O1Q!sj%V!sj'g009<S1Wg009\S1XQ1:f1O2S1YO1S1Z!t/+<g00?0S1[g00?JS1\g00?iS1]O1Q1YO2Q1[Q1YQ1\!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%G]!#K2$^O1S1_!#MZ$!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$ES1`O2O2!#an$<8S1aQ1WQ1XQ19g00@eS1bQ19f1O2O2O1g00A@S1c!#dV,Q1>Q19O1pB1000S1dg024CS1e!#fF$25AS1f!#gc%!#eS$<Q1ag00<TS1gg00=1S1hQ1B!#dD2I!#e$%S1i!#d:%jO2O2g00@HS1k!sJ$?O1S1lQ1Z!u:%H!#h<,!s%~!s%:A!vr,mO1!s$mS1nO2g01bNS1o!#l=$0PS1p!wC$CO2S1qO1S1rQ1r!#im$6US1s!#kv+7gS1tf5O1Q!w-+5Q!vk+5OS1uf0O1O4g006fS1vQ1qQ1:!s+'!#j-'089!tA%f!x5$G!sr$!yB&f0O2O1S1wO2O3S1x!xT%Q1g!tB%g00=[!sc,O2S1yQ1wO2S1zQ1nO2S1{Q!u&+Q1tf7O1Q1yf0O4O2O2i202bspB0120i213iov!s3$1f0f2O5O2i224iov!sI%2O!s$2g01LhS1|f4O1!uD$Dg01N8S1}f5!{;$oJS1~Q1CO1S20O3g01OcS21!t^&f7f6Q1;f5f4O2O4!{P%!s+%f0!sv%Q1Ef6O1Q!#n:%Q!#n5'5!#n535Q!#n$1Q1Of7Q!#mD,5!#mD37Q!#lw+!w:':f4O2S22O1S23!#lm+Q1[!#IV&Q2!{|$[Q22Q!~E+Q!~@-Q!~;%!w%$O1Q!~6/dQ1e!wK%!}s5!xE+!ti&!ya$Q1kQ1lQ!tY$2!xB$Q1oQ!zT'!xK18!zJ/8!sg&S24Q!zH'Q!zC6!yj%!y=2:!y=0!y7%!y0+5O5!s:&!y$4!wj06!wj46!wj78!wj/6!wj48!wj85O2S25O1S26!wj:5!wj&5!wj@5!wj;8!wj=24!w['6!w[F9!w[/9!xD+!wXS;!wX?6!wX;Q1|!u@%!|[%}!t\$20O3Q!}<,;f:Q1;f9f8!}<7!x;'8!x;48!x;7;!x;/9!x;4;!x;88O2S27O1S28!x;:7!x;&7!x;@8!x;;;!}#F;!}#28!xJF<!xJ/<!}#+9!xMU>!xM?9!xM=!vz-<!wA/:!wA4<!wA89O2S2:O1S2;!wA::!wA&:!wA@9!wA;<!|V>9!w2';!w2F=!w2/=!|V\?!w/?:!w/9Q1|!u>%!|T'=!|T5?f>Q1;f=f<!#:j9!wK$>!wj/<!wj4?!wj8<O2S2<O1S2=!wj:<!wj&<!wj@<!wj;?!|,F?!|,2=!wyF@!wy/@!|,+>!w|UB!w|?=!w|;!vx-@!vx8=O2S2?O1S2@!vx:?!vx&?!vx@=!vx;@!{d>>!vi'@!viFA!vi/A!{d\C!vf?>!vf7Q1|!u<%!{b'A!{b5CfBQ1;fAf@!{b?B!wI8?O2O1!wC9!sG%@O2S2A!wM&A!wM@@!wM;C!{GFC!{G11WQ2A!th$!waCD!wa/D!{L+B!wdUF!wd?A!wd9!vS9AO2S2C!vS&C!vS@A!vS;D!zz>B!vD-C!vDHE!vD/E!{#\G!vA?B!vA5Q1|!u?%!z}'E!z}5GfFQ1;fEfD!z}7!v|6CO2S2D!v|&D!v|@D!v|;G!zQFG!zQ4!tN%D!|B&!w:CH!w:/H!zX+E!w=UJ!w=?E!w=7!v'7E!v';H!z%>E!ut3E!utJI!ut/I!z0\K!uq?F!uq3Q1|!uD%!z-'I!z-5KfJQ1;fIfH!z-7!vT4G!vT;K!yYFK!yY:H!vcJL!vc/L!yY+F!vfUN!vf?I!vf5!u_-L!y5>F!uP3I!uPJM!uP/M!y5\O!uM?J!uM1Q1|!uB%!y3'M!y35OfNQ1;fMfL!#<:9!v0$N!xiFO!xi:L!v?JP!v?/P!xi+G!vBUR!vB?M!vB3!xI+G!u03M!u0JQ!u0/Q!xI\S!u,?N!u,/Q1|!vM%!xG'Q!xG5SfRQ1;fQfP!~T:!x%-R!x%:O!uwJT!uw/T!uw\V!uw?Q!uw1!tY;U!tY/U!tY\W!tY?R!tY,Q1|!ut%!wP'U!wP5WfVQ1;fUfT!wP7!u95W!u9/W!u9\Y!u9?TO5!{b&!sY/X!tH/X!tH-1!tHPZ!tH=1fUO5Q1|!t9%!vS'Y!vS5[fZQ1;fYfX!vS7!t<4!u''Z!u'-3!u'P]!u'=4fX!u'%[!u'/\!u'&g028ef^f7f[f?f2g00\HS2H!t2$!#CP2[O2S2IO2S2JQ1[Q2IQ1`O2S2K!#47+!#^4$Q1WQ2IO1S2LO2S2MQ1aQ2L!sD$mO1S2NO2S2OO2S2Pg00\oS2QQ2JQ2KQ2MQ2Og00]XS2Rg00BYS2SQ11!t[$W!#qj$^=S2T!ti,!tA%g00ZPS2U!sR$!#_b%2S2VQ2IQ2LQ!s?%!t]%WO<Q2RQ!s~1Q2T!sQ'WQ1`Q2N!sZ'!t{$XO<O6fGO4Q!u%$^_S2Y!#?^/\O2O2S2!x=$ag00B;S2!t%$2ZO1O2Q!sU&:f]O2S2\!sM$Q!sH&\O1O2g012GS2]Q1N!#t$&!s%/6!#qA,2^O1S2_O2g00:<S2`!so$!tv$a!s}&2_O2Q!s?$g00:XS2bQ1N!s<$S2cO2!zJ%S2d!s/%!tZ'!si$eg012oS2fg013KS2g!s`%f1O3pB0000i232Ha!yt$3Q2eQ2f!tC'!t$+pB1123f1Q2Ug013og014U!t1'O2Q2aeO1S2hQ2dQ11g00SHS2ig00_DS2jO1Q12Q2j!xD$m>S2kQ11f!x>$lg00`NS2mQ11!sE%\S2ng00aPS2o!s;'b;S2pg00bZS2qQ2qg00c:S2rg00`lS2sQ!sQ&Q2pQ!sG$Q!sB$cZS2t!t^%n@S2u!y6$6O2S2vg00dhS2wg00dES2x!y}'!#w9FI!s%H2^!#v{<!s$=S2yO2O4g00eOS2zO7S2{Q1~Q2qO1Q!u_9Q!uZ$Q2vg015ZS2|g016AS2}!s<$!uP%!xw$~Q14!te%3O4Q2zO7O8g00eo!s|,rO2S30g00fQf0f2!x]$0MCS3!}F$0S32O2Q1=Q!s6$gCf0f2O2Q32O3dg00go!tA$[f!t0$S33i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!zI$7!u/$af0Q2yO2S34Q2`f1!zR37f0!#JP2bO2O2O1fJO2i287__arith!t0$8i296__sat4!s6$9i2:!s6%3!s6$:!s<';5cstr0!s5$;i2<4cstr!s4$<i2=5Hcnt!sC%=O6Q1<!#7}'g02:GS35g02;YS36f!xs$f7f[O5!#8J;2`Q1w!uO$Q1aQ1zg00>8S37!u>$!#8J/S38!sr%!#7G%!sw'35Q36f_!t:$8f\!t:/38!s8&!#:k+`f_Q1;f^f]O2O4f0!sn3a!sn$:f^!sn2;f_O5g02<]!#:bHe!#:b<<f`f7O6Q1=Q2S!x+$qf<O2!#6Q%`O2O3g02=@fcfbf7fYO4!t/$=Q1>g02>TS39O1g02?LS3:g02@DS3;fcO1!#h'%bO2S3!sw$FQ39g02A8S3=Q3<!#_T&!{%%2B0S3>!s=$g00YPS3?!#r2->Q39O1Q3:Q3;fd!t'+cO2S3@!t''Q3=Q3@!s~/Q3>!s8$Q3?!#?'/ffeQ1;fdfc!w>'!t23f!t2+eO2S3A!t20A!t23!sP%fO2!t9&g01XnS3B!t>'iQ1K!vf$Bj!|%&gO2!zc$1UdS3Cg01V\S3DO1g01WZS3Eg01X3S3FQ!sk,l!sk$S3Gfkf!#?E$CgS3Hg02DlS3Ig02EeS3JQ3GQ1]O2S3KO1Q!s6&!$IG%2S3L!s9'^O2S3MQ!su&6O2g01[1S3Np-0Q!tO$[kS3OQ!tR0m!tR&Pflf1O3Q3HQ3I!sx$P!tC$!t@&P!t@/Q!s9'!t@$RQ!sc&6f0Q3H!vY&kO2S3SQ1OfmQ1jO2S3T!#ew0qfF!#K:$S3U!sh+S3VQ3Vg01]TS3W!u-$VO2O9i2>5lemm!#<8$>g02FZ!u_&!#?a%1J!#8&%LeS3X!#g?%lQ1TO2S3YQ1CQ3E!uS%f0O1Q3QQ!u/-!t4$i2?1b!t-$?Q!sh/!u3$Z!sh/!uL&TO2O1S3[f0!sr4!sm6VO2S3\!sm-[Q3Tf0!s^?!vg$!tM$]!u75T!tT&VO2!sjC!#OM+iO2S3^O1S3_O2S3`!uL03SO1S3a!te@2SQ3^!s+$!s\%aQ!xF3:!u$%bO1S3!~+$d!sr-HQ3S!sX/f0!xp%e!sJ+O2i2@1n!t@$@!u;&!uu-f0Q3TQ!sz8!s;-!u$'g02H7!{d'2He!sS$]Q3ZQ3`!|6,4!us$]O1g02IU!sG$XQ11fjQ11Q2`f0Q!#D@$1HQ1@O1S3fO2S3gO2i2A1z!t8$AQ2H!#6o/EO2S3hQ3^!#3[$11Q1WQ3hO1S3iQ3_O3S3j!#H#,=Q2S!#J%$!sS$O1Q2SQ2Sg02JQ!sf+f1!sI$!vR$!s|$2Sf1!#3?%Jn!$}6$O3i2B1y!tc$Bi2C1x!s1$CS3kQ3hQ3i!|=&3iO2Q3^Q3_!s7'_O2O<f8O4S3lQ3jQ!#LF33bO2S3mQ1[Q3b!#L<$3n!#L<3!xb%oQ1aQ3c!#J/$3pO2S3qQ2QQ3mQ3nQ3oQ3p!#Ju8!#Kp1Q2VQ3b!sp$!tt%!t+$r!#K[:!sQ%3r!#K[&!#KP$VO4S3sQ3qQ!#KN1kO2O2S3tO1S3u!#K&+!s7%vO2S3w!#KR+lO2S3xO1S3y!sQ-!s7$zO2S3{!sQ'qfIO2S3|O1S3}!sQ-!s7$~O2S40Q!#L%$!y_$41Q!#KP'3f!#KP&Q3g!#K@'4!s/+!#Ja&!#K-$3f!#K-+!xT$3S44!#K'/!sk,!#K'$S45Q2hQ42!{@$iQ!#J]-Q2lQ!#JI%Q2n!#Il82KQ!#GL8!#GcB0ncS46Q!#J&+!#Q%$47!#GS%!shCQ46Q2~!#H$&7S48!#I/JQ2|Q!#H}%~Q14!}x$!#Hr'S49O8Q30Q3!#Ez$!#F8$5!#GX$!vq$!#GP$!$3q&0!$3q30!$3q%S4:!#Gj$!w927f0fsfjO2S4;!#GM$!#G,$!#G90D5cstr1!s5$D!#G?$!#G7$!#G-$i2E5Hleq!#G=$E!#XR%3]O2g01=0S4<fjQ!}l%!{N%3uQ3wQ3yQ3{Q3}Q!z/+1HQ1AO1S4=O2S4>!z7,4=!z7+!#5B$!sH%?!zB,@!s/'A!zB04=!zB5B!zB0!sk,!zB'C!zB$@!#PK$HjS4DQ2jg00hNS4Eg00i:S4F!sD%ic!s-%jL!s-&m!yQ&g00kKS4G!we$!#@$'4HO3Q!s;&]O2S4IO3S4Jg00l4S4KO2S4LQ!t=$Q4L!{g'O3O3!{kMQ!z9,g0156S4M!{yV!{n$2[O2S4NQ2wQ2v!zP+O!{8QB!#Q#+7S4P!{5G4!#Jv$a!#P\$2!zv%4?!#Jg$!zx,Q!zp=!zg;!z^%O2O6O2O6Q3hf8O6Q3\fYO6Q3Yf]O6Q3Mg02L5!#G&0O6Q3Lg02MI!s>5Kg02N]!s>3O2i2F1o!uL$FQ3CQ3DO1Q3EQ3Ff2!#Gv$!#>+%!#B]$!$Pt$iQ1Sg02P1!s4%O2dO3S4QO!$+k&3iO2S4R!sh&6!v/$!t-$XQ11Q3i!yp$=!#B7'g02PTS4Sf0!~V$O2Q3U!{t$12A!sZ;f0!sM12UQ1CQ4RO2Q4SQ3i!sp$g02Q4!s3%!~7B41Q43Q44Q!#8%&p-0!t@$1!{O'EQ!|\$!{~'^O2S4T!s:'HQ!|2%UO3Q4KO2!{{,S4V!#\H,l`S4W!sX$!s+$!#\T$2O2f2g00`0S4X!zo$O4f1Q!s2+S4Y!|\DO!#7o+!sH:!|n8g018CS4Z!sB7f4O6!|SB!#]E$7O2S4[!}6$!}G%NO2S4\!}A+]O7S4^!toC!#:YE4[!sz+_!su+!#3?94OQ49O7O8O8!~'Ci2G4__x!#Fk$Gi2H4__p!#[$$H!xu,!~G%0O2S4`Q1<f3Q1af2!uc&aO2S4b!#:k%2f3O3S4c!~},3O2S4dQ2`f3!{H&!#kf-!#34-!s+$G!s+$H!#s}%!#iV+!#Ax$rO2O1S4eO2Q4e!#Om+NO2O1f4f7f8O6S4f!#3{Y3O6!#;_%!|Z%<!|M$!|JA>Q4AQ4BQ!#:1&!|J-!{c+Q!{'h!y\D!y//P!xkG!xc%!x[34`Q4bQ!x1%!x#'!#8%1!x#>Q!wD\2!#\_$1Cg02QWS4gQ4RO1Q4RO3S4heQ4h!#O2&UQ1CQ1=g00E:S4ig00F5S4jg02RYS4k!$ZP$Ofn!#T#$4l!#LO$0G1S4mfGO!#?T$!#R?&dQ36fmO1Q1dQ1=Q4iQ4jf0Q4l!#Vj2GO2S4nO1S4oO2S4pO3Q!su0Fg016dS4q!$^7$CP!#BC&TO2S4rO1!u+%!t0%Q36fnO1f0Q!so5?g02SN!#YT+4rQ1ufFO1fNfBO6g004;!u''!sB+O3g02TefGfk!t&&!{1'lO2S4sf0f;g02VGS4t!#NT14nO2S4uQ1[Q4n!#NT$4v!#NT3!ul%wQ1aQ4o!~Y&xO2Q2QQ4uQ4vQ4wQ4x!#NQK4n!sm$U!z0$!t%$y!#NQ:!sQ%4y!#NQ/!#S4+4n!~{&kO2S4z!#S4'4oQ1WQ4zO1S4{O3S4|!#S4?3k!t7,4zQ4{!tk'{O2O<f:O4S4}Q4|!#R45xO2S4~Q1[Q3x!v^%50!#R44zO2S51Q1aQ3z!v^%52O2S53!va$~Q50Q51Q52!#R4Lx!sp$!#R4$!t+$4!#R4;!sQ$54!#R40XO4S55Q53!#R42mO2S56O2S57O1S58Q!#Q9'57O1O2S59!#R4+nO2S5:O1S5;!sN-:!sN%<!#R1+KO2S5=O1S5>!sN-=!sN%?Q!#?W>_O2Q4J!#?F&4V!#H<,!#6YE!#H+U47Q2w!#<b+Q4]O7!#6}N!tA\!#I<'!#I9DwQ!#?N'!#>&$!#8;F!w,&!zY0f1O2Q1af!#@L$!#sH$11f1f2O3S5@!sS22O2Q4a!#8[3!#8U'!#rP+:fqO2O1S5A!#6C+M!s8%Bf4f5O4!#8x,!#8f<4Q!}-%!zh%58Q59Q5;Q5<Q5>Q!yO+!yR4g01CK!s-%D4!sH$lO2Q4TO3Q!#F%5!yf,!#Ey33O2f2Q!#Et7!z9C!#DpF!%Zx%2S5C!#Cn/!#Db^g00olS5D!yA%g010OS5EQ!#PE'1lO2S5FQ4[O3O3!#F<+1!~&$G!tP4!u=?!t4'Q!t/%5FQ5C!s|'!sq+!z]Ki2I4__x!#;N$I!xI,5@!zA$gf1!$9+$f3O2S5HO!$8z&!sB$2Q!s8+!#@2?If0Q5AQ5B!$2$+t!$2$%f5fQO5!zUG!tB%Q4s!$:e%4o!#N{$7O2e!zoE!#^wSQ!$#N-{!vkCS5!vZ$34!~5&y!#TE0S5J!#}-4q!#}-%YO2!uvK3vQ1cO2eO9i2J3Hin!sA$JQ3Tg02W2Q3TO1O6Q4kQ3PO1g02XLS5K!#s=0O6Q4gQ3UO1S5Lf0!#D2$!#AY$4kf3!#CP$mQ4QO2Q5L!#Aa$!#@}&Ya!#A}&Gfkf<O4!#4h$g02[:S5M!$Q=$!u\&f3O2!~G$!#Cz'o!#Cz'1>Q1:O1S5Ng02\3S5Of0fI!#x+$1:Q56O2!#Cj+2\o!sd&fHflf=O4!uW$!#ud'o!uM%1Q!u`,!s9&!uQ$5NQ5OQ4kf5O1fH!t2'f4!#|B%^KQ4k!$xd$Ofp!um%4g!#VY&~!u:&12Q!$}a$2SO2S5PO1f6Q1:Q2UQ1:f0!#7i%:f7f0!sT&9!s8&9!s8%=!|c$M!$H9$!v@'1O2S5Q!#bx&!tw+<O1fO!tw+2O2!#{|/wfvQ1;fuftO2O4i2K2Hg!y|$Ki2L6Htotal!s6$Li2M3Ebs!s3$Mf!#Ww$:f8Q2iQ19O1S5R!th/M!th-Q5RO2S5SO1S5T!tl2;O1fN!wq,R!vf&_P!to'vfuQ1;ftfsO2Q1Kg02`eS5Uf5g01S8S5V!v{&2[O2S5W!t]$!%%]$:!#:J$X!s9$qO1S5YQ5YQ2ig01T6S5ZO!~#$5PO1S5[O6S5\O2fu!sG&nS5]O1fo!#\G1=fv!#\G&!#Zj$uO2S5^Q1OfwQ!#\5,!#;x'P!#{%%5_!sb&6O2Q!#}#&Q3OQ3Ff>fw!#|h&!s{%vO2Q1OfxQ1j!sx5Q!sx%!s\&6!$$x$!tt&f1g01\\S5`Q3DQ5Uf7Q!uL$w!u`$]O1O4O3S5aQ5aQ!#|L$5aO2O9!|+$>f;f0!~G$a`Q!uJ'!tP$!u3'Q5^fPf?f>f9!#]s%5TQ!#H^$11f0Q2[!#]k/!#cg%5bQ5MfPO1f2O6O<O2!vj%!}'-w!|p$!vy&!uD-0Q!u?+6!u?%v!u?/O2e!#Ny'a>S5cQ10Q12!sF$!tn$:Q5RQ1:Q3E!$,K&0f2fyO3S5dQ1M!s;':f0Q5RO3S5e!s9&5cf3g01bhS5fQ5WO1S5g!{E&!t,%f1!tW+3S5hO2S5iO2Q1o!#w]$!sm$!#K+-f0O2S5jQ1[f0Q5QO2O2S5k!t<,4Q5fQ3eO1S5lO3S5m!t:/2g02cFS5n!|[$]g02cbS5o!yC&y!{N%pg02dXS5qQ19f0f!tf$r!vD%O2i2N1k!vJ$NO!$Wj-!u^&f8S5sQ5Uf9!w+$!#3J$<Q5dQ!uQ%t!$3%+Q3XQ5cQ5sQ5\O1S5uQ5c!v~&!vr1Q5R!vs&vQ!v:7!v'+S!v'%w!s;$!un1Q!ui'Q5pQ!uP&!s{&x!{0%y!th+!uO5!yd$!u2%i2O1r!sM$OS5z!u:'\Q5zg00IhS5{!y7,1fxO3S5|!uC&5v!sy,2Q5\O3S5}!tt/0!xx/~!tR%!ua-!uO%!ta&Q5VQ3eQ5XQ!#4;&Q5ZO1Q5[O6S60!yy3!uu,!x['x!x[$61Q!uw&62!uw3S63!t?0\O3S64!u~$!#?'$!tc$}!s+$|Q5~O2S65O2S66!x20!um%64!xp$!uI>4Q!u,$!wO3S67!t>+6!yc'67!s^/!th%8!w?,3fzO3S69!xq1!v{,6:O2O2!$7@%0f4f{!#>N%0f|!~X$!wv47!t3$!sv/5!sv/;!tx%<!uS<8Q!wZ36!wZ6}O2S6=O1S6>!w]&!v&/S6?!zT/8!un&@!un,1f~!t33!ts-AO!#`I'i2P3mo'!t$$P!ue66!ue44!sp/B!x7@7!ub45!ub6|O2S6CO1!u_6O2Q1MQ6<Q6?!yQ$!uX-~!uX$!uA%!$nv$!yu&@!s;&!u@39!u@47!u@/D!vp/:!sR&!t;&p+01A!s'$!sg18!sg/E!xh%Ff0!tE0<!tE4:!s\/G!tE/=!sR4;!sR,!sM,>!tl5E!s'$!sb1<!sb,!ti%H!{N%5cf?!sh%!#4b+c!s_/?!tC71!y{&I!tF0I!s'$O3S6J!sh/@!tI1!z%'Q3rsp!xJ$Q!sT/>!t>-3X!s='!s;'!s6+!tY'!u#$!tZ$K!x_$JQ!#5y$i2R3e!%BZ%RQ5{Q!sF%!tz+H!s'$O3S6L!tL-!t5+!w[-MO2Q2U!t9%O2S6N!st$LQ6MQ2U!st'!sJ%!sl2O2S6OO4O4f?f0O6i2S1H!t_$Sf@f0O!#NK$!$5w$2n210100001012!s/$!$$|%Si2T2_!s^%T!sR'01!sR9f0O1!}7<9!}747!}76~!#8O$P!#8O'Q!}:/!t'<:!t'48!t'5p+01@!t-%R!~?4Q!|<$!t$5<!t$4:!t$9B!t$%S!t$$S6T!t'%!so$!#A`/!w^$UQ1[f1!#>[%!}'0!#Ig&!$:l$O2S6V!#<>8!}S3!tc8C!tc%W!#?D%1Q5RO3!uo%Q!}:%!tj03O2S6XQ1[f3!tj4@!tj04!tj%Y!tjG>!tj9F!tj%Z!tj&4!tj/!#i<2f5O2S6[Q1[f5!$-x$6\O!$a^4f5!te%]!s=$!s5$!#Hr$6^O2S6_Q2QQ6[Q6\Q6]Q6^!#iBJf5!ss+!$Gq$!t7+`!#iI9!sX,6`Q1]Q2[Q5bO<O6f1O4Q6_!$AD2bO2S6a!#bv$p+01GO2S6b!ve&1Q1WQ6aO1S6c!s1$bO1S6dO3S6e!#mKB6aQ6!$>Z&6cO2Q6bQ6d!s7'dO2O<fUO4Q6eQ!$e~8!#3f%S6fO2S6gQ1[Q6f!#m]$6h!wI6Q6fO1S6iO2S6jQ1aQ6i!#me$6kO2S6l!wI$gQ6hQ6jQ6k!#meK6f!sp$!u-%!t+$m!#me:!sQ%6m!#me0sO4Q6l!#mb1!#9%$2S6nO2S6oO!$dw,6oO!$eA$!%I}$!s=&f9!s<&Q5S!s=+5T!$ej,p+01LO2S6p!st0pO!$f7,qfhO2S6q!sH0qO1O!$-[&!#_h2!#fv-!#f^%f1Q2l!#foP!#lg]!#g4$UO2S6r!#lrG6rQ2wQ4N!#lr'!#n=+!$-R83O6!#e\G!#~J'!#lf/0O2!$`>%[O2O2f2!#e43!#5D&=Q5cfJ!#@E4Q!s'$!#4h0H!#>z0Q1Wf>O1f8O!tq%8i2U5cstr!s5%Ui2V!s5$!#c%$V!#c%@i2W3Hk!$@@$W!#<N$i2X2H!#Q~$X!#<ZB!#:T$!sL712C!#=$/n21!sD'2!s/$!s'$!sF&5!#>H4!t@;Q!#MY$64Q5t!s/$9!#Mb08Q!#L0$!#=;;5!#<933!#>@5zO2!#HN9!#M3&!sq$!#Dc4!x:&f6f}O3S6sQ6;!#:^'10f7f~O3S6t!u'1I!#Hp'!u':2!u'%!#?n0!#Dw+!s8$Q!t4,5f|O3Q6B!tH%!tS$!s/$!tE2K!tEBQ5\!tF$S6u!tI6!#P2'8!#@a$!#P5%p+01AQ10!w$/9!#Gf310f1!#>Y$3!tb4G!tb:6uQ!#?R86W!#@}%v!ws5!v?-PQ6E!#GuD!u8%C!tk:!#Vz;!tk11Q!tZ9!#HW&!t6+!#C;%!u{5MO2S6wO2S6x!t<C!u?+!#Cu&!tB'S6y!#Hb%!t:%O2g02e7Q6xQ6yQ5{Q5vQ6w!#j0$Q5RO2!#JB%6MQ6NQ!#I,$O3O4f9!}V-9!}b6!#I+9f6!#IXLO4!#]w&!#[Z9gO3!#Y?%zO!#[C?lO3S6{Q!#ZS4Q66O2eQ5ug01gcQ5W!#De$O3O6Q!#`$$8Q!#`$$S6|g02eQ!s7'6f>f5O6!tp31=Q1:!#ry%vO2Q5RO3Q!tm41!#_m+!#sR-!xJ$}O!#_6'6{!yW1!{D,1!#_|'6}!#Er&O!#_v92Q6!~Y$5O2S6~O2e!$gx$i=S70Q1;fwfvO2fxf2!wV$5Q!sJ$!zV%!|2%!#3Q$fHfIO=!s2$K!s+$L!s+$M!u5$:!uo%f<Q4DQ19!$]s$!#DT'5M!%6=$!#nV&!sJ%2!%mu$O!#pG2?O1fRO!#nY&!sR%3f2!sR$!#3W$!s<'4f!t2$:!se0AO1fT!se'!$_?&Y1l!t|$Yf0f?f2!#sZ1@O1fS!sY+?!t645f4!t6+!uE%UO1Q1w!#k;%Yf2f@f!#tW%!sF%T!ue-f@!#vA,!sy'6f5O3S71!s|$!#E},w!x4&0Q4t!#F>11\!sv&5O2S72O1S73O1S74O2!sP0gQ1WQ!sF%!%o8+2S76O2Q2RQ!#~[%aQ11f!|w%C!s4%!$'{$7@Q1a!$bp%!$Eg$B!sK'!t/'!#Fz+74Q76g017^S77Q!#Fo%!s%%W!s%$!t1-!s1,2S!#Ku+0O1!uh&CQ73Q76Q!so%!sr,\!sr+Q1g!$Zf,!s\&g01@=Q72Q75!s|&75O2O<O<O<!#L;2UO2S78!#G4$fyO2S79!#L8-78O1S7:!s1$9O1S7;O3S7<!#L8B78Q7:!tJ':O2Q79Q7;!s7';O2O<fHO4Q7<!#L89fzO2S7=O2S7>Q1[Q7=!#L5$7!#cG&!xu07=O1S7@O2S7AQ1aQ7@!#L5$7BO2S7CQ2QQ7>Q7?Q7AQ7B!#L5K7=!sp$!u'%!t+$D!#L5:!sQ%7D!#L50fO4Q7C!$:q2{O2O2S7E!#Jo-7E!#K9-9fDO2S7F!sH0F!sH/:f}O2S7G!sH0G!#K}0ZO2S7H!sH0H!t41;O2S7I!sH0I!sH$!$,-W!$JW-!#KlD!$1c'47!%,<,!$[6E`!~81f!$eY,O!#Jh/!$,o,f=O2!#Zm$!#J&$!#Iy$!#IpFO4!#3y2!x8$71!#{@$efAf4O6!sJ7fA!sI%!#}L1Df}f0O3S7JQ3HQ6CQ1Of~!#}E7WO2S7KO1S7LO2S7M!sa&!#}K5Ef~!#}K&6=Q1Op+01@!#}G7X!tb%!sX&6f0!#<r?!%VH%!%1?$!#{N%2!#{N&!#sD7g01;VS7NQ5Pf?g02foS7OfY!#9j$O6!tg%!#=J+P!#=J&fEO3!#A~%!#Bv+7PQ7P!#~Z%7P!#~Z,B!#~Z%h1!v_+!uc$!vB'Q6CfWfCfFfEg02iRf}fQO2f!$w$$!wh-!#_X$7Q!s;$af0Q1c!tM&!$uY,7K!}$&{O2S7!$,0+7L!|?$RO1S7SO3S7T!#5lCKQ7!%?7&7LO2Q7RQ7!#8G&7SO2O<fJO4Q7T!#5l:|O2S7UO2S7VQ1[Q7U!#5l%W!#5l7UO1S7XO2S7YQ1aQ7X!#5l%!~w$[Q2QQ7VQ7WQ7YQ7Z!#5lLU!sp$!u'%!t+$\!#5l;!sQ$7\!#5l0hO4Q7[!#5l2}!#5l$]!#4</]!#5J0~O2S7^!sH0^!#5J0[O2S7_!sH0_!sH$5IQ!$9a5!#If%!~{$iO!$9dK7Q!$9d$Q5MfW!$+z$f3f1O@!yT&!$fA/7J!|r;7F!|k31!|k@Q!|f%>Q7OfX!|a'f~!|^->!|^+D!|^5O!$f~%g01gIS7`Q1C!s%$!#Hp$DQ!#rk$@O1Q1FQ1C!t/%Q1<Q3D!$-K/!$/T,p+01Cf3O3!vg$!u3%!#G[%4S7aO3Q70Q1;!#O%'AO2!sY$Q5sf3O1f2f1O5!#7Z,R!s+$Pi2Z3eff!s3$Z!vP$!$/u/!sz+A!u#%2S7b!t1$!#H~&S7cQ1oQ5c!#Vj+5cQ5sf0O1f4O3S7d!u=4Ef5!u=%DQ5`Q5cf0f3f2O4S7e!vc+Z!#9W/!t{&!s+$QQ1<g01@aS7f!t%4@f0O3f~g01kTS7g!xY$!$=-$!uM1c!wR-}f2O!%P'%1|f!$6v$7h!tL;!#7M$O2i2[2x8!tz$[Q1K!#SJ&DQ1Ef~O!&7F+!x@ABQ1K!v&%AQ7aO3S7iQ70Q!w'&!x&B!w{%S7j!w~>@f~!xw%A!wx,k!wx0!wg6D!td+CQ!wZIS7l!sr$!wX1f~!$7H$}Q!wQ+S7mO1S7n!t~3kQ!w9=S7oO2S7pO2S7qO2fwQ5{Q7jQ7q!v|27i!~l+1<Q3FfI!u:$!$8n$!#<k>JO2S7r!#5m$s!#<qL!#3+%DQ7Of^!#<g-E!#r98D!#;K$t!#3A'J!#3A$S7u!#3D-!u~%S7v!u'AI!zG%S7w!#5-SCQ7Of]!u$/D!#]S0!tn&I!tn'x!tn/Q3FfJ!s[$f!x@$y!$1h%7y!u#AK!#@q43!t|GEQ7Of_!t|/F!v~9E!#dR$!u3&K!#7>4!tw%f5f0O1f!#g$-120!#[B,!#9K+7v!zA$F!$?:&f4!#4Y$!$Y4$!uc-!wK0!sR&5f4f3O4Q!v\2!s]0s!s]56f5f4O4Q!y'/!~/,D!{9$!~2%EQ5sf6O1!sW$5!#}>'!w?4LO2S7z!wB2!t<&8f7f6O4!wNGFQ7Of`!wN/G!yL-!#zO&0fL!w?,!t]&!#}o&!t]%M!xv4!tZ&9f8f7!tZ/!#}{6!tZ%GQ7Ofaf1!tZ,H!y&9G!}&%{!#~%&fM!tl'!vr,H!sO&p+01IQ5sf:O1f9f8!vr$1<Q!#~:&!u5%O!u5;<f;f:!u50Y!u5;JQ7Ofd!$Og$!u5%K!u59J!u5%|!#~L&fP!u5'g01moQ3D!$%T1!#|p$7}!tH;KQ7Ofe!&Ip$O6S7~f<p+01L!$%a:K!tO$80!tO&5fQO3O4S81f0O!$<t&!tS$7~!#jj-!s{%!#o=0;Q8!#s8'!s^'>!u306!#Do$!u09LQ7Off!&G6$!$&&$!t;'=p+01M!t;1<!uE9L!#3%,6f!$&8+!xz+M!sL&p+01NQ5sf?O1f>f=!xz%!u&$!$'y08!w7$8!u,<NQ7Ofhf8!u,+3X!y5&!si+9!si%3!si;OQ7Ofi!&Dk$O6Q3D!uq,Ap!#wE$S84!ut/@!ut9P!ut-:fV!ut%S85!uw/Q!sO&S8!zV$RQ5sf1O1fBfA!#?k+0!#D\%!tS%@!sY%!wF0?!tP9O!ye%7!tS&9fU!wI+1<Q84Q85Q70Q!tJ,!vG0;!vG%8!vG;QQ7Ofkf;!w2&!u'&!#rv'Cp+01S!#rv-T!#rv1D!u+9!%N0$89!u+&>fZ!{k%:!#3L-U!sP&S8!s5$V!u33?!{C?UQ7Ofo!#f|$O6O1S8<f1fE!w80P!tx/C!tx9S!tx%=!tx&=fY!v~%!#sm-8:!#DV-!t|'8!}i$Vf0O5!t<$!#ru0!uS$UO3S8>!$Ra/Z!#mz$!#Ip,!uj0>!ww%?!um;TQ7Ofnf>!um,@Q!$S:1Q8!$B+,O2S8AO2S8B!#?Q@[!#AR%8C!ti,8<!#qA$8D!t+/!vd8U!vd%E!vd&?f[!x^%!#?^,!sC+0!sC'GO!#om,S8HO2S8I!#uE-UO2g02k2Q8BQ8IQ7`Q2SQ8Hf>Q!$PW%!$7>+>O2Q1[f>!uE&ZO2S8J!#68,5cQ8@Q5fQ8?O1S8KO3S8L!vS28:O3S8MO2f:Q5{Q8LQ8MQ!$A&$8K!$@i08:O2O4!#v\&!}@$>!#sY4!yv&S8N!xc%8AO!#s_F!{}+!#<#'<Q!wJ1!vv9Q8OO!#sc7e!}&,T!tb&!v}$Q8@!s-&:O5efD!#x:,D!#xrMA!#xr;0!sR,i2\2HspB212\!sR$!s+%!$,v20!$,vG0!$,v-!sx%2!sR'!s~%!#ub-ZQ5{Q7lQ7p!#M[4!#79'!v0$BO3S8P!wL,@O2!x;$!#zl$!$]L,4!}'%!$-#6!$\\,5!|N$!#43-3!#JT0r!wt5!u@$0S8Q!#U|<5O3!#Uy4!#Q8'!#Uz+4f3!#ID,Z!$U&-!sO$O3S8R!#8%+E!v9$!uq'DO2S8S!ut98!ut&AO2S8T!uw>9!#3G%U!uz/!$H=,7{!uz@V!uz=9O3S8W!u}4I!%dS$8Xp!#F_$!v$&2f7!v$1!#8s0!uj'C!x];7!ug&;O2S8Y!ug>8!ug&Z!ug/6!#Ik0!ug>[!#3J/8S!#3=%Y!#3=KEO2S8\!#3=,!tW?!#3<&\!#3<4!w?0!w-%!vr2!s3$!vu3f0!u4-\!u4&T!#7''!#5n-FO2S8]!#;S0f9!w-&D!tP2!xi0;!{e6K!{e+J!to/Jf9!to1S8^!{k&!tY-H!$+#&!tV+<!tV&GO2g019`S8_!t^=>!t^6N!t^+M!t^/Mf<!t^1Q4qQ1:fQQ1:Q5!$'L$0f1!$#[%FfEO3S8`fD!$$:%:Q8`!tx%!s]$!sM&GfFO!$$}$2Q19p-0f0g018gS8aQ2fn10112Y0002!s%$!#73%]1!t<%]Q1SQ5Rf0O6Q8aQ8_Q8af0O2S8b!#6R$i2^4Hnil!s4$^!u0&T!s+$^!#8h10!$T6C!zw48]!zj-!#3+>!zj']!zj9!|%FGO2S8cO!$0<1:!#7I3!$T_9H!#@p$d!tY,c!tY3Q!ys$!tV46o!tA1<!tA4!$Tx,!#Qo'0Q6n!t/,!sy&!#Um/!uQ,JO2S8e!uQ3=Q5fQ6V!$1#&!t;'!#Qm,!#Q['1Q8e!#Ju+!{O;?!{O6O!{O+N!{O/Nf=!~x7!#Un/!u6,L!u1%!u3/@!u3$Y!u33!$Tq9N!#Ne,4!s~,MO2!#MC-!t$%AQ5fQ7}!t$3!#N=,!#N''5!sq,N!sq'!v==C!v=6S!v=+R!v=/RfA!#=065cfCQ5f!#J++7O!#}b$!$E8'fQ82!#kc%!#LH7!#L6'!v|-R!u1%S8f!u4?2!u46W!#<<%gp!#N]$!u7,VfE!#<?;!$cN/B!ww9R!ww-8!ty,Q!w++!#N<-f!s1+!u4;!v7$8!vG%FQ!t~81!t~3012RQ7`!sw=!wL+!%BC$8h!t-'!vB0V!xP+U!t?/U!wZ-!#Rd&:Q8N!wP%i!t[/Q5VQ!#Wq<SQ7Ofm!#Wq&S8j!#Pt%!ty$Q8j!us&3O1S8k!tn6U!tn+T!tn%Q8j!s4%8f!w0$!#LO%k!$+<,!#lz$[!se$!#lzD!#?U'!#ltQVQ7Ofp!#dL-W!yC9V!#ht/!#@<$!v^,NO2S8l!#jp%!tw/8CQ!#lUR!#VS%!ta-VQ8GO4S8mO!#l>1\!ym'3!#n<%8nQ8lQ3Ff]!uA$f2!s@'fG!|o$0!#j\E8n!#j\-5c!y1$h!#UbA:!y1'o!x^%8iO4S8p!#S5%!v&6!t&-8!v$B;!v$/!#Q%4;!#Q%&4Q!v@/!#SF$1!#TO/!&xR$f:Q!#TE&!t],8p!wb&!u8'!|I6!#\/$O4S8qO3f6Q2U!se,q!#T:%!#Gm$SO4O4fC!#R&A!#P|>!#QJe0!$XB20!$XBO!t@9!$Hn/Q5{Q7nQ7oQ7m!}o2Fp!#}o&!}oA!&aL$2S8r!}rTAQ7Of[!|7/!#879A!}r0G!x3'sO!#sk3S8t!t}AF!t}'u!~6T@Q7OfZ!t}/A!#Ly,R!tn+F!tn'v!~M3G!s[$f1O3S8w!#3s%8w!u#AHO!#weXBQ7Of\!t|/!#=x,6S!t|+H!#5`4!#3x%2!#wVK8t!#3x'!$#Y%!#wP3!w60!sL'Q!vA2!sW0r!sW8!xb-Q8a!#GP'!#xW0!sT'!#xQ$Q!#Fu0!$#X$!sU7!#uWE!$#[%!#uW,!$#[,!$#I'1!$#I&O3!ts%!#F4,!#x`4!tM5!#to;!#v~%!#to,H!#LP54!#vl,4q!t64!s6'!s-$p-0f0Q8aQ2fi2_1m!#OP$F00023012C12_12R!x`&!#ON$!tu'!#uD<HQ7Ofb!#uD&p!#x-$!#75'!#Ll&5fN!tu%!#PF'b!#_h3T!#`htQ7neQ!#`Q68PQ8!$d''DQ1}f3!$3h,3O1O2f0Q!#^'38V!sZ01!sZ-1O1!#FS/PQ8[!$3y,}p+01F!sV,!s5&fXfYO4!uu&!#8,_!#h'%4O4i2`5Hcha!&MP$`i2a4Hbs!&,Y$a!s+$L!s+$!$ZD$!$ZJ/i2b3bs!%47$bi2c2b!t>%c!t^&!#Uq%102!w<%?!$Y$$4f3!$mo%M!s+$Yi2d2CA!s2$d!t:'212Li2e4Him!&Q>$ei2f6Hcnt3!#<v$fi2g3Hs!sC%g!s+$0i2h1i!s1$hi2i2Hw!t]$ii2j4Hfd!$ZR$j!#VT<i2k1!ui%ki2l4Hleq!s4$li2m5Hlen!#W>$mi2n3Ho!$o#$n!wB?!sp%o2Hh!sR$oi2p5Hmin!'KI$pi2q5Hbuf!%/f$qi2r4H!'Kf&r!xBH2!#>cBi2s6Hioto!%1z$s!#j_'!s|:i2t4Hrom!s4$t!tRCi2u4Htot!s4$u!sTEv4Hcn!sT%v!tXEw3Ha!#7w$w!sSEx3Ha!s3%x!tVEy3Hfd!s3$y!sSEz4Hsvc!s4$z!tVE{4!x?+{i2|2!t6&|i2}2m!&,|$}i2~2m!sJ%~o").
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "#/r/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0010S10g001SS11g0021S12Q!s%1g002VO1O1O1S13!s/%O1S14O1S15Q!s%1g01V\S16g01IMg0226S17g007_S18g00MCS19g02kLS1:f5f4f2O3g00Z0S1;O3Q18Q!sF$lOS1<!sF'Q1;O3O2!sC+mSS1=g02nXS1>f1O1g02oOS1?f1O1f8g030FS1@g00=1S1AQ14f7O2O1O4g00YPS1BO3pB1000g031Df5O1Q19!s%$!t0%32IS1Cg00N@S1Df0!sF,Dg032gS1Ef5!u|%FQ1;!sC/3nS1Gf7!sC%HQ1B!sC%g02B0S1If9O1g034nS1Jf7!s~,:f8f7f5O3S1K!sx-<!s=,L!s=+g0364S1M!sB,N!s?+7>S1Og037[S1Pg00<TS1QQ!uz%:O2S1RQ1@!s6&9O2S1SO1S1TO2S1UO2S1V!uE/Q1OQ1Ug038TS1WQ1?f!xm%2O1S1X!uR+!uo$0McS1Yg02PTS1ZQ1Rg039LS1[O2g00B;S1\!s^%]!vO10TcS1^Q1\Q1R!sG%_Q1Bg03:DS1`Q1`Q1Cg03:aS1ag03;[S1b!tX+S1cf:g008VS1dQ14Q!u@%eO3S1fg03<US1gg03=PS1h!s\-if:Q1eO3O2S1jQ1ag01;VS1kg000PS1l!{2%O2S1mQ1cQ1iO3!sX&S1nO2Q1fO2n010!s#$20001!s4MQ1B!s7-100!so[S1o!s71O2!|7$g01@aS1pQ18g03>FS1q!w3$q!x@$Ef6!uz%rg03?PS1sf5g03@ZS1tg03ARS1uO1f4g00SHS1vg01TnS1wO1O4S1x!sp-Gf8!sp%yg003;S1zg02>TS1{Q1qg02?LS1|g02@DS1}f4!}\$DlS1~!|+$2g03BGS20Q1sf5Q!tK$CQS21O1f4Q1vQ!tA%i201xi211fn10112!uc$1012100!tZ'If:!|W&qQ1Jf8O1Q1xQ2!vw1!sT+:f9f8f6O3S22!s:'=Q1>f4O1Q1?f4O1f;!|3$RO1S23O4S24Q20Q16Q1qf5g0000S25Q!y=%25Q10Q11Q!#5q'2S2!sP$4!sB$mQ1qf2Q25g01T6S27Q1qf1Q!sf'g00BYO2S28Q1qf!ts&g03DES29g03EMS2:f5O2S2;!sv,3g03FMS2<f:!vI+2S2=g03GWS2>i222zsi231pi241l!vZ%2!v%%20123124S2?!uv'C!|s%HaS2@Q1?f:O1g03IiS2AQ1>f:O1O1fA!#3@+@O2S2BO1S2Cf5O5S2Dg03J^S2Ef>f:Q2CO3S2F!xR$KkS2Gf3g00HjS2HQ1mg00RhS2I!|s%f5Q!}q%2CO2S2JO4S2K!uK$mO1S2LO3S2MO2O2Q2<g03M1S2Nf>f5Q2Jg03N7S2Og03O1S2PQ!~x%!t|$S2QQ!t<$Q2KQ!~Z%!s>&RO3S2Sg03OhS2T!s?-Ug03PbS2V!s:-Wg03Q]S2X!s:-Yg03RRS2Z!s:-[g03SIS2\!s:-]g03TDS2^!s:-_O8f:O2O!{H,2Q2>!~n?Q2>i25;eff_copyins!x;%5!sU%!x;'!sM$6:!sM&iesi272m0!sR%6!sR,7!sR'8!sR$unmap!sx&8!sx69!sL$write!sL&9!sL1i2:3effi2;1rn0112:00016112;129122128126125!#5\2!z8%<!}D,`!s:&!||0Q25Q!|]43!s<$!|X,!|K0Q!|7/2Q2=!u?$<2u!u7&<!{l3a!{l,2DQ2Gf2Q!z0+Q!z'+Q2OQ2PQ2QQ2S!yp,2UO3Q2WQ2YQ2[Q2]Q!xPY!xA;!x,==9eff_zero!uM&=!sc:!wv2!wj7=12<!wj?M!wj,b!s:'OQ1PQ!#?@';O2S2cQ23O2S2dO2S2eg03U=S2ff;Q23f5f4O4S2g!#95,OQ2dQ!#?<$4!#?<'2h!xj$!sK+YQ1ZQ2cQ1[O2Q!#?$%2iQ!#9~/^Q1\Q2c!sB%j!sf-CQ1a!~r&!t0$S2kf;!#3t&!ty$lO3S2mQ1g!#3%%!sM&nf;Q2lO!sI$o!zHo!s=&Gf4!yY'!#5\&C!tf&!#6a'BO2S2pO1S2qO2S2rO4S2sQ!#5f$t!#5d&VRS2ufCQ2rg03WZS2vQ1?f<O1!s:$O3f<!zFA!{w01!{w'w!v_+g01GYS2xQ14f5fAO3S2y!|0&!u51AQ!#7`$z!tp&{O2O2S2|!tu%XhS2}f>!sL$!|V-R!sl'zg03Z2S2~Q2U!uu&AO2S30Q1QQ30!s9%Q2JO2O2O3!}$b1!}$X!|sn!v|'aQ1k!uu$kQ2nO3!z2&S31!z0b!#4~&!wD$!#4o$!w?2!w<&Q2RO3S32!s7-!#4}~!#4}<!v{nS33!uu'm!vfbw!vf1!{#-g03ZnS34!#=o%!{d%3!zC~!zCv!#GE/!tk4!s4<!#LYQ9!#FL$\@S35!#9<&!vu'eQ!#8^'!#8E-!#8,-!#7u-!#70;!#6}G3Q2w!vH+2!vH1S36!#7N-!#5S&Q1CQ!#5E$3Q!#5#%37g03]DS38f>f:!#5L%!#>g%!y61^PS39!y6R!tn+<!x84!sL,!yN]!y6F2!#4S2!#4;A2!wFD!#K%,37Q2F!#B4,!#4C032Q2U!#4&~!#4&?8!sV:!vRI!#F`%S3:!#4&B!vJ?!zD:!z2$_WS3;!z2C`hS3<!z2~!z2~!z2%!#4B~!#4B3b4S3=!#4Ba31Q33!#9]D!|;G1`!|>$!#BI$!#X]$cBO1O3O2S3>!#L5$!u@00!w[20!w[:0!{SL!#9O`!{k+?!word7S3@!wof:Q!til!zgZ!s4M!#`{43A!tR4O3O1!#i=$f0!#i0$Q1CQ1DQ1;!#i#,Q1E!#LF$!#fX0G!#a>$!#fC,I!#^x$Jf6!#he-7f6f4O3!#hb/!s:5M!s:,!s7%!#P-'S!#LA+8O2O1S3BO2S3CO2!#h823C!#Ou%2!#Ou&!#h0-!#Or%1S!#Or-!si1!#gl$S!s`+!#gd%!#Ol+!t#$S3Df9!#N+%!tZ%EO3S3F!#Ol+!sM&Gf9Q3E!#n7$!#Hz&3DQ3GO3!s@,3F!#g0~!#g0I!yA3H!#g0%!y'$!#f{'FQ1sf4Q1tQ1uO1f3!#e;+S3I!sK'HQ1zQ1{!s2$|Q1}f3O1Q1~!yC$2!|^$!sj&21!sj1!#31$!tS$!#eu39!#eu-7O1Q3I!#eu;K!s/'=Q1>!tL%?f3O1f:Q1TO4S3J!#[d+4!#?{Y!#7C,<f9!#dp,3K!#5K'2!tg%!#5K&S3L!tg'!#DG$@Q1?!uO$!#dQ$9O1O1f@!{S,?!{S%Mf5O5S3NQ2Ef=f9Q3MO3S3OO2!#E-%!#SM0!#d:&3MO2S3PO4S3Q!#SX$3R!#]$,=f5Q3P!#Ar%!{A%!tN$S3!#]1&3Q!{2&!s>&TO3S3UQ!#cv$!s:&VQ!#cq$!s5&WQ!#cl$!s5&XQ!#cg$!s5&YQ!#cb$!s5&ZQ!#c]$!s5&[O8f9!#C0~!#C0q!}>3!xG%!xP'!yyE!#[=N!yj-!#bY23\!yj,3N!#YO$!xW=3SQ3U!xN,3VO3Q3WQ3XQ3YQ3ZQ!wL~!wL4!#bL}N!s/'VQ2f!~T$f4f3O4S3]!s@'X!#`s,]Q!#4k+_!s>-j!x/o!s=&!#`F5B!#`F+30O1S3^O2S3_O4S3`!}p&a!x=&ufBQ3_Q!#`2$;O1!s5$O3f;!#`2U3!#e_'C!#Db&f@O3S3c!#`,7@Q!#3S$d!ta&e!#R+$f!#Jc%=!sG$!y}-T!y}'dQ2~Q3VQ2BQ1Q!s+$AQ14Q3P!#_q'!z@_!#_q~!#_qOn!yCa!}~+!vp&N!vp4!vm+!#70$g!s7-!}}~!}}~!}}-S3h!vf'f!vfbb!vf1!zX/!#_T$9O1!{3%3!y~~!y~v!#R8~!#R80Q35!$26&!#6G+!#69h!#B2I3b!vC+2!vC1S3iQ!#_O9!#4g$3Q!#4I&jQ38f=f9!#4i%!#X>'!y#-9!y#R!td+!#_E~!#_EP!#4#A!#FHC!#Ek-3jQ!#E-$!#4/73gQ3V!#3n~!#3n?!#_Eik!#3nB!vJ@!z:93jQ3;!z$B<!z$~!z$~!z$%!#4%~!#4%2=!#4%bnQ3h!#9:D!|+G3>!#HH%!tw/!#^r~!#^r_l!wNq@!wNfkQ!tdl!#^m~!#^m8!tO4O3S3mg016dS3n!u\$!#^h3r!#\<,y!#^V/:!#^V$8!sR+2!#]S,2`!s2-b!s/'e!s;-h!ss,2i!s>-j!#]<+2oQ31O2Q2m!#\=~!#\=;S3!$D91S3p!s71O!#61$9p-0f0g018gS3qg012oS3ri2>1b!{I$>!sV&0i2?1epB012?S3sg019DS3tQ1;f1O6Q!sa$9`Q3qf0O2S3ui2@2H1pB212@i2A2H0!sb$AQ1pQ3mO1S3vei2B1H!s=$B!#cZ%!vg&!#d%%!#a>%!$N+$;Q!u83!#^P%p!#^S0Df1O1Q1sf6!#^W'5!#^W-!$/2'DQ1G!#X=$!#^`25!#^`$8!#^`,6!#^`'5!#^`>S3!$46'If;!#^c-9O1Q3w!$EZ=:f9f7O3S3y!s:'=Q1>!tZ%?f5O1f<Q1@Q2cO1S3zO4S3{!#W{+6!#?TX!#^v0;!#^v-|!#5O'2!tz%!#5O&S3}!to'!#^v,;!#^v';O1!#Rh$^!#^g$~Q2Ef?f;Q3^O3S40O!#^g:3_O4S41!#R/$42!#Y',?!sD$!#^\/!t4$S4!sm'41!#^\%!s>&4O3S45!#^\%!s:&6!#^\%!s5&7!#^\%!s5&8!#^\%!s5&9!#^\%!s5&:!#^\%!s5&;O8f;!#^\~!#^\~!#^\'<!z2+4<!s:&!yjE!#Y^O|!#An1!y[,4=!y[,3~!#X1$!xb=43Q45!xY,46O3Q47Q48Q49Q4:Q!wW~!wW4!$B5~!wW,>!s:'!$B50<O2S4?Q3zO2S4@O2S4AQ2ff<Q3zf6f5O4S4B!#56,OQ4@!#q9%5O!$B0&4C!#>U,!#q<&4?!$B0/4DQ!#6#/^Q1\Q4!#ix$4E!sf-!#qB,!$^=$4Ff<!#ij&!tt$GO3S4H!#qB+!sM&If<Q4GO3O2S4J!z0o!s=&!#`h5D!$B02CO2S4KO1S4LO2S4MO4S4N!#4-%!#N7&ufDQ4M!#`r%=O1!s5$O3f=!#`rU4P!vU,!#`r&BO3S4Q!#gP%aO2O2S4R!#Kw%?!#b>%!{j+!uI'3`Q2~Q46Q2pQ1Q!s+$!#`T$_!#`T'!|,_!$AG~!$AGW4FQ4IO3!yI&S4S!yGa!#4''!w0&N!w04!w,+!#9@$T!s7-!#4&~!#4&~!#4&'S4U!uu'H!vfbP!vf1!zp/!#`l$!#j3/!#`l~!#`l~!#`l~qQ35!#8D&!vk'AQ!#7k'!#7R-!#7:-!#7&-!#6=;!#D$I4P!vC+2!vC1S4VQ!#`l9!#4a$3!#4a'WQ38f?f;!x\%!#Yj+!y#-9!y#R!td+!#`l~!#`lP!#4#A!#`lD!#Ga,4WQ!#G3$!#4/74TQ46!#3n~!#3n?!#`lh4X!#3nB!#3c?!z:94WQ3;!z$B<!z$~!z$~!z$%!#`l~!#`l4!#4%aSQ4U!#9:D!#`lJ|Q!#`l~!#`lm4Y!wNq@!wNfXQ!tdl!#`l~!#`l&S4Z!tRB!$@[0G!%%R-!#[e5!#`k,;!#`k$!$9Z&9Q3y!#`2+4<!s2->!s/'A!s;-C!ss,4D!s>-E!#`k+4JQ4SO2Q4H!$>&~!$>&I!#^E?!#]o06!#]o$9!#]o,7!#]o'6!#]o>!s}'If<!#]l-:!#_Q$7!#_Q'!sk-S4[!#^,=;f:f8O3S4!$5H'=Q1>!tp%?f6O1f=Q1@Q4?O1S4]O4S4^!#WA+7!#<mX!#^,0<!#^,,4_!~h+2!tz%!~h'S4!$t4&!#^,-<!#^,'<O1!$j{$qf5O5S4aQ2Ef@f<Q2qO3S4bO!#^,:2rO4S4c!#P}%d!#XI,@!sD$!#^,/!t4$S4e!#XR&c!#SS%!s>&fO3S4g!#^,%!s:&h!#^,%!s5&i!#^,%!s5&j!#^,%!s5&k!#^,%!s5&l!#^,%!s5&mO8f<!#^,~!#^,~!#^,,!z2+!#mF$qQ!yjE!#V{N!y[-!#^,3o!y[,4a!#^,%!xb<4eQ4g!xY,4hO3Q4iQ4jQ4kQ4lQ!wW~!wW4!#^,~!wW,p!s:'!#^,0=O2S4qQ4]O2S4rO2S4sQ2ff=Q4]f7f6O4S4t!#5G'Q1OQ4r!#^,%6!#^,+u!#^,6q!#^,0vQ4[!sJ-!#^,$q!sB%w!#^,8!%5K$4xf=!#\E%!tt%yO3S4z!#^,+!sM&{f=Q4y!#^,$|!z0o!s=&!#^,5E!#^,2DO2S4}O1S4~O2S50O4Q2LO3!zB&ufEQ50!#^#%>O1!s5$O3f>!#^#U5!xR+!#^#+CO3S52!$?s%tO2O2S53!#I2%@fC!{d1f!uC'sQ2~Q4hQ4KQ1Q!s+$!$xH$r!#^#+!|#^!#^#~!#^#XxQ4{O3!yC&S54!yAa!#3}'!w0&N!w04!w,+4fO3S55!s7-!#3|~!#3|~!#3|'S56!#86&z!vfa!{6+!zp6!#^#$!%&@/!#^#~!#^#~!#^#~qQ35!#8>&!w\'sQ!#7e'!#7L-!#74-!#6|-!#67;!#CzI5!w3,2!vC1S57Q!#^#95!#CF&!#4a%8Q38f@f<!x\%!#V}+!y#-9!y#R!td+!#^#~!#^#P!#4#A!#H8C!#G[-58Q!#G,$!#4/755Q4h!#3n~!#3n?!#^#h59!#3nB!#3c?!z:958Q3;!z$B<!z$~!z$~!z$%!#^#~!#^#4!#4%`54Q56!#9:D!#^#I!#JG$!tw/!#^#~!#^#^5:!wNq@!wNf9Q!tdl!$?m~!$?m8!#]n3!%Vi+!#]n/f0!#YU'!#\l$\!#\x,n!s2-p!s/'s!s;-u!#]Y,v!s>-w!#]Y,|Q54O2Q4z!#]Y~!#]Y;!#]K6f!#\G,;!#\G$8!#\G'7!#\G,5;!#\G=<f;f9O3S5!$4B&!#\G$7!#\G$7O1f>Q1@Q4qO1S5=O4S5>!#U[+8!#;5X!#\G0=!#\G,5?!}0+2!tz%!}0'S5@!to'!#\G,=!#\G'=O1!$,D$Lf5O5S5AQ2EfAf=Q4LO3S5B!#\G;4MO4S5C!#\G$5D!#Vc,A!sD$!#\G/!t4$S5E!sm&5C!#Qm%!s>&FO3S5G!#\G%!s:&H!#\G%!s5&I!#\G%!s5&J!#\G%!s5&K!#\G%!s5&L!#\G%!s5&MO8f=!#\G~!#\G~!#\G,!z2&!s7&!ygE!#U:N!yX-!#\D25!$p$'CQ5A!#Sa$!x_=5EQ5G!xV,5HO3Q5IQ5JQ5KQ5LQ!wT~!wT4!#\D~!wT2!#\A1>O2S5OQ5=O2S5PO2S5QQ2ff>Q5=f8f7O4S5R!s`'DQ1OQ5P!#\A%7!#\A'5S!#\A55O!#\A/5TQ5;!sJ-^Q1\Q5O!sB%U!#\A8!%rB$5Vf>!#ZY%!tt%WO3S5X!#\A+!sM&Yf>Q5WO3O2S5Z!z,o!s=&!#\A5F!#\A2EO2S5[O1S5\O2S5]!#\A2FQ5]!#\A%?O1!s5$O3f?!#\AV^!vO,!#\A&DO3S5_!#d|%O!#N^$`!#GL%A!$<f%!{a+F!#e#&NQ2~Q5HQ4}Q1Q!s+$AQ14Q4M!#\A'!{|_!#\A~!#\AW5VQ5YO3!yC&S5a!yAa!#3z'!w0&N!w04!w,+!#94$b!s7-!#3y~!#3y~!#3y'S5c!uu'X!vfb^!vf1!zp/!#\A$!$D[/!#\A~!#\A~!#\A~qQ35!#<i2QQ!#7e'!#7L-!#74-!#6|-!#67;!#\AJ^!vC+2!vC1S5dQ!#\A:_!#C@$!#4a&eQ38fAf=!x\%!#U?+!y#-9!y#R!td+!#\A~!#\AQa!#H2`!#GU-5eQ!#G#$!#4/75bQ5H!#3n~!#3n?!#\Aif!#3nB!vJ@!z:95eQ3;!z$B<!z$~!z$~!z$%!#\A~!#\A4!#4%aaQ5c!#9:D!#\AI!#JD$!tw/!#\A~!#\A_g!wNq@!wNffQ!tdl!#\A~!#\A&!%TX9!$:Q%;O3g00LeS5!%6D$!uk%!#Y`00Q!#Y:6!s}'012>g03e?S5i!$7B8!#]3%f0O6!$q6%3yQ19g00ZPS5jQ19f0O2S5k!tj&4\f0!wh&!tz%:f=f<f:O3!s>%7!s>%f!u5%S5l!sN'<f>f=f!s:$m!sB&n!&BV&!#Zx%:!#Zx$!%c%%CO4Q!&B++!#_9/!%Uv-<f?f>f<O3S5o!s=-M!s='!s7'!#PK&30!&2m$5p!%Ve45p!#P0%:O!%Ve<30!%VeA30!%Ve62Q!%eN%S5qQ1gQ2R!s6&!%VB-2QQ2RO3!s@,5q!#`c~!#`c,!#`U7!#T$'=!$r-%Q!$Me+^O4S5r!#Xn+<!#>KX!#_W0A!#_W-s!#4F'2!tt%!#4F&S5!$2J'!#_W,A!#_W'AO1O1fH!#R;+GO2S5uO1S5v!#_i$wQ2EfEfAQ5vO3S5xO!%Sz@5vO2S5yO4S5!&$T%5{!#Z;,Ef5Q5y!#_t/!tQ$S5|!#ZD&z!#UH%!s>&}O3S5~!#_t%!s:%60!#_t%!s5&1!#_t%!s5&2!#_t%!s5&3!#_t%!s5&4!#_t%!s5&5O8fA!#A[~!#A[SS66!#A^A67!zO3!xP%<f@f?f=O3S6!~`%qQ!z5E!#XvOs!#A01!y~,69!y~,5w!#_}%!xh<5|Q5~!x_,60O3Q61Q62Q63Q64Q!w]~!w]4!#_}~!wW'!s7'!#6X&2pQ3^O2S6:O2S6;Q2f!$~;$<f;O4S6!#l4'DQ1OQ6:!#6i%;!#_s'6=!#_s52p!#_s/6>Q1sf<!#:h'!%$8+4S6?!sc-!&7`$p!s[%@!#`4243!$[X%S6AQ1gQ44!s6&O2S6B!yqo!s=&!#_i5J!#_i2I!t{%CO2S6D!#_f2JQ6D!#_f%CO1!s5$O3fC!#_fU6E!v%,!#_f&HO3S6FQ!%Uv6HQ5yO4S6G!#5O$6HO2O2S6I!#K7%E!sG$!{h-}!sg&6GQ2~Q6!&6`%fHO2S6JQ1QQ6J!#`6%5y!#`6'!|5_!$=Q~!$=QX3Q44O!yx,K!yfa!#43'!w:&N!w:4!w7+5}O3S6L!s7,!#42~!#42~!#42+S6M!uu'A!vfbE!vf1!zz/!#`6$AO1!{U%3!z>~!z>v!#`6~!#`64!#8L06;Q!#8$'!#7g-6>Q!#76'!#6~-!#6\;!#DSI6E!vC+2!vC1S6NQ!#`69!#51$3Q!#4k&OQ38fEfA!#53%!#Y4'!y#-9!y#R!td+!#`6~!#`6P!#4#A!#`6D!#H4,6OQ!#GL$!#4/76LQ60!#3n~!#3n?!#`6h6P!#3nB!#3c?!z:96OQ3;!z$B<!z$~!z$~!z$%!#`6~!#`64!#4%aKQ6M!#9:D!#`6JsQ!#`6~!#`6m6Q!wNq@!wNfPQ!tdl!#`6x!#`$/i2C5HdeclpB112Ci2D4Emod!s4$Df1!#]2%5<!#Y;%!#^B%Q1;!#^#$6R!#^C+!#^k%!s?&S!#^@19!#YY$!%b-%MO4S6TQ1BO3S6U!#^F%!#aB%BQ19Q6R!$<#420Q!#SQ3!uB/!#aK$!sa$6!sd-!{q$0Q!#TUB!sq&f;!&n^%26O1S6!%'#%O1S6WQ6W!|I%O!|F&O1S6X!|}'!t>'!}4+0Q!#CH62!}%,!z5'29Q2:f6O2S6Y!sZ,4Q2<fG!#[|,6Z!|4+!#>^$!}<,1!#7<&!#[y'G!#[y'GO1O1fN!#NK+MO2S6[O1S6\f6O5Q2EfKfGQ6\O3S6]!#[v$!#O936!#O9%6\O2S6^O4S6_!#O,%O2S6!$&F&Kf6Q6^!#[v/!tN$S6a!#I1&_!#[v%!s>&bO3!#[s%!s7&c!#[s%!s5&d!#[s%!s5&e!#[s%!s5&f!#[s%!s5&g!#[s%!s5&hO8fG!#=@OS6i!#9U:S6j!#9X:S6kQ!#=IQ!z+'!#7I'!yU-!xn%0Q!s|?!sd%!#7q'!z;/7!sd&!t}<!sd'!#8L'!sd/!#8[%!u~=!sd'0Q2!#gF'!#l#2!u;+5Q2<fH!{'/l!{'NH!{'+H!{'$O!{',NO2S6!}M$nf7!{'%LfHQ6n!#VW$Gf5!{$37!{$'nO2S6oO4S6p!{$+!z}&Lf7Q6o!z}0!tH$S6q!z}'p!z}&!s>&r!z}+!s7$!zz&!s2&X!s2-Z!s2-\!s2-^!s2+O8fH!zk1S6s!znB!wS-!y]=!w9=!zC+!s[%6Z!%gZ$6tQ3n!s7$l!wY$qp-0f0Q3rQ3qQ3qi2E1ci2F1mi2G3evsn0112E00032012F12G0!#75&?S6uQ3tQ20f0O6!sf$upB212A!%cZ&pQ6tO1e!v{$W!u4'>!tW&v!tW&2>!tW0q!tZ%!tF?!tCDvO1eS6w!s8$=!s+$3f1f0O2S6x!vL%4!vL&!#\M%Q6`!{V<!yT$Mf8!#^72OO2S6y!x:%z!yn0I!yV%{!ze38Q6zO4!y{&!sK&|!y{+I!y{-I!y{-I!y{-I!y{-I!y{-I!y{&I!y{3}!y{4!ym,!y/&s!wV&~!y/'}Q!xFF~O1eQ6w!wm$>01!t&%!sL$>!s:0!%iy$>Q28Q6XQ!wZ&5!wZ07!#a%%4!sY%!wZ+2!$]@$7O1!s^'!#x;$7!s^'1!s^1!y>%4!z+&!sY&8!t912!t9:6Q6V!sY'9!sY13!sY8!u>-6!t7-!z+%9i2H7eff_ret!s7$Hf5f4f3f2!s{$6i2I1!|h%I01!#@A$H!#F~1i2J2_!%m3$J!#Ah06Q1qf;Q2!#tfd@!#<&0!#7`I@!#7`'@O1O1fG!{y,FO2S74O1S75f5!#7`$Df@Q75!#7`&!#tZ;75O2S76O4S77!#7`2Df5Q76!|p0!tH$S78!su&77!|c&!s>&9!|c+@!|c-@!|c-@!|c-@!|c-@!|c-@!|c&@!#Ug~!#Ugq!#G[/eQ6Tf0g02e7Q6RQ5nQ5j!x?$;O2S7:O3O1!$%v%C!s+$D!#IL%5<Q1B!#J1/B!#Ip$7;Q6SO2Q!#IM+m!sV$!$&E&5o!$&E1<fAf@f>!$&E+7;Q5l!#J]1>!#J]$!%':$4~!$%wHMfCfBf@O3S7<!s:'!#r1&5[Q4~O2S7=!$%c47=!#qx%>O!$%c<5[!$%cA5[O!&YJ;!t#$S7>!%,W%S7?!$RY+!sB&@!sB&!$%{-7>Q7@O3!s@,7?!$%{{!$%mE?!w[%!$RT%\O!'3I,@!#4&7!#shN2<fE!#:D,7A!{S+!#zj27!%l='!#4,&E!#4,'EO1O1fL!#4,+KO2S7CO1S7D!#4,$!#rw5!#3w'DO2S7EO4S7F!#3w2If5Q7E!#3w/!t:$S7!$\n&7F!x?&!s>&HO3!s@,!#4$$!s@&IO3!#4,%!s7&J!#40%!s5&K!#43%!s5&L!#46%!s5&M!#49%!s5&NO8fE!#om~!#omSS7O!#opA7P!z:3!x>%MfDfCfA!#}#474Q5\O2S7QO2S7RQ2f!z@$f@f?O4S7S!sV'!~,%Q!~,&?!~,'S7T!#}#574!#}#/7UQ1sf@!#}#'?!vo+4S7V!sc-!~L$74!s[%W!#}#2!y2%!tI$S7X!$[e%S7Y!~O,!sB&Z!sB&O2S7[!|Ul7A!s='!#U+5NQ6^O4S7\!#{H$7]!{E&u!s@$!#}'%GO1!sO%3fG!#}'U7!$]k5!t;$_!}28LQ!}#%!&U^%7!%dj$7b!#h+%I!sG$!},&7GQ7H!|b'`Q2~Q7I!~E&LO2S7c!yA$c!#}'%7E!#}''7JQ7KQ7LQ7MQ!|?S!#uk~!#ukGS7d!vp'!#8f'XQ7ZO3!ys+e!yUa!#6O'!w=&N!w=4!w:+7HO3S7f!s7-I!v~b!#}-~!#}-H7!&uz&7Y!vfb^!vf1!z}/!#}-$EO1!{X%3!zA~!zAwh!#}1~!#}15!#8V07RQ!#82'!#7q-7UQ!#7@'!#70-!#6N;!#LvI7!$^A<7!&TK;!#57$3Q!#4q&jQ38fIfE!#59%!#6i%!y&09!y&R!td+!#}1~!#}1P!#4&A!#Q4N!#Cy,!#Q$;7jQ2EfIfEQ7D!$8b'!#4^47fQ7I!#4E~!#4E?!#}]h7k!#4EB!#4:?!zf97jQ3;!zTB<!zT~!zT~!zT%!#}]~!#}]4!#4UaeQ7g!#9iD!|XG3>!|M&!tw/!#}]~!#}]^7!&Tws!wNekQ7!&Tw~!&TwV!#{31!#}F$K4Enoa!s4$K!#}F'68!#}F'7;Q6R!#YC1=!#Tf$!$ix%LO4S7m!#|z$7n!#|zL!#Ns3!#|zL!#OwB!#hN&?Q15Q6VQ!#|j0!#|bH!#5h,!#|b5!#|X-3Q2<fK!#Vj-o!#4q1!|7,1!#67&!#Vg$K!#Vg'KO1O1f!'x6,Q!#Ov$p!#|R$!#c]5!#|A&7pO2S7qO4S7r!#|A+7s!#:i%Of6Q7q!#Vg/!t:$S7t!#HD&r!#PW%!s>$!#Vd+r!#Vd%!s=+V!s4+!#V^%!s2&Z!s2-\!s2-^!sd,8fK!#|7P7u!#8/:S7v!#82:S7w!#3aR!#|7F!s|?!sd%!#IA'!#|75!t}=!#|7F!u~=!#|7O4Q2<fL!zb/x!zbKL!zb+L!zb$!'>Z,!'~:$7y!#|1$!#Uw5!#{{&7yO2S7zO4S7{!#^H2Pf7Q7!#u30!t7$!zE'{!z\&L!z\1{!z\&L!z\0L!z\-L!z\-L!z\-L!z\-!sd%8fL!#u'17|Q!#|$d!w&>!yN+!s[%7o!#uw$7}!#uw%7x!#uwE7}O1eQ!#sv+!t1%!#sv&7s!y+<!w>$Q!#ye4SO2!ut%~!wU0M!wU-!#y_,7~O4S80!we&M!we080!we&M!we0M!we-M!we-M!we-M!we-!sd%8fM!we281Q!#yjB7|!vq%82!vq&81!vqF82!#yjQ!#yO:!#y/:!#~[+!sV2!#xQV!#xF6!#xA@!#x;;?Q2!#k7dD!#8-0!#3dFD!#3d'DO1O1fK!zL,JO2S83O1S84!#k1C84O2S85O4S86!#3g2Hf5Q85!{80D!{8-86!{$&D!{$16!{$&D!{$0D!{$-D!{$-D!{$-D!{$-!sd%8fD!#]X~!#]Xq!#x/17mf0g02k2!#D;$Q!#w|5K!#Dg,B!#Dg'7;O2Q!#DA'1q!s%'!z8&f2!t7&S87Q!s%%!#kg'83Q6C!x2$!#4r%!#wI,0!#vn2!#e|$7DO2!#ko%!#o1$88!#vy97!'z9089!#v|57!'z9$8:!#w#27G!#Q~%S8;Q1gQ7H!s6&!#vg/G!#c`$8<!sC,8;!#vj^!%Zi72ffMQ1@Q7cO1S8=fGfFO!|p+!v9'6[Q8=!v9+FO!#z1&!#o#46!#z1/S8>Q1sfG!#o#'F!#o#+!s`-!vL$6[!sX%?!#n|8!tC$S8@fM!}e'=O2S8AO3S8B!#o/+!sM&CfMQ8AO3O2S8Df!$tI&!vz+8@Q8CO3S8E!sN&S8Ff7!sL&8Bf6!%';3!s4>!#NT^O!%,6-6Rg03fVfLQ7DfFfEO!#7a$J!za-CQ84!wN+D!wN+1!{G7!zr'8>!zZ,8?!zJ,8DQ8FO2Q8B!ykO!y];!xx5m!$$'0sfH!xu+G!xu>m!xu%G!xu36a!#ra%S8HQ1gQ6b!s6&O2S8If9!xR36aQ6bO3!s[+J!xu+8Hf7!xOz!xA37;!#CY&!#?C$S8KQ!'$U%BQ3sQ!&|H-!#?1&@S8L!xg$AQ1pQ8KO!&|~%BS8MQ89!x[9!xO+G!xO-IQ8JO2Q8!&F=A!%fc:sfI!wx+H!wx>y!wx%N!wx4qfOQ6oO3S8O!wx$r!s6&O2S8Pf:!wx4qQ6rO3S8Q!s^+R!xF+8Of8!w{l!}05Q5i!z^9!}9&8?!w>9!w2+PQ8RO2Q8O!w23!|?D!vJ%{fPQ6zO3S8S!vJ$|!s6&O2f;!vG4{Q6|O3S8T!s[+U!vm+8Sf9!vG^!v938MQ8I!ur1`Q1`f0Q8UO2Q8SO2!uX9f<!u,3!#7o$J!#7H$V!#7W%!s5$O3fQ!#Jg2P!#Jg%8WO3!uy/8VfQQ8WO3S8Xf:!u`4S8Y!uc?!uU3!uI-Q1;!x2,!uJ$f8!xl'R!ux5Q1Bf0O2Q8X!uxG7tfRQ7q!+1d$!wc@!tp@BQ1;!w</!tp+!sL%8S!tX%!%?9>f!%?8Af7Q8X!%>p,!tN3B!xd98Y!#Cy0!#LX,0!#LX&!#Ll6!sNB!s:T!t~&6Cg003]S8Z!yn%f0O2S8[Q15!x8'!$1>'cf!y}$\O!$<338\Q!#D/2!#Co-!#C_8f0O3S8]!#C^&f0!#C]&8<!s4+8]!#CN\i2L1n!ub$Li2M2nZ!s2$M!wU34Q8Z!z='!ua-!u}$^O2Q2ffLf0!#?M$!sN'!uk%^!uk'!#4Q'89Q1sfF!#5u'E!#8[38:Q20Q!v~,!#5,&8@fM!v/%_Q1gQ8C!s5%O2!#Br-8E!s<%!#B`+_!#B`Q!v,%!vp[!v_&!z}/S8`ei2N2HZ!{l$Ni2O2HY!s2$Oi2P2HX!s2$Pi2Q1!sI%Qi2R1!sH%Ri2S1!sG%S!uY$!s%$!#Kg'8`!#j]'!s+/12Q!s+$R!s+$SQ!$Cv+!#9h0!z|15u!$Jr$8aO2S8b!{$4a!#DZ%@!#DZ&S8c!$D86u!#I,0d!$D;6u!sB%e!{\48fGQ76O3S8f!{]$9!s6&O2S8g!#8N+78Q79O3!sS+hO2Q8!+^On!#@W:!{l16J!%Cy$8iO2S8jQ2ffHQ5vfBfAO4S8!'Pz'!v_%i!v_&A!v_,l!#Fl6J!v_1mQ1sfB!|@+!%Fy+4S8n!sc-!#Ax$J!s[%o!#>T25|!$yn%S8pQ1gQ5}!s6&O2S8!#Ym&B!#Ymc6!#30&!#eV6P!$Zl$!%:N/PQ6z!$<I%IO1!#?k%fIO!$<IT8r!ug,!$<I&NO3S8s!#ZJ$7]O2O2S8t!#~R%K!$=m%OQ2P!#IY$!#fK&\Q2~Q6cQ6m!xS$m!$;y%6^!%9~+dQ6eQ6fQ6gQ!$jwR!$4^~!$4^%S8u!#YJA!vH&!%s9'|Q5}O3!y9+v!y#o!#_b@!wV&N!wV4!wS+6bO3S8w!s7-c!wIb!#]j~!#]j%S8x!wIAS8!'HE&8p!w4a!{_+!{A6!$<G$!$F3/!zg~!zgVz!#a3C!tn?!s4<!#8LQ!v]$35fFfEfC!$&H'8jQ!#7j'!#7Q-8mQ!#6x'!#6h-!#6F;!$81I8r!vF+2!vF3{!|c/!#5>'1CQ!#55$3!#55'|Q38fKfG!$L=%!$4q'!y&-9!y&R!}x2!#f6-!sL,!$<G~!$<G4!#4PA!$<GN!%#0F8|Q6!$Ou&!#4X48wQ6c!#4?~!#4??!$<>h8}!#4<B!#41?!z]98|Q3;!zKB<!zK~!zK~!zK%!$<>~!$<>4!#4LavQ8y!#9`D!|OG3>!|D&!tw/!$<>~!$<>^8~!wNq@!wNf}Q!tdl!$<>\!#[e1f1Q7dQ7gQ7!'pM%Q!#P|1!#[_%=Q8ZQ!#XN76yf1O2S90!#XN490!#Lk%!%+X$9!$m^:6y!#Lk/9!so-8N!#P<26qfOf0O3S93!#g;&!#Xr,Q!s4+93!#P$\!#Uf$!#Xg76\!#Xg56yf0O2S94!#Xg$Of0f8fH!#Xg194Q9!#uM192!&Qt0!#jD4!#j4$!#Xg46{fP!u|%5!#fm&!#Xg5T!s<%!#Xg'95!#Xg~!#XgF!#WaFS9!$Af31Q!#LKC!t4%i2T6Hfixe!%B^$Tf@!$Av:!{Q;!#gg'WO2S97O1S98!{c<!sP%ZO2S99!{m%:!{m6!%iD&S!{m%;!{m:99!{m1<!#Y;599!sB%=!{}3!#j;$!t0&>fZ!y3%!$vR,!sA&@!sA%O!#~h,9>Q9@O3!s?+9?!|Hx!vw+XO2S9AO1S9B!|Z69!&#:$9C!|Z%Zf0g01S8S9Df!&0Z$:f9f8O6S9EfS!|q3CQ!v|&!|q,<Q1sQ9E!|r+S!|r49=!|r9!vq%T!vV%Ff[!vq%G!vq,!sA&H!sA%O2S9I!#~j49FQ9HO3!se'J!}C,G!}C~!}CnK!#>u'!|?BYO2S9LO1S9M!|?B\O2S9N!|?%O!|?6O!|?&U!w#%P!|?;N!|?1Q!|?7N!sB%R!|?9!t0&Sf\!we%T!xL,!sA&U!sA%O2S9V!xD-SQ9UO3!s]'WO2Q9T!|EnS9X!|H099O1S9Y!|>7N!|>%ZO2S9[Q2ff\f0Q9Df?f8!|@'O6S9\fU!|<3ZQ!vy%S9]!|?-Q!|?$\!|?+U!|?5R!|??V!vV%^f]!v:%_!vq,!sA&`!sA%O2S9a!|?6^Q9`O3!se'b!|?,!#lEfS9c!|B~!|B'd!x',!#HB'1!#H7+6!#H7+4!#H7+!#E2&!%R'$8O2S9e!sZ,5Q2<fN!#M:+S9!&D&&2Gf7!#eL2W!#{U2VO2S9g!s_%hO4S9i!#ei%S9j!#el%WQ9h!#el%PO1!s5$O3fP!#elU9!#i{'!#el&8fUO3!%Js7U!tx3TO!#}O$9lO4S9m!$Uf+9n!#PW%RfUQ9l!$AD/N!yp%o!z#&!s5&p!t;&9mQ2!&/w&!sA&q!t<&UO2S9r!|W$r!#fq%9l!#fq'!$Ag$!sY&s!$Aj%!s5&t!$Am%!s5&u!$Ap%!s5&v!$As%!s5&wO8fN!#_l~!#_lS!{<,12Tf5!#8,;!#=;$!#7s=[O2S9x!#7s$y!#7s5y!#7s%!#;t%z!#7s:x!#7s0{!#7s6x!sB%|!#7s+9IQ9JO2Q9G!#@Cw!#:i$1!#6q1x!#6q$}!#@1$[!#6n$>Q1v!%^1$9~!#@7&O6S:0fT!#6w2}Q!u}&!#6t+{Q1sQ:0!#6t'T!#6t4|!#6t29V!#6<'9W!#5}+T!#?>~!#?>k:!#5f+!z7:Y!z7B]O2S:2!z7$:3!z75:3!z7&!#9l$:4!z7::2!z70:5!z76:2!sB%6!z7-aQ9bO2Q9_!#>5n:7!#>50xO1S:8!zB6:2!zB$:9O2S::Q2ff]!zE%@Q9~!#>8&O6S:;fV!z=2:9Q!v'%S:<!z@,:5!z@$;!z@+V!z@4:6!#>6>W!w,%=f^f0O3S:>!#>6+!sA&?!sA%O2S:@!#>64:=Q:?O3!se'A!{7+:>!#>6f:B!{:~!{:'C!#>6/!#=O$1!#>'+5!#>'+!vr'!#>'$!x4$D!#>_/<fO!#>',:!&,v&2Gf8!#<12X!#<1%98O2S:FO4S:G!#=t&:H!#=t%XQ:F!#=t%QO1!s5$O3fQ!#=tU:!+I0'!#=t&9fV!#=t$6!ti3V!#=t+9r!u@%JO4S:K!#=m+:L!#=m%SfVQ:J!#=m/O!yO%M!y^&!s5&N!t4&:K!#=m+!sA&OQ9gQ1Q!s+$AQ14Q:J!#=c1!sO&P!#=c%!s5&Q!#=c%!s5&R!#=c%!s5&S!#=c%!s5&TO8fO!#=c~!#=c=!#=KB!#JV-!#JN-!#J90Q9~Q2L!#J;':U!#J;,!#J'4:U!#J'7!#Gp/!#cT>1!|`^V!|L+Q!#8t7:!#Z;B^O2S:W!#8t$X!#8t5X!#8t%!#4R%Y!#8t:W!#8t0Z!#8t6W!sB%[!#8t+:@Q:AO2Q:>!#8to\!#8t0NO1S:]!#8t6W!#8t$!u{$_Q2ff^!xp%A!xp&>f8f<O6S:`fW!#8u2^Q!v+%S:a!#8u,Z!y$$`!y$+W!#8u4[!#8u>X!w-%bf_!#86$c!#8u+!sA&d!sA%O2S:e!#8u5bQ:dO3!se'f!#8u+c!#8ugg!{;~!{;'h!#P,0!#q$2!vU'!#8j$:O2S:!%4%,7Q2<fP!#8j-j!sV'Gf9!#7#2Y!#8j&BO2S:kO4S:l!#8j'm!#8j%YQ:k!#8j%RO1!s5$O3fR!#8jV!$9S'!#8j&:fWO3Q9jO2S:o!#88%T!#Pz%!#88,P!xj%!%rz&!s5&!%s:&9i!#88+!sA&rQ97Q1Q!s+$!#Nu$h!#881!sO&!#Nu&!s5&!#Nu&!s5&!#Nu&!s5&!#Nu&!s5&wO8fP!#88~!#7x14!#5>5!#DA-!#D9-!#C|3Q2L!'>S$27O1!#D'$x!#D',!#Cs5x!#Cs7!#A`/!{i{y!{U+Q!#7~8]!#7~A_O2S:z!#7~${!#7~5{!#7~%!#3[%|!#7~:z!#7~0}!#7~6z!sB%~!#7~,eQ:fO2Q:c!#7~n;0!#7~/:2O1S;1!#7~6zf0O2S;2O2S;3Q2ff_!xv%B!xv&?!xv+8O6S;4fX!#8+1;2Q!v2%S;5!y--}Q1sQ;!,<[+X!#8+4~!#8+>Y!w4$;6f`f0O3S;7!#8++!sA&8!sA%O2S;9!#8+4;6Q;8O3!se':!#8+';7!#8+f;;!{A~!{A&;<!#8+08Q!$I|,!#7y$;O2S;=!#7y+8Q2<fQ!#7y,;!+S_&2Gf:!#7y2!$VQ%Q9MO2S;?O4S;@!$GF0ZQ;?!#7v%SO1!s5$O3!#p<$!#7vQ;A!xS,!#7v$;fXO3Q:HO2S;B!#7v%U!#J|%!#7v,Q!x\%!'I_&!s5&D!#I0&G!#7v+!sA&EQ9AQ1Q!s+$!#I0$F!#7v1!sO&F!#7v%!s5&G!#7v%!s5&H!#7v%!s5&I!#7v%!s5&JO8fQ!#7vi!#7^C!#C',!#B{-!#Bf8!}f'!s-$8O1S;KO6S;L!#Bu,!#Be4;L!#Be7!#@R~!#@R&;MQ:i!#6#&!$RP0!%6r,9Q2<fR!{?/N!{?,;!{?3[!{?'YO2S;O!$O\2[Q;O!{<&TO1!s5$O3!#_C$!{<S!+X03<fYO3Q:mO2S;Q!{<&V!#AN%!{<-R!y]%R!{<&!s5&!,5}&:l!{<,!sA&TQ9L!{<$L!{<'k!{<2!sO&U!{<&!s5&V!{<&!s5&W!{<&!s5&X!{<&!s5&YO8fR!%2}1;Z!{?D!xa$!wt-Q1!#x,9:WO1S;[!#=#AaO2S;\f!tK$]!#=#4;]!#=#%Z!u'%^!#=#9;\!#=#/;_!#=#5;!sB&`!#w{8!t0&afa!#9<$b!#9{+!sA&c!sA%O2S;d!#9s,aQ;cO3!s]'eO2Q;b!#=vof!#=v0zO1S;g!#=v5;\!#=v$hO2S;iQ2ffa!#36$D!#36%8!#36'!#3-$jfZ!#=w2hQ!w&%S;k!#3>+;_Q1sQ;j!#3>'Z!#=w3;`!#=w>[!v_%lfb!vC%!-#k,!sA&n!sA%O2S;o!#=w5lQ;nO3!se'p!#=w+m!#=wgq!#5Q~!#5Q%r!#`t8<!$,2,2S;!&qU,!%L#3\!#5@%:8O2S;t!#5@2\Q;t!#5@%UO1!s5$O3!#ZA$!#5@P!#:D0!#H<<!#E;$!~;>`O2S;u!~;%v!~;6v!~;&!#Ck%w!~;;!$ff0;x!~;7!$ff$;y!~;,;9Q;:O2Q;7!}Dpz!x6,!#54$!}<3u!}<%{O2S;|Q2ff`!}<%C!}<%Q2L!}=2}fY!}=3{Q!v+%S;~!}=-x!}=$}!}=+Y!}=5y!}=3;d!|]+;e!|F,b!|Fg<0!|F~!|F%!w0'N!s`$S<1!%Ek%;s!%EkE<1!%,]&TS<2Q!&F$%!#:Q<;\O!{9CdO2S<3!{9$<4!{95<4!{9&]!{9$<5!{9:<3!{90<6!{96<3!sB%7!#:N8!t0&8fdf!v8$9!#6R+!sA&:!sA%O!$<d,<8Q<:O3!s?+<9!$<d~4fbO2S<;O!#QD6<3!|6$<<!#{V$d!|3%G!|3'HQ1mf9f8O3S<=!|?1<>f]!|?2<<Q!w2&!|<+<6Q1sQ<>!|<+]!|<4<7!#:S>^!vd%?fe!w#%@!w#,!sA&A!sA%!$F~0!w/&?Q<AO3!sG%!},+<@!#|Tp!#:Jy<BQ2!&#R%f2f!%IQ+!#:$']!#:$&]O2!#9}+1!#IN9<Q2uf_!sY&;[O2S<C!#:G%XO1f_Q<CO3!#Vj$!#;O'<D!#:J3!#ER+!#<4%!s~$^!s~'!s\$E!s~&WO1f^Q<EO3!#Ly$!#;G+!x9$F!#3L%<D!#3LFF!%R9<!#3c$!s+$!&KS/!#<F$!%QJ1f!yK$GQ;B!vI?}fW!#T9%OQ2P!$GN$!wF&;@!#JI+!$H$$<HQ99Q1Q!s+$A!u~$?!#JI1!sO&!'ua&!s5&!'ua&!s5&!'ua&!s5&!'ua&!s5&MO8fS!#JI1<N!wgD;!&W=%<O!w5'N!w5GO!%VHP!wI%Q!&Q:$!#@9;g!#7~;<;!#7t$P!#7t5!'pm&!#E{$<Q!#7t:;!#7t0R!#7t6;!sB%S!#@/,oQ;pO2Q;m!#7'z;u!#6y8;!#6y$T!#6y$b!#6y$E!#JD%B!#6l'2HQ28!#7'$O6S<Uf[!#6u2TQ!v3&!#6u+RQ1sQ<!#xK+[!#6u4S!#6u>\!w2%Vfc!#6u$W!#6u+!sA&X!sA%!#6u7VQ<XO3!sG%!#6u+W!#6u~!#6uj!&WI&!#3U$!&Y=0<Y!#3X80O1!{f'!&YG+!{k5!#PQ-!#PI-!#P47A!xf$7!xf%f?O6S<Z!#P7,!#P#4<Z!#P#7!#Ml~!#Ml%!vQ1!&\00<[!vQ4F!vQ1!#D>:!#IY:!#ID4<!&~?$>O6S<\!#I<,!#I+4<\!#I+7!#Gh~!#Gh&!vB0!&d`0<]!ymD6Q6V!vB7!#n3,!#n'-!#mn12HQ26!y`&!vH$f=O6S<^!#mp,!#m`4<^!#m`7!#kM/!#5mF!vJc!&ab0<_!vJB!}m-!%hAg!+oK$6Q!$bw7x!$bwG!uL$!$bm=!$Y]'!$PJ`!$P@09f!#iu'!%0V8!$Mi%N!$Mi09o!#}M&mQ9p!#EJ'9mQ9qO3Q9sQ9tQ9uQ9vQ!$LGR0!$LG~!$LG8!$E?'!$=4U!$=&0:E!vmB!$:i%N!$:i0:M!#h-&KQ:N!vm+:KQ:OO3Q:PQ:QQ:RQ:SQ!$9QR0!$9Q|!$6x'!$-lJ!$-b0:j!vJC!$+{$N!$+{0:!$Ta'iQ:q!z9,iQ:rO3Q:sQ:tQ:uQ:vQ!$'cR0!$'cd!$%+'!#xr?!#xh0;>!v#B!#w+%N!#w+0;C!y='GQ;D!yK,GQ;EO3Q;FQ;GQ;HQ;IQ!#ulR0!#ulL!#s+J;N!u[C!#qK$N!#qK0;!-dx&:lQ;S!u[,lQ;TO3Q;UQ;VQ;WQ;XQ!#p37<`!u^D0!#p3/!#fy9;!'`4;!v/18Q!#]R'<B!#:@0!#Q&H!#Q#AN!#Q#3!#P|'9@!v=+;@Q<HO3Q<IQ<JQ<KQ<LQ!#P#8aQ!#P#B<`!#P#%b!#P#&a!#P#Fb!#P#W!#GaD!#DXD!#A^D!#>\~!#>\Tz!#>\~!#>\U!$eq'!$d|5!%C~$NO1!s8$O3!$c8~!$c8e!#=oa!$Q}'!$Q75!v$%OO1!s8$O3!$OU~!$OUM!#=&V!$Bp'!$B\5!u]%!$l[/!$@z~!$@z2!#<=K!$44'!$3x5!u:%!$Wy/!$2>v!#;P?!$,f'!$,R5!tn%!$G}/!#7L1cQ!$'pJ!#c8O!tG%!$8N/!tG2d!#8mDc!#8m%e!#8m&d!#8mFe!#8m~!#8m~!#8mzO6!%|y+!y@%35fEfDfB!%>P+bQ2ffGQ75fAf@O4S<!$x-&8c!#TE+8dQ1sfA!#TD'!'2z+4S<!&k;&8e!sW-!&X\&A!#8~+!%PmN!s1+2Q2<!&/f,2S<!-At&!%`D6OQ6o!$%L2OQ6o!#m'%HO1!%|R%!%;,$!}c=!wr$!$%L3!}j&2!}j1S<!&gp;!%`j&MO3S<j!$'Z7MQ8AO4S<k!&v5$<lO2O2S<mQ38fJfF!sF&!uD&}fJ!s7$Q!%Ry'FO1!&1C%fF!#40AQ!#EC0!u6+!#9;i!%RyWh!y=:!xk+!yHL<h!wf202!#J&01CQ<mQ2EfJfFQ8=!y8+N!vr-2PQ8!#pz&<k!&5D$<n!#q#%!&5{$<o!#pe%!s5&p!#pe%!s5&q!#pe%!s5&r!#pe%!s5&s!#pe%!s5&tO8!w|D!s4-!%T$~!%T$H<u!x#'f!~>V!|6:<mQ3;!{RB<!{R~!{R~!{R%!%T$~!%T$4!#8-3!#7x:!#7_8!}HA!%jmN!}H-!#TL81CQ!#5k$2Q!#5M$!}F:<n!}I,<oO3Q<pQ<qQ<rQ<sQ!|S~!|S4!&IZh!v~D!#5SF3>!v~&!uP/!%W}~!%W}^<v!{Kq@!{Ke<uQ!tdl!~>O!#FW%wQ!&@<-<w!&@<'!#F#82!#DO&!&O[%!sL1f0f2O2!sL$K!#FY,!'I,%!sR46!sR&D!#GA3!#pF&!&2m&1!$$P';!$%,$!-A-2!&#a6!sV+3xQ!,cM2!#LM+!&R>$!#Es&3x!v6&x!v61x!v6+!t`4B!t`RB!t`G!wD7!v&9;Q1!v&O1xQ!/#x?e!&B'%5!#H1'!#4}+!&L>'!ux7!tVNB!tVG!ux?C!vg,!-{y'3v!s_Dg03h8f8f7f6!#L/$Q!/mP$O7!ty1g03iOf9!sP/f2O8!tn1!{@-F!s+$:i2U3off!s3$Ui2V2fd!s2$Vi2W5flags!s5$Wi2X4pro!'Yi$Xi2Y3len!s3$Yi2Z4addr!s4$Zo").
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
  ltac2:(KReplay.run1z (kr_t_Nodes ()) [] "##R<p%1p'2g03jUS10g01IMS11g01a>S12Q11g0000S13g01TnS14O1Q10p-0f4g018gS15Q!s%4g012oS16g007_S17g00MCS18g031DS19g008VS1:g001SS1;g0021S1<Q!s%1g002VS1=O1O1O1S1>!s/%O1S1?f0O2O1g00YPS1@O3S1AQ16Q16i201ni212fdi224bufsi234pathi243bufi255counti263reqi274codei284addri293leni2:4proti2;5flagsn01120000;20121122101233!s3%412510121!sC&60010127101264012812912:12!se$81293!s<,g01i=S1Bf5f4f3f2f1O5Q10!w1&0Q!w+7!uf$!ul&!tj~:Q1Bf1f7f6f5f4O5g007DS1Cg03kgS1Df8f6O2Q1CQ17Q13Q14O1f5g00SHS1E!s5$O3!sB%g000Pg0010S1FQ1?!x/$BYO2S1GO1S1Hg03m:S1If7O1Q1EQ!s=%JO3O2O2i2<1HpB112<i2=2Hn!s2$=f6g003]S1K!tL$3Q1FQ1;Q!yD'S1LO1!vL$Bg020d!vz$2f:f9f8f7O5g019`S1M!u7$Df;f9!uC48Q!u>1HQ1If:O1Q!th'f1O2S1NpB012<!s+$=!s+$2!s+$1f1f0O2Q1L!tU'3n4f1O1f8!vt%O5Q!tN+9f7!tN46!tN78!tN-S1O!tQ%P!tQ43f0O1Q1K!s%'!tO&oF!y|&3f<f;f:f9!tS/=f;!tS4:!tS7<!u{2!tM45!s+$4!u~&2!v$$3!tW-40X!v$3!u:51!u:/!s^&1j!x73Q!wG66!wG1!sb%1KV!{2%f3!uk/7f5!uk44!uk76!uk>!tq/3<!xS6Of0!vE67!uX+6!sb%4NS1Q!se3KQ11Q12!s+$!to%!t}$BQ1Qf4O1!x@%f0O5Q17g03>FS1Rg045`S1SQ1:Q1?f5O2S1Tf3f4O3g03FMS1U!vg%S1VO3pB1000S1W!ud$RQ!s^+4O2S1Xf2f3O3Q1U!vo%S1YO3!tN&5O1!#4h+S1Z!sp%Q1Z!sp36O2S1[f4f5!sp%3f!{#$\!tK'g046e!sq'f0O5f1n20010!s#$!#5;$000i2>3evs!v\$>i2?3mo'!s3$?i2@3eff!s3$@i2A2mo!s2$A!y$%!ve9WpB112>!s+$?!s+$@!s+$A!s+$6f0f3!z$'f1O6!uK33O2S1]f9f:!uK%8f7O2O3g048>Q1Xf:f;!sc$0O6pB212<i2B2H0!s2$B!zt5!}j2KQ1A!y,%9YS1^!w-+4f>f=f<f;!y3&!s%+!uU47Q18Q19Q1XO1Q!#;u$_!yR'^!yy+4!#9r-7Q1Rg03iOS1`!u\&9O2S1a!s3&8O2S1b!s3&7O2S1cQ1[!s6%g00jmQ1=O!yn$d!s;+B;O2S1e!xk$8Q!xb,S1f!vp'`Q1bQ!sq&TQ1dQ1e!zl$8Q1V!z'&^!wN&6O4!#;u&O5S1g!z1'g!sr-!tl$:O2Q1a!t#'!sy$5f6O8Q1U!~c$2!z:-:k!v,'!zB-9f1n211!zB$1!zB,pB!s+&!yP$0!yP$0!yP$!z,+;!s+$:!s+$9!s+$8!wqB_Q1f!t\%!zQ@;!s+$:!s+$9!s+$8f0!u,+@f?!y2$2f1O:!v,-!vs%XQ1]!u~&?f@!u~%>f=!zp&<E!wF-X!sN&@fA!sy$3f0O<!{%%!z{:!uh6!vf+4!ul'!#5<%=aS1h!#7n4!v8:!zm%hf5f4O2!#5C/!zi$4?3S1i!u/%!yI$4Q!#5%-j!u}'i!uO%f2f3O4Q!#4q'h!{i$2!#4s-k!yh'k!sb-cQ!#4l%4Q!#4c/@;!yI06!#4e8!yC@!y72!uw4j!y$@!xt,4f!#=l'f1O7!u3-XQ1]f;f<O4Q1Uf:f9!xb&AW!v3&<f=!s_$0O7!xT@!xH'!#<G%K!xG2C5S1l!#?H6K!xLBl!#E<%3!xN6DGS1m!zZ+!xQ$5!xQ0n!u`'m!z}+!xT$5!xT,l!#5A%3!xV/o!xV'o!sg-b!xY-5!xY1EU!~~27!~~<!x[=!~r;!v74n!xd@!~`3!te%!#8f%f1O8!uI-!~Y&f=f>O5Q1Uf<f;!xo&G3!vQ,>f?!se$0O8!xr@!~B1!#Cb%!#KO%10;21!#KO%112331!#KO+1121!sC&601111271112641!#KO/!s4&3!s<,!z+%!tV4!w$;0o").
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
