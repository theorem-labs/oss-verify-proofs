(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the section takes the run's whole launch input; argv's strings are read from the top of the start block, just under the stack's end, instead of right after the auxv; hs_argv_ok looks for the argv words at addresses that move with the auxv's CONFIG_RSEQ-dependent size; the proofs follow bzip2_compress_target's port of this file; launch_auxv / vdso_text_base at the entry's stack pointer (LPS b84e73ef); taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/A/HandoffArgv.v, 160 lines within its lines 17-398. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/A/HandoffArgv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 149 of its 358 lines of code are new or changed and 143 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs StackLayout.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound AxSymRun3
  AsanPlanCore AsanPlan AsanPlanSound CatExec FileSim RefLayout AsanInit AgentLib StepTac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Frame Mem Arr RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import RT_iface D_defs. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import HandoffKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_HandoffArgv () := KReplay.lz_vm "#$1PI47Corelib4Init9Datatypes3nat00C!sE15Peano2ltC!s];6length!s}<4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A;HandoffArgv4Argv7ha_lens!ux25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!ul>Z02!s`<6of_nat!sd@1C4ELinuxProcessSemantics?!s<25State<sp_window_loC!wv@;bv_unsigned!t3\hiC9!wP]3Lib3Mem8bytes_at!ssc6ImageA5asegs!ss_1A:!y:&Kit2mH!sr_2AS7CatExec<cat_argv_ptr!w;K;StackLayout6ed_top!~$<3ap!sC-5Lists7ListDef3nthK!~AA1!sFB2!yiA7Z_to_bv!{X<3add!sC=mul!sC=sub!x?a8RT_iface:USTACK_TOP!#3rF1!#3rq6ha_bsb!xlK3RunAentry_stack_image!zNb8AsanInit3inp!w:<4of_N!wX=pow!#6-72eq00I!#5'>0!{aW?block_head_size!#4bP7kb_rseq!tHW=!tH%pad_len!shWClaunch_string_bytes!ymvucp!y/cPropExecCtotal_ar!t|&_nat!#3_:6firstn!uGvend!s|vto!{Z=6modulo!#?Fuhead!#7^13Nat3add!#6t;3nat!#AH-!sE71C!};78eq_ind_rK!}Y;1C4!uz&9micromega;ZifyClasses7rew_iff!sMB5mkrel!tR87iff_sym!w334Znat5Nat2Z7inj!t3F6mkapp!#B$+5!sn$8PeanoNa!vf+!t7C!#9t>2lt!se>6inj_!sH@9is_nonneg!t1<>pow_po!sN'!#6;74True!#ED=:pow!t6'!vR59SatDivModCZ_mod!sP&!t?9!y^,:comparison!tI>7!sL%eI!tF5:ZM!w},!s\$!|B$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#OI<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#6E<!ur%!#Fz<6option!xV8!t32!tVF5!wi<8B!v7&!sH6!zv-CZ!sT$Checker_sou!xF?bool!#TF-!sF81!t@A=!t@0C!{6<4find!#7qA;!#9M%_rev!#:X8!sC%fl!soB3inj!sI68ZifyInst7Inj_Z_Z!#:^Dapp!#3YJ4!xN>3Pol!y\/!#Fw53!{4I!{~F4!#QHbFileSim@read!#QI$cstr_kK!#G}O6VaSize02I!|KC0!#Epj3rd!#HRW<!#MU$to_mem!#J[Qin!vA$!s\Uenvp!s\Q9in_execfn!#4>C1!vqk8wrap!v5$!swjDrdn_!s{$!w;%above!|rK5!sOK7!#:+E5!sJF!#7[E7!#J/^2AS=AsanPlanSound3APS6cs_isp!#Twj5SINV0!stlargH0!zwQ:vm_init_s!{XR8m_vmmaps!w&t2uE!szb8!sz'2AP5e_sp!v3R9alloc_top!#Q~u!t\$!#<056!#Ob$!~'k7rdn_ext!u8r8ha_block!#cS<orb!#\P8or!#Fh,4Bool!s'$<orb_true!#Pa$!#A%:andb!#]m<le!sC?tbK!t`;2!t`6=and!ta,!sa83and01!#W7<leb_le!sF>tb_lt!#??H5!x2r:ha_visibl!#bp_6Common!#=y0!#l+j:rdn_AS_Lib!szl<rdn!#^V%at!#d39x!#SQ=3op!#\q<=mod_pos_boun!#WW<7div_mod!~a83not!tL=div!#?C;!#Ub-2!zo8!#WI$1!#qbb9LiaTuning9zify_don!#>a6!#T_:3!#=oE7!wa85False!#RJ7!#>416!}+=to!#d@>5skipn!#`|6mi!s=8su!#3{=min!sC>ax!sC+!#^U6!sc6!#^U2!tb$!v&4!#M_'@!#zE$_!ui%_eq!t>@!u@6!t>-;inj_sub_!u,/!uJ38max_spec!sH>in!sH$!xsF6!uR+!wj%4List<!$%$$_!wn&!sG5=!sG&!#iQ$!#ds9x!#S?,!t'/!s[%!t'&!#Gykead_at_offset!#re%!#w5?6bv_ad!#}sK6BvBase;!xZ&word!uT7@!uT&!v?&le!|s3!$,E%!#cL5!#e#3e!#s,=N00!uUA5bv_eq!#FqcgentLib7u64_lit!#S^bStepTac<word_add!#3,$!zd4!#W%-9and_morph".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Definition hs_argv_ok (rz : Z) (ch : acs) : bool :=
  (existsb (kentry_eqb (KWord (SA e_sp0 8) 8 (e_str0 rz))) (kn ch)
   && (existsb (kentry_eqb (kw_argv1 (e_str1 rz))) (kn ch) || existsb (kentry_eqb (kw_argv1 (e_argv1w rz))) (kn ch)
       || match xhi (kn ch) (EVar V_ARGC) with Some h => Z.leb h 1 | None => false end))%bool.

Fixpoint ev_only (e : expr) : bool :=
  match e with
  | ELit _ | EVar _ => true
  | EAlu _ a b | EAluw _ a b | EMd _ a b | EMdw _ a b => (ev_only a && ev_only b)%bool
  | EExt _ _ _ a => ev_only a
  | EBlob _ _ _ _ => false
  end.

Lemma edenot_agree_ev : forall b E E' e, (forall n, (n < b)%nat -> ev E n = ev E' n) ->
  expr_vars_lt b e = true -> ev_only e = true -> edenot E e = edenot E' e.
Proof.
  intros b E E' e Hv. induction e; cbn [expr_vars_lt edenot ev_only]; intros H Ho;
    repeat match goal with
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
      end;
    try reflexivity;
    try (rewrite IHe1, IHe2 by assumption; reflexivity);
    try (rewrite IHe by assumption; reflexivity);
    try discriminate.
  apply Nat.ltb_lt in H. apply Hv. exact H.
Qed.

Lemma e_sp0_vars : expr_vars_lt NX0 e_sp0 = true /\ ev_only e_sp0 = true.
Proof. split; reflexivity. Qed.
Lemma e_str0_vars : forall b : bool, expr_vars_lt NX0 (e_str0 (rseq_z b)) = true /\ ev_only (e_str0 (rseq_z b)) = true.
Proof. intros []; split; reflexivity. Qed.
Lemma e_str1_vars : forall b : bool, expr_vars_lt NX0 (e_str1 (rseq_z b)) = true /\ ev_only (e_str1 (rseq_z b)) = true.
Proof. intros []; split; reflexivity. Qed.

(* 727: the three expressions take the rseq constant; the core builds them with its normalising constructors
   (mkAlu: a linear normal form that reads the constant's VALUE), so the facts are stated at the two values
   rseq_z b, the only ones the Section uses, and checked by computation at each *)


(* 727: the exec name has one byte or more (from valid_execfn, a conjunct of valid_launch) *)

Lemma argc_vars : expr_vars_lt NX0 (EVar V_ARGC) = true /\ ev_only (EVar V_ARGC) = true.
Proof. split; reflexivity. Qed.
Lemma ha_execfn_len : forall fn, valid_execfn fn -> (1 <= length fn)%nat.
Proof.
  intros fn [[H _]|[(ds & -> & _)|(ds & rest & -> & _)]].
  - lia.
  - rewrite length_app. unfold dev_fd_prefix. cbn [length]. lia.
  - rewrite length_app. unfold dev_fd_prefix. cbn [length]. lia.
Qed.
Lemma tab_firstn_1 : forall l : list (list byte), (1 < length l)%nat ->
  total_arg_bytes_nat (firstn 1 l) = (length (nth 0 l []) + 1)%nat.
Proof.
  intros [|a0 rest] H; [cbn in H; lia|].
  change (firstn 1 (a0 :: rest)) with [a0]. change (nth 0 (a0 :: rest) []) with a0.
  rewrite total_arg_bytes_cons. change (total_arg_bytes_nat []) with 0%nat. lia.
Qed.

Local Instance ha_fx : PropExec.FPState := PropExec.fx0.

Section Argv.
Variables (A : atable) (nx0 : nat) (LIMIT : Z) (FS0 : Fs.Fs).
Variables (ph : PhdrInfo) (apc : N) (sp : word) (rdraw : EntryDraw) (brk0 mbase : word) (argv envp : list (list byte))
  (fs : Fs.Fs) (stdin : InputStream) (uid gid hw : word) (groups : list word) (net : NetQueue) (nof sigm : word)
  (abt : bool) (urnd : InputStream) (kb : KernelBuild) (efn : list byte) (sigdef : bool).
#[local] Notation INP := (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv argv.
Hypothesis Hve : valid_envp envp.
Hypothesis Hfit : entry_stack_fits sp argv envp.
Hypothesis Hvl : valid_launch INP.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) INP.
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.

#[local] Notation RZ := (rseq_z (kb_rseq kb)).
#[local] Notation ENTW := (Z_to_bv 64 (Z.of_N apc)).
#[local] Notation SINV := (SINV0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
#[local] Notation argH := (argH0 sp rdraw argv envp kb efn).
#[local] Notation E0 := (AsanInit.E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn).
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation utop := (bv_unsigned (ed_top rdraw)).
#[local] Notation CHEAD := (Z.of_nat (block_head_size (kb_rseq kb) argv envp)).
#[local] Notation WPAD := (Z.of_nat (block_pad_len (kb_rseq kb) sp (ed_top rdraw) argv envp efn)).
#[local] Notation LSTR := (Z.of_nat (launch_string_bytes argv envp efn)).

Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.
Hypothesis HT : hs_argv_ok RZ ch = true.

#[local] Notation m := (mH FULL model A').

Let dHS : nat -> option acs := fun _ => None.
Let dXN : nat -> list expr -> acs -> option acs := fun _ _ _ => None.
Let dXE : nat -> list expr -> acs -> option (Z * list spiece * acs) := fun _ _ _ => None.
Let dXB : nat -> list expr -> acs -> option (acs * acs) := fun _ _ _ => None.

Lemma ha_argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Proof. intros E1 a H. exact (argH0_high apc sp rdraw argv envp Hsp Hva kb efn E1 a H). Qed.

Lemma ha_vars : forall e, expr_vars_lt NX0 e = true -> ev_only e = true -> edenot E e = edenot E0 e.
Proof.
  intros e H1 H2. destruct (APS.co_sinv _ _ _ _ _ _ _ _ _ _ _ _ HC) as [Hv _].
  exact (edenot_agree_ev NX0 E E0 e Hv H1 H2).
Qed.

Lemma ha_u : forall e, expr_vars_lt NX0 e = true -> ev_only e = true -> APS.uE E e = APS.uE E0 e.
Proof. intros e H1 H2. unfold APS.uE. rewrite (ha_vars e H1 H2). reflexivity. Qed.

Lemma ha_block : forall a : word, argH E a = true -> FULL a = wrap_mem INP mbase ph ENTW sp rdraw a.
Proof. intros a Ha. destruct (APS.co_sinv _ _ _ _ _ _ _ _ _ _ _ _ HC) as [_ Hm]. exact (Hm a Ha). Qed.

Lemma ha_visible : forall a : word, alloc_top (m_vmmaps model) <= bv_unsigned a < 2 ^ 47 -> m a = FULL a.
Proof.
  intros a [Ha1 Ha2]. unfold mH, mrestrict.
  assert (Hh : HID A' model a = false).
  { unfold HID, mkH. apply orb_false_iff. split; [|apply Z.leb_gt; exact Ha2].
    destruct (page_in_ranges (page_base a) (m_vm_lazy model)) eqn:Hl; [|reflexivity]. exfalso.
    destruct (APS.page_in_ranges_in dHS dXN dXE dXB O a _ Hl) as (iv & Hin & Hr).
    pose proof (proj1 (Forall_forall _ _) (APS.co_lazyb _ _ _ _ _ _ _ _ _ _ _ _ HC) iv Hin) as [L1 L2]. lia. }
  rewrite Hh. reflexivity.
Qed.

Lemma ha_sp0 : APS.uE E e_sp0 = usp.
Proof.
  rewrite (ha_u e_sp0 (proj1 e_sp0_vars) (proj2 e_sp0_vars)).
  exact (u_e_sp0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit
           nof sigm abt urnd kb efn sigdef Hlau).
Qed.

Lemma ha_argc : APS.uE E (EVar V_ARGC) = Z.of_nat (length argv).
Proof.
  rewrite (ha_u (EVar V_ARGC) (proj1 argc_vars) (proj2 argc_vars)).
  destruct (uE0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit
              nof sigm abt urnd kb efn sigdef Hlau) as (_ & _ & U & _). exact U.
Qed.

Lemma ha_lens : 1 <= Z.of_nat (length argv) <= 1024 /\ 0 <= Z.of_nat (length envp) <= 256
  /\ sp_window_lo <= usp <= sp_window_hi.
Proof.
  pose proof (len_av apc sp rdraw argv envp Hva kb efn). pose proof (len_ev apc sp rdraw argv envp Hve kb efn).
  destruct Hsp as (H1 & H2 & _). repeat split; assumption || lia.
Qed.
Lemma ha_ucp : forall k, (k < length argv)%nat ->
  bv_unsigned (cat_argv_ptr (ed_top rdraw) argv envp efn k)
  = usp + CHEAD + WPAD + Z.of_nat (total_arg_bytes_nat (firstn k argv)).
Proof.
  intros k Hk. pose proof Hsp as (Hlo & Hhi & _).
  pose proof (u_cat_argv_ptr Sv48 INP mbase ph ENTW sp brk0 rdraw Hvl Hlau Hlo Hhi k Hk) as Up.
  change (in_argv INP) with argv in Up. change (in_envp INP) with envp in Up. change (in_execfn INP) with efn in Up.
  change (kb_rseq (in_kernel INP)) with (kb_rseq kb) in Up.
  rewrite Up. unfold cat_string_off. lia.
Qed.

(* 727: the pointer of argv string k, in the core's layout terms (RefLayout's u_cat_argv_ptr at this input) *)
Lemma ha_ptr0 : edenot E (e_str0 RZ) = cat_argv_ptr (ed_top rdraw) argv envp efn 0.
Proof.
  destruct ha_lens as (L1 & L2 & S1 & S2).
  rewrite (ha_vars (e_str0 RZ) (proj1 (e_str0_vars (kb_rseq kb))) (proj2 (e_str0_vars (kb_rseq kb)))).
  apply bv_eq. rewrite (ha_ucp 0%nat ltac:(lia)).
  pose proof (u_e_str0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit
                nof sigm abt urnd kb efn sigdef Hlau) as U. unfold APS.uE in U. rewrite U.
  replace (total_arg_bytes_nat (firstn 0 argv)) with 0%nat by reflexivity. lia.
Qed.

Lemma ha_ptr1 : (1 < length argv)%nat -> edenot E (e_str1 RZ) = cat_argv_ptr (ed_top rdraw) argv envp efn 1.
Proof.
  intros Hk. destruct ha_lens as (L1 & L2 & S1 & S2).
  rewrite (ha_vars (e_str1 RZ) (proj1 (e_str1_vars (kb_rseq kb))) (proj2 (e_str1_vars (kb_rseq kb)))).
  apply bv_eq. rewrite (ha_ucp 1%nat Hk).
  pose proof (u_e_str1 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit
                nof sigm abt urnd kb efn sigdef Hvl Hlau) as U. unfold APS.uE in U. rewrite U.
  rewrite (tab_firstn_1 argv Hk). lia.
Qed.

Lemma ha_word1 : (1 < length argv)%nat ->
  exists v, In (KWord (SA e_sp0 16) 8 v) (kn ch) /\ edenot E v = cat_argv_ptr (ed_top rdraw) argv envp efn 1.
Proof.
  intros Hk. unfold hs_argv_ok in HT. apply andb_prop in HT as [_ H2].
  apply orb_prop in H2 as [H2|H2]; [apply orb_prop in H2 as [H2|H2]|].
  - apply existsb_exists in H2 as (K & Hin & Heq). apply APS.kentry_eqb_eq in Heq. subst K.
    exists (e_str1 RZ). split; [exact Hin | exact (ha_ptr1 Hk)].
  - apply existsb_exists in H2 as (K & Hin & Heq). apply APS.kentry_eqb_eq in Heq. subst K.
    exists (e_argv1w RZ). split; [exact Hin|]. rewrite <- (ha_ptr1 Hk).
    unfold e_argv1w. cbn [edenot]. apply bv_eq.
    pose proof ha_argc as U. unfold APS.uE in U. cbn [edenot] in U.
    rewrite u_mul64, u_sltu64, u64_lit, U by lia.
    replace (1 <? Z.of_nat (length argv)) with true by (symmetry; apply Z.ltb_lt; lia).
    pose proof (u64_range (edenot E (e_str1 RZ))). rewrite Z.mul_1_l, Z.mod_small by lia. reflexivity.
  - exfalso. destruct (xhi (kn ch) (EVar V_ARGC)) as [h|] eqn:Hx; [|discriminate]. apply Z.leb_le in H2.
    pose proof (xhi_sound asegs E _ (kn ch) (EVar V_ARGC) h (APS.co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) Hx) as Hb.
    pose proof ha_argc as U. unfold APS.uE in U. rewrite U in Hb. lia.
Qed.

Lemma tab_firstn_S : forall k (l : list (list byte)), (k < length l)%nat ->
  (total_arg_bytes_nat (firstn k l) + length (nth k l []) + 1 <= total_arg_bytes_nat l)%nat.
Proof.
  induction k as [|k IH]; intros l Hk; destruct l as [|s0 rest]; cbn [length] in Hk; try lia.
  - cbn [firstn nth]. rewrite total_arg_bytes_cons. change (total_arg_bytes_nat []) with 0%nat. lia.
  - cbn [firstn nth]. rewrite !total_arg_bytes_cons. specialize (IH rest ltac:(lia)). lia.
Qed.


(* 727: the image from sp is head ++ pad ++ strings ++ 8 zero bytes and ends at the stack top *)

(* 727: the stack top is at most 2^47 and page-aligned (from entry_launch_ok_va), and the strings end 8 below it *)


(* 727: the address after string k's NUL: the exec name (one byte or more) and its NUL stand above it, then 8 bytes *)
Lemma ha_bsb : usp + Z.of_nat (length (entry_stack_image INP mbase ph ENTW sp rdraw)) <= 2 ^ 47
  /\ Z.of_nat (length (entry_stack_image INP mbase ph ENTW sp rdraw)) = CHEAD + WPAD + LSTR + 8.
Proof.
  split.
  - exact (usp_fit ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hlau).
  - exact (length_bsb_sum ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn
             sigdef Hlau).
Qed.
Lemma ha_top : utop <= 2 ^ 47 /\ utop mod 4096 = 0 /\ usp + CHEAD + WPAD + LSTR + 8 = utop.
Proof.
  pose proof Hlau as [(Hpg & Hle & _) _]. unfold va_stack_top, sp_window_hi in Hle. unfold page_size in Hpg.
  split; [lia | split; [exact Hpg|]].
  exact (str0_hi apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hlau).
Qed.
Lemma ha_head : 8 * Z.of_nat (length argv) + 8 * Z.of_nat (length envp) + 472 <= CHEAD.
Proof.
  pose proof (chead_eq apc sp rdraw argv envp kb efn) as C.
  assert (Hrz : 0 <= rseq_z (kb_rseq kb)) by (destruct (kb_rseq kb); vm_compute; discriminate).
  lia.
Qed.
Lemma ha_end : forall k, (k < length argv)%nat ->
  bv_unsigned (cat_argv_ptr (ed_top rdraw) argv envp efn k) + Z.of_nat (length (nth k argv [])) + 1 <= utop - 10.
Proof.
  intros k Hk. rewrite (ha_ucp k Hk). pose proof ha_top as (_ & _ & SH).
  unfold launch_string_bytes in SH. rewrite !length_flatten_strings in SH.
  pose proof (tab_firstn_S k argv Hk) as T.
  pose proof Hvl as [Hx _]. change (in_execfn INP) with efn in Hx.
  pose proof (ha_execfn_len efn Hx) as Le. lia.
Qed.

Lemma ha_str : forall k, (k < length argv)%nat ->
  bytes_at asegs m (bv_unsigned (cat_argv_ptr (ed_top rdraw) argv envp efn k)) (nth k argv [] ++ [Z_to_bv 8 0])
  /\ usp + 8 + 8 * Z.of_nat (length argv) <= bv_unsigned (cat_argv_ptr (ed_top rdraw) argv envp efn k)
  /\ bv_unsigned (cat_argv_ptr (ed_top rdraw) argv envp efn k) + Z.of_nat (length (nth k argv [])) + 1 <= USTACK_TOP - 10.
Proof.
  ltac2:(KReplay.run1z (kr_t_HandoffArgv ()) [] "#&=qp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000OS11f!s0$gS12g001GS13g001gS14g002JS15g002hS16Q!s%$g003MS17O1O1S18O1S19O1S1:O1S1;O1S1<p,4argvO2S1=O2g0042g005IS1>Q1>g005dS1?g006@S1@Q17O1g006^S1AQ1=O1S1BO2Q1?Q1BQ1@Q!tH'!s%1!tC$C!tT%D!s,%E!s,%FO1S1GO2S1HO2S1IQ!tE$Q!t@$7>S1JQ1AQ12Q!tw$envpO2S1KO1S1LO2S1M!tH$L!tH$EO1O2O2S1N!sh,\S1Og008WS1PQ15Q1DO1S1Qp,2s!sp$RO2S1S!sk$Rg009AS1TO2S1UO2S1VO2S1WO2!su$IQ1W!v/%:<S1Xg00;IS1Yg00<VS1Zp,4FULLp,5modelp,2A'O3S1[Q1PQ1Qg00=bS1\g00?6S1]p,5rdrawO1!wF&!uT&p,3efnf3O5O2S1^g00@1S1_Q1;g00@NS1`Q1<f3!s[&g00@jS1aQ!x:%bO4S1cg00AJS1d!sZ%AjS1eQ1:Q1JO2Q1bO3S1fO3O4!vB+BPS1gQ1gQ1R!ve$!wr$h!xy$BmS1iQ1hQ1BO2S1jO2S1kQ1^!x_&!s\%^!wh';Q1cO2O1O2Q!y?&!sk$CJS1lg00Cg!y6%g00E9S1m!y/$!zX&nO1S1oO1S1!w\$qO2O2O2f0!w=+Q1NQ1V!s/$XQ1YQ!vv'Q1\Q!vlD7!vl%rQ!vg$Q!vb%7!sQ&Q!vU%sQ!v5/Q1kQ1r!u]0r!u]-s!u]3Q!u%/!tx+SQ1U!u%Z;!u%%t!u%0;!u%1u!u%5t!u%0t!u%-u!u%@SQ1Ug00E^!sr'!x|%!sd&g00G4g00H2!tz32fsp,5stdinp,3uidp,3gidp,2hwp,6groupsp,3netp,3nofp,4sigmp,3abtp,4urndp,2kb!un%p,6sigdefO@S1vp,5mbasep,2phQ1e!|V%I>p,3apcO1O2S1w!~%$!vl+6S1xO2S1yO1S1z!z>$I\S1{!#4I&!z-&|!s6$m!s%'!z=$}!sA%~O1S20O2S21O2S22g00J9S23g00JSS24Q1z!v~'gQ1Ag00K1g00L5S25!u@$!x@3O3S26O1S27!sU%LkQ!sP-2sp!x|DO6S28O1S29O2!sj%Mm!sN83S2:O1S2;O2Q1hO2O3S2<!#4n$22Q2<!zKZ@!zK$2=!zK0@!zK02>!zK42=!zK/2=!zK,2>!zK?!tx$g00O5fCfBO2Q23Q24!t}NCO5O2!wj-RQ27O2Q29O2S2?!v_%PKS2@g00QgS2AQ1<fC!#;N&3O1O1O2O3g00RFfDfC!|b0!tTLD!tT%!}7+!vS$D!vS/!u{5l!t-'!t'-O2S2BQ1pO2!{4$S\!w$&2BQ!z`%C!xM$3Q24g00U2Q2!#<v-F!{;$2DO1S2EO2S2FQ1JO3S2G!vu'!wd%?Q!yK+Q2BO3S2HO2S2I!yS&CQ2I!ySZG!yS%J!yS0G!yS1K!yS5J!yS0J!yS-K!yS@!tx'2GQ2H!u%ZK!u%%L!u%0K!u%1M!u%5L!u%0L!u%-M!u%@GQ2Hg00UR!y}-jQ!#<g%LO2S2N!sb&!#B-'!#4e$!s/+7!zr$1S2O!s/%!s5'PO2!{b%!ulGOO5Q14Q1QO1S2Qg00ViS2R!z}0P!z}1g00W@S2Sg00W_S2T!uP%0Q1z!zK%X>S2U!y{&!}/$Q2@Q!|}%R!|}2!sL$?!}k01jO2S2VQ2NO2S2WQ2PO2S2Xf0O2i201zpB0120g00X\S2YQ10Q!t|2R!t|1Q2SQ!tr%S2Z!#3]$10f1Q2ZO3S2[eQ2[Q2Y!tW$zO2S2\!|0%f1Q1zO3S2]eQ2]g00Y6S2^!sd&3!tB3T!tB1S2_!tE/`O3!},'Af3O1!u`$AQ2_O1S2a!y5,S2bO3S2cg00Y]S2d!uS$4!tB%O1!sY$3Q24O1!w4$0g00ZB!t#,1!sI$f0O1!t=%10f1f0O3g00Z_!s1$2O3i211y!va$1i221x!s1$2S2ef3!tk'!v'&!s3$O2Q2`Q2bg00[BS2f!tG%!tf'4!x^%[hS2!uG$!s%&gg00\HS2hQ2_Q2a!sw&2a!wR,!ui'!t:'!uw,iOBO<f1O4Q2cQ2^Q11fUQ!#Kh%\kS2jQ1AfUO1!#Eq$2kQ!vD+1!v?%jg00]GS2lfU!sQ'!uG+U!zh%=Q1B!s;'!sl$mO<fTO4Q2kg00]iS2nQ!#=Q$o!z[$J!|[$S2pQ2nfWO1!s;&1AfW!v@%n!xz0X!#380qO2S2r!s\-Q2rO1S2s!s`&yO1S2t!sD'!zA$uQ2nQ!#=i$v!tP';O2S2w!s?$8O1S2x!s?'9O2S2yQ2nf;!ti/;!ti'!}2+]!}2-S2z!t`0z!u?+=O1S2{!sA'!v=$|!s?$KO1S2}Q1Mg00^NS2~Q1|Q20O2S30Q2j!sU$|O2S3!s~'20O2!s?&21O2pB1000S3!s/+3!t3'!s\$4g00_6S35g00_RS36!t,%f1O3pB0000i232Ha!zn$3S37Q34Q35!t9'!t-+pB1!sF$8g00`6Q2BQ2EO2S39!sP'!#Ql&J!s?$!s1'F!sf-!tk$:f2Q2Yg00`gg00aM!tw'O2Q31eS3;O1S3<Q32!{o+!s%,1dg00anS3=g00bZS3>g00cFS3?!|>%coS3@!sR$S!s%'TO1O1S3AO1S3BO2S3CQ!sT$Q!sO%3AO2S3D!s:0!#3f+3E!s9'TO2S3FO3S3GO3S3H!~[$dXS3IO2Q1aQ3=O1O3S3JQ13!s3$g00eDS3K!s}$K!tm%ebS3LQ24f4O2S3Mf2Q!s5%6O2S3NO4f1!sQ%!s=&5O2S3Of3g00f@S3PQ24O1O4O4g00f^S3Q!s7$g00g<S3Rg00g`S3S!s;'hKS3Tg00hjS3UQ3Ug00iJS3Vg00ijS3WQ!sQ&Q3TQ!sG$Q!sB$jNS3X!t}%k9S3!~&%JO2S3Zg00k\S3[g00lCS3\!sA$6!#;v+S3]O2S3^!to$lfS3_O7g00mFS3`Q3UO1Q3R!tD7Q!t[9Q!tV$Q3ZQ3[Q!t<&nO2S3aO4Q3_O7Q!s}^g00mhS3b!t0$b!s7%nKS3c!s7$!ul%hO2S3dQ!u_,!#6H$3eO3S3fQ!sR&!sG+m!sG+gO3S3hO3!so&2PO2S3iO3!u?-8O2S3j!u?4!v#@b!s+4!sr%7O2S3kQ3fO3S3lQ!tH%!t='!s[5kQ3jO3Q3aO3Q3^O3!tS&O8O8O8g00nn!tS,VO2S3mg00oPf0!}o&10BS3ng010bS3o!#>6$!s6$1Bf0f!}~$oO3dg011n!tn$Jf1O3O4S3pi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<Q!#3\5?Q1J!||%qQ3q!s6$!#Aj$iQ1hf3O2S3r!s3&!}p$sO2!xC$f5!#Ew-1gf3Q!sB$!sQ%5O2!sN&!sG-f6O2f7O2f8O2!#5p0!#6d,7!s+$8!s+$9!s+$:!s+$;!s+$<f0!#D$/e!#9t-3tO1S3uQ29Q27Q1LQ1BQ1Rf7f9fFO9i2=7__arith!w$$=i2>7__sat11!s7$>i2?6!s7$9!s6$?i2@!sG&0!s7$@!sM'A5cstr8!s5$Ai2B!s5$7!s5$Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$3!s5$Fi2G!s5$2!s5$Gi2H!s5$!tm%Hi2I!s5$!t[%Ii2J4cstr!s4$Ji2K3Hk!sA%Ki2L6heq_n!s6%Li2M!s6$LB!s6$Mi2N5!sF$!s5$N!#L;$f2O2S3vf>O6Q1?Q2XQ3vO2Q!#G37S!#G3;3w!#G3'2Q3wO3S3xeQ3xQ!#G$'2!#G$$3yeQ3yg012MS3z!y`'!tW$!zL${!xV$!tE1U!#A:/3|O2S3}!tK/~O1S40O2S41Q1l!#Iq$f3O2Q1pO2S42!zq+3{!#GT%3}O1S43!#D[,44O2S45Q!sT$2d!|6,24f0!#FW$!s4%Q24g0138Q1?!#G-$S46O!}f%!s+%2S47Q41Q45Q2f!}27g!sz/!s19!sJ$!s%$Y!t>&V!tI+49Q1g!#HQ%4O2i2O1m!s]$Oi2P1n!s1$PS48Q3{Q3{!#Er%3{O2Q40Q4!sh$]S49!#HF-!#H;%!tZ:0!#Fs+0O1O2!u\':Q3~Q44Q!#I@6Q!#I;0Q2hQ3}Q43!sq&43!#I66iOBS4;O<OBQ42Q42!sS'2O2O<Q!#MG'4Q3~O3S4<!#Ku+4O1Q44O3S4=Q!#LY>2ef!sV+!uK+4O1O2!uB&4;!#JP%4=!#JP%VQ1=!#ER%AfV!#JK&4>!#JK4Q2lfV!sL'!t++V!#JF-mO<fUO4Q4>Q2oQ!#I{$X!#H8-X!#I{6Y!{g04?O2S4@!#HA-4@O1S4AO2Q2tQ2uQ2}Q1MQ2{Q2|Q2vQ2wQ2xQ!#IN$>!t</>!#IN3`!#6X-4B!t30B!vF%0Q33Q37Q38Q39Q3:Q!#F9:!yq&dQ3=Q3>!#EF$g015BS4C!s1&k!s-%6L!}=+DQ3CO3!#Es&!#E|&!sW$Q4DQ3EO3Q3FO3S4EO3S4FO3Q!#Eg0!#Ed&Q!#E_,Q!#EP$!s1%Nf8Q!#E0,f!sP2Of8!#Ec%8O2S4GO4f3!#Ez/7O2S4H!sk1O4Q!#Er%!#CwXb!s+:g!#BH,8!v?%IO3!s;'oO2S4J!s6,}O2S4KO3Q3dO3g016jS4L!sh,3]!sh%M!#D{e!#B>3eO3S4N!#Dv&!#6U+OO3S4PQ3[g017QS4QQ24Q4M!sO'pO2S4R!#Bp'S4S!tdajQ4L!vg64IQ!vG$!v<+!#E]Vk!s/'eQ4OO3O3S4TQ3[Q!uJ%!wx,jO3Q!uJ-!#E<$Q3mQ3!#Cz$!#>D$!#>Y$!#C%$7!s+$8!s+$9!s+$:!s+$;!s+$<i2Q4__x!sL%Qi2R4__x!sT%RQ!}-;!#eq-!#Bh$2f4O2S4Uf5O2f6O!#f$$f7O3!#CW'f1f2O!#bA,S4VQ1lf8!#ga%!#=a%5!sy,6!#C_&!#mA%!sp%f3Q1gf!xu-O!#hf$gf5!tF%p!#D8\!s+$Q!s+$Rf0Q2BQ2;!#D%$fD!#sv-!#69%f!#@A0O1!#?S%FO2fHfQfSO;!wN$=!s+$>!s+$?!s+$@!s8-A!s+$!#A}$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$LO!xd%M!s+$N!#A//3O2S4WQ1Af!#f`%!#@Q&1!vJ+S4XeQ4Xg0184g019LQ1YQ!#u33!#tv&4brk0!#f$&fTp,4HlaufSO<Q23g01:CS4YQ1<O1S4Zg01:eS4[Q1Yg01<!#sU&xO2S4\!#fs2g01=2Q1vO1S4]g01=h!s3$g01>^!s0$fTO5!#cV3Q4]!#:Y%^!#Dd-O4g01?VS4_Q1<!#jF%4^!#j2$2O3Q2UQ4ZQ!th$Q4\f5Q3~O4Q4ZQ23Q4Zf0Q!s_/!t9%V!x]/!sp+i2S1o!|=$Sf0Q!ua'@8S4`!vc=!#x['4a!tI&S4bg01AI!wB@!w;&5Q3~!#Gk%3~O2Q4<eS4cQ4<!#G8+4!#G8$4deS4eQ4d!#@o+6!v`3W!#>?0fO2S4g!#G$,4hO3S4i!#AF+6O!#g>&4gO1S4j!~2/kO3S4l!#A^B6!sn'!#@X'6!z\$4hQ4k!#CzJ4gQ4j!#CM&j!#Cz;m!#BS$S4nQ4lQ2^!|,08O2S4o!tl$RQ2r!um/pO1S4qO2S4r!|D,!#3h&S4s!#Io'4o!t_$s!u}/tO2Q4sO2S4u!#Ig=47Q4r!si&!s@-4tO1S4vO2!#IZ_48Q4o!t$$!v@%oO2Q4qQ4vQ!#HnM4:Q4pQ4t!wZK2rQ2s!#jf&s!wZ:!#HS$sQ4!sP'4sO2O<f4O4S4wQ4u!#GD%Y!#GD-Y!#GD'x!#GD8Y!sL'!yj+YO!#GD1XO4S4yQ4x!#GG+[!#F1-[!x'%z!#GJ2\!#pC14{O1S4|!#F=,!s7$}O2S4~!#GMDA!tB/A!tB$50!#GP/c!#GP-51O1S52!t<,51!sZ%3!#GV:p-0!yH1!#GM2BfS54!s1%CO!sH$hO2S55!#GF7!sP$Q55!#GF+O3!#G@N!#FH&f1!#Fc%3O2S56O4S57!#FX`!#cQ$!#a,&S58!#ELl!#Bt'hO3!#by,jO3S59!#aG-e!#FoHg01D8S5:!teU4O!t6$g!t6&g01D\S5;!sX7f6O6!#ENKk!u50!#DwXi2T4__p!#WB$T!z54?Q1J!x\%<!#D5'Q1gf1Q3rO2Q!#a/+2O2!$$6&!#3-$f4!#Du&?f3f4!#CWSTf0Q1H!#`?&PQ1Qf!zm$Rf:fFfdO!#_O$!#Bw}i2U5Hend!#^m$U!s+$L!s+$!#C+&!#=H$!#=4$!#]D17O2S5=Q1AQ4hO1S5>O2S5?Q1{Q!$8#%DO1S5@O2S5A!#9}'5=Q4kO2S5BQ!s<$!#9m?5?Q5B!#9Ub5=Q5=!#6m%5=O2Q5>Q4k!#9URh!sZ$mO<OBQ5AQ5A!sx'AO2S5CO<Q!#=P$!#8h$!#7e54zQ4|Q!#6wJ50Q52Q!#6:1!#xr$!vp%DQ!#xg'5@!#9u%J!t\$!#vq%5E!s/'F!#x&%!#xR$5@!#xR+!uV$3S5G!#xL/!sk,!zc$3S5H!#7]+5Ef5Q3;O1S5I!#XB/!#7d+H!#6s1S5J!#6v2LQ24f2O2!#Vx2!#7'$f3Q56!#Vs$!#V^+S5K!#7,_4M!#T0$E@S5L!t;$!#<o$|O2S5MQ15Q1~!t|%N!#7P'O!#7PB!#TZ-!tK@TQ3[Q!tF%5MQ1QO3S5P!#5',!#5%LS5Q!w;-?f2!$9v$5R!|B$VQ1lf3!#D'$5SO2S5T!}/%f2!#QL%!#D+'5UO2!xZ1!#4]7S5V!#Ps$!#Pe1l!#Pe2S5W!~w&LO2S5XfSfWO!u=%=i2V!#mg%!#l_$V!s+$!#5%5i2W!sO&!#ly$W!sU-!#Q9d!#57%!#Q?0O;O6!#Mf$Q4b!#Mg/3|!#MV'g01EcQ1Yp,1Ap,3nx0p,5LIMITg01G;p,2ph!$G6$!#Ls/!#Q?+!#M?%!vQ$!$I-~!$I-%Fg01HIS5Y!t]3!tN1!s_'O6p,3FS0p,1Ep,2chp,1R!$SR4HCO=!$@u'!x[%g01IWg01JPS5Z!sQ'!$9C$S5[g01KGp,1Eg01L[O2S5\O3S5]!#<5&OQ5[!#8i$5[Q1TO2O2S5^!#<U$5]Q5^!t9%g01MlQ!t-1S5_Q1l!$S4&6!s%B2D!$=%-!$=3,5`O1S5aO2S5bO3S5cf0!tH'U!}d$\!|y$!ug%lf0Q1i!$>R&GO2!s'$O2S5dQ5bO!#z5$0S5e!sc&1RQ5eQ!#sO7[!#H{15f!#O<,5g!#sR':Q5gO3S5heQ5h!#S@+:!#S@$5ieQ5i!#S=+<!t53]!t53j!t5/k!$;O-<!#S7'5jO1S5l!#32-mO3S5n!#S7B<!sn'!#LK'<O1O2Q5kQ5m!#N[J5jQ5l!#<L&l!#N[;f1O4Q5n!#NC%^!#NC-^!#NC&5o!#NC8^!sL'!tv+^!#NC2]O4Q5o!#=Y+`!#L|-`O!#na5a!w13p!#mQ-5p!sZ%!#>;BF!t6/FO!#n[2h!#N1/q!t00qO!#n[A!#=$%!#<{+LQ24f!s[$!#<G&!#:c?!#fc$k!#K/&!#K5'!vc%GO2S5rO3Q5rO3O3Q4L!sX-!x<%aO2O3S5s!#KS'!#;;>Q!}-+5d!}1%!sf%!#:A$f0Q1RO!#~_$!#c@~B!#G835\g01NdO6Q5[f1O6Q5cei2X2_H!u-$Xi2Y2I!#K2$Y!#zB$n200100001012!s/$00i2Z1a!sx$ZQ5cg01P:S5t!#`|,af7Q4h!#`|,!s?&1[f8f7O4S5uf0!#3y%Sg01PV!s]$hQ1[!sc%!#3}$4hO2Q4ieQ4i!#3D+6!#3D%veQ5v!#IM29O2S5w!|;$RQ4@!#36-xO1S5yO2S5zQ!#IJ-wQ1gQ4A!#37-{O2S5|!#IZFzQ5|!#IZcwQ5w!#3:&wO2Q5yQ5{!#IZQ5xQ5{!#`eK@Q4!#Iz&!#ym$!#`e65}!#JO,5C!#}Y-8Q5xO3S5~!#7$+8O1Q5{O3S60!#6hB8!sV'!#4p'8!#6h$!u:$5}!#5v%60!#b%2:O2S6!st%!#8x0Z!#4m16!$-[-63O1S6!s=$5!#bE+8!#bE&66!xz+6!#9;&62O1S67!y&-68O2Q66O2S69!y&A65!sq&!s@-68O1S6:!#bMd61!t$$!vV$61O2Q64Q6:!yBR63Q68!yBK62Q67!t@'7!#bM>66Q66!sP'6O2O<f6O4Q69!#;,%[!#;,-[!#;,&6;!#;,8[!sL'!y;+[!#;,2ZO4Q6;!#;,+]!#9u-]!#;,6^!y>3<!#9{-6<O1S6=!#;0FC!t9/C!t9'3t!s=+3u!#:m15DQ5FQ5GQ!#QG0Q!#Q@$5QQ!#Kq9n!#uX9NO2fUfY!#Kk&!s+$!#K`;!s+$!#KU~!#KU%Q2Q!#GD%4o!tv&0O2S6>!xf%6>Q4r!#z$$UQ4Y!$sy$6?!#Hz%f1O1Q6?Q23Q6?f0Q!#r<Df2O7!#9<,Qff1Q3nQ3n!#I^%3ng01S>S6@!#:j$Q3oO3g01S[S6A!sG%f!s;%S6B!s6&1!s6&CO2S6D!#Pg$Q6AQ6C!sG&0!sG&E!#Fe$3nQ6@f2!#?p$oO3!#W_%6FQ6D!sF,3!$DT'!sF%g01T5!tc%f0!#<Q'00120!#<Q&[2b!$6i$[i2\2b!#='$\!uV&6FpB112[!s+$\f!sv$US6Gg01U3S6H!}s$V!}Z$!z\$S6IQ3vO2g01UPS6JQ3v!sI$W!#KG+3]O1S6K!#Lm%6LO2O2S6MQ6GQ6HQ2?!$>W$!sa%2B!sD%Ng01Um!u]'M!uW$!s4'N!s4%!wV1Q6G!wQ-Q1>Q6BQ!w2%O!w2&1>Q6CQ!v}/G!v}6PQ6O!sF,!v}6VG!v}?!vw%!vq1P!vq1!ul&4WO2S6QQ6JQ4W!uo$S6Rg01VhS6S!tP'Q!up0R!s4&!#72$!up+H!up0?!uK%S6T!un&46!sO,!uf5UQ6T!sF,!uf6WC!ufDO!s+$P!tg&6U!u`$O!s+$Pf0Q2?!}i&4O2S6V!#Oa+4{!#<<-WO!#OE&;Q6WO3S6XeS6YQ6X!#C&+;!#C&$6ZeS6[Q6Z!#>x+=Q2RQ6<!sw/\!#O/-=O1Q1gQ6=!#<j-]O3S6^!#?=B=!sf'!#9$'=O1O2Q6\Q6]!#;5K<Q6!#eG&!#8Y$!#O#;S6_Q6^!#:{%_!#:{-_!#:{'`!#:{8_!sL'!ty+_!#:{2^O4S6aQ6`!#:~+a!#9k-a!v9%b!#;%2b!#;%2cO1S6d!#;+,!${<$6e!#;+DG!t?/G!s]%f!#O9/i!#O9-6gO1S6h!t9-g!sZ%i!#vDJ!|A&!#vJ/Q3CQ!$=~K!#e`/4Q3NO4!#uv2!#f'1!$>5'6!$=gn!$Z`,6KO2S6!#v@'6k!#enB!#tpWK!#wN/Q!#tk98!#tk0!#hXVK!$<P24NQ3gO3S6lQ6j!$<HQ6l!u,0!$;qd!s+$T!ym93q!#@&$f5f4!$W9$Q!#P`'!$;j+3O2S6m!sH'!$;c-3!#5o$n!$<-&!#hI1!$:_NTf!$i]$PQ1QfGO2S6o!#LT+OO2S6pQ1AfNO!$<'%!$XJ,o!}$-O1Q6pQ6o!$XJ&Rf5fFf[O:!vO$!#VX~!#VX3O3i2]1!sQ%]Q!#;A2J!#;A-2j!#;A&q!#;A%2j!sF&!sU+!#;G4rQ6q!sF,!#;G6c!#;GRr!#;G16VQ2BQ!#:i$!#:U$!#80$!#7,56bQ6dQ!#6BJ6fQ6hQ!#5]O3J!#57>!#4b&5!#51,5!#s~$2!#5815Q3M!$LV&!sR'!#52`!$Jn$CO2S6s!~k-!#h:$!z{$t!$GG$!$K,H!#5E9!#4p97O6!$&SBg01XCS6u!tg&6jQ6s!$H\+!$Lel6jQ6tO3!ub$!$I~,e!$Is-!$+WK6u!$+Wb!#5],!#5W73Q24f4Q5UO3Q1>f6!}+$!#5-$5!%+w$!#5A+4!$ff$!#B`&Q5SO2Q2j!$+VW;!#5H'1?!#4]$O2!#53%!#RJ2o!#RJ36p!}I$of@fFfZO!$ey$!#5/~!#5/5!s-$]O4!s0+3!s0'!#4>&@!#M;%6I!#7i%1O2S6!#ME%6vQ!#Mc$!#M`+!sA-!#M`$!#4z%e!sw&!#uPJp,1Ef1O8!sc%O2Q!%Iz8f1O4g01Xjf1!#rw&!{#$!#;T$0!$fp%jQ3vQ21!$NY$0120!#Iw%5xO2Q5~eS6wQ5~!#IZ+8!#IZ%xeS6yQ6xQ2^Q5h!#I@+:O!#qI'fO1S6z!#IH-{O3S6|!#IHB:!sn'!#GM':!zM%gQ6!#csK5fQ6z!#IH&z!#IHA}Q6|!#IH%\!#IH-\!#IH'~!#IH8\!sL'!ty+\!#IH2[O4S70Q6~!#9A+^!#H/-^!v9$71!#IH2_!#IH172O1S7!%%$'AQ72!s`%4!#:+DD!t?/D!s]%5!#IH/f!#IH-76O1S77!t9-6!sZ%8!$a>S!#IN5!%$F1!s%'3BO1S79O1S7:O1S7;O1S7<O1S7!#O6$!sd/7=!s73<!s73:O2Q4E!$AH$!#Jd'!tX77;!sa39!s7,C!$BQ,F!ss2!#KY&!#K[@!$2[,9O2!$2>-f9!#Ko'!#=Q/9Q4G!$c%6Mf9Q4H!s^%!#>H&9!#L+P!#KLD!#LNE4I!#=yI!#MBK19O2S7>!s}g!#@&-4MQ4OO3S7?!#?z`!#NAF!$EC+!uk@eQ!#@/'4K!#@/m6tQ3[Q!$7m+7@!#@~k4KQ4M!#@~36tQ4RO3S7A!w|g!#Pm4!$I]'7>O3Q4IO3!#Pu7!wxW5s!wxT!vw+!#C+&!s$,!#QmcQ!s+$Ri2^4__x!sL%^Q!#6N=!%'?%Jf4O2S7BQ7B!#_e+gf9!#<^+!#e@$1?f8f5!#CO$5Q1gf8f<!#D#'f<Q21!#D1-:f<!#D1/1lf=!$g-0;!#S=+7f9O2f:O2!sx$!t<&!$ga$5aO2f9!tD%9!#?F'!#Dp5!s+A!$g?O!s+$^f0Q1AfKO1Q2BQ5W!#SL/l!#SL05X!#SI&PQ1QfDO2!#SS$7f>f@fCfSfWfXO!#E0$!$'7~!$'75_f2O6O2O6i2_2H!%GJ$_!s+$2O7!$=H/4f!$=H%S7Cf1!$=n+!$&X&7f6O4Q7CO3Q!$'3$5u!$d|:4?!sq$S7D!$-3$!$di$g01ZD!$'M/7Eg01[T!s:/!tF+7E!sy02q!$fX+6S!%Rq+5wQ7D!%Qz-5wO2S7F!zH+Q5w!$$3$!zJ-qO2S7GO2g01\h!tL+9Q7DQ!#E|$!#Eh$!#CU+!$#',<O2S7HQ1AQ6WO1S7IO2S7J!#~W+:O!#~W%7K!{v+7HQ1gQ4}!#FA,7LO2Q7KO2S7M!#~O@7J!si&!s@-7LO1S7NO!#~Oc7H!t$$YQ24Q7HO2Q7IQ7N!#~ORWQ7L!$+kK{Q4}!$+k&}O!#~O=7KQ7K!tj'KO2O<f8O4S7OQ7M!#H3%]!#H3-]!#H3&7P!#H38]!sL'!#H3']!#H32\O4S7QQ7P!#H3+_!#Fr-_!x'%R!#H32`!#H32SO1S7T!#Fx,S!s`%U!#H3DE!t?/E!s]%V!#H3/g!#H3/!zE$X!t9-W!sZ%Y!$##M!#8f/!#\&9!#E,%!#E=24!#[h,!sU64!#\F$4!#E7-!#\/`eQ4LQ!#BjK!#@Pm3k!#@P0!#@B5!#@'?NQ3[Q!$Qq/!#>5T!wp0!#<7$1!$QY%!#=E-?f4!#=#-4U!#<y05!#<y&1?Q6n!$R$6!#;}=!$,>7p!$,>4AfOO!$,E&PO2fDfWf[O!%@@$!$,G~!$,G?!s+$!#;d%f0O7Q6SQ7FQ7G!#8H5!#St571Q73Q!#S1J75Q77Q!#RLI!#Pc1!$kZ+DO3Q3G!#tp<!$k&D!$jUnlQ!$j<0g!{jP!|]23dO3Q3f!sq2!{~d!$h[3!%J>$!#^h%!$hb'3!#F/-!%mP%3rO2!#c+5!{o;1LQ5X!%Ii%:fIO!%HO$!#Cj~!#Cj4!zw6OQ7MQ!#:f57RQ7TQ!#9{J7VQ7XQ!#9>1!z}8!$c+,!$bID!$aQmP!#jW,!#=j$!$WvE!s%J5`!$XE8!s$?S7ZO2!%6|2!{1M!vo-RQ!$b\&Q6m!#7c/Q7Z!%4q8!zb2!#7M7m!$=e9MO2fTfX!$=e/!z~}!$p;67GeO4O4i2`3RD'!s;$`!s+%i2a4His!v`%ai2b2R!t?%b!s+%i2c4Hend!s4$ci2d3Hlo!s3$di2e2!%Q6%e!s+$Pi2f1!sp%fi2g2H!%TE$gi2h2T!#Kp$hi2i2T!#i;$i!$Q;'110!$Q;0!sF$]i2j2T!$;b$j!sR?2!sR$k2H!tU%ki2l2U!tV%li2m2F!t>%mi2n2F!sv%n!sv'1!sv9Zi2o2S!s^%oi2p2S!s^%p!$S?<!u&'q2L!s^%q!sREr2L!s~%r!t^Es2Hk!sR$si2t1!s1%to").
Qed.

Lemma ha_slack : forall k, (k < length argv)%nat ->
  exists slack, bytes_at asegs m (bv_unsigned (cat_argv_ptr (ed_top rdraw) argv envp efn k) + Z.of_nat (length (nth k argv [])) + 1) slack
    /\ (- (bv_unsigned (cat_argv_ptr (ed_top rdraw) argv envp efn k) + Z.of_nat (length (nth k argv [])) + 1)) mod 8 <= Z.of_nat (length slack)
    /\ bv_unsigned (cat_argv_ptr (ed_top rdraw) argv envp efn k) + Z.of_nat (length (nth k argv [])) + 1 + Z.of_nat (length slack) <= USTACK_TOP - 8.
Proof.
  intros k Hk. destruct ha_lens as (L1 & L2 & S1 & S2). destruct ha_bsb as (F1 & F2).
  pose proof (ha_ucp k Hk) as Up.
  pose proof (ha_end k Hk) as He. pose proof ha_top as (T1 & T2 & T3).
  unfold sp_window_lo, sp_window_hi in S1, S2.
  set (bsb := entry_stack_image INP mbase ph ENTW sp rdraw) in *.
  set (LB := Z.of_nat (length bsb)) in *.
  set (off := (block_head_size (kb_rseq kb) argv envp + block_pad_len (kb_rseq kb) sp (ed_top rdraw) argv envp efn
               + total_arg_bytes_nat (firstn k argv) + length (nth k argv []) + 1)%nat).
  set (q := bv_unsigned (cat_argv_ptr (ed_top rdraw) argv envp efn k) + Z.of_nat (length (nth k argv [])) + 1).
  assert (Hq : q = usp + Z.of_nat off) by (unfold q, off; rewrite Up; lia).
  set (r := (- q) mod 8).
  assert (Hr : 0 <= r < 8) by (unfold r; apply Z.mod_pos_bound; lia).
  assert (HLB : usp + LB = utop) by lia.

  assert (Hend : q + r <= usp + LB - 8).
  { assert (BE8 : (usp + LB) mod 8 = 0).
    { rewrite HLB. clear - T2. Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
    assert (Hqe : q <= usp + LB - 10) by (unfold q; lia).
    unfold r. Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  set (slack := firstn (Z.to_nat r) (skipn off bsb)).
  assert (Hsl : length slack = Z.to_nat r).
  { unfold slack. rewrite firstn_length, skipn_length. rewrite Hq in Hend. lia. }
  exists slack. split; [|split; [rewrite Hsl; lia | rewrite Hsl; unfold USTACK_TOP; lia]].
  assert (Hsplit : bsb = firstn off bsb ++ slack ++ skipn (Z.to_nat r) (skipn off bsb)).
  { unfold slack. rewrite firstn_skipn. rewrite firstn_skipn. reflexivity. }
  pose proof (read_at_offset_image asegs INP mbase ph ENTW sp rdraw (firstn off bsb) slack (skipn (Z.to_nat r) (skipn off bsb))
                (Z.to_nat r) Hsplit Hsl ltac:(clear - F1; unfold LB, bsb in F1; lia)) as RD.
  rewrite firstn_length_le in RD by (rewrite Hq in Hend; lia).
  assert (Hw : (sp + nat_to_word off)%bv = Z_to_bv 64 q).
  { apply bv_eq. rewrite word_add_nat, u64_lit by lia. rewrite u64_lit by lia. lia. }
  rewrite Hw in RD.
  rewrite <- (rdn_wrap_stack_above asegs INP mbase ph ENTW sp rdraw (Z_to_bv 64 q) (Z.to_nat r)) in RD
    by (rewrite u64_lit by lia; lia).
  assert (Hisp : alloc_top (m_vmmaps model) = usp - 8388608).
  { destruct (APS.cs_isp _ _ _ _ _ _ _ _ _ _ _ _ HC) as [I1 _]. unfold alloc_top, stack_max_size. rewrite I1, ha_sp0. lia. }
  assert (RD' : AS_rdn asegs m (Z_to_bv 64 q) (Z.to_nat r) = Some slack).
  { rewrite <- RD. apply rdn_ext; [rewrite u64_lit by lia; lia|]. intros x Hx. rewrite u64_lit in Hx by lia.
    rewrite (ha_visible x) by (rewrite Hisp; lia).
    apply ha_block. unfold argH0. cbv beta zeta. apply orb_true_iff. right. apply andb_true_iff.
    split; [apply Z.leb_le | apply Z.ltb_lt]; rewrite Hq in Hx; unfold off in Hx; lia. }
  rewrite rdn_AS_Lib in RD'.
  pose proof (rdn_bytes_at asegs m (Z.to_nat r) (Z_to_bv 64 q) slack ltac:(rewrite u64_lit by lia; lia) RD') as B.
  rewrite u64_lit in B by lia. exact B.
Qed.

Lemma ha_word0 : In (KWord (SA e_sp0 8) 8 (e_str0 RZ)) (kn ch).
Proof.
  unfold hs_argv_ok in HT. apply andb_prop in HT as [H1 _]. apply existsb_exists in H1 as (K & Hin & Heq).
  apply APS.kentry_eqb_eq in Heq. subst K. exact Hin.
Qed.

Lemma ha_kw : forall o v, In (KWord (SA e_sp0 o) 8 v) (kn ch) -> 0 <= o <= 16 ->
  bytes_at asegs m (usp + o) (le8 (edenot E v)).
Proof.
  intros o v Hin Ho. destruct ha_lens as (L1 & L2 & S1 & S2).
  pose proof (hk_kword asegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok ha_argH_high E ch R FULL model HC A' HA'
                (SA e_sp0 o) 8 v Hin) as K.
  pose proof ha_sp0 as U. unfold APS.uE in U. unfold AX2S.estart in K. cbn [a_base a_off] in K. rewrite U in K.
  apply K. destruct ha_bsb as (F1 & F2).
  pose proof (chead_range apc sp rdraw argv envp Hva Hve kb efn) as (Cs & _). lia.
Qed.

Lemma ha_wr : forall a bs, bytes_at asegs m a bs -> CEIL <= a -> a + Z.of_nat (length bs) <= 2 ^ 47 ->
  wr_at asegs m a (Z.of_nat (length bs)).
Proof.
  intros a bs (B1 & B2 & B3) Ha Hb. split; [lia|]. split; [lia|]. intros i Hi.
  assert (Hi' : (Z.to_nat i < length bs)%nat) by lia.
  pose proof (B3 (Z.to_nat i) Hi') as Hr. rewrite Z2Nat.id in Hr by lia.
  destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:Hn; [|apply nth_error_None in Hn; lia].
  pose proof HULL_ok as (H0 & H1 & H2 & H3).
  assert (Hseg : find_segment asegs (bv_unsigned (wa (a + i))) 1 = None).
  { apply SEGS_in_hull. unfold APS.in_hull. rewrite wa_unsigned by lia. apply andb_false_iff. right. apply Z.ltb_ge.
    unfold KHI, CEIL in *. lia. }
  unfold mrd in Hr. unfold wview. destruct (m (wa (a + i))) as [b'|] eqn:Hm; [discriminate|].
  exfalso. unfold PropExec.seg_rom, memory_read in Hr. cbn [Z.of_N] in Hr. rewrite Hseg in Hr. discriminate.
Qed.

Theorem hi_argv : argv_rep argv m (usp + 8).
Proof.
  destruct ha_lens as (L1 & L2 & S1 & S2). destruct ha_bsb as (F1 & F2).
  pose proof (chead_range apc sp rdraw argv envp Hva Hve kb efn) as (Cs & _).
  unfold sp_window_lo, sp_window_hi, CEIL in *.
  pose proof (ha_kw 8 (e_str0 RZ) ha_word0 ltac:(lia)) as K0. rewrite ha_ptr0 in K0.
  unfold argv_rep.
  destruct (Nat.ltb_spec 1 (length argv)) as [H2|H1].
  - destruct (ha_word1 H2) as (v & Hin & Hv).
    pose proof (ha_kw 16 v Hin ltac:(lia)) as K1. rewrite Hv in K1.
    exists [cat_argv_ptr (ed_top rdraw) argv envp efn 0; cat_argv_ptr (ed_top rdraw) argv envp efn 1].
    assert (B : bytes_at asegs m (usp + 8) (le8 (cat_argv_ptr (ed_top rdraw) argv envp efn 0) ++ le8 (cat_argv_ptr (ed_top rdraw) argv envp efn 1))).
    { apply bytes_at_app. split; [exact K0|]. rewrite length_le8. replace (usp + 8 + Z.of_nat 8) with (usp + 16) by lia. exact K1. }
    split; [|split; [|split]].
    + unfold u64arr. cbn [u64s]. rewrite app_nil_r. split; [exact B|].
      pose proof (ha_wr _ _ B ltac:(unfold CEIL; lia) ltac:(rewrite length_app, !length_le8; lia)) as W.
      rewrite length_app, !length_le8 in W. cbn [length]. exact W.
    + cbn [length]. lia.
    + intros i s0 p Hs Hp. destruct i as [|[|i]]; cbn [nth_error] in Hp; [| |destruct i; discriminate].
      * injection Hp as <-. rewrite <- (nth_error_nth argv 0 [] Hs). exact (ha_str 0 ltac:(lia)).
      * injection Hp as <-. rewrite <- (nth_error_nth argv 1 [] Hs). exact (ha_str 1 H2).
    + intros i s0 p Hs Hp. destruct i as [|[|i]]; cbn [nth_error] in Hp; [| |destruct i; discriminate].
      * injection Hp as <-. rewrite <- (nth_error_nth argv 0 [] Hs). exact (ha_slack 0 ltac:(lia)).
      * injection Hp as <-. rewrite <- (nth_error_nth argv 1 [] Hs). exact (ha_slack 1 H2).
  - exists [cat_argv_ptr (ed_top rdraw) argv envp efn 0].
    split; [|split; [|split]].
    + unfold u64arr. cbn [u64s]. rewrite app_nil_r. split; [exact K0|].
      pose proof (ha_wr _ _ K0 ltac:(unfold CEIL; lia) ltac:(rewrite length_le8; lia)) as W.
      rewrite length_le8 in W. cbn [length]. exact W.
    + cbn [length]. lia.
    + intros i s0 p Hs Hp. destruct i as [|i]; cbn [nth_error] in Hp; [|destruct i; discriminate].
      injection Hp as <-. rewrite <- (nth_error_nth argv 0 [] Hs). exact (ha_str 0 ltac:(lia)).
    + intros i s0 p Hs Hp. destruct i as [|i]; cbn [nth_error] in Hp; [|destruct i; discriminate].
      injection Hp as <-. rewrite <- (nth_error_nth argv 0 [] Hs). exact (ha_slack 0 ltac:(lia)).
Qed.

End Argv.
