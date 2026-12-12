(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/plain_halts_any_exit/RefLayout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 76 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import NArith ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec CatExec SeqExec StepTac ArgvEnv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefLayout () := KReplay.lz_vm "##f4C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2AS9RefLayout6!s,%@bsb_random_splitI47Corelib4Init5Logic2ex00!s@29Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!u;83and!u<4!uV'q00C!uV;3appC4ELinuxProcessSemantics?!s<2;Stack!vz%?at!vy'bytes!sjW9ed!sj&!wE<3nat!u4>6length!sF23Nat3sub!uNXblock_head_size!sjK5State7kb_rseq!s\Q9in_kernel!t<Rin_argv!s\UenvpK!w:@2!sEA1!vzW=!yJ,ptrC!|a@6bv_add!t5K6BvBase;nat_to_wordI!}F=Z00C56Stdlib6ZArith6BinInt1Z6modulo!sF=of_nat!~L>Z!~#?1Z01!}]3Peano2le!{O4!{/$add!|,<6option00C9!#69_8PropExec3rdnK!t<C1!tu,5Lists7ListDef6firstn!sE;5skip!t,3!#7'+1!s@83and!sA:2eq01!wo+5!wn$8!vk$Na!vZ$?mod_upper_boundC4!sR&9micromega;ZifyClasses;rew_iff_revC!tZ8not!sjB9not_morph!sOB5mkrel!t587iff_sym!zB34Znat5Nat2Z7inj_iff!t3B7!uH&!{4<3max!sC=sub!t/B6mkapp2!wK?!sl$!u@=;inj_sub_!tX6!sM-9is_nonneg!t}<2le!sB<8max_spec!#;i8or!~p>2lt!{y<!#>]$1I!vD5:ZM!vO,!sw$!}M$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula07!sh6=Ring!t]+7!sQ'0C!su;5eKin!#3}<4uni!t\?4ki!}k%!t|D4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#3T3!uO31!v6<8B!t\&C!x_@CZ!sT$Checker_sou!vk?bool!#Dm-!sF81!t@A=!t@0C!y[<4f!xF5!{j%5Fals!#9y4!#:;&t!~A?!#;z&!sa1!~[$mul!#4'=!sC?add!#G6F!#8O?!t07!#6D2!sI/!si7add!siC!sIFmo!sI?6inj_l!#9R69SatDivModCZ_mod!#5[%!#5bB7div!tB7!v},div!sC<=mod_pos!#;|%!sM@neg!sM25!u/$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#6nA2K!#6nL2!~rD5Psatz06!sOK4!#47=3Pol!#3f-!#D,53!t6K!u\O1!s{K5!sOK7!#:F?3!sD@2!#8HE8!#7RH5!#EdC!t;G5!t;I3!#9YD!t<G3!sJF6!t9E4!sIE!u#F5!#E976eq_ind!sB88!sB%_!#9=+!#4_'div:!#45$mu!#8a,!#BL4ul_comm!#:sA2!#OEJ3RunAentry_stack_image!tn+!#K,$4List<!#KI$_skipn!#M+jDread_at_offset!tL'!#Qv>;bv_unsigne!#7'=pow!#SOV<!u{%to_mem!u|7@!u|&!#Xm$_!#G?4!#9r3e!#I_A:impl!#LG&!yK7!#MN$fl!#JOBeq!#KW?>pow_po!#Ic&!#@974True!#I#=:pow!#;g&!v|VF!vT&!#]x3!w-5:!sQ'pp!sE79app_assoc!zi8!sc&!zi%!#d&q:lay_bsb_nw!{lkE!#YS,_add_merge".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope bv_scope.

Lemma rdn_skipn : forall segs mem n (a : word) bs off k,
  rdn segs mem a n = Some bs -> (off + k <= n)%nat ->
  rdn segs mem (a + nat_to_word off) k = Some (firstn k (skipn off bs)).
Proof.
  intros segs mem n. induction n as [|n IH]; intros a bs off k H Hk.
  - assert (off = 0%nat) by lia. assert (k = 0%nat) by lia. subst.
    rewrite word_add_0. cbn in H |- *. injection H as <-. reflexivity.
  - cbn [rdn] in H.
    destruct (match mem a with Some b => Some b | None => seg_rom segs a end)
      as [b|] eqn:Eb; [|discriminate].
    destruct (rdn segs mem (a+1) n) as [rest|] eqn:Er; [|discriminate].
    injection H as <-.
    destruct off as [|off].
    + rewrite word_add_0. cbn [skipn].
      eapply rdn_firstn; [|exact Hk].
      cbn [rdn]. rewrite Eb, Er. reflexivity.
    + cbn [skipn].
      replace (a + nat_to_word (S off)) with (a + 1 + nat_to_word off)
        by (rewrite word1_nat, nat_to_word_add_merge; reflexivity).
      apply (IH (a+1) rest off k Er). lia.
Qed.

Lemma firstn_app_exact : forall {A} (l1 l2 : list A) n,
  length l1 = n -> firstn n (l1 ++ l2) = l1.
Proof.
  intros A l1 l2 n H. subst n. rewrite firstn_app, firstn_all, Nat.sub_diag.
  cbn. apply app_nil_r.
Qed.

Lemma skipn_app_exact : forall {A} (l1 l2 : list A) n,
  length l1 = n -> skipn n (l1 ++ l2) = l2.
Proof.
  intros A l1 l2 n H. subst n. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Definition cat_envp_ptr (top : word) (av ev : list (list byte))
    (execfn : list byte) (k : nat) : word :=
  nth k (fst (string_addrs (cat_env_base top av ev execfn) ev)) (Z_to_bv 64 0).

Definition envp_off (av : list (list byte)) : nat := (8 + 8 * (length av + 1))%nat.
Definition auxv_off (av ev : list (list byte)) : nat :=
  (8 + 8 * (length av + 1) + 8 * (length ev + 1))%nat.

Definition auxv_words (la : LaunchAuxv) (ph : PhdrInfo)
    (entry uid gid hwcap at_random at_execfn : word) : list word :=
  flat_map (fun e => [fst e; snd e])
    (auxv_entries la ph entry uid gid hwcap at_random at_execfn).

Lemma build_auxv_words : forall entries,
  build_auxv entries = flat_map word_le8 (flat_map (fun e => [fst e; snd e]) entries).
Proof.
  induction entries as [|[t v] es IH]; [reflexivity|].
  cbn [build_auxv flat_map fst snd app].
  change (build_auxv es) with
    (flat_map (fun e : bv 64 * bv 64 => word_le8 (fst e) ++ word_le8 (snd e)) es) in IH.
  rewrite IH, <- app_assoc. reflexivity.
Qed.

Lemma auxv_bytes_words : forall la ph entry uid gid hwcap ar ae,
  auxv_bytes la ph entry uid gid hwcap ar ae
  = flat_map word_le8 (auxv_words la ph entry uid gid hwcap ar ae).
Proof. intros. unfold auxv_bytes, auxv_words. apply build_auxv_words. Qed.

Lemma length_auxv_words : forall la ph entry uid gid hwcap ar ae,
  length (auxv_words la ph entry uid gid hwcap ar ae)
  = (2 * auxv_count (la_rseq la))%nat.
Proof.
  intros [ehdr c msz [|]] ph entry uid gid hwcap ar ae; reflexivity.
Qed.

Section Layout.

  Variable segs : list Segment.
  Variable v : VaSize.
  Variable inp : ProcInput.
  Variable mbase : word.
  Variable ph : PhdrInfo.
  Variable entry : word.
  Variable sp brk : word.
  Variable rdraw : EntryDraw.

  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis Hvl : valid_launch inp.
  Hypothesis Hlau : entry_launch_ok_va v (mkEntry sp brk mbase rdraw) inp.
  Hypothesis Hsp_lo : (sp_window_lo <= bv_unsigned sp)%Z.
  Hypothesis Hsp_hi : (bv_unsigned sp <= sp_window_hi)%Z.

  Let bsb := entry_stack_image inp mbase ph entry sp rdraw.

  Let stk := stack_to_mem sp (entry_stack_image inp mbase ph entry sp rdraw).

  Lemma lay_bsb_nw : (bv_unsigned sp + Z.of_nat (length bsb) < 2^64)%Z.
  Proof.
    unfold bsb.
    exact (bsb_nw v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi).
  Qed.

  Lemma bsb_decomp : exists head_tail,
    bsb = (word_le8 (len_word (in_argv inp))
           ++ flat_map word_le8
                (fst (string_addrs
                        (cat_string_base (ed_top rdraw) (in_argv inp) (in_envp inp)
                           (in_execfn inp)) (in_argv inp))))
          ++ word_le8 (Z_to_bv 64 0)
          ++ flat_map word_le8
               (fst (string_addrs
                       (cat_env_base (ed_top rdraw) (in_argv inp) (in_envp inp)
                          (in_execfn inp)) (in_envp inp)))
          ++ word_le8 (Z_to_bv 64 0)
          ++ auxv_bytes (launch_auxv inp sp mbase) ph entry
               (in_uid inp) (in_gid inp) (in_hwcap inp)
               (at_random_ptr sp (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp))
               (at_execfn_ptr (ed_top rdraw) (in_execfn inp))
          ++ head_tail.
  Proof.
    unfold bsb, entry_stack_image, build_stack_bytes, cat_env_base, cat_string_base.
    cbv zeta.
    rewrite (string_addrs_pair (in_argv inp)). cbv beta iota.
    rewrite (string_addrs_pair (in_envp inp)). cbv beta iota.
    eexists. rewrite <- !app_assoc. reflexivity.
  Qed.

  Lemma len_argc_argv :
    length (word_le8 (len_word (in_argv inp))
            ++ flat_map word_le8
                 (fst (string_addrs
                         (cat_string_base (ed_top rdraw) (in_argv inp) (in_envp inp)
                            (in_execfn inp)) (in_argv inp))))
    = (8 + 8 * length (in_argv inp))%nat.
  Proof.
    rewrite length_app, length_n_to_le_8, length_flat_map_le8,
      length_string_addrs_fst. lia.
  Qed.

  Lemma len_envp_ptrs :
    length (flat_map word_le8
              (fst (string_addrs
                      (cat_env_base (ed_top rdraw) (in_argv inp) (in_envp inp)
                         (in_execfn inp)) (in_envp inp))))
    = (8 * length (in_envp inp))%nat.
  Proof. rewrite length_flat_map_le8, length_string_addrs_fst. lia. Qed.

  Lemma read_argv_null :
    rdn segs stk (sp + nat_to_word (8 + 8 * length (in_argv inp))) 8%nat
    = Some (word_le8 (Z_to_bv 64 0)).
  Proof.
    destruct bsb_decomp as [tl E].
    pose proof (read_at_offset_image segs inp mbase ph entry sp rdraw
                  _ (word_le8 (Z_to_bv 64 0)) _ 8%nat E
                  (length_n_to_le_8 _) lay_bsb_nw) as H.
    rewrite len_argc_argv in H. exact H.
  Qed.

  Lemma read_envp_ptr_k : forall k, (k < length (in_envp inp))%nat ->
    rdn segs stk (sp + nat_to_word (envp_off (in_argv inp) + 8 * k)) 8%nat
    = Some (word_le8 (cat_envp_ptr (ed_top rdraw) (in_argv inp) (in_envp inp)
                        (in_execfn inp) k)).
  Proof.
    intros k Hk.
    destruct bsb_decomp as [tl E].
    assert (Hk' : (k < length (fst (string_addrs
                     (cat_env_base (ed_top rdraw) (in_argv inp) (in_envp inp)
                        (in_execfn inp)) (in_envp inp))))%nat)
      by (rewrite length_string_addrs_fst; exact Hk).
    rewrite (flat_map_le8_decomp _ k Hk') in E.
    rewrite <- !app_assoc in E.
    match type of E with
    | bsb = ?p1 ++ ?p2 ++ ?p3 ++ ?p4 ++ ?mid ++ ?rest =>
        pose proof (read_at_offset_image segs inp mbase ph entry sp rdraw
                      (p1 ++ p2 ++ p3 ++ p4) mid rest 8%nat) as H
    end.
    rewrite <- !app_assoc in H.
    specialize (H E (length_n_to_le_8 _) lay_bsb_nw).
    rewrite !length_app in H.
    rewrite !length_flat_map_le8 in H.
    rewrite length_string_addrs_fst in H.
    rewrite firstn_length_le in H by (rewrite length_string_addrs_fst; lia).
    rewrite !length_n_to_le_8 in H.
    unfold envp_off, cat_envp_ptr.
    replace (8 + 8 * (length (in_argv inp) + 1) + 8 * k)%nat
      with (8 + (8 * length (in_argv inp) + (8 + 8 * k)))%nat by lia.
    exact H.
  Qed.

  Lemma read_envp_null :
    rdn segs stk
      (sp + nat_to_word (envp_off (in_argv inp) + 8 * length (in_envp inp))) 8%nat
    = Some (word_le8 (Z_to_bv 64 0)).
  Proof.
    destruct bsb_decomp as [tl E].
    match type of E with
    | bsb = ?p1 ++ ?p2 ++ ?p3 ++ ?mid ++ ?rest =>
        pose proof (read_at_offset_image segs inp mbase ph entry sp rdraw
                      (p1 ++ p2 ++ p3) mid rest 8%nat) as H
    end.
    rewrite <- !app_assoc in H.
    specialize (H E (length_n_to_le_8 _) lay_bsb_nw).
    rewrite !length_app in H. rewrite len_envp_ptrs in H.
    rewrite !length_n_to_le_8 in H.
    rewrite length_flat_map_le8, length_string_addrs_fst in H.
    unfold envp_off.
    match type of H with
    | rdn _ _ (sp + nat_to_word ?n) 8 = _ =>
        replace (8 + 8 * (length (in_argv inp) + 1)
                 + 8 * length (in_envp inp))%nat with n by lia
    end.
    exact H.
  Qed.

  Lemma read_auxv_all :
    rdn segs stk (sp + nat_to_word (auxv_off (in_argv inp) (in_envp inp)))
        (auxv_size (kb_rseq (in_kernel inp)))
    = Some (auxv_bytes (launch_auxv inp sp mbase) ph entry
              (in_uid inp) (in_gid inp) (in_hwcap inp)
              (at_random_ptr sp (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp))
              (at_execfn_ptr (ed_top rdraw) (in_execfn inp))).
  Proof.
    destruct bsb_decomp as [tl E].
    match type of E with
    | bsb = ?p1 ++ ?p2 ++ ?p3 ++ ?p4 ++ ?mid ++ ?rest =>
        pose proof (read_at_offset_image segs inp mbase ph entry sp rdraw
                      (p1 ++ p2 ++ p3 ++ p4) mid rest
                      (auxv_size (kb_rseq (in_kernel inp)))) as H
    end.
    rewrite <- !app_assoc in H.
    specialize (H E (length_auxv_bytes _ _ _ _ _ _ _ _) lay_bsb_nw).
    rewrite !length_app in H. rewrite len_envp_ptrs in H.
    rewrite !length_n_to_le_8 in H.
    rewrite length_flat_map_le8, length_string_addrs_fst in H.
    unfold auxv_off.
    match type of H with
    | rdn _ _ (sp + nat_to_word ?n) _ = _ =>
        replace (8 + 8 * (length (in_argv inp) + 1)
                 + 8 * (length (in_envp inp) + 1))%nat with n by lia
    end.
    exact H.
  Qed.

  Lemma lay_rseq : la_rseq (launch_auxv inp sp mbase) = kb_rseq (in_kernel inp).
  Proof. reflexivity. Qed.

  Lemma read_auxv_word : forall j,
    (j < 2 * auxv_count (kb_rseq (in_kernel inp)))%nat ->
    rdn segs stk
      (sp + nat_to_word (auxv_off (in_argv inp) (in_envp inp) + 8 * j)) 8%nat
    = Some (word_le8
              (nth j (auxv_words (launch_auxv inp sp mbase) ph entry
                        (in_uid inp) (in_gid inp) (in_hwcap inp)
                        (at_random_ptr sp (kb_rseq (in_kernel inp))
                           (in_argv inp) (in_envp inp))
                        (at_execfn_ptr (ed_top rdraw) (in_execfn inp)))
                   (Z_to_bv 64 0))).
  Proof.
    intros j Hj.
    rewrite <- nat_to_word_add_merge.
    rewrite (rdn_skipn segs stk (auxv_size (kb_rseq (in_kernel inp)))
               _ _ (8 * j) 8 read_auxv_all)
      by (unfold auxv_size, auxv_count in *;
          destruct (kb_rseq (in_kernel inp)); lia).
    f_equal. rewrite auxv_bytes_words.
    rewrite (flat_map_le8_decomp _ j)
      by (rewrite length_auxv_words, lay_rseq; exact Hj).
    rewrite skipn_app_exact
      by (rewrite length_flat_map_le8, firstn_length_le
            by (rewrite length_auxv_words, lay_rseq; lia); lia).
    apply firstn_app_exact. apply length_n_to_le_8.
  Qed.

  Lemma lay_head_bound :
    (block_head_size (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp)
     <= length bsb)%nat.
  Proof.
    unfold bsb, entry_stack_image. rewrite length_build_stack_bytes.
    cbn [launch_auxv la_rseq]. lia.
  Qed.

  Lemma struct_av_bound :
    (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top rdraw)
       (in_argv inp) (in_envp inp) (in_execfn inp)
     + total_arg_bytes_nat (in_argv inp)
     + total_arg_bytes_nat (in_envp inp)
     <= length bsb)%nat.
  Proof.
    unfold bsb, entry_stack_image. rewrite length_build_stack_bytes.
    unfold cat_string_off, launch_string_bytes.
    cbn [launch_auxv la_rseq]. rewrite !length_flatten_strings. lia.
  Qed.



  Lemma bsb_random_split : exists pre post,
    bsb = pre ++ at_random_bytes (ed_random rdraw) ++ post
    /\ length pre = (block_head_size (kb_rseq (in_kernel inp))
                       (in_argv inp) (in_envp inp) - 16)%nat.
  Proof.
    unfold bsb, entry_stack_image.
    eexists. eexists. split; [apply build_stack_bytes_split_random|].
    unfold block_below_random. cbv zeta.
    rewrite (string_addrs_pair (in_argv inp)). cbv beta iota.
    rewrite (string_addrs_pair (in_envp inp)). cbv beta iota.
    rewrite !length_app, !repeat_length, !length_flat_map_le8,
      !length_string_addrs_fst, !length_n_to_le_8, length_auxv_bytes.
    cbn [launch_auxv la_rseq].
    unfold block_head_size, block_items. lia.
  Qed.

  Lemma at_random_off : exists off : nat,
    at_random_ptr sp (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp)
    = sp + nat_to_word off
    /\ off = (block_head_size (kb_rseq (in_kernel inp))
                (in_argv inp) (in_envp inp) - 16)%nat
    /\ (Z.of_nat off mod 8 = 0)%Z
    /\ forall j n, (j + n <= 16)%nat ->
         rdn segs stk
           (at_random_ptr sp (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp)
            + nat_to_word j) n
         = Some (firstn n (skipn j (at_random_bytes (ed_random rdraw)))).
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefLayout ()) [] "#%;Rp%1p%2p%3p%4p%5p%6p'2g0000g001QS1!s-$kS11g002KS12g002nS13g003LS14Q!s%$g0041S15O1O1S16O1S17!s2%8O1S19Q19Q10!s+$9g004VS1:g0051S1;Q19p,3bsbg005KS1<Q18f1Q!s-$g005hg006lS1=p,5rdraw!t#%>f0O3S1?O3O3Q1;g007jS1@g008IS1A!sk$O2g008iS1Bg009@S1Cg00:Dg00;:p,3inp!sr%Dg00<2S1E!s;'g00<hS1F!sK+3S1Gg00=^S1HQ!s%Og00>=S1I!t7%JO1S1KO1S1LO1!s$%S1M!s1'!s9,NO2S1OO3O2i204postpB0120O2S1Pi213pre!s8$1S1QO2!vz'Q!s/$@!s%$:Q1;Q12Q13Q!wl'Q17O1S1R!t2%SO1S1TO1S1Ug00>\p,2spQ1DQ!u},Q!ux-4S1Vg00?^S1WQ1T!sT$g00@CS1Xf0!vA%YO3!tG'@f0Q1O!s6'g00A>S1Zg00A\S1[g00B<S1\f0!w2$B\S1]!tl&^!w{$C:S1_O3S1`!uF%g00CXS1ag00D2S1bf1f0O2Q!vG%c!t0%DIS1dQ19O1S1eg00DkS1fp,4segsp,3stkQ!u1$Q1VQ1Xf2O1O3f1O4g00F7S1g!zZ%FYS1h!yT$g00G8S1iQ18f2Q1>O3S1jO3O2O3S1kpB1000i221npB1122i231j!s1$3S1lO2O2O2i243off!wq$4S1mO2S1nf!ws%P!{x+!vR'!{n&!{a%f2Q!{C+!uz$!{9$2O2!vu$O2!y#%Q!su+!si74!si74!si+!s[95!s-%Q1>f1O3!se45!se&!tH&!se47!se,3!se68!se&g00GV!s=$mQ1Og00H0S1o!sQ$U!wg$!y{+Q1XQ1O!yw%p!yw-Q1O!sp$S1q!s:'ZQ1[Q1\!sU$Q1^O2Q!y[%rQ1lO2S1s!yr$HKS1t!t5$pO2Q1oQ1qQ1sQ1t!s{%!s:&rQ1lg00HeQ1b!s%$A!w,$!|&+O2S1u!s<'F!s</vO2S1wQ1KO2S1xQ1Jg00IQS1yg00J<S1z!u6'JQ1IO3S1{O1Q!s<&ZQ1]!}`$!#6I%|!u8&}O1S1~g00JUQ1{Q1}g00K>S2!~M%Z!sx%O1!us$;Q1ZO1!|F+Kc!t$'\f1!sI$!}e%!sZ%!|W$3g00L!s1%2O3i251y!yu$5i261x!s1$6S21!u$$|!vG$ZQ1|O2S22Q1IQ1_!s:'_O2S23O<!sx%cS24!xk09O2S25!yU&!tb&Q25O1S26g00MJS27Q1_g00MgS28!uD$GO1S29!v5$RO1S2:O2S2;O2S2<O3S2=Q!uz?21Q25Q26!tn&26!z<$!sS$ZQ!t:$Q28!un&2i271m!uc$7!s+$2S2>Q29Q!tA%?g00NDS2@!#6_&!tB%ZQ1Zg00NjS2A!tH$!s%$2>g00OJS2BQ1GQ29!tN'9O2Q1NQ2:!s7'!t%$COBS2DO<f0O4Q2=g00P1S2E!vS&!sI$FO1g00PVS2G!w5$\Q2FO1O2Q2E!vA&HQ!sA%2!w'$Ig00Q2S2J!s9$!vM$Kg00QTS2LQ1:g00QnS2M!sD'!wT&2<Q2;!~x'2GQ2;!xA$!sD,1_O3O2O2S2N!s5$Z!#6V$p,3brkO1Q1dQ18O1S2Og00RJS2Pg00RjS2QO1Q11Q2Q!u>$SVS2R!wh$g00T4S2S!s3+Rg00U6S2T!s8'UaS2Ug00V@S2VQ2Vg00V`S2Wg00W@S2XQ!sQ&Q2UQ!sG$Q!sB%dS2Y!wb%XOS2Z!zq,[g00Y2S2\Q!s<&!zs$]O4g00YYS2^O7O6g00Z9!t%,WO2S2_g00Z[f0f2Q1tg00[MS2`g00[mS2a!vD%!s6$\Mf0f2O2Q2aO3dg00]9!t6%f1O3O4S2bi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:!~M%]X!#9i$f0i2;7__arith!sG$;i2<!wM$B212<i2=2z1!s2$=i2>2H!s2%>i2?5cstr0!s5$?i2@4cstr!s4$@i2A5Hlen!sC%AO4!}x$^5S2cg00^MS2dQ1xQ1JO2S2e!s-&fQ1DQ2`Q2`!~D0<O2S2gQ1BQ1Cf0!#?593Q1NO2!~f,!#7^$B!#6k&bg00_0S2hQ1MQ1xO2S2iQ2h!|K$`Q1@f1!#BaKN!#B=2!#BC%2j!s,%kQ2ji2B4rseqn0112B0002000!~s$!tC$MQ2eO2S2l!#?Y%!u2%!#9Y,i2C4Hle!#>H$C!#;^%!v-'!}4$m!v-%Q2a!v/;S2n!#@^$2oO3Q1y!sj&!uy&!v5%x!ulL!s%R2k!vD9!s$?S2p!s1,qO2S2r!vF&sO2S2t!x=/Q!x,,kO2S2uO2S2vQ2lO2S2w!un&x!s-&yO3S2!#;V%g00_GS2{Q1^g00_dS2|Q!s%+1\Q1uO1S2}!s1$vO1S2~O2S30Q1]g00`AS31!#<:&32O2S33!#<O%31!s+&!sG+!sK%4!s,%5O2S36Q1[Q33!#3>$37O2S38O2S39!#91'!tY,!tp$Q33O2S3:Q2{Q2:Q1]Q34O1S3;O2S3<O2S3=!sO'!st$>O2S3?!#8T$3@!s-&AO2S3BO3!#:wCtQ39Q!#:-9`fS3C!#:-,{g00aFS3D!yc$^!#=F&^O2S3EQ2sQ38!sq;aiS3F!sq-|g00bIS3GQ2rQ36!s]8Q!sX1Q3GQ1xQ33!sSLwQ30!sSLuQ2}!#<?&}O2Q1vQ2~!s7'~O2OBQ1KQ32!s9&32O2OBS3HQ2qQ35!s<'5!sO$2eQ37!tH92d!tH,1[g00bl!uL&3H!#AQ%2!t#$IOBOBQ2yQ3B!sp:!#>i/Q2BQ2xQ3@!ugK2wQ3?!sSLvQ3=!sSLiQ3:!sS:!ye0Q!y`+3E!u{+OBS3JQ2uQ3<!sjLNQ2:Q2CQ2kQ3;!wQ';O2!va%lQ3>!t]T!x1%3IOBS3KOB!t2+!s10O<Q24Q2fQ2MQ37!~A&L!}&,2c!t$$Mg00cO!sy+!xU,<f2O4S3MQ3LQ!#Fd1=O2S3NQ!#7m$!#Fd&3NO1S3O!#3@+1\Q2nO1S3P!~V&QO2S3RO3S3S!~YC3NQ3O!vK'OO2S3TQ2oQ2>Q!st&!z5LnQ3P!so'P!#Es'!v?%f1O4Q3SQ!#E`'>O2S3UO1S3VQ!#E^'3UO1O2S3W!sN$vO1S3X!#Ea&~O2S3Y!s?$uO1S3Z!s?'}O2S3[Q2E!uz$!s<&!tO$!#F0$3AO2Q2LQ1:Q!#E{$!s7$!vk%3BQ3A!#E{,3A!#E{-3B!#E{'!s2$Z!sx'Q!sx3Q!sZ,RQ3Q!sx/Q!sx0R!sx-R!#5j$d1!#8f+\!u5'3O2!v5'!s?$]!s?'7O2S3^!#CD$!s+%S3_g00db!sl,`Q1~!t?'3!#9G&|g00eC!sK,aO2!st$O3!sm'bg00e`!sH,c!uT&!s4%dQ1:Q3^Q3LO2!sX'eg00fG!sX,!{h$!#Pv$2!v<'|!t4$!v%$7!s?$!se,gg00fn!se,hQ1}!u-'a!vG$!sP'ig00gT!sP,j!sP-7Q33!sP,k!sa$!s=$!#Jp32Op-0!s%%!{/,!wJ$h:S3lQ2Qg00hZS3mg00iFS3n!sD%ioS3o!s1%jX!s-%k9!#>$$2S3pg00kWS3q!st$KO2S3rO3Q!s6&IO2S3sO3g00l@S3tO2Q!t8$Q3mQ!t-'llS3u!s1%mU!s\$^O2S3v!sj'LO2O3!sT%Q3r!s/'u!s+$!sK+JO2S3wO3!s?4HQ1I!tx%xO!#Y<&3tO2S3y!tY'yQ2PQ2QO!#ZB%S3z!#Mw,n>S3{!sy${!tr%n\S3|Q1Zf4O2f2Q!#N<%O4f1Q!s>%3O2S3}O4S3~Q!#NM+o:S40!#Mx6Q!s=:!#NN8Q2YQ1ZQ2]g00o^Q2[O4Q2^O7g010ES41Q2VO1g010gS42!s~Y11KS43g0122S44!uq$!#C_%2S45!t>,2US46!sr7f6O6O7O8S47Q!t`&!u[:g0139S48!v69!u69!tB:7O6S49!uTA!uD%16O2S4:Q2\g013]S4!#GC$14@S4<!sM$!s+,g014cS4=!v:$!|?%^O2S4>!sK/!s~'5O2S4?!s4'4!vR+@O3!sc&32O2O3S4AO3S4BQ!s~/2:O2S4C!sO';O2!zi$!sI%4>Q45O3S4DO3Q4C!s'&S4E!wT&O7Q!x\W4EQ43Q2]!sl&!vy;8O6S4F!t4%!x=@!yrCQ43Q4?!t<&S4G!sug@!su+H!su+!ukA!vp+!x0/A!w?'5O2O3!w4$O3Q2\Q4:!w&'8!s$%Q2_Q2b!#Vn$!#Vb$!#VY$i2D4__x1pB012Di2E4__x!#h&$Ei2F4__x3!s4$Fi2G4__x4!s4$Gi2H4__p!s^%Hi2I4__p!s^%Ii2J4__p!s^%J!#7e7Q!#:9$2GQ1_f3O2f5!#9X'4I!#==$f6!#8{$f4!#M~5!s2$f1f2O2S4J!z`%2S4KQ3<O2!sJ%f3O2S4LO2!#AG%!zh$M!#=|,4MQ1_O2f7!#U=$!tY$!sl$N!s3&4O2S4O!#:Q%!tF-!tL&4f5O2!tI$S4P!wI$f6O2!sw$3!#>&-!s+212D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!#VB%Zf!#_[$S4Q!#=p%!v'+!#PZ&!u'%R!u_/O2Q2Mf2!#<g$4Sf<f2Q2~Q2}f7f=f?f@O;!#\#$!#[x&K1!#[N$Ki2L1q!s1$Li2M2H6!s2$Mi2N2H5!s2$Ni2O2H2!s2$O!#\H&P2H!#\$$Pi2Q6__sat!sT%Qi2R2z4!s2$Ri2S2H!s2%Si2T2z3!s2$Ti2U2H!s2%Ui2V5cstr!t/%Vi2W!s5$!#]Z$W!s+$?!s+$@!s+$A!tD%O4Q2zg015FS4TQ1@Q2!#l;$`!#fG%4Ug015bS4V!x:'\Q1MO1S4WQ1\Q2sO1S4XO2!z\$!#]#%f0!#Z~-X1z!sr$XS4YQ!sm+4X!#6Y%ZQ!s=+1_!sl+f0!#AH%!s_%[Q23Q1[Q4!#77$g016@S4\!sl'O6!y|&4X!sC%`S4]!s6'O6!tw$tO1!#LZ%2s!sX%yf0O!wl%P!t6$C!#KR%!#\`&g017B!#\b;4^!#Yj$4_!#\b=2pO2S4`!#Z{$4aO2S4b!#Z{9jO2S4cO2S4d!#Z{$4e!t/&f!s-&gO3S4h!|d6!#Z9-!#Z<'!#ZZ%4i!s,%!#`A$4kO2S4l!#H#$4mO2S4n!#Z15!#Y~-4jO1S4oO2S4!uC$qQ3>O2S4r!~w&s!s-&tO2S4u!#YsD4bQ4n!#QPS4aQ4m!#T:J4`Q4l!#YTP3HQ2pQ4k!#O8%4k!#Wy,!#W<%4gQ4u!#P,J4fQ4s!t~LeQ4r!sSLdQ4q!#W<P3JQ4cQ4p!#VYTjQ4o!v1'o!#VY/!#Uv?!#U313NQ!|4%!#L1$!#Ty04^O1S4v!y\&wO2S4xO3S4y!#TyH3TQ4_Q2>Q!si&!wgL^Q4v!uQ'v!#Tn64yQ3VQ3WQ3XQ3YQ3ZQ!#S~$4^O!#S~&!s_$!#S+$4t!#S+1!s7$!uh%4uQ4t!#<--t!#S+-4u!#S++4uQ!#S~'4w!sx3w!sZ,xQ4w!sx/w!sx0x!sx-x!w:$\Q3_Q3`Q3bQ3cQ3eQ3fQ3gQ3hQ3iQ3jQ!#PXVQ!#MO+Q!#Lj+!#Cc:!#J;CQ!#J6Q!#IsB:Q2\Q4!v/%!#I^2Q!#H\'!#HQ'!{F$3O3Q!#HC2z!#HCaz!#HC1!#H$G!#GSD!#F~h4k!#F~Z!#Fv$!#Fn$!#Ff$!#F^$!#FV$!#FN$!#FF>!#F+A4KQ4pO2Q!#E^2{!{\/{!#E^-4NQ!#EJ74P!u\$!#E9q!#E+44qQ!#Dz3!#DpD!s+$K!s+$L!s+$M!s+$N!s+$!#DT%!#@2&212Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!#Cr>4hQ!#Cm$4bQ4U!#Bm,WQ1\Q4aO1S4|O2Q!#C1/|!#C1%}!#C1/!#Bs+}!#Cu$4\!sQ'!#Bn+!sr$]!s1'!#Bi$4b!#Bi'4a!s;$4g!#Bi2i2Y1bn0112Y01020101f2O!#FJ$Yi2Z1H!s1$ZQ1re!#8;&c!uQ&2g!s5$;Q1eQ!$9}9YQ1Xf3O1O3f2O4Q1gQ19Q!$9s$2Q!$9n$3!$9n$4~O3S50O2S51!#Ef%2!uz$U!$6#2bQ2gf2O2!#}9$U!tO9f0!t?$!sr+!vn%9Q1>!s+$;Q19g017b!#E?$p,5mbasep,2php,5entry!t@$!$Bp'6S52!$8N%=!s-&0f9!#]p$i2[1l!t5$[f4!$8k&!u['>O3Q1jO3S53g018`S54!s@,O!}K%9Q!t'+<!sf&53f8!#_=%!u0%4~!u0+!sT,>!t<'!tB-4!vo%55f0O3f:!sk%!tl&0!t+'0!wD&2Q4~O3O3S56Q!tg'!s8$!tg4=!t96!x&%Q56O3!v&'g019A!wQ,!v{H!uC+55O3S57!t+,i!uG/8O3S59!tO'!yS&58!u[%S5:f3O;!u+2Q5!$=C&59Q5!v&&!#@v$!#mH$!vR,!sv$5!t9&;O3S5<O2S5=f4O3S5>Q2MQ2|g01:^!zL'O2S5?Q1\!sp&52O2S5@O1S5AO2g01;HQ1|Q1]Q1SO1S5BO2S5CO2S5D!zr3g01;e!{H%!sl%E!{[3A!wA+fA!u&&7!tz&FO3S5GO2S5H!|w$6!|w26!uR&!sV'IO3S5J!#ki+!#W|%5K!s/%!z,$@!$>N&8f?O2S5L!vL0!vD'MO2S5NO2!~e'@f0!s^,@O2S5Of6O2S5P!~00@f5!sX+Q1bQ5Of0O2Q!sL-1t!sA'Lf5O2S5QO2Q5Ng01<fS5R!$B[%5!ty'N!s+$af6f0!$Dd%2Q1yQ1af5!$/3$2GQ1\f5O1!#9'%!#Fo'aQ1\Q2Gg01=KS5Sf5!sN'!$#d%!s3$O2S5T!#F6+<!#H?&!y}-!w`%?Q5MO3S5U!z2'<!zk04Q5;O3f;!zD%O3S5V!zI65!sT&6!w'&WO3S5XO2S5Yf5O3Q!yT5Q!yE@B!s~&8!sv&ZO3S5[!#6=$f7!yB27!tK&!sS'\O3S5]O2S5^!#os'5_!yN/Q!u;&ZQ1\Q5Y!$B\$5O1O3Q!sO1S5`g01=mS5aQ5VQ5KQ5V!#@=$f1f1!sP'0125!s+$6S5b!t#-=O1S5cQ1\f4O1O3S5dQ5b!}J%Q5?Q1Zf!sc%6Q5AO1O2Q!|x%e!vJK5UO2S5f!v3$4!v3+5<O2O3O2S5g!~0$>WS5hQ5VO1Q5aQ5>!wST@!}J,>!xq%iO2S5j!tF$5!tF,X!#v@,5kQ5dQ5g!#NfB5=Q5c!zw&5cO2f4!vM&!{3,4O1O2O<g01?5S5lQ5kQ5gQ1tp-0Q5gO2Q1;!s1$kQ5gO3eO3O6O6f0O4Q5`!{\$aQ1bf6!}J%m!|j+2|Q1\f6!xj,2S5n!#Dv$5o!||5Q5SQ5mQ5n!#SdIf6!t,+!u?'6!t3%p!}g,5T!#R{-<!x3$5o!$%/2AO2S5q!$Hm15qO1S5rQ2<O3S5s!w-DqQ5r!w-'rO2S5tQ1OQ2?Q2DO<f8O4Q5sQ2Ef8!#Qv'1\f8!$FJ'!tW$!z\$u!sG-Q5u!sH&f9!s^/9!s^0!yU&:!}]&;!y]+vO2S5w!sv0w!s`%HQ2IQ2EQ!#:8$x!sG&5!v$$yQ2KQ!$Fg&g01?[Q1|Q!#:H$zQ3d!sS'BO2!#HT%5C!#i}&!z\'{Q3]g01@CS5|g01@_!si%f!#BX$000i2\2Ha!}T$\S5}Q3]Q5|!t$'!su/!sF$~!#Rr3!y,'!#z~/Q3w!s/'xQ3sO3S60!#yx%!#yl+!#S<+!#y`+!#yO&f2!#yM%2O2O4f1!#yg+!#SgB!#pLF4Q1ZQ4iO2S61!#QG'!#qK]!#P\%?Q61O3!t0$C!s}3!sfA?!s[0!#P~J!wA&!#n'$!yd$GQ4J!#<3%Gf!#N=$!#OA:f0Q1\fC!~t%DO1f9f=O!#jz$!#lD']!#kP$!#KY$]i2^!s6%7!s6$^i2_2z!#kl$_!s+$Ni2`5cstr!sm%`i2a!s5$!#k`$a!s+$!#NZ;i2b4Hj!$Iv%!uo%PO4!|f'>O2S62g01ACQ!$e_163O6O4O6Q5fg01BN!#>%+!#GL%@Q5fQ5QO3!#M/%5j!#@n&!#E`-G!s/'J!#>T/6Q5IO3S64f=!~%$65O3S66!#E}15]O2S67f7O3S68!#9nF!#N5%9!#=x19!tE&:!#3A%O2S69!#TZ80122f1Q5Pf0!#J,3Q5i!s/'X!uE05Q5WO3f<O!$^Y5Q5JO2S6:f6!#@VJbQ5uf9!#@;%8!uA2!tA'9!#5\&6;!#;},6<!uD/f0!#Og&!#Gj&!#C>+Q5F!wa,64O3S6=O3f=O3S6>O3!#N5'!#MT+[!s/']!ur07Q5\O3f!t[&?O3S6@!#N9&!y1$9!t?36=!t5%A!t5-!tq&Bf0O3Q!sg465!sO4!s{'Zf0!w8$!tC9!uj+5FQ65!tq%B!sr=Q6?O3O3f0!sr+1t!tN$BO2Q66g01BmS6C!t#%!sy%4O6Q6AQ!s;$!vi%f=!s;%>!s;'F!uh%!|[$2f3O6!#J/%6!|?'@f0!#\%$!#I~+f6O2Q6:Q!#In$5If!s[&Q1BQ62f7!#KF%af7!#Iu,!#J817Q1Bf0f8!$86$!#J?,6Q1BQ1Nf7O2S6D!#JI'6O1!#qe,:Q1\f7O1O2O2S6E!#J`6Q5S!#@5+5pQ6DQ6E!#jBJ!#@E&f7!t7&!#@w+!tD$S6F!$CU&!#3u%H!|%$q!u,%G!#@[/HO1S6HQ2|Q5r!sh-IO3S6J!#@jCHQ6H!tL&6HO2Q6GQ6I!#olJ!#AP$5t!u>,!u/%f1O4Q6J!#MN/6@O3S6K!~}06;O2S6Lf8!~}M!#B+$EO2f;!#3+%:!#Gl+v!~m/M!~m/Q!tH&!vQ$6L!#:B$8O1O3Q!sO1S6NQ5aQ6KQ!#6tH!tb,DO2S6Of:!te&9O4Q!#6g2Q6KQ!#LT-67O1S6P!w|'3S6QQ5bQ!#L4G!tE'BO2!{M$!#OD&5^!#82$RO2Q5hQ6K!#L&$68Q6<Q6QQ6R!y&C67Q6!$Gh&6PO2!xL0<Q5l!sp$R!#Je%!t7$!#Je$!s=$!#Je+!xs$N!#Je+9f8O2S6S!#Je19!wS,2S6T!#Je$6U!#Je86SQ6T!#JeJ9!t,+!|l'9O1O2f8!t>&!s>,!tK$!#Jn07O4Q6U!}9,6O!#Jd16OO1S6V!#Jd$6W!vtDOQ6V!vt'VO2!#Ja-;O4Q6WQ2Ef;!#J%-;!#Ja0FO2S6X!#Ii-6X!#Ja&<!s^/<!#Ja6=!#:R%>!#>F,Y!ss0Y!#J^0!#Q}-J!sk&@!sc-Z!sc0Z!sc$5xQ5y!#ve%!#6G'B!xH%[O!#vt0!s7$!vl%!#6x$6[O2S6\Q6[!#nI,6[!#w#-6\!#w#+!#7U1C!#7U$!su$!#LR+Q5zQ5{Q5}Q!#K/5!#pH/!#K52!$F_'o!s+$pQ3wO3Q60O3S6]!#K@&!s[+6]!#KQ1!#KS9!s+&}f3!$F/,!$F;0!#K^K!$C5g5O6!#JhA@!#x=,C!$B3&7O2S6^O3S6_!#wl`6_!#wl0!tZF!sS+!$A@c!#M|$6^Q4?!#M|^@!#M|Q!s+$!#w|$H!zB0!#w^$!#3j%f1!{C%f2O2S6`!{z/`!{z-f1!{y-GQ2|f3!#Nx$!#Nr&f3!#Nq<!#w4,Hf0!#vw,!|a$J!|a'!s1$!#@}$IO1f7f@!#s[%!#O>'c!#O-$!ui%ci2d!s6%!us%di2e2z!#OJ$ei2f2H!s2%fi2g2z!sp%g!s+$Mi2h5cstr!#Ok$!$rj$`!s+$!#OSA!s+$!#OK%i2i3Hl!#O^$iO4Q62Q63O6!#KZ&IO2g01CKQ!#jB'!#OU$g01ClO!#Pi$Zi2j2Hl!s2$j!s8'k1E!s1$!$tD$!#uJ'!#=-/2g!#W/$!%0[%g01EG!sC%2gf2!#PP$Of!s,$kei2l3Hjn!xx$!#sV$!#F'$3O4!s$%!s4$C!s+$k!$}j$n201100001012!s/$!#Nx%Z!s+$0!sL7126!sL11!sL=i2m1e!uV$mo").
Qed.

  Lemma cat_envp_ptr_eq : forall k, (k < length (in_envp inp))%nat ->
    cat_envp_ptr (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) k
    = sp + nat_to_word (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top rdraw)
                          (in_argv inp) (in_envp inp) (in_execfn inp)
                        + total_arg_bytes_nat (in_argv inp)
                        + total_arg_bytes_nat (firstn k (in_envp inp))).
  Proof.
    intros k Hk. unfold cat_envp_ptr. rewrite nth_string_addrs by exact Hk.
    unfold cat_env_base.
    rewrite (cat_string_base_offset v inp mbase sp brk rdraw Hlau).
    rewrite !nat_to_word_add_merge. f_equal. f_equal. lia.
  Qed.

  Lemma total_firstn_ev_bound : forall k,
    (Z.of_nat (total_arg_bytes_nat (firstn k (in_envp inp))) <= 131072)%Z.
  Proof.
    intros k. destruct Hve as [_ [Htot _]]. rewrite total_arg_bytes_Z in Htot.
    pose proof (total_arg_bytes_firstn_le k (in_envp inp)). lia.
  Qed.

  Lemma u_cat_envp_ptr : forall k, (k < length (in_envp inp))%nat ->
    bv_unsigned (cat_envp_ptr (ed_top rdraw) (in_argv inp) (in_envp inp)
                   (in_execfn inp) k)
    = (bv_unsigned sp
       + Z.of_nat (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top rdraw)
                     (in_argv inp) (in_envp inp) (in_execfn inp)
                   + total_arg_bytes_nat (in_argv inp)
                   + total_arg_bytes_nat (firstn k (in_envp inp))))%Z.
  Proof.
    intros k Hk. rewrite cat_envp_ptr_eq by exact Hk. rewrite word_add_nat.
    pose proof struct_av_bound. pose proof lay_bsb_nw.
    pose proof (total_arg_bytes_firstn_le k (in_envp inp)).
    unfold sp_window_hi in Hsp_hi. unfold sp_window_lo in Hsp_lo.
    apply u_Z2bv; lia.
  Qed.

  Lemma cat_envp_ptr_nz : forall k, (k < length (in_envp inp))%nat ->
    bv_unsigned (cat_envp_ptr (ed_top rdraw) (in_argv inp) (in_envp inp)
                   (in_execfn inp) k) <> 0%Z.
  Proof.
    intros k Hk. rewrite u_cat_envp_ptr by exact Hk.
    unfold sp_window_lo in Hsp_lo. lia.
  Qed.

  Lemma u_cat_argv_ptr : forall k, (k < length (in_argv inp))%nat ->
    bv_unsigned (cat_argv_ptr (ed_top rdraw) (in_argv inp) (in_envp inp)
                   (in_execfn inp) k)
    = (bv_unsigned sp
       + Z.of_nat (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top rdraw)
                     (in_argv inp) (in_envp inp) (in_execfn inp)
                   + total_arg_bytes_nat (firstn k (in_argv inp))))%Z.
  Proof.
    intros k Hk.
    rewrite (cat_argv_ptr_offset (ed_top rdraw) (in_argv inp) (in_envp inp)
               (in_execfn inp) k Hk),
            (cat_string_base_offset v inp mbase sp brk rdraw Hlau).
    rewrite nat_to_word_add_merge, word_add_nat.
    pose proof struct_av_bound. pose proof lay_bsb_nw.
    pose proof (total_arg_bytes_firstn_le k (in_argv inp)).
    unfold sp_window_hi in Hsp_hi. unfold sp_window_lo in Hsp_lo.
    apply u_Z2bv; lia.
  Qed.

  Lemma auxv_words_eq : forall ar ae,
    auxv_words (launch_auxv inp sp mbase) ph entry
      (in_uid inp) (in_gid inp) (in_hwcap inp) ar ae
    = flat_map (fun e => [fst e; snd e])
        (auxv_entries (launch_auxv inp sp mbase) ph entry
           (in_uid inp) (in_gid inp) (in_hwcap inp) ar ae).
  Proof. reflexivity. Qed.

End Layout.
