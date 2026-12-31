(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 9 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 26 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 2
   comments are reworded in the modules ArgvEnv (1), RefLayout (1); a new comment says what the modules hold; the proofs
   are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/ArgvEnv.v,
   sha256 e66d33cf42557d602b02e43c1db1e4a394a1431acc2b25eefc49c23f5b14663d;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/RefLayout.v,
   sha256 91f5d12a416793899f30377fdfc59868b2dbd62a2d56923a86aa1bf384079692. *)
(* 2 modules, each named after the file that it was; other files name them
   AsanTraceLemmas_EntryStackAndArgvEnv.<module>. What they hold:
   - the arguments and the environment on the first stack: ArgvEnv, RefLayout. *)
From Stdlib Require NArith.NArith ZArith.ZArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs
  LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmasAndSymbolicSteps_CatExec AsanTraceLemmasAndSymbolicSteps_DrainSim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module ArgvEnv.
(* ArgvEnv: this library's text, with the edits that linux-process-semantics made to theories/Common/ArgvEnv.v *)

Import Stdlib.NArith.NArith Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  AsanTraceLemmasAndSymbolicSteps_DrainSim.StepTac.
Unset Lia Cache.

Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section Scaffold.

  Variable segs : list Segment.
  Variable v : VaSize.
  Variable inp : ProcInput.
  Variable mbase : word.

  Variable ph : PhdrInfo.
  Variable entry : word.

  Variable sp brk : word.
  Variable draw : EntryDraw.

  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis Hvl : valid_launch inp.
  Hypothesis Hlau : entry_launch_ok_va v (mkEntry sp brk mbase draw) inp.
  Hypothesis Hsp_lo : (sp_window_lo <= bv_unsigned sp)%Z.
  Hypothesis Hsp_hi : (bv_unsigned sp <= sp_window_hi)%Z.


  Lemma sp_lo_num : (0x7fff80000000 <= bv_unsigned sp)%Z.
  Proof using sp Hsp_lo. ltac2:(PinC.pin_clear [@sp; @Hsp_lo]). exact Hsp_lo. Qed.

  Lemma sp_hi_num : (bv_unsigned sp <= 0x800000000000)%Z.
  Proof using sp Hsp_hi. ltac2:(PinC.pin_clear [@sp; @Hsp_hi]). exact Hsp_hi. Qed.


  Definition argcN : word := len_word (in_argv inp).

  Lemma u_argcN : bv_unsigned argcN = Z.of_nat (length (in_argv inp)).
  Proof using inp Hva. ltac2:(PinC.pin_clear [@inp; @Hva]).
    pose proof (valid_argv_len (in_argv inp) Hva).
    unfold argcN, len_word. apply u_Z2bv; lia.
  Qed.


  Lemma bsb_nw :
    (bv_unsigned sp
     + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw)) < 2^64)%Z.
  Proof using v inp mbase ph entry sp brk draw Hvl Hlau Hsp_hi. ltac2:(PinC.pin_clear [@v; @inp; @mbase; @ph; @entry;
    @sp; @brk; @draw; @Hvl; @Hlau; @Hsp_hi]).
    pose proof (bsb_bound v inp mbase ph entry sp brk draw Hvl Hlau).
    pose proof sp_hi_num. lia.
  Qed.


  Definition envp_ptr : word :=
    Z_to_bv 64 (bv_unsigned sp + 8 + 8 * Z.of_nat (length (in_argv inp)) + 8).

  Lemma envp_ptr_eq :
    v_addi (v_add (Z_to_bv 64 (bv_unsigned sp + 8)) (v_slli argcN 3)) 8 = envp_ptr.
  Proof using inp sp Hva Hsp_lo Hsp_hi. ltac2:(PinC.pin_clear [@inp; @sp; @Hva; @Hsp_lo; @Hsp_hi]).
    pose proof sp_hi_num. pose proof sp_lo_num.
    pose proof (valid_argv_len (in_argv inp) Hva) as Hlen.
    apply bv_eq. unfold envp_ptr, v_addi.
    rewrite !Z_to_bv_unsigned.
    rewrite v_add_small
      by (rewrite u_Z2bv by lia; rewrite v_slli_3 by (rewrite u_argcN; lia);
          rewrite u_argcN; lia).
    rewrite u_Z2bv by lia.
    rewrite v_slli_3 by (rewrite u_argcN; lia).
    rewrite u_argcN.
    f_equal; lia.
  Qed.


  Definition wmem : word -> option byte := wrap_mem inp mbase ph entry sp draw.

  Lemma rdn_wmem_stack : forall (a : word) n,
    (bv_unsigned sp <= bv_unsigned a)%Z ->
    (bv_unsigned a + Z.of_nat n <= 2^64)%Z ->
    rdn segs wmem a n
    = rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw)) a n.
  Proof using segs inp mbase ph entry sp draw. ltac2:(PinC.pin_clear [@segs; @inp; @mbase; @ph; @entry; @sp; @draw]).
    intros a n Ha Hn. unfold wmem. apply rdn_wrap_stack_above; assumption. Qed.

  Lemma read_argc_w :
    rdn segs wmem sp 8%nat = Some (word_le8 argcN).
  Proof using segs v inp mbase ph entry sp brk draw Hvl Hlau Hsp_hi. ltac2:(PinC.pin_clear [@segs; @v; @inp; @mbase;
    @ph; @entry; @sp; @brk; @draw; @Hvl; @Hlau; @Hsp_hi]).
    pose proof sp_hi_num.
    rewrite rdn_wmem_stack by lia.
    apply read_argc. exact bsb_nw.
  Qed.


  Lemma argv_ptr_bounds_at : forall k, (k < length (in_argv inp))%nat ->
    (bv_unsigned sp
     <= bv_unsigned (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp)
                       (in_execfn inp) k))%Z /\
    (bv_unsigned (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp)
                    (in_execfn inp) k)
       + Z.of_nat (length (nth k (in_argv inp) [])) + 1 < 2^64)%Z.
  Proof using v inp mbase sp brk draw Hlau. ltac2:(PinC.pin_clear [@v; @inp; @mbase; @sp; @brk; @draw; @Hlau]).
    intros k Hk. exact (argv_ptr_bounds v inp mbase sp brk draw k Hlau Hk).
  Qed.

  Lemma read_argv_ptr_w : forall k, (k < length (in_argv inp))%nat ->
    rdn segs wmem (sp + nat_to_word (8 + 8 * k)) 8%nat
    = Some (word_le8 (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp)
                        (in_execfn inp) k)).
  Proof using segs v inp mbase ph entry sp brk draw Hva Hvl Hlau Hsp_lo Hsp_hi. ltac2:(PinC.pin_clear [@segs; @v; @inp;
    @mbase; @ph; @entry; @sp; @brk; @draw; @Hva; @Hvl; @Hlau; @Hsp_lo; @Hsp_hi]).
    intros k Hk. pose proof sp_lo_num. pose proof sp_hi_num.
    pose proof (valid_argv_len (in_argv inp) Hva) as Hal.
    rewrite rdn_wmem_stack by (rewrite word_add_nat; u_norm; lia).
    apply read_argv_ptr_k; [ exact Hk | exact bsb_nw ].
  Qed.

End Scaffold.
End ArgvEnv.

Module RefLayout.
(* RefLayout: this library's text, with the edits that linux-process-semantics made to theories/Common/RefLayout.v *)

Import Stdlib.NArith.NArith Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  AsanTraceLemmasAndSymbolicSteps_DrainSim.StepTac ArgvEnv.
Unset Lia Cache.

Import ListNotations.
Open Scope bv_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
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

Lemma skipn_repeat' : forall {A} (x : A) off n,
  skipn off (repeat x n) = repeat x (n - off).
Proof.
  intros A x off. induction off as [|off IH]; intros n.
  - cbn. rewrite Nat.sub_0_r. reflexivity.
  - destruct n as [|n]; [reflexivity|]. cbn [repeat skipn]. rewrite IH. f_equal.
Qed.

Lemma firstn_repeat' : forall {A} (x : A) k n, (k <= n)%nat ->
  firstn k (repeat x n) = repeat x k.
Proof.
  intros A x k. induction k as [|k IH]; intros n H; [reflexivity|].
  destruct n as [|n]; [lia|]. cbn [repeat firstn]. rewrite IH by lia. reflexivity.
Qed.

Lemma repeat_firstn_skipn : forall {A} (x : A) n off k,
  (off + k <= n)%nat -> firstn k (skipn off (repeat x n)) = repeat x k.
Proof.
  intros A x n off k H.
  rewrite skipn_repeat', firstn_repeat' by lia. reflexivity.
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
  Proof using v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi. ltac2:(PinC.pin_clear [@v; @inp; @mbase; @ph; @entry;
    @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_hi; @bsb]).
    unfold bsb.
    exact (bsb_nw v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi).
  Qed.

  Lemma lay_len_av : (1 <= length (in_argv inp) <= 1024)%nat.
  Proof using inp mbase ph entry sp brk rdraw Hva. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp; @brk; @rdraw;
    @Hva]). destruct Hva as [[H1 H2] _]. lia. Qed.

  Lemma lay_len_ev : (length (in_envp inp) <= 256)%nat.
  Proof using inp mbase ph entry sp brk rdraw Hve. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp; @brk; @rdraw;
    @Hve]). destruct Hve as [H1 _]. lia. Qed.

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
  Proof using inp mbase ph entry sp rdraw. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp; @rdraw; @bsb]).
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
  Proof using inp mbase ph entry sp brk rdraw. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp; @brk; @rdraw]).
    rewrite length_app, length_n_to_le_8, length_flat_map_le8,
      length_string_addrs_fst. lia.
  Qed.

  Lemma len_envp_ptrs :
    length (flat_map word_le8
              (fst (string_addrs
                      (cat_env_base (ed_top rdraw) (in_argv inp) (in_envp inp)
                         (in_execfn inp)) (in_envp inp))))
    = (8 * length (in_envp inp))%nat.
  Proof using inp mbase ph entry sp brk rdraw. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp; @brk; @rdraw]).
    rewrite length_flat_map_le8, length_string_addrs_fst. lia. Qed.

  Lemma read_argv_null :
    rdn segs stk (sp + nat_to_word (8 + 8 * length (in_argv inp))) 8%nat
    = Some (word_le8 (Z_to_bv 64 0)).
  Proof using segs v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi. ltac2:(PinC.pin_clear [@segs; @v; @inp; @mbase;
    @ph; @entry; @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_hi]).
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
  Proof using segs v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi. ltac2:(PinC.pin_clear [@segs; @v; @inp; @mbase;
    @ph; @entry; @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_hi; @bsb]).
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
  Proof using segs v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi. ltac2:(PinC.pin_clear [@segs; @v; @inp; @mbase;
    @ph; @entry; @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_hi; @bsb]).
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
  Proof using segs v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi. ltac2:(PinC.pin_clear [@segs; @v; @inp; @mbase;
    @ph; @entry; @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_hi; @bsb]).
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
  Proof using inp mbase sp. ltac2:(PinC.pin_clear [@inp; @mbase; @sp]). reflexivity. Qed.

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
  Proof using segs v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi. ltac2:(PinC.pin_clear [@segs; @v; @inp; @mbase;
    @ph; @entry; @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_hi; @stk]).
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


  Lemma lay_bsb_len : (Z.of_nat (length bsb) <= 2101782)%Z.
  Proof using v inp mbase ph entry sp brk rdraw Hvl Hlau. ltac2:(PinC.pin_clear [@v; @inp; @mbase; @ph; @entry; @sp;
    @brk; @rdraw; @Hvl; @Hlau; @bsb]).
    unfold bsb. exact (bsb_bound v inp mbase ph entry sp brk rdraw Hvl Hlau).
  Qed.

  Lemma lay_head_bound :
    (block_head_size (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp)
     <= length bsb)%nat.
  Proof using inp mbase ph entry sp brk rdraw. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp; @brk; @rdraw;
    @bsb]).
    unfold bsb, entry_stack_image. rewrite length_build_stack_bytes.
    cbn [launch_auxv la_rseq]. lia.
  Qed.

  Lemma struct_av_bound :
    (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top rdraw)
       (in_argv inp) (in_envp inp) (in_execfn inp)
     + total_arg_bytes_nat (in_argv inp)
     + total_arg_bytes_nat (in_envp inp)
     <= length bsb)%nat.
  Proof using inp mbase ph entry sp brk rdraw. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp; @brk; @rdraw;
    @bsb]).
    unfold bsb, entry_stack_image. rewrite length_build_stack_bytes.
    unfold cat_string_off, launch_string_bytes.
    cbn [launch_auxv la_rseq]. rewrite !length_flatten_strings. lia.
  Qed.

  Lemma auxv_off_bound :
    (auxv_off (in_argv inp) (in_envp inp)
     + auxv_size (kb_rseq (in_kernel inp)) + 16 <= length bsb)%nat.
  Proof using inp mbase ph entry sp brk rdraw. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp; @brk; @rdraw]).
    pose proof lay_head_bound.
    unfold auxv_off, block_head_size, block_items in *. lia.
  Qed.


  Lemma bsb_random_split : exists pre post,
    bsb = pre ++ at_random_bytes (ed_random rdraw) ++ post
    /\ length pre = (block_head_size (kb_rseq (in_kernel inp))
                       (in_argv inp) (in_envp inp) - 16)%nat.
  Proof using inp mbase ph entry sp brk rdraw. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp; @brk; @rdraw;
    @bsb]).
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
  Proof using segs v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi. ltac2:(PinC.pin_clear [@segs; @v; @inp; @mbase;
    @ph; @entry; @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_hi; @bsb]).
    destruct bsb_random_split as [pre [post [E Hlen]]].
    unfold bsb in E.
    exists (block_head_size (kb_rseq (in_kernel inp))
              (in_argv inp) (in_envp inp) - 16)%nat.
    split; [reflexivity|]. split; [reflexivity|]. split.
    { unfold block_head_size, block_items, auxv_size, auxv_count.
      pose proof (Nat.mod_upper_bound
                    (length (in_argv inp) + length (in_envp inp) + 3) 2 ltac:(lia)).
      destruct (kb_rseq (in_kernel inp));
        [ replace (8 * (length (in_argv inp) + length (in_envp inp) + 3)
                   + 16 * 29
                   + 8 * ((length (in_argv inp) + length (in_envp inp) + 3) mod 2)
                   + 16 - 16)%nat
            with (8 * ((length (in_argv inp) + length (in_envp inp) + 3)
                       + 58
                       + ((length (in_argv inp) + length (in_envp inp) + 3) mod 2)))%nat
            by lia
        | replace (8 * (length (in_argv inp) + length (in_envp inp) + 3)
                   + 16 * 27
                   + 8 * ((length (in_argv inp) + length (in_envp inp) + 3) mod 2)
                   + 16 - 16)%nat
            with (8 * ((length (in_argv inp) + length (in_envp inp) + 3)
                       + 54
                       + ((length (in_argv inp) + length (in_envp inp) + 3) mod 2)))%nat
            by lia ];
        rewrite Nat2Z.inj_mul; change (Z.of_nat 8) with 8%Z;
        rewrite Z.mul_comm, Z_mod_mult; reflexivity. }
    intros j n Hjn.
    unfold at_random_ptr. rewrite <- Hlen, nat_to_word_add_merge.
    rewrite <- (firstn_skipn j (at_random_bytes (ed_random rdraw))) in E.
    rewrite <- (firstn_skipn n (skipn j (at_random_bytes (ed_random rdraw)))) in E.
    pose proof (read_at_offset_image segs inp mbase ph entry sp rdraw
                  (pre ++ firstn j (at_random_bytes (ed_random rdraw)))
                  (firstn n (skipn j (at_random_bytes (ed_random rdraw))))
                  (skipn n (skipn j (at_random_bytes (ed_random rdraw))) ++ post)
                  n) as H.
    assert (Hl : length (pre ++ firstn j (at_random_bytes (ed_random rdraw)))
                 = (length pre + j)%nat).
    { rewrite length_app, firstn_length_le; [reflexivity|].
      rewrite length_at_random_bytes. lia. }
    rewrite Hl in H.
    apply H;
      [ rewrite E; rewrite <- !app_assoc; reflexivity
      | rewrite firstn_length_le; [reflexivity|];
        rewrite length_skipn, length_at_random_bytes; lia
      | exact lay_bsb_nw ].
  Qed.


  Lemma cat_envp_ptr_eq : forall k, (k < length (in_envp inp))%nat ->
    cat_envp_ptr (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) k
    = sp + nat_to_word (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top rdraw)
                          (in_argv inp) (in_envp inp) (in_execfn inp)
                        + total_arg_bytes_nat (in_argv inp)
                        + total_arg_bytes_nat (firstn k (in_envp inp))).
  Proof using v inp mbase ph entry sp brk rdraw Hlau. ltac2:(PinC.pin_clear [@v; @inp; @mbase; @ph; @entry; @sp; @brk;
    @rdraw; @Hlau]).
    intros k Hk. unfold cat_envp_ptr. rewrite nth_string_addrs by exact Hk.
    unfold cat_env_base.
    rewrite (cat_string_base_offset v inp mbase sp brk rdraw Hlau).
    rewrite !nat_to_word_add_merge. f_equal. f_equal. lia.
  Qed.

  Lemma total_firstn_ev_bound : forall k,
    (Z.of_nat (total_arg_bytes_nat (firstn k (in_envp inp))) <= 131072)%Z.
  Proof using inp mbase ph entry sp brk rdraw Hve. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp; @brk; @rdraw;
    @Hve]).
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
  Proof using v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_lo Hsp_hi. ltac2:(PinC.pin_clear [@v; @inp; @mbase; @ph;
    @entry; @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_lo; @Hsp_hi]).
    intros k Hk. rewrite cat_envp_ptr_eq by exact Hk. rewrite word_add_nat.
    pose proof struct_av_bound. pose proof lay_bsb_nw.
    pose proof (total_arg_bytes_firstn_le k (in_envp inp)).
    unfold sp_window_hi in Hsp_hi. unfold sp_window_lo in Hsp_lo.
    apply u_Z2bv; lia.
  Qed.

  Lemma cat_envp_ptr_nz : forall k, (k < length (in_envp inp))%nat ->
    bv_unsigned (cat_envp_ptr (ed_top rdraw) (in_argv inp) (in_envp inp)
                   (in_execfn inp) k) <> 0%Z.
  Proof using v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_lo Hsp_hi. ltac2:(PinC.pin_clear [@v; @inp; @mbase; @ph;
    @entry; @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_lo; @Hsp_hi]).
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
  Proof using v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_lo Hsp_hi. ltac2:(PinC.pin_clear [@v; @inp; @mbase; @ph;
    @entry; @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_lo; @Hsp_hi]).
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

  Lemma argv_str_len : forall k, (k < length (in_argv inp))%nat ->
    (Z.of_nat (length (nth k (in_argv inp) [])) <= 131071)%Z.
  Proof using inp Hva. ltac2:(PinC.pin_clear [@inp; @Hva]). intros k Hk. exact (valid_argv_str_len (in_argv inp) k Hva
    Hk). Qed.

  Lemma auxv_words_eq : forall ar ae,
    auxv_words (launch_auxv inp sp mbase) ph entry
      (in_uid inp) (in_gid inp) (in_hwcap inp) ar ae
    = flat_map (fun e => [fst e; snd e])
        (auxv_entries (launch_auxv inp sp mbase) ph entry
           (in_uid inp) (in_gid inp) (in_hwcap inp) ar ae).
  Proof using inp mbase ph entry sp. ltac2:(PinC.pin_clear [@inp; @mbase; @ph; @entry; @sp]). reflexivity. Qed.

  Lemma rnd_facts : forall (Hal : (bv_unsigned sp mod 16 = 0)%Z),
    (bv_unsigned sp
     <= bv_unsigned (at_random_ptr sp (kb_rseq (in_kernel inp))
                       (in_argv inp) (in_envp inp)))%Z
    /\ (bv_unsigned (at_random_ptr sp (kb_rseq (in_kernel inp))
                       (in_argv inp) (in_envp inp)) + 16
        <= bv_unsigned sp + Z.of_nat (length bsb))%Z
    /\ (bv_unsigned sp + Z.of_nat (length bsb) < 2^64)%Z
    /\ (bv_unsigned (at_random_ptr sp (kb_rseq (in_kernel inp))
                       (in_argv inp) (in_envp inp)) mod 8 = 0)%Z
    /\ (forall j n, (j + n <= 16)%nat ->
          rdn segs stk
            (Z_to_bv 64 (bv_unsigned (at_random_ptr sp (kb_rseq (in_kernel inp))
                                        (in_argv inp) (in_envp inp))
                         + Z.of_nat j)) n
          = Some (firstn n (skipn j (at_random_bytes (ed_random rdraw))))).
  Proof using segs v inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_lo Hsp_hi. ltac2:(PinC.pin_clear [@segs; @v; @inp;
    @mbase; @ph; @entry; @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_lo; @Hsp_hi]).
    intros Hal.
    destruct at_random_off as [off [Hp [Hoff [Hmod Hrd]]]].
    pose proof lay_bsb_nw as Hnw. pose proof lay_bsb_len as Hbl.
    pose proof lay_head_bound as Hhead.
    unfold sp_window_hi in Hsp_hi. unfold sp_window_lo in Hsp_lo.
    assert (Hoff16 : (off + 16
                      <= block_head_size (kb_rseq (in_kernel inp))
                           (in_argv inp) (in_envp inp))%nat).
    { rewrite Hoff. unfold block_head_size. lia. }
    assert (Hu : bv_unsigned (at_random_ptr sp (kb_rseq (in_kernel inp))
                                (in_argv inp) (in_envp inp))
                 = (bv_unsigned sp + Z.of_nat off)%Z).
    { rewrite Hp, word_add_nat. apply u_Z2bv; lia. }
    rewrite Hu. split; [lia|]. split; [lia|]. split; [lia|]. split.
    - rewrite Z.add_mod by lia.
      replace (bv_unsigned sp mod 8)%Z with 0%Z.
      2:{ symmetry.
          rewrite <- (Z.mod_mod_divide _ 16 8) by (exists 2%Z; reflexivity).
          rewrite Hal. reflexivity. }
      rewrite Hmod. reflexivity.
    - intros j n Hjn. rewrite <- Hu. rewrite <- word_add_nat. apply Hrd. exact Hjn.
  Qed.

End Layout.
End RefLayout.
