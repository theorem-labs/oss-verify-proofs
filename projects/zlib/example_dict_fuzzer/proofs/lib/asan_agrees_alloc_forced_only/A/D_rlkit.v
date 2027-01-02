(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface D_clx.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_D_rlkit () := "C47Corelib5Lists7ListDef6firstnC35stdpp7tactics<f_equal_helpC47Corelib4Init9Datatypes6lengthC47Corelib4Init9Datatypes3appI47Corelib4Init9Datatypes4list00I47Corelib4Init5Peano2le00C47Corelib5Lists7ListDef5skipnC47Corelib4Init3Nat3addI47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes4list01C56Stdlib6ZArith6BinInt1Z6of_natK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2leC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums8positive02C46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib6ZArith4Znat5Nat2Z6inj_leK47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1Z01K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes8list_indC46Stdlib5Lists4List6filterK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit;filter_idemK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbC47Corelib4Init9Datatypes3fstC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z8eqb_reflC47Corelib4Init5Logic6eq_indC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_insertI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00I47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option01C4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem5wr_atC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subK47Corelib4Init5Logic3and01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewK46Stdlib9micromega5Tauto8GFormula05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3mrdI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clxCclient_static_introK46Stdlib9micromega5Tauto8GFormula06I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Layout<g_read_stageC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3ARTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3accC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9rng_classC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7rt_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9rt_framesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7aclientC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=client_staticc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit<stage_staticK46Stdlib9micromega5Tauto8GFormula07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=af_acc_staticC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7fs_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface6rt_sp0K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7in_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9in_fframeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface@in_fframe_shadowK47Corelib4Init5Logic2or01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit6stk_wrI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:USTACK_TOPC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface;af_acc_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface;checked_dstC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow7acc_subK47Corelib4Init5Logic2ex01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit9wr_at_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface;checked_srcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=af_live_rangeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface<af_acc_stackC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7rt_presC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit=agree_of_presC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:rt_pres_exC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit@agree_of_pres_exC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit@agree_of_pres_fpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs8argv_repC56Stdlib5Arith8PeanoNat3Nat3minC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit8agree_onC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr<u64arr_boundC56Stdlib6ZArith6BinInt1Z3minC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith6BinInt1Z8min_specK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega7EnvRing5PExpr05C46Stdlib5Lists4List>nth_error_NoneK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit9agree_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit<u64arr_agreeC46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>bytes_at_agreeC56Stdlib6ZArith6BinInt1Z3oppC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr6u64arrC46Stdlib5Lists4List9nth_errorC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega=RingMicromega5Psatz05C46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith4Znat5Nat2Z7inj_minC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib5Lists4List6nth_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs:main_frameK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>rw_cells_agreeI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs7MAIN_RAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs7MAINCTXC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs3CLXC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface<af_sp0_rangec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit:argv_agreec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit@main_frame_agreeC47Corelib4Init5Logic7and_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9stdout_st00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kitArw_cells_agree_nwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit?u64arr_agree_nwc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit=argv_agree_nwc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkitCmain_frame_agree_nw".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma firstn_app_skipn' : forall {X} (l : list X) n k, (n <= length l)%nat ->
  firstn n l ++ firstn k (skipn n l) = firstn (n + k) l.
Proof.
  intros X l n. revert l. induction n as [|n IH]; intros l k Hn; [reflexivity|].
  destruct l as [|x l]; [cbn in Hn; lia|]. cbn. f_equal. apply IH. cbn in Hn. lia.
Qed.

Lemma filter_idem : forall {X} (f : X -> bool) (l : list X), List.filter f (List.filter f l) = List.filter f l.
Proof.
  intros X f l. induction l as [|x l IH]; [reflexivity|]. cbn. destruct (f x) eqn:E; cbn; [rewrite E, IH; reflexivity| exact IH].
Qed.

Lemma fd_insert_twice : forall F k e1 e2, fd_insert (fd_insert F k e1) k e2 = fd_insert F k e2.
Proof.
  intros F k e1 e2. unfold fd_insert. cbn. f_equal.
  replace (negb (bv_eqb k k)) with false by (unfold bv_eqb; rewrite Z.eqb_refl; reflexivity). cbn. apply filter_idem.
Qed.

Lemma fd_lookup_insert_same : forall F k e, fd_lookup (fd_insert F k e) k = Some e.
Proof. intros F k e. unfold fd_insert. cbn. unfold bv_eqb. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma wr_at_sub : forall m a n a' n', wr_at asegs m a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> wr_at asegs m a' n'.
Proof.
  intros m a n a' n' (H1 & H2 & H) Ha Hb Hn. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply H. lia.
Qed.

Lemma stk_wr : forall m lo hi a n, stk asegs m lo hi -> lo <= a -> a + n <= hi -> 0 <= n -> wr_at asegs m a n.
Proof.
  intros m lo hi a n (H1 & H2 & H) Ha Hb Hn. split; [lia|]. split; [lia|]. intros i Hi. apply H. lia.
Qed.

Section Checked.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma stage_static : forall i, 0 <= i < 65536 -> client_static (g_read_stage + i).
Proof. intros i Hi. apply client_static_intro. unfold g_read_stage. lia. Qed.

Lemma checked_dst_stage : forall Σ m sp n, ART RT Σ m -> stk asegs m g_read_stage (g_read_stage + 65536) ->
  0 <= n <= 65536 -> checked_dst RT Σ m sp g_read_stage n.
Proof using AF.
  intros Σ m sp n HA ST Hn. unfold checked_dst. split; [|split].
  - intros Hpos. split.
    + apply (af_acc_static RT AF Σ m g_read_stage n HA); [unfold g_read_stage; lia|].
      intros i Hi. split; [apply stage_static; lia| unfold g_read_stage; lia].
    + unfold rng_class. right; right; right. unfold g_read_stage, SEGTOP_A; lia.
  - intros i Hi. unfold aclient. right; left. apply stage_static; lia.
  - eapply stk_wr; [exact ST| lia| lia| lia].
Qed.

Lemma checked_src_stage : forall Σ m sp lo n, ART RT Σ m -> 0 <= n <= 65536 -> SEGTOP_A <= lo ->
  checked_src RT Σ m sp lo g_read_stage n.
Proof using AF.
  intros Σ m sp lo n HA Hn HL. unfold checked_src. split.
  - intros Hpos. split.
    + apply (af_acc_static RT AF Σ m g_read_stage n HA); [unfold g_read_stage; lia|].
      intros i Hi. split; [apply stage_static; lia| unfold g_read_stage; lia].
    + unfold rng_class. right; right; right. unfold g_read_stage, SEGTOP_A; lia.
  - left. unfold g_read_stage, SEGTOP_A in *; lia.
Qed.

Lemma checked_dst_live : forall Σ m sp p k d n, ART RT Σ m -> In (p, k) (rt_live RT Σ) -> p <= d -> d + n <= p + k -> 0 <= n ->
  checked_dst RT Σ m sp d n.
Proof using AF.
  intros Σ m sp p k d n HA Hin H1 H2 Hn. destruct (af_acc_live RT AF Σ m p k HA Hin) as [WR AC]. split; [| split].
  - intros Hp. split; [apply (acc_sub asegs m p k d n AC); lia|]. left. exists p, k. split; [exact Hin| lia].
  - intros i Hi. right; right; left. exists p, k. split; [exact Hin| lia].
  - apply (wr_at_sub m p k d n WR); lia.
Qed.

Lemma checked_src_live : forall Σ m sp lo p k s n, ART RT Σ m -> In (p, k) (rt_live RT Σ) -> p <= s -> s + n <= p + k ->
  rt_sp0 RT Σ - STACK_WIN <= lo -> checked_src RT Σ m sp lo s n.
Proof using AF.
  intros Σ m sp lo p k s n HA Hin H1 H2 Hlo. destruct (af_acc_live RT AF Σ m p k HA Hin) as [WR AC].
  pose proof (af_live_range RT AF Σ m p k HA Hin) as (R1 & R2 & R3). split.
  - intros Hp. split; [apply (acc_sub asegs m p k s n AC); lia|]. left. exists p, k. split; [exact Hin| lia].
  - left. lia.
Qed.

Lemma checked_src_stack : forall Σ m sp lo s n, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN + 64 <= s -> s + n <= USTACK_TOP - 10 ->
  bv_unsigned sp <= s -> checked_src RT Σ m sp lo s n.
Proof using AF.
  intros Σ m sp lo s n HA H1 H2 H3. split.
  - intros Hp. split; [apply (af_acc_stack RT AF Σ m s n HA); unfold USTACK_TOP in *; lia|]. right; right; left. lia.
  - right. exact H3.
Qed.

Lemma agree_stack_pres : forall live frames sp m m', rt_pres live frames sp m m' ->
  agree_on (fun x => sp <= x < USTACK_TOP) m m'.
Proof. intros live frames sp m m' H. apply (agree_of_pres _ _ _ _ _ _ H). intros x Hx. left. exact Hx. Qed.

Lemma agree_stack_pres_ex : forall live frames sp d n m m', rt_pres_ex live frames sp d n m m' -> d + n <= sp ->
  agree_on (fun x => sp <= x < USTACK_TOP) m m'.
Proof.
  intros live frames sp d n m m' H Hd. apply (agree_of_pres_ex _ _ _ _ _ _ _ _ H). intros x Hx. split; [left; exact Hx| lia].
Qed.

Lemma agree_stack_pres_fp : forall live frames sp W m m', rt_pres_fp live frames sp W m m' ->
  (forall x, sp <= x < USTACK_TOP -> outside W x) -> agree_on (fun x => sp <= x < USTACK_TOP) m m'.
Proof.
  intros live frames sp W m m' H HW. apply (agree_of_pres_fp _ _ _ _ _ _ _ H). intros x Hx. split; [left; exact Hx| apply HW, Hx].
Qed.

End Checked.

Section Transport.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Hypothesis AF : art_facts RT.

Lemma argv_agree : forall m m' ap, argv_rep argvb m ap -> agree_on (fun x => ap <= x < USTACK_TOP) m m' -> wmono asegs m m' ->
  argv_rep argvb m' ap.
Proof.
  intros m m' ap (ptrs & ARR & L & STR & SLKS) AG WM. exists ptrs. split; [| split; [exact L| split]].
  - apply (u64arr_agree asegs m m' _ _ ARR); [| exact WM]. eapply agree_sub; [exact AG|]. intros x Hx. cbv beta in *.
    pose proof (u64arr_bound asegs m ap ptrs ARR). rewrite L in *. split; [lia|].
    destruct (nth_error argvb 0) as [s0|] eqn:E0; [| apply nth_error_None in E0; lia].
    destruct (nth_error ptrs 0) as [p|] eqn:Ep; [| apply nth_error_None in Ep; lia].
    destruct (STR 0%nat s0 p E0 Ep) as (_ & P1 & P2). unfold USTACK_TOP in *. lia.
  - intros i s p Hs Hp. destruct (STR i s p Hs Hp) as (B & P1 & P2). split; [|split; assumption].
    apply (bytes_at_agree asegs m m' _ _ B). eapply agree_sub; [exact AG|]. intros x Hx. cbv beta in *.
    rewrite length_app in Hx. cbn in Hx. pose proof (u64arr_bound asegs m ap ptrs ARR). unfold USTACK_TOP in *. lia.
  - intros i s p Hs Hp. destruct (STR i s p Hs Hp) as (B & P1 & P2). destruct (SLKS i s p Hs Hp) as (sl & SL & SLM & SLB).
    exists sl. split; [| split; assumption].
    apply (bytes_at_agree asegs m m' _ _ SL). eapply agree_sub; [exact AG|]. intros x Hx. cbv beta in *.
    pose proof (u64arr_bound asegs m ap ptrs ARR). unfold USTACK_TOP in *. lia.
Qed.

Lemma main_frame_agree : forall m m' usp c0 c1 c2 c3 c4 c5 c6 c7, main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 ->
  agree_on (fun x => usp - 80 <= x < usp) m m' -> wmono asegs m m' -> main_frame m' usp c0 c1 c2 c3 c4 c5 c6 c7.
Proof.
  intros m m' usp c0 c1 c2 c3 c4 c5 c6 c7 (junk & FR) AG WM. exists junk.
  apply (rw_cells_agree asegs m m' _ _ FR); [| exact WM]. eapply agree_sub; [exact AG|]. intros x Hx.
  cbn [cells_size csize Nat.add] in Hx. cbv beta. lia.
Qed.

Lemma MAINCTX_agree : forall Σ Σ' so so' usp ap c0 c1 c2 c3 c4 c5 c6 c7 m m',
  MAINCTX RT OUT_rep ERR_rep XENV LIB argvb Σ so usp ap c0 c1 c2 c3 c4 c5 c6 c7 m ->
  ART RT Σ' m' -> mem_inv asegs m' -> wmono asegs m m' -> stk asegs m' (rt_sp0 RT Σ - ASTK) (usp - 80) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> CLX OUT_rep ERR_rep XENV LIB so' m' ->
  agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m' ->
  MAINCTX RT OUT_rep ERR_rep XENV LIB argvb Σ' so' usp ap c0 c1 c2 c3 c4 c5 c6 c7 m'.
Proof.
  intros Σ Σ' so so' usp ap c0 c1 c2 c3 c4 c5 c6 c7 m m'
    (ART0 & MI0 & CLX0 & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0) ART1 MI1 WM ST1 ESP CLX1 AG.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
  split; [apply (argv_agree m m' ap ARGV0); [eapply agree_sub; [exact AG|]; intros x Hx; cbv beta in *; lia| exact WM]|].
  split; [apply (main_frame_agree m m' usp _ _ _ _ _ _ _ _ FR0); [eapply agree_sub; [exact AG|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia| exact WM]|].
  rewrite ESP. split; [exact ST1|]. tauto.
Qed.

Lemma main_frame_agree_nw : forall m m' usp c0 c1 c2 c3 c4 c5 c6 c7, main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 ->
  agree_on (fun x => usp - 80 <= x < usp) m m' -> main_frame m' usp c0 c1 c2 c3 c4 c5 c6 c7.
Proof.
  intros m m' usp c0 c1 c2 c3 c4 c5 c6 c7 (junk & FR) AG. exists junk.
  apply (rw_cells_agree_nw asegs m m' _ _ FR). eapply agree_sub; [exact AG|]. intros x Hx.
  cbn [cells_size csize Nat.add] in Hx. cbv beta. lia.
Qed.

Lemma argv_agree_nw : forall m m' ap, argv_rep argvb m ap -> agree_on (fun x => ap <= x < USTACK_TOP) m m' -> argv_rep argvb m' ap.
Proof.
  intros m m' ap (ptrs & ARR & L & STR & SLKS) AG. exists ptrs. split; [| split; [exact L| split]].
  - apply (u64arr_agree_nw asegs m m' _ _ ARR). eapply agree_sub; [exact AG|]. intros x Hx. cbv beta in *.
    pose proof (u64arr_bound asegs m ap ptrs ARR). rewrite L in *. split; [lia|].
    destruct (nth_error argvb 0) as [s0|] eqn:E0; [| apply nth_error_None in E0; lia].
    destruct (nth_error ptrs 0) as [p|] eqn:Ep; [| apply nth_error_None in Ep; lia].
    destruct (STR 0%nat s0 p E0 Ep) as (_ & P1 & P2). unfold USTACK_TOP in *. lia.
  - intros i s p Hs Hp. destruct (STR i s p Hs Hp) as (B & P1 & P2). split; [|split; assumption].
    apply (bytes_at_agree asegs m m' _ _ B). eapply agree_sub; [exact AG|]. intros x Hx. cbv beta in *.
    rewrite length_app in Hx. cbn in Hx. pose proof (u64arr_bound asegs m ap ptrs ARR). unfold USTACK_TOP in *. lia.
  - intros i s p Hs Hp. destruct (STR i s p Hs Hp) as (B & P1 & P2). destruct (SLKS i s p Hs Hp) as (sl & SL & SLM & SLB).
    exists sl. split; [| split; assumption].
    apply (bytes_at_agree asegs m m' _ _ SL). eapply agree_sub; [exact AG|]. intros x Hx. cbv beta in *.
    pose proof (u64arr_bound asegs m ap ptrs ARR). unfold USTACK_TOP in *. lia.
Qed.

Lemma MAINCTX_agree_nw : forall Σ Σ' so so' usp ap c0 c1 c2 c3 c4 c5 c6 c7 m m',
  MAINCTX RT OUT_rep ERR_rep XENV LIB argvb Σ so usp ap c0 c1 c2 c3 c4 c5 c6 c7 m ->
  ART RT Σ' m' -> mem_inv asegs m' -> stk asegs m' (rt_sp0 RT Σ - ASTK) (usp - 80) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> CLX OUT_rep ERR_rep XENV LIB so' m' ->
  agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m' ->
  MAINCTX RT OUT_rep ERR_rep XENV LIB argvb Σ' so' usp ap c0 c1 c2 c3 c4 c5 c6 c7 m'.
Proof.
  intros Σ Σ' so so' usp ap c0 c1 c2 c3 c4 c5 c6 c7 m m'
    (ART0 & MI0 & CLX0 & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0) ART1 MI1 ST1 ESP CLX1 AG.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
  split; [apply (argv_agree_nw m m' ap ARGV0); eapply agree_sub; [exact AG|]; intros x Hx; cbv beta in *; lia|].
  split; [apply (main_frame_agree_nw m m' usp _ _ _ _ _ _ _ _ FR0); eapply agree_sub; [exact AG|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia|].
  rewrite ESP. split; [exact ST1|]. tauto.
Qed.

Lemma path_agree : forall m m' usp path s, bytes_at asegs m path s -> usp - 80 <= path -> path + Z.of_nat (length s) <= USTACK_TOP ->
  agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m' -> bytes_at asegs m' path s.
Proof.
  intros m m' usp path s B H1 H2 AG. apply (bytes_at_agree asegs m m' _ _ B). eapply agree_sub; [exact AG|].
  intros x Hx. cbv beta in *. lia.
Qed.

End Transport.
