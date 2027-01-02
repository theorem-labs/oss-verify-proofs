(* reloc-zl14c *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ModelAmb.
From Stdlib Require Import ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg Nodes Hoare Frame MmapSim AllocSim FileSim AgentLib ArgvEnv MuslStrlen RefLayout SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX SymDriveH4 Spec LibWritev RefNodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9ExitBase S9Exit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9MemcpyBase S9Memcpy S9Memchr S9Strnlen S9Startup S9StartupFacts S9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LibTail ArgvSpan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9OpenFail_defs S9OpenFail_tail2.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9OpenFail () := KReplay.lz_vm "#$0XI47Corelib4Init5Peano2le00K!s@19Datatypes3nat02!sEA1C!sE;6lengthI45stdpp9bitvector;definitions2bv!tO/7Numbers7BinNums1N!tN/!sD38positive!sKI3C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW:S9OpenFail8!s/'9of_blockAC8!tCtSpec5t_die!t'z?msg_cannot_open!vW~!vW33fs0I!yi;4list00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!y/G1!t?<6option0!ta35Logic2eq0!t{=!|,$0!whu6SymRun7vals_evC9!wbx;S9MainEntry2p1!t4u=SymExec2Sound4SX2S7regs_ok!z,~!z,4ENV!v`z?!t=,_defs3srA!uP~!uP37RC_a1_!x$~!x$/know_ok!}P;?!s<23Run<run_segments!v7u5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,!}nuRunCtx6rc_inp!t-|5rc_s!t,~rc_mb!|A~!|A0knAC56Stdlib6ZArith6BinInt1Z2leC!#?B?;bv_unsigned!#?I=Z02!}M~!}M3:path_facts!#9J73and!#9+v8PropExec3rdn!#C:13Nat3addK!#;MB!#Cs<3appK!#=M@2!wtA7Z_to_bv!wp@1!t2B1!yD<3add!#=[9x00!s]<6of_natI!wVuShapeAlg8realizes00K!#6<M6config01!yA~4mkst!zI~3fx!{P~c7seg_rom!~<~!~<36model!uK~c9u64_range!#5o=t!{m=pow!v-~!v-38path_l!#J`~!#J`3;openat_regs!|'~4getrK!#R;C!#4`2!#3{$4True01!#5h@4BvWfC5!~rJSys4Uapi8AT_FDCWDI!#6G>!#5H<5ldiffC6!tEM2Fs4OpenBopen_ignored_flagsK!#MM:!uqBD!#8[%_obligation_1!#E3J>Riscv!sE+:fetch_word!x}u9SymDriveX6ECALLW!z0vRefNodesArz_!{B&toolong!uF~X?is_ecall_!uO&!}x~!}x2=!#6D$_halted!#3A~!#3A2!tG&lazy!#@y+5Lists7ListDef6first!#Ay2!{@%8eq_ind_r!#B?6subC4!}'&9micromega;ZifyClasses;rew_iff_rev!#7h<max!sC=!t3E5mkrel!u587iff_sym!t,34Znat5Nat2Z7inj_iff!t3B6mkapp2!so+5!sn$8PeanoNa!v-,!t7=;inj_sub_max!t;B7!vU&!st>6inj_le!sH>9is_nonneg!v{<8max_spec!#Dv8or!#6T=>pow_po!t2'I!#8c<!sj=:pow!sf+!v04:ZM!v;,!s_$!|:$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#;f-!#:E53!t6K2!u\N1!sR66VarMap1t!tA8!sD,!sbA2I!sD?!wP75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#dt<uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!yg>5PExpr!sI8!st13Op2!tg8!sp24!sIE!#p,<!w,%!veG3!u#I1!#TNC2!soI3!yP<8B!tb&!sH6!|]-CZ!sT$Checker_sou!z,?bool!#sl=!sF%1!t@A=!t@0!sR6!|u&4find!#:{76!#=2$!sa+!#=l$4List9app_nil_r!sD7:!#>/$_ap!#_<u7SeqExec:rdn_!#?@%!#C[}9rd!sM&!vB3!#x]%t!#<3Ct!#=k?add!#>|Badd!|eE3!#i,~!#i,+u_small!t^E7!y072In!#ap~!#ap7nonul!#eUy!tD-9I!zM+!|[73not!#NMJ5State9TASK_SIZE!vQ~!vQ3D!vQ$below_task_size!tN~!tN3Aafter!#Ns&fail!vSQ<ENAMETOOLONG!#Ph}?!#Ph+empty!#Te73and!#{q3!sA%5False00!vy~!vy3G!xI7_lt!#t0N:valid_argv!w^Q7in!s\V6ENOENT".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.fx0.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9OpenFail_defs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9OpenFail_tail2.S0OpenFail_tail OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9OpenFail_tail2.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.
(* the entry pc as the launch block sees it. *)
Local Notation ENT := (Z_to_bv 64 (Z.of_N SrcO_zlib_zlib_uncompress_fuzzer_repro.M.init_pc)) (only parsing).
Local Notation RPH := SrcO_zlib_zlib_uncompress_fuzzer_repro.M.phdrs (only parsing).

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma errno_ret_range : forall e, (1 <= e <= 4095)%Z ->
  (2 ^ 64 - 4095 <= bv_unsigned (errno_ret e))%Z.
Proof. intros e He. unfold errno_ret. rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  replace ((- e) mod 2 ^ 64)%Z with (2 ^ 64 - e)%Z; [lia|].
  apply Z.mod_unique with (q := (-1)%Z); lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma In_firstn : forall {A} (l : list A) n x, In x (firstn n l) -> In x l.
Proof.
  intros A l n x H. rewrite <- (firstn_skipn n l). apply in_app_iff. left. exact H.
Qed.

Lemma openat_errnos_range : forall e, In e openat_errnos -> (1 <= e <= 4095)%Z.
Proof.
  intros e He. unfold openat_errnos in He. cbn in He.
  unfold ENOMEM, EACCES, EMFILE, ENFILE in He. lia.
Qed.

Section OpenFail.
  (* over the launch input (argv = [a0s; path] by Hav), the ruled VLAUNCH + LOK, and
     the launch's channel reader (valid_input's in_channel_reader; LibWritev's premise). The start model is
     Run.init_config's (with_vdso over init_model); fs0 names its file system. *)
  Variable sp0 : word.
  Variables a0s path : list byte.
  Variable inp : ProcInput.
  Local Notation envv := (in_envp inp) (only parsing).
  Variable rdraw : EntryDraw.  (* [comment removed for export] *)
  Variable tid : word.
  Variable regs0 : bvmap 5 word.
  Variable mem0 : word -> option byte.
  Variable brk : word.
  Variable mbase : word.
#[local] Instance RC_a1_1 : RunCtx := mkRunCtx inp sp0 mbase.
  (* [comment removed for export] *)
  Variable lim : Z.
  Hypothesis Hav : in_argv inp = [a0s; path].
  Hypothesis Hva : valid_argv [a0s; path].
  Hypothesis Hve : valid_envp envv.
  Hypothesis Hvl : valid_launch inp.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp0 brk mbase rdraw) inp.
  Hypothesis Hcr : in_channel_reader inp = true.
  Hypothesis Hvsp : valid_sp sp0.
  Hypothesis Htid : (0 < bv_unsigned tid < 2 ^ 22)%Z.
  Hypothesis ME : main_entry sp0 inp mbase rdraw tid regs0 mem0.

  (* [comment removed for export] *)
  Definition ENV (vals : list word) : env := Env (vals_ev vals) (blobs_ev (blobs0 a0s path)).
  Definition model0 : Model :=
    with_tid tid (with_vdso (vdso_run_init (ed_vdso rdraw))
                   (init_model (segments_reserved RSEGS) brk mbase sp0 lim inp)).
  Definition fs0 : Fs := m_fs model0.
  Lemma model0_rdr : m_channel_reader model0 = true.
  Proof. exact Hcr. Qed.
  Lemma Hva_inp : valid_argv (in_argv inp). Proof. rewrite Hav. exact Hva. Qed.

  Let SPlo : (0x7fff80000000 <= bv_unsigned sp0)%Z := proj1 Hvsp.
  Let SPhi : (bv_unsigned sp0 <= 0x800000000000)%Z := proj1 (proj2 Hvsp).

  Lemma model0_halted : m_halted model0 = None.
  Proof. reflexivity. Qed.
  Lemma model0_lazy : m_vm_lazy model0 = [].
  Proof. reflexivity. Qed.
  Lemma model0_fd2 : fd_lookup (m_fds model0) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)).
  Proof. reflexivity. Qed.
  Lemma model0_fs : m_fs model0 = fs0.
  Proof. reflexivity. Qed.

  Lemma path_nonul : ~ In (Z_to_bv 8 0) path.
  Proof.
    destruct Hva as (_ & _ & _ & Hn & _). inversion Hn as [|x l Hx Hl]; subst. inversion Hl; subst. assumption.
  Qed.
  Lemma path_len : (Z.of_nat (length path) <= 131071)%Z.
  Proof.
    destruct Hva as (_ & _ & Hl & _). inversion Hl as [|x l Hx Hl']; subst. inversion Hl'; subst. assumption.
  Qed.
  (* [comment removed for export] *)
  Lemma path_below_task_size :
    (bv_unsigned (p1 inp rdraw) + Z.of_nat (length path) <= TASK_SIZE)%Z.
  Proof.
    pose proof (argv_str_below_task_size inp mbase sp0 brk rdraw 1%nat Hlau ltac:(rewrite Hav; cbn; lia)) as H.
    unfold p1. rewrite Hav in H |- *. cbn [nth] in H. lia.
  Qed.
  (* the strict form, for RefNodes.path_at's TASK_SIZE conjunct. *)
  Lemma path_below_task_size_lt :
    (bv_unsigned (p1 inp rdraw) + Z.of_nat (length path) < TASK_SIZE)%Z.
  Proof.
    pose proof (argv_str_below_task_size inp mbase sp0 brk rdraw 1%nat Hlau ltac:(rewrite Hav; cbn; lia)) as H.
    unfold p1. rewrite Hav in H |- *. cbn [nth] in H. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma path_facts :
    rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem0 (p1 inp rdraw) (length path + 1) = Some (path ++ [Z_to_bv 8 0])
    /\ (bv_unsigned sp0 <= bv_unsigned (p1 inp rdraw))%Z
    /\ (bv_unsigned (p1 inp rdraw) <= bv_unsigned sp0 + 2107576)%Z
    /\ exists t8, rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem0 (Z_to_bv 64 (bv_unsigned (p1 inp rdraw) + Z.of_nat (length path))) 8 = Some t8.
  Proof.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi.
    destruct (main_str sp0 a0s path inp mbase brk rdraw tid regs0 mem0 Hav Hva Hvl Hlau Hvsp ME 1%nat ltac:(lia)) as (Sr & Slo & Shi & Slen).
    unfold p1. rewrite Hav in Sr, Slo, Shi, Slen |- *. cbn [nth] in Sr, Slo, Shi, Slen.
    split; [exact Sr|]. split; [exact Slo|]. split; [lia|].
    pose proof (lay_bsb_nw Sv48 inp mbase RPH ENT sp0 brk rdraw Hvl Hlau ltac:(unfold sp_window_hi; lia)) as Hnw.
    destruct (read_word_stack Sv48 (run_segments RSEGS rc_inp rc_sp rc_mb) inp mbase RPH ENT sp0 brk rdraw 1 (length path) Hlau
                ltac:(rewrite Hav; cbn; lia) ltac:(rewrite Hav; cbn; lia) Hnw)
      as (t8 & Hl8 & Hr8).
    rewrite Hav in Hr8. cbn [nth] in Hr8.
    exists t8. rewrite w_add_nat in Hr8.
    pose proof (u64_range (cat_argv_ptr (ed_top rdraw) [a0s; path] envv (in_execfn inp) 1)).
    rewrite (main_entry_rdn_above sp0 inp mbase rdraw tid regs0 mem0 ME) by (rewrite u_small by lia; lia).
    pose proof (rdn_wmem_stack (run_segments RSEGS rc_inp rc_sp rc_mb) inp mbase RPH ENT sp0 rdraw) as Hw. unfold wmem in Hw.
    rewrite Hw by (rewrite u_small by lia; lia). exact Hr8.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Theorem ref_open_fail_errno : forall e vals R M,
    (1 <= e <= 4095)%Z ->
    length vals = 41%nat -> vals_ev vals 0 = sp0 -> vals_ev vals 40 = errno_ret e ->
    vals_ev vals 2 = p1 inp rdraw ->
    regs_ok (ENV vals) (sr_upd srA (ridx 10) (EVar 40)) R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV vals) M knA ->
    (forall x : word, (bv_unsigned sp0 <= bv_unsigned x)%Z -> M x = mem0 x) ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x20ad8) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros e vals R M He HL P0 P38 P2 HR HK Habove.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi. pose proof path_len as HPl.
    destruct path_facts as (Sr & Slo & Shi & t8 & Ht8).
    pose proof (u64_range (p1 inp rdraw)) as Hpr.
    rewrite <- model0_fs.
    eapply (of_tail sp0 (blobs0 a0s path) model0 Hvsp model0_halted model0_lazy model0_fd2 model0_rdr path (p1 inp rdraw) t8 vals);
      try eassumption.
    - apply path_nonul.
    - rewrite P38. apply errno_ret_range. exact He.
    - lia.
    - apply path_below_task_size.
    - rewrite <- Sr. apply rdn_agree. intros j Hj. apply Habove. rewrite u_small by lia. lia.
    - rewrite <- Ht8. apply rdn_agree. intros j Hj. apply Habove. unorm. lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma of_blockA : forall T,
    (forall vals R M,
       length vals = 40%nat -> vals_ev vals 0 = sp0 -> vals_ev vals 2 = p1 inp rdraw ->
       regs_ok (ENV vals) srA R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV vals) M knA ->
       (forall x : word, (bv_unsigned sp0 <= bv_unsigned x)%Z -> M x = mem0 x) ->
       realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x20ad4) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) T) ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148cc) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) T.
  Proof.
    intros T HA.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi.
    pose proof (main_regs_ok sp0 a0s path inp mbase rdraw tid regs0 mem0 Hav Hvsp Htid ME) as HR.
    pose proof (main_know_ok sp0 a0s path inp mbase brk rdraw tid regs0 mem0 Hav Hva Hvl Hlau Hvsp Htid ME) as HK.
    change (E0 sp0 a0s path inp rdraw tid regs0) with (ENV (vals0 sp0 inp rdraw tid regs0)) in HR, HK.
    set (vals := vals0 sp0 inp rdraw tid regs0) in *.
    assert (HL : length vals = 40%nat) by (subst vals; unfold vals0; rewrite length_app, junk_vals_length; reflexivity).
    assert (P0 : vals_ev vals 0 = sp0) by reflexivity.
    assert (P2 : vals_ev vals 2 = p1 inp rdraw) by reflexivity.
    clearbody vals.
    pose proof model0_halted as Hh.
    run_blk_keep scr0 40%nat.
    apply (HA vals); try assumption.
    intros x Hx. rewrite EQM. apply (mem_denot_above (ENV vals) mem0 _ 0%nat 0x94000);
      [vm_compute; reflexivity | cbn [ev ENV]; rewrite P0; lia | cbn [ev ENV]; rewrite P0; lia | lia].
  Qed.

  (* [comment removed for export] *)
  Lemma openat_regs : forall vals R,
    vals_ev vals 2 = p1 inp rdraw -> regs_ok (ENV vals) srA R ->
    getr R 17 = Z_to_bv 64 56 /\ getr R 10 = AT_FDCWD /\ getr R 11 = p1 inp rdraw
    /\ Z.ldiff (bv_unsigned (getr R 12)) open_ignored_flags = 0%Z.
  Proof.
    intros vals R P2 HR. repeat split.
    - regv HR (17 : reg). reflexivity.
    - regv HR (10 : reg). apply bv_eq. reflexivity.
    - regv HR (11 : reg). cbn [edenot ev ENV]. exact P2.
    - regv HR (12 : reg). vm_compute. reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma after_openat_fail : forall e vals R M,
    (1 <= e <= 4095)%Z ->
    length vals = 40%nat -> vals_ev vals 0 = sp0 -> vals_ev vals 2 = p1 inp rdraw ->
    regs_ok (ENV vals) srA R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV vals) M knA ->
    (forall x : word, (bv_unsigned sp0 <= bv_unsigned x)%Z -> M x = mem0 x) ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst (regupd R 10 (errno_ret e)) (v_addi (Z_to_bv 64 0x20ad4) 4) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros e vals R M He HL P0 P2 HR HK Habove.
    rewrite v_addi_pc4 by lia. change (0x20ad4 + 4)%Z with 0x20ad8%Z.
    lazymatch type of HR with regs_ok _ ?sr ?Rc =>
      pose proof (env_app_regs vals [errno_ret e] (blobs_ev (blobs0 a0s path)) sr Rc ltac:(rewrite HL; vm_compute; reflexivity) HR) as HR2 end.
    pose proof (env_app_know (run_segments RSEGS rc_inp rc_sp rc_mb) vals [errno_ret e] (blobs_ev (blobs0 a0s path)) M knA ltac:(rewrite HL; vm_compute; reflexivity) HK) as HK2.
    change (Env (vals_ev (vals ++ [errno_ret e])) (blobs_ev (blobs0 a0s path))) with (ENV (vals ++ [errno_ret e])) in HR2, HK2.
    eapply (ref_open_fail_errno e (vals ++ [errno_ret e])); try eassumption.
    - rewrite length_app, HL. reflexivity.
    - rewrite vals_ev_app_l by (rewrite HL; lia). exact P0.
    - rewrite <- HL, <- (Nat.add_0_r (length vals)). rewrite vals_ev_app_r. reflexivity.
    - rewrite vals_ev_app_l by (rewrite HL; lia). exact P2.
    - apply regs_set_a0; [exact HR2|]. cbn [edenot ev ENV].
      rewrite <- HL, <- (Nat.add_0_r (length vals)). rewrite vals_ev_app_r. reflexivity.
  Qed.

  (* [comment removed for export] *)
  Theorem ref_open_fail_toolong :
    (4096 <= length path)%nat ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148cc) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9OpenFail ()) [] "#'$Gp%1p%2p%3p%4p'2g0000S10g000JS11Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg000iS12O1O1S13O1S14O1S15O1S16O1S17O1S18O1S19O1!s$aS1:!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$%S1;g001HS1<g001hS1=g002KS1>g002iS1?Q!s%$g003NS1@!s[%AO1S1BO1S1CO1S1Dp,4pathO2S1EO2S1Fg0043g005hg007E!sF'1g008lO2S1Gg00:[S1HQ1=Q1>Q!t6'Q1B!t1%IO1S1JO1S1KO1S1L!sb$;;Q!tg$;gS1M!sT$!t_&NO1S1OQ1LO2Q1Lg00<LS1PQ1DO1S1QpB1000g00<nS1Rg00=HS1SQ1<Q1Lf2O2Q1:O3Q1R!sa%=gS1Tf3Q12O2p,3sp0!sC'Q1Tf4Q13O2g00?Hp,3inpp,5rdrawO2S1UO3g00@ng00B[S1Vf5!u,$DJg00F5S1WO1f4!sJ$Ghg00IUg00JNg00L_Q1W!sR$N?!s0'O^!s0$O4S1XQ1Vf6O1f4g00Q=!s>&!t}%RhS1Yg00SDS1ZQ1K!u%&2S1[Q!s7$f!s3$\O2!u;$Qf7f1O1p,4mem0f1O1O3!v>%i201xpB1120p,4SPloQ!t#%nS1]!wg-!s%wM!s%O!xb&^!{57_!s1,`!sF5!s$QS1aQ1[O2!v+$hiQ1YQ1[Q!v&~!v&%!s%A!{y$b!ts/cO1!s$iS1d!{@$TLg00VBS1e!yH$PQ1H!|X&fO1S1gg00V]S1hQ1X!y]&Q1Ug00X<Q1EQ11Q12O1O2S1iO4S1jg00XSS1kQ1fg00Y5S1lQ!#39'g00YRS1mQ1Dg00Z2S1nQ1Cg00ZXS1oO2S1pg00[6S1q!tR$O3S1rO3S1sO2S1tO3S1uQ1e!wb'ZQ1KQ1UO2S1vO2S1w!sB'vg00[VS1x!x14!ym+?!s+'?!s2-MQ!w3/!vT9yO2O2S1zg00\3Q1f!s%$RQ1gQ!vB1n!tk$x!t[%\MS1{Q1EO1S1|O2S1}O2Q19O4Q!vH$!}k%~O3i212t8pB0121O2S20O2S!s0%2O2!uT$uQ22g00\mS23Q1Xg00^SS24g00_HS25g00`hS26f;!tP']!uY4?!uz4MQ1I!ul>2S27f:g00bGQ1XO1S28O5g00cjS29O2Q1GO3f0!tj%!ts$wQ21Q!tn$Q24Q25Q26f?Q27f>Q28O5Q!s\0!sS$1eQ1zQ20!s\3CQ27fB!s\6zQ20g00e\Q1UO1!xg'oQ1v!{<$gAS2:!wB%g]S2;!u~'!#3T$2<!s6$JO1S2=O2S2>O2!s]$h:!sm$|!sE$MQ!#3\$S2?!sC$infIfHfDfCO4Q!|=&Lg00keS2@fHg00mES2AQ1O!se'!#:|$2Bg00mhS2Cg00nDS2DQ1OQ2BO2dO3O2!wo4?Q!#5D$S2E!wE'FO3!t@+Q2@fHQ!t6,?Q1NO1S2GO1S2HQ2CQ!t/&H!t/&g00ngS2I!sj>M!sj&!v0$K!sj-K!ts+UO3Q1Rg00oaS2Lg010?S2M!};&!ta5?!#7c+!uB%N!s|-N!s|&O2g010^S2OO2Q1o!s9%!{O&!tu'I!s~&2BQ2CO3S2PO2Q!v/4!sL+H!sL&QO2Q!ui4!sL+K!sL&R!uP,Q2LQ!uF/!sR+N!sR&S!ti$!ty0!zl3JQ27fI!zl6!tO'KQ!u59LQ!u#9LQ!tq?LQ!tc8!sg/M!t#:M!t#@M!t#6!ub3NQ27fM!ub>O!tI:P!tI@P!tI7!se/Q!se@Q!se4!u-3RQ27fQ!u->S!t/@T!t/4g011eS2TQ1P!#F]&IO1S2UO1S2VO1S2WQ1kQ2VQ2AQ2U!|~'MQ!~=&1S2Xg012?Q2UQ2XO2!x5'RQ2Wg0132!u6$7O2!sm%g0144S2YO2O3S2ZdQ2Zg015W!sL$6fVQ27fUQ29Q2Yf0g017Dg0190g01:if:f6f1g01<`S2[Q1DQ1;!#H}&3S2\Q1Gg01=?S2]Q1LQ1U!s+$!#:|+fVf0Q1;!#:V&Q2\O2O3i221bpB0122Q2]Q1fQ1lQ1DQ2\Q!t3$g01=]Q1;Q1EO2S2^Q1rO3O3!#<$&ff0Q2\O3i231l!sm$3g01>4S2_!sF$SQ12Q2^O3S2`!wX&1og01>_S2a!s1%?<S2b!vx$cO1S2cQ1|O2S2dO2S2e!wi$?YS2fQ1S!sd$RQ1SO1Q1{!su%O1!t3$Sg01@>!t0'{f1!sI$f0O1!xx%1Sf1f0!st$@[!s1$!ur$41y!u'$4!s+$0S2gQ12Q1oQ2T!ty%O2Q2^Q2eg01A>S2h!t;%!tZ&!s%$g01Ad!t]$!s%$!s=&a!sk$b!t8&2i251m!t2$5i261n!s1$6g01BDQ1;Q2c!t?&2cO2S2iQ1EQ1|!tS'!v,$jOBO<g01BkS2k!vy'<Q1LfWO2S2l!#M0'!uv$Q2lO1S2m!#7x+2G!zo'nO3S2oQ!vp?2gQ2lQ2m!td'mO2Q1:Q2n!s7'nO2S2pO<fTO4Q2oQ2kQ1FQ1YQ!x,+q!t/-0!t&$Yg01CRS2r!uh'!u]+jO<S2sfYO4Q2qg01D4S2t!#BP$2u!#>Z&!s|$vQ2t!um&ZO2S2wO1!sF'{Q2wO1O2g01D!s8$2d!s3$E;S2xQ1eQ2:!s<'!~y'eQ!#;g&e!u2$d!x_$S2y!sG,!#8|+e!xZ%EUS2zQ2<Q!#?c${!s}'<O2S2|!t[&2=O2!s?'>O2!#Nt$!s+%S2}!sK'!sY$~g01F=S30g01FYS31!t&%f1O3pB0000i272Ha!yG$7S32Q2~Q30!si'!t'/!sF$3Q!tl%!xf%2J!xa$34O2S35Q!tn+34!tn,;Q2<!s7$S36!ty237!t<&!td%34!td,!t^'8!t^0!sh0!sF$9p-0p-0!{}&1mg01G=S3:g01GiS3;g01HUS3<!v{%I>!s-&g!s-%JH!#?m$2g01JfS3=!sk$3O2S3>O3Q!s6&2O2S3?!~:$KOS3@O2Q1qQ3:!~Z%H!s0$g01L;S3A!s~%LYS3B!{Q$f1Q!s;'M7S3CQ2Lf!sv$Df2Q!sJ&O4O4g01MUS3E!s7$g01N3S3Fg01NWS3G!s;'OBS3Hg01OaS3IQ3Ig01PAS3Jg01PaQ!sN&Q3HQ!sD$Q!s?$QES3K!sB;iS3L!sB:RMS3M!u/%S8S3NQ!#4]%S3Og01S[S3Pg01TBQ2LQ!sD%2cO2S3Qg01TeS3!#3/$NO2S3SO3!uW$UHS3TO7g01UhS3U!tG7f4O6O7Q!u$9Q!sZ:5O6Q!u>9Q!u9$Q!t[&@O2S3Vg01VLS3WQ3OO4Q3TO7O7!tc$W3S3XQ3IO1Q3F!st9!t3@Qg01WUS3YQ3S!t$&S3ZQ!sz+!sc@OQ3WQ3V!t`'8O8g01X<!sY,JO2S3[g01X^f0f2Q2Tg01YPS3\g01Z0S3]!#3~$!s6%Pf0f2O2Q3]O3dg01[<!x-%f1O3O4S3^i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!}M$;i2<4__x2!s4$<i2=4__p!sB%=i2>4__p!sB%>!}T0!#5}/bQ2cf1O2O2!#_^$ef!#9T%f0!#F+,YQ2c!|>%_!#=t'f2!#]>&!~i-;!s+$<!s+$=!s+$>f0Q!#6h&f5Q2dO3Q1|f5f6f9O6i2?7__arith!uX$?i2@7__sat19!s7$@i2A!s7%20!s7$Ai2B!s7&1!s7$Bi2C!s7&2!s7$Ci2D3z18!s3$Di2E3H!s3&Ei2F5cstr!sq%Fi2G4cstr!s4$Gi2H6Hlong!sD%Hi2I3HL!s3%IO4Q2`g01[[S3`!#@~%1SQ1R!#B%4f0!#As&2\O3!#>A'\7!sK%!y6%!s\4!sw$!s],eQ2^f0O6i2J1H!tQ$J!sN';Q1sO3S3ag01\U!#DO/Q1rO4O6!t/&3a!sq$Q3`!s4&!#XU0fWQ1U!#DX%~!tw&3g01]4Q1XfVQ1i!sF$sQ1;!si$gQ1j!s+$!si4iO4f0O3i2K1o!sm$Kg01^Y!sm$!#Yc'!st%Sg01`?S3bf0Q1iO2fR!#Y}-!#CY%O2S3cO2S3dQ2]!}N$c!z2$YQ1[f0O2i2L1z!t7$LQ2kQ3bf1!ss$!{;$!#DC%x!#Uy&@!sv%eO2S3f!#@<+3bQ1{Q2:g01`Wf1!s^'!#Bj%!tU&Q1iQ3eQ!#D>9a9!#D>+1xg01aY!#@y'!#_\&!tQ'!t#'!t_'OBS3gO<f0O4S3hQ3fQ!#Cu1[O2S3i!#Cu13iO1S3jQ2nO3S3k!#CcB3iQ3j!tH&3j!#Cc+pO<fXO4S3lQ3k!#C[%2qQ2sf]O4S3m!s3$uQ!#Be-^O2S3nO1S3o!#Bh+3n!vz%pQ2tf6!#C&,f6!s?%qQ2{Q2}Q32Q33Q35Q37Q38Q39!ve+Q1mQ3:Q3;Q3<!tu$>!s/'!#>3$!#cB&Q3?O3S3rO3Q!#>80S3s!#>;&!#=y$Q3Df1Q!#=y$3O2S3tO4Q!#=h%!#9HXOQ3Y!#:[&M!yg+u!#8s%Q!#:L_V!t&-?!t&+v!t&4!skDg01b<S3w!s7$vQ3uO3!#:d,Q3[Q3^!#9\$!#9P$!#9G$!#9?$!#97&M4__x!~g%M!wh-Y!#8<$2Q1Yf1!s/'2Q1xf3f4O2!#D|0!#8U3Mf0Q1{f<O1!~?$[f5fSO5!#8<&N!#8<%!td%N!#8B$!#87$!#8+&O5cstr!#8;$O!#7_$!#7W$!#7M$!#7F$i2P3Hj!#7S$P!#Ua%3!#J8$b_Q3cQ!|s%!{X%!{H/3oQ!z~,!zoG!zr6!zi%7O2!s716!s735!s7,>!{7$!s$%!{8&!s{88!sj34O2Q3r!s]-!{o'!#G'+!{n'!s+%t!#F`-!#G-&!|-&4O2f4!#F~-!|7gv!|#hvQ3PQ!{5&S!#FY%!#7u,x!{E+!t5aS!u%$!#G_$?O2!~2n!u1%!~8%AO2S3y!u<'yO2!u4jy!t8$V!srn!tp%d!v$j!st%aO2!t&$y!sz4K!y{\w!w0'vO3S3z!t$+!sa@zQ3Pg01dL!tk,2<O2Q1K!#6'+7O8!s$/!#67F!#6/$i2Q4__x!#\Q$QQ!#36/Y!#Ij$2Q2:!#67$4!#>H,2Q1Yf5!z=$Q1Yf3Q1xf5!y<%!s7$6f4!s/%7!w_$!st$af8O2!#p`,xf7f8O2S3{!#A<$3{Q!#p?$!#7A1!s+A!#7_1!s+$Qf0Q1|Q1[!#7k+f5f:fLfOfSf[f\O;!#7r$!#7g:!#7^@!#7W$O2O6O2i2R2Hj!v^$Ri2S1!s1%SO6Q1tfJO6Q2_Q10Q1;!#Cs$!#\u$3eO2!#\r4Q!#\m/iQ3eQ3gO<!#BC2XO2S3|!#BC2|O1S3}!#BC%~!#BCC|Q3}!#BC&}!#BC0UO4S40Q3~!#BC/ZO4S41!#BC/3iO1S42!#YV&jO2S43!#:&>!#8E%!#8A+CQ2L!yy$!#7h_Q!#3W9!s[F!}H+!#7A+!|MC!|&&2cf0!x>+1xf1!|'/!z[/!zI$f7O2!z0F!z&6O4O8Q2\f0O6!s7$JQ2@fVQ2RO2S44f2O6g01doQ1DQ1pQ2\O3S45g01eFg01g<!$%Z+!zA$pf0O5O1i2T3Hi!#fh$Tg01hhQ45O1eQ!#ke/YQ1xQ1\Q2cO2g01iAS46O!#TK$2g01j9!sI$}Q46O2Q!yH%!y8/42Q!x}A!s%%!#G19!#>F&3!#>$OZ!#8I`!x}+SO3!#>U9!sfIQ!sf2!#7<P!v;-_!wM%f1f3!#X<&!s6$2!w\$f3!#FFF|Q46Q1vf7f9!#FB&!zDS!z9&!z/+l9g01n6S47fWfVfUQ2CQ30!~?5!x%%!w},!#<&Vx!#=z,!#~B-A!#~B'48O2S49!#<>G49!su1_O1S4:!#>y'O7!wm;!#:W&!#Ry%48!wR%48Q!se$2f!#I>$?i2U7liafas!#^>$U!s_37!s_&7!s_&efTfSfRfQfPfOO;ODi2V2H!wK%Vi2W3A1!}'%Wi2X3A1!#^k$X!#qu$n200100001012!s/$!#iv%Ji2Y3A1!s3%Y!sS+1!sS;Z3A17!s3$Z!sS'1!sS4i2[1a!tg$[i2\3HPl!s3$\i2]3Hp!#]%$]i2^2_H!sq$^i2_3Shi!s3$_!s~=!tS'`3Sl!#Z'$`!u$Ea2Sr!s2$a!t#?!tz%b3Hhi!s3$bi2c3Hlo!s3$ci2d6Habove!sp$di2e2HK!s2$ei2f2HR!s2$fi2g2P!wL%gi2h2P!tT%hi2i2HL!s2$ii2j1M!s1$ji2k1!s`%ki2l4vals!s4$lO2i2m5Hlong!s7$mo").
Qed.

  (* [comment removed for export] *)
  Theorem ref_open_fail_empty :
    path = [] ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148cc) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9OpenFail ()) [] "#&l7p%1p%2p%3p'2g00<nS10g00:[S11g001hS12g002KS13g002iS14Q!s%$g003NS15O1O1S16O1S17O1S18O1S19O1S1:p,4pathg00[6S1;Q!s=%<O3g0043g005hg007E!sN&O1g008lO2S1=Q11Q12Q13Q!t>'Q17!t9%>O1S1?O1S1@O1S1A!s]$;;Q!to$;gS1B!sT$!tg&CO1S1DQ1AO2Q1Ag00<LS1E!tY&FpB1000Q!uj$=HS1Gg001HS1HQ1Af2O2g000JS1IQ!s%~!s%<g000iS1J!u?%KO1S1LO1S1MO1S1NO1S1O!sA%PO1!s$aS1QO3Q10!v@%=gS1Rf3Q1JO2p,3sp0!sC'Q1Rf4Q1K!v7$?Hp,3inpp,5rdrawO2S1S!xJ$@ng00B[S1Tf5!wd$DJg00F5S1UO1f4!sJ$Ghg00IUg00JNg00L_Q1U!sR$N?!s0'O^!s0$O4S1VQ1Tf6O1f4g00Q=!s>&!t}%RhS1Wg00SDS1XQ1@!u%&2S1YQ!s7$f!s3$ZO2!u;$Ff7f1O1p,4mem0f1O1O3!xu%i201xpB1120p,4SPloQ!t#%nS1[!zF-!s%wB!s%O!{A&\!x77]!s;5!s$YS1^Q1YO2!v%$hiQ1WQ1YQ!v#~!v#%!s%A!~U$_!u3E!s$SS1`!{:$TLg00VBS1a!yB$EQ1:O1S1bg00V]S1cQ1V!yO&Q1Sg00X<S1dQ1HQ19!#4s&2S1e!}v$JO1O2S1fO4g00XSS1gQ1:g00Y5S1h!sW,g00YRS1iQ19g00Z2S1jQ18g00ZXS1kO2S1lQ1<O3S1mO3S1nO2S1oO3S1pQ1a!w\'XQ1@Q1SO2S1qO2S1r!sB'qg00[VS1s!x'4!yd+4!s+'4!s2-BQ!w,CS1tO2O2S1ug00\3Q1:!s%$0Q1bQ!vG1j!tk$s!t[%\MS1vQ1e!v;%wO2Q1PO4Q!v;$!}_%xO3i212t8pB012!sM$yO2S1zO2S1{O2!uQ$pQ1{g00\mS1|Q1Vg00^SS1}g00_HS1~g00`hS20f;!tM'[!uV44!uw4BQ1>!ui>2S21f:g00bGQ1VO1S22O5g00cjS23O2Q1=O3f0!tj%!ts$rQ1zQ!tn$Q1}Q1~Q20f?Q21f>Q22O5Q!s\0!sS%aQ1uQ1y!s\3CQ21fB!s\6uQ1yg00e\Q1SO1!xd'kQ1q!{6$gAS24!w?%g]S25!u~'!#3H$26!s6$?O1S27O2S28O!#;:$infHfGfCfBO4Q!{r&Ag00keS29fGg00mES2:Q1D!sg$B!#=2&2;g00mhS2<g00nDS2=Q1DQ2;O2dO!u+$!wR24Q!#4s$S2>!w$'?O3!t@+Q29fGQ!t6,4Q1CO1S2@O1S2AQ2<Q!t/&A!t/&g00ngS2B!sj>B!sj&!s'$D!sj-D!ts+SO3!#>P$oaS2Eg010?S2F!|s&!ta54!#7:+!uB%G!s|-G!s|&O2g010^S2HO2Q1k!s9%!{2&!tu'H!s~&2;Q2<O3S2IO2Q!v/4!sL+A!sL&JO2Q!ui4!sL+D!sL&K!uP,Q2EQ!uF/!sR+G!sR&L!ti$!ty0!zO3IQ21fH!zO6!tO'JQ!u59KQ!u#9KQ!tq?KQ!tc9!sg-L!t#:L!t#@L!t#6!ub3MQ21fL!ub>N!tI:O!tI@O!tI8!se-P!se@P!se4!u-3QQ21fP!u->R!t/@S!t/4g011eS2MQ1E!#Hk&>O1S2NO1S2OO1S2PQ1gQ2OQ2:Q2N!|~'BQ!~=&1S2Qg012?Q2NQ2QO2!x5'0Q2Pg0132Q1VQ21O2!sm%g0144S2RO2O3S2SdQ2Sg01o1!sL$0fUQ21fTQ23Q2Rf0g017Dg0190g01:if:f6f1Q1=g020\S2Tg0000S2U!#=D$Q1<O2S2V!#HbR!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%iQO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$GS2WO2S2XQ1ag01hhg01doQ19Q!%s2&2YO1S2ZQ1aQ24Q1s!%`d+UQ2KO2S2[O2Q1vQ2VO1S2\O2g01iAS2]O2S2^Q!%q},fTQ2[Q1dQ!%^k%!%u,$2_!%qk&Q1h!%_6$Q1mO3S2`O2S2aO3S2bO2S2cO2Q2<g01F=S2dg01>4Q2UQ1JQ2WO2!%nl&[Q1]O1S2eO2S2fg01?YS2gQ1GQ2E!sU$vQ1Wg01CRQ1JQ1kQ2MQ2EQ1kO2Q2WQ2e!s7&2eO2O<Q1;g01G=S2hO1Q11Q2hO1g01LYS2iQ2E!s3$MUS2j!s3'QiS2kg01NWS2l!s;'OBS2mg01OaS2nQ2ng01PAS2og01RMS2pQ2Eg01S8S2q!t['S2rg01WUS2sQ!s<%!uI%tO4g01UHS2uO7g01X<Q!t6&Q2oO2S2vg01X^f0f2Q2Mg01YPS2wg01Z0S2x!%dQ%!s6$Pf0f2O2Q2xO3dg01[<!tJ%f1O3O4S2yi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q2ff0i257__arith!s<$5O4i267liafas!sO%6Q2XeQ2TQ2ZQ2cQ2Yg0217S2zQ2zf0n010!s#%i271HpB0127Q2Z!sX%^Q2bg01=?S2{Q1AQ1SQ1A!zW'ZQ2\O2Q2]O2i281b!sb$8g021T!sI$w!sA$g01[[S2|Q!&2t'Q1:!si'q!y6$HQ19f0O2S2}O1!sx+9!sS$!s{$9f0Q1<fXO6!s_,!tJ+S2~Q!t,31!%zk5S!{q$}!{q-30!{q1f0!{p%31O2O3!tH&JQ1<fYO6!sz:!|]$2aO3!tR3g023WS32Q1i!s>$3a0s!s2%f0Q1;!&$-$33O3O3S34O1!t=%p,3HvaQ1<fZO6Q!sd7Q1<Q!s]'5O1!uq81!t+&6g024NS37!&1f$O1Q34!uO'p,3HavQ1<f[!uS%36Q!sO/5O3g01EUS38Q!%ye%4Q2CO1O1S39O2S3!x4%kQ26O2S3;!~p&39O2!s?'5Q26!s7$S3<O2!&0z$!s+%S3=!sV&!sd%>Q2dg01FYS3?!s[%f1!tx$!zW$:2Ha!u+$:S3@Q!sS$!t<'!s~/!sF$AQ2<i2;6__sat1!{h$;i2<!s6%2!s6$<Q2d!~@$!s%$1;Q!#3t2;S3B!#3&$M7S3CQ2Ef2O2f1Q!s2%3O2S3DO4S3EQ!#48+N3S3F!~{,mQ2n!s%$oQ2k!s=9!#46%b<S3G!s1%TeS3H!tc$5O2S3IQ!s4&!%~7%2S3JO3S3Kg01S[S3L!sF'B!sF+MO4Q2uO7S3Ng01W3S3OQ2nO1Q3NO8Q2vQ2y!#3f$!#3Z$!#3Q$i2=4__x!zB%=i2>4__x2!s4$>i2?4__x!yL%?!vU,!}?$f0f1O2!#5,$!s6$1!vG$3!w[0=!s+$>!s+$?f0Q2]!~T$JO1Q1qf5O4!#4h$i2@;!#4f%_de!#5J$@Q2~ei2A3Hav!s7$Ai2B3Hva!s3$Bi2C2Sr!s2$C!s+$7!s+%Q2[f2O6Q!#4c-!#;_-Uf0!}o,!#4e$!sR$!|k$!|R&G!#3/&Q30!|B'Q2MQ1GQ2_O2!}$&fW!~x&!sU,1fO3!st$GQ1f!s+$!#3?6f0O4Q1oO3i2D1n!t,$DfI!sk'f0!#3w;!#4m&4S3P!sg$!u04:Q1mQ31!u'0:Q2`!u',!#4}&!sP$1n!sj,n!#6;+3PQ!&1G$E1l!so$Ef1Q1m!th-3P!#6;&mO2S3Q!#5Z%!s?%b!w70Y!u00f0O3i2F1o!s~$Fg01^YQ1VfX!u]+!vi'SQ1Gg01`?S3Rf!s>+O2fT!&3c-Q1vf1!{e%SO2S3TQ2{Q2EQ3S!|'$WQ1Yf0O2i2G1z!tA$Gg01BkS3UQ3Rf1!s},!{'$!sr$Q1[!|a+VQ!#@_'3RQ1vQ24g01`Wf1!sS'!#@b%!tT&!u5,!sj%!sE'!sx'O<f0O4S3WQ3VQ3U!yU'HQ1Af]O2S3XQ!&Bt&!s|$Q3XO1S3!&7l,2@!#D|%3ZO3S3[!to,!sr$O1!|o$0!#3y$1G!vc%@>!sx+!uX%vf0O1!t6%1Gf1f0O3g01@[!s1$2O3i2H1y!vN$!#>U$0Q3XQ3Y!uE&3YO2Q1QQ3Z!s7'Z!uQ$ZO4S3\Q3[g01D4S3]!uP&^O2S3^O1S3_!#Dj&vQ3^!w%%`Q3]f4O1!s@+f4!s?%aQ!#9u$27O2S3bQ!#9]'27!#9]+8!#9R2c!#8r%!#9B$27!#9B+!#9<&d!#9</!sh0!sF$eQ3:Q3=Q3@Q3A!#5K+1iQ2hg01GiS3fg01HUS3g!#7a$JfS3h!sJ$KO2S3iQ!s?$Q!s:&!yx+!s6&JO2S3jO3S3!&&|$KOS3lO2!#:'&O3!#:,&Q!#9Z+Q!#9UUQ2rQ2sQ!#8e'Q!#8]'!srV3I!sr$J!sr3!s[G!|M%JQ3MO3!sf&O8!#:0<!#:$$!#9x$!#9p2!wz$f2O2Q1W!#9g$Q1Wf2Q1sf3f4O2!x|1!#9y71vf:O1Q1qQ1Yf5fSO5!#9z&I7!#>w$8!s7$Ii2J!s7&9!s7$Ji2K!s7%20!s7$Ki2L!s7&!#?S$Li2M5cstr!sF%Mi2N4cst!#:D$Ni2O3HL!sA%Oi2P3Hj!s3%P!#OO%3TO2g01b_Q3SQ!#3%%\Q3[Q3_Q!|5,3aQ3bQ3cQ3dQ!zj@Q3f!zG1OO2!s71LO2Q3kO3O3Q!z@%!s]8N!s]3M!s7,iQ3jO3!sh-!{&'!{+/B!sQ$!s+%Df2Q!#O5%O4f1!s2,!{PgJ!{PhJQ3L!#On%!#8X,m!|Tn!{w%!#CE$6O2S3n!t>'tO2!|2+!t8an!t8$I!srm!tp&`O2!szg!st&^O2!tv$n!sz2g01QES3o!xy\K!sw'!uPAKQ3Lg01dL!tb,!#K[$pQ1@!#4\+7O8!s$,!#4f\!#?M$f2!yn,!#4l'4!xj%!s7$5f3!s/%6!w5$!sc$^f7O2!&I`,sf6f7O2S3q!#;R$3qQ!&I?$!#5V1!s+;!#5n5Y!#5q+f5f8fOfSf[f\O!#5T$!#5|$I!#5`$!#5U$!#5J$!#5A$!#59$!#52$!#5'$O2O6O2i2Q2Hj!v,$Qi2R1!s1%RO6Q3Q!#Fh2fX!#S\/e!sn$!#IS-!s2&!#IY%O4O4O4g01l9g025DS3rfVfUfTQ!#OL$!#OC1!#3q&!#3o+!ytV3m!yt$p!ytIp!|F$t!y\+!yP;!xF'!#Db&6!xc%26!#^Y$2f0!wI-6!sT23r!sT%3r!sT&efSfRfQfPfOfNO;OAi2S2HF!sc$Si2T3A1!#OF$Ti2U3A1!#Oa$U!#D%$n20!#[\$1012!s/$!#Ao%7i2V3A1!s3%V!sS+1!sS;W3A17!s3$W!sS'1!sS4i2X1!#O6$Xi2Y3Hp!#;q$Yi2Z2_!#EP$Zi2[3Shi!s3$[!sq=!tF'\3Sl!#J{$\!tsC!s+$C!sy?!tg%]3Hhi!s3$]i2^3Hlo!s3$^i2_6Habove!sp$_i2`2HK!s2$`i2a2HR!s2$ai2b2P!w9%bi2c2P!tN%ci2d2HL!s2$di2e1M!s1$ei2f1!s`%fi2g4vals!s4$gO2i2h4Hni!#NS$ho").
Qed.

  (* [comment removed for export] *)
  Theorem ref_open_fail_absent :
    (length path <= 4095)%nat -> path <> [] -> path <> dot_path -> fs_lookup fs0 path = None ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148cc) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros Hlen Hne Hnd Hfs. apply of_blockA. intros vals R M HL P0 P2 HR HK Habove.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi.
    destruct path_facts as (Sr & Slo & Shi & _).
    pose proof (u64_range (p1 inp rdraw)) as Hpr. pose proof path_len as HPl.
    destruct (openat_regs vals R P2 HR) as (A17 & A10 & A11 & A12).
    assert (HF : fetch_word (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x20ad4) = Some ECALLW) by (vm_compute; reflexivity).
    eapply (rz_openat_absent (run_segments RSEGS rc_inp rc_sp rc_mb) R _ M model0 ECALLW HF is_ecall_ECALLW
              model0_halted model0_lazy A17 A10 A12 path).
    - split; [exact Hlen|]. split; [apply path_nonul|].
      split; [rewrite A11; exact path_below_task_size_lt|]. rewrite A11.
      rewrite <- Sr. apply rdn_agree. intros j Hj. apply Habove. rewrite u_small by lia. lia.
    - exact Hne.
    - exact Hnd.
    - destruct Hva as (_ & _ & _ & _ & Hs). cbn [tl] in Hs. inversion Hs as [|x l Hx Hl]; subst. exact (proj1 Hx).
    - destruct Hva as (_ & _ & _ & _ & Hs). cbn [tl] in Hs. inversion Hs as [|x l Hx Hl]; subst. exact (proj2 Hx).
    - exact Hfs.
    - apply (after_openat_fail ENOENT vals); try assumption. unfold ENOENT. lia.
  Qed.

  (* [comment removed for export] *)
  Corollary ref_open_fail_toolong_w :
    (4096 <= length path)%nat ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x148cc : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H. replace (0x148cc : word) with (Z_to_bv 64 0x148cc) by (apply bv_eq; reflexivity).
    apply ref_open_fail_toolong. exact H.
  Qed.

  Corollary ref_open_fail_empty_w :
    path = [] ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x148cc : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H. replace (0x148cc : word) with (Z_to_bv 64 0x148cc) by (apply bv_eq; reflexivity).
    apply ref_open_fail_empty. exact H.
  Qed.

  Corollary ref_open_fail_absent_w :
    (length path <= 4095)%nat -> path <> [] -> path <> dot_path -> fs_lookup fs0 path = None ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x148cc : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H1 H2 H3 H4. replace (0x148cc : word) with (Z_to_bv 64 0x148cc) by (apply bv_eq; reflexivity).
    apply ref_open_fail_absent; assumption.
  Qed.

End OpenFail.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
