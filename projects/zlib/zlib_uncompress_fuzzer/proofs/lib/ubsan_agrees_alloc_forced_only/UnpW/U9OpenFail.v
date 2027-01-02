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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg Nodes Hoare Frame MmapSim AllocSim FileSim AgentLib ArgvEnv MuslStrlen RefLayout SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX SymDriveH4 Spec LibWritev RefNodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9ExitBase U9Exit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9MemcpyBase U9Memcpy U9Memchr U9Strnlen U9Startup U9StartupFacts U9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LibTail ArgvSpan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9OpenFail_defs U9OpenFail_tail2.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9OpenFail () := KReplay.lz_vm "#$0SI47Corelib4Init5Peano2le00K!s@19Datatypes3nat02!sEA1C!sE;6lengthI45stdpp9bitvector;definitions2bv!tO/7Numbers7BinNums1N!tN/!sD38positive!sKI3C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW:U9OpenFail8!s/'9of_blockAC8!tCtSpec5t_die!t'z?msg_cannot_open!vW~!vW33fs0I!yi;4list00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!y/G1!t?<6option0!ta35Logic2eq0!t{=!|,$0!whu6SymRun7vals_evC9!wbx;U9MainEntry2p1!t4u=SymExec2Sound4SX2S7regs_ok!z,~!z,4ENV!v`z?!t=,_defs3srA!uP~!uP37RC_a1_!x$~!x$/know_ok!}P;?!s<23Run<run_segments!v7u5WorldQTgtO_!sk9_!sg$1M?loaded!tZ,!}iuRunCtx6rc_inp!t-|5rc_s!t,~rc_mb!|<~!|<0knAC56Stdlib6ZArith6BinInt1Z2leC!#?=?;bv_unsigned!#?D=Z02!}H~!}H3:path_facts!#9E73and!#9#v8PropExec3rdn!#C513Nat3addK!#;HB!#Cn<3appK!#=H@2!wtA7Z_to_bv!wp@1!t2B1!yD<3add!#=V9x00!s]<6of_natI!wVuShapeAlg8realizes00K!#67M6config01!yA~4mkst!zI~3fx!{P~c7seg_rom!~<~!~<36model!uK~c9u64_range!#5o=t!{m=pow!v-~!v-38path_l!#J[~!#J[3;openat_regs!|'~4getrK!#R6C!#4`2!#3{$4True01!#5h@4BvWfC5!~rJSys4Uapi8AT_FDCWDI!#6G>!#5H<5ldiffC6!tEM2Fs4OpenBopen_ignored_flagsK!#MH:!uqBD!#8[%_obligation_1!#E-J>Riscv!sE+:fetch_word!x}u9SymDriveX6ECALLW!z0vRefNodesArz_!{B&toolong!uF~X?is_ecall_!uO&!}x~!}x2=!#6D$_halted!#3A~!#3A2!tG&lazy!#@y+5Lists7ListDef6first!#Ay2!{@%8eq_ind_r!#B?6subC4!}'&9micromega;ZifyClasses;rew_iff_rev!#7h<max!sC=!t3E5mkrel!u587iff_sym!t,34Znat5Nat2Z7inj_iff!t3B6mkapp2!so+5!sn$8PeanoNa!v-,!t7=;inj_sub_max!t;B7!vU&!st>6inj_le!sH>9is_nonneg!v{<8max_spec!#Dv8or!#6T=>pow_po!t2'I!#8c<!sj=:pow!sf+!v04:ZM!v;,!s_$!|:$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#;f-!#:E53!t6K2!u\N1!sR66VarMap1t!tA8!sD,!sbA2I!sD?!wP75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#do<uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!yg>5PExpr!sI8!st13Op2!tg8!sp24!sIE!#p$<!w,%!veG3!u#I1!#TNC2!soI3!yP<8B!tb&!sH6!|]-CZ!sT$Checker_sou!z,?bool!#sg=!sF%1!t@A=!t@0!sR6!|u&4find!#:{76!#=2$!sa+!#=l$4List9app_nil_r!sD7:!#>/$_ap!#_<u7SeqExec:rdn_!#?@%!#C[}9rd!sM&!vB3!#xX%t!#<3Ct!#=k?add!#>|Badd!|eE3!#i$~!#i$+u_small!t^E7!y072In!#ap~!#ap7nonul!#eUy!tD-9I!zM+!|[73not!#NMJ5State9TASK_SIZE!vQ~!vQ3D!vQ$below_task_size!tN~!tN3Aafter!#Ns&fail!vSQ<ENAMETOOLONG!#Ph}?!#Ph+empty!#Te73and!#{l3!sA%5False00!vy~!vy3G!xI7_lt!#t'N:valid_argv!w^Q7in!s\V6ENOENT".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.fx0.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9OpenFail_defs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9OpenFail_tail2.S0OpenFail_tail OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9OpenFail_tail2.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.
(* the entry pc as the launch block sees it. *)
Local Notation ENT := (Z_to_bv 64 (Z.of_N TgtO_zlib_uncompress_fuzzer_ubsan.M.init_pc)) (only parsing).
Local Notation RPH := TgtO_zlib_uncompress_fuzzer_ubsan.M.phdrs (only parsing).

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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x21d78) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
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
       realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x21d74) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) T) ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148f8) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) T.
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
    intros x Hx. rewrite EQM. apply (mem_denot_above (ENV vals) mem0 _ 0%nat 0x95000);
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst (regupd R 10 (errno_ret e)) (v_addi (Z_to_bv 64 0x21d74) 4) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros e vals R M He HL P0 P2 HR HK Habove.
    rewrite v_addi_pc4 by lia. change (0x21d74 + 4)%Z with 0x21d78%Z.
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148f8) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9OpenFail ()) [] "#'$Op%1p%2p%3p%4p'2g0000S10g000JS11Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg000iS12O1O1S13O1S14O1S15O1S16O1S17O1S18O1S19O1!s$aS1:!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$%S1;g001HS1<g001hS1=g002KS1>g002iS1?Q!s%$g003NS1@!s[%AO1S1BO1S1CO1S1Dp,4pathO2S1EO2S1Fg0043g005hg007E!sF'1g008lO2S1Gg00:[S1HQ1=Q1>Q!t6'Q!s}%IO1S1JO1S1KO1S1LO1S1M!se$;;Q!tj$;gS1N!sW$!tb&OO1S1PQ1MO2Q1Mg00<LS1QQ1DO1S1RpB1000g00<nS1Sg00=HS1TQ1<Q1Mf2O2Q1:O3Q1S!sa%=gS1Uf3Q12O2p,3sp0!sC'Q1Uf4Q13O2g00?Hp,3inpp,5rdrawO2S1VO3g00@ng00B[S1Wf5!u,$DJg00F5S1XO1f4!sJ$Ghg00IUg00JNg00LZQ1X!sR$N:!s0'OY!s0$O4S1YQ1Wf6O1f4g00Q8!s>&!t}%RcS1Zg00S?S1[Q1L!u%&2S1\Q!s7$f!s3$]O2!u;$Rf7f1O1p,4mem0f1O1O3!v>%i201xpB1120p,4SPloQ!t#%iS1^!wj-!s%wN!s%O!xb&_!{87`!s1,a!sF5!s$QS1bQ1\O2!v+$hiQ1ZQ1\Q!v&~!v&%!s%A!{y$c!ts/dO1!s$iS1e!{@$TGg00V=S1f!yH$QQ1H!|X&gO1S1hg00VXS1iQ1Y!y]&Q1Vg00X7Q1EQ11Q12O1O2S1jO4S1kg00XNS1lQ1gg00Y0S1mQ!#3<'g00YMS1nQ1Dg00YmS1oQ1Cg00ZSS1pO2S1qg00[1S1r!tR$O3S1sO3S1tO2S1uO3S1vQ1f!wb'[Q1LQ1VO2S1!}G$x!sB'wg00[QS1y!x14!ym+?!s+'?!s2-NQ!w3/!vT9zO2O2S1{g00[nQ1g!s%$SQ1hQ!vB1o!tk$y!t[%\HS1|Q1EO1S1}O2S1~O2Q19O4Q!vH$!}k$20O3i212t8pB0121O2S!s'%2O2S23O2!uT$vQ23g00\hS24Q1Yg00^NS25g00_CS26g00`cS27f;!tP'^!uY4!uw2!s8+I!uq@2S28f:g00bBQ1YO1S29O5g00ceS2:O2Q1GO3f0!to%!tx$xQ22Q!ts$Q25Q26Q27f?Q28f>Q29O5Q!s\0!sS$1fQ1{Q21!s\3CQ28fB!s\6{Q21g00eWQ1VO1!xl'pQ1w!{A$g<S2;!wG%gXS2<!v''!#3Y$2=!s6$KO1S2>O2S2?O2!s]$h5!sm$}!sE$NQ!#3a$S2@!sC$iifIfHfDfCO4Q!|B&Mg00k`S2AfHg00m@S2BQ1P!se'B!se%Cg00mcS2Dg00n?S2EQ1PQ2CO2dO!xJ$!wt2?Q!#5I$S2F!wE'GO3!t@+Q2AfHQ!t6,?Q1OO1S2HO1S2IQ2DQ!t/&I!t/&g00nbS2J!sj>N!sj&!v0$L!sj-L!ts+VO3Q1Sg00o\S2Mg010:S2N!}@&!ta5!yt%@!yZ'S2O!s|-O!s|&O2g010YS2PO2Q1p!s9%!{T&!tu'I!s~&2CQ2DO3S2QO2Q!v/4!sL+I!sL&RO2Q!ui4!sL+L!sL&S!uP,Q2MQ!uF/!sR+O!sR&T!ti$!ty0!zl3JQ28fI!zl6!tO'KQ!u59LQ!u#9LQ!tq?LQ!tc8!sg/M!t#:M!t#@M!t#6!ub3NQ28fM!ub>O!tI:P!tI@P!tI7!se/Q!se@Q!se4!u-3RQ28fQ!u->S!t/@T!t/4g011`S2UQ1Q!#Fe&JO1S2VO1S2WO1S2XQ1lQ2WQ2BQ2V!|~'NQ!~=&1S2Yg012:Q2VQ2YO2!x5'SQ2Xg012m!u6$8O2!sm%g013oS2ZO2O3S2[dQ2[g015R!sL$7fVQ28fUQ2:Q2Zf0g017?g018kg01:df:f6f1g01<[S2\Q1DQ1;!#I,&3S2]Q1Gg01=:S2^Q1MQ1V!s+$!#;%+fVf0Q1;!#:[&Q2]O2O3i221bpB0122Q2^Q1gQ1mQ1DQ2]Q!t3$g01=XQ1;Q1EO2S2_Q1sO3O3!#<,&gf0Q2]O3i231l!sm$3g01=oS2`!sF$TQ12Q2_O3S2a!wX&1pg01>ZS2b!s1%?7S2c!vx$dO1S2dQ1}O2S2eO2S2f!wi$?TS2gQ1T!sd$SQ1TO1Q1|!su%O1!t3$Tg01@9!t0'|f1!sI$f0O1!xx%1Tf1f0!st$@V!s1$!ur$41y!u'$4!s+$0S2hQ12Q1pQ2U!ty%O2Q2_Q2fg01A9S2i!t;%!tZ&!s%$g01A_!t]$!s%$!s=&b!sk$c!t8&2i251m!t2$5i261n!s1$6g01B?Q1;Q2d!t?&2dO2S2jQ1EQ1}!tS'!v,$kOBO<g01BfS2l!vy'<Q1MfWO2S2m!#M5'!uv$Q2mO1S2n!#7x+2H!zo'oO3S2pQ!vp?2hQ2mQ2n!td'nO2Q1:Q2o!s7'oO2S2qO<fTO4Q2pQ2lQ1FQ1ZQ!x,+r!t/-0!t&$Zg01CMS2s!uh'!u]+kO<S2tfYO4Q2rg01CoS2u!#BU$2v!#>Z&!s|$wQ2u!um&ZO2S2xO1!sF'|Q2xO1O2g01DT!wD$e!s3$E6S2yQ1fQ2;!s<'!~y'fQ2e!#4R'ZQ2e!x_$S2z!sG,!#8|+f!xZ%EPS2{Q2=Q!#?c$|!s}'=O2S2}!t[&2>O2!s?'?O2!#Ny$!s+%S2~!sK'=O2S30g01F8S31g01FTS32!t&%f1O3pB0000i272Ha!yG$7S33Q30Q3!uk'!t'0!sF$4Q!tl%!xf%2K!xa$35O2S36Q!tn+35!tn,<Q2=!s7$S37!ty238!t<&!td%35!td,!t^'9!t^0!sh0!sF$:p-0p-0!{}&1ng01G8S3;g01GdS3<g01HPS3=!v{%I9!s-&b!s-%JC!#?m$2g01JaS3>!sk$3O2S3?O3Q!s6&2O2S3@!~:$KJS3AO2Q1rQ3;!~Z%H!s0$g01L6S3B!s~%LTS3C!{Q$f1Q!s;'M2S3DQ2Mf!sv$Ef2Q!sJ&O4O4g01MPS3F!s7$g01MnS3Gg01NRS3H!s;'O=S3Ig01O\S3JQ3Jg01P<S3Kg01P\Q!sN&Q3IQ!sD$Q!s?$Q@S3L!sB;dS3M!sB:RHS3N!u/%S3S3OQ!#4]%S3Pg01SVS3Qg01T=Q2MQ!sD%2dO2S3Rg01T`S3!#3/$OO2S3TO3!uW$UCS3UO7g01UcS3V!tG7f4O6O7Q!u$9Q!sZ:5O6Q!u>9Q!u9$Q!t[&@O2S3Wg01VGS3XQ3PO4Q3UO7O7!tc$VnS3YQ3JO1Q3G!st9!t3@Rg01WPS3ZQ3T!t$&S3[Q!sz+!sc@PQ3XQ3W!t`'8O8g01X7!sY,KO2S3\g01XYf0f2Q2Ug01YKS3]g01YkS3^!#3~$!s6$ZKf0f2O2Q3^O3dg01[7!x-%f1O3O4S3_i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!}M$;i2<4__x2!s4$<i2=4__p!sB%=i2>4__p!sB%>!}T0!#5}/cQ2df1O2O2!#_c$ff!#9T%f0!#F+,ZQ2d!|>%`!#=t'f2!#]C&!~i-;!s+$<!s+$=!s+$>f0Q!#6h&f5Q2eO3Q1}f5f6f9O6i2?7__arith!uX$?i2@7__sat19!s7$@i2A!s7%20!s7$Ai2B!s7&1!s7$Bi2C!s7&2!s7$Ci2D3z18!s3$Di2E3H!s3&Ei2F5cstr!sq%Fi2G4cstr!s4$Gi2H6Hlong!sD%Hi2I3HL!s3%IO4Q2ag01[VS3a!#@~%1TQ1S!#B%4f0!#As&2]O3!#>A'\2!sK%!y6%!s\4!sw$!s],eQ2_f0O6i2J1H!tQ$J!sN';Q1tO3S3bg01\P!#DO/Q1sO4O6!t/&3b!sq$Q3a!s4&!#XZ0fWQ1V!#DX$20!tw&3g01\oQ1YfVQ1j!sF$tQ1;!si$hQ1k!s+$!si4jO4f0O3i2K1o!sm$Kg01^T!sm$!#Yh'!st%Tg01`:S3cf0Q1jO2fR!#Z&-!#CY%O2S3dO2S3eQ2^!}N$d!z2$ZQ1\f0O2i2L1z!t7$LQ2lQ3cf1!ss$!{;$!#DC%y!#Uy&@!sv%fO2S3g!#@<+3cQ1|Q2;g01`Rf1!s^'!#Bj%!tU&Q1jQ3fQ!#D>9a4!#D>+1yg01aT!#@y'!#_a&!tQ'!t#'!t_'OBS3hO<f0O4S3iQ3gQ!#Cu1[O2S3j!#Cu13jO1S3kQ2oO3S3l!#CcB3jQ3k!tH&3k!#Cc+qO<fXO4S3mQ3l!#C[%2rQ2tf]O4S3n!s3$vQ!#Be-^O2S3oO1S3p!#Bh+3o!vz%qQ2uf6!#C&,f6!s?%rQ2|Q2~Q33Q34Q36Q38Q39Q3:!ve+Q1nQ3;Q3<Q3!#:b$?!s/'!#>3$!#cG&Q3@O3S3sO3Q!#>80S3t!#>;&!#=y$Q3Ef1Q!#=y$3O2S3uO4Q!#=h%!#9HXPQ3Z!#:[&N!yg+v!#8s%Q!#:L_W!t&-?!t&+w!t&4!skDg01b7S3x!s7$wQ3vO3!#:d,Q3\Q3_!#9\$!#9P$!#9G$!#9?$!#97&M4__x!~g%M!wh-Z!#8<$2Q1Zf1!s/'2Q1yf3f4O2!#D|0!#8U3Mf0Q1|f<O1!~?$\f5fSO5!#8<&N!#8<%!td%N!#8B$!#87$!#8+&O5cstr!#8;$O!#7_$!#7W$!#7M$!#7F$i2P3Hj!#7S$P!#Ua%3!#J8$bZQ3dQ!|s%!{X%!{H/3pQ!z~,!zoG!zr6!zi%7O2!s716!s735!s7,?!{7$!s$%!{8&!s{88!sj34O2Q3s!s]-!{o'!#G'+!{n'!s+%u!#F`-!#G-&!|-&4O2f4!#F~-!|7gw!|#hwQ3QQ!{5&T!#FY%!#7u,y!{E+!t5aT!u%$!#G_$@O2!~2n!u1%!~8%AO2S3z!u<'zO2!u4jz!t8$W!srn!tp%e!v$j!st%bO2!t&$z!sz4L!y{\x!w0'wO3S3{!t$+!sa@{Q3Qg01dG!tk,2=O2Q1L!#6'+7O8!s$/!#67F!#6/$i2Q4__x!#\Q$QQ!#6@41O2Q2;!#67$4!#>H,2Q1Zf5!z=$Q1Zf3Q1yf5!y<%!s7$6f4!s/%7!w_$!st$bf8O2!#p`,yf7f8O2S3|!#A<$3|Q!#p?$!#7A1!s+A!#7_1!s+$Qf0Q1}Q1\!#7k+f5f:fLfOfSf[f\O;!#7r$!#7g:!#7^@!#7W$O2O6O2i2R2Hj!v^$Ri2S1!s1%SO6Q1ufJO6Q2`Q10Q1;!#Cs$!#\u$3fO2!#\r4Q!#\m/jQ3fQ3hO<!#BC2XO2S3}!#BC2}O1S3~!#BC$40!#BCC}Q3~!#BC&~!#BC0UO4S41Q40!#BC/ZO4S42!#BC/3jO1S43!#YV&kO2S44!#:&>!#8E%!#8A+DQ2M!yy$!#7h_R!#3W9!s[F!}H+!#7A+!|MC!|&&2df0!x>+1yf1!|'/!z[/!zI$f7O2!z0F!z&6O4O8Q2]f0O6!s7$JQ2AfVQ2SO2S45f2O6g01djQ1DQ1qQ2]O3S46g01eAg01g7!$%_+!zA$qf0O5O1i2T3Hi!#fh$Tg01hcQ46O1eQ!#ke/ZQ1yQ1]Q2dO2g01i<S4!u=$0122g01j4!sI$~Q47O2Q!yH%!y8/43Q!x}A!s%%!#G19!#>F&3!#>$O[!#8I`!x}+TO3!#>U9!sfIR!sf2!#7<P!v;-`!wM%f1f3!#X<&!s6$2!w\$f3!#FFF}Q47Q1wf7f9!#FB&!zDS!z9&!z/+l4g01n1S48fWfVfUQ2DQ31!~?5!x%%!w},!#<&Vy!#=z,!#~B-A!#~B'49O2S4:!#<>G4:!su1`O1S4;!#>y'O7!wm;!#:W&!#Ry%49!wR%49Q!se$2f!#I>$?i2U7liafas!#^>$U!s_38!s_&8!s_&efTfSfRfQfPfOO;ODi2V2H!wK%Vi2W3A1!}'%Wi2X3A1!#^k$X!#qu$n200100001012!s/$!#iv%Ji2Y3A1!s3%Y!sS+1!sS;Z3A17!s3$Z!sS'1!sS4i2[1a!tg$[i2\3HPl!s3$\i2]3Hp!#]%$]i2^2_H!sq$^i2_3Shi!s3$_!s~=!tS'`3Sl!#Z'$`!u$Ea2Sr!s2$a!t#?!tz%b3Hhi!s3$bi2c3Hlo!s3$ci2d6Habove!sp$di2e2HK!s2$ei2f2HR!s2$fi2g2P!wL%gi2h2P!tT%hi2i2HL!s2$ii2j1M!s1$ji2k1!s`%ki2l4vals!s4$lO2i2m5Hlong!s7$mo").
Qed.

  (* [comment removed for export] *)
  Theorem ref_open_fail_empty :
    path = [] ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148f8) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9OpenFail ()) [] "#&l?p%1p%2p%3p'2g00<nS10g00:[S11g001hS12g002KS13g002iS14Q!s%$g003NS15O1O1S16O1S17O1S18O1S19O1S1:p,4pathg00[1S1;Q!s=%<O3g0043g005hg007E!sN&O1g008lO2S1=Q11Q12Q13Q!t>'Q!t,%>O1S1?O1S1@O1S1AO1S1B!s`$;;Q!tr$;gS1C!sW$!tj&DO1S1EQ1BO2Q1Bg00<LS1F!t\&GpB1000Q!um$=HS1Hg001HS1IQ1Bf2O2g000JS1JQ!s%~!s%<g000iS1K!u?%LO1S1MO1S1NO1S1OO1S1P!sA%QO1!s$aS1RO3Q10!v@%=gS1Sf3Q1KO2p,3sp0!sC'Q1Sf4Q1L!v7$?Hp,3inpp,5rdrawO2S1T!xM$@ng00B[S1Uf5!wd$DJg00F5S1VO1f4!sJ$Ghg00IUg00JNg00LZQ1V!sR$N:!s0'OY!s0$O4S1WQ1Uf6O1f4g00Q8!s>&!t}%RcS1Xg00S?S1YQ1A!u%&2S1ZQ!s7$f!s3$[O2!u;$Gf7f1O1p,4mem0f1O1O3!xu%i201xpB1120p,4SPloQ!t#%iS1\!zI-!s%wC!s%O!{A&]!x77^!s;5!s$YS1_Q1ZO2!v%$hiQ1XQ1ZQ!v#~!v#%!s%A!~U$`!u3E!s$SS1a!{:$TGg00V=S1b!yB$FQ1:O1S1cg00VXS1dQ1W!yO&Q1Tg00X7S1eQ1IQ19!#4v&2S1f!}v$KO1O2S1gO4g00XNS1hQ1:g00Y0S1i!sW,g00YMS1jQ19g00YmS1kQ18g00ZSS1lO2S1mQ1<O3S1nO3S1oO2S1pO3S1qQ1b!w\'YQ1AQ1TO2S1rO2S1s!sB'rg00[QS1t!x'4!yd+4!s+'4!s2-CQ!w,CS1uO2O2S1vg00[nQ1:!s%$0Q1cQ!vG1k!tk$t!t[%\HS1wQ1f!v;%xO2Q1QO4Q!v;$!}_%yO3i212t8pB012!sM$zO2S1{O2S1|O2!uQ$qQ1|g00\hS1}Q1Wg00^NS1~g00_CS20g00`cS21f;!tM'\!uV4!ut2!s8+>!un@2S22f:g00bBQ1WO1S23O5g00ceS24O2Q1=O3f0!to%!tx$sQ1{Q!ts$Q1~Q20Q21f?Q22f>Q23O5Q!s\0!sS%bQ1vQ1z!s\3CQ22fB!s\6vQ1zg00eWQ1TO1!xi'lQ1r!{;$g<S25!wD%gXS26!v''!#3M$27!s6$@O1S28O2S29O!#;?$iifHfGfCfBO4Q!{w&Bg00k`S2:fGg00m@S2;Q1E!sg$CQ17!sw%<g00mcS2=g00n?S2>Q1EQ2<O2dO3O2!wW44Q!#4x$S2?!w$'@O3!t@+Q2:fGQ!t6,4Q1DO1S2AO1S2BQ2=Q!t/&B!t/&g00nbS2C!sj>C!sj&!s'$E!sj-E!ts+TO3!#>U$o\S2Fg010:S2G!|x&!ta5!yW%5!y='S2H!s|-H!s|&O2g010YS2IO2Q1l!s9%!{7&!tu'H!s~&2<Q2=O3S2JO2Q!v/4!sL+B!sL&KO2Q!ui4!sL+E!sL&L!uP,Q2FQ!uF/!sR+H!sR&M!ti$!ty0!zO3IQ22fH!zO6!tO'JQ!u59KQ!u#9KQ!tq?KQ!tc9!sg-L!t#:L!t#@L!t#6!ub3MQ22fL!ub>N!tI:O!tI@O!tI8!se-P!se@P!se4!u-3QQ22fP!u->R!t/@S!t/4g011`S2NQ1F!#Hs&?O1S2OO1S2PO1S2QQ1hQ2PQ2;Q2O!|~'CQ!~=&1S2Rg012:Q2OQ2RO2!x5'0Q2Qg012mQ1WQ2!s9$hQ2Pg013oS2SO2O3S2TdQ2Tg01nl!sL$1fUQ22fTQ24Q2Sf0g017?g018kg01:df:f6f1Q1=g020WS2Ug0000S2V!#=I$Q1<O2S2W!#HgR!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%iRO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$GS2XO2S2YQ1bg01hcg01djQ19Q!%s7&2ZO1S2[Q1bQ25Q1t!%`d+UQ2LO2S2\O2Q1wQ2WO1S2]O2g01i<S2^O2S2_Q!%r&,fTQ2\Q1eQ!%^k%!%u2$2`!%qp&Q1i!%_6$Q1nO3S2aO2S2bO3S2cO2S2dO2Q2=g01F8S2eg01=oQ2VQ1KQ2XO2!%nl&\Q1^O1S2fO2S2gg01?TS2hQ1HQ2F!sU$wQ1Xg01CMQ1KQ1lQ2NQ2FQ1lO2Q2XQ2f!s7&2fO2O<Q1;g01G8S2iO1Q11Q2iO1g01LTS2jQ2F!s3$MPS2k!s3'QdS2lg01NRS2m!s;'O=S2ng01O\S2oQ2og01P<S2pg01RHS2qQ2Fg01S3S2r!t['S2sg01WPS2tQ!s<%!uI%uO4g01UCS2vO7g01X7Q!t6&Q2pO2S2wg01XYf0f2Q2Ng01YKS2xg01YkS2y!%dQ%xg01ZKf0f2O2Q2yO3dg01[7!tJ%f1O3O4S2zi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q2gf0i257__arith!s<$5O4i267liafas!sO%6Q2YeQ2UQ2[Q2dQ2Zg0212S2{Q2{f0n010!s#%i271HpB0127Q2[!sX%_Q2cg01=:S2|Q1BQ1TQ1B!zW'[Q2]O2Q2^O2i281b!sb$8g021O!sI$x!sA$g01[VS2}Q!&2|'Q1:!si'r!y6$IQ19f0O2S2~O1!sx+9!sS$!s{$9f0Q1<fXO6!s_,!tJ+S30Q!t,31!%zp5T!{q$~!{q-31!{q1f0!{p%32O2O3!tH&JQ1<fYO6!sz:!|]$2bO3!tR3g023RS33Q1j!s>$3a0s!s2%f0Q1;!&$3$34O3O3S35O1!t=%p,3HvaQ1<fZO6Q!sd7Q1<Q!s]'6O1!uq81!t+&7g024IS38!&1k$O1Q35!uO'p,3HavQ1<f[!uS%37Q!sO/6O3g01EPS39Q!%ye%4Q2DO1O1S3:O2S3;!wS$lQ27O2S3<!~p&3:O2!s?'6Q27!s7$S3=O2!&1#$!s+%S3>!sV&!sd%?Q2eg01FTS3@!s[%f1!tx$!zW$:2Ha!u+$:S3AQ!sS$!t<'!s~/!sF$BQ2=i2;6__sat1!{h$;i2<!s6%2!s6$<Q2e!~@$!s%$1;Q!#3t26S3C!#3&$M2S3DQ2Ff2O2f1Q!s2%3O2S3EO4S3FQ!#48+MnS3G!~{,nQ2o!s%$pQ2l!s=9!#46%b7S3H!s1%T`S3I!tc$5O2S3JQ!s4&!%~7%2S3KO3S3Lg01SVS3M!sF'C!sF+NO4Q2vO7S3Og01VnS3PQ2oO1Q3OO8Q2wQ2z!#3f$!#3Z$!#3Q$i2=4__x!zB%=i2>4__x2!s4$>i2?4__x!yL%?!vU,!}?$f0f1O2!#5,$!s6$1!vG$3!w[0=!s+$>!s+$?f0Q2^!~T$KO1Q1rf5O4!#4h$i2@;!#4f%_de!#5J$@Q30ei2A3Hav!s7$Ai2B3Hva!s3$Bi2C2Sr!s2$C!s+$7!s+%Q2\f2O6Q!#4c-!#;_-Uf0!}o,!#4e$!sR$!|k$!|R&H!#3/&Q31!|B'Q2NQ1HQ2`O2!}$&fW!~x&!sU,1gO3!st$HQ1g!s+$!#3?6f0O4Q1pO3i2D1n!t,$DfI!sk'f0!#3w;!#4m&4S3Q!sg$!u04:Q1nQ32!u'0:Q2a!u',!#4}&!sP$1o!sj,o!#6;+3QQ!&1L$E1l!so$Ef1Q1n!th-3Q!#6;&nO2S3R!#5Z%!s?%c!w70Y!u00f0O3i2F1o!s~$Fg01^TQ1WfX!u]+!vi'TQ1Hg01`:S3Sf!s>+O2fT!&3h-Q1wf1!{e%TO2S3UQ2|Q2FQ3T!|'$XQ1Zf0O2i2G1z!tA$Gg01BfS3VQ3Sf1!s},!{'$!sr$Q1\!|a+WQ!#@_'3SQ1wQ25g01`Rf1!sS'!#@b%!tT&!u5,!sj%!sE'!sx'O<f0O4S3XQ3WQ3V!yU'IQ1Bf]O2S3YQ!&By&!s|$Q3YO1S3!&7q,2A!#D|%3[O3S3\!to,!sr$O1!|o$0!#3y$1H!vc%@9!sx+!uX%wf0O1!t6%1Hf1f0O3g01@V!s1$2O3i2H1y!vN$!#>U$0Q3YQ3Z!uE&3ZO2Q1RQ3[!s7'[!uQ$ZO4S3]Q3\g01CoS3^!uP&^O2S3_O1S3`!#Dj&wQ3_!w%%aQ3^f4O1!s@+f4!s?%bQ!#9u$28O2S3cQ!#9]'28!#9]+9!#9R2d!#8r%!#9B$28!#9B+!#9<&e!#9</!sh0!sF$fQ3;Q3>Q3AQ3B!#5K+1jQ2ig01GdS3gg01HPS3h!#7a$JaS3i!sJ$LO2S3jQ!s?$Q!s:&!yx+!s6&KO2S3kO3S3!&&|$KJS3mO2!#:'&O3!#:,&Q!#9Z+Q!#9UUQ2sQ2tQ!#8e'Q!#8]'!srV3J!sr$K!sr3!s[G!|M%KQ3NO3!sf&O8!#:0<!#:$$!#9x$!#9p2!wz$f2O2Q1X!#9g$Q1Xf2Q1tf3f4O2!x|1!#9y71wf:O1Q1rQ1Zf5fSO5!#9z&I7!#>w$8!s7$Ii2J!s7&9!s7$Ji2K!s7%20!s7$Ki2L!s7&!#?S$Li2M5cstr!sF%Mi2N4cst!#:D$Ni2O3HL!sA%Oi2P3Hj!s3%P!#OO%3UO2g01bZQ3TQ!#3%%]Q3\Q3`Q!|5,3bQ3cQ3dQ3eQ!zj@Q3g!zG1PO2!s71MO2Q3lO3O3Q!z@%!s]8O!s]3N!s7,jQ3kO3!sh-!{&'!{+/C!sQ$!s+%Ef2Q!#O5%O4f1!s2,!{PgK!{PhKQ3M!#On%!#8X,n!|Tn!{w%!#CE$6O2S3o!t>'uO2!|2+!t8ao!t8$J!srm!tp&aO2!szg!st&_O2!tv$o!sz2g01Q@S3p!xy\L!sw'!uPALQ3Mg01dG!tb,!#K[$qQ1A!#4\+7O8!s$,!#4f\!#?M$f2!yn,!#4l'4!xj%!s7$5f3!s/%6!w5$!sc$_f7O2!&I`,tf6f!tw$r!#;R$3rQ!&I?$!#5V1!s+;!#5n5Z!#5q+f5f8fOfSf[f\O!#5T$!#5|$I!#5`$!#5U$!#5J$!#5A$!#59$!#52$!#5'$O2O6O2i2Q2Hj!v,$Qi2R1!s1%RO6Q3R!#Fh2fX!#S\/e!sn$!#IS-!s2&!#IY%O4O4O4g01l4g025?S3sfVfUfTQ2=Q2e!#OC2!#3q&!#3o+!ytV3n!yt$q!ytIq!|F$u!y\+!yP;!xF'!#Db&!xY$XQ27!#^Y$2f0!wI-6!sT23s!sT%3s!sT&efSfRfQfPfOfNO;OAi2S2HF!sc$Si2T3A1!#OF$Ti2U3A1!#Oa$U!#D%$n20!#[\$1012!s/$!#Ao%7i2V3A1!s3%V!sS+1!sS;W3A17!s3$W!sS'1!sS4i2X1!#O6$Xi2Y3Hp!#;q$Yi2Z2_!#EP$Zi2[3Shi!s3$[!sq=!tF'\3Sl!#J{$\!tsC!s+$C!sy?!tg%]3Hhi!s3$]i2^3Hlo!s3$^i2_6Habove!sp$_i2`2HK!s2$`i2a2HR!s2$ai2b2P!w9%bi2c2P!tN%ci2d2HL!s2$di2e1M!s1$ei2f1!s`%fi2g4vals!s4$gO2i2h4Hni!#NS$ho").
Qed.

  (* [comment removed for export] *)
  Theorem ref_open_fail_absent :
    (length path <= 4095)%nat -> path <> [] -> path <> dot_path -> fs_lookup fs0 path = None ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148f8) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros Hlen Hne Hnd Hfs. apply of_blockA. intros vals R M HL P0 P2 HR HK Habove.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi.
    destruct path_facts as (Sr & Slo & Shi & _).
    pose proof (u64_range (p1 inp rdraw)) as Hpr. pose proof path_len as HPl.
    destruct (openat_regs vals R P2 HR) as (A17 & A10 & A11 & A12).
    assert (HF : fetch_word (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x21d74) = Some ECALLW) by (vm_compute; reflexivity).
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x148f8 : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H. replace (0x148f8 : word) with (Z_to_bv 64 0x148f8) by (apply bv_eq; reflexivity).
    apply ref_open_fail_toolong. exact H.
  Qed.

  Corollary ref_open_fail_empty_w :
    path = [] ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x148f8 : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H. replace (0x148f8 : word) with (Z_to_bv 64 0x148f8) by (apply bv_eq; reflexivity).
    apply ref_open_fail_empty. exact H.
  Qed.

  Corollary ref_open_fail_absent_w :
    (length path <= 4095)%nat -> path <> [] -> path <> dot_path -> fs_lookup fs0 path = None ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x148f8 : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H1 H2 H3 H4. replace (0x148f8 : word) with (Z_to_bv 64 0x148f8) by (apply bv_eq; reflexivity).
    apply ref_open_fail_absent; assumption.
  Qed.

End OpenFail.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
