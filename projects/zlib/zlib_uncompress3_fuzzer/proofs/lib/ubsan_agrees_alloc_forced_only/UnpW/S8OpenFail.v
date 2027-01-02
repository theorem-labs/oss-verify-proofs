(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ModelAmb.
From Stdlib Require Import ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MmapSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AllocSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FileSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvEnv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MuslStrlen OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefLayout OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefNodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ExitBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Exit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefMemcpyLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8MemcpyBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Memcpy OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Memchr OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Strnlen OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Startup OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StartupFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8MainEntry OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibTail OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvSpan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S8OpenFail_defs S8OpenFail_tail2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S8OpenFail () := KReplay.lz_vm "#$2\I47Corelib4Init5Peano2le00K!s@19Datatypes3nat02!sEA1C!sE;6lengthI45stdpp9bitvector;definitions2bv!tO/7Numbers7BinNums1N!tN/!sD38positive!sKI3C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW:S8OpenFail!s/+9of_blockAC8!tDuSpec5t_die!t+{?msg_cannot_open!vZ~!vZ43fs0I!ym;4list00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!y3G1!t?<6option0!ta35Logic2eq0!t{=!|1$0!wjv6SymRun7vals_evC9!wdy;S8MainEntry2p1!t5v=SymExec2Sound4SX2S7regs_ok!z1~!z15ENV!vc{?!t>,_defs3srA!uR~!uR47RC_a1_!x+~!x+0know_ok!}W;?!s<23Run<run_segments!v9v5WorldWSrcO_!sl$!sq:_repro1M?loaded!ta,!}wvRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!|I~!|I1knAC56Stdlib6ZArith6BinInt1Z2leC!#?S?;bv_unsigned!#?Z=Z02!}U~!}U4:path_facts!#9X73and!#9:w8PropExec3rdn!#CM13Nat3addK!#;\B!#D-<3appK!#=\@2!wvA7Z_to_bv!wr@1!t2B1!yF<3add!#=j9x00!s]<6of_natI!wWvShapeAlg8realizes00K!#6EM6config01!yC~c4mkst!zL~c3fx!{T~ec7seg_rom!~B~!~B46model!uM~ec9u64_range!#5w=t!{s=pow!v0~!v048path_l!#Jw~!#Jw4;openat_regs!|2~c4getrK!#RWC!#4i2!#4+$4True01!#5q@4BvWfC5!~zJSys4Uapi8AT_FDCWDI!#6P>!#5Q<5ldiffC6!tEM2Fs4OpenBopen_ignored_flagsK!#Me:!uqBD!#8d%_obligation_1!#EDJ>Riscv!sE+:fetch_word!x~v9SymDriveX6ECALLW!z2wRefNodesArz_!{E&toolong!uH~eX?is_ecall_!uQ&!}}~!}}3=!#6L$_halted!#3G~!#3G3!tH&lazy!#A/+5Lists7ListDef6first!#B/2!{E%8eq_ind_r!#BM6subC4!}0&9micromega;ZifyClasses;rew_iff_rev!#7p<max!sC=!t3E5mkrel!u587iff_sym!t,34Znat5Nat2Z7inj_iff!t3B6mkapp2!so+5!sn$8PeanoNa!v-,!t7=;inj_sub_max!t;B7!vU&!st>6inj_le!sH>9is_nonneg!v{<8max_spec!#E+8or!#6Y=>pow_po!t2'I!#8h<!sj=:pow!sf+!v04:ZM!v;,!s_$!|;$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#;k-!#:J53!t6K2!u\N1!sR66VarMap1t!tA8!sD,!sbA2I!sD?!wP75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#e9<uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!yg>5PExpr!sI8!st13Op2!tg8!sp24!sIE!#pN<!w,%!veG3!u#I1!#T\C2!soI3!yP<8B!tb&!sH6!|]-CZ!sT$Checker_sou!z,?bool!#t5=!sF%1!t@A=!t@0!sR6!|u&4find!#:{76!#=2$!sa+!#=l$4List9app_nil_r!sD7:!#>/$_ap!#_Nv7SeqExec:rdn_!#?A%!#C_~9rd!sM&!vD3!#y$%t!#<5Ct!#=m?add!#>~Badd!|gE3!#iF~!#iF,u_small!t_E7!y372In!#b'~!#b'8nonul!#ejz!tE-9I!zQ+!|`73not!#NWJ5State9TASK_SIZE!vS~!vS4D!vS$below_task_size!tO~!tO4Aafter!#N}&fail!vUQ<ENAMETOOLONG!#Ps~?!#Ps+empty!#Tr73and!#|>3!sA%5False00!v{~!v{4G!xL7_lt!#tON:valid_argv!w`Q7in!s\&!#Ot6!#O1$fl!#L-A3inj!sI68ZifyInst7Inj_Z_Z!#O?Dapp!u6Q6ENOENT".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8OpenFail_defs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8OpenFail_tail2.S0OpenFail_tail OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8OpenFail_tail2.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.
(* a worker port727 (): the entry pc as the launch block sees it. *)
Local Notation ENT := (Z_to_bv 64 (Z.of_N SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.init_pc)) (only parsing).
Local Notation RPH := SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.phdrs (only parsing).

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
  (* a worker port727 (): over the launch input (argv = [a0s; path] by Hav), the ruled VLAUNCH + LOK, and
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
#[local] Instance RC_a1_1 : RunCtx := mkRunCtx inp sp0 mbase.  (* a worker (A1) tool *)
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
  (* a worker port727 (): the strict form, for RefNodes.path_at's TASK_SIZE conjunct. *)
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x20b5c) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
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
       realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x20b58) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) T) ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148d4) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) T.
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst (regupd R 10 (errno_ret e)) (v_addi (Z_to_bv 64 0x20b58) 4) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros e vals R M He HL P0 P2 HR HK Habove.
    rewrite v_addi_pc4 by lia. change (0x20b58 + 4)%Z with 0x20b5c%Z.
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148d4) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_S8OpenFail ()) [] "#'$0p%1p%2p%3p%4p'2g0000S10g000JS11Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg000iS12O1O1S13O1S14O1S15O1S16O1S17O1S18O1S19O1!s$aS1:!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$%S1;g001HS1<g001hS1=g002KS1>g002iS1?Q!s%$g003NS1@!s[%AO1S1BO1S1CO1S1Dp,4pathO2S1EO2S1Fg0043g005ig007G!sF'1g008oO2S1Gg00:_S1HQ1=Q1>Q!t6'Q1B!t1%IO1S1JO1S1KO1S1L!sb$;?Q!tg$;kS1M!sT$!t_&NO1S1OQ1LO2Q1Lg00<PS1PQ1DO1S1QpB1000g00=2S1Rg00=LS1SQ1<Q1Lf2O2Q1:O3Q1R!sa%=kS1Tf3Q12O2p,3sp0!sC'Q1Tf4Q13O2g00?Mp,3inpp,5rdrawO2S1UO3g00A4g00BbS1Vf5!u,$DRg00F>S1WO1f4!sJ$H2g00I`g00JYg00LlQ1W!sR$NM!s0'Om!s0$O4S1XQ1Vf6O1f4g00Q!sH%O4!t}%S9S1Yg00SUS1ZQ1K!u%&2S1[Q!s7$f!s3$\O2!u;$Qf7f1O1p,4mem0f1O1O3!v>%i201xpB1120p,4SPloQ!t#$T?S1]!wg-!s%wM!s%O!xb&^!{57_!s1,`!sF5!s$QS1aQ1[O2!v+$hiQ1YQ1[Q!v&~!v&%!s%A!{y$b!ts/cO1!s$iS1d!{@$T]g00VTS1e!yH$PQ1H!|X&fO1S1gg00VoS1hQ1X!y]&Q1Ug00XOQ1EQ11Q12O1O2S1iO4S1jg00XfS1kQ1fg00YHS1lQ!#39'g00YeS1mQ1Dg00ZES1nQ1Cg00ZkS1oO2S1pg00[IS1q!tR$O3S1rO3S1sO2S1tO3S1uQ1e!wb'ZQ1KQ1UO2S1vO2S1w!sB'vg00[iS1x!x14!ym+?!s+'?!s2-MQ!w3/!vT9yO2O2S1zg00\FQ1f!s%$RQ1gQ!vB1n!tk$x!t[%\`S1{Q1EO1S1|O2S1}O2Q19O4Q!vH$!}k%~O3i212t8pB0121O2S20O2S!s0%2O2!uT$uQ22g00]@S23Q1Xg00^gS24g00_\S25g00a=S26f;!tP'!ut5!ue/!s/+I!ul>2S27f:g00b]Q1XO1S28O5g00dAS29O2Q1GO3f0!tj%!ts$wQ21Q!tn$Q24Q25Q26f?Q27f>Q28O5Q!s\0!sS$1eQ1zQ20!s\3CQ27fB!s\6zQ20g00f4Q1UO1!xg'oQ1v!{<$gZS2:!wB%h6S2;!u~'!#3T$2<!s6$JO1S2=O2S2>O2!s]$hS!sm$|!sE$MQ!#3\$S2?!sC$jHfIfHfDfCO4Q!|=&Lg00l@S2@fHg00maS2AQ1O!se'!#:|$2Bg00nDS2Cg00n`S2DQ1OQ2BO2dO3O2!wo7^!s_%E!wE'FO3!t@+Q2@fHQ!t6,?Q1NO1S2GO1S2HQ2CQ!t/&H!t/&g00oCS2I!sj>M!sj&!v0$K!sj-K!ts+UO3Q1Rg010=S2Lg010[S2M!};&!ta5?!#7c+!uB%N!s|-N!s|&O2g011:S2OO2Q1o!s9%!{O&!tu'I!s~&2BQ2CO3S2PO2Q!v/4!sL+H!sL&QO2Q!ui4!sL+K!sL&R!uP,Q2LQ!uF/!sR+N!sR&S!ti$!ty0!zl3JQ27fI!zl6!tO'KQ!u59LQ!u#9LQ!tq?LQ!tc8!sg/M!t#:M!t#@M!t#6!ub3NQ27fM!ub>O!tI:P!tI@P!tI7!se/Q!se@Q!se4!u-3RQ27fQ!u->S!t/@T!t/4g012AS2TQ1P!#F]&IO1S2UO1S2VO1S2WQ1kQ2VQ2AQ2U!|~'MQ!~=&1S2Xg012[Q2UQ2XO2!x5'RQ2Wg013N!u6$7O2!sm%g014PS2YO2O3S2ZdQ2Zg0164!sL$6fVQ27fUQ29Q2Yf0g017bg019Og01;If:f6f1g01=AS2[Q1DQ1;!#H}&3S2\Q1Gg01=`S2]Q1LQ1U!s+$!#:|+fVf0Q1;!#:V&Q2\O2O3i221bpB0122Q2]Q1fQ1lQ1DQ2\Q!t3$g01>>Q1;Q1EO2S2^Q1rO3O3!#<$&ff0Q2\O3i231l!sm$3g01>US2_!sF$SQ12Q2^O3S2`!wX&1og01?@S2a!s1&]S2b!vx$cO1S2cQ1|O2S2dO2S2e!wi$@:S2fQ1S!sd$RQ1SO1Q1{!su%O1!t3$Sg01@_!t0'{f1!sI$f0O1!xx%1Sf1f0!st$A<!s1$!ur$41y!u'$4!s+$0S2gQ12Q1oQ2T!ty%O2Q2^Q2eg01A_S2h!t;%!tZ&!s%$g01BE!t]$!s%$!s=&a!sk$b!t8&2i251m!t2$5i261n!s1$6g01BeQ1;Q2c!t?&2cO2S2iQ1EQ1|!tS'!v,$jOBO<g01CLS2k!vy'<Q1LfWO2S2l!#M0'!uv$Q2lO1S2m!#7x+2G!zo'nO3S2oQ!vp?2gQ2lQ2m!td'mO2Q1:Q2n!s7'nO2S2pO<fTO4Q2oQ2kQ1FQ1YQ!x,+q!t/-0!t&$Yg01D3S2r!uh'!u]+jO<S2sfYO4Q2qg01DUS2t!#BP$2u!#>Z&!s|$vQ2t!um&ZO2S2wO1!sF'{Q2wO1O2g01E:!wD$d!s3%\S2xQ1eQ2!s<+!~y'eQ!#;g&e!u2$d!x_$S2y!sG,!#8|+e!xZ%F6S2zQ2<Q!#?c${!s}'<O2S2|!t[&2=O2!s?'>O2!#Nt$!s+%S2}!sK'!sY$~g01F^S30g01G:S31!t&%f1O3pB0000i272Ha!yG$7S32Q2~Q30!si'!t'/!sF$3Q!tl%!xf%2J!xa$34O2S35Q!tn+34!tn,;Q2<!s7$S36!ty237!t<&!td%34!td,!t^'8!t^0!sh0!sF$9p-0p-0!{}&1mg01G^S3:g01HJS3;g01I6S3<!v{%I_!s-%JH!s-&i!#?m$2g01KGS3=!sk$3O2S3>O3Q!s6&2O2S3?!~:$L0S3@O2Q1qQ3:!~Z%H!s0$g01L\S3A!s~%M:S3B!{Q$f1Q!s;+XS3CQ2Lf!sv$Df2Q!sJ&O4O4g01N6S3E!s7$g01NTS3Fg01O8S3G!s;'OcS3Hg01PBS3IQ3Ig01PbS3Jg01QBQ!sN&Q3HQ!sD$Q!s?%fS3K!sB:RJS3L!sB;nS3M!u/%SYS3NQ!#4]%S3Og01T<S3Pg01TcQ2LQ!sD%2cO2S3Qg01UFS3!#3/$NO2S3SO3!uW$UiS3TO7g01VIS3U!tG7f4O6O7Q!u$9Q!sZ:5O6Q!u>9Q!u9$Q!t[&@O2S3Vg01VmS3WQ3OO4Q3TO7O7!tc$WTS3XQ3IO1Q3F!st9!t3@Qg01X6S3YQ3S!t$&S3ZQ!sz+!sc@OQ3WQ3V!t`'8O8g01X]!sY,JO2S3[g01Y?f0f2Q2Tg01Z1S3\g01ZQS3]!#3~$!s6$[1f0f2O2Q3]O3dg01[]!x-%f1O3O4S3^i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!}M$;i2<4__x2!s4$<i2=4__p!sB%=i2>4__p!sB%>!}T0!#5}/bQ2cf1O2O2!#_^$ef!#9T%f0!#F+,YQ2c!|>%!#<j'of2!#]>&!~i-;!s+$<!s+$=!s+$>f0Q!#6h&f5Q2dO3Q1|f5f6f9O6i2?7__arith!uX$?i2@7__sat19!s7$@i2A!s7%20!s7$Ai2B!s7&1!s7$Bi2C!s7&2!s7$Ci2D3z18!s3$Di2E3H!s3&Ei2F5cstr!sq%Fi2G4cstr!s4$Gi2H6Hlong!sD%Hi2I3HL!s3%IO4Q2`g01\<S3`!#@~%1SQ1R!#B%4f0!#As&2\O3!#>A'\X!sK%!y6%!s\4!sw$!s],eQ2^f0O6i2J1H!tQ$J!sN';Q1sO3S3ag01]6!#DO/Q1rO4O6!t/&3a!sq$Q3`!s4&!#XU0fWQ1U!#DX%~!tw&3g01]UQ1XfVQ1i!sF$sQ1;!si$gQ1j!s+$!si4iO4f0O3i2K1o!sm$Kg01_;!sm$!#Yc'!st%Sg01`bS3bf0Q1iO2fR!#Y}-!#CY%O2S3cO2S3dQ2!|@$3c!z2$YQ1[f0O2i2L1z!t7$LQ2kQ3bf1!ss$!{;$!#DC%x!#Uy&@!sv%eO2S3f!#@<+3bQ1{Q2:g01a:f1!s^'!#Bj%!tU&Q1iQ3eQ!#D>9a\!#D>+1xg01b<!#@y'!#_\&!tQ'!t#'!t_'OBS3gO<f0O4S3hQ3fQ!#Cu1[O2S3i!#Cu13iO1S3jQ2nO3S3k!#CcB3iQ3j!tH&3j!#Cc+pO<fXO4S3lQ3k!#C[%2qQ2sf]O4S3m!s3$uQ!#Be-^O2S3nO1S3o!#Bh+3n!vz%pQ2tf6!#C&,f6!s?%qQ2{Q2}Q32Q33Q35Q37Q38Q39!ve+Q1mQ3:Q3;Q3<!tu$>!s/'!#>3$!#cB&Q3?O3S3rO3Q!#>80S3s!#>;&!#=y$Q3Df1Q!#=y$3O2S3tO4Q!#=h%!#9HXOQ3Y!#:[&M!yg+u!#8s%Q!#:L_V!t&-?!t&+v!t&4!skDg01b_S3w!s7$vQ3uO3!#:d,Q3[Q3^!#9\$!#9P$!#9G$!#9?$!#97&M4__x!~g%M!wh-Y!#8<$2Q1Yf1!s/'2Q1xf3f4O2!#D|0!#8U3Mf0Q1{f<O1!~?$[f5fSO5!#8<&N!#8<%!td%N!#8B$!#87$!#8+&O5cstr!#8;$O!#7_$!#7W$!#7M$!#7F$i2P3Hj!#7S$P!#Ua%3!#J8$cBQ3cQ!|s%!{X%!{H/3oQ!z~,!zoG!zr6!zi%7O2!s716!s735!s7,>!{7$!s$%!{8&!s{88!sj34O2Q3r!s]-!{o'!#G'+!{n'!s+%t!#F`-!#G-&!|-&4O2f4!#F~-!|7gv!|#hvQ3PQ!{5&S!#FY%!#7u,x!{E+!t5aS!u%$!#G_$?O2!~2n!u1%!~8%AO2S3y!u<'yO2!u4jy!t8$V!srn!tp%d!v$j!st%aO2!t&$y!sz4K!y{\w!w0'vO3S3z!t$+!sa@zQ3Pg01e0!tk,2<O2Q1K!#6'+7O8!s$/!#67F!#6/$i2Q4__x!#\Q$QQ!#36/Y!#Ij$2Q2:!#67$4!#>H,2Q1Yf5!z=$Q1Yf3Q1xf5!y<%!s7$6f4!s/%7!w_$!st$af8O2!#p`,xf7f8O2S3{!#A<$3{Q!#p?$!#7A1!s+A!#7_1!s+$Qf0Q1|Q1[!#7k+f5f:fLfOfSf[f\O;!#7r$!#7g:!#7^@!#7W$O2O6O2i2R2Hj!v^$Ri2S1!s1%SO6Q1tfJO6Q2_Q10Q1;!#Cs$!#\u$3eO2!#\r4Q!#\m/iQ3eQ3gO<!#BC2XO2S3|!#BC2|O1S3}!#BC%~!#BCC|Q3}!#BC&}!#BC0UO4S40Q3~!#BC/ZO4S41!#BC/3iO1S42!#YV&jO2S43!#:&>!#8E%!#8A+CQ2L!yy$!#7h_Q!#3W9!s[F!}H+!#7A+!|MC!|&&2cf0!x>+1xf1!|'/!z[/!zI$f7O2!z0F!z&6O4O8Q2\f0O6!s7$JQ2@fVQ2RO2S44f2O6g01eSQ1DQ1pQ2\O3S45g01ejg01ga!$%Z+!zA$pf0O5O1i2T3Hi!#fh$Tg01iNQ45O1eQ!#ke/YQ1xQ1\Q2cO2g01igS46O!#TK$2g01j_!sI$}Q46O2Q!yH%!y8/42Q!x}A!s%%!#G19!#>F&3!#>$OZ!#8I`!x}+SO3!#>U9!sfIQ!sf2!#7<P!v;-!w&%xf1f3!#X<&!s6$2!w\$f3!#FFF|Q46Q1vf7f9!#FB&!zDS!z9&!z/+l`g01n^S47fWfVfU!~95!w{%!ww,!#;|Vx!#=t,!#~<-A!#~<'48O2S49!#<8G49!su1_O1S4:!#>s'O7!wg;!#:Q&!#Rs%48!wL%48Q!se$2f!#I8$?!sN37!sN&7!sN&efTfSfRfQfPfOO;ODi2U2H!w4%Ui2V3A1!|l%Vi2W3A1!#^T$W!#q^$n200100001012!s/$!#i_%Ji2X3A1!s3%X!sS+1!sS;Y3A17!s3$Y!sS'1!sS4i2Z1a!tg$Zi2[3HPl!s3$[i2\3Hp!#\j$\i2]2_H!sq$]i2^3Shi!s3$^!s~=!tS'_3Sl!#Yl$_!u$E`2Sr!s2$`!t#?!tz%a3Hhi!s3$ai2b3Hlo!s3$bi2c6Habove!sp$ci2d2HK!s2$di2e2HR!s2$ei2f2P!wL%fi2g2P!tT%gi2h2HL!s2$hi2i1M!s1$ii2j1!s`%ji2k4vals!s4$kO2i2l5Hlong!s7$lo").
Qed.

  (* [comment removed for export] *)
  Theorem ref_open_fail_empty :
    path = [] ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148d4) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_S8OpenFail ()) [] "#&t%p%1p%2p%3p%4p'2g00=2S10g00:_S11g001hS12g002KS13g002iS14Q!s%$g003NS15O1O1S16O1S17O1S18O1S19O1S1:p,4pathg00[IS1;Q!s=%<O3g0043g005ig007G!sN&O1g008oO2S1=Q11Q12Q13Q!t>'Q17!t9%>O1S1?O1S1@O1S1A!s]$;?Q!to$;kS1B!sT$!tg&CO1S1DQ1AO2Q1Ag00<PS1E!tY&FpB1000Q!uj$=LS1Gg001HS1HQ1Af2O2g000JS1IQ!s%~!s%<g000iS1J!u?%KO1S1LO1S1MO1S1NO1S1O!sA%PO1!s$aS1QO3Q10!v@%=kS1Rf3Q1JO2p,3sp0!sC'Q1Rf4Q1K!v7$?Mp,3inpp,5rdrawO2S1S!xJ$A4g00BbS1Tf5!wd$DRg00F>S1UO1f4!sJ$H2g00I`g00JYg00LlQ1U!sR$NM!s0'Om!s0$O4S1VQ1Tf6O1f4g00Q!sH%O4!t}%S9S1Wg00SUS1XQ1@!u%&2S1YQ!s7$f!s3$ZO2!u;$Ff7f1O1p,4mem0f1O1O3!xu%i201xpB1120p,4SPloQ!t#$T?S1[!zF-!s%wB!s%O!{A&\!x77]!s;5!s$YS1^Q1YO2!v%$hiQ1WQ1YQ!v#~!v#%!s%A!~U$_!u3E!s$SS1`!{:$T]g00VTS1a!yB$EQ1:O1S1bg00VoS1cQ1V!yO&Q1Sg00XOS1dQ1HQ19!#4s&2S1e!}v$JO1O2S1fO4g00XfS1gQ1:g00YHS1h!sW,g00YeS1iQ19g00ZES1jQ18g00ZkS1kO2S1lQ1<O3S1mO3S1nO2S1oO3S1pQ1a!w\'XQ1@Q1SO2S1qO2S1r!sB'qg00[iS1s!x'4!yd+4!s+'4!s2-BQ!w,CS1tO2O2S1ug00\FQ1:!s%$0Q1bQ!vG1j!tk$s!t[%\`S1vQ1e!v;%wO2Q1PO4Q!v;$!}_%xO3i212t8pB012!sM$yO2S1zO2S1{O2!uQ$pQ1{g00]@S1|Q1Vg00^gS1}g00_\S1~g00a=S20f;!tM'!uq5!ub/!s/+>!ui>2S21f:g00b]Q1VO1S22O5g00dAS23O2Q1=O3f0!tj%!ts$rQ1zQ!tn$Q1}Q1~Q20f?Q21f>Q22O5Q!s\0!sS%aQ1uQ1y!s\3CQ21fB!s\6uQ1yg00f4Q1SO1!xd'kQ1q!{6$gZS24!w?%h6S25!u~'!#3H$26!s6$?O1S27O2S28O!#;:$jHfHfGfCfBO4Q!{r&Ag00l@S29fGg00maS2:Q1D!sg$B!#=2&2;g00nDS2<g00n`S2=Q1DQ2;O2dO!u+$!wR5\!s_%>!w$'?O3!t@+Q29fGQ!t6,4Q1CO1S2@O1S2AQ2<Q!t/&A!t/&g00oCS2B!sj>B!sj&!s'$D!sj-D!ts+SO3Q10g010=S2Eg010[S2F!|s&!ta54!#7:+!uB%G!s|-G!s|&O2g011:S2HO2Q1k!s9%!{2&!tu'H!s~&2;Q2<O3S2IO2Q!v/4!sL+A!sL&JO2Q!ui4!sL+D!sL&K!uP,Q2EQ!uF/!sR+G!sR&L!ti$!ty0!zO3IQ21fH!zO6!tO'JQ!u59KQ!u#9KQ!tq?KQ!tc9!sg-L!t#:L!t#@L!t#6!ub3MQ21fL!ub>N!tI:O!tI@O!tI8!se-P!se@P!se4!u-3QQ21fP!u->R!t/@S!t/4g012AS2MQ1E!#Hk&>O1S2NO1S2OO1S2PQ1gQ2OQ2:Q2N!|~'BQ!~=&1S2Qg012[Q2NQ2QO2!x5'0Q2Pg013NQ1VQ21O2!sm%g014PS2RO2O3S2SdQ2Sg01oY!sL$0fUQ21fTQ23Q2Rf0g017bg019Og01;If:f6f1Q1=g021ES2Tg0000S2U!#=D$Q1<O2S2V!#HbR!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%iQO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$GS2WO2S2XQ1ag01iNg01eSQ19Q!%s2&2YO1S2ZQ1aQ24Q1s!%`d+UQ2KO2S2[O2Q1vQ2VO1S2\O2g01igS2]O2S2^Q!%q},fTQ2[Q1dQ!%^k%!%u,$2_!%qk&Q1h!%_6$Q1mO3S2`O2S2aO3S2bO2S2c!t%$>US2dQ2UQ1JQ2WO2!%nd&[Q1]O1S2eO2S2fg01@:S2gQ1GQ2E!sU$vQ1Wg01D3Q1JQ1kQ2MQ2EQ1kO2S2hQ2WQ2e!s:&2eO2O<Q1;g01G^S2iO1Q11Q2iO1g01M:S2jQ2E!s3$N6S2k!s3'RJS2lg01O8S2m!s;'OcS2ng01PBS2oQ2og01PbS2pg01RnS2qQ2Eg01SYS2r!t^,sg01X6S2tQ!s<%!uL%uO4g01UiS2vO7g01X]Q!t6&Q2pO2S2wg01Y?f0f2Q2Mg01Z1S2xg01ZQS2y!%dL%xg01[1f0f2O2Q2yO3dg01[]!tJ%f1O3O4S2zi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q2ff0i257__arith!s<$5O4Q2XeQ2TQ2ZQ2cQ2Yg021`S2{Q2{f0n010!s#%i261HpB0126Q2Z!sX%^Q2bg01=`S2|Q1AQ1SQ1A!zA'ZQ2\O2Q2]O2i271b!sb$7g022=!sI$w!sA$g01\<S2}Q!&2^'Q1:!si'q!y$$HQ19f0O2S2~O1!sx+8!sS$!s{$8f0Q1<fXO6!s_,!tJ+S30Q!t,31!%zU5S!{[$~!{[-31!{[1f0!{Z%32O2O3!tH&JQ1<fYO6!sz:!|G$2aO3!tR3g024AS33Q1i!s>$3a0s!s2%f0Q1;!&#p$34O3O3S35O1!t=%p,3HvaQ1<fZO6Q!sd7Q1<Q!s]'6O1!uq81!t+&7g0258S38!&1P$O1Q35!uO'p,3HavQ1<f[!uS%37Q!sO/6O3Q2d!wo1!vU&9!w>&!x5/kO2S3;!s?&<Q2g!|@$EQ24Q2Ef0!tB$0!s4%!|{$25nQ24f1f0O2O1i291y!sJ$9!sP%S3=Q39Q3;g01A_S3>!su'!s%-1s!t%0!s18!sJ$!s%$M!tE%6L!tP+6oQ1s!tP&4O2i2:1m!s]$:i2;1n!s1$;S3?!uV$q!#4Y&qO2S3@!v,'Q1kg027S!#59&!tg%vQ1v!t_;G!so'vf0O1O2!s>'!#5e$hO<S3AOBQ2]!s%$!#5a$!vs$BO<g01CLS3CQ3:Q!w'@!v\%!|7&!tK-kO1S3DO2Q!vo_!v0+!u}-3DQ!u,-3BO<f3O4Q3<Q3C!zQ$G!~E$Af\O2S3EQ!&9W&!vL%3EO1S3F!%|p+2@!#;_%3GO3S3HQ!#9;'!sr$O1!tG$0!#6u$1GQ1Gg01@_!sx+f1!sI$!w$$!&:J$G!xW$3g01A<!xb&3!z/1IQ3EQ3F!w:&3FO2Q1QQ3!wv'3GO2S3JO<fYO4Q3Hg01DUS3K!uN&!wi$LO1!#;P&vQ3LO1S3MO2g01F6S3NQ26Q27O2S3O!|G$kQ26O2S3P!sZ&27O2!s?'8O2!&9{$!s+%S3Q!sK'!sY$Rg01F^S3Sg01G:S3T!t&%f1!uK$000i2<2Ha!uQ$<S3UQ3RQ3S!si'!t'/!sF$VQ!tl%!wF%2C!wA%WO2S3XQ!tn+3W!tn,5Q26!s7$S3Y!ty3Z!t<&!td%3W!td,!t^'[!t^0!sh0!sF$\!zO';Q!#>61L\S3]!#=D$MXS3^Q2Ef2O2S3_f1Q!#>P%O4Q!#>M+NTS3`!#=8+nQ2o!s%$pQ2l!s=9!#>K%b_S3a!s1%UFS3b!t^$5O2S3cQ2s!y`$T<S3dQ!sA&!&0T%2S3eO4Q2vO7S3fg01WTS3gQ2oO1Q3fO8Q2wQ2z!#=h$!#=\$!#=S$i2=4__x!#8U$=i2>4__x!~{%!}a+4Q1sf!}|$2f1!wR&sf1!s7%2!vc0=!s+$>f0Q2]Q1qf7O!t6%5i2?7__sat18!s7$?i2@!s7&9!s7$@i2A!s7%20!s7$Ai2B!s7&1!s7$Bi2C4cstr!s4$Ci2D3HL!sR%Di2E2H!s2%EO4Q30ei2F3Hav!s9$Fi2G3Hva!s3$Gi2H2S!sk%H!s+$6!s+%Q2[f2O6Q!#?Y-!#F?-Uf0!#<e+!v@$7!sR$:Q1<!#;H&G!#=}&Q31!#;8&Q2MQ1GQ2_O2!#;v%fW!#=n%!sU,1fO3!st$GQ1f!s+$!#>56f0O4Q1o!t$&;fI!sf'f0!#>h;!#?^&4S3h!sb$!u'4:Q1mQ32!t~0:Q2`!t~,!#?n&!sP$1n!sj,n!#A++3hQ!&;z$I1l!so$If1Q1m!th-3h!#A+&mO2S3i!#@K%!s?%b!w20Y!u00f0O3i2J1o!s~$Jg01_;Q1VfX!u]+!vd'S!#79$`bS3jf!s>+O2fT!&>>-!#7P%O2S3kO2S3lQ2|Q2EQ3k!|a$WQ1Yf0O2i2K1z!tA$KQ3CQ3jf1!sx,!{l$!#8?%[!}:+m!#9$+3jQ1vQ24g01a:f1!sS'!#<t'!tO$!u0,!sj%!sE'!sx'O<f0O4S3nQ3m!#:q+3L!#:g-3MQ!#:M$o!#:M?3IQ3LQ3M!#9N&M!#9_'3JO<fZO4S3pQ3oQ!#9R'^O2S3qO1S3r!#9U,q!u`%sQ3Kf4!#9o,f4!s?%tQ3OQ3QQ3UQ3VQ3XQ3ZQ3[Q!#6['2EQ1iQ2ig01HJS3ug01I6S3v!#5J$KGS3w!sJ$KO2S3xQ!s?$Q!s:&!wC+!s6&JO2S3yO3S3zO3g01L0S3{O2!#7g&O3!#7i&Q3]!sm$_f1Q!#7d$3O2S3|!#7Z+Q!#7UUQ2sQ2t!#70&B!xt+}!#70%Q!#7$'!t&V3c!t&$e!sr3!s[Ga!s2$eQ3}O3!sf&O8!#8S<!#8K$!#8C$i2L4__x!~j%L!wz-WQ1kf2O2Q1Wf1!s/'2Q1sf3f4O2!#<|0!#8[-!s+$Lf0Q1vf:O1!}6$Yf5fSO5!#8j$!#8_$!#8T$!#8I$!#8>&M5cstr!#7~$M!s+$C!s+$Di2N3Hj!s?%N!#W<%3lO2g01cBQ3kQ!|@&!{7%rQ!zm,!z^LQ3u!z;1OO2!s71LO2Q3zO3O3Q!z4%!s]8N!s]3M!s7,xQ3yO3!sh-!zv'!zx5!s+%|f2!#?U+!#?a6!{,_e!zuheQ3d!#W`%!#5o,~!{yn!{D%!}'%6O2S40!t>'tO2!{W+!t8`40!t8$c!srm!tp&`O2!szg!st&^O2Q2tQ40!sz2g01QfS41!xy\!w%%cQ3eO3S4!u%+!u^A2Q3dg01e0!tp,2!wf$3Q1@!#47+7O8!s$,!#4AF!#498!#<r$f2!y|,!#4?'4!xx%!s7$5f3!s/%6!wC$!sc$^f7O2!&Q[,sf6f7O2S44!#=n$44Q!&Q:$!#5%1!s+;!#5A5Y!#5D+f5f8fOfSf[f\O9!#5I@!#5@4!#59$O2O6O2i2O2Hj!v,$Oi2P1!s1%PO6Q3i!#D02fX!#[m/e!sn$!#Fn-!s2&!#Ft%O4O4O4g01l`g0288S45fVfUfT!#L{2!#3y&!#3w'!y|W3~!zu$3!ynI3!|N$u!yV+!yJ;!x@'!#B%&6!x]%26!#fS$2f!#8~$5!sN245!sN%45!sN&efSfRfQfPfOfNO;OAi2Q2HF!sc$Qi2R3A1!#M8$Ri2S3A1!#MS$S!#U5$n20!#ca$1012!s/$!#Q6%6i2T3A1!s3%T!sS+1!sS;U3A17!s3$U!sS'1!sS4i2V1!#LE$Vi2W3Hp!#LF$Wi2X2_!#e+$Xi2Y3Shi!s3$Y!sq=!tF'Z3Sl!#H7$Z!tsC!s+$H!sy?!tg%[3Hhi!s3$[i2\3Hlo!s3$\i2]6Habove!sp$]i2^2HK!s2$^i2_2HR!s2$_i2`2P!w9%`i2a2P!tN%ai2b2HL!s2$bi2c1M!s1$ci2d1!s`%di2e4vals!s4$eO2i2f4Hni!#Kg$fo").
Qed.

  (* [comment removed for export] *)
  Theorem ref_open_fail_absent :
    (length path <= 4095)%nat -> path <> [] -> path <> dot_path -> fs_lookup fs0 path = None ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x148d4) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros Hlen Hne Hnd Hfs. apply of_blockA. intros vals R M HL P0 P2 HR HK Habove.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi.
    destruct path_facts as (Sr & Slo & Shi & _).
    pose proof (u64_range (p1 inp rdraw)) as Hpr. pose proof path_len as HPl.
    destruct (openat_regs vals R P2 HR) as (A17 & A10 & A11 & A12).
    assert (HF : fetch_word (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x20b58) = Some ECALLW) by (vm_compute; reflexivity).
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x148d4 : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H. replace (0x148d4 : word) with (Z_to_bv 64 0x148d4) by (apply bv_eq; reflexivity).
    apply ref_open_fail_toolong. exact H.
  Qed.

  Corollary ref_open_fail_empty_w :
    path = [] ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x148d4 : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H. replace (0x148d4 : word) with (Z_to_bv 64 0x148d4) by (apply bv_eq; reflexivity).
    apply ref_open_fail_empty. exact H.
  Qed.

  Corollary ref_open_fail_absent_w :
    (length path <= 4095)%nat -> path <> [] -> path <> dot_path -> fs_lookup fs0 path = None ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x148d4 : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H1 H2 H3 H4. replace (0x148d4 : word) with (Z_to_bv 64 0x148d4) by (apply bv_eq; reflexivity).
    apply ref_open_fail_absent; assumption.
  Qed.

End OpenFail.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
