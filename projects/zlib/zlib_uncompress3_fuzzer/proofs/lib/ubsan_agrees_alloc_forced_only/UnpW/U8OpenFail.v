(* reloc-zl14c *)
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress3_fuzzer_ubsan.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MmapSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AllocSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FileSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvEnv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MuslStrlen OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefLayout OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefNodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ExitBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Exit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefMemcpyLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8MemcpyBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Memcpy OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Memchr OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Strnlen OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8MainEntry OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibTail OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvSpan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U8OpenFail_defs U8OpenFail_tail2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U8OpenFail () := KReplay.lz_vm "#$2WI47Corelib4Init5Peano2le00K!s@19Datatypes3nat02!sEA1C!sE;6lengthI45stdpp9bitvector;definitions2bv!tO/7Numbers7BinNums1N!tN/!sD38positive!sKI3C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW:U8OpenFail!s/+9of_blockAC8!tDuSpec5t_die!t+{?msg_cannot_open!vZ~!vZ43fs0I!ym;4list00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!y3G1!t?<6option0!ta35Logic2eq0!t{=!|1$0!wjv6SymRun7vals_evC9!wdy;U8MainEntry2p1!t5v=SymExec2Sound4SX2S7regs_ok!z1~!z15ENV!vc{?!t>,_defs3srA!uR~!uR47RC_a1_!x+~!x+0know_ok!}W;?!s<23Run<run_segments!v9v5WorldRTgtO_!sl:_!sh$1M?loaded!t\,!}rvRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!|D~!|D1knAC56Stdlib6ZArith6BinInt1Z2leC!#?N?;bv_unsigned!#?U=Z02!}P~!}P4:path_facts!#9S73and!#95w8PropExec3rdn!#CH13Nat3addK!#;WB!#D%<3appK!#=W@2!wvA7Z_to_bv!wr@1!t2B1!yF<3add!#=e9x00!s]<6of_natI!wWvShapeAlg8realizes00K!#6@M6config01!yC~c4mkst!zL~c3fx!{T~ec7seg_rom!~B~!~B46model!uM~ec9u64_range!#5w=t!{s=pow!v0~!v048path_l!#Jr~!#Jr4;openat_regs!|2~c4getrK!#RRC!#4i2!#4+$4True01!#5q@4BvWfC5!~zJSys4Uapi8AT_FDCWDI!#6P>!#5Q<5ldiffC6!tEM2Fs4OpenBopen_ignored_flagsK!#M`:!uqBD!#8d%_obligation_1!#E?J>Riscv!sE+:fetch_word!x~v9SymDriveX6ECALLW!z2wRefNodesArz_!{E&toolong!uH~eX?is_ecall_!uQ&!}}~!}}3=!#6L$_halted!#3G~!#3G3!tH&lazy!#A/+5Lists7ListDef6first!#B/2!{E%8eq_ind_r!#BM6subC4!}0&9micromega;ZifyClasses;rew_iff_rev!#7p<max!sC=!t3E5mkrel!u587iff_sym!t,34Znat5Nat2Z7inj_iff!t3B6mkapp2!so+5!sn$8PeanoNa!v-,!t7=;inj_sub_max!t;B7!vU&!st>6inj_le!sH>9is_nonneg!v{<8max_spec!#E+8or!#6Y=>pow_po!t2'I!#8h<!sj=:pow!sf+!v04:ZM!v;,!s_$!|;$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#;k-!#:J53!t6K2!u\N1!sR66VarMap1t!tA8!sD,!sbA2I!sD?!wP75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#e4<uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!yg>5PExpr!sI8!st13Op2!tg8!sp24!sIE!#pI<!w,%!veG3!u#I1!#T\C2!soI3!yP<8B!tb&!sH6!|]-CZ!sT$Checker_sou!z,?bool!#t0=!sF%1!t@A=!t@0!sR6!|u&4find!#:{76!#=2$!sa+!#=l$4List9app_nil_r!sD7:!#>/$_ap!#_Nv7SeqExec:rdn_!#?A%!#C_~9rd!sM&!vD3!#x{%t!#<5Ct!#=m?add!#>~Badd!|gE3!#iA~!#iA,u_small!t_E7!y372In!#b'~!#b'8nonul!#ejz!tE-9I!zQ+!|`73not!#NWJ5State9TASK_SIZE!vS~!vS4D!vS$below_task_size!tO~!tO4Aafter!#N}&fail!vUQ<ENAMETOOLONG!#Ps~?!#Ps+empty!#Tr73and!#|93!sA%5False00!v{~!v{4G!xL7_lt!#tJN:valid_argv!w`Q7in!s\&!#Ot6!#O1$fl!#L-A3inj!sI68ZifyInst7Inj_Z_Z!#O?Dapp!u6Q6ENOENT".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8OpenFail_defs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8OpenFail_tail2.S0OpenFail_tail OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8OpenFail_tail2.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.
(* a worker port727 (): the entry pc as the launch block sees it. *)
Local Notation ENT := (Z_to_bv 64 (Z.of_N TgtO_zlib_uncompress3_fuzzer_ubsan.M.init_pc)) (only parsing).
Local Notation RPH := TgtO_zlib_uncompress3_fuzzer_ubsan.M.phdrs (only parsing).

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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x21e34) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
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
       realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x21e30) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) T) ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x14904) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) T.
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst (regupd R 10 (errno_ret e)) (v_addi (Z_to_bv 64 0x21e30) 4) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros e vals R M He HL P0 P2 HR HK Habove.
    rewrite v_addi_pc4 by lia. change (0x21e30 + 4)%Z with 0x21e34%Z.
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x14904) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U8OpenFail ()) [] "#'$8p%1p%2p%3p%4p'2g0000S10g000JS11Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg000iS12O1O1S13O1S14O1S15O1S16O1S17O1S18O1S19O1!s$aS1:!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$%S1;g001HS1<g001hS1=g002KS1>g002iS1?Q!s%$g003NS1@!s[%AO1S1BO1S1CO1S1Dp,4pathO2S1EO2S1Fg0043g005ig007G!sF'1g008oO2S1Gg00:_S1HQ1=Q1>Q!t6'Q!s}%IO1S1JO1S1KO1S1LO1S1M!se$;?Q!tj$;kS1N!sW$!tb&OO1S1PQ1MO2Q1Mg00<PS1QQ1DO1S1RpB1000g00=2S1Sg00=LS1TQ1<Q1Mf2O2Q1:O3Q1S!sa%=kS1Uf3Q12O2p,3sp0!sC'Q1Uf4Q13O2g00?Mp,3inpp,5rdrawO2S1VO3g00A4g00BbS1Wf5!u,$DRg00F>S1XO1f4!sJ$H2g00I`g00JYg00LgQ1X!sR$NH!s0'Oh!s0$O4S1YQ1Wf6O1f4g00Q!sH%O4!t}%S4S1Zg00SPS1[Q1L!u%&2S1\Q!s7$f!s3$]O2!u;$Rf7f1O1p,4mem0f1O1O3!v>%i201xpB1120p,4SPloQ!t#$T:S1^!wj-!s%wN!s%O!xb&_!{87`!s1,a!sF5!s$QS1bQ1\O2!v+$hiQ1ZQ1\Q!v&~!v&%!s%A!{y$c!ts/dO1!s$iS1e!{@$TXg00VOS1f!yH$QQ1H!|X&gO1S1hg00VjS1iQ1Y!y]&Q1Vg00XJQ1EQ11Q12O1O2S1jO4S1kg00XaS1lQ1gg00YCS1mQ!#3<'g00Y`S1nQ1Dg00Z@S1oQ1Cg00ZfS1pO2S1qg00[DS1r!tR$O3S1sO3S1tO2S1uO3S1vQ1f!wb'[Q1LQ1VO2S1!}G$x!sB'wg00[dS1y!x14!ym+?!s+'?!s2-NQ!w3/!vT9zO2O2S1{g00\AQ1g!s%$SQ1hQ!vB1o!tk$y!t[%\[S1|Q1EO1S1}O2S1~O2Q19O4Q!vH$!}k$20O3i212t8pB0121O2S!s'%2O2S23O2!uT$vQ23g00];S24Q1Yg00^bS25g00_WS26g00a8S27f;!tP'!{#2N!un4!s%+I!uq@2S28f:g00bXQ1YO1S29O5g00d<S2:O2Q1GO3f0!to%!tx$xQ22Q!ts$Q25Q26Q27f?Q28f>Q29O5Q!s\0!sS$1fQ1{Q21!s\3CQ28fB!s\6{Q21g00eoQ1VO1!xl'pQ1w!{A$gUS2;!wG%h1S2<!v''!#3Y$2=!s6$KO1S2>O2S2?O2!s]$hN!sm$}!sE$NQ!#3a$S2@!sC$jCfIfHfDfCO4Q!|B&Mg00l;S2AfHg00m\S2BQ1P!se'B!se%Cg00n?S2Dg00n[S2EQ1PQ2CO2dO!xJ$!wt5_!s_%F!wE'GO3!t@+Q2AfHQ!t6,?Q1OO1S2HO1S2IQ2DQ!t/&I!t/&g00o>S2J!sj>N!sj&!v0$L!sj-L!ts+VO3Q1Sg0108S2Mg010VS2N!}@&!ta5?!#7h+!uB%O!s|-O!s|&O2g0115S2PO2Q1p!s9%!{T&!tu'I!s~&2CQ2DO3S2QO2Q!v/4!sL+I!sL&RO2Q!ui4!sL+L!sL&S!uP,Q2MQ!uF/!sR+O!sR&T!ti$!ty0!zl3JQ28fI!zl6!tO'KQ!u59LQ!u#9LQ!tq?LQ!tc8!sg/M!t#:M!t#@M!t#6!ub3NQ28fM!ub>O!tI:P!tI@P!tI7!se/Q!se@Q!se4!u-3RQ28fQ!u->S!t/@T!t/4g012<S2UQ1Q!#Fe&JO1S2VO1S2WO1S2XQ1lQ2WQ2BQ2V!|~'NQ!~=&1S2Yg012VQ2VQ2YO2!x5'SQ2Xg013I!u6$8O2!sm%g014KS2ZO2O3S2[dQ2[g015o!sL$7fVQ28fUQ2:Q2Zf0g017]g019Jg01;Df:f6f1g01=<S2\Q1DQ1;!#I,&3S2]Q1Gg01=[S2^Q1MQ1V!s+$!#;%+fVf0Q1;!#:[&Q2]O2O3i221bpB0122Q2^Q1gQ1mQ1DQ2]Q!t3$g01>9Q1;Q1EO2S2_Q1sO3O3!#<,&gf0Q2]O3i231l!sm$3g01>PS2`!sF$TQ12Q2_O3S2a!wX&1pg01?;S2b!s1&XS2c!vx$dO1S2dQ1}O2S2eO2S2f!wi$@5S2gQ1T!sd$SQ1TO1Q1|!su%O1!t3$Tg01@Z!t0'|f1!sI$f0O1!xx%1Tf1f0!st$A7!s1$!ur$41y!u'$4!s+$0S2hQ12Q1pQ2U!ty%O2Q2_Q2fg01AZS2i!t;%!tZ&!s%$g01B@!t]$!s%$!s=&b!sk$c!t8&2i251m!t2$5i261n!s1$6g01B`Q1;Q2d!t?&2dO2S2jQ1EQ1}!tS'!v,$kOBO<g01CGS2l!vy'<Q1MfWO2S2m!#M5'!uv$Q2mO1S2n!#7x+2H!zo'oO3S2pQ!vp?2hQ2mQ2n!td'nO2Q1:Q2o!s7'oO2S2qO<fTO4Q2pQ2lQ1FQ1ZQ!x,+r!t/-0!t&$Zg01CnS2s!uh'!u]+kO<S2tfYO4Q2rg01DPS2u!#BU$2v!#>Z&!s|$wQ2u!um&ZO2S2xO1!sF'|Q2xO1O2g01E5!wD$e!s3%WS2yQ1fQ2;!s<'!~y'fQ2e!#4R'ZQ2e!x_$S2z!sG,!#8|+f!xZ%F1S2{Q2=Q!#?c$|!s}'=O2S2}!t[&2>O2!s?'?O2!#Ny$!s+%S2~!sK'=O2S30g01FYS31g01G5S32!t&%f1O3pB0000i272Ha!yG$7S33Q30Q3!uk'!t'0!sF$4Q!tl%!xf%2K!xa$35O2S36Q!tn+35!tn,<Q2=!s7$S37!ty238!t<&!td%35!td,!t^'9!t^0!sh0!sF$:p-0p-0!{}&1ng01GYS3;g01HES3<g01I1S3=!v{%IZ!s-%JC!s-&d!#?m$2g01KBS3>!sk$3O2S3?O3Q!s6&2O2S3@!~:$KkS3AO2Q1rQ3;!~Z%H!s0$g01LWS3B!s~%M5S3C!{Q$f1Q!s;+SS3DQ2Mf!sv$Ef2Q!sJ&O4O4g01N1S3F!s7$g01NOS3Gg01O3S3H!s;'O^S3Ig01P=S3JQ3Jg01P]S3Kg01Q=Q!sN&Q3IQ!sD$Q!s?%aS3L!sB:RES3M!sB;iS3N!u/%STS3OQ!#4]%S3Pg01T7S3Qg01T^Q2MQ!sD%2dO2S3Rg01UAS3!#3/$OO2S3TO3!uW$UdS3UO7g01VDS3V!tG7f4O6O7Q!u$9Q!sZ:5O6Q!u>9Q!u9$Q!t[&@O2S3Wg01VhS3XQ3PO4Q3UO7O7!tc$WOS3YQ3JO1Q3G!st9!t3@Rg01X1S3ZQ3T!t$&S3[Q!sz+!sc@PQ3XQ3W!t`'8O8g01XX!sY,KO2S3\g01Y:f0f2Q2Ug01YlS3]g01ZLS3^!#3~$!s6%lf0f2O2Q3^O3dg01[X!x-%f1O3O4S3_i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!}M$;i2<4__x2!s4$<i2=4__p!sB%=i2>4__p!sB%>!}T0!#5}/cQ2df1O2O2!#_c$ff!#9T%f0!#F+,ZQ2d!|>%`!#=t'f2!#]C&!~i-;!s+$<!s+$=!s+$>f0Q!#6h&f5Q2eO3Q1}f5f6f9O6i2?7__arith!uX$?i2@7__sat19!s7$@i2A!s7%20!s7$Ai2B!s7&1!s7$Bi2C!s7&2!s7$Ci2D3z18!s3$Di2E3H!s3&Ei2F5cstr!sq%Fi2G4cstr!s4$Gi2H6Hlong!sD%Hi2I3HL!s3%IO4Q2ag01\7S3a!#@~%1TQ1S!#B%4f0!#As&2]O3!#>A'\S!sK%!y6%!s\4!sw$!s],eQ2_f0O6i2J1H!tQ$J!sN';Q1tO3S3bg01]1!#DO/Q1sO4O6!t/&3b!sq$Q3a!s4&!#XZ0fWQ1V!#DX$20!tw&3g01]PQ1YfVQ1j!sF$tQ1;!si$hQ1k!s+$!si4jO4f0O3i2K1o!sm$Kg01_6!sm$!#Yh'!st%Tg01`]S3cf0Q1jO2fR!#Z&-!#CY%O2S3dO2S3eQ2!#50$d!z2$ZQ1\f0O2i2L1z!t7$LQ2lQ3cf1!ss$!{;$!#DC%y!#Uy&@!sv%fO2S3g!#@<+3cQ1|Q2;g01a5f1!s^'!#Bj%!tU&Q1jQ3fQ!#D>9aW!#D>+1yg01b7!#@y'!#_a&!tQ'!t#'!t_'OBS3hO<f0O4S3iQ3gQ!#Cu1[O2S3j!#Cu13jO1S3kQ2oO3S3l!#CcB3jQ3k!tH&3k!#Cc+qO<fXO4S3mQ3l!#C[%2rQ2tf]O4S3n!s3$vQ!#Be-^O2S3oO1S3p!#Bh+3o!vz%qQ2uf6!#C&,f6!s?%rQ2|Q2~Q33Q34Q36Q38Q39Q3:!ve+Q1nQ3;Q3<Q3=!tu$?!s/'!#>3$!#cG&Q3@O3S3sO3Q!#>80S3t!#>;&!#=y$Q3Ef1Q!#=y$3O2S3uO4Q!#=h%!#9HXPQ3Z!#:[&N!yg+v!#8s%Q!#:L_W!t&-?!t&+w!t&4!skDg01bZS3x!s7$wQ3vO3!#:d,Q3\Q3_!#9\$!#9P$!#9G$!#9?$!#97&M4__x!~g%M!wh-Z!#8<$2Q1Zf1!s/'2Q1yf3f4O2!#D|0!#8U3Mf0Q1|f<O1!~?$\f5fSO5!#8<&N!#8<%!td%N!#8B$!#87$!#8+&O5cstr!#8;$O!#7_$!#7W$!#7M$!#7F$i2P3Hj!#7S$P!#Ua%3!#J8$c=Q3dQ!|s%!{X%!{H/3pQ!z~,!zoG!zr6!zi%7O2!s716!s735!s7,?!{7$!s$%!{8&!s{88!sj34O2Q3s!s]-!{o'!#G'+!{n'!s+%u!#F`-!#G-&!|-&4O2f4!#F~-!|7gw!|#hwQ3QQ!{5&T!#FY%!#7u,y!{E+!t5aT!u%$!#G_$@O2!~2n!u1%!~8%AO2S3z!u<'zO2!u4jz!t8$W!srn!tp%e!v$j!st%bO2!t&$z!sz4L!y{\x!w0'wO3S3{!t$+!sa@{Q3Qg01dk!tk,2=O2Q1L!#6'+7O8!s$/!#67F!#6/$i2Q4__x!#\Q$QQ!#6@41O2Q2;!#67$4!#>H,2Q1Zf5!z=$Q1Zf3Q1yf5!y<%!s7$6f4!s/%7!w_$!st$bf8O2!#p`,yf7f8O2S3|!#A<$3|Q!#p?$!#7A1!s+A!#7_1!s+$Qf0Q1}Q1\!#7k+f5f:fLfOfSf[f\O;!#7r$!#7g:!#7^@!#7W$O2O6O2i2R2Hj!v^$Ri2S1!s1%SO6Q1ufJO6Q2`Q10Q1;!#Cs$!#\u$3fO2!#\r4Q!#\m/jQ3fQ3hO<!#BC2XO2S3}!#BC2}O1S3~!#BC$40!#BCC}Q3~!#BC&~!#BC0UO4S41Q40!#BC/ZO4S42!#BC/3jO1S43!#YV&kO2S44!#:&>!#8E%!#8A+DQ2M!yy$!#7h_R!#3W9!s[F!}H+!#7A+!|MC!|&&2df0!x>+1yf1!|'/!z[/!zI$f7O2!z0F!z&6O4O8Q2]f0O6!s7$JQ2AfVQ2SO2S45f2O6g01eNQ1DQ1qQ2]O3S4!s9$eg01g\!$%_+!zA$qf0O5O1i2T3Hi!#fh$Tg01iIQ46O1eQ!#ke/ZQ1yQ1]Q2dO2g01ibS4!u=$0122g01jZ!sI$~Q47O2Q!yH%!y8/43Q!x}A!s%%!#G19!#>F&3!#>$O[!#8I`!x}+TO3!#>U9!sfIR!sf2!#7<P!v;-`!wM%f1f3!#X<&!s6$2!w\$f3!#FFF}Q47Q1wf7f9!#FB&!zDS!z9&!z/+l[g01nYS48fWfVfU!~95!w{%!ww,!#;|Vy!#=t,!#~<-A!#~<'49O2S4:!#<8G4:!su1`O1S4;!#>s'O7!wg;!#:Q&!#Rs%49!wL%49Q!se$2f!#I8$?!sN38!sN&8!sN&efTfSfRfQfPfOO;ODi2U2H!w4%Ui2V3A1!|l%Vi2W3A1!#^T$W!#q^$n200100001012!s/$!#i_%Ji2X3A1!s3%X!sS+1!sS;Y3A17!s3$Y!sS'1!sS4i2Z1a!tg$Zi2[3HPl!s3$[i2\3Hp!#\j$\i2]2_H!sq$]i2^3Shi!s3$^!s~=!tS'_3Sl!#Yl$_!u$E`2Sr!s2$`!t#?!tz%a3Hhi!s3$ai2b3Hlo!s3$bi2c6Habove!sp$ci2d2HK!s2$di2e2HR!s2$ei2f2P!wL%fi2g2P!tT%gi2h2HL!s2$hi2i1M!s1$ii2j1!s`%ji2k4vals!s4$kO2i2l5Hlong!s7$lo").
Qed.

  (* [comment removed for export] *)
  Theorem ref_open_fail_empty :
    path = [] ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x14904) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U8OpenFail ()) [] "#&t1p%1p%2p%3p%4p'2g00=2S10g00:_S11g001hS12g002KS13g002iS14Q!s%$g003NS15O1O1S16O1S17O1S18O1S19O1S1:p,4pathg00[DS1;Q!s=%<O3g0043g005ig007G!sN&O1g008oO2S1=Q11Q12Q13Q!t>'Q!t,%>O1S1?O1S1@O1S1AO1S1B!s`$;?Q!tr$;kS1C!sW$!tj&DO1S1EQ1BO2Q1Bg00<PS1F!t\&GpB1000Q!um$=LS1Hg001HS1IQ1Bf2O2g000JS1JQ!s%~!s%<g000iS1K!u?%LO1S1MO1S1NO1S1OO1S1P!sA%QO1!s$aS1RO3Q10!v@%=kS1Sf3Q1KO2p,3sp0!sC'Q1Sf4Q1L!v7$?Mp,3inpp,5rdrawO2S1T!xM$A4g00BbS1Uf5!wd$DRg00F>S1VO1f4!sJ$H2g00I`g00JYg00LgQ1V!sR$NH!s0'Oh!s0$O4S1WQ1Uf6O1f4g00Q!sH%O4!t}%S4S1Xg00SPS1YQ1A!u%&2S1ZQ!s7$f!s3$[O2!u;$Gf7f1O1p,4mem0f1O1O3!xu%i201xpB1120p,4SPloQ!t#$T:S1\!zI-!s%wC!s%O!{A&]!x77^!s;5!s$YS1_Q1ZO2!v%$hiQ1XQ1ZQ!v#~!v#%!s%A!~U$`!u3E!s$SS1a!{:$TXg00VOS1b!yB$FQ1:O1S1cg00VjS1dQ1W!yO&Q1Tg00XJS1eQ1IQ19!#4v&2S1f!}v$KO1O2S1gO4g00XaS1hQ1:g00YCS1i!sW,g00Y`S1jQ19g00Z@S1kQ18g00ZfS1lO2S1mQ1<O3S1nO3S1oO2S1pO3S1qQ1b!w\'YQ1AQ1TO2S1rO2S1s!sB'rg00[dS1t!x'4!yd+4!s+'4!s2-CQ!w,CS1uO2O2S1vg00\AQ1:!s%$0Q1cQ!vG1k!tk$t!t[%\[S1wQ1f!v;%xO2Q1QO4Q!v;$!}_%yO3i212t8pB012!sM$zO2S1{O2S1|O2!uQ$qQ1|g00];S1}Q1Wg00^bS1~g00_WS20g00a8S21f;!tM'!zv2C!uk4!s%+>!un@2S22f:g00bXQ1WO1S23O5g00d<S24O2Q1=O3f0!to%!tx$sQ1{Q!ts$Q1~Q20Q21f?Q22f>Q23O5Q!s\0!sS%bQ1vQ1z!s\3CQ22fB!s\6vQ1zg00eoQ1TO1!xi'lQ1r!{;$gUS25!wD%h1S26!v''!#3M$27!s6$@O1S28O2S29O!#;?$jCfHfGfCfBO4Q!{w&Bg00l;S2:fGg00m\S2;Q1E!sg$CQ17!sw%<g00n?S2=g00n[S2>Q1EQ2<O2dO3O2!wW7]!s_%?!w$'@O3!t@+Q2:fGQ!t6,4Q1DO1S2AO1S2BQ2=Q!t/&B!t/&g00o>S2C!sj>C!sj&!s'$E!sj-E!ts+TO3Q10g0108S2Fg010VS2G!|x&!ta54!#7?+!uB%H!s|-H!s|&O2g0115S2IO2Q1l!s9%!{7&!tu'H!s~&2<Q2=O3S2JO2Q!v/4!sL+B!sL&KO2Q!ui4!sL+E!sL&L!uP,Q2FQ!uF/!sR+H!sR&M!ti$!ty0!zO3IQ22fH!zO6!tO'JQ!u59KQ!u#9KQ!tq?KQ!tc9!sg-L!t#:L!t#@L!t#6!ub3MQ22fL!ub>N!tI:O!tI@O!tI8!se-P!se@P!se4!u-3QQ22fP!u->R!t/@S!t/4g012<S2NQ1F!#Hs&?O1S2OO1S2PO1S2QQ1hQ2PQ2;Q2O!|~'CQ!~=&1S2Rg012VQ2OQ2RO2!x5'0Q2Qg013IQ1WQ2!s9$hQ2Pg014KS2SO2O3S2TdQ2Tg01oT!sL$1fUQ22fTQ24Q2Sf0g017]g019Jg01;Df:f6f1Q1=g021@S2Ug0000S2V!#=I$Q1<O2S2W!#HgR!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%iRO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$GS2XO2S2YQ1bg01iIg01eNQ19Q!%s7&2ZO1S2[Q1bQ25Q1t!%`d+UQ2LO2S2\O2Q1wQ2WO1S2]O2g01ibS2^O2S2_Q!%r&,fTQ2\Q1eQ!%^k%!%u2$2`!%qp&Q1i!%_6$Q1nO3S2aO2S2bO3S2cO2S2d!t%$>PS2eQ2VQ1KQ2XO2!%nd&\Q1^O1S2fO2S2gg01@5S2hQ1HQ2F!sU$wQ1Xg01CnQ1KQ1lQ2NQ2FQ1lO2S2iQ2XQ2f!s:&2fO2O<Q1;g01GYS2jO1Q11Q2jO1g01M5S2kQ2F!s3$N1S2l!s3'RES2mg01O3S2n!s;'O^S2og01P=S2pQ2pg01P]S2qg01RiS2rQ2Fg01STS2s!t^,tg01X1S2uQ!s<%!uL%vO4g01UdS2wO7g01XXQ!t6&Q2qO2S2xg01Y:f0f2Q2Ng01YlS2yg01ZLS2z!%dL%!s6$lf0f2O2Q2zO3dg01[X!tJ%f1O3O4S2{i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q2gf0i257__arith!s<$5O4Q2YeQ2UQ2[Q2dQ2Zg021[S2|Q2|f0n010!s#%i261HpB0126Q2[!sX%_Q2cg01=[S2}Q1BQ1TQ1B!zA'[Q2]O2Q2^O2i271b!sb$7g0228!sI$x!sA$g01\7S2~Q!&2f'Q1:!si'r!y$$IQ19f0O2S30O1!sx+8!sS$!s{$8f0Q1<fXO6!s_,!tJ+S31Q!t,31!%zZ5TQ1eQ30!{[-32!{[1f0!{Z%33O2O3!tH&JQ1<fYO6!sz:!|G$2bO3!tR3g024<S34Q1j!s>$3a0s!s2%f0Q1;!&#u$35O3O3S36O1!t=%p,3HvaQ1<fZO6Q!sd7Q1<Q!s]'7O!uq91!t+&8g0253S39!&1U$O1Q36!uO'p,3HavQ1<f[!uS%38Q!sO/7O3Q2e!wo1!vU&:!w>&;!sD-lO2S3<!s?&=Q2h!|@$FQ25Q2Ff0!tB$0!s4%!|{$25iQ25f1f0O2O1i291y!sJ$9!sP%S3>Q3:Q3<g01AZS3?!su'!s%-1t!t%0!s18!sJ$!s%$N!tE%6G!tP+6jQ1t!tP&4O2i2:1m!s]$:i2;1n!s1$;S3@!uV$r!#4Y&rO2S3A!v,'Q1lg027N!#59&!tg%wQ1w!t_;H!so'wf!{T$!s>'!#5e$iO<S3BOBQ2^!s%$!#5a$!vs$CO<g01CGS3DQ3;Q!w'@!v\%!|7&!tK-lO1S3EO2Q!vo_!v0+!u}-3EQ!u,-3CO<f3O4Q3=Q3D!zQ$H!~E$Bf\O2S3FQ!&9\&!vL%3FO1S3G!%|p+2A!#;_%3HO3S3IQ!#9;'!sr$O1!tG$0!#6u$1HQ1Hg01@Z!sx+f1!sI$!w$$!&:O$H!xW$3g01A7!xb&3!z/1JQ3FQ3G!w:&3GO2Q1RQ3!wv'3HO2S3KO<fYO4Q3Ig01DPS3L!uN&]O2S3MO1!#;P&wQ3MO1S3NO2g01F1S3OQ27Q28O2S3P!|G$lQ27O2S3Q!sZ&28O2!s?'9O2!&:$$!s+%S3R!sK'!sY$Sg01FYS3Tg01G5S3U!t&%f1!uK$000i2<2Ha!uQ$<S3VQ3SQ3T!si'!t'/!sF$WQ!tl%!wF%2D!wA%XO2S3YQ!tn+3X!tn,6Q27!s7$S3Z!ty3[!t<&!td%3X!td,!t^'\!t^0!sh0!sF$]!zO';Q!#>61LWS3^!#=D$MSS3_Q2Ff2O2S3`f1Q!#>P%O4Q!#>M+NOS3a!#=8+oQ2p!s%$qQ2m!s=9!#>K%bZS3b!s1%UAS3c!t^$5O2S3dQ2t!y`$T7S3eQ!sA&!&0T%2S3fO4Q2wO7S3gg01WOS3hQ2pO1Q3gO8Q2xQ2{!#=h$!#=\$!#=S$i2=4__x!#8U$=i2>4__x!~{%>!}X'5Q1tf!}|$2f1!wR&tf1!s7%2!vc0=!s+$>f0Q2^Q1rf7O!t6%5i2?7__sat18!s7$?i2@!s7&9!s7$@i2A!s7%20!s7$Ai2B!s7&1!s7$Bi2C4cstr!s4$Ci2D3HL!sR%Di2E2H!s2%EO4Q31ei2F3Hav!s9$Fi2G3Hva!s3$Gi2H2S!sk%H!s+$6!s+%Q2\f2O6Q!#?Y-!#F?-Uf0!#<e+!v@$7!sR$:Q1<!#;H&H!#=}&Q3!#=a'Q2!#7M$`O2!#;v%fW!#=n%!sU,1gO3!st$HQ1g!s+$!#>56f0O4Q1p!t$&;fI!sf'f0!#>h;!#?^&4S3i!sb$!u'4:Q1nQ33!t~0:Q2a!t~,!#?n&!sP$1o!sj,o!#A++3iQ!&<#$I1l!so$If1Q1n!th-3i!#A+&nO2S3j!#@K%!s?%c!w20Y!u00f0O3i2J1o!s~$Jg01_6Q1WfX!u]+!vd'T!#79$`]S3kf!#BR,fT!&>C-!#7P%O2S3lO2S3mQ2}Q2FQ3l!|a$XQ1Zf0O2i2K1z!tA$KQ3DQ3kf1!sx,!{l$!#8?%\!}:+n!#9$+3kQ1wQ25g01a5f1!sS'!#<t'!tO$!u0,!sj%!sE'!sx'O<f0O4S3oQ3n!#:q+3M!#:g-3NQ!#:M$p!#:M?3JQ3MQ3N!#9N&N!#9_'3KO<fZO4S3qQ3pQ!#9R'^O2S3rO1S3s!#9U,r!u`%tQ3Lf4!#9o,f4!s?%uQ3PQ3RQ3VQ3WQ3YQ3[Q3\Q!#6['2FQ1jQ2jg01HES3vg01I1S3w!#5J$KBS3x!sJ$LO2S3yQ!s?$Q!s:&!wC+!s6&KO2S3zO3S3{O3g01KkS3|O2!#7g&O3!#7i&Q3^!sm$`f1Q!#7d$3O2S3}!#7Z+Q!#7UUQ2tQ2u!#70&C!xt+~!#70%Q!#7$'!t&V3d!t&$f!sr3!s[Gb!s2$fQ3~O3!sf&O8!#8S<!#8K$!#8C$i2L4__x!~j%L!wz-XQ1lf2O2Q1Xf1!s/'2Q1tf3f4O2!#<|0!#8[-!s+$Lf0Q1wf:O1!}6$Zf5fSO5!#8j$!#8_$!#8T$!#8I$!#8>&M5cstr!#7~$M!s+$C!s+$Di2N3Hj!s?%N!#W<%3mO2g01c=Q3lQ!|@&!{7%sQ!zm,!z^LQ3v!z;1PO2!s71MO2Q3{O3O3Q!z4%!s]8O!s]3N!s7,yQ3zO3!sh-!zv'!zx5!s+%}f2!#?U+!#?a6!{,_f!zuhfQ3e!#W`%!#5o+40!{yn!{D%!}'%6O2S41!t>'uO2!{W+!t8`41!t8$d!srm!tp&aO2!szg!st&_O2Q2uQ41!sz2g01QaS42!xy\!w%%dQ3fO3S4!vq+!u^A3Q3eg01dk!tp,27O2S44Q1A!#47+7O8!s$,!#4AF!#498!#<r$f2!y|,!#4?'4!xx%!s7$5f3!s/%6!wC$!sc$_f7O2!&Q[,tf6f!tw$5!#=n$45Q!&Q:$!#5%1!s+;!#5A5Z!#5D+f5f8fOfSf[f\O9!#5I@!#5@4!#59$O2O6O2i2O2Hj!v,$Oi2P1!s1%PO6Q3j!#D02fX!#[m/e!sn$!#Fn-!s2&!#Ft%O4O4O4g01l[g0283S46fVfUfT!#L{2!#3y&!#3w'!y|W40!zu$4!ynI4!|N$v!yV+!yJ;!x@'!#B%&!xS$XQ27!#fS$2f!#8~$5!sN246!sN%46!sN&efSfRfQfPfOfNO;OAi2Q2HF!sc$Qi2R3A1!#M8$Ri2S3A1!#MS$S!#U5$n20!#ca$1012!s/$!#Q6%6i2T3A1!s3%T!sS+1!sS;U3A17!s3$U!sS'1!sS4i2V1!#LE$Vi2W3Hp!#LF$Wi2X2_!#e+$Xi2Y3Shi!s3$Y!sq=!tF'Z3Sl!#H7$Z!tsC!s+$H!sy?!tg%[3Hhi!s3$[i2\3Hlo!s3$\i2]6Habove!sp$]i2^2HK!s2$^i2_2HR!s2$_i2`2P!w9%`i2a2P!tN%ai2b2HL!s2$bi2c1M!s1$ci2d1!s`%di2e4vals!s4$eO2i2f4Hni!#Kg$fo").
Qed.

  (* [comment removed for export] *)
  Theorem ref_open_fail_absent :
    (length path <= 4095)%nat -> path <> [] -> path <> dot_path -> fs_lookup fs0 path = None ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (Z_to_bv 64 0x14904) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros Hlen Hne Hnd Hfs. apply of_blockA. intros vals R M HL P0 P2 HR HK Habove.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi.
    destruct path_facts as (Sr & Slo & Shi & _).
    pose proof (u64_range (p1 inp rdraw)) as Hpr. pose proof path_len as HPl.
    destruct (openat_regs vals R P2 HR) as (A17 & A10 & A11 & A12).
    assert (HF : fetch_word (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x21e30) = Some ECALLW) by (vm_compute; reflexivity).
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x14904 : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H. replace (0x14904 : word) with (Z_to_bv 64 0x14904) by (apply bv_eq; reflexivity).
    apply ref_open_fail_toolong. exact H.
  Qed.

  Corollary ref_open_fail_empty_w :
    path = [] ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x14904 : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H. replace (0x14904 : word) with (Z_to_bv 64 0x14904) by (apply bv_eq; reflexivity).
    apply ref_open_fail_empty. exact H.
  Qed.

  Corollary ref_open_fail_absent_w :
    (length path <= 4095)%nat -> path <> [] -> path <> dot_path -> fs_lookup fs0 path = None ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst regs0 (0x14904 : word) mem0 (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0)
               (t_die (msg_cannot_open path) fs0).
  Proof.
    intros H1 H2 H3 H4. replace (0x14904 : word) with (Z_to_bv 64 0x14904) by (apply bv_eq; reflexivity).
    apply ref_open_fail_absent; assumption.
  Qed.

End OpenFail.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
