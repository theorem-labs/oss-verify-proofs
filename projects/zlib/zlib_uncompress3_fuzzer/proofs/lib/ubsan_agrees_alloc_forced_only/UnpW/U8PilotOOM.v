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
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ModelAmb.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Cases Require MmapBase.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress3_fuzzer_ubsan.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SimInv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ExitSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MmapSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AllocSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FileSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SpecConsts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibKnowFrame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefNodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ExitBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Exit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefMemcpyLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8MemcpyBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Memcpy OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8MainEntry OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MemSplit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvSpan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U8PilotOOM_defs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require SymDriveKN.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U8PilotOOM () := KReplay.lz_vm "#%18I4ELinuxProcessSemantics?!s<25State7FdEntry00I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C!uY:5Riscv7Prelude5bvmap!swG1!ur<6option!v<45Logic2eq!vV>3nat00C!t%<lengthK!se@2!sEA1C89OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6SymRun7vals_evC9!t0t=SymExec2Sound4SX2S7regs_okC:!t<t4UnpW:U8PilotOOM5!s/$3ENV!uQv!t;$?!t;,_defs4srF0!uP~!uP17RC_a1_1!x#~!x#/know_okC!#3|I3Run<run_segments!v6v5WorldRTgtO_!sl:_!sh$1M?loaded!t\,!|^vRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!|B~!|B03knEC!#6r65proj1C56Stdlib6ZArith6BinInt1Z2leC!#;GO<sp_window_loC!#;&?;bv_unsigned!#8^73and00!tN\hiI!#</<Z00!uk<6modulo!#<m=Z!#<H>1Z01!w2=!#9y<!#>W$2I!y%u8!#3o&3SX26ke!#@0$K!t7~!t7/1!t7~!t7$5saddr!t6~!t6&4exp!t5~!t51!ywA3!tS~!tS-3K!#DI?5Instr5aluop!v6~!v6&!yf'5!t7~!t706!t7~!t707!t7~!t708!t7~!t704!#5<A!#H8v8SymDrive6rz_run!#Ef~!#Ef/FUEL!t;~!t;05STOPS!#H9~!#H90cr!#8v~!yJ$9sym_state01I!#5,~!#5,'0!#<R~!{m$s!#<R~!#<R-!t7&!vW~!vW%8sidecond!uJ~!uJ&7scripts!#VF=4bool00!#3KvPropExec7seg_rom!#Pw~!#Pw0model1g!uKv4Spec5t_die!t+{7msg_o!vM~!vM33fs0K!#\4:!yP>prod!~_~!~_&!#5&,!t:~!t:%!|>+0K!ulA!#Wjv!#3'1ym_execK!}oA!tW~!tW%5carry!t4~!t4%s_log!ub,5Lists7ListDef6Foral!ucy!#\$58sc_denot!wB<!#eS&2!v6~!v6$6s_regs!un~!un-9mem!uo%!#AKz>U8LibStdioCall@stdio_call_sound!#FI~8blob!#g^y!uS$;U8MainEntry6!t;$0!#]&~!#]&/srF!#^>~!#^>1!t:~!t:14resG!y'xhapeAlg6t_exit!#=az9exit_code!#]\78eq_transI!|~~!|~-9!|~%res00!~A~!~A/:!~A,!#6LC!#`y87f_equal!z2~!z207resG_eqI4!#cZ%9micromega:ZM!s1';!#co$!tV$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#CT<uni!t\?4kind01K!tXL!sQ77EnvRing5PE!#`#%!stB3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker!#:%%!sX@=!sX0C!xO<4find!#l&@7Z_to_bv!#?1~3SX26e!#@b$!t5~3SX23env!#C/w!#3d65sc_wb!t;~!t;4p!{<E4!{<I!|-F!#sS<3sub!#q'<of_nat!#9i;ind_r!#E%~!#E%+7u_small!tz<>pow_pos_nonneg!#v<=t!v'=pow!#uL74True!#tL=:pow!tG&!#7h?1!#7JE5!xdI5!xdE7!{6~!{6/4sc_l!t]E3!w>=add!#V68or!#QO~!#QO$6a!#Kq$!u75;ZifyClasses7rew_iff!sMB5mkrel!#?f8iff_sym!u}34Znat5Nat2Z7inj_iff!zC3Peano2l!zA6!sc-6inj_le!sH>9is!zd=!zF38!w>~!w>&_base!t5~!t5$5a_off!#Hgu9!#Ow&X>!#;X$_add_litI!{1;0!#9W~!#9W1sp!~\~!~\3s!$+?P9TASK_SIZE!#gT~3rdn!#d%~!#d%/;!#eB%_img!z&~eX8kimg_rdn!#47'!#]y$4List9nth_error!#4UA;!#4|%_rev!#=u8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#6[Dapp!xB~!xB16fds1_2!{BRfd_lookup!s^Q5m_fds!#3#~!#3#1fdK!$LuX1!wG~!wG2m1_rdr!vgQ@m_channel_reade!seR8m_halted!xeRm_vm_lazy!~\xhapeLaws>!#\U$_has_nil!$R#P5even!$N->3app!#dh~9junk_vals!tQ23Nat3add!#68~X@!tL+_!$Pf$!#6@6:!sA%_!v$y!t[,=!$PJ%_app_!#D^3!#Cv%t!#CtCtK!#cZ}8realizes!$9&<!$L&66config!$2nx!#=s&4mkst!#>|~3fx0!#gW~6t_em!#gW|1W!#[s@6bv_an!#5;Q4m_f!#:A{6U8Exit:ref!#5:$Z!#A~~X8know_nth!#oU~!#oU1G!#Xz~!#Xz+9!$=G$_ok!$&k9x!$&k3!s@,0!#mYz;U8StdioDefs;!#o5%mmon!#M+|:!yh%Base:file_clean!uV~!uV+>stdout_pending0!$/<83and!$H1w!w6A!#YG~!#YG$sr_getK!$j+C1K!#_S<!#94~c4getr!t/v!$g?&reg_val!#6\J>Riscv!sE+8store_ok!#5W~X<kwr_!t8+!wO76!#fa$!u<Z@word_to_le_bytes!#E0~9kread_rdn!$SK~!$SK+7!$5dA2!uc~e5!uc$!#S2A9and_morph!#TpBeq_iff!#:9~!#:9+4flat!{=~eX;!#fL$_lit0!#5?~3SX27ext!~F$!t6~3SX22ev!#CT@C!#xI%_!$eU,!#55|=!um&_zx_id!#gqE3C!#;&~!#;&%5atx_U!t8~!t81R!#5mJ2Fs2Fs!#Ji~4t_eq!|cx!#Vu&<exit_leaf_eq!#[E~!#[E/5m1_fsI!#R@~!#R@'!#32~!#9-$s_pc!#ln~!#ln2r!t;~!t;3kn!t;~!t;/6sc_ret".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Tactic Notation "run_block" constr(scr) constr(NX) := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveKN.run_block_gen_kn FUEL STOPS scr NX false.
Tactic Notation "run_block_keep" constr(scr) constr(NX) := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveKN.run_block_gen_kn FUEL STOPS scr NX true.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition LIM : Z := target_alloc_limit.
(* [comment removed for export] *)

Section Pilot.
  (* a worker port727 (): over the launch input (argv = [a0s; path] by Hav), the ruled VLAUNCH + LOK, and
     the launch's channel reader, as S0OpenFail. The start model is Run.init_config's (with_vdso over init_model);
     fs0 names its file system; after the openat the model is model0 with fd 3 inserted (model1g), so its ledger
     is init_model's: the image's segments PLUS the vDSO pair (State.init_reserved). *)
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
  Variable fdata : list byte.
  Hypothesis Hav : in_argv inp = [a0s; path].
  Hypothesis Hva : valid_argv [a0s; path].
  Hypothesis Hve : valid_envp envv.
  Hypothesis Hvl : valid_launch inp.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp0 brk mbase rdraw) inp.
  Hypothesis Hcr : in_channel_reader inp = true.
  Hypothesis Hvsp : valid_sp sp0.
  Hypothesis Htid : (0 < bv_unsigned tid < 2 ^ 22)%Z.
  Hypothesis ME : main_entry sp0 inp mbase rdraw tid regs0 mem0.
  Hypothesis Hbrk : valid_brk RSEGS brk.
  Hypothesis Hfile : fs_lookup (in_fs inp) path = Some fdata.
  Hypothesis Hpne : path <> [].
  Hypothesis Hpnd : path <> dot_path.
  Hypothesis Hplen : (length path <= 4095)%nat.

  Definition ENV (vals : list word) : env := Env (vals_ev vals) (blobs_ev (blobs0 a0s path)).

  (* [comment removed for export] *)
  Definition fds0 : list (word * FdEntry) :=
    [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
     (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))].
  (* [comment removed for export] *)
  Definition model0 : Model :=
    with_tid tid (with_vdso (vdso_run_init (ed_vdso rdraw))
                   (init_model (segments_reserved RSEGS) brk mbase sp0 LIM inp)).
  Definition fs0 : Fs := m_fs model0.
  (* a worker port727: the launch's reserved ledger (the image's segments, then the vDSO pair). *)
  (* [comment removed for export] *)
  Definition fds1g (fd3 : FdEntry) : list (word * FdEntry) := fd_insert fds0 (Z_to_bv 64 3) fd3.
  Definition model1g (fd3 : FdEntry) : Model := with_fds (fds1g fd3) model0.
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition above_sp0 (M : word -> option byte) : Prop :=
    forall a : word, (bv_unsigned sp0 <= bv_unsigned a)%Z -> M a = mem0 a.

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma m1_fs : forall fd3, m_fs (model1g fd3) = fs0.
  Proof. intros. reflexivity. Qed.
  Lemma m1_rdr : forall fd3, m_channel_reader (model1g fd3) = true.
  Proof. intros. exact Hcr. Qed.
  (* [comment removed for export] *)
  Lemma m0_fds : m_fds model0 = fds0.
  Proof. reflexivity. Qed.
  Lemma m0_fs : m_fs model0 = fs0.
  Proof. reflexivity. Qed.

  Lemma fds1_2 : forall fd3, fd_lookup (fds1g fd3) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)).
  Proof. intros. reflexivity. Qed.

  (* [comment removed for export] *)
  Lemma above_sp0_block : forall vals log M,
    vals_ev vals 0 = sp0 -> log_below_b 0 0x95000 log = true -> above_sp0 M ->
    above_sp0 (mem_denot (ENV vals) M log).
  Proof.
    intros vals log M P0 Hb HA a Ha. pose proof (proj1 Hvsp) as SPlo. unfold sp_window_lo in SPlo.
    rewrite (mem_denot_above (ENV vals) M log 0%nat 0x95000 a Hb); [apply HA; exact Ha | | |];
      cbn [ev ENV]; rewrite ?P0; lia.
  Qed.

  Lemma alloc_fd_fds0 : alloc_fd fds0 = Z_to_bv 64 3.
  Proof. exact (alloc_fd_init _ _ _). Qed.
  Lemma fd_lookup_fds0_3 : fd_lookup fds0 (Z_to_bv 64 3) = None.
  Proof. reflexivity. Qed.

  (* [comment removed for export] *)
  Ltac refresh_above vals P0 HA :=
    lazymatch type of HA with above_sp0 ?Mo =>
      lazymatch goal with EQ : ?Mn = mem_denot _ Mo ?log |- _ =>
        let HA' := fresh "HA" in
        pose proof (above_sp0_block vals log Mo P0 ltac:(vm_compute; reflexivity) HA) as HA';
        rewrite <- EQ in HA'; clear HA EQ; rename HA' into HA
      end
    end.
  (* [comment removed for export] *)
  Ltac name_state R M :=
    lazymatch goal with |- realizes _ (mkCfg (mkst ?Rn _ ?Mn _) _) _ => rename Rn into R; rename Mn into M end.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma msg_oom_img {RCa1 : RunCtx}  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) (fun _ => None) (Z_to_bv 64 0x10320) 19 = Some msg_oom.
  Proof. vm_compute. reflexivity. Qed.

  Lemma oom_seg4 : forall fd3 vals R M,
    length vals = 73%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV vals) srF0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV vals) M knE ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1c0dc) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) (model1g fd3)) (t_die msg_oom fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U8PilotOOM ()) [] "#2O`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2g0000S10g000hS11g001HS12g001kS13g002IS14Q!s%1g002nS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g003SQ!sw$4?S1>!sn$!sf&?O1S1@Q1<O2S1AQ1<g004dS1BQ12Q13Q!t&%CO1S1DO1pB1!u&$Eg005FS1Fg005`S1Gg006?S1HQ1<f2O2g006_S1IQ!s%~!s%~!s%Dg007>S1J!vb%KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1!s$7S1R!s?9!sC%S!s95T!s73UO1S1V!sO3!s$;S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O3Q1F!xk%7]S1]f3Q1JO2p,3sp0O3g009?S1^g00:mS1_f4O1g00<ZS1`g00>GS1aO1f3!sP$@8S1bg00Afg00B_g00DmQ1a!sX$FN!s0'Gn!s0$O4S1cQ1_f5O1f3g00INS1d!sA&g00K:S1eg00KUS1fg00L1g00LlS1gQ1;!tm&2S1hO2S1ig00MVS1jQ1fQ1hg00N1O2S1kQ!zf$NlS1lg00OJ!sC%OjS1mQ!|E%n!zq$PHS1oO3S1pO2S1qp,4HvspO3Q1iQ1eQ1kQ1pg00Pf!s7$!sF,O3Q1kg00QAS1rg00QaS1sg00SJS1tg00U3S1ug00V[S1vQ1oO1Q1m!~41>!s%@!}:$wO1S1x!x>/yO1S1zO1S1{O1S1|!x\-2S1}Q1QQ1v!t91>!t?4!s>5!s+%6O1S1~O1S20!t<$2!s'$2!tN-23O!yy324O1S25O3S26Q1rQ1sQ1tQ1uQ!un8!t:%{O1S27!sk/8O2S29Q1QQ!sq%:!sqH!st%zO1S2;O1S2<!th-2S2=!v,'oO1O3S2>!s{E4Q!sk/S2?O2S2@!sn2A!snG!s%>20O1S2BO1S2CO1S2DO1S2EO1S2FO1S2G!tK'H!tX/IO2S2J!v@,K!tSH!xJ'!s{'O1S2L!s1,MO2S2NQ1M!yL'>!s%~!s%~!s%%!#:~$2OO1S2PO1S2!#7-%S2!#6v'S2!#6d'S2!#6\/S2U!s5/!s=,!#6lK!s$3S2W!s51XO3S2Y!w~/g00XBS2ZQ1JO1g00YiS2[!y?-!u7+\!{8%]!~?7!s%8:O1S2^O1S2_O1S2`!so'a!t],bO1S2cO1S2dO3!yd0!t_&Q!tZ/14Q!vs%e!sd%fO1S2g!te%h!te-!wN'O1S2i!s~G!za$!w{%j!tk,k!t$%l!#5$;2;O!v{0mO1S2n!u?JjO1S2oO1S2pO1S2qO1S2r!t@%s!uB1~O1S2tO1S2uO1S2v!uHJ!#6R'!zR&wO1S2xO1S2yO1S2z!s<%{!tA%|!~4$v!u2J!sl$}O1S2~O1S30O1S31!so$32!u2-!tG%33!wIMwO1S34O1S3!sb&6O1S37!t%%8!z8C!uh+>Q2p!wa/!wm039O1S3:!vdM?O1S3;O1S3<O1S3=!sl%>!tc%?!vW$dO3S3@!vZG!so%AO1S3BO1S3CO1S3D!sr%E!sr$iO3S3F!vPJ!tk%GO1S3HO1S3I!tk%J!sw%KQ1Qg00ZGS3Lg00[nS3M!ss+!vh&!v+$NO1O3S3OO3S3P!u=H!tA$QO1S3RO1S3SO1S3T!tD%U!u=$ZQ1KO1S3VO3S3W!szD2t!we'X!sl%Y!x\1!x~&ZO1S3[O3S3\!sy;2!vl&]Q1QQ!sR%^!uIE!z8$_!t3%`!sg%a!z-4!|d+!s5/!z4'!v+%bO1S3c!z,/d!z>3eO3S3f!#<&A!t&1!s;,4Q2kO1S3gO1S3hO1S3iO1S3jO1S3k!t0'l!t=+2S3m!#<J+34!sF%nO3S3o!v3;3!#6Q$3p!uv,2aO1S3qO1S3rO3S3s!z]G2o!t^'tO1S3u!s|%v!vt:!s%/4Q2r!sb'w!v]1O1S3xO3S3y!tQHyO1S3z!v,,!#3I9!w1/!tT/2O1S3{O1S3|O1S3}!tZ3!s$&3S3~!t]>2{O1S40!tN'2XO3S41!u6H!t@/2!#:#9!v[43|O1O1S42O1S43O1S4!xf%45!st,S46O1S47O3S48!tY>3!sR$9!tM>!v]-4!#Hw%S4:O1S4!#;e,S4<O1S4=O3S4>!upG35O1S4?!us1!~+$4!#6f>37O1S4A!sW+rO3S4B!#6KI34O1S4C!u&,D!yI>!s^-!xI$!s$53S4E!~DB!z9/4Q2!wr$F!sm1S4G!yM/H!sx%g00\ZS4I!uD$[O1S4JQ3qO2S4K!sG+^CS4LQ4JQ1!#J5I>Q2!u>7!tY-M!srN1!y52>Q!#D$+!s$D3S4N!vZH!tE1!}X/S4OO1S4P!s8+2Q1MQ33O3S4Q!t&E4Q4O!ss/R!wL&ZQ1PO1S4SO3S4T!ypE4Q4CO1S4UO1S4VO1S4WO1S4X!yq'!so%Y!{zH!|R$Z!t`'[!#3W'ZQ1!ub$\O3S4]!|,?>O1S4^!tJ+!}F$_!tJHAO1S4`!vk/!{}'3!|@%3S4a!tI?DO1S4b!u&+dO3S4c!tIHHO1S4d!tI1!#4h$e!t??JO1S4f!tz2B!vZ%gO3S4h!tLA3cO1S4iO1S4j!~g8>!}t0!{S/2zO1S4k!yV,!s$23S4l!u1?`O1S4mO1S4nO2S4o!uh$!xL$p!#4zG8O1S4q!t;%S4r!u4/!#V?$4!#=X;2_!sT6t!sT;!{3%uO2S4v!xE,w!t'<f!t'6x!sT<q!sT6!#>6;30!sT6z!u/<V!sT6{!t&<C!sT'3OO3S4|!sO<S!y@;4!s%1>Q4i!wd%}!y69!#?7;2!tZ,[O3S50!y$<:!sO+LQ!#Io47O1S51O1S52O3O3S5!#M#;2p!{e>!#8431>Q!#=N,!uR754!t8&!#:^%!tc$nO2S55!s?'L!s?,!#9gI!s%[!#Yy0!s$WS56!tt~!tt&b!tD57!s738O1S59!sO3!s$3S5:O3S5;!w1%g00_lS5<!yR3>!t\=>!s54!s%$!#Rw$!tJC=O1S5>O2S5?Q1mQ!s6%@O2S5A!z=81o!{R/!#CP85!#9J&ZQ1I!s9$!y}%C!sx9n!sx&VO3S5D!sJ9mQ4C!#3#45E!z^1LO1S5FQ!xnl>Q!xC3!s$ES5GO3S5H!th1MO1S5IQ56Q!sE%J!x\+aUS5KQ5?Q5@Q1uQ5F!w%$S5L!uk$9O1O4S5M!st&!sP0I!wS&nO4S5N!}y,5F!wH$S5O!s:-I!s:&!#VL,5L!#3I+!#:;%3S5!#Bi05F!wf+!#=G%RO1S5R!sR%S!sR33N!sR0b!s{'T!s{4mQ4U!#>I1I!sT'U!sT61:O1S5V!sW/!#?i%3S5W!sW6!#8H+4gO3S5X!tQ7!#9k/mQ!#B-%3S5Y!sT62qO1S5Z!u&0=!sW'[!sW7^O1S5\!t00Z!sW']!sW7DO1S5^!sW0?!sW'_!u[7T!u7/n!sO%`!sO7!#MQ12w!s}'a!sT7>!#:H'rO3S5b!vZ7W!#9{1!sx+c!sx77!x[26!sT'd!sT71!sT'2iO3S5e!vJ7{!#;K7!}u12`!}Q/!s$&3S5f!sw7r!sw26O1S5g!sW%h!sW7k!vr2pO1S5i!sW%j!sW7g!t02!xJ+k!sT7\!vQ2GO1S5l!sW%m!sW7_O1S5!}d02O!t0'o!x17!#E_55p!sO7m!sO'52O3S5q!sJ6!w=,xO1O1S5rO1S5s!t06t!u27E!v92~!u/'u!y67!xj<>!#A=0!#;R'!$&D=O3S5v!uG93X!sG$!wK/;!sY'w!sY:T!sY,3nO3S5x!vo7!#Lu12x!s}'y!sT7b!sT2j!sT'z!sT7^!u%2<!sT'{!sT7[!wh6|!sO7X!s}25!s}'}!sT7!#3v'5IO3S5~!sJ7A!uM2!#u1$3S6!#Gi0!#:Z%Q!#TK&6!#`9&!#A\$1!#|[G!zH$!s$52Q!#>hC3u!s`81O2S62!tX%g00c>S63Q2cQ2?O!s<&Q63!t+3!$$p-Q28!sP<>Q!$'N-Q2I!sP>!#~R-Q2M!sP9>Q!#}z+!ui4!|@1!}A$1S6!#c&$6!#c&'S66!s,%7!t13>Q!sA%!t#<3!#wl%S68!tz,!sl+!xT%!x58>Q!sX/S69!yF+69O1!#s91!sh7!#kA+S6:O2S6;Q1!#N8$NO1S6<!si+!vL2!s/+3!#V31!v[?3iO1S6!#HE%S6>O!ub5!x,5!sM/!t'7!sK%=O1S6?!s~%@!s~I@!s~A>Q6!#O|1S6A!wZ:!s?%!#XA$!{B<!t/23h!s~,B!t51C!t^66BO1S6D!sO-!uQ>!sM-!sB31!x,1!z>&{!tK,E!tZ/!t7@!t@/!{z&F!s,%!$/`'Q4<!vQ:!s?%!vQC>Q4:O1S6!}y/!uc3H!ty=!#^%1!s%$43O1S6IO1S6!#N7$1S6K!t%7!t+%JO1S6!~y+O1S6M!xs;!s?$QQ5F!uH<>Q!sq/!vl7>Q!ti%N!uK-!wH@>Q6!}`$O!s~;>Q!sB/S6P!u5;!s?$!#FP$!x_B!#qU$!t?;4Q!#qn-!u2/46Q!#he$!#3X6!#io+Q!#mX$!tQ>>Q4FO1S6QO1S6!#@I,Q4!wc,4LQ6<!sc$5!tp%2UO1S6SO3S6T!t+-oQ3qO2g00dgS6UQ1sO1O3!s$OS6V!sKE!s$~!s$&S6W!sKE!s$]Q11!v:$g00eGS6XQ1cg00fjS6Yg00hWS6Zg00jES6[!xE0!#3j+!#{_1S6\Q1`Q1aO1Q!$Eb%Q1\g00l2S6]!sj1!}x11>Q3t!ss1!sy'^Q1rg00m^S6_Q2ZQ1TO1Q1rQ6_Q3:!s/'!#b;24u!#B4$`!sG&1!#MF:!{C%r!tI9a!sd,6CO1S6b!su7!u=$!$:C0!s^-^!s4+2ZQ1U!u2,3!s='v!s/'n!t{@!#801:!u%7O1S6cO1S6d!t'45!s/'X!t4-o!ty/!s42!tP%>Q!$$I+!u#<2i!s/'d!t'J!s4W2ZQ1W!s40X!s40Y!s40ZO1Q6UQ6_!~ZS!s$5!z?%oES6eg010nS6fQ!$JC$25!#6W$6eQ6fQ!$HH+!s:-!$Gd0!s?-@!s?;J!sl6NQ1MQ2X!s:0]Q!#oS%!s:-hQ!#V?%!s:-l!s:$n!s:0s!s:$v!s:0|!s:5!$;Q$!$;D&!s:&8!s:$:!s:0?!tZ5!$8Y+!s:-KQ!#n~%!s:-UQ!#d8%!s:-YQ!#eF%!s:-]!s:6a!s:$e!s:0mQ1MQ3!uf0!$2f$!#;M&!s:&v!s:$xO3!y>$e!y>SQ!#9f$!$0D'!$/t'!$-J'!$,<'!$+]'!$+5'!$&t'!$&'&Q!$%k&Q!$#['!#~`'!#}y'!#}9'!#|O'!#|#'!#{>'!#zn'!#z7'!#yZ'!#x>'!#wh'!#w%'!#v\-!$GE+o!#K60!$Ew+!s?3l!xm/!s:&!yy$4g!s:0|Q!#Wf2>!#9G/!#5D-2BO1S6g!#5=8!tN1!ze%!t:1!ze%47!s:+!#x`-!zn%!#7l4!s25!#|/>!sv&!$@w'!$?]'!$>j'!$=x'!$=U-!$='54!uy->Q!#w58!u='!#YR&!#y|'!#yW'!#y2'!#xj'!#wh'!#wH'!#v`'!#uW'!#uG'!#qE&Q!#om'!#oR'!#o,'!#nj'!#nE'!#ld'!#lN&Q!#l$+!{0'!#k\'!#kQ'!#k9'!#jn'!#jN'!#j%'!#iY'!#i>'!#hq'!#hI'!#gy'!#gQ'!#g1'!#fd'!#fI'!#e|'!#eW'!#e<'!#dL'!#c|'!#cT'!#c/'!#b_'!#b7'!#ao'!#aT'!#`w'!#`R'!#_N'!#^|'!#^\'!#^7'!#]j'!#]E'!#\}'!#\X'!#\='!#[p'!#[Z'6!#H$,2cQ67O2Q!#F?~!#F?L!s$eQ1\O5S6hQ6Ug012WS6iO1g014B!s8%5lS6j!#>%+!s-$j!#D&$kf0!s5$i!s=,Q1_f9O1f7g016LQ1cO1S6lf8g0180S6mf:!t'$9ag01;?S6ng01<_S6oO2S6pg01>LS6qg01>fS6rQ6rg01?FS6sQ11!t7$O2S6tg01A2S6uO2S6vg01B\S6wQ6tQ6uQ6wQ!sT,Q!uN$!s_%4Q6kO4S6xO2Q1FQ!s_$C<S6yQ1cQ6Yg01DeS6zQ6ZQ6[Q6]Q!#H:,!#:^%!#HB,O5!t#+7Q6xO3dQ6qQ!u%$!#Il&!u%/{!s3$j!s3%|!ts$!s9+Q6w!sY3!vw,O4!w8+4S6}O2S6~!u5$|g01EES70g01FkS71Q6hO1S72!ts+!wp+Q6}O3df4f3g01HQS73Q6ig01I2S74Q1cf7!w}&O3O2S75Q75Q6qQ1BQ1<O1S76g01JaS77!s6&8O2S79!sI$1!uf$<!$q[$7:O1S7;Q6UQ!s1%!s;$=Q1AQ1EQ1^Q1_f;!xn$KCS7>!u#$f1O3Q1bQ!$k1$<O1f1f3O4Q1FQ1Ef2g01LjS7?Q1_f=O1f;Q72O3O3g01NZQ1af>g01PRg01R7p,3a0sp,4pathO2O1S7@g01SbS7A!$lJ%1UNS7B!s3$f4f3Q6mf?!s>$W:S7C!vU+1DO1S7DQ!z]$XgS7Eg01ZJQ3ZO1S7FQ!zm$7Gf2f1g01[lQ1Bg01\JS7H!st$^=S7IQ1aQ!$s|$>O2S7JQ!tT&Q!tO&O4Q!sK&\!sA5g01_oS7KQ7HQ!tg&O2g01`QQ1GQ1BQ7HO1Q1G!si%f0!sh5i201npB0120Q7JQ1\f;O6g01`!$oD%6Q1l!~@%b^S7L!z:%7L!u6$cJQ1lf1O2S7Mg01chS7NQ1l!sB$dFS7Og01djS7P!s;'eUS7Qg01f4S7RQ7Rg01fTS7Sg01g4S7TQ1lg01g_Q1lQ15O2S7Ug01hBS7VQ7U!ue$hiS7WO7g01iIQ!t$&Q7SO2S7Xg01ikf0f2!|r$jQ6z!}z&jg01j]f0f2O2Q6zO3dg01kI!t5$of1O3O4S7Yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!v[$4!sr$ff0f0O2pB1124f0Q1gQ1;g01khS7ZQ1;Q24O2S7[O2S7\O1S7]i257__arith!s|$5Q1f!s]+lNS7^g01n5S7_Q1]f>O1Q7@O2S7`Q25O2O2S7aQ7aO2e!s^+Q7^Q7`g01o[!y%+1!sQ%b!sH121H!sH3c!sp$l!}Q$!xZ-Q7MQ!xI&Q7O!w=,QQ!x5$Q7SQ!x'&235S7dQ1lQ7UQ7UO3g023XS7eg024?S7f!w:%O2S7gO4Q7WO7Q7XQ7Y!w;%!w/%!v~%!vv-F!t&%4bS7h!w%%Q1oO3!w-%Q7]!vY'F!tG$hQ!v3&!sK$e!s=-cQ7bO2g025?S7i!},$DQ7DO2S7jO1S7kO3eg025_S7lQ1lQ2u!tM+f0Q2uO3i261z!th$6Q6q!sJ%O2S7m!vy'!xU%u!vm%ng026=S7oQ2ug027kS7pQ3ZQ5VO2S7qg028SS7rQ1oQ3ZO2S7s!x5$o!sG$Q!s?$g028oS7t!s],u!yw$000!%$Y%7v!s[&!si%wg029LS7xg029hS7y!s`%f1O3pB0000i272Ha!u:$7S7zQ7wQ7x!si&!t'0!sF${!xz3g02:LS7|!xq&!~O'2:jS7}!y19!yH>Q7gQ7VQ!y-%!vi%~!y-+!s^@~g02;NS80g02<5S81!s<$!sn$!v#$82Q1;O3S83!sv&!z$=Q!$|_%o!tP$Q7rQ2u!v%$O2S84f0!yu%i286__sat!s6%8i29!s6%!sr%9Q84eO2S85O6!z1&!||-Q2v!su%6!y]$e!sH5g02<X!}F287Q!ze+6nO2S88O1S89O3eQ!y`%1mQ2eO1S8:O2Q!yU+!s4%!yn$!yP%8:O2S8;!yP1!xh&!y8%8:!y8,!y2%!y/0!sb0127!#3$4!y#1!#3,B>DS8<!xn'~O3Q7VQ!x1%82Q13!uK$O3!#3$AQ1fg02>gS8=!x'+8;O2!wx'!wn%!wd&1fQ8=Q7kQ89!sM&eg02?DS8>Q1fQ7aQ7h!wx06`O2S8?O2S8@Q5!yi$AO2!sn$@!#3e$7lQ1<g02?^S8BQ7`Q4vO2S8CQ1<!#750_Q1]f?!#7c&8D!#7c%!t@+f0O2S8E!t4&FO2i2:1b!wM$:!t4%!%+W$!t#&7\!tz-ZQ1;Q8=Q8EQ4!zq$O2!sn&GO2!si-lQ8=Q1h!sK$S8H!z<$!sq&f0!sX&I!sX&6!sX&!#:u+Q7hQ8H!sM&J!sM'g02AES8K!{4$G!#>~$O3!#6o&iQ7JO1S8LQ1mQ6gO1S8MO3S8Ng02AlS8OQ1G!#6^&GO1!{Q$F!yI%1GQ1Gg02BQ!ss+f1!sI$f0!#T2$FQ1Gf1f0O3g02Bn!s1$2O3i2;1y!tk$;i2<1x!s1$<S8PQ7JQ8L!#7Z%8LO2Q1\Q8M!s7'MO2S8QO<f;O4S8RQ8NQ8Kg02CQS8S!}8%!#D`'S8T!%6+R!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%a\!%-s+S8UO1S8VO1S8!%AV'S8XO1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1!s$7S8_O1S8`O1S8aO1S8bO1S8c!sA%d!sZ9!sd/e!sIC!s$,S8f!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$hS8g!%b0$7iQ8TO1S8hQ1mQ2SO1S8iO2S8jQ!%^e'8SQ7i!%cy$CkS8kQ8TQ8h!%]W&hO2Q8gQ8i!s7'iO2O<p,5HplenO4S8lQ8jg02DMS8m!t<&n!%f\&hO2S8oQ8m!%z%%AO2S8pO1S8q!%m0&iQ8pO1O2S8r!%hJ+3AO1S8sO2S8t!%hM,s!%hM2!sH$!%nw28v!%hP0s!%hP2S8w!%hS0!%n\28xQ!%t[?g02E2S8y!%nUUfQ1lQ56O2Q!%yr%Q7WO7S8zQ77Q7R!%iXA!%o7&4O2S8{!si$d!w\$!%ij$U!sF&4uO2O3S8|!t>'Z!s6%}!%nq&8!%usEfQ56!%gg$~Q1fQ24Q7hQ8=f1!t,$!%f1$90!vX04f0Q1hf>O2S91!%oD&=!%o4$4!s6$=i2>!s6%!%jd$>i2?5cstr!%jy$?i2@4cstr!s4$@i2A6!y~$!sD%Ai2B3HL!s3%BQ7\Q7o!tf$qQ7vQ7zQ!%s\4!%mV4!%sR[8{!%sGG8{Q80Q!%r|P4!%r|%4!%r|&9!%n&892eO2S93O6!%kl0H!s[%4Q7oQ8HQ!%h6%lQ8jQ8nQ8oQ8qQ8r!vF08tQ8vQ8wQ!{RCQ!{MXU!%v|+5:O2S95!{P'96!{P+!t$:!{r/!wt]|!wtI|!wt2O8!|'If0!uO&7!|8&1O2S98!xC,8=f2!%o{$99!xM%99!xM&!#4\-!|F/?f@O3!xe-=!|1'C!|A%6!s6$Ci2D!s6%7!s6$D!s+$?!s+$@!s+$A!s+$BO2S9:O6Q1]f>Q1JO2S9;f!s7$!%tE1!%rI&!%y+0EVS9<Q4v!%y&$g02G=S9=!s7+!~a+>!&+T%!sy/8C!sE+?O2eQ8?g02HcS9@Q7`!&Y~'4uO3S9AO6O3g02JOS9B!so$c!%v11g02Ji!%za19C!t-&D!#;0$9CQ7bO2!t;$>Q!%w;$!%vt/dO2S9EO2S9FQ86O2S9GQ!%vw,9F!%vw&Q!%vg'!si/8D!si$O2!s90!%|l$O2Q8F!%uk/!%vV0!sn,!w0$6cO2S9HO2S9IQ7nO2S9JQ!%vT4!%vI&9JQ!%v?36c!sC&8=f0!sj&KQ!%v?+Q!&,>/!tP$6cf0O2S9L!sM/!#30:!~|d!#:nJ!#:W%f!uK%O2S9MQ7~O3S9N!}|$!#:PN!#:F$!ua$!&'y$9OQ!#:?2Q!#:6&!|o/!|O;Q7nQ85O6Q9IQ7oQ6c!#9`~!#9`,9M!#4jG9M!#9`S6c!#49$6c!#9`'P!#9`8PeO2S9QO6Q94Q9:O6Q!#3C+9GQ!~T+9GQ!~A'Q!~%%Q!}|%!#3V3LV!}y/S9RO2S9SQ87O2S9TQ!~#-9S!~#%!{R29K!&2f%!{H79L!sC0!wnO!w&@!zE%!&+`EQ9O!tP$!vm8!y_-!vr$!vW%7u!vc'T!s2&!&%U2g02NBS9U!uO+!uC`!#D`$!#<y'!uC?24Q5:!uC,!s9&9U!ts$\Q!#?i$fQ7a!s:&!#7]$!sF&!w}4!u7-!w}5!uTk!wq%!uTH9O!uT49O!u4'!wq8!u\+9T!s2&!&K$%1!&H<$9VO1S9WQ7KQ9V!&=Q$9X!&Cl$9Wg02O:S9YQ1cf3!#8S%7bO2Q7jO4Q9XO3!vS$9WQ!sJ$Q1<Q77!s~$!#K|$Q9HQ1RO4Q9W!sw%f0!t7&6nO2S9ZO3i2E1o!vd$Eg02PZ!&Gt$!tA'!sf&g02RO!&Kq%>O1f3!&H=&Q8d!'0u$!w|$Rf1!uT'sO1g02T5S9[Q1s!sU-O3O2!wua!#L8%c!#Lx$!#5I,!zS>c!#8r%\!x$+9\eg02TSS9]Q!#8K'7iQ1RO1S9^O2S9_Q2?O2S9`!xU&!s4%aQ8O!zB$!zE$1lf!#P&$!&5w$l!&8[$U>Q1f!&1x%!&Gu$;!sK%S9bQ9_Q9Og02U\S9c!sp'!s%-8=!s|0!s18!sJ$Q1l!#Sb$g02VB!tK+VeQ8=!tK&4O2i2F1m!s]$F!s+$0S9dQ6c!s%$qQ!#<+%Q9^!&CX$WIS9e!&4u&!s%$7i!v5$!t`9G!sj&!&4u%2!u\'fQ1RQ2uQ7mO<OBQ2?!y9$!&E5$?O2O<!}hg!xw&?O2!xqC9a!xf'O4Q9`eO=!&@a$!|G'f3Q9EQ88O4Q9Z!&@[%!sB/R!sB-g02Wnf?O1Q1F!{Q$0!{Q$Y^S9gg02ZVS9h!&Sf%O1!}j%g02[J!#:b0iO2Q7KQ10g02]7S9jQ9iO1O2!t/%]o!t/'6jg02__S9k!sz,6z!~V$9Q1FQ76g02`^S9l!tB-8!sF$=!sF$;g02aUS9m!sF-<!t4%bMQ!&U&%Q7E!s1%Q6Ug02d9O1!u|$!&Wf&7_Q1]g02doS9nQ1<f@g02eLS9of1O1O3O!&>G%9pQ1!&u~'\O1S9q!s7&!&|?'!&|#'!&{J'!&{B'2ZQ8UO1S9r!s7-VO1S9s!s7-WO1S9t!s}'3!s@'v!s/4ZQ8XO1S9u!s7-YO1S9!sH/ZO1S9w!s7-[O1S9x!s7-!u=$y!s7-]O1S9z!s7-^O1S9{!tN4!&zb~!&zb78_!s40`!s40a!s40b!&zbDS9|!sA;!s$3S9}!&]e,!yC$Q!y>%AQ9of2!y90~f!&h+&!+D3'!+E/'!+A''!+CQ'!+Bj'!+<F'!+2h'!&p+O!+,%'!+'`'!+','!+%c'!&vo~!&vot!'18lS:0O4!ww&BQ9of3!&Eh$=Q7l!&F4$g2S:1!#e`%CO2S:2!s3%Q9of4O1O2S:3O2Q1G!&FE%0Q8cO!#Mw$0!sk%Q1S!sE+Q!sr+DO2S:4f0O2!sW6\!sW/f0Q1S!sM16qQ1GQ8cO2Q:2f@O6Q:3g02gI!ta$6!tp'!uM$C!tx'3O2g02i7!s;2!&R?$G!te&!t^'!#U,%1]fDQ1JO2!s3$F!sH$!+SM&!tZ$:f@!{Y,DQ9of5!v`%J!t<%V!s;+Q1J!uU/g02kAS:5Q1J!&_M$!uO$9]Q!s9$Q1\!#i,'8MO2S:6!#kC+:5Q7iQ7rg02kY!sS$o!#<O%1oO2S:7!&J,%8Q!#<[b7gQ80!#<[%8M!#<[D:6!#<[,:4fAO6O4!w$&!vk$1Q!+W/-Q:0Q!&lt&6X!&nR$!&nJ%39Q9}Q:0Q8cQ!'7L5!s272~O1S:8O!#oD8:9Q!#5Z$!#:6'!&}@5>Q!+9L2!sR&!'7r32[!'b4$::O1O3S:;!sO&!#:y4!#:q'!#:i'!#:a+[!s/<!#:Y'!#:Q'!#:I'!#:A'!#:9'!#:1'!#:%'3V!s/'OQ!#7sM:!yF$6eO1!wA%O5S:=Q!&uF'!&uS93O1f6Q6lf7Q6mfGO1Q7GQ6qQ6vQ!&tQ9!s{,!&tQ&:>!&tQ&Q!&tL&Q!&tG-!x~%!tk2!sk+7Q:>O3dQ!&s-&Q70Q71Q:=O1S:?Q:0Q!&rw25f4Q73Q6iQ!&rm$6!u?&O3O2S:@Q:@Q79Q!&r#15O1Q7>!s}$!&qz06!&qz2Q!&qu$7O1f:Q:?O3O3g02l;Q1cg02mbS:Ag02nWS:Bg0308S:Cf4!#OL%:9O2f3Q6lO5Q6mfL!&om$31XS:Dg033;Q!'EC&7DO2S:EQ7Eg034U!#ad+3ZO2S:F!s4&1mQ2R!#E8$S:Gg035:!t#'1S:H!&Z\$!s>$mQ1a!&s'&LO1Q:FQ7Dg037W!u_&8!+`f$39=S:I!#O>%eQ6T!#Od/Q!#O_$!sG,O3O2O8g03:i!sn/Q6TO4g03<YS:J!&vP$g03=3S:K!s4%Q:K!#KP%!s80!s/$1jg03=MS:LQ1af:f9!u-$:Ff2f1f0O9Q1j!#GK$Q!#GF$RO!#GF&!s@';Q!#G@$!s@&<!#\t%!sC$9VQ7DQ7DO3S:M!tL5g03??S:NQ1af;!'0A6!#3U&2!+9k'S:!'M4-:P!tt$5i2G3rp!#P6$GO2i2H3w!s5&!w^%!ux0!v%:!v;:@mS:QQ1af?f5f4f3!v8%Q7D!v;+!#L1%Q9gQ!#L#$XO!#L#'!y{'O2S:R!#Kx&Q9jQ:!ya$S:S!&]P$6jQ!#Kg$!sb%6z!x[$2i2I3ca!&w3$!#hW&!uW$J5bufs!&n5$JO2i2K4bufp!s6$KO2i2L2w!s4%LO2i2M2w!&ar$M!#jS$!t&%N3rp!sz%NO2i2O3w!s5&OO2i2P3tid!s5$PO2i2Q2t!sw%QO2i2R2s!s4%R!#YK&hQ1hQ5\O2S:TO2S:UQ!zL'!z>AQ!z9%9f8Q:U!z:@Q!z:<Q!z:3!z+7Q!z#%:Q!yL'!vl'!y>fQ!y9%>!y9LW!u$$!y%$!xq4W!xq0!xj3!xa'!xY'!xS'!xM3!xF'!x?'!x8'!x2%!#ov&CO2S:V!wq$!whC8f7Q:UQ:V!wi>P!wi<P!wiN9!wi~=!wiLV!wi>V!wi~!#l&%1]f9Q1NO2O2S:W!|[1!w_17f6!w_+!sc,;!sc$S:XO2S:Y!wu9O!wu<O!wuN8!wu~<!wuLU!wu>U!wuvQ7[!w[,!wR+6f5!wR6:!x7+ZQ7[!wP7N!wP<N!wPN7!wP~;!wPLT!wP>T!wPn!#<P&oO2S:[g03BbS:\!wO&5f4!wO,:W!wt$[!w>5M!w>+S:]!wA3M!wA+S:^!wDE6!wD:S:_O2S:`O2S:a!wMc:!wMLS!wM>S!wM`S:bO2S:cO2S:dO2g03C=!w:<!#UY%7^!'>$%g03DoS:eQ:<g03FVS:fQ1@Q3Zg03G9S:gO3S:h!zp$1!#V''Q:U!#V$&S:i!sy&8B!sy&Q!+;a,::O2S:jO2S:kQ!sQ'!$+A,F!t[$!&{h,::!|+%!t/+Q6q!wA$UO2!#7'%JO2f7!#T-'!$1&4!tT&9<Q:j!$/J$Q9=!s2,:U!''d&<Q:k!s5&!s],:;O2Q9@!s5'!u?-3O6g03GUS:lf5Q:h!w1$I6S:m!sb+<!s?$f3O5O6!w03Q!w'$Q!v~%5gQ!vy%n!vy4V!up3V!#PS$!sr06bO2!sQ$eQ!t\%nO2Q!tW3n!tWGl!tW&o!tW4F!tW3F!tW63[O2!sQ$!tW'o!tW6o!tW-lQ:T!|x$fQ1mQ59O1S:p!'$q%^O2S:q!{@&6Q!'$E'!#]\$9O2S:r!#]_$1!'$O&:rO1S:sQ1mQ:8O1S:tO3S:uQ!'$J>8PQ:rQ:s!#\N%:sO2Q8cQ:t!s7'tO2S:vO<f8O4S:wQ:u!$280!$HS&<O2S:xO1S:yQ!$HS':x!#Ji$z!$2Z~!$2Z0!#]b$:pO2S:!$FJ,!'==+!$>}$\!#S3$!$FJ'!w5$}O3S:~!$2{S!wz$Q7hf1!#K+$;!x,%O!$FC5LO!sj%!$30H!}}%:UO2S;1Q7oQ:TQ!wI5:yQ:z!$Bep!$B,~!$B,,:!$B,H:!$B,X97Q!$Aq-7hf2!wf&2!#eQ$;2!$AqAMfN!$Aq6!s+$C!s+$!$A]>;3!~E297!~'&!x2;!w~o!vpC!$/<-!vlJ1fQ;!$Ew$!vI5K!{?P;1Q!v<4!#{W%3JXS;4Q1cf5!#^m&qO2Q8fO4Q6z!#7,%6g03KX!#\Y%9O1f4!#\{'1V!#:F'5>Q5@Q4nQ8f!'M<$!#]U81V!$-6j5>O2S;5!$$N+4nO2S;6!$-DE5>!sS$!$-A+!$-8&4nQ7iQ8fO1S;7O2S;8Q8=!uQ%O2S;9O2S;:!sR,5^O2S;;Q!s?%<!$-N=9bQ;8Q;;Q!$-#^9dQ4nQ4n!#8|%4nO2Q;7Q5^Q!$,@M9fQ8fQ5^!sk&5^O2O<OBQ;9Q;!'YH$l!uF$!#oSb!$DE$;6Q:}!'Bb%!s7%5!x,'@O2!'BeD;<!#oi,;:eO>!#F>%!zt%4!#D',4o!zx/g03MBS;=Q1<!#N8%!#s}+!se+6!'@r0!#AI$!{c1:!#tP&f8!#D$$!sc+5!#D0,h!z;&>!sf/!#?,2;O2S;?!#?,1;?O1S;@Q:tO3S;A!#>}B;?Q;@!wl'@!#>}':vO<f:O4S;BQ;A!#>r27JO1S;C!#7A%8LO2S;D!#5VM!$IuFUQ;6O3Q7eQ!#=j'!$T2E!u|$8=f0!{3%!#=o$0Q5\O2!zX%3!#5M,O!$InN!t%%;>Q7hQ:T!}`&EO3Q;=!s?&!#5\&!x=&8!x=%!#zQ$!#5V0f1Q;Ef0O6i2S1H!t/$Si2T3Hs!'ZN$T!s+%!#6g16CQ!#ED'3!wH$F!#z9'6!#5Wf;F!$ba%!$N9$CO2S;G!#5TE;F!sS$!#5T'!#A/%VO2S;HQ7oQ6C!$M<~!$M<,!t}-!sS?;G!$M<TC!$M<%C!$M<&;If!$IM6;IeO2S;J!w}4f0Q:p!wui;GQ7VQ:{!wbF6C!tD$!wb+;HQ!tj$!#@S{!x'X!$B>$!#o8';KQ!$j$-!scB!$b6,6S!$%;'S;LO7!#Fdb80!tTN!$&i'1mQ58O1S;!$&q+!$j~I!z+%!u~%!'aq$ff0!uL$S;NO2Q1j!$,K$f1!zL$f1Q!t2$!#CX3!#aV&@!#aV%f7!#CgO!zw0!$Af,!#:@&7hf0Q;F!#Sn$MO4!$K@$g03M^S;OQ1M!#D&&Z!#_=$!#C~,NfS;P!#D%-f6!$;5'6:Q1Mg03PLg03R3S;QQ1JQ1MQ6<O4S;R!#D5'6_O1Q7KQ6_Q;RO2S;S!#T~%!sA%g03RSS;T!#~w%!t+/O5Q;SO3dQ9]Q8SQ1!+pE$Q1M!$Vg$!#}P&5gO2S;U!$ug4Q8k!s[,!sS&!$1R%!z|,VQ1MQ5g!#AG&!sr$W!#A5b!{z&f!sy,X!#@zCU!#@z+S;Y!uj'MQ1Q!ue%5g!+nl$;Z!u`:!u=$;WQ1QQ5!u_'!sX%[!uFdX!uF-!sy$\!uFDZ!uF/]Q9]!#7F+!'_=$6:O2S;^O2S;_!|;&;^Q7uO2S;`!#P[,i!+s0$;aO2S;b!#HN%;^Q!s7%!$^G$S;dO2S;eO2S;f!}2%!s{%!sp/!wP%g!sh,!s7%h!sh&iO2S;jO2S;kO2S;lg03T5S;mQ;_Q;f!s+$kg03T^S;n!s4$_Q6qp-0Q;_O2O3Q;mQ;`Q;e!s+$jQ;n!s/$`!sK'`!sK+bQ;dQ;gQ;i!#JR@1oQ1oQ:7Q;aQ5g!#I]Q!x}'O<S;oO<S;p!#KgAcQ;h!#Kgb;^Q;!#Jz&;^O2!u0&;oOBQ7uQ7u!sB&!w7%qO<O6O6O6!$xO~!$xO-!'g?'!#9v$:O2O3S;r!{1+!t$V;r!#@+/!#AE^!#3%&S;s!#MsGrQ;X!#Ms%!#ZN,!#AW>;l!#A<6O4!}P1!#iG46;!#iG+!s2%S;t!#;$';t!x>$!||$!}U+t!}U$!#B]%O2O2eg03UDS;u!#gr';Q;aO3eO=!#:U/!#O;-6;!#:R/Q!#:M%!ti+;R!#:Q&Q!#OR$!sa%:!sa+<!t%06f0!st$S;v!sw6;!sw0!#Oe&!$%Y&:O2S;wg03VoS;x!t4+:O2!$Wi15Q;w!u&;:!u&1!$ai$!sM-g03XXS;yQ!#<;&g03Z@!tk'1N!$\8$O2S;z!$b%4!#=b-!#?:'<!#~>$;{!wM'S;|!uS&E!#kg%:X!vF,!sp-f0!sU%}Q!sX+:!sXAQ!t4%Q;}!#l0-!sJ2:X!tV%!#?[&YO2S;~g03[c!s6$X!vo$!uy-Q:XO4g03\U!s3%Q!#RC4;CQ!#R00p-0Q!#G6mg03^=!s?7f3O6Q!#F90!#EMD!#J$'!#E;Bi2U4__!$9x%U!uJ&1jf1Q;N!#E$&!#Kk$!#D~+!s+$Uf0!#AV-!x{+B!$#g&<0O2Q<0f9!#eI;!#e=63!{P+;z!xf1~!{7%e!|v'!{i'!#S<$V3Htc!sj$V!s+%!#LF'!#E3;!+X+1!,Sk/<1Q!,[2%oO1!#E<6!+KF&2S<!uc$3!#ED,Q!#E?2!st$O5Q<2O3dQ;YQ!#@97<!st$4O2S<5!#5L%<!%1b$S<6!#5O/<4!#?~$<7!sE&8O2S<9O2S<:!#5z$!sh%!s]&g!s],5gO2S<;!s]&<O2S<=O2S<>O2S<?Q;mQ<5Q<:!s+$>Q;n!s/$5!#?D%<5!#?D&<6Q<9!s+$=!sK$6Q<6!sK'6!#?i,<8Q;gQ<<Q!#>WB<7Q<!#c@c<4Q<4!#>;%<4!#>W6!#>L~!#>LF<!$Hb$<@!#=`^<@!#>LG!#=wH<@!#=wS<?!#=wX!+m%,!{Q%A!#>/+!s2%S<B!#>/'<B!#>/4<B!#>/3Q!#>&+<A!#>&C<A!#>&@!~4-C!#4s$D!#>55!sl%!#:;&!#=~;!ss-EO!#>-,S<F!#>1'!v#%GQ!#>++!y9$!#>+2<G!#>+>!t7-!%=:$<I!#>76Q:[!sD%J!#=n-<J!#=A&S<K!#<:%<JO2S<L!#6h'!tM&!#6h$W3Hrd!xb$W!s+%!#6`K1>!$MJ3!s%$!,mD$O1S<MO1S<!+tP'S<!$MX-<PQ!,3=>!$NB&<M!sZ/!-6{,S<RO1S<S!#7t6<SO2S<T!#V2/!#7l4PQ1QO5Q<T!#V,5Q!#V,1!wT$!#V,I;V!#SU%!#SJeKQ7VQ!#S?D<!#U_-<V!uD'Q!#U_+!u:'W!u::!u#&!u0m\!u0JW!u0/X!#<66PO2S<YO2S<Z!#3S&Y!#;8%[Q!#UI/QO1S<\O2S<!#wE&<YQ!s7%!#U{%<_O2S<`O2S<a!#<I%!s{$!sp/!vG%!#4S'Y!s7&!#V3%<dO2S<eO2S<fO2S<gQ;mQ<ZQ<a!s+$fQ;n!s/$Z!#</&Z!#<T'[Q<`!s+$e!sK$[Q<[!sK'[!sK+]Q<_Q<bQ<d!#U?I<\Q51!#U?R!xT+S<hO<S<!#VTA<^Q<c!#=fcYQ<Y!#=f&YO2!u0&<h!#=f~!#=fPP!#=f$j!#=f_j!#U4k!|L'S<k!#>;GjQ;\!#>;Qg!#>;d!}V$l!#>;,!s2$S<m!#>;+m!#>;'!}P,m!}P$!#>;:lQ<\!#>;AlO2Q1Q!#<5/Q!tt-<SO!#U?:!sa%!#U?5QO4S<n!sw6;!sw0!#>7$!#>4+!ux$o!#>4-P!#>46o!t};:!t}1!#>%2!$Y&&<!#U]%S<p!#>1/p!#TL'!#>-%pO2!#>'+!tD%f0O6!#=|U>Q!#=K0q!#=K64Q!#=/0rO1S<s!#=/7sO2S<t!#=/Aq!#=/%tO3dQ<VQ!#8e8qO2S<uO2S<v!y}'!+LW$S<w!z$1u!#8R%x!sE&yO2S<zO2S<{!zS&!sh$!s]&!#8G'u!#8G%|!s]&}O2S<~O2S=0O2S=1Q;mQ<vQ<{Q<vQ=0Q;n!s5$v!#7z&v!#7z'wQ<z!s+$~!sK$wQ<w!sK'w!#8G-yQ<bQ<}Q!#75CxQ<|!#75cuQ<!#e2&<u!#75~!#75[qO2O3S=2!#6I^=2!#75G!#6`H=2!#6`S=1!#6`dqO2S=3!#6`+!s2%S=4!#6`'=4!#6`4=4!#6`>=3!#6`C=3!#6`As!#6`;!sa%!#6`&!#6Q<s!#6Q:!ui$5!#6Q-q!#6Q5=5!#6Q?s!#6QDrO2S=6O2O2S=7!#6T-=7!#6T1=7!#6T,!tG&!#6TL<rQ!+~[8!#LZ,4!-GJ'!#6L,=8O1S=9!#6L6=9O2S=:!#6LAr!#6L$=:!#6L?!u~$;O2S=<!yi'!#\E%==!yl1;!#6L$=>!sE&?O2S=@O2S=A!z?%!sh%!s]&b!s],5!zr$!#U^$S=CO2S=DO2S=EO2S=FQ;mQ=<Q=A!s+$EQ;n!s/$<!#6#%=<!#6#&==Q=@!s+$D!sK$=Q==!sK'=!#6L,=?Q<bQ=C!#6LC=>Q=B!#6Lb=;Q=;!#6L%=;!#6L~!#6L[r!#6L$G!#6L_G!#6LnG!#6LTF!#6Ld!{Q$H!#6L,!s2$S=I!#6L+I!#6L5I!#6L?H!#6LDH!#6L@=9!#6L<H!#6LG!sh,!#6L'=6!#6A-r!#6A66!#6A>!tc-!#6A:=8!sI%S=!#\w/=J!#6>2J!#6>-6!#El`!s%+64!#604K!#Z1+!sd%f2Q!#l@@!sY,!#lE'!#[W1!sD&!#[\/!$20+=L!#[aL!s94!#[kiKO!#YaA=Lf!#Ya+=MQ!#[n$!#8W1=KO2S=NO2S=O!{t'N!#7Y%PQ!#Yd/!-#8&S=QO2S=R!|7'NQ!s7%S!s]&TO2S=UO2S=V!#8o%!t$$!su/!vh-W!sm,!s<-X!sr&YO2S=ZO2S=[O2S=\Q;mQ=OQ=V!s+$[Q;n!s/$O!#8_&O!#9+'PQ=U!s+$Z!sK$PQ=P!sK'P!sK+RQ=TQ=WQ=Y!#YsI=Q!x7+!#YxQ!xu6S=]O<S=^!#:MASQ=X!#:McNQ=N!#:M&NO2!u?/=]!#:R~!#:RO=K!#:R$_!#:R__!#Z/k!|r'S=`!#;#G_Q;K!#;#Q\!#;#c!}y%a!#;#,!s2$S=b!#;#+b!#;#'!}n,b!}n$!#;#:aQ=Q!#;#AaO2!~t+!#9G-!{Q&!#q:%=c!#;$6aO!#Z08!su>!#q<0=d!#J['!uw%e!#;@,!y^$!#;@3e!t,@!#q2$=f!#;A5!sI&!#q7%=gQ!$0#31rQ1D!t]$CQ1oO2Q7DO3O2S=h!#qU'=i!#;_&hO2S=j!#;b+!tf-!#;gb!#Z<$NO1S=!,JR3S=!-kH<1!#r:03!-T781S=mO1S=n!#Kd7nO2S=o!#Kd@!tQ$O5Q=o!#Kd>=lO2S=pO2S=q!{$'p!#8`%r!#C+0p!#Kd%s!sE&tO2S=!s0$v!{V&!sh$!s]&!#Kd'p!#Kd%w!s]&xO2S=yO2S=zO2S={Q;mQ=qQ=v!s+$zQ;n!s/$q!#99&q!#99'rQ=u!s+$y!sK$rQ=r!sK'r!#Kd-tQ<bQ=x!#KdDsQ=w!#8=cpQ=p!#8=&p!#Kd~!#KdZ=l!#88$|!#88_|!#Kdn|!#KdT{!#7cd!{Q$}!#7c,!s2$S=~!#7c+~!#Kd5~!#Kd?}!#KdD}!#KdAnO!#Kd;}!#KdH!sh+!#Kd'!#7U%lO2S>0!#7U-l!#7U5>0!#Ko?!tn,!#Ko;m!sI%S>1!#7W->1!#Ko1>1!#Ko,!tD&!#7-Y!#6S,!#6~5>!-1e-!#KjC!sT$!#Ke'!#6%:>!uW$3O2S>4!yF&>3!#5'$>5!yI0>3!#6%$>6!sE&7O2S>8O2S>9!yt%!sh%!s]&b!s],51O2S>:!s]&;O2S><O2S>=O2S>>Q;mQ>4Q>9!s+$=Q;n!s/$4!#5\%>4!#5\&>5Q>8!s+$<!sK$5Q>!$9Q&>!$9Q+]Q>7Q<bQ>;!#6%C>6Q>:!#6%b>3Q>3!#6%%>3!#6%~!#6%Z>!{M$S>?!#6%^>?!#6%m>?!#6%S>>!#6%c!{Q%@!#6%+!s2%S>A!#6%'>A!#6%4>A!#6%>>@!#6%C>@!#6%6!#F\%>B!#5x5!sX%!#5x9!#FF1>C!#5o'!uW%D!#5o,!xi$!#5o3D!t\6!#F<$>E!#5f7!#F7%>F!#5^/!%:c&ES>G!#5a&FO2S>H!#5d+D!#5d8!%Jm+!th0!$P#%!#5h4!#E4$y!#5h4IO2S>J!t3$S>K!u'/!$P&$O3i2X3ds!&3}$XQ>J!#70<>I!#6]%>IO1S>L!#E{6>LO2S>M!#E{@!so$O5Q>M!#6x?!u2$NO2S>!#Y0&>!#Y0%>P!z@1N!#6x%Q!sE&RO2S>SO2S>T!#6x%!sh$!s]&!#6x'N!#6x%U!s]&VO2S>WO2S>XO2S>YQ;mQ>OQ>T!s+$XQ;n!s/$!#X[&>!#X['>PQ>S!s+$W!sK$PQ>!#X[&>P!#6x-RQ<bQ>V!#6xDQQ>U!#6xcNQ>!#W:&>N!#6x~!#6x[I!#6x$Z!#6x_Z!#6xnZ!#6xTY!#6xd!{Q$[!#6x,!s2$S>\!#6x+\!#6x5\!#6x?[!#6xD[!#E{@>LO!#E{:!sa%!#E{C!sh,!#E{'>J!#7#-I!#7#,!#4O0!#Ec,!tV-!#6{4>J!#6{$]!#6{/]!#E[2]!#E[-J!#6u7O4Q8>g03^aQ1af4O2g03`K!s2&Q:\!vf2!#748>Q6!/%O/S>^O2S>_!w-%>F!%2Y$!sm>>Q!-A}+S>`O2S>a!$Ke$<JO3!#7E=^!#F|O^!#F|G!u2$bO2S>c!zG'!#^%$S>d!zJ1b!#7&%e!sE&fO2S>gO2S>h!#7&%!sh$!s]&!#7&'b!#7&%i!s]&jO2S>kO2S>lO2S>mQ;mQ>cQ>h!s+$lQ;n!s/$c!#6]&c!#7&'dQ>g!s+$k!sK$dQ>d!sK'd!#7&-fQ<bQ>j!#7&DeQ>i!#7&cbQ>b!#7&&b!#7&~!#7&[^!#7&$n!#7&_n!#7&nn!#7&Tm!#7&d!{Q$o!#7&,!$UJ$>p!#7&+p!#7&5p!#7&?o!#7&Do!#7&&!#Fi8oO2Q>Cf0Q>_!#66-^!#F76!#3k&!#E|+>FQ>GQ!#EH-_!#T-Q>`!$f%0!#3]A`!$eaF!#5+$qO2S>r!vz'q!~_&sQ!$]%->q!$ea$>!$tN$S>!s'$vO2S>w!#3]%!sh$!s]&g!s],5gO2S>!$?I%>yO2S>zO2S>{O2S>|Q;mQ>rQ>w!s+${Q;n!s/$!#b9&>!#b9'>sQ>v!s+$z!sK$sQ>s!sK's!sK';bQ>uQ;gQ>y!$eaC>tQ>x!#3]cqQ>q!#3]&q!$ea~!$eaZ>`!#3]$}!#3]_}!$eam>}!$eaS>|!#3]d!{Q$~!#3],!s2$S?0!#3]'?0!#3]'!{^+?0!$ea>>~!$eaC>~O!$ea%!$e:7!sE$<Ff0Q>a!#3]-`!#3]6!#?e&!$c}+<JQ<KQ!$cI,!sJ&!#B04O3!#Ao>!$,I$!-Y|%S?!v7$!#uJ-=h!%u]'!#BW@!so%!/rj/S?3O2S?4!#BW+S?5!ssJ!-VZ-S?6O2S?7!sn/8!snH!s%$65!tc19O2S?:!#HD5!sf$:P!x\%S?;O3S?<!t3G!&4w/?=O2S?>!t-;2!#f2&??O3S?@O2S?AO2S?BO2!#8R<?!$1#'!#8WK!sY,!#8\'!$/I:!xe%CO2S?D!{y'!%I'$S?EQ!#|A-?C!$/1$?F!sE&GO2S?HO2S?!$8{%!sh%!s]&W!s],!$-y+?J!sb&KO2S?LO2S?MO2S?NQ;mQ?DQ?I!s+$MQ;n!s/$D!#8<%?D!#8<&?EQ?H!s+$L!sK$EQ?E!sK'EO!$-y+?GQ=WQ?KQ!$,XB?FQ?J!#8ab?CQ?C!#8a%?C!$,X~!$,X_?!$wI$?O!#8f^?O!#8fG!$,'H?O!$,'S?N!#8fc!{[%P!#8f+!s2%S?Q!#8f+Q!#8f'!{h,Q!$,'>?P!$,'C?PO!#6_/!$+k6!sJ$=df0Q?2!#8k,?!$v96!#7U0!$'c+=gQ=iQ!$&d,!sO/!#cv4\Q?5Q?B!#41=3!#R<N!sT$!#R<C!#8o$RO2S?S!w:'R!~|&TQ!#I\-?R!#R<$?!#aa%?VO2S?WO2S?X!#4#%!sh$!s]&!#=\'R!#R<$?!$p-%?ZO2S?[O2S?!st$]Q;mQ?SQ?X!s+$\Q;n!s/$S!#3U&S!#3z'TQ?W!s+$[!sK$TQ?T!sK'T!#R<,?VQ<bQ?Z!#R<C?UQ?Y!#3zcRQ?R!#3z&R!#R<~!#R<Z?3!#3u$^!#3u_^!#R<m?^!#R<S?]!#3ud!{Q$_!#3u,!s2$S?`!#3u+`!#R<4?`!#R<>?_!#R<C?_!#R<?!sE$>Cf0Q?4!#3p-3!#3p64!#R<D!sJ&!#3f78Q?A!#3f=6!#3fO6!#3fG6O2S?aO2S?b!w''a!~h&c!w-1a!#3f%d!sE&eO2S?fO2S?g!#3f%!sh$!s]&!#3f'a!#3f%!%Qu%?iO2S?jO2S?kO2S?lQ;mQ?bQ?g!s+$kQ;n!s/$b!#3A&b!#3f'cQ?f!s+$j!sK$cQ?!#_I&?c!#3f-eQ<bQ?i!#3fDdQ?!%PYc?aQ?a!#3f&a!#3f~!#3f[6!#3f$m!#3f_m!#3fnm!#3fTl!#3fd!{Q$n!#3f,!s2$S?o!#3f+o!#3f5o!#3f?n!#3fDn!#3f@n!#3f'7!#3f-6!#3f67!#3fE7!#3f<<Q?@!#3f=9!#3f%:PO1S?p!#|'6?pO2S?qO!#|'?!so$O5Q?q!#4%?9O2S?rO2S?s!wF'r!#3'%t!wI1r!#4%%!$wS%?vO2S?wO2S?x!#4%%!sh$!s]&!#4%'r!#4%%y!s]&zO2S?{O2S?|O2S?}Q;mQ?sQ?x!s+$|Q;n!s/$!#^{&?!#^{'?tQ?w!s+${!sK$tQ?t!sK't!#4%-vQ<bQ?z!#4%DuQ?y!#4%c!vO$!#4%%r!#4%~!#4%[9!#4%$~!#4%_~!#4%n~!#4%T}!#4%d9O2S@0!#4%+!s2%S@1!#4%'@1!#4%4@1!#4%>@0!#4%C@0O!#|'??p!t#&!#4E4!sa%!#|'C!sh,!zY$:f0Q?:!#4u-9!#4u6:!tc;:!tc1!#59$?;Q!#{},?;!#{}1?;!#{},!t%&!#mRL?=Q1QQ2!$QE72nO2S@2!#5CA=!#5C$@!#BF@=O2S@3O2S@!$BB&@!$BB%@!$BB0@!$BB%@!$BB%@7O2S@8O2S@!$BB%!sh%@!$BB0@!$BB%@!$BB%@;O2S@<O2S@!tI$>Q;mQ@4Q@9!s+$=Q;n!s/$!$BB&@!$BB'@5Q@8!s+$<!sK$5Q@!$BB&@!$BB-@7Q<bQ@!$BBD@6Q@!$BBc@3Q@!$BB&@!$BB~!$BB[?=O2O3S@!$BB_@!$BBn@!$BBT@!$BBd!{Q%!$BB,!s2%S@!$BB+@!$BB5@!$BB?@!$BBD@@!#5C@2!$QE<@@!#5CG2!$QE4?>!#5C-=!#5C6>!#5C>2!$Q:2??!#5C/?!#5C2?!#5C->!#5C7O4!s$%!#o<:8=Q2mQ1mQ5rO1S@BO2S@CO2S@D!%Uy5!#l<&2VO1S@!$EN$2S@F!#o[<!t,%5RO2S@GO2S@H!uw6!$D|$@IO3S@J!spBiO2S@KO2S@L!sp%!s]%M!s]B!z2$NO2S@O!#G\%FO3S@P!v2?nO2S@QO2S@R!sZ/SO2S@TO2S@U!#nB>@C!$#n%@EO1S@V!#9J6@VO2S@WO2S@X!#9M>!sr$O5Q@W!$$4>!w~%YO2S@!%Q_&@!#`W%@[Q!#wT-@Y!$$4$@!$<S$S@]O2S@^O2S@_!#9M%!sh$!s]&g!s],5gO2S@!#Yp$S@!sj$bO2S@cO2S@dQ;mQ@ZQ@_!s+$cQ;n!s/$!%QA&@!%QA'@[Q@^!s+$b!sK$[Q@!%QA&@!%QA';bQ@]Q;gQ@a!$$4C@\Q@`!#9McYQ@!%P/&@Y!$$4~!$$4T!s/&fQ1lQ2mO2S@e!s4&!}j%fO3O3S@g!#9f_g!$$Mm@g!$$MS@d!#9fc!{j%h!#9f,!s2$S@i!#9f+i!#9f'!{w,i!$$M>@h!$$MC@hO!%g0?@V!#6'&j!#9i6hO!%g$F!sk'!$UB'@kf0Q@!$U7-@C!#9l5!#7r7!#9l'!ti,l!#9o'@F!#9o-@!$U0+@m!#9r%@FO2S@n!#9u'!t2&!#Vh6@JQ@U!#6#=GQ1QQ25!#HC75O2S@oO2S@p!#5w?G!#HF%!$re?!#9x$qO2S@!$7,&@!$7,%@s!#?f0q!#HF%!$7,%@!s'$vO2S@!$7,%!sh%!s]&!y]+q!#9`%!$7,%@yO2S@zO2S@{O2S@|Q;mQ@rQ@w!s+${Q;n!s/$!$7,&@!$7,'@sQ@v!s+$z!sK$sQ@!#W0&@s!#HF-uQ<bQ@y!#HFDtQ@!$7,c@qQ@!$7,&@q!#HF~!#HFT!#3|%!#5l&!#?Y$}!#5l$!#Vq_@!#Vqn@!#VqT@!$7;d!{_$A!#Vq,!s2%SA!#Vq+A!#Vq5A!#Vq?A!#VqDA!#VqA!-w`$O2SA!#HW6A!#VtH!sk'!#5l'A3f0Q@H!#5l-G!#5l6H!#HZ?!ti+4!#5l+I!#5l/I!#5l'A5!#5l&IO2SA6!#5l+H!#eV;@MQ@T!#5l=K!#5l'!#5QAK!#5QGKO2SA7O2SA8!x`'!&'t%A9!xc17!#5Q$A!#V:%A;O2SA<O2SA=!y6%!sh%!s]&b!s],5!yi$!%NU%A?O2SA@O2SAAO2SABQ;mQA8QA=!s+$AQ;n!s/$8!#5+%A8!#5+&A9QA<!s+$@!sK$9QA9!sK'9!#5Q,A;Q<bQA?!#5QCA:QA>!#5QbA7QA7!#5Q%A7!#5Q~!#5QdiO2SACO3O3SAD!#5Q^AD!#5QmAD!#5QSAB!#5Qd!{_$E!#5Q,!s2$SAF!#5Q+F!#5Q5F!#5Q?E!#5QDE!#5Q&!#528EO2Q!#4W$L!#4W-!%8v6!#RH&!#480A5Q!#3o-L!#3o<PQ@S!#3o=N!$#/N!sT$!$#/C@NO2SAGO2SAH!w''!++h$SAI!w-1G!#3t%!$@4%A!wu$LO2SAM!#3t%!sh$!s]&!#3t'G!#3t%!$p/%AOO2SAPO2SAQO2SARQ;mQAHQAM!s+$QQ;n!s/$H!#3O&H!#3t'IQAL!s+$P!sK$IQAI!sK'I!#3t-KQ<bQAO!#3tDJQAN!#3tcGQA!'z~&AG!#3t~!#3t];\!#3i$S!#3i_S!#3inS!#3iTR!#3id!{T$T!#3i,!0{v$AU!#3i+U!#3i5U!#3i?T!#3iDTO!$#2>!sE$>Cf0Q@O!#3i-N!#3i6!#^T&!$#2=!sJ&!#p\L@Q!#3`OQ!#3`G!~=$VO2SAW!vz'V!~b&X!v}1V!#3`%!#^A%AZO2SA[O2SA!$sl%!sh%!s]&!#3`'V!#3`%]!s]&^O2SA_O2SA`O2SAaQ;mQAWQA\!s+$`Q;n!s/$W!#3;&W!#3`'XQA[!s+$_!sK$XQAX!sK'X!#3`-ZQ<bQA^!#3`DYQA]!#3`cVQAV!#3`&V!#@V~!#@Vc1nO2SAb!#3k$c!#3k_c!#3knc!#3kTa!#3kd!{_$d!#3k,!s2$SAe!#3k+e!#3k5e!#3k?d!#3kDd!#3k@d!#3k'R!#3k-Q!#3k6R!#3kERQ!#o+>ONQ:\Q:]Q:dQ79!s2$^Q:cQ7=Q8>Q:aQ:b!s;$MQ:`Q6qQ!+?}%!%2~%:_Q:!'Vy,!'Q2$5Q:PQ:[!'Q3+!sJ$!#p;;:P!#eG$AfO2SAg!#_?$!#ohA:P!#W5$AhO2SAiQ!#mc+Aj!s]BiO2SAkO2SAl!s]/m!s]B!y0$!|M$o!s]/p!sZ>!||%qO2SAr!sZ/sO2SAtO2SAu!#oU>AfQ1MQ@Vf2Q!#o2@!sO$!#o2C!v}%vO2SAw!{E'v!#78%xQ!#f9-Av!#o2$A!$7?%AzO2SA{O2SA|!#86%!sh$!s]&g!s],5gO2SA}!s]&~O2SB0O2SB1O2SB2Q;mQAwQA|QAwQB1Q;n!s5$!&/_&A!&/_'AxQA{QAxQB0!sK$xQAx!sK'x!#o2,AzQ;gQA~!#o2CAyQA}!#86cvQAv!#86&v!#o2~!#o2`:PO2SB3Q!#o#%B4!#86^B4!#o#mB4!#o#SB2!#86c!{_$B5!#86+!s2%SB6!#86'B6!#86'!{l+B6!#o#>B5!#o#CB5O!#o#%!#n`7!sE$@kf0QAg!#86,Af!#865!#5l'!#mf/@mQ!#mE,!sJ&!#Qf6AjQAu!#3o=h!#E+N!sT$!#E+CAhO2SB7O2SB!#^\&B!#^\%B!#^\0B!#^\%B!#^\%B;O2SB<O2SB!#^\%!sh%B!#^\0B!#^\%B!#^\%B?O2SB@O2SBAO2SBBQ;mQB8QB=!s+$AQ;n!s/$!#^\&B!#^\'B9QB<!s+$@!sK$9QB!#^\&B!#^\-B;Q<bQB!#^\DB:QB!#^\cB7QB!#^\&B!#^\~!#^\[B3Q!#l|%BC!#3i_C!#DymBC!#DySB!#^Qd!{T%D!#3i,!1M/$BE!#3i+E!#Dy4BE!#Dy>BD!#DyCBD!#Dy?!sE$>Cf0QAi!#3i-h!#3i6i!#DyD!sJ&!#3i7mQAt!#3i=k!#3iOk!#3iGkO2SBFO2SBG!w''!$w|%BH!w-1!#bY$SB!&1{$SBJO2SBKO2SBL!#3i%!sh$!s]&!#3i'!0}C%BM!s]&NO2SBOO2SBPO2SBQQ;mQBGQBL!s+$PQ;n!s/$G!#3D&G!#3i'HQBK!s+$O!sK$HQB!#^v&BH!#3i-JQ<bQBN!#3iDIQBM!#3icFQBF!#3i&F!#3i~!#3i]!#k<%BR!#3i_R!#3inR!#3iTQ!#3id!{T$S!#3i,!s2$SBT!#3i+T!#3i5T!#3i?S!#3iDS!#3i@S!#3i'l!#3i-k!#3i6l!#3iEl!#3i<pQAs!#3i=n!#3iOn!#3iGnO2SBUO2SBV!w''!$wf%BW!w-1!#bY$SB!&4E%BYO2SBZO2SB[!#3i%!sh$!s]&!#3i'U!#3i%!$>5%B]O2SB^O2SB_O2SB`Q;mQBVQB[!s+$_Q;n!s/$V!#3D&V!#3i'WQBZ!s+$^!sK$WQB!#_#&BW!#3i-YQ<bQB]!#3iDXQB\!#3icUQBU!#3i&U!#3i~!#3i]!#k<%Ba!#3i_a!#3ina!#3iT`!#3id!{T$b!#3i,!s2$SBc!#3i+c!#3i5c!#3i?b!#3iDb!#3i@b!#3i'!&e#-An!#3i6o!#3iE!&d,RAq!#3`Oq!#3`GqO2SBdO2SBe!vz'!$w`%Bf!v}1d!#3`%g!sE&hO2SBiO2SBj!#3`%!sh$!s]&!#3`'d!#3`%k!s]&lO2SBmO2SB!xU$oQ;mQBeQB!sf$BnQ;n!s/$e!#3;&e!#3`'fQBi!s+$m!sK$fQBf!sK'f!#3`-hQ<bQBl!#3`DgQBk!#3`c!s%$!#3`%d!#@K~!#@K^!#k1$Bp!#3`_p!#3`np!#3`To!#3`d!{T$q!#3`,!s2$SBr!#3`+r!#3`5r!#3`?q!#3`Dq!#3`@q!#3`'r!#3`-!&b66!#fA'!#3`>rQ!#k1?!s$%3!s624i2Y4Kti!'0A$YO7Q7lg03b5SBsQ6oQBsg03bcQ:DQ:EQ7EQ:G!%v8$Q7GO2i2Z1f!|$$Zg03dDQ3Z!+w`$!{L|!&kB+!z,@2Q!'cc'5n!'c[,!y~<1jQ7wQ7rQ3Z!sX%!#a1'O3Q:Hg03enfLO1O6O6g03g]SBtQ1cQ:AQ:BQ!+^l+g03iDSBuQ:=O1!+^v4Q7GO3ei2[3EQM!vW$[i2\2HK!s2$\i2]2HR!s2$]i2^2M!#3}$^i2_2R!s2%_OMi2`3KN!tm%`i2a3P0'!s3$ai2b3HL!s3%bi2c5vals!s5%c!t0%!t&'d1!tM%di2e1!t@%!+|S,9pg03j!,EE,!+b=,9~f1g03l!,:h-4Q!v+23!v++nC!,#T-f2!v-+C!v-+!+/6-i2f2M'pB112fi2g2R!s2%geOPQ!w89Q6^!w-0?!s~$6pO3e!sX;BuQ6h!we2!s]-!w^%!vN/!wL%!wF,h2KN!vt$h!t137!tc'\O2f6!t++9!t+,i2i4SPhi!sf$ii2j4SPlo!s4$j!wj1k2P!xb%ki2l2HL!s2$l!w}%!wx%i2m4vals!s4$mi2n3fd!$E[$no").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma path_nonul : ~ In (Z_to_bv 8 0) path.
  Proof.
    destruct Hva as (_ & _ & _ & Hn & _). inversion Hn as [|x l Hx Hl]; subst. inversion Hl; subst. assumption.
  Qed.

  (* [comment removed for export] *)
  (* a worker port727 (): RefNodes.path_at's TASK_SIZE conjunct, from the launch (as S0OpenFail). *)

  Lemma path_noslash : path_has_slash path = false.
  Proof.
    destruct Hva as (_ & _ & _ & _ & Hs). cbn [tl] in Hs. inversion Hs as [|x l Hx Hl]; subst. exact (proj1 Hx).
  Qed.
  Lemma path_nodotdot : path_eqb path dotdot_path = false.
  Proof.
    destruct Hva as (_ & _ & _ & _ & Hs). cbn [tl] in Hs. inversion Hs as [|x l Hx Hl]; subst. exact (proj2 Hx).
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition open_err_branch (KA : TSet) : Prop :=
    forall e vals R M,
      In e openat_errnos ->
      length vals = 41%nat -> vals_ev vals 0 = sp0 -> vals_ev vals 40 = errno_ret e ->
      vals_ev vals 1 = p0 inp rdraw -> vals_ev vals 2 = p1 inp rdraw ->
      vals_ev vals 5 = tid ->
      regs_ok (ENV vals) (sr_upd srA (ridx 10) (EVar 40)) R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV vals) M knA ->
      (forall x : word, (bv_unsigned sp0 <= bv_unsigned x)%Z -> M x = mem0 x) ->
      realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x21e34) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) KA.

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)

End Pilot.
