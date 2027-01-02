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
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Cases Require MmapBase.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SimInv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ExitSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MmapSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AllocSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FileSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SpecConsts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibKnowFrame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefNodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ExitBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Exit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefMemcpyLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8MemcpyBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Memcpy OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Startup OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8MainEntry OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MemSplit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvSpan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S8PilotOOM_defs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require SymDriveKN.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S8PilotOOM () := KReplay.lz_vm "#%1=I4ELinuxProcessSemantics?!s<25State7FdEntry00I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C!uY:5Riscv7Prelude5bvmap!swG1!ur<6option!v<45Logic2eq!vV>3nat00C!t%<lengthK!se@2!sEA1C89OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6SymRun7vals_evC9!t0t=SymExec2Sound4SX2S7regs_okC:!t<t4UnpW:S8PilotOOM5!s/$3ENV!uQv!t;$?!t;,_defs4srF0!uP~!uP17RC_a1_1!x#~!x#/know_okC!#3|I3Run<run_segments!v6v5WorldWSrcO_!sl$!sq:_repro1M?loaded!ta,!|cvRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!|G~!|G03knEC!#6w65proj1C56Stdlib6ZArith6BinInt1Z2leC!#;LO<sp_window_loC!#;/?;bv_unsigned!#8c73and00!tN\hiI!#<4<Z00!uk<6modulo!#<r=Z!#<M>1Z01!w2=!#9~<!#>\$2I!y%u8!#3t&3SX26ke!#@5$K!t7~!t7/1!t7~!t7$5saddr!t6~!t6&4exp!t5~!t51!ywA3!tS~!tS-3K!#DN?5Instr5aluop!v6~!v6&!yf'5!t7~!t706!t7~!t707!t7~!t708!t7~!t704!#5<A!#H=v8SymDrive6rz_run!#Ek~!#Ek/FUEL!t;~!t;05STOPS!#H>~!#H>0cr!#8v~!yJ$9sym_state01I!#5,~!#5,'0!#<R~!{m$s!#<R~!#<R-!t7&!vW~!vW%8sidecond!uJ~!uJ&7scripts!#VK=4bool00!#3KvPropExec7seg_rom!#P|~!#P|0model1g!uKv4Spec5t_die!t+{7msg_o!vM~!vM33fs0K!#\9:!yP>prod!~_~!~_&!#5&,!t:~!t:%!|>+0K!ulA!#Wov!#3'1ym_execK!}oA!tW~!tW%5carry!t4~!t4%s_log!ub,5Lists7ListDef6Foral!ucy!#\,58sc_denot!wB<!#eX&2!v6~!v6$6s_regs!un~!un-9mem!uo%!#AKz>S8LibStdioCall@stdio_call_sound!#FI~8blob!#gcy!uS$;S8MainEntry6!t;$0!#]&~!#]&/srF!#^>~!#^>1!t:~!t:14resG!y'xhapeAlg6t_exit!#=az9exit_code!#]\78eq_transI!|~~!|~-9!|~%res00!~A~!~A/:!~A,!#6LC!#`y87f_equal!z2~!z207resG_eqI4!#cZ%9micromega:ZM!s1';!#co$!tV$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#CT<uni!t\?4kind01K!tXL!sQ77EnvRing5PE!#`#%!stB3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker!#:%%!sX@=!sX0C!xO<4find!#l&@7Z_to_bv!#?1~3SX26e!#@b$!t5~3SX23env!#C/w!#3d65sc_wb!t;~!t;4p!{<E4!{<I!|-F!#sS<3sub!#q'<of_nat!#9i;ind_r!#E%~!#E%+7u_small!tz<>pow_pos_nonneg!#v<=t!v'=pow!#uL74True!#tL=:pow!tG&!#7h?1!#7JE5!xdI5!xdE7!{6~!{6/4sc_l!t]E3!w>=add!#V68or!#QO~!#QO$6a!#Kq$!u75;ZifyClasses7rew_iff!sMB5mkrel!#?f8iff_sym!u}34Znat5Nat2Z7inj_iff!zC3Peano2l!zA6!sc-6inj_le!sH>9is!zd=!zF38!w>~!w>&_base!t5~!t5$5a_off!#Hgu9!#Ow&X>!#;X$_add_litI!{1;0!#9W~!#9W1sp!~\~!~\3s!$+?P9TASK_SIZE!#gT~3rdn!#d%~!#d%/;!#eB%_img!z&~eX8kimg_rdn!#47'!#]y$4List9nth_error!#4UA;!#4|%_rev!#=u8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#6[Dapp!xB~!xB16fds1_2!{BRfd_lookup!s^Q5m_fds!#3#~!#3#1fdK!$LzX1!wG~!wG2m1_rdr!vgQ@m_channel_reade!seR8m_halted!xeRm_vm_lazy!~\xhapeLaws>!#\U$_has_nil!$R+P5even!$N3>3app!#dh~9junk_vals!tQ23Nat3add!#68~X@!tL+_!$Pk$!#6@6:!sA%_!v$y!t[,=!$PO%_app_!#D^3!#Cv%t!#CtCtK!#cZ}8realizes!$9&<!$L/66config!$2nx!#=s&4mkst!#>|~3fx0!#gW~6t_em!#gW|1W!#[s@6bv_an!#5;Q4m_f!#:A{6S8Exit:ref!#5:$Z!#A~~X8know_nth!#oU~!#oU1G!#Xz~!#Xz+9!$=G$_ok!$&k9x!$&k3!s@,0!#mYz;S8StdioDefs;!#o5%mmon!#M+|:!yh%Base:file_clean!uV~!uV+>stdout_pending0!$/<83and!$H1w!w6A!#YG~!#YG$sr_getK!$j1C1K!#_S<!#94~c4getr!t/v!$gD&reg_val!#6\J>Riscv!sE+8store_ok!#5W~X<kwr_!t8+!wO76!#fa$!u<Z@word_to_le_bytes!#E0~9kread_rdn!$SK~!$SK+7!$5dA2!uc~e5!uc$!#S2A9and_morph!#TpBeq_iff!#:9~!#:9+4flat!{=~eX;!#fL$_lit0!#5?~3SX27ext!~F$!t6~3SX22ev!#CT@C!#xI%_!$eU,!#55|=!um&_zx_id!#gqE3C!#;&~!#;&%5atx_U!t8~!t81R!#5mJ2Fs2Fs!#Ji~4t_eq!|cx!#Vu&<exit_leaf_eq!#[E~!#[E/5m1_fsI!#R@~!#R@'!#32~!#9-$s_pc!#ln~!#ln2r!t;~!t;3kn!t;~!t;/6sc_ret".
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
Definition LIM : Z := source_alloc_limit.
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
    vals_ev vals 0 = sp0 -> log_below_b 0 0x94000 log = true -> above_sp0 M ->
    above_sp0 (mem_denot (ENV vals) M log).
  Proof.
    intros vals log M P0 Hb HA a Ha. pose proof (proj1 Hvsp) as SPlo. unfold sp_window_lo in SPlo.
    rewrite (mem_denot_above (ENV vals) M log 0%nat 0x94000 a Hb); [apply HA; exact Ha | | |];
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1ae04) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) (model1g fd3)) (t_die msg_oom fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_S8PilotOOM ()) [] "#2P#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2g0000S10g000hS11g001HS12g001kS13g002IS14Q!s%1g002nS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g003SQ!sw$4?S1>!sn$!sf&?O1S1@Q1<O2S1AQ1<g004dS1BQ12Q13Q!t&%CO1S1DO1pB1!u&$Eg005FS1Fg005`S1Gg006?S1HQ1<f2O2g006_S1IQ!s%~!s%~!s%Dg007>S1J!vb%KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1!s$7S1R!s?9!sC%S!s95T!s73UO1S1V!sO3!s$;S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O3Q1F!xk%7]S1]f3Q1JO2p,3sp0O3g009?S1^g00:mS1_f4O1g00<ZS1`g00>GS1aO1f3!sP$@8S1bg00Afg00B_g00E2Q1a!sX$FS!s0'H3!s0$O4S1cQ1_f5O1f3g00ISS1d!sA&g00K?S1eg00KZS1fg00L6g00M1S1gQ1;!tm&2S1hO2S1ig00M[S1jQ1fQ1hg00N6O2S1kQ!zf$O1S1lg00OO!sC%OoS1mQ!|E%n!zq$PMS1oO3S1pO2S1qp,4HvspO3Q1iQ1eQ1kQ1pg00Pk!s7$!sF,O3Q1kg00QFS1rg00QfS1sg00SOS1tg00U8S1ug00V`S1vQ1oO1Q1m!~1->Q!}J&!s5+!s;/>!}:&wO1S1x!x8%yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20!xe-2S21Q1QQ1v!tB7>!t61>!t]4>Q16O1S22O1S23O1S24O1S2!#3C$2!sA$7!yw+28O1S29!z302:O1S2;O3S2<Q1rQ1sQ1tQ1uQ!v$84Q!u3/S2=O2S2>Q1QQ!si%?!siG14Q!u~%@O!u~0A!u~'oO1O3S2B!ssE!vD5z!ti'C!s,%D!t}/EO2S2F!t52G!t5H!s+%}O1S2HO1S2I!s~/JO2S2K!u},L!u0Q|!sp,M!s1,NO2S2OQ1M!y2'>!s%~!s%~!s%%!zP&PO1S2QO1S2!#6\%S2!#6H'S2!#6@'S2U!s1'!s5%!#6D7S2W!s=7!s$GS2X!s51YO3S2Z!w~/g00XGS2[Q1JO1g00YnS2\!x0,!u7,]!z}%^!}}7!s%8!}%$_O1S2`O1S2a!so'b!t],cO1S2dO1S2eO3!yd0!t_&Q!tZ/14Q!vs%f!sd%gO1S2h!te%i!te-!wN'O1S2j!s~G!{_$!w{%k!tk,l!t$%m!ug9!}%1nO1S2o!u:JkO1S2pO1S2qO1S2rO1S2s!t;%t!u=0!#5F$uO1S2vO1S2w!uCJ!~#+!zM&xO1S2yO1S2zO1S2{O1S2|O1S2}!tD%~!~2$w!u5JyO1S30O1S31O1S32O1S33!so$34!u5-!tJ%35!wGMxO1S36O1S37!sb%8O1S39!t%%:!#959!#:H1>Q2!#3n'!s$1S3;O1S3<!vbM?O1S3=O1S3>O1S3?!sl%@!t^%A!vR$eO3S3B!vUG!so%CO1S3DO1S3EO1S3F!sr%G!sr$jO3S3H!vKJ!tk%IO1S3JO1S3K!tk%L!sw%MQ1Qg00ZLS3Ng00\3S3O!ss+!vc&9O1S3PO1O3S3QO3S3R!u=H!tA$SO1S3TO1S3UO1S3V!tD%W!u=$[Q1KO1S3XO3S3Y!szD2u!we'Z!sl%[!xW1!y]&\O1S3]O3S3^!syA24O1S3_O1S3`!sw%aQ1QQ!sb%b!t]B!#@f$3c!s_%d!z14>!|m1!||1!v4%eO1S3f!z3,g!zF5hO3S3i!#<'A!t#+!tH2!t?-2pO1S3jO1S3!#4e+3lO1S3m!s2%n!s,%o!tL+2S3p!#<Z+36!sF%qO3S3r!v:>2l!sd's!v2,2bO1S3tO1S3uO3S3v!v{A!tr%S3w!so%x!v{7!s/2!un-!#3w$y!ve/zO!vx4{O3S3|!|QG2zO1S3}!sc+2!#:u<!w;/4Q!#E?+!s$43S3~!vc?}!t8,2YO3S40!txD!uh-2!#5WB!yK-26O1S41O1S42!sg'S43O1S44!u#,S45O1S46O3S47!tY>3!s_$8!tR>!x%1!tB%S49O1S4:!s2%;!tE/<O1S4=O3S4>!wrG37O1S4?!v$1!~/$4@!u,?!tN$A!sW+uO3S4B!#6^I3!v`$CO1S4!#>#%S4E!wLD!~x1!u%-!s$53S4F!~aB!xH-28O1S4G!sh/S4H!yb/I!ss%g00\_S4J!uQ$[O1S4KQ3tO2S4L!sG+^HS4MQ4KQ!#CJD!s%/>Q23!tK,NO!uN91S4O!t#T1!|u-!#DN+!s$D3S4P!vbH>Q!{c%QO1S4!#X?+2Q1MQ35O3S4S!snE4Q4!#Y;,S4T!wE&[Q1PO1S4UO3S4V!yvE4Q!yn%WO1S4XO1S4YO1S4Z!yt'!so%[!|$H>O1S4\!t`']!#3e'[Q1OO1S4^O3S4_!|3?@O1S4`!tJ+!}L$a!tJH!u;$b!vk/!|$'3E!we'c!tI?FO1S4d!u&+eO3S4e!tIHJO1S4f!tI1!#4v$g!t??LO1S4h!tz2!~=$S4iO3S4j!tLA3fO1S4kO1S4l!~j8!#=H93!#7''!s$43S4m!u%?cO1S4nO1S4oO2S4p!u`$!xD$q!#4xG8O1S4r!t;%S4s!u+/!#Uo$4t!sn;2`!sT6u!sT;!{'%vO2S4w!x=,x!t'<g!t'6y!sT<r!sT6z!sT;!w5$!sT3{!u/<X!sT6!#?&;3!#8S'3QO3S4}!sO<U!y8>!#5H,!y`$!y-8!#?2;3_!tR+]O3S5!#?,<:!sO+NQ!#Ix47O1S51O1S52O3O3S5!#M0;2q!uCI!s>+4D!uL8!uR'54!t8&!#:G%!tc$nO2S55!s?'M!s?,!#9CO!s%U!#Y{0!s$WS56!tt~!tt&c!tD5!#Ea1S58O1S59!sO3!s$3S5:O3S5;!w1%g00`1S5<!yR3>!t\=>!s54!#5=$?!tHCO1S5=O1S5>O2S5?Q1mQ!s6%@O2S5A!z=81o!{R/!#CF85!#9:&[Q1I!s9$!y}%C!sx9n!sx&XO3S5D!sJ9mQ4C!~w55E!z^1LO1S5FQ!xnl>Q57!vaC!s$3S5GO3S5H!th1MO1S5IQ56Q!sE%J!x\+aZS5KQ5?Q5@Q1uQ5F!w%$S5L!uk$8O1O4S5M!st&!sP0I!wS&nO4S5N!}y,5F!wH$S5O!s:-I!s:&!#C$,5L!#3I+!#:3%3S5Q!wG05F!wf+!#=7%TO1S5R!sR%S!sR33P!sR0e!s{'T!s{4mQ4W!#>91K!sT'U!sT61:O1S5V!sW/!#?Y%3S5W!sW6!#8@+4iO3S5X!tQ7!#9c/mQ!#Av%3S5Y!sT62rO1S5Z!u&0?!sW'[!sW7_O1S5\!t00\!sW']!u&7`O1S5^!sW0!t0+_!sW7V!u7/n!sO%`!sO7F!u`12x!s}'a!sT7@!#:H'uO3S5b!vZ7Y!#9{1w!sx'c!sx79!x[28!sT'd!sT73!sT'2jO3S5e!v{7}!#;K7!}u1!#i]&!s$03S5f!sw7s!sw26O1S5g!sW%h!sW7!#EL12qO1S5i!sW%j!sW7!#Fk11!xJ+k!sT7]!vQ2IO1S5l!sW%m!sW7!yT$!}d02P!t0'o!x17!#EW55p!sO7n!sO'52O3S5q!sJ6!w=/!xz&1S5!#3]$!t23s!sf93`!sT1mQ22!u6't!te7N!xq;!#Ip:T!x}6!s$'3S5u!tf:Z!tf33=!sY'v!sY:V!sY,3qO3S5w!u77!y#22y!s}'x!sT7d!sT2k!sT'y!sT7`!u%2>!sT'z!sT7]!wm6{!sO7Z!s}27!s}'|!sT7!#Hn'5IO3S5}!sJ7A!uM2R!sx'!#HA0!#:a%Q!#TB&6!#H7&!#Ac$1!#U{8!s%2!{0$!s$52Q!#>oC3w!s`81O2S61!tX%g00cCS62Q2dQ2EO2!tn&6!t+2>Q!$#k-Q2=!sP<4Q!#~1-Q2J!sP>1>Q2H!tg/Q2N!sU9>Q!#~0+!un7!|?+!s2%yO1S6!#\Y%S6!#c7-6!#l|$66!t63>Q!sA%!t+=4Q3!#N$'S6!#BC-2!xc0!xD8>Q!sX/S68!yU+68O1!#sX1!sh7!#kI+S69O2S6:Q1!#C-$NO1S6;!si+!vV2!s+%3!yZ0!uZ<!#ld$O1S6<O!uU5!y'5!sM/!zME!s]+3j!t\/S6=O1S6!~J$S6?!tGI?!tGA>Q6>O1S6@!t71A!wq:!s?%!#Xf$!zl?!sv3B!uk:>Q6=!sJ'CO!uGH!sM-!sB31!#S+-!s%$4!t&&!#\h$6E!t1-!t5?!st'!sW'S6F!tB+4<!v::!s?%!v:C!t%$4:O1S6GO1S6!~5-!ua4H!ty=>!tv1!#h}%S6I!sq7!tH/9O1S6JO1S6KO1S6L!t1,S6M!xd;!s?$QQ5F!uP<>Q!sq/!y$7K!uC-!w@@!sU%!tq$!}h$O!s~;>Q!sB/S6P!u5;!#L#%3u!zsB!#k//!sG3!#r,-!u5/45Q!#hn$!#3[6!#ix+Q!#mZ$!tL=4!x}$!#im,Q4O!sX+4MQ6;!s[$5!th%2VO1S6RO3S6S!s|-oQ3tO2g00dlS6TQ1sO1O3!s$OS6U!sKE!s$~!s$&S6V!sKE!s$]Q11!v:$g00eLS6WQ1cg00foS6Xg00h\S6Yg00jJS6Z!x=0!wv+!#{X2S6[Q1`Q1aO1Q!$Ed%Q1\g00l7S6\!sj1!#<q-!s;-2{!sy1!t'/]Q1rg00mcS6^Q2[Q1TO1Q1rQ6^Q3<!s/'!#bV24vO1O3S6_!sG&1!#Ma:!s%$4s!tI9`!sd,6BO1S6a!su7!uD$!$:`0!s^-]!s4+2[Q1U!u2,5!s='w!s/'o!t{@!#5L01:!u%7O1S6bO1S6c!t'4;!s/'Y!t4-o!ty/!s42!tP%>Q!$$L+!u#<2j!s/'e!t'J!s4W2[Q1W!s40X!s40Y!s40ZO1Q6TQ6^!~dS!s$5!z?%oJS6dg0113S6eQ!$JF$2!#B0%6dQ6eQ!$HJ+!s:-!$Gn0!s?-F!s?;K!sl6OQ1MQ2Y!s:0^Q!#of%!s:-iQ!#VZ%!s:-m!s:$o!s:0t!s:$w!s:0~!s:5!$;p$!$;c&!s:&:!s:$<!s:0A!tZ5!$8}+!s:-MQ!#o9%!s:-WQ!#dS%!s:-[Q!#ea%!s:-a!s:6d!s:$h!s:0pQ1MQ3q!s:0sQ!#;J,!s:&x!s:${O3!y>$d!y>SQ!#9p$!$0Z'!$05'!$-c'!$,M'!$+n'!$+F'!$&s'!$&/&Q!$%o&Q!$#R'!#~k'!#~+'!#}D'!#|Z'!#|2'!#{I'!#zy'!#zB'!#ye'!#xQ'!#w{'!#w<'!#vo-!$Gb+o!#K;0!$F<+!s?3m!xm/!s:&!yy$4i!s:0~Q!#Wz2!#8b74Q!$S:$!s$8!sv-!z]%!t21!z]%46!s:+!#xk-3A!tO:!s/133!tJB!$A6'!$?t'!$?%'!$>7'!$=\-!$=:54!tF-!s5'4k!tFB!#zY'!#z4'!#yg'!#yB'!#xz'!#x$'!#w`'!#vx'!#uo'!#u_'!#q]&Q!#p,'!#oj'!#oE'!#o&'!#n]'!#l|'!#lf&Q!#l@+!#l#&!#kt'!#ki'!#kQ'!#k-'!#jf'!#jA'!#iq'!#iV'!#i1'!#ha'!#h9'!#gi'!#gI'!#f|'!#fa'!#f<'!#eo'!#eT'!#dd'!#d<'!#cl'!#cG'!#bw'!#bO'!#b/'!#al'!#a5'!#`c'!#__'!#_5'!#^m'!#^H'!#]{'!#]V'!#]6'!#\i'!#\N'!#\%'!#[k'!#ZB&Q!#Z=$66O2Q!#FF~!#FFL!s$eQ1\O5S6fQ6Tg012\S6gO1g014G!s8%61S6h!#=~+!s-$h!#D#$if0!s5$g!s=,Q1_f9O1f7g016QQ1cO1S6jf8g0185S6kf:!t'$9fg01;DS6lg01<dS6mO2S6ng01>QS6og01>kS6pQ6pg01?KS6qQ11!t7$O2S6rg01A7S6sO2S6tg01BaS6uQ6rQ6sQ6uQ!sT,Q!uN$!s_%4Q6iO4S6vO2Q1FQ!s_$CAS6wQ1cQ6Xg01DjS6xQ6YQ6ZQ6\Q!#HA,!#:[%!#HI,O5!t#+7Q6vO3dQ6oQ!u%$!#Is&!u%/y!s3$!$WG$6z!ts$!s9+Q6u!sY3!vw,O4!w8+4S6{O2S6|!u5$zg01EJS6}g01G0S6~Q6fO1S70!ts+!wp+Q6{O3df4f3g01HVS71Q6gg01I7S72Q1cf7!w}&O3O2S73Q73Q6oQ1BQ1<O1S74g01JfS75!s6&6O2S77!sI$1!uf$<!$qd$78O1S79Q6TQ!s1%:O2S7;Q1AQ1EQ1^Q1_f;!xn$KHS7<!u#$f1O3Q1bQ!$k:$<O1f1f3O4Q1FQ1Ef2g01LoS7=Q1_f=O1f;Q70O3O3g01N_Q1af>g01PWg01R<p,3a0sp,4pathO2O1S7>g01SgS7?!$lS%1USS7@!s3$f4f3Q6kf?!s>$W?S7A!vU+1DO1S7BQ!z]$XlS7Cg01ZOQ3\O1S7DQ!zm$7Ef2f1g01\1Q1Bg01\OS7F!st$^BS7GQ1aQ!$t,$>O2S7HQ!tT&Q!tO&O4Q!sK&\!sA5g01`4S7IQ7FQ!tg&O2g01`VQ1GQ1BQ7FO1Q1G!si%f0!sh5i201npB0120Q7HQ1\f;O6g01a!$oM%6Q1l!~@%bcS7J!z:%7J!u6$cOQ1lf1O2S7Kg01cmS7LQ1l!sB$dKS7Mg01doS7N!s;'eZS7Og01f9S7PQ7Pg01fYS7Qg01g9S7RQ1lg01gdQ1lQ15O2S7Sg01hGS7TQ7S!ue$hnS7UO7g01iNQ!t$&Q7QO2S7Vg01j0f0f2!|r$hQ6x!}z&hg01jbf0f2O2Q6xO3dg01kN!t5$of1O3O4S7Wi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!v[$4!sr$ff0f0O2pB1124f0Q1gQ1;g01kmS7XQ1;Q2!{Q$YO2S7ZO1S7[i257__arith!s|$5Q1f!s]+lSS7\g01n:S7]Q1]f>O1Q7!y=$^Q2;O2O2S7_Q7_O2e!s^+Q7\Q7^g01o`!y%+1!sQ%`!sH121M!sH3a!sp$l!}Q$!xZ-Q7KQ!xI&Q7M!w=,OQ!x5$Q7QQ!x'&23:S7bQ1lQ7SQ7SO3g023]S7cg024DS7!xI%oO2S7eO4Q7UO7Q7VQ7W!w;%!w/%!v~%!vv-F!t&%4gS7!w%&Q1oO3!w-%Q7[!vY'F!tG$fQ!v3&!sK$e!s=-aQ7`O2g025DS7g!},$DQ7BO2S7hO1S7iO3eg025dS7jQ1lQ2v!tM+f0Q2vO3i261z!th$6Q6o!sJ%O2S7k!vy'!xU%v!vm%lg026BS7mQ2vg0280S7nQ3\Q5VO2S7og028XS7pQ1oQ3\O2S7q!x5$o!sG$Q!s?$g0294S7r!s],s!yw$000!%$b%7t!s[&!si%ug029QS7vg029mS7w!s`%f1O3pB0000i272Ha!u:$7S7xQ7uQ7v!si&!t'0!sF$y!xz3g02:QS7z!xq&!~O'2:oS7{!y19!yH>Q7eQ7TQ!y-%!vi%|!y-+!s^@|g02;SS7}g02<:S7~!s<$!sn$!v#$80Q1;O3S81!sv&!z$=Q!$|h%o!tP$Q7pQ2v!v%$O2S82f0!yu%i286__sat!s6%8i29!s6%!sr%9Q82eO2S83O6!z1&!||-Q2w!su%4!y]$e!sH5g02<]!}F285Q!ze+6lO2S86O1S87O3eQ!y`%1mQ2fO1S88O2Q!yU+!s4%!yn$!yP%88O2S89!yP1!xh&!y8%88!y8,!y2%!y/0!sb0127!#3$4!y#1!#3,B>IS8:!xn'|O3!xs$!x1$80Q13!uK$O3!#3$AQ1fg02>lS8;!x'+89O!wx+!wn%!wd&1fQ8;Q7iQ87!sM&eg02?IS8<Q1!#39$!#6@/Q6_O2S8=O2S8>Q5ZO2S8?O2!sn$>!#3e$7jQ1<g02?cS8@Q7^Q4wO2S8AQ1<!#750]Q1]f?!#7c&8B!#7c%!t@+f0O2S8C!t4&DO2i2:1b!wM$:!t4%!%+`$!t#&7Z!tz-XQ1;Q8;Q8CQ4vO2!s~$!sn%EO2!si-lQ8;Q1h!sK$S8!z<%!sq&f0!sX&G!sX&6!sX&2!wi$1ff0Q7fQ8F!sM&H!sM'g02AJS8I!{4$G!#>~$O3!#6o&gQ7HO1S8J!zd$5O1S8KO3S8Lg02B1S8MQ1G!#6^&GO1!{Q$F!yI%1GQ1Gg02BV!ss+f1!sI$f0!#T2$FQ1Gf1f0O3g02C3!s1$2O3i2;1y!tk$;i2<1x!s1$<S8NQ7HQ8J!#7Z%8JO2Q1\Q8K!s7'KO2S8OO<f;O4S8PQ8LQ8Ig02CVS8Q!}8%!#D`'S8R!%65R!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%a\!%-s+S8SO1S8TO1S8!%{A'S8VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1!s$7S8]O1S8^O1S8_O1S8`O1S8a!sA%!&7/CS8c!sIC!s$,S8d!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$hS8e!%b0$7gQ8RO1S8fQ1mQ2TO1S8gO2S8hQ!%^e'8QQ7g!%cy$D0S8iQ8RQ8f!%]W&fO2Q8eQ8g!s7'gO2O<p,5HplenO4S8jQ8hg02DRS8k!t<&l!%f\&fO2S8mQ8k!%z%%AO2S8nO1S8o!%m0&gQ8nO1O2S8p!%hJ+3CO1S8qO2S8r!%hM,q!%hM2!sH$!%nw28t!%hP0q!%hP2S8u!%hS0!%n\28vQ!%t[?g02E7S8w!%nUUdQ1lQ56O2Q!%yr%Q7UO7S8xQ75Q7P!%iXA!%o7&:O2S8y!si$b!w\$!%ij$S!sF&4vO2O3S8z!t>'Z!s6%{!%nq&8!%usEfQ56!%gg$|Q1fQ2:Q7fQ8;f1!t,$!%f1%}!vX04f0Q1hf>O2S8~!%oD&=!%o4$4!s6$=i2>!s6%!%jd$>i2?5cstr!%jy$?i2@4cstr!s4$@i2A6!y~$!sD%Ai2B3HL!s3%BQ7ZQ7m!tf$oQ7tQ7xQ!%s\4!%mV4!%sR[8y!%sGG8yQ7}Q!%r|P:!%r|%:!%r|&90!%n&790eO2S91O6!%kl0F!s[%2Q7mQ8FQ!%h6%jQ8hQ8lQ8mQ8oQ8p!vF08rQ8tQ8uQ!{RCQ!{MXS!%v|+5:O2S9!%q&&S94!{P+!t$:!{r/!wt]z!wtIz!wt2O8!|'If0!uO&5!|8&1O2S96!xC,8;f2!%o{$97!xM%97!xM&!#4\-!|F/?f@O3!xe-=!|1'C!|A%6!s6$Ci2D!s6%7!s6$D!s+$?!s+$@!s+$A!s+$BO2S98O6Q1]f>Q1JO2S99f:O6!%tE3!%rI&!%y+0E[S9:Q4w!%y&$g02GBS9;!s7+!~a'9<!&+T%!sy/8A!sE+=O2eQ8=g02HhS9>Q7^!&Y{'4vO3S9?O6O3g02JTS9@!so$a!%v11g02Jn!%za19A!t-&B!#;0$9AQ7`O2!t;$<Q!%w;$!%vt/cO2S9CO2S9DQ84O2S9EQ!%vw,9D!%vw&Q!%vg'!si/8B!si$O2!s90!%|l$O2Q8D!%uk/!%vV0!sn,!w0$6bO2S9FO2S9GQ7lO2S9HQ!%vT4!%vI&9HQ!%v?36b!sC&8;f0!sj&IQ!%v?+Q!&,>/!tP$6bf0O2S9J!sM/!#30:!~|d!#:nJ!#:W%d!uK%O2S9KQ7|O3S9L!}|$!#:PN!#:F$!ua$!&'y$9MQ!#:?2Q!#:6&!|o/!|O;Q7lQ83O6Q9GQ7mQ6b!#9`~!#9`,9K!#4jG9K!#9`S6b!#49$6b!#9`'N!#9`8NeO2S9OO6Q92Q98O6Q!#3C+9EQ!~T+9EQ!~A'Q!~%%Q!}|%!#3V3L[!}y/S9PO2S9QQ85O2S9RQ!~#-9Q!~#%!{R29I!&2f%!{H79J!sC0!wnO!w&@!zE%1!&+`DQ9M!tP$!vm8!y_-!vr$!vW%7s!vc'R!s2&!&%U2g02NGS9S!uO+!uC`!#D`$9!&-}EQ2:Q5:!uC,!s9&9S!ts$ZQ!#?i$fQ7_!s:&!#7]$!sF&!w}4!u7-!w}5!uTk!wq%!uTH9M!uT49M!u4'!wq8!u\+9R!s2&!&K$%1!&H<$9TO1S9UQ7IQ9T!&=Q$9V!&Cl$9Ug02O?S9WQ1cf3!#8S%7`O2Q7hO4Q9VO3!vS$9UQ!sJ$Q1<Q75!s~$!#K|$Q9FQ1RO4Q9U!sw%f0!t7&6lO2S9XO3i2E1o!vd$Eg02P_!&Gt$!tA'!sf&g02RT!&Kq%>O1f3!&H=&Q8b!'1-$!w|$Rf1!uT'sO1g02T:S9YQ1s!sU-O3O2!wua!#L8%d!#Lx$!#5I,!zS>d!#8r%Z!x$+9Zeg02TXS9[Q!#8K'7gQ1RO1S9\O2S9]Q2EO2S9^!xU&!s4%_Q8M!zB$!#Qb$lf!#P&$!&5w$l!&8[$UCQ1f!&1x%!&Gu$;!sK%S9`Q9]Q9Mg02UaS9a!sp'!s%-8;!s|0!s18!sJ$Q1l!#Sb$g02VG!tK+VjQ8;!tK&4O2i2F1m!s]$F!s+$0S9bQ6!s%%oQ!#<+%Q9\!&CX$WNS9c!&4u&!s%$7g!v5$!t`9G!sj&!&4u%2!u\'dQ1RQ2vQ7kO<OBQ2E!y9$!&E5$EO2O<!}hg!xw&EO2!xqC9_!xf'O4Q9^eO=!&@a$!|G'f3Q9CQ86O4Q9X!&@[%!sB/P!sB-g02X3f?O1Q1F!{Q$0!{Q$YcS9eg02Z[S9f!&Sf%O1!}j%g02[O!#:b0gO2Q7IQ10g02]<S9hQ9gO1O2!t/%^4!t/'6hg02_dS9i!sz,6x!~V$7Q1FQ74g02`cS9j!tB-6!sF$;!sF$9g02aZS9k!sF-:!t4%bRQ!&U&%Q7C!s1%Q6Tg02d>O1!u|$!&Wf&7]Q1]g02e4S9lQ1<f@g02eQS9mf1O1O3O!&>G%9nQ1!&u{'\O1S9!&wl&!&|<'!&{|'!&{G'!&{?'2[Q8SO1S9p!s7-TO1S9q!s7-UO1S9r!s}'!&{/4w!sR-VO1S9s!s7-WO1S9t!s7-XO1S9u!s7-YO1S9v!s7-ZO1S9!s{/[O1S9x!s7-!u_$y!tN4!&z_~!&z_78!&~M/8^!s40_!s40`!&z_DS9z!sA;!s$3S9{!&]e,!yC$Q!y>%AQ9mf2!y90|f!&g{&!+D2'!+D~'!+AE'!+CX'!+BR'!+<`'!+31'!&p6O!+,B'!+'j'!+'2'!+%c'!&vl~!&vlt!'1?lS9}O4!ww&BQ9mf3!&Eh$=Q7j!&F4$g7S9~!#e`%CO2S:0!s3%Q9mf4O1O2S:1O2Q1G!&FE%0Q8aO!#Mw$0!sk%Q1S!sE+Q!sr+DO2S:2f0O2!sW6\!sW/f0Q1S!sM16oQ1GQ8aO2Q:0f@O6Q:1g02gN!ta$6!tp'!uM$C!tx'3O2g02i<!s;2!&R?$G!te&!t^'!#U,%1]fDQ1JO2!s3$F!sH$!+SV&!tZ$:f@!{Y,DQ9mf5!v`%J!t<%[!s;+Q1J!uU/g02kFS:3Q1J!&_M$!uO$9[Q!s9$Q1\!#i,'8KO2S:4!#kC+:3Q7gQ7pg02k^!sS$o!#<O%1oO2S:5!&J,%8O!#<[b7eQ7}!#<[%8K!#<[D:4!#<[,:2fAO6O4!w$&!vk$1Q!+W8-Q9}Q!&lt&6W!&nR$!&nJ%3;Q9{Q9}Q8aQ!'7S5!&|F1!'lb7S:6Q!#5M$9!'4p7!&{g,!+9]4!sW&!'7g32\!'bD$:7O1O3S:8!sO&!#:q4!#:i'!#:a'!#:Y+]!s/<!#:Q'!#:I'!#:A'!#:9'!#:1'!#:%'!#9y'3X!s/'QQ!#7kM:9Q!&rM&!w9$O5S::Q!&u>'!&uK93O1f6Q6jf7Q6kfGO1Q7EQ6oQ6tQ!&tI9!s{,!&tI&:;!&tI&Q!&tD&Q!&t?-!xv%!tk2!sk+7Q:;O3dQ!&r~&Q6}Q6~Q::O1S:<Q9}Q!&ro25f4Q71Q6gQ!&re$6!u?&O3O2S:=Q:=Q77Q!&qw15O1Q7<!s}$!&qr06!&qr2Q!&qm$7O1f:Q:<O3O3g02l@Q1cg02mgS:>g02n\S:?g030=S:@f4!#OD%:6O2f3Q6jO5Q6kfL!&oe$31]S:Ag033@Q!'EB&7BO2S:BQ7Cg034Z!#a\+3\O2S:C!s4&1mQ2S!#E0$S:Dg035?!t#'1S:E!&ZT$Eg0362Q1a!&r{&LO1Q:CQ7Bg037\!u_&8!+`g$39BS:F!#O6%cQ6S!#O\/Q!#OW$!sG,O3O2O8g03:n!sn/Q6SO4g03<^S:G!&vH$g03=8S:H!s4%Q:H!#KH%!s80!s/$1jg03=RS:IQ1af:f9!u-$:Cf2f1f0O9Q1j!#GC$Q!#G>$RO!#G>&!s@'9Q!#G8$!s@&:!#\l%!sC$9TQ7BQ7BO3S:J!tL5g03?DS:KQ1af;!'AC9!s%%{!w'%L!#3\0S:M!tt$5i2G3rp!#P-$GO2i2H3w!s5&H!w^$!ux0!v%:!v;:A2S:NQ1af?f5f4f3!v8%Q7B!v;+!#L%%Q9eQ!#Kw$XO!#Kw'!y{'O2S:O!#Kp&Q9hQ:O!s;%P!&]H$6hQ!#K_$!sb%6x!x[$2i2I3ca!&w'$I!#:u%!uW$J5bufs!&n,$JO2i2K4bufp!s6$KO2i2L2w!s4%LO2i2M2w!&aj$M!#jK$!t&%N3rp!sz%NO2i2O3w!s5&OO2i2P3tid!s5$PO2i2Q2t!sw%QO2i2R2s!s4%R!#YC&fQ1hQ5!|@$QO2S:RQ!zL'!z>AQ!z9%9f8Q:R!z:@Q!z:<Q!z:3!z+7Q!z#%:Q!yL'!vl'!y>fQ!y9%>!y9LW!u$$!y%$!xq4W!xq0!xj3!xa'!xY'!xS'!xM3!xF'!x?'!x8'!x2%!#on&BO2S:S!wq$!whC8f7Q:RQ:S!wi>P!wi<P!wiN9!wi~=!wiLV!wi>V!wi~!#kz%1]f9Q1NO2O2S:T!|[1!w_17f6!w_+!sc,;!sc$S:UO2S:V!wu9O!wu<O!wuN8!wu~<!wuLU!wu>U!wuvQ7Y!w[,!wR+6f5!wR6:!x7+WQ7Y!wP7N!wP<N!wPN7!wP~;!wPLT!wP>T!wPn!#<P&oO2S:Xg03BgS:Y!wO&5f4!wO,:T!wt$X!w>5M!w>+S:Z!wA3M!wA+S:[!wDE6!wD:S:\O2S:]O2S:^!wMc:!wMLS!wM>S!wM`S:_O2S:`O2S:aO2g03CB!w:<!#UQ%7\!'=x%g03E4S:bQ:9g03F[S:cQ1@Q3\g03G>S:dO3S:e!zp$1!#U{'Q:R!#Ux&S:f!sy&8@!sy&Q!+;q,:7O2S:gO2S:hQ!sQ'!$+9,F!t[$!&{`,:7!|+%!t/+Q6o!wA$RO2!#7'%JO2f7!#S~'!$0z4!tT&9:Q:!#hI$2Q9;!s2,:R!''\&<Q:h!s5&!s],:8O2Q9>!s5'!u?-3O6g03GZS:if5Q:e!w1$I;S:j!sb+9!s?$f3O5O6!w03Q!w'$Q!v~%5gQ!vy%k!vy4S!up3S!#PS$!sr06aO2!sQ$eQ!t\%kO2Q!tW3k!tWGl!tW&l!tW4C!tW3C!tW63]O2!sQ$!tW'l!tW6l!tW-lQ:Q!|x$fQ1mQ59O1S:m!'$i%^O2S:n!{@&6Q!'$='!#]T$9O2S:o!#]W$1!'$G&:oO1S:pQ1mQ1>Q3!#KO%qO3S:rQ!'$G>8NQ:oQ:p!#\K%:pO2Q8aQ:q!s7'qO2S:sO<f8O4S:tQ:r!$250!$HP&<O2S:uO1S:!'6Z'gQ:u!#Jn$w!$2W~!$2W0!#]_$:mO2S:x!$FG+!'=:+!$>z$\!#S8$y!s6'!w:$zO3S:!$2xT!x#$Q7ff1!#K1%|!sv$O!$F@5LO!sj%!$3,H!~&%:RO2S:}Q7mQ:QQ!wI5:vQ:w!$Bbp!$B&~!$B&,:!$FxH:y!$B&W95Q!$An-7ff2!wf&~!#eN$:~!$AnAMfN!$An6!s+$C!s+$!$AZ>;0!~J29!#<q$6!x2<!w~o!vpD!$/9,!vlJ1fQ:|Q5:!{?7K!{?P:}Q!v<4!#{T%3J]S;1Q1cf5!#^r&nO2Q8dO4Q6x!#72%6g03K]!#\^%9O1f4!#]$'1V!#:K'5>Q5@Q4oQ8d!'M9$!#]Z81V!$-3j5>O2S;2!$$K+4oO2S;!$3@F5>!sS$!$->+!$-5&4!$Wq$dO1S;4O2S;5Q8;!uQ%O2S;6O2S;7!sR,5^O2S;8Q!s?%9!$-K=9`Q;5Q;8Q!$,|^9bQ4oQ4!#nZ&4oO2Q;4Q5^Q!$,=M9dQ8dQ5^!sk&5^O2O<OBQ;6Q;!'K<&;6!$,,d!$DB$;3Q:z!'B_$!s7&2!x,'@O2!'BbD;9!#of,;7eO>!#FC%!zt%4!#D0,4p!zx/g03MGS;:Q1<!#N=%!#sz+!se+6!'@o0oO2!{c4:!#tM&f8!#D,$!sc+5!#D5,h!z;&;!sf/!#?22;O2S;<!#?21;<O1S;=Q:qO3S;>!#>}B;<Q;=!wl'=!#>}':sO<f:O4S;?Q;>!#>r27HO1S;@!#7A%8JO2S;A!#5VM!$IrFSQ;3O3Q7cQ!#=j'!$T/E!u|$8;f0!{3%!#=o$0Q5\O2!zX%3!#5M,O!sl%!#=dI!t%$;;Q7fQ:Q!}`&BO3Q;!zE%!$7Z$!x=-8!x=%!#zN$!#5V0f1Q;Bf0O6i2S1H!t/$Si2T3Hs!'ZK$T!s+%!#6g16BQ!#EI'3LO1S;C!#z6'6!#5Wf;CO!#5T,6BO2S;D!#5TE;C!sS$!#5T'!#A/%SO2S;EQ7mQ6B!$M9~!$M9,!t}-!sS?;D!$M9TB!$M9%B!$M9&;Ff!$IJ6;FeO2S;G!w}4f0Q:m!wui;DQ7TQ:x!wbF6B!tD$!wb+;EQ!tj$!#@S{!x'X!z/$!#o=+;HQ!$i}-!scB!$b3,6R!$%8'S;IO7!#Fdc}!tTO}!u?,58O1S;J!t\+!$j{I!z+%!u~%!'an$ff0!uL$S;KO2Q1j!$,H$f1!zL$f1Q!t2$!#CX3!#a[&@!#a[%f7!#CgO!zw0!$Ac,!#:@&7ff0Q;C!#Ss$MO4!$K=$g03McS;LQ1M!#D&&W!#_B$!#C~,NkS;M!#D%-f6!$;2'69Q1Mg03PQg03R8S;NQ1JQ1MQ6;O4S;O!#D5'6^O1Q7IQ6^Q;OO2S;P!#U'%!sA%g03RXS;Q!#~|%!t+/O5Q;PO3dQ9[Q8QQ1!+pZ$Q1M!$Vd$!#}U&5gO2S;R!$ud4Q8i!s[,!sS&!$1O%!z|,SQ1MQ5!$uq&!sr%T!#A5b!{z&d!sy,U!#@zCR!#@z+S;V!uj'MQ1Q!ue%5g!+o%$;W!u`:!u=$;TQ1QQ5!u_'!sX%X!uFdU!uF-!sy$Y!uFDW!uF/ZQ9[!#7F+!'_:$69O2S;[O2S;\!|;&;[Q7sO2S;]!#P[,g!+sE$;^O2S;_!#HN%;[Q!s7%`!sX&aO2S;bO2S;c!}2%!s{%!sp/!wP%d!sh,!s7%e!sh&fO2S;!s8$hO2S;ig03T:S;!sp$;c!s+$hg03TcS;k!s4$\Q6op-0Q;\O2O3Q;!t<$;b!s+$gQ;k!s/$]!sK']!sK+_Q;aQ;dQ;f!#JR@1oQ1oQ:5Q;^Q5g!#I]Q!x}'O<S;lO<S;m!#KgA`Q;e!#Kgb;[Q;[!#Ew&[O2!u0&;lOBQ7sQ7s!sB&!w7%nO<O6O6O6!$xL~!$xL-!'g<'!#9v$9O2O3S;o!{1+!t$V;o!#@+/!#AE^!#3%&S;p!#MsGoQ;U!#Ms%!#ZN,!#AW>;i!#A<6O4!}P1!#iL46:!#iL+!s2%S;q!#;$';q!x>$!||$!}U+q!}U$!#B]%O2O2eg03UIS;r!#gw':Q;^O3eO=!#:U/!#O;-6:!#:R/Q!#:M%!ti+;O!#:Q&Q!#OR$!sa%:!sa+<!t%06f0!st$S;s!sw6;!sw0!#Oe&!$%^&9O2S;tg03W4S;u!t4+9O2!$Wf15Q;t!u&;:!u&1!$af$!sM-g03X]S;vQ!#<;&g03ZE!tk'1N!$\5$O2S;w!$a~4!#=b-!#?:'<!#~C$;x!wM'S;y!uS&E!#kl%:U!vF,!sp-f0!sU%zQ!sX+:!sXAQ!t4%Q;z!#l5-!sJ2:U!tV%!#?[&VO2S;{g03[h!s6$U!vo$!uy-Q:UO4g03\Z!s3%Q!#RC4;@Q!#R00p-0Q!#G6mg03^B!s?7f3O6Q!#F90!#EMD!#J$'!#E;Bi2U4__!$9}%U!uJ&1jf1Q;K!#E$&!#Kk$!#D~+!s+$Uf0!#AV-!x{+B!$#l&;|O2Q;|f9!#eI;!#e=63!{P+;w!xf1{!{7%e!|v'!{i'!#S<$V3Htc!sj$V!s+%!#LF'!#E3;!$=a1!,Sv/;}Q!,[9%oO1!#E<6!+K@&2S;~O2S<0!#ED,Q!#E?2!st$O5Q;~O3dQ;VQ!#@97;}O2S<1O2S<!#5L&<1!#:d$<3!#5O/<1!#?~$<4!sE&5O2S<6O2S<7!#5z$!sh%!s]&d!s],5gO2S<8!s]&9O2S<:O2S<;O2S<<Q;!s`$<7!s+$;Q;k!s/$2!#?D%<!#5\%!t#$<6!s+$:!sK$3Q<3!sK'3!#?i,<5Q;dQ<9Q!#>WB<4Q<!#c@c<1Q<!#Ej&<1!#>W6!#>L~!#>LF;}O2O3S<=!#=`^<=!#>LG!#=wH<=!#=wS<<!#=wX!+lx,!{Q%>!#>/+!s2%S<?!#>/'<?!#>/4<?!#>/3Q!#>&+<>!#>&C<>!#>&@!~4,<@O2O2S<A!#>55!sl%!#:;&!#=~;!ss-BO!#>-,S<C!#>1'!v#%DQ!#>++!y9$!#>+2<D!#>+>!t7-E!u+%F!#>76Q:X!sD%G!#=n-<G!#=A&S<H!#<:%<GO2S<I!#6h'!tM&!#6h$W3Hrd!xb$!y3%W!#6`I>!$Zf0!s;-!,Ss&O1S<JO1S<!+tQ0!s>$L!+W[6!$Zr0!sb%MO1S<!,_P1S<OO1S<P!#7o6<PO2S<Q!#V,/!#7g3!tM$O5Q<Q!#V$5Q!#V$1!wO$!#V$I;S!#SP%!#SEeHQ7TQ!#S:D<!#UZ-<S!uD'Q!#UZ+!u:'T!u::!u#&!u0mY!u0JT!u0/U!#<15<LO2S<VO2S<W!#3N&V!#;3%XQ!#UD/QO1S<YO2S<Z!#3d&VQ!s7%!#Uv%<\O2S<]O2S<^!#<D%!s{$!sp/!vG%!#4N'V!s7&!#V-%<aO2S<bO2S<cO2S<dQ;!sk$<^!s+$cQ;k!s/$W!#<&&W!#<O'XQ<]!s+$b!sK$XQ<X!sK'X!sK+ZQ<\Q<_Q<a!#U:I<YQ51!#U:R!xT+S<eO<S<!#VOA<[Q<`!#=acVQ<V!#=a&VO2!u0&<e!#=a~!#=aO<L!#=a$g!#=a_g!#U/k!|L'S<h!#>6GgQ;Y!#>6Qd!#>6c!}V%i!#>6,!s2$S<j!#>6+j!#>6'!}P,j!}P$!#>6:iQ<Y!#>6AiO2Q1Q!#<0/Q!tt-<PO!#U::!sa%!#U:5QO4S<k!sw6;!sw0!#>2$!#>/'!ux%l!#>/,!y_$!#>/3l!t};:!t}1!#=|2!$Y&&<!#UX%S<m!#>+/m!#TG'!#>%%mO2!#=~+!tD%f0O6!#=wU!#=#,!#=X6n!+n59>Q14Q!#=H4oO1S<p!#=H7pO2S<q!#=HAn!#=H%qO3dQ<SQ!#8~8nO2S<rO2S<s!z>'r!#7b%t!zA1r!#8k%u!sE&vO2S<wO2S<x!zl&!sh$!s]&!#8`'r!#8`%y!s]&zO2S<{O2S<|O2S<}Q;!s`$<x!s+$|Q;k!s/$s!#8;&s!#8;'tQ<w!s+${!sK$tQ<t!sK't!#8`-vQ<_Q<zQ!#7NCuQ<y!#7NcrQ<r!#7N&r!#7N~!#7N[n!#7N$~!#7N_~!#7NG!#6yI~!#6yT}!#6ydnO2S=0!#6y+!s2%S=1!#6y'=1!#6y4=1!#6y>=0!#6yC=0!#6yAp!#6y;!sa%!#6y&!#6j<p!#6j:!ui$2!#6j-n!#6j5=2!#6j?p!#6jDoO2S=3O2O2S=!%Gc/=4!#6m1=4!#6m,!tG&!#6mL<oQ!+~q5!#Lw0!,us6S=5O1S=6!#6L6=6O2S=7!#6LAo!#6L$=7!#6L?!u~$8O2S=9!yi'!#\Y%=:!yl18!#6L$=;!sE&<O2S==O2S=>!z?%!sh%!s]&_!s],5!zr$!#Ur$S=@O2S=AO2S=BO2S=CQ;!s`$=>!s+$BQ;k!s/$9!#6#%=9!#6#&=:Q==!s+$A!sK$:Q=:!sK':!#6L,=<Q<_Q=@!#6LC=;Q=?!#6Lb=8Q=8!#6L%=8!#6L~!#6L[oO2O3S=D!#6L^=D!#6Lm=D!#6LS=C!#6Ld!{Q$E!#6L,!s2$S=F!#6L+F!#6L5F!#6L?E!#6LDE!#6L@=6!#6L<E!#6LG!sh,!#6L'=3!#6A-o!#6A63!#6A>!tc-!#6A:=5!sI%S=!#]3/=G!#6>2G!#6>-3!#F,^!#\x36!,6$7S=H!#ZT+!sn%f2Q!#l^@!sY,!#lc'!#[z1!sD&!#\#/!$2N+=I!#\+L!s94!#\6iHO!#Z+A=If!#Z++=JQ!#\9$!#8a1=HO2S=KO2S=L!{~'K!#7c%MQ!#Z//!-#k&S=NO2S=O!|A'KQ!s7%P!s]&QO2S=RO2S=S!#8y%!t$$!su/!vh-T!sm,!s<-U!sr&VO2S=WO2S=XO2S=YQ;!su$=S!s+$XQ;k!s/$L!#8i&L!#96'MQ=R!s+$W!sK$MQ=M!sK'M!sK+OQ=QQ=TQ=V!#Z>I=N!x7+!#ZCQ!xu6S=ZO<S=[!#:WAPQ=U!#:WcKQ=!+gq&=KO2!u?/=Z!#:\~!#:\O=H!#:\$\!#:\_\!#ZRk!|r'S=]!#;1G\Q;H!#;1QY!#;1c!}y%^!#;1,!s2$S=_!#;1+_!#;1'!}n,_!}n$!#;1:^Q=N!#;1A^O2!~t+!#9Q-!{Q&!#qX%=`!#;26^O!#ZS8!su>!#qZ0=a!#Je'!uw%b!#;J,!y^$!#;J3b!t,@!#qP$=c!#;K5!sI&!#qU%=dQ!$0E31rQ1D!t]$CQ1oO2Q7BO3O2S=e!#qs'=f!#;i&eO2S=g!#;l+!tf-!#Zx_>Q1>Q<!,tD%S=h!#;j-iQ!#qU8!#<S,4A!#<K6jO1S=k!#K_7kO2S=l!#K_@!tG$O5Q=l!#K_>=iO2S=mO2S=n!zq'm!#8Q%o!#C#0m!#K_%p!sE&qO2S=rO2S=!{G'!sh$!s]&!#K_'m!#K_%t!s]&uO2S=vO2S=wO2S=xQ;!s`$=s!s+$wQ;k!s/$n!#9&&n!#9&'oQ=r!s+$v!sK$oQ=o!sK'o!#K_-qQ<_Q=u!#K_DpQ=t!#8-cmQ=m!#8-&m!#K_~!#K_Z=i!#8%$y!#8%_y!#K_ny!#K_Tx!#7Td!{Q$z!#7T,!s2$S={!#7T+{!#K_5{!#K_?z!#K_Dz!#K_AkO!#K_;z!#K_H!sh+!#K_'!#7F%!ui$|!#7F-i!#7F6|!#Kj?!tn,!#Kj;j!sI%S=}!#Kj/}!#Kj2}!#Kj-|!#Kj`!#6e0!,\b'!#KLG~!#5r$!#KG$!#5r;~O2S>0O2S>1!y7&>0!#4t$>!y:1>0!#5r$>3!sE&4O2S>5O2S>6!ye%!sh%!s]&_!s],51O2S>!&?<$S>8O2S>9O2S>:O2S>;Q;!s`$>6!s+$:Q;k!s/$1!#5M%>1!#5M&>2Q>5!s+$9!sK$2Q>!$9Q&>2!#5r,>4Q<_Q>8!#5rC>3Q>7!#5rb>0Q>!%h+$lQ>0!#5r~!#5r[~O2O3S><!#5r^><!#5rm><!#5rS>;!#5rd!{Q$=!#5r+!s2%S>>!#5r'>>!#5r4>>!#5r>>=!#5rC>=!#5r6!#F>%>?!#5i5!sX%!#5i9!#F$1>@!#5`+!uW$A!#5`-~!#5`5>A!t\6!#Ev$>B!#5W7!#Eq%>C!#5O->!%:h&ES>D!#5R%>CO2S>E!#5U'!t9&!#5U3!%Jr+!th0!$P#%!#ZE44Q2C!#Di1>FO2S>G!t-$S>H!t~/!$O}$O3i2X3ds!&3u$XQ>G!#6t<>!,tp&>FO1S>I!#Eg6>IO2S>J!#Eg@!so$O5Q>J!#6s>!u2%KO2S>!#Xe&>!#Xe%>M!z;1K!#6s%N!sE&OO2S>PO2S>Q!#6s%!sh$!s]&!#6s'K!#6s%!&=G$S>SO2S>TO2S>UO2S>VQ;!s`$>Q!s+$UQ;k!s/$!#X8&>!#X8'>MQ>P!s+$T!sK$MQ>!#X8&>M!#6s-OQ<_Q>S!#6sDNQ>R!#6scKQ>!#Vo&>K!#6s~!#6sZ>F!#6s$W!#6s_W!#6snW!#6sTV!#6sc!{Q%X!#6s,!s2$S>Y!#6s+Y!#6s5Y!#6s?X!#6sDX!#Eg@>IO!#Eg:!sa%!#EgC!sh,!#Eg'>G!#6z,!xp$!#6z&!#4O0!#EO,!tV-!#6v4>G!#6v$Z!#6v/Z!#EG1>Z!#EG,!#5h%!#6p2O4Q8<g03^fQ1af4O2g03`P!s2&Q:Y!vf2!#7/5!#U,06!-n+5S>[O2S>\!w=%>C!%2c$!s|>>Q!-B-+S>]O2S>^!$Ko$<GO3!#7T=[!#G-N!sT$!#G-C!u2%_O2S>`!zV'!#]m$S>a!zY1_!#79%!&QR$S>cO2S>dO2S>e!#79%!sh$!s]&!#79'_!#79%f!s]&gO2S>hO2S>iO2S>jQ;!s`$>e!s+$iQ;k!s/$`!#6l&`!#79'aQ>d!s+$h!sK$aQ>a!sK'a!#79-cQ<_Q>g!#79DbQ>f!#79c_Q>_!#79&_!#79~!#79[[!#79$k!#79_k!#79nk!#79Tj!#79d!{Q$l!#79,!/MN$>m!#79+m!#795m!#79?l!#79Dl!#79&!#Fs8lO2Q>@f0Q>\!#6E-[!#FA6!#3k&!#F-+>CQ>DQ!#ER-\!#T%Q>]!$f30!#3]A]!$ekF!#5+$nO2S>o!vz'n!~_&pQ!$]3->n!$ek$>!$tX$S>rO2S>!s0$t!#3]%!sh$!s]&d!s],5gO2S>!$??%>vO2S>wO2S>xO2S>yQ;!s`$>t!s+$xQ;k!s/$!#b4&>!#b4'>pQ>s!s+$w!sK$pQ>p!sK'p!sK';_Q>rQ;dQ>v!$ekC>qQ>u!#3]cnQ>n!#3]&n!$ek~!$ekZ>]!#3]$z!#3]_z!$ekm>z!$ekS>y!#3]d!{Q${!#3],!s2$S>|!#3]+|!#3]'!{^,|!$ek>>{!$ekC>{O!$ek%!$eD7!sE$<Cf0Q>^!#3]-]!#3]6!#?e&!$d/+<GQ<HQ!$cS,!sJ&!#B?4O3!#A~>>Q1>Q!-Z5&S>}O2S>~!#s8,=e!%ul'!#Bf@>Q14Q!/jJ1?0O2S?1!#BW+S?2!ssJ!-Vh-S?3O2S?4!sn/5!tcM14Q!-ga-!sx%6O2S?7!#HX5!sk$:!%uF%S?8O3S?9!t8H!t;$!&5=3?:O2S?;!t8;2n!t8'<O3S?=O2S?>O2S??O2!#8a=}!$&9+!#8fJ!sY+!#8k'!$/D:!xt$?@O2S?A!|0&?@!#7m$?BQ!#|<-?@!$/+$?C!sE&DO2S?EO2S?!$9$%!sh%!s]&T!s],!$-t+?G!sb&HO2S?IO2S?JO2S?KQ;!se$?F!s+$JQ;k!s/$A!#8K%?A!#8K&?BQ?E!s+$I!sK$BQ?B!sK'BO!$-t+?DQ=TQ?HQ!$,SB?CQ?G!#8pb?@Q?@!#8p%?@!$,S~!$,S_>!$wb$?L!#8u^?L!#8uG!$+~H?L!$+~S?K!#8ud!{[$M!#8u+!s2%S?N!#8u'?N!#8u'!{h,N!$+~>?M!$+~C?MO!$+~-!$+f7!sJ$=af0Q>~!#8z-!$vR6!#7d0!$'^+=dQ=fQ!$&_,!sO/!#d74YQ?2Q??!#41<?0!#RKN!sT$!#RKC!#8~$OO2S?P!w:'O!~|&QQ!#Ik-?O!#RK$?!#b#%?SO2S?TO2S?U!#4#%!sh$!s]&_!s],5!xC$!$pL%?WO2S?XO2S?!st$ZQ;!s`$?U!s+$YQ;k!s/$P!#3U&P!#3z'QQ?T!s+$X!sK$QQ?Q!sK'Q!#RK,?SQ<_Q?W!#RKC?RQ?V!#3zcOQ?O!#3z&O!#RK~!#RKZ?0!#3u$[!#3u_[!#RKm?[!#RKS?Z!#3uc!{Q%\!#3u,!s2$S?]!#3u+]!#RK4?]!#RK>?\!#RKC?\!#RK?!sE$>@f0Q?1!#3p,!w|$!#3p2!#C_'!#RK=!sJ&!#3f75Q?>!#3f=3!#3fO3!#3fG3O2S?^O2S?_!w''^!~h&`!w-1^!#3f%a!sE&bO2S?cO2S?d!#3f%!sh$!s]&!#3f'^!#3f%!%R6%?fO2S?gO2S?hO2S?iQ;!s`$?d!s+$hQ;k!s/$_!#3A&_!#3f'`Q?c!s+$g!sK$`Q?!#_X&?`!#3f-bQ<_Q?f!#3fDaQ?!%Prc?^Q?!%tn&?^!#3f~!#3f[3!#3f$j!#3f_j!#3fnj!#3fTi!#3fd!{Q$k!#3f,!s2$S?l!#3f+l!#3f5l!#3f?k!#3fDk!#3f@k!#3f'4!#3f-3!#3f64!#3fE4!#3f<9Q?=!#3f=6!#3f%:MO1S?m!#|I6?mO2S?nO!#|I?!so$O5Q?n!#4%?6O2S?oO2S?p!wF'!-G~$S?q!wI1o!#4%%!$wX%?!s'$tO2S?u!#4%%!sh$!s]&!#4%'!%1+%?!-Ey$S?wO2S?xO2S?yO2S?zQ;!s`$?u!s+$yQ;k!s/$!#_2&?!#_2'?qQ?t!s+$x!sK$qQ?q!sK'q!#4%-sQ<_Q?w!#4%DrQ?v!#4%coQ?!&&^&?o!#4%~!#4%[6!#4%${!#4%_{!#4%n{!#4%Tz!#4%d!{Q$|!#4%,!s2$S?}!#4%+}!#4%5}!#4%?|!#4%D|O!#|I??m!t#&!#4E5!sa$!#|IC!sh,!zY$:f0Q?7!#4u-6!#4u67!tc;:!tc1!#59$?8Q!#|C,?8!#|C1?8!#|C,!t%&!#maL?:Q1QQ2o!#5C62oO2S?~!#5CA:!#5C%!#BF@:O2S@0O2S@!$B[&@!$B[%@!xc1@!$B[%@!$B[%@4O2S@5O2S@!$B[%!sh%!s]&_!s],51O2S@!$B[%@8O2S@9O2S@!tI$;Q;!s`$@6!s+$:Q;k!s/$!$B[&@!$B['@2Q@5!s+$9!sK$2Q@!$B[&@2!#5C,@4Q<_Q@!$B[D@3Q@!$B[c@0Q@!$B[&@!$B[~!$B[[?:O2O3S@!$B[_@!$B[n@!$B[T@!$B[d!{Q%!$B[,!s2%S@!$B[+@!$B[5@!$B[?@!$B[D@=!#5C@2o!#5C;@=!#5CG!sh,!#5C+;!#5C-:!#5C6;!#5C>!tc-!#5C%<!#5C/<!#5C2<!#5C-;!#5C7O4!s$%!#oK:8;Q2nQ1mQ5rO1S@?O2S@@O2S@A!%V:5!#lF&2WO1S@!$Eg$2S@C!#oj<!t,%5RO2S@DO2S@E!uw6Y!sm%FO3S@G!spBiO2S@HO2S@I!sp%!s]%J!s]B!z2$KO2S@L!#G\%CO3S@M!v2?nO2S@NO2S@O!sZ/PO2S@QO2S@R!#nB>@@!$#}%@BO1S@S!#9J6@SO2S@TO2S@U!#9M>!sr$O5Q@T!$$C>!w~%VO2S@!%Q}&@!#`W%@XQ!#wc-@V!$$C$@!$<q$S@ZO2S@[O2S@\!#9M%!sh$!s]&d!s],5gO2S@!#Yp$S@!sj$_O2S@`O2S@aQ;!s`$@\!s+$`Q;k!s/$!%Q_&@!%Q_'@XQ@[!s+$_!sK$XQ@!%Q_&@!%Q_';_Q@ZQ;dQ@^!$$CC@YQ@]!#9McVQ@!%PM&@V!$$C~!$$CT!s/&dQ1lQ2!zX$b!s4&!}j%cO3O3S@d!#9f_d!$$\m@d!$$\S@a!#9fc!{j%e!#9f,!s2$S@f!#9f+f!#9f'!{w,f!$$\>@e!$$\C@eO!%gI?@S!#6'&g!#9i6eO!%gAF!sk'!$U['@hf0Q@!$UP-@@!#9l5!#7r7!#9l'!ti,i!#9o'@!$UI/@!$UI+@j!#9r%@CO2S@k!#9u'!t2&!#Vh6@GQ@R!#6#=DQ1QQ2;!#HC7;O2S@lO2S@m!#5w?D!#HF$@!$ro?!#9x$!|K$!$7<&@!$7<%@p!#?f0n!#HF%!$7<%@rO2S@!s0$!$7<%!sh%!s]&!y]+!#9`&!$7<%@vO2S@wO2S@xO2S@yQ;!s`$@t!s+$xQ;k!s/$!$7<&@!$7<'@pQ@s!s+$w!sK$pQ@!#W0&@p!#HF-rQ<_Q@v!#HFDqQ@!$7<c@nQ@!$7<&@n!#HF~!#HFT!#3|%!#5l&!#?Y$z!#5l$!#Vq_@!#Vqn@!#VqT@!$7Jd!{_%!#Vq,!s2%S@!#Vq+@!#Vq5@!#Vq?@!#VqD@!#VqA!-wv$O2S@~!#5l6!#VtH!sk'!#5l'A0f0Q@E!#5l-D!#5l6E!#HZ?!ti'A1!#5l+F!#5l/F!#5l'A2!#5l&FO2SA3!#5l+E!#eV;@JQ@Q!#5l=H!#5l'!#5QAH!#5QGHO2SA4O2SA5!x`&A!&+5%A6!xc0A4!#5Q$A!#V:%A8O2SA9O2SA:!y6%!sh%!s]&_!s],51O2SA!%NZ%A<O2SA=O2SA>O2SA?Q;!s`$A:!s+$>Q;k!s/$5!#5+%A5!#5+&A6QA9!s+$=!sK$6QA6!sK'6!#5Q,A8Q<_QA<!#5QCA7QA;!#5QbA4QA4!#5Q%A4!#5Q~!#5QdiO2SA@O3O3SAA!#5Q^AA!#5QmAA!#5QSA?!#5Qd!{_$B!#5Q+!s2%SAC!#5Q'AC!#5Q4AC!#5Q>AB!#5QCAB!#5Q&!#527!sE$!#4W$I!#4W-!%8q6!#RH&!#480A2Q!#3o-I!#3o<MQ@P!#3o=K!$#/N!sT$!$#/C@KO2SADO2SAE!w''D!~v&F!w-1D!#3t%!$@4%A!wu$IO2SAJ!#3t%!sh$!s]&!#3t'D!#3t%!$pM%ALO2SAMO2SANO2SAOQ;!s`$AJ!s+$NQ;k!s/$E!#3O&E!#3t'FQAI!s+$M!sK$FQAF!sK'F!#3t-HQ<_QAL!#3tDGQAK!#3tcDQAD!#3t&D!#3t~!#3t];Y!#3i$P!#3i_P!#3inP!#3iTO!#3id!{T$Q!#3i,!s2$SAR!#3i+R!#3i5R!#3i?Q!#3iDQO!$#2>!sE$>@f0Q@L!#3i-K!#3i6!#^T&!$#2=!sJ&!#p\L@N!#3`ON!#3`G!~=$SO2SAT!vz'S!~b&U!v}1S!#3`%!#^A%AWO2SAXO2SA!$t2%!sh%!s]&!#3`'S!#3`%Z!s]&[O2SA\O2SA]O2SA^Q;!s`$AY!s+$]Q;k!s/$T!#3;&T!#3`'UQAX!s+$\!sK$UQAU!sK'U!#3`-WQ<_QA[!#3`DVQAZ!#3`cSQAS!#3`&S!#@V~!#@Vc1nO2SA_!#3k$`!#3k_`!#3kn`!#3kT^!#3kd!{_$a!#3k,!s2$SAb!#3k+b!#3k5b!#3k?a!#3kDa!#3k@a!#3k'O!#3k-N!#3k6O!#3kEOQ!#o+>ONQ:YQ:ZQ:aQ77!s2$[Q:`Q7;Q8<Q:^Q:_!s;$JQ:]Q6oQ!+@;%!%3?%:\Q:X!'[t,KQ1af5Q:MQ:X!'QQ+!sJ$!#p;;:M!#eG$AcO2SAd!#_?$!#ohA:M!#W5$AeO2SAfQ!#mc+Ag!s]BiO2SAhO2SAi!s]/j!s]B!y0$kO2SAl!s]/m!sZ>!||%!s'$o!sZ/pO2SAqO2SAr!#oU>AcQ1MQ@Sf2Q!#o2@!sO$!#o2C!v}%sO2SAt!{E's!#78%uQ!#f9-As!#o2$A!$7?%AwO2SAxO2SAy!#86%!sh$!s]&d!s],5gO2SAz!s]&{O2SA|O2SA}O2SA~Q;!s`$Ay!s+$}Q;k!s/$!&/d&A!&/d'AuQAx!s+$|!sK$uQAu!sK'u!#o2,AwQ;dQA{!#o2CAvQAz!#86csQA!&nQ&As!#o2~!#o2`:MO2SB0Q!#o#%B1!#86^B1!#o#mB1!#o#SA~!#86c!{_$B2!#86+!s2%SB3!#86'B3!#86'!{l+B3!#o#>B2!#o#CB2O!#o#%!#n`7!sE$@hf0QAd!#86,Ac!#865!#5l'!#mf/@jQ!#mE,!sJ&!#Qf6AgQAr!#3o=e!#E+N!sT$!#E+CAeO2SB4O2SB!#^\&B!#^\%B!#^\0B!#^\%B!#^\%B8O2SB9O2SB!#^\%!sh%B!#^\0B!#^\%B!#^\%B<O2SB=O2SB>O2SB?Q;!s`$B:!s+$>Q;k!s/$!#^\&B!#^\'B6QB9!s+$=!sK$6QB!#^\&B!#^\-B8Q<_QB!#^\DB7QB!#^\cB4QB!#^\&B!#^\~!#^\[B0Q!#l|%B@!#3i_@!#DymB@!#DySB!#^Qd!{T%A!#3i,!s2$SBB!#3i+B!#Dy4BB!#Dy>BA!#DyCBA!#Dy?!sE$>@f0QAf!#3i-e!#3i6f!#DyD!sJ&!#3i7jQAq!#3i=h!#3iOh!#3iGhO2SBCO2SBD!w''!$w|%BE!w-1!#bY$SB!&2$$SBGO2SBHO2SBI!#3i%!sh$!s]&!#3i'C!#3i%!+gP$SBKO2SBLO2SBMO2SBNQ;!s`$BI!s+$MQ;k!s/$D!#3D&D!#3i'EQBH!s+$L!sK$EQB!#^v&BE!#3i-GQ<_QBK!#3iDFQBJ!#3icCQBC!#3i&C!#3i~!#3i]!#k<%BO!#3i_O!#3inO!#3iTN!#3id!{T$P!#3i,!s2$SBQ!#3i+Q!#3i5Q!#3i?P!#3iDP!#3i@P!#3i'i!#3i-h!#3i6i!#3iEi!#3i<mQAp!#3i=k!#3iOk!#3iGkO2SBRO2SBS!w''!$wf%BT!w-1!#bY$SB!&4@%BVO2SBWO2SBX!#3i%!sh$!s]&!#3i'R!#3i%!$>5%BZO2SB[O2SB\O2SB]Q;!s`$BX!s+$\Q;k!s/$S!#3D&S!#3i'TQBW!s+$[!sK$TQB!#_#&BT!#3i-VQ<_QBZ!#3iDUQBY!#3icRQBR!#3i&R!#3i~!#3i]!#k<%B^!#3i_^!#3in^!#3iT]!#3id!{T$_!#3i,!s2$SB`!#3i+`!#3i5`!#3i?_!#3iD_!#3i@_!#3i'!&eE-Ak!#3i6l!#3iE!&dKRAn!#3`On!#3`GnO2SBaO2SBb!vz'!$w`%Bc!v}1a!#3`%d!sE&eO2SBfO2SBg!#3`%!sh$!s]&!#3`'a!#3`%h!s]&iO2SBjO2SB!xU$lQ;!s`$Bg!s+$kQ;k!s/$b!#3;&b!#3`'cQBf!s+$j!sK$cQBc!sK'c!#3`-eQ<_QBi!#3`DdQBh!#3`caQBa!#3`&a!#@K~!#@K^!#k1$Bm!#3`_m!#3`nm!#3`Tl!#3`d!{T$n!#3`,!,N@$Bo!#3`+o!#3`5o!#3`?n!#3`Dn!#3`@n!#3`'o!#3`-!&b;6!#fA'!#3`>oQ!#k1?!s$%3!s624i2Y4Kti!'0Z$YO7Q7jg03b:SBpQ6mQBpg03bhQ:AQ:BQ7CQ:D!%vV$Q7EO2i2Z1f!|$$Zg03dIQ3\!+wv$!{L|0!zG+!z,@0Q!'c|'5n!'ct,!y~<1jQ7uQ7pQ3\!sX%!'hi'O3Q:Eg03f3fLO1O6O6g03gbSBqQ1cQ:>Q:?Q!+_2+g03iISBrQ::O1!+_<4Q7EO3ei2[3EQM!vW$[i2\2HK!s2$\i2]2HR!s2$]i2^2M!#3}$^i2_2R!s2%_OMi2`3KN!tm%`i2a3P0'!s3$ai2b3HL!s3%bi2c5vals!s5%c!t0%!t&'d1!tM%di2e1!t@%!+|i,9ng03j!,E[,!+b[,9|f1g03l!,:~-4Q!v+23!v++nH!,#j-f2!v-+C!v-+!+/O-i2f2M'pB112fi2g2R!s2%geOPQ!w89Q6]!w-0?!s~$6nO3e!sX;BrQ6f!we2!s]-!w^%!vN/!wL%!wF,h2KN!vt$h!t137!tc'[O2f6!t++9!t+,i2i4SPhi!sf$ii2j4SPlo!s4$j!wj1k2P!xb%ki2l2HL!s2$l!w}%!wx%i2m4vals!s4$mi2n3fd!$E[$no").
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
      realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x20b5c) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) KA.

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)

End Pilot.
