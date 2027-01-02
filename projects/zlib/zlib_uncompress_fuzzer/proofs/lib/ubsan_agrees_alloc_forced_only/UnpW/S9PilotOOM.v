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
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Cases Require MmapBase.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk SimInv ExitSim ShapeAlg ShapeLaws Nodes MmapSim AllocSim FileSim AgentLib SpecConsts SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX LibKnowFrame. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9LibStdioCall. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import Spec LibWritev RefNodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9ExitBase S9StdioDefs S9Exit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9MemcpyBase S9Memcpy S9Startup S9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import Hoare MemSplit ArgvSpan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9PilotOOM_defs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require SymDriveKN.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9PilotOOM () := KReplay.lz_vm "#%+DI4ELinuxProcessSemantics?!s<25State7FdEntry00I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C!uY:5Riscv7Prelude5bvmap!swG1!ur<6option!v<45Logic2eq!vV>3nat00C!t%<lengthK!se@2!sEA1C89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only6SymRun7vals_evC9!t/s=SymExec2Sound4SX2S7regs_okC:!t;s4UnpW:S9PilotOOM5!s/$3ENV!uOu!t:$?!t:,_defs4srF0!uN~!uN07RC_a1_1!w{~!w{-know_okC!#3vI3Run<run_segments!v4u5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,!|[uRunCtx6rc_inp!t-|5rc_s!t,~rc_mb!|?~!|?/3knEC!#6k65proj1C56Stdlib6ZArith6BinInt1Z2leC!#;@O<sp_window_loC!#:{?;bv_unsigned!#8W73and00!tN\hiI!#<$<Z00!uk<6modulo!#<f=Z!#<A>1Z01!w2=!#9r<!#>P$2I!y$t8!#3m&3SX26ke!#@$$K!t6~!t6-1!t6~3SX25saddr!t5~!t5%4exp!t4~!t40!yrA3!tR~!tR,3K!#D<?5Instr5aluop!v4~!v4%!ya'5!t6~!t6/6!t6~!t6/7!t6~!t6/8!t6~!t6/4!#51A!#G~u8SymDrive6rz_run!#EV~!#EV-FUEL!t:~!t:/5STOPS!#H#~!#H#/cr!#8h~3SX29sym_state01I!#4z~!#4z&0!#<A~SX26s!#<A~!#<A,!t6&!vT~!vT$8sidecond!uH~!uH%7scripts!#V&=4bool00!#3AuPropExec7seg_rom!#P^~!#P^/model1g!uIu4Spec5t_die!t'z7msg_o!vJ~!vJ23fs0K!#[k:!yK>prod!~V~!~V%!#4w,!t9~!t9$!|7+0K!ujA!#WLu!~z2ym_execK!}gA!tV~!tV$5carry!t3~!t3$s_log!u`,5Lists7ListDef6Foral!uax!#[_58sc_denot!w?<!#e+&2!v4~!#9}$_regs!ul~!ul,9mem!um%!#A7y>S9LibStdioCall@stdio_call_sound!#F1}8blob!#g4x!uQ$;S9MainEntry6!t:$0!#\\~!#\\-srF!#]o~!#]o0!t9~!t904resG!x~whapeAlg6t_exit!#=Py9exit_code!#]278eq_transI!|v~!|v,9!|v%res00!~8~!~8-:!~8,!#6@C!#`M87f_equal!z,~!z,/7resG_eq!#A574Tru!#v`4!sB/0I4!#ce%9micromega:ZM!s1';!#cz$!u5$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Cy<uni!t\?4kind01K!tXL!sQ77EnvRing5PE!#`7%!stB3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker!#:W%!sX@=!sX0C!xO<4find!#l5@7Z_to_bv!#?\~SX26e!#A4$!t4~SX23env!#CWv!#4@65sc_wb!t:~!t:3p!{8E4!{8I!|&F!#sZ<3sub!#q2<of_nat!#:B;ind_r!#EQ~!#EQ'7u_small!#5r?1!#5TE5!vrI5!vrE7!#wN=t!w6=pow!y|~!y|-4sc_l!u=E3!ty=add!#UE8or!#Pa~!#3h$a!#K/$!u65;ZifyClasses7rew_iff!#<i2Peano2le!#:`7!sg/5mkrel!uy34Znat5Nat2Z6inj_le!sH>9is_nonneg!vh<>pow_po!sND:pow!sJ&!{1F8!wI~!wI%_base!t4~3SX25a_off!#H6t9!#O@&X>!#:K$_add_litI!{9;0!#8L~!#8L0sp!~b~!~b2s!$':P9TASK_SIZE!#fd}3rdn!#c<~!#c<-;!#dT%_img!y}~X8kimg_rdn!#3y'!#]8$4List9nth_error!um~!um06fds1_2!xkRfd_lookup!s^Q5m_fds!|N~!|N2fdK!$I9X1!wE~!wE1m1_rdr!veQ@m_channel_reade!seR8m_halted!xcRm_vm_lazy!|,whapeLaws>!#YG$_has_nil!$NAP5even!$JH>3app!#aT}9junk_vals!tP23Nat3add!#3_~@!tK+_!$L~$!#3g6:!sA%_!u~x!tZ,=!$Lb%_app_lC!#BU8!#C<B;!#C<%_rev!#BYCtK!#`s|8realizes!$5x<!$Hq66config!$/iw!#;h&4mkst!#<p~fx0!#dm~t_em!#dm{1W!#XT@6bv_an!#5]Q4m_f!#:az6S9Exit:ref!#5\$Z!#?p~8know_nth!#le~!#le0G!#U\~!#U\'9!$::$_ok!$#m9x!#e\92ex!#~Tv!v+$;S9StdioDefs;!#lF%mmon!#Jn{:!yc%Base:file_clean!uT~!uT'>stdout_pending0!$+;83and!$Dtv!w3A!#W6~!#|V$r_getK!$f`C!#8c~4getr!t-u!$cV&reg_val!#65J>Riscv!sE+8store_ok!#51~<kwr_!t7+!z=76!#bv$!u;Z@word_to_le_bytes!#E'~kread_rdn!$Ok~!$Ok'7!$2CA2!ua~5!ua$!#8r~!#8r'4flat!zA~X;!#bx$_lit0!#3{~SX27ext!}H$!t5~SX22ev!#B-@C!#s\%_!$`s,!#45{=!uk&_zx_id!#d6E3C!#9b~!#9b$5atx_U!t7~!t70R!#4lJ2Fs2Fs!#I>}4t_eq!|\w!#Um&<exit_leaf_eq!#Z;~!#Z;-5m1_fsI!#Pg~!#Pg&!#3%~3SX24s_pc!#i/~!#i/1r!t:~!t:2kn!t:~!t:-6sc_ret".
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
Tactic Notation "run_block" constr(scr) constr(NX) := OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveKN.run_block_gen_kn FUEL STOPS scr NX false.
Tactic Notation "run_block_keep" constr(scr) constr(NX) := OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveKN.run_block_gen_kn FUEL STOPS scr NX true.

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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1ad80) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) (model1g fd3)) (t_die msg_oom fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9PilotOOM ()) [] "#1,Cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2g0000S10g000hS11g001HS12g001kS13g002IS14Q!s%1g002nS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g003SQ!sw$4?S1>!sn$!sf&?O1S1@Q1<O2S1AQ1<g004dS1BQ12Q13Q!t&%CO1S1DO1pB1!u&$Eg005FS1Fg005`S1Gg006?S1HQ1<f2O2g006_S1IQ!s%~!s%~!s%Dg007>S1J!vb%KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1!s$7S1R!s?9!sC%S!s95T!s73UO1S1V!sO3!s$;S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O3Q1F!xk%7]S1]f3Q1JO2p,3sp0O3g009>S1^g00:kS1_f4O1g00<WS1`g00>CS1aO1f3!sP$@3S1bg00A`g00BYg00DjQ1a!sX$FJ!s0'Gi!s0$O4S1cQ1_f5O1f3g00IHS1d!sA&g00K3S1eg00KNS1fg00Kjg00LeS1gQ1;!tm&2S1hO2S1ig00MOS1jQ1fQ1hg00MjO2S1kQ!zf$NeS1lg00OC!sC%OcS1mQ!|E%n!zq$PAS1oO3S1pO2S1qp,4HvspO3Q1iQ1eQ1kQ1pg00P_!s7$!sF,O3Q1kg00Q:S1rg00QZS1sg00SBS1tg00TjS1ug00VQS1vQ1oO1Q1m!~1->Q!}J&4!s/1>!s/'!}:$wO1S1x!x8%yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20!xe-2S21Q1QQ1v!tB7>!t?:!s;/6O1S22O1S23O1S24O1S2!#3C$2!sA$7!yw+28O1S29!z302:O1S2;O3S2<Q1rQ1sQ1tQ1uQ!v$84Q!u3/S2=O2S2>Q1QQ!si%?!siG14Q!u~%@O!u~0A!u~'oO1O3S2B!ssE!vD2{!td%C!s,%D!tx/EO2S2F!t02G!t0H!s+%}O1S2HO1S2I!s~/JO2S2K!ux,L!u'Q|!sp,M!s1,NO2S2OQ1M!y,'>!s%~!s%~!s%%!zK&PO1S2QO1S2!#6W%S2!#6C'S2!#6;'S2U!s1'!s5%!#6?7S2W!s=7!s$GS2X!s51YO3S2Z!w~/g00X7S2[Q1JO1g00Y]S2\!x0,!u7,]!zx%^!}x7!s%8!||$_O1S2`O1S2a!so'b!t],cO1S2dO1S2eO3!yd0!t_&Q!tZ/14Q!vs%f!sd%gO1S2h!te%i!te-!wN'O1S2j!s~G!{_$!w{%k!tk,l!t$%m!ug9!}%1nO1S2o!u:JkO1S2pO1S2qO1S2rO1S2s!t;%t!u=0!#5A$uO1S2vO1S2w!uCJ!~#+!zM&xO1S2yO1S2zO1S2{O1S2|O1S2}!tD%~!~2$w!u5JyO1S30!t$$3!s'$2!sl$33!u2-!tG%34!wDMxO1S35O1S36!sb%7O1S38!t%%9!wJ4!#:C92!#3k'!s$1S3:O1S3;!v_M?O1S3<O1S3=O1S3>!sl%?!t^%@!vO$eO3S3A!vRG!so%BO1S3CO1S3DO1S3E!sr%F!sr$jO3S3G!vKJ!tk%HO1S3IO1S3!#D&$3K!sw%LQ1Qg00Z;S3Mg00[aS3N!ss+!vc&9O1S3OO1O3S3PO3S3Q!u=H!tA$RO1S3SO1S3TO1S3U!tD%V!u=$[Q1KO1S3WO3S3X!szD2u!we'Y!sl%Z!xW1!y]&[O1S3\O3S3]!syA24O1S3^O1S3_!sw%`Q1QQ!sb%a!t]B!#@^$3b!s_%c!z1:!s+2!s/'!v4%dO1S3e!z71f!s51gO3S3h!#<$A>!{>-!s8/!t?-2p!sv%i!t#'jO1S3kO1S3l!s7%m!s,%n!tL+2S3o!#<W+3!v{&pO3S3q!v:>2l!sd'r!v2,2bO1S3sO1S3tO3S3u!v{A!tu%S3v!so%w!#9;<!vx41>Q30O1S3x!ve/y!s3,!s9'zO3S3{!|QG2zO1S3!#31+2!t]@!wP-!#E7+!s$43S3}!vc?}!t8,2YO3S3~!txD!uh-!tp8!zO84Q26O1S4!#7G$4!sg&S42O1S43!u#,S44O1S45O3S46!tY>3!s_$7!tR>!v>-4!t#$8O1S49!t3%:!t@/;O1S4<O3S4=!wmG3!u?$>!u{1!~&$4?!u$?!tN$@!sW+tO3S4A!#6YI35O1S4BO1S4C!u,'D!us8>!uy1!s5-!u%-!s$53S4E!~\B!t'-2!uB$F!sh/S4G!y]-4H!ss%g00\MS4I!uQ$[O1S4JQ3sO2S4K!sG+^5S4LQ4JQ!#CBD!s%/>Q2!yN+S4MO!uN91S4N!t#T1!v]-!#DF+!s$D3S4O!vbH>Q!{^%PO1S4!#XK+2Q1MQ34O3S4R!snE4Q4P!tK,S4S!wE&[Q1!s~$TO3S4U!yvE4Q!yn%VO1S4WO1S4XO1S4Y!yt'!so%Z!|$H=O1S4[!t`'\!#3`'[Q1OO1S4]O3S4^!|3??O1S4_!tJ+!}L$`!tJH!u;$a!vk/!|$'3D!we'b!tI?EO1S4c!u&+eO3S4d!tIHIO1S4e!tI1!#4q$f!t??KO1S4g!tz2!#S@$4hO3S4i!tLA3eO1S4jO1S4k!#8}@!{<13!yL+!s$43S4l!u%?bO1S4mO1S4nO2S4o!u`$!xD$p!#4xG8O1S4q!t;%S4r!u+/!#Ug$4s!sn;2`!sT6t!sT;!{'%uO2S4v!x=,w!t'<g!t'6x!sT<!u/7y!sT;31!sT6z!u/<W!sT6!#>};3!#8S'3PO3S4|!sO<T!y88!#8p01>Q4k!y-;!#?,;3^!tR+\O3S4!#?$<:!sO+MQ!#Is47O1S50O1S51O3O3S52!wF<q!{U>!#?_-!s8'4CO1S53!uQ8!uU%54!t;&!#:J%!tf$nO2S55!s?'L!s?,!#9FO!s%U!#Yv0!s$WS56!tt~!tt&c!tD5!#E_1S58O1S59!sO3!s$3S5:O3S5;!w1%g00_]S5<!yU3>!t\=>!s54!#5@$>!tHCO1S5=O1S5>O2S5?Q1mQ!s6%@O2S5!#B}81o!{U-5B!sJ850!#9=%[Q1I!s9$!y}%C!sx9n!sx&WO3S5D!sJ9mQ4B!~z55E!z^1LO1S5FQ!xnl>Q57!vaC!s$3S5GO3S5H!th1MO1S5IQ56Q!sE%J!x\+aES5KQ5?Q5@Q1uQ5F!w%$S5L!uk$7O1O4S5M!st&!sP0I!wS&nO4S5N!}y,5F!wH$S5O!s:-I!s:&P!v~,5L!#3L+!#:6%3S5!#Vt05F!wf+!#=:%SO1S5R!sR%S!sR33O!sR0d!s{'T!s{4mQ4V!#><1!y>+U!sT61:O1S5V!sW/!#?\%3S5W!sW6!#8C+4hO3S5X!tQ7!#9f/mQ!#Ay%3S5Y!sT62rO1S5Z!u&0>!sW'[!sW7_O1S5\!t00[!sW']!u&7!sW$^!sW0!t0+_!sW7U!u7/n!sO%`!sO7E!u`12x!s}'a!sT7?!#:K'tO3S5b!vZ7X!#9~1w!sx'c!sx78!x[27!sT'd!sT72!sT'2jO3S5e!v{7}!#;N=!}u'2a!}Q/!s$&3S5f!sw7s!sw26O1S5g!sW%h!sW7l!vr2qO1S5i!sW%j!sW7h!t02?!t^'k!sT7]!vQ2HO1S5l!sW%m!sW7`O1S5!}d02P!t0'o!x17!#CQ55p!sO7m!sO'5!sJ$q!sJ6!w=/!xz&1S5r!s/$!t23s!sf93_!sT1mQ22!u6't!te7M!xqD!#;V,1>Q3S!x}6!s$'3S5u!tf:Y!tf33<!sY'v!sY:U!sY,3pO3S5w!u77!#Lo12y!s}'x!sT7c!sT2k!sT'y!sT7_!u%2=!sT'z!sT7\!wm6{!sO7Y!s}26!s}'|!sT7!#Hq'5IO3S5}!sJ7@!uM2R!sx'!#Gs0!#:a%Q!#TE&60!sE&!#Ac$1!#U~8!s%2!{0$!s$52Q!#>oC3v!s`81O2S61!tX%g00bmS62Q2dQ2EO!#I9&6!t+2>Q!$#a-Q2=!sP<4Q!#~+-Q2J!sP>1>Q2H!tg/Q2N!sU9>Q!#~'+!un7!#M-1!zR$S63!s,%4!t/,S6!#h}$66!t63>Q!sA%!t+=!#`g$j!ss/!#BH-!#Ll0!xI8>Q!sX/S68!yZ+68O1!#s[1!sh7!#kL+S69O2S6:Q1MQ2[Q1NO1S6!#tF+!v[2!s+%3!y_0!u_<!#lg$O1S6<O!uU5!y05!sM/!zR=>Q3kO1S6=O1S6!#u]$6?!t-I?!t-A>Q6>O1S6!$/B-1S6A!wX:!s?%!#XU$!zX?!sv3B!uR:>Q6=!sJ'CO!uGH!sM-!sB31!#cT0!z9/25O1S6D!td1E!s5/!tD>!sz'!sW'S6!#g4'Q4;!vI:!s?%!vIC!t%$49O1S6GO1S6!~0-!up4H!ty=!#W~06G!tv'I!sq7!tH/8O1S6JO1S6KO1S6L!t1,S6M!xs;!s?$QQ5F!uP<>Q!sq/!y77K!uC-!w@@!sU%!tq$!}^$O!s~;>Q!sB/S6P!u5;!s?$!#Fi$!{&@N!tq/!sG3!#q~-!u5/44Q!#hl$!#3Q6!#iv+Q!#mX$!tL=4FO1S6!$Cs,Q4!#8,+4LQ6;!s[$5!th%2VO1S6RO3S6S!s|-oQ3sO2g00dUS6TQ1sO1O3!s$OS6U!sKE!s$~!s$&S6V!sKE!s$]Q11!v:$g00e5S6WQ1cg00fWS6Xg00hCS6Yg00j0S6Z!|X9!#{Q2S6[Q1`Q1aO1Q!$EU%Q1\g00k\S6\Q!#4e5!#4h-!s/$2{!sy1!t'/]Q1rg00mGS6^Q2[Q1TO1Q1rQ6^Q3;!s/'!#bT24uO1O3S6_!sG&!#Gi>4!#JI$!tI6`!sd,6BO1S6a!su7!#6q$!$:V/!s^-]!s4+2[Q1U!u2,4!s='w!s/'o!t{@!#5L01:!u%7O1S6bO1S6c!t'4!vI'2Y!t4-o!ty/!s42!tP%>Q!$$E+!u#<2j!s/'e!t'J!s4W2[Q1W!s40X!s40Y!s40ZO1Q6TQ6^!~dS!s$5!z?%nmS6dg010US6eQ!$J7$2!#A~%6dQ6eQ!$H;+!s:-!$G_0!s?-F!s?;K!sl6OQ1MQ2Y!s:0^Q!#od%!s:-iQ!#VU%!s:-m!s:$o!s:0t!s:$w!s:0~!s:5!$;i$!$;\&!s:&9!s:$!tn0!$9V+!s:-F!tZ53LQ!#o7%!s:-VQ!#dN%!s:-ZQ!#e\%!s:-`!s:6c!s:$g!s:0oQ1MQ3p!s:0rQ!#;J,!s:&w!s:$zO3!y>$d!y>SQ!#9p$!$0S'!$0-'!$-\'!$,K'!$+l'!$+D'!$&q'!$&,&Q!$%m&Q!$#P'!#~i'!#~&'!#}B'!#|X'!#|0'!#{G'!#zw'!#z@'!#yc'!#xO'!#wy'!#w:'!#vm-!$GX+o!#K10!$F2+!s?3m!xm/!s:&!yy$4h!s:0~Q!#Wu2!#F70!s%%!#F80!s$-!sq-!zX%!t,1!zX%45!s:+!#xd-!za%!#6Y2!#Gj047!tE@!$@}'!$?c'!$>p'!$=~'!$=K-!$=%5!#7t64j!tD8!tF,!#zM'!#z$'!#y['!#y6'!#xn'!#wt'!#wT'!#vl'!#u`'!#uP'!#qN&Q!#ov'!#o['!#o6'!#ns'!#nN'!#lm'!#lW&Q!#l1+!#kp&!#ke'!#kZ'!#kB'!#jw'!#jW'!#j2'!#ib'!#iG'!#hz'!#hR'!#h&'!#gZ'!#g:'!#fm'!#fR'!#f,'!#e`'!#eE'!#dU'!#d,'!#c]'!#c8'!#bh'!#b@'!#ax'!#a]'!#`~'!#`T'!#_P'!#^~'!#^^'!#^9'!#]l'!#]G'!#]#'!#\Z'!#\?'!#[r'!#[\'!#Z3&Q!#Z-$66O2Q!#F<~!#F<L!s$eQ1\O5S6fQ6Tg012=S6gO1g013g!s8%5PS6h!#=t+!s-$h!#Cu$if0!s5$g!s=,Q1_f9O1f7g0160Q1cO1S6jf8g017SS6kf:!t'$9Cg01:`S6lg01<?S6mO2S6ng01=kS6og01>ES6pQ6pg01>eS6qQ11!t7$O2S6rg01@PS6sO2S6tg01B9S6uQ6rQ6sQ6uQ!sT,Q!uN$!s_%4Q6iO4S6vO2Q1FQ!s_%YS6wQ1cQ6Xg01DAS6xQ6YQ6ZQ6\Q!#H7,!#:Q%!#H?,O5!t#+7Q6vO3dQ6oQ!u%$!#Ii&!u%/y!s3$!$W3$6z!ts$!s9+Q6u!sY3!vw,O4!w8+4S6{O2S6|!u5$zg01DaS6}g01FFS6~Q6fO1S70!ts+!wp+Q6{O3df4f3g01GkS71Q6gg01HLS72Q1cf7!w}&O3O2S73Q73Q6oQ1BQ1<O1S74g01J:S75!s6&6O2S77!sI$1!uf$<!$qK$78O1S79Q6TQ!s1%:O2S7;Q1AQ1EQ1^Q1_f;!xn$J\S7<!u#$f1O3Q1bQ!$jy$<O1f1f3O4Q1FQ1Ef2g01LBS7=Q1_f=O1f;Q70O3O3g01N1Q1af>g01Ohg01QLp,3a0sp,4pathO2O1S7>g01S6S7?!$l:%1TaS7@!s3$f4f3Q6kf?!s>$VLS7A!vU+1DO1S7BQ!z]$X8S7Cg01YZQ3[O1S7DQ!zm$7Ef2f1g01[;Q1Bg01[YS7F!st$]KS7GQ1aQ!$sl$>O2S7HQ!tT&Q!tO&O4Q!sK&\!sA5g01_<S7IQ7FQ!tg&O2g01_^Q1GQ1BQ7FO1Q1G!si%f0!sh5i201npB0120Q7HQ1\f;O6g01`;!sG%6g01ajS7Jg01bFS7KQ1l!~P%bbS7L!zJ%7L!uF$cNQ1lf1O2S7Mg01clS7NQ1l!sB$dJS7Og01dnS7P!s;'eYS7Qg01f8S7RQ7Rg01fXS7Sg01g8S7TQ1lg01gcQ1lQ15O2S7Ug01hFS7VQ7U!uu$hmS7WO7g01iMQ!t$&Q7SO2S7Xg01iof0f2!}&$hQ6x!~2&hg01jaf0f2O2Q6xO3dg01kM!t5$of1O3O4S7Yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!vk$4!sr$ff0f0O2pB1124f0Q1gQ1;g01klS7ZQ1;Q2!{a$[O2S7\O1S7]i257__arith!s|$5i267liafas!t5%6Q1f!sn+lRS7^g01n8S7_Q1]f>O1Q7!y^$`Q2;O2O2S7aQ7aO2e!s^+Q7^Q7`g01o]!yJ+1!sQ%b!sH121I!sH3cO2eQ7JQ!xv'Q!xq/Q7MQ!x`&Q7O!wT,QQ!xL$Q7SQ!xB&235S7dQ1lQ7UQ7UO3g023XS7eg024?S7f!wQ%O2S7gO4Q7WO7Q7XQ7Y!wR%!wF%!w=%!w5-F!t&%4bS7h!w@%Q1oO3!wE%Q7]!vp%!ve'F!tM$hQ!v?&!sQ$e!s=-cQ7bO2g025?S7i!}Z$DQ7BO2S7jO1S7kO3eg025_S7lQ1lQ2v!tS+f0Q2vO3i271z!tn$!#5\$lQ2vO2!w&'!xo%v!vv%mg026=S7nQ2v!v~&!v{2g027jS7o!vr&!|g'28HS7p!w29!wI>Q7gQ7VQ!w/%2vO2S7q!w/+!s^@qg028lS7rg029SS7s!s<$!sn$3!{/$tQ1;O3S7u!sv&!x%=Q!$zw%o!tP$g02:6S7vQ2vg02:RS7wQ3[Q5VO2S7x!vE%yf0!x307yeO2S7zO!x>'!z~-Q2w!s[%{!wS$e!sH5g02:o!{H3|Q!x[+6lO2S7}O1S7~O3e!w^9Q!wY2!{`C<ZS80!wH'qO3!wM$!vc%tQ13Q2fO1O3!{[BQ1fg02==S81!v]'Q!vM%1m!sh%2S82O2!vM21fQ81Q7kQ7~O2Q82O2eg02=ZS83Q1f!{p$h!va06_O2S84O2S85Q5ZO2S86O2!sn$5!|D%7lQ1<g02>4S87Q7`Q4vO2S88Q1<!#3x0_Q1]f?!#4N&89!#4N%!t@+f0O2S8:!t4&;O2i281b!|L$8!t4%!%%S$!t#&7\!tz-!|Y$81Q8:Q4uO2!s~$!sn%<O2!si-lQ81Q1h!sK$S8=!x}$!sq&f0!sX&>!sX&7!sX&2:!sM%f0Q7hQ8=!sM&?!sM'g02?Zg02@AS8@!yO%!#?B'S8A!%0VR!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%a\!%%U+S8BO1S8CO1S8!%+_'S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8!%Go0!sr-LO1S8MO1S8NO1S8OO1S8P!sA%!&az9!sd/R!sIC!s$,S8S!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$hS8T!%_^$7iQ8AO1S8UQ1mQ2TO1S8VO2S8Wg02@[S8XQ1GQ1lQ8@Q7i!%a^$A@S8YQ8AQ8U!%hV%8UO2Q8TQ8V!s7'VO2O<p,5HplenO4Q!sv$Ab!t;$!%e{%8UO2g02BG!%bF%3BO1S8ZO2Q7vQ1oQ3[!tq%1oQ!s<-!%bu$8ZO2S8[O2!'jN$!s+%!sS&3[O2S8\Q7Kg02Bo!sU%f1O3pB0000i292HapB0129Q!sM$!t3'!su/129Q7Ji2:6__sat!%d\$:i2;!s6%!%df$;i2<4cstr!s4$<i2=6!uf$!%dT$=S8]!%o?Cg02CSS8^!%k8UfQ1lQ56O2Q!%tm%Q7WO7S8_Q75Q7R!%gaA!%kr&:O2S8`!si$d!x$$!%gs$U!sF&4uO2O3S8a!t>'Z!s6%b!%kT&8!%pWEfQ56!%ef$cQ1fQ2:Q7hQ81f1!t,$!%d0%d!wD04f0Q1hf9O2S8e!%hC$i2>;!%ti%_de!%v3$>Q7\Q7n!sy$!%jlH!%oB[8`!%o7G8`Q7rQ!%nlP:!{D%2:Q!%nW%8f!%k018feO2S8gO6!%hr0=!sU%hQ7nQ8=Q!z/FQ!z&XU!%r<+5!yH$i!z,+j!z,+!t$:!zO/!wD]a!wDIa!wD2O8!z`If0!uO&k!zm&1O2S8l!wk,81f2!%lW%m!wu%8m!wu&!#42-!z{/8f9O3!x5->O2S8nO6Q1]f>Q1JO2S8of:O6!%p;3!%n?&!%sc0D7S8pQ4v!%sa$g02E]S8q!s7+!|X+r!%}5%!sy/88!sE+sO2eQ84g02GBS8tQ7`!&Rs'4uO3S8uO6O3g02HmS8v!so$c!%r#1g02IG!%u@18w!t-&x!%r0%wQ7bO2!t;$3!s7$!uF0Q6cO2S8yO2S8zQ7{O2S8{Q!%rm,8z!%rm&Q!%r]'!si/89!si$!%{G+!s9$!%wK$O2Q8;!%qa/!%rL0!sn,!w0$6bO2S8|O2S8}Q7mO2S8~Q!%rJ4!%r?&8~Q!%r536b!sC'1f0!sj%90Q!%r5+Q!%}k/!tP$6bf0O2S91!sM/!}x^!#8GJ!#80%!~'$!up$92Q7qO3S93!|x$!#8%N!#7w$!uC$!%~5$94Q!#7p2Q!#7g&!#7X&mQ7zO6Q8}Q7nQ6b!#7`~gQ7VQ92!#3BG92!#7`S6b!~i%6b!#7`&95!#7`195eO2S96O6Q8hQ!~]$!~S,8{Q!}d+8{Q!}Q'Q!}9%Q!}4%!~f4K3!}1/S97O2S98Q7|O2S99Q!}7-98!}7%!zb290!t}$!zX991!sC0!&$2cQ!ym%!vv+!&#j=Q94!tJ$!&&t2!yG,!vf$!vK%7x!vW&99!s2&!%|O2g02L^S9:!uCo!#Aa$!#;E'!uC?2:Q5:!&%j62:Q9:!u#$\Q!#=i$fQ7a!s:&!#6m$!sF&!w}4!uC/!w}4!u`q!~l&i!w}I!u`994!u@'!x18!uh+99!s2&!&CF%1!&@Z$9;O1S9<Q7IQ9;!&5B$9=!&;z$9<g02MVS9>Q1cf3!#7o%7!}F$jO4Q9=O3!v_$9<Q!sJ$Q1<Q75!s~$!#I~$Q8|Q1RO4Q9<!sw%f0!t7&6lO2S9?O3i2?1o!vp$?g02O5!&@:$!tA'!sf&g02Pi!&D7%>O1f3!&@[&Q8Q!'%=$!x0$Rf1!uT'sO1g02RNS9@Q1s!sU-O3O2!x%g!#IQ%d!#J9$!#5U,!zk>d!#8Z%A!#4n2Ae!~cn!tg%EO2!ylI2E!&3:96bQ7iQ1RO1O2!sL$eO=!&6s$!x^'f3Q8yQ7}O4Q9?!&6m%!sB-97!sB-g02Rlf?O1Q1F!wh$0!wh$T[S9Bg02USS9C!&HC%O1!z%%g02V!#A8/S9DO2Q7IQ10g02X3S9EQ9DO1O2!t/%Xk!t/'6hg02ZZS9F!sz,6x!zm$7Q1FQ74g02[YS9G!tB-6!sF$;!sF$9g02\PS9H!sF-:!t4%]HQ!&I_%Q7C!s1%Q6Tg02_3O1!u|$!&LC&7_Q1]g02_iS9IQ1<f@g02`FS9Jf1O1O3O!&5p%9KQ1!&jN'\O1S9L!s7&!&pg'!&pO'!&or'!&oj'2[Q8BO1S9M!s7-CO1S9N!s7-!~J$O!s}'!&oZ4w!sR-EO1S9P!s7-FO1S9Q!s7-GO1S9R!s7-HO1S9S!s7-IO1S9T!s7-JO1S9U!s7-KO1S9V!tN4!&o2~!&o278L!s40M!s40N!s40O!&o2DS9W!sA;!s$3S9X!&RB,!yC$Q!y>%AQ9Jf2!y90Yf!&\X&!+8N'!+9B'!+5f'!+7t'!+6s'!+1%'!+#U'!&dkO!'yf'!'x6'!'wV'!'v/'!&k?~!&k?t!&}jlS9ZO4!ww&BQ9Jf!~]$Q1=Q7lQ1Gg02akS9[!&U@%CO2S9\!s3%Q9Jf4!#5#$]O2Q1GQ1FQ1Gf0Q8PO!#Ip$0!sk%Q1S!sE+Q!sr+DO2S9^f0O2!sW6\!sW/f0Q1S!sM16oQ1GQ8PO2Q9\f@O6Q9]g02bB!ta$6!tp'!uM$C!tx'3O2g02co!s;2!&HQ$G!te&!t^'!#P`%1]fDQ1JO2!s3$F!sH$!+Gr&!#O[$f@!{Y,DQ9Jf5!v`%J!t<$dN!s;+Q1J!uU/g02f8S9_Q1J!&Sr$!uv%J!#bm$fPS9`Q!sD$Q1\!#c['1m!'6M$9aO2S9bQ!#eL'9_Q7iQ7vg02g;!s[$o!#e8%!'W_$\Q9a!s7&9aO2O<!#>wagQ7r!#=<%!sv$!#=<A9b!#=4&O4!#>n&^fAO6O4!wF&!w1$1Q!+Kr-Q9ZQ!&ao&6W!&cM$!&cE%3:Q9XQ9ZQ8PQ!'+D5!&q<-@!#iK59!'$`&!#:B'!&sM4!+-80!sM&!'+I32\!'Vy$9dO1O3S9!#85&!#;$4!#:x'!#:p'!#:h+\!s/<!#:`'!#:X'!#:P'!#:H'!#:@'!#:8'!#:0'3W!s/'PQ!#7zN!&g}$dO1!w&%O5S9gQ!&j&'!&j793O1f6Q6jf7Q6kfGO1Q7EQ6oQ6tQ!&i59!s{,!&i5&9h!&i5&Q!&i0&Q!&i'-!xg%!tk2!sk+7Q9hO3dQ!&gj&Q6}Q6~Q9gO1S9iQ9ZQ!&g[25f4Q71Q6gQ!&gQ$6!u?&O3O2S9jQ9jQ77Q!&fc15O1Q7<!s}$!&f^06!&f^2Q!&fY$7O1f:Q9iO3O3g02g]Q1cg02iCS9kg02j8S9lg02kXS9mf4!#Kj%9cO2f3Q6jO5Q6kfL!&dQ$2m7S9ng02nYQ!'9|&!#L_$oQ7Cg0302!#]F+3[O2S9p!s4&1mQ2S!#E?$S9qg030W!t#'1S9r!&R4$Eg031JQ1a!&gg&LO1Q9pQ7Bg0333!u_&8!+U:$34XS9s!#K\%RQ6S!#L&/Q!#K}$!sG,O3O2O8g036C!sn/Q6SO4g0382S9t!&k4$g038LS9u!s4%Q9uQ1lQ1lQ!s80!s/$1jg038fS9vQ1af:f9!u-$9pf2f1f0O9Q1j!#GR$Q!#GM$R!#GM'!s@'9Q!#GG$R!#GG'Q8v!sC&9;Q7BQ7BO3S9w!tL5g03:WS9xQ1af;!&}/9!#4='z!#4'&!':P29z!ty$5i2@3rp!&e^$@O2i2A3w!s5&A!wc$!u}0!v-:!v@:<DS9{Q1af?f5f4f3!v=%Q7B!v@+!#L=%Q9BQ!#L3$XO!#L3'!z$'O2S9|!#L+&Q9EQ9|!s;%}O3!#Kx$Q!#Ks$!sb%6x!x`$2i2B3ca!&kt$B!#;1%!uW$C5bufs!&bI$CO2i2D4bufp!s6$DO2i2E2w!s4%EO2i2F2w!&YO$F!#f:$!t&%G3rp!sz%GO2i2H3w!s5&HO2i2I3tid!s5$IO2i2J2t!sw%JO2i2K2s!s4%K!#Un&hQ1hQ5\O2S9~O2S:0Q!zQ'!zCAQ!z>%9f8Q:0!z?@Q!z?<Q!z?3!z17Q!z+%:Q!yL'!vl'!y>fQ!y9%>!y9LW!u$$!y%$!xq4W!xq0!xj3!xa'!xY'!xS'!xM3!xF'!x?'!x8'!x2%!#k]&BO2S:1!wq$!whC8f7Q:0Q:1!wi>P!wi<P!wiN9!wi~=!wiLV!wi>V!wi~!#hY%1]f9Q1NO2O2S:2!|[1!w_17f6!w_+!sc,;!sc$S:3O2S:4!wu9O!wu<O!wuN8!wu~<!wuLU!wu>U!wuvQ7[!w[,!wR+6f5!wR6:!x7+5Q7[!wP7N!wP<N!wPN7!wP~;!wPLT!wP>T!wPn!#<P&oO2S:6g03>8S:7!wO&5f4!wO,:2Q7[Q:6!w>5M!w>+S:8!wA3M!wA+S:9!wDE6!wD:S::O2S:;O2S:<!wMc:!wMLS!wM>S!wM`S:=O2S:>O2S:?O2g03>S!w:<!#Ue%7^!'2i%g03@DS:@Q9fg03AjS:AQ1@Q3[Q7JO3S:B!zk$1!#V2'Q:!#V/'S:C!st&8!'3_&Q!+0N,9dO2S:DO2S:EQ!sQ'!$#{,F!tV$!&s@,9d!t:$!t/,Q6oQ1<Q:0O2!#6~%JO2f7!#So'!$+d4!tT&8pQ:!#hX$2Q8q!s2,:0!&y}&<Q:E!s5&!s],9eO2Q8t!s5'!u?-3O6g03BMS:Ff5Q:B!w+$CmS:G!sb+f!s?$f3O5O!w'4Q!v~$Q!vy%5g!vy&H!vy41!up31!#PS$!sr06aO2!sQ$eQ!t\%HO2Q!tW3H!tWGl!tW&I!tW39p!tW29p!tW63\O2!sQ$!tW'I!tW6I!tW-lQ9~!|s$fQ1mQ59O1S:J!&xI%^O2S:K!{;&!$+D~!$+D'!#[;$:JO2S:L!$=e+!'/<+!$7c$\O2O3S:M!s6'!tw$NO3S:O!$+eS!ud$Q7hf1!#Hi$:P!sv$O!$=^5GO2!#rd,>!{I&:0O2S:QQ7nQ9~!vC`!$9{~!$9{+:M!$,_G:M!$9{W8kQ!$9g-7hf2!vv&R!#bG$:R!$9gAFfG!$9g3:S!zm28k!zSfj!zSI:M!$#j/!u|J1fQ:PQ5:!y_7F!y_2:QQ!uX4!#wJ%3ENS:TQ1cf5!#6Z%:KO2Q8SO4Q6x!~q&7g03FN!#XE%9O1f4!#Xg'1V!#62'5>Q5@Q4nQ8S!'=T$!#YA81V!#~@p5!x/$!$BZ,4nO2S:V!#|kE5>!sS$!$0X2!$/ge0!xG$VQ:N!'33$!s7&!#3h'@O2!'36FQ81Q4nQ5^O2Q8!w$&O2S:W!#~p94nQ7iQ8SO1O2Q:WO2eO>!#?\%!xS%4!#=N,4o!xW/g03H7S:XQ1<!#GV%!#mO+!se+6!'1m0n!#<\$!yB08!#mz&f8!#=K$!sc+5!#=S,h!wl&Y!sf/!|{H!$=LFUQ:VO3Q7eQ!#7W'!$F]EF!sh$1f0!tj$!#7\%0Q5\O2!#7Y$3!|r-O1!|p0!sc%:YQ7hQ9~!#9$%ZO3Q:X!s?&!}%'!v'&8!v'%!#qi$!|{1f1Q:Zf0O6i2L1H!t/$Li2M3H!'D|%M!s+%!~426BQ!#<U'3KO1S:[!#qQ'7!||m:[!$SQ%!$AP$BO2S:\!{/F:[!sS$!zt3!#;$$1O2S:]Q7nQ6B!$@w~!#:>$\!#:>H\!$@wTB!$@w%B!$@w&:^!ug2:^eO2S:_!w}4f0Q:J!wuo:\!uc$L!wbF6B!tJ$!ty3]Q!tv$!$S5^!wkW!yo$!#f2+:!$Ym$U!w{H!$T1-6R!#x%'S:aO7!#@icr!tTOr!u?,58O1S:b!t\+!$[VI!yl%!u~%!'M,$ff0!uL$S:cO2Q1j!#|F$f1!z4$f1Q!t2$!#>M2:4f2!#>M1!z80!$8?,!#7G&7hf0!~G$O2Q1MO4!$>0$g03HSS:dQ1M!#>h&5!#Ud%!#>d+I[S:e!#>g-f6!$1f'69Q1Mg03K@g03LfS:fQ1JQ1MQ6;O4S:g!#>s'6^O1Q7IQ6^Q:gO2S:!#vV%!sA&g03MFS:i!#uI%!t+/O5Q:hO3d!|O&9`Q8@Q1!+[b$Q1M!vc$!#t$'5!t&$jQ!$f<3Q8Y!s[,!sS&!$#v%!zU,kQ1MQ5g!s?&!sr%l!$$%b!{S&f!sy,m!}vC:j!$$+2S:n!uv1MQ1Q!uq%5g!+Z=$:o!ul:!uI$:lQ1QQ50!uR'!sX$p!uRdm!uR-!sy$q!uRDo!uR5r!$cJ~!$cJ$!'OP'!#3N$9!#Ot$s!t|+!t$V:s!#9D/!#:]^!y$'S:t!#E[GsQ:mO!$Pl0!s$%!#:oD!'Q_$69O2S:u!#3y':uQ7x!s4%!sM%!zh%!$T5&:u!s7$!#;I%O!'R/5!t,/!#Zd46:!#Zd+!s2%S:w!tK,w!tK27i!+c|$:xO2S:y!tS'wQ:x!tS0eg03NgS:z!#YJ':Q:xO3eO=!#5[/!#GH-6:!#5X/Q!#5S%!#YP+g!#5W&Q!#G_$!sa%:!sa+<!t%06f0!st$S:{!sw6;!sw0!#Gr&!#s+&!wJ$|g03PQS:}!t4+9O2!$IH15Q:|!u&;:!u&1!$O_$!sM-g03R9S:~Q!#7A&g03S`!tk'1NO2O4O2O2S;0!$Ow4!#8h-!#k='<!#oi$;!$eR%O2S;!uS'?!#]?%:3!vF,!sp-f0!sU%3Q!sX+8!sXAQ!t4%Q;3!#]`-!sJ2:3!tV%!#:a&4O2S;4g03UB!s6$3!vo$!uy-Q:3O4g03V4!s3%!#AF$p-!|k$!#AIjg03W[!s?7f3O6Q!#@L0!#?`D!#C{'!#?NBi2N4__!$',%N!uJ&1jf1Q:c!#?;'J!#?90!s+$Nf0!#<8-!x]+=!#pt&;5O2Q;5f4!#Ya13!zl+;!yN1;!yo$O3e!|:'!{,'!#Lw$O3Htc!sj$O!s+%!#Eu'!#?U;!$-P1!,9E/;6Q!,@[%oO1!#?^6!+0i&2S;7O2S;8!#?f,Q!#?a2!st$O5Q;7O3dQ:nQ!#:C~!#:C8;6O2O3S;9!#9W^;9!#:CG!#9nH;9!#9nb;6O2S;:!#8I';:!#8I'!#9c';:!#9c`!+N^,!t=%;!#9s+!s2%S;<!tP,<!tP,!#9`&;<!#9`3Q!#9[+;;!#9[C;;!#9[@!zI-!$zg$;>!#9f5!sl%!#5l&!#9W;!ss-?O!#9_,S;@!#9b'!v#%AQ!#9]+!yt$!#9]2;A!#9]>!t7-B!u+%C!#9h6Q:6!sD%D!#9G-;D!#8r&S;E!#7k%;DO2S;F!~}+!tM&!~}%P3Hrd!x`$P!s+%!~uJ!+;73!s;+4qO1S;G!#38+!+cz/!s9%I!+9KB!t,-!sq/JO1S;!&6>1S;LO1S;M!#4;6;MO2S;N!#Ls/!#434IQ1QO5Q;N!#Ln;Q!#Ln10O2S;O!#LnH:k!#J2%!#J#e`Q7VQ!#ItD;O!#It3;P!uP1Q!#LH+0!uF&Q!uF:!u3&!u<mq!u<JQ!u<5R!#8m~!#8m7I!#8m$S!#8m_S!#L2k!vT'S;T!#9BGSQ:q!#9B`IO2S;U!#7p+U!#L22!yS$V!#7{&U!+rb$!#9Mf!tH$W!#9M,!s2$S;X!t[,X!#LB5QO1S;YO2S;Z!tc'XQ;Y!#9`<WQ;Y!#9`AWO2Q1Q!#7Z/Q!u/-;M!t#&!#9U5W!#L=9QO4S;[!sw6;!sw0!#L=1!v3%\!#9Y-I!#9Y6\!t};:!t}1!#9N2Q!t6'L!sI%S;]!#9V/]!#KJ'!#9S%]O2!#9P+!tD%f0O6!#9C$!s+%!#E@K!#8Q'!#9&6^!+Lj9!#8s$!#8c3_O1S;`!#8c7`O2S;a!#8cA^!#8c%aO3dQ;PQ!#4%~!#4%9^!#4%$b!#4%_b!#4%G!#3TIb!#3Tc^O2S;!#e[+;c!}w+!#3I+c!#3Il!t=$d!#3I,!s2$S;e!tP,e!tP,!#36'e!#36?d!#36Dd!#36A`!#36<d!#36-!#3#<`!#3#:!ui$f!#3#-^!#3#6f!#3#?`!#3#D_O2S;g!#3&$h!#3&/h!#3&2h!#3&-f!#3&Q;_Q!+YgC!,O>6S;iO1S;j!~a8jO2S;k!~aB_!~a&k!~a~!~aB_!~a%l!~a`l!~aol!~ad!yO$m!}7,m!~a6m!~am!t=$n!~a-!s2$S;o!tP,o!~a6o!~a@n!~aEn!~aBj!~a=n!~aIj!~a4;g!~V/_!~V7g!~V@j!~VEi!sI%S;p!~S0p!~S3p!~S/g!#>W^>!s+06!,X75S;q!#N6+!si%f2Q!#\jA!sY+!#\o'!#Ob7!sJ&!#Og/!#t|+;r!#OlL!s94!#Ovi!%UP+!#M`:r!#M`4sQ!#Oy'!#4}~!#4}0q!#4}$t!#4}_t!#Mck!vW'S;u!#5RGtQ:`!#5R`qO2S;v!#4$+v!#L-1!yo-w!#48&v!s<,!#5gg!tR$x!#5g,!s2$S;y!te,y!#Mm5!,[-&S;zO2S;{!tm'yQ;z!#6#<xQ;z!#6#A!t8$!t+&!#4G-!|=&!#`J&|!#6$6xO!#Ms8!su>!#`L1}!#Ap+!v7$~!#6@-q!#6@6~!t,@!#`B$<0!#6A5!sI&!#`G%<1Q!#rh31rQ1D!t]$CQ1oO2Q7BO3O2S<!#rY'S<3!#6_%<!sk$4!#6b+!tf-!#N@_>Q1>Q;!,ZJ$1S<5!#6e,<6!#Bj9!#Bv3!,h]:S<7O1S<8!#Bt6<8O2S<9!#Bt@!tQ$O5Q<9!#Bt~!#Bt?<!#mI$<:!#41^<:!#Btm<:!#Btb<6O2S<;!~a+<;!#Bt4<;!#Btk!t=%<!#43+!s2%S<=!tP,=!#Bt4<=!#Bt><<!#BtC<<!#Bt@<8O!#Bt:!sa%!#BtC!sh,!#NW1!ui%>!#3e,<!#m36<>!#C#>!tn-!#C#:<7!sI%S<?!#3g-<?!#C#1<?!#C#,!tD&!#C#[!#3+0!,$5'!#BfF!sT$!#Ba'!~/~!~/>@!~/%A!~/`A!~/oA!~/d@O2S<B!|],B!~/6B!~/m!t=$C!~/-!s2$S<D!tP,D!~/6D!~/@C!~/EC!~/7!#>r%<E!}~7C!}~>!#>\1<F!}u,!uW$G!}u/@!}u7G!t\6!#>R%H!}l8!#>M&I!}d0I!#>/+J!}g'IO2S<K!}j,G!}j9!$w?+!th0!$2~%!#Mo44Q2C!#=;2LO2S<M!t-$S<N!t~/!$2|$O3i2Q3ds!%\m$QQ<M!#31<<!,t4&<LO1S<O!#>97OO2S<P!#>9AL!#>9%P!#30~!#30@L!#30$Q!#30_Q!#30nQ!#30c!x[$R!}^,R!#305R!#30l!t=$S!#30,!s2$S<T!tP,T!#305T!#30?S!#30DS!#>9AO!t#&!#395S!#>9H!sh+!#>9'<M!#37-L!#37,!|d1!#=y-!tV,!#334<M!#33$U!#33/U!#=q2U!#=q-M!#3,7O4Q83g03X?Q1af4O2g03Yh!s2&Q:7!vf2!#3D5!s%740O!#Ik5O1S<VO2S<W!wG%<I!$}%$!t->>Q!,_Y+S<XO2S<Y!$/\$;DO3!#3s=V!#?bOV!#?b~!#?bHV!#3X$Z!#3X_Z!#3XnZ!#3Xc!x[$[!~-,[!#3X5[!#3Xl!t=$\!#3X,!s2$S<]!tP,]!#3X5]!#3X?\!#3XD\!#3X&!#?O8\O2Q<Ff0Q<W!~d/V!#>u6!|$'!#>b+<IQ<JQ!#>--W!#HrQ<X!$BJ0!{rBX!$B&~!$B&G<X!{r%^!{r`^!$B&m<^!$B&b!#4j$_!zH,_!zH+!$B&'<_!$B&k!t=%`!{r-!s2$S<a!tP,a!tP,!$B&&<a!$B&><`!$B&C<`O!$B&%!$A[7!sE$;@f0Q<Y!{r/X!{r7!#87&!$@F+;DQ;EQ!$?j,!sJ&!#:s4O3!#:Z>>Q1>Q!,p2&S<bO2S<c!#`],<2!%?&'!#;B@!,cv$!/$80<dO2S<e!#;%+S<f!ssJ!,le-S<gO2S<h!sn/i!tcM14Q!,}Y-!sx%jO2S<k!#A45!sk$9z!xa%S<lO3S<m!t8H!t;$!%VS3<nO2S<o!t8;2n!t8'pO3S<qO2S<rO2S<sO2!#4v=b!#r;S!sY,!#=t+!#oX~!#oX:<b!#5$$!#oX_<!#oXH!#o'H<!#o'c!|E%!$bt+<!$bt+!#ns'<u!#nsp!tB%v!#5,,!-nS$<!$b~+<!$b~+!#n['<w!#n[><v!#n[C<vO!#n[-!#nC7!sJ$;}f0Q<c!#52-b!#526!#3t/!#m;+<1Q<3Q!#l<,!sO/!#>047Q<fQ<s!|A>d!#G,Od!#G,~!#G,Hd!|7%x!|7`x!#G,nx!#G,cdO2S<!#vU+<y!#G,5y!#G,l!t=$z!|2-!s2$S<{!tP,{!#G,5{!#G,?z!#G,Dz!#G,@z!#G,'e!|,/d!|,7e!#G,Ee!#G,97Q<iQ<r!{{>g!{{Pg!{{~!{{Jg!{{%|!{{`|!{{o|!{{dgO2S<}!zQ,}!{{6}!{{m!t=$~!{{-!s2$S=0!tP+=0!{{5=0!{{@~!{{E~!{{A~!{{+h!{{/g!{{7h!{{Fh!{{=mQ<q!{{>j!{{&9zO1S=!$kZ7=!vP$2O!#et@j!|>%=2!|>~!|>Bj!|>$=3!|>_=3!|>n=3!|>djO2S=4!zl,4!|>5=4!|>m!t=$5!|>,!s2%S=6!tP,6!|>66!|>?=5!|>D=5O!#et?=!$zf&!|Z5!sa%!#etC!sh,!#et+k!}2/j!}27k!tc;:!tc1!}N&!s+$!si$f0Q<l!#en2l!#en-k!#ZmRnQ1QQ2o!}X72oO2S=7!}XBn!}X&!#:p~!#:pAn!}X%8!}X`8!}Xo8!}XdnO2S=9!|-,9!}X69!}Xm!t=$!%0y,!s2%S=!$13+=;!}X6;!}X@:!}XE:!}XA2o!}X=:!}XH!sh,!}X,o!}X/n!}X7o!}X?!tc-!}X&!$K</<!$K<2<!$K<-!t%&!#\S5!s$$!#\W:81Q2nQ1mQ5rO1S=<O2S==O2S=>!$w]5!#YR&2WO1S=!$#d$2S=@!#\v<!t,%5RO2S=AO2S=B!uw6[!sm%CO3S=D!spBiO2S=EO2S=F!sp%!s]%G!s]B0O2S=HO2S=I!#@-%IO3S=J!v2?!zy$KO2S=L!sZ/MO2S=NO2S=O!#[N>==!#iF%=?O1S=P!#@97PO2S=QO2S=R!#5b>!sr$O5Q=Q!#id~!#id9!s/&fQ1lQ2!v2$S!s4&!yD%TO3O3S=U!#5{_U!#i}m=U!#i}b!{h%V!#4Q+V!#4Q'!#i}'=V!#i}k!t=%!$rZ,!s2%S=!$rZ+=!$rZ+!#i}'=X!#i}>=W!#i}C=WO!%,%?=P!~@'Y!#5~6!$rJ/!%+y;!sk'!$3m'=Zf0Q=!$>Y-==!#6%5!#4/7!#@[+!ti+[!#6+'=@!#6+-=@!$3['=\!#6/%=@O2S=]!#62'!t2&!#KO6=DQ=O!~<>AQ1QQ2;!#@m7;O2S=^O2S=_!~4@A!#@p%^!#@p~!#@p9!|9&!~%'!#7H$`!~%%a!~%`a!#@~na!#@~b!#9l$b!|W,b!#@~5b!#@~k!t=%c!~%-!s2$S=d!tP,d!#@~5d!#@~?c!#@~Dc!#@~A;!|>'e!~%7c!#A%H;!~%3ff0Q=B!~%/A!~%7B!#A+?!ti+g!~%,C!~%0C!~%,h!~%'CO2S=i!~%,B!#VR;=GQ=N!~%>E!~%+!}fBE!}f~!}fSiO2S=j!}f%k!}f`k!}fok!}fdEO2S=l!|<,l!}f6l!}fm!t=$m!}f-!s2$S=n!tP,n!}f6n!}f@m!}fEm!}f'!}G9mO2Q!|l%F!|l/E!|l7!#G/&!|M0=hQ!|+/F!|+=JQ=!$FN==H!#hUN!sT$!#hU~!#hU>!|1+:q!{~%o!{~`o!{~oo!{~dHO2S=p!zT,p!{~6p!{~m!t=$q!{~-!s2$S=r!tP,r!{~6r!{~@q!{~EqO!#hX>!sE$<Ff0Q=I!{~/H!{~7!#OP&!#hX=!sJ&!#]mL=K!{uPK!{u~!{uL!#9$$!#R,$s!|$%!$'h_=t!|$ot!|$dKO2S=!$'h+=u!|$6u!|$m!t=$!$'c,!s2%S=!$'c+=w!|$6w!|$@v!|$Ev!|$Av!|$+L!|$/K!|$7L!|$FLQ!#\=>ONQ:7Q:8Q:?Q77!s2$9Q:>Q7;Q83Q:<Q:=Q:7Q9wQ:;Q6oQ!'8A%!$ZM%::Q:6!&WO,xQ1af5Q9zQ:6!&M++Q:6!#]L=9z!#V~%xO2S=y!#P;$!#\yA9z!#LW%zO2S={Q!#Zt,|!s]BiO2S=}O2S=~!s]->0!s]B0O2S>1O2S>2!s]/3!sZ>!}_$>4O2S>5!sZ/6O2S>7O2S>8!#\f?xQ1MQ=Pf2Q!#\CAx!#\C~!#\CM9zO2S>9Q!#\8%>!$sp_>:!#\8m>:!#\8cxO2S>!#ic+>!#ic+!#\8'>;!#\8l!t=$!$sp,!s2%S>!$sp+>!$sp+!#\8'>=!#\8>><!#\8C><O!#\8%!#[q7!sE$!#[>$y!#4K-x!#4K6!~%'!#Zw/=\Q!#ZV-y!#ZV<|Q>8!|+>z!#=VOz!#=V~!#=VG>9Q!#Z5%>>!{~`>!#=Km>>!#=Kc!~R$?!zT,?!#=K4>?!#=Kl!t=$@!{~-!s2$S>A!tP,A!#=K4>A!#=K>>@!#=KC>@!#=K?!sE$!#=K${!{~/z!{~7{!#=KE{!#OM;>0Q>7!{~>}!{~P}!{~~!{~M!#XM$>B!{~`B!{~oB!{~d}O2S>C!zT,C!{~6C!{~m!t=$!&bn,!s2%S>E!tP,E!{~6E!{~@D!{~ED!{~AD!{~+!%9X-=}!{~7~!{~F~!{~=3Q>!%}t=>1!{~O!sT$!{~~!{~I!#XM%>F!{~`F!{~oF!{~c!#Gj$G!zT,G!{~6G!{~l!t=%H!{~-!s2$S>I!tP,I!{~6I!{~@H!{~EH!{~AH!{~'>2!{~->1!{~6!#K7'!{~>!sJ&!#XML>4!{uP4!#8u~!#8uK!#XB$>J!{u`J!{uoJ!{ud4O2S>K!zK,K!{u6K!{um!t=$L!{u-!s2$S>M!tP,M!{u6M!{u@L!{uEL!{uAL!{u+5!{u/4!{u75!{uF5Q!#XB?!s$%3!s624i2R4Kti!&+G$RO7Q7lg03[QS>NQ6mQ>Ng03\?Q9nQ9oQ7CQ9q!%2u$Q7EO2i2S1fpB012Sg03]_Q3[Q6m!|5~!|5%7!#a8+!sS@!#`y$!#sy$n!&Uq,!zg?8\Q7vQ3[!sX%!z42O3Q9rg03_HfLO1O6O6g03a6S>OQ1cQ9kQ9lQ!'H/+g03b\S>PQ9gO1!'H94Q7EO3ei2T3EQM!vc$Ti2U2HK!s2$Ui2V2HR!s2$Vi2W2M0!s2$Wi2X2R!s2%XOMi2Y3KN!ts%Yi2Z3P0'!s3$Zi2[3HL!s3%[i2\5vals!s5%\!t0%!t&']1!tM%]i2^1!t@%^!'KU+9Kg03d@!'h0+!'KX,9Yf1g03el!'hN,4Q!v+23!v++gX!'hv-f2!v-+C!v-+!&sW-i2_2M'pB112_i2`2R!s2%`eOPQ!w89Q6]!w-0!0%1$6nO3e!sX;>PQ6f!we2!s]-!w^%!vN/!wL%!wF,a2KN!vt$a!t137!tc'[O2f6!t++9!t+,i2b4SPhi!sf$bi2c4SPlo!s4$c!wj1d2P!xb%di2e2HL!s2$!tl%]!wx%i2f4vals!s4$fi2g3fd!$#_$go").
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
      realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x20ad8) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) KA.

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)

End Pilot.
