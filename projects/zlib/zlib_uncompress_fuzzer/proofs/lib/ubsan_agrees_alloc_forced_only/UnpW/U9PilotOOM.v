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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk SimInv ExitSim ShapeAlg ShapeLaws Nodes MmapSim AllocSim FileSim AgentLib SpecConsts SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX LibKnowFrame. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9LibStdioCall. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import Spec LibWritev RefNodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9ExitBase U9StdioDefs U9Exit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9MemcpyBase U9Memcpy U9Startup U9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import Hoare MemSplit ArgvSpan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9PilotOOM_defs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require SymDriveKN.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9PilotOOM () := KReplay.lz_vm "#%+?I4ELinuxProcessSemantics?!s<25State7FdEntry00I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C!uY:5Riscv7Prelude5bvmap!swG1!ur<6option!v<45Logic2eq!vV>3nat00C!t%<lengthK!se@2!sEA1C89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only6SymRun7vals_evC9!t/s=SymExec2Sound4SX2S7regs_okC:!t;s4UnpW:U9PilotOOM5!s/$3ENV!uOu!t:$?!t:,_defs4srF0!uN~!uN07RC_a1_1!w{~!w{-know_okC!#3vI3Run<run_segments!v4u5WorldQTgtO_!sk9_!sg$1M?loaded!tZ,!|VuRunCtx6rc_inp!t-|5rc_s!t,~rc_mb!|:~!|:/3knEC!#6f65proj1C56Stdlib6ZArith6BinInt1Z2leC!#;;O<sp_window_loC!#:v?;bv_unsigned!#8R73and00!tN\hiI!#;{<Z00!uk<6modulo!#<a=Z!#<<>1Z01!w2=!#9m<!#>K$2I!y$t8!#3h&3SX26ke!#?{$K!t6~!t6-1!t6~3SX25saddr!t5~!t5%4exp!t4~!t40!yrA3!tR~!tR,3K!#D7?5Instr5aluop!v4~!v4%!ya'5!t6~!t6/6!t6~!t6/7!t6~!t6/8!t6~!t6/4!#51A!#Gyu8SymDrive6rz_run!#EQ~!#EQ-FUEL!t:~!t:/5STOPS!#Gz~!#Gz/cr!#8h~3SX29sym_state01I!#4z~!#4z&0!#<A~SX26s!#<A~!#<A,!t6&!vT~!vT$8sidecond!uH~!uH%7scripts!#U}=4bool00!#3AuPropExec7seg_rom!#PY~!#PY/model1g!uIu4Spec5t_die!t'z7msg_o!vJ~!vJ23fs0K!#[f:!yK>prod!~V~!~V%!#4w,!t9~!t9$!|7+0K!ujA!#WGu!~z2ym_execK!}gA!tV~!tV$5carry!t3~!t3$s_log!u`,5Lists7ListDef6Foral!uax!#[Z58sc_denot!w?<!#e#&2!v4~!#9}$_regs!ul~!ul,9mem!um%!#A7y>U9LibStdioCall@stdio_call_sound!#F1}8blob!#g/x!uQ$;U9MainEntry6!t:$0!#\\~!#\\-srF!#]o~!#]o0!t9~!t904resG!x~whapeAlg6t_exit!#=Py9exit_code!#]278eq_transI!|v~!|v,9!|v%res00!~8~!~8-:!~8,!#6@C!#`M87f_equal!z,~!z,/7resG_eq!#A574Tru!#v[4!sB/0I4!#ce%9micromega:ZM!s1';!#cz$!u5$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Cy<uni!t\?4kind01K!tXL!sQ77EnvRing5PE!#`7%!stB3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker!#:W%!sX@=!sX0C!xO<4find!#l5@7Z_to_bv!#?\~SX26e!#A4$!t4~SX23env!#CWv!#4@65sc_wb!t:~!t:3p!{8E4!{8I!|&F!#sZ<3sub!#q2<of_nat!#:B;ind_r!#EQ~!#EQ'7u_small!#5r?1!#5TE5!vrI5!vrE7!#wN=t!w6=pow!y|~!y|-4sc_l!u=E3!ty=add!#UE8or!#Pa~!#3h$a!#K/$!u65;ZifyClasses7rew_iff!#<i2Peano2le!#:`7!sg/5mkrel!uy34Znat5Nat2Z6inj_le!sH>9is_nonneg!vh<>pow_po!sND:pow!sJ&!{1F8!wI~!wI%_base!t4~3SX25a_off!#H6t9!#O@&X>!#:K$_add_litI!{9;0!#8L~!#8L0sp!~b~!~b2s!$':P9TASK_SIZE!#fd}3rdn!#c<~!#c<-;!#dT%_img!y}~X8kimg_rdn!#3y'!#]8$4List9nth_error!um~!um06fds1_2!xkRfd_lookup!s^Q5m_fds!|N~!|N2fdK!$I4X1!wE~!wE1m1_rdr!veQ@m_channel_reade!seR8m_halted!xcRm_vm_lazy!|,whapeLaws>!#YG$_has_nil!$N<P5even!$JC>3app!#aT}9junk_vals!tP23Nat3add!#3_~@!tK+_!$Ly$!#3g6:!sA%_!u~x!tZ,=!$L]%_app_lC!#BU8!#C<B;!#C<%_rev!#BYCtK!#`s|8realizes!$5x<!$Hl66config!$/iw!#;h&4mkst!#<p~fx0!#dm~t_em!#dm{1W!#XT@6bv_an!#5]Q4m_f!#:az6U9Exit:ref!#5\$Z!#?p~8know_nth!#le~!#le0G!#U\~!#U\'9!$::$_ok!$#m9x!#e\92ex!#~Tv!v+$;U9StdioDefs;!#lF%mmon!#Jn{:!yc%Base:file_clean!uT~!uT'>stdout_pending0!$+;83and!$Dtv!w3A!#W6~!#|V$r_getK!$f[C!#8c~4getr!t-u!$cQ&reg_val!#65J>Riscv!sE+8store_ok!#51~<kwr_!t7+!z=76!#bv$!u;Z@word_to_le_bytes!#E'~kread_rdn!$Ok~!$Ok'7!$2CA2!ua~5!ua$!#8r~!#8r'4flat!zA~X;!#bx$_lit0!#3{~SX27ext!}H$!t5~SX22ev!#B-@C!#s\%_!$`s,!#45{=!uk&_zx_id!#d6E3C!#9b~!#9b$5atx_U!t7~!t70R!#4lJ2Fs2Fs!#I>}4t_eq!|\w!#Um&<exit_leaf_eq!#Z;~!#Z;-5m1_fsI!#Pg~!#Pg&!#3%~3SX24s_pc!#i/~!#i/1r!t:~!t:2kn!t:~!t:-6sc_ret".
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1c020) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) (model1g fd3)) (t_die msg_oom fs0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9PilotOOM ()) [] "#1,Cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2g0000S10g000hS11g001HS12g001kS13g002IS14Q!s%1g002nS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g003SQ!sw$4?S1>!sn$!sf&?O1S1@Q1<O2S1AQ1<g004dS1BQ12Q13Q!t&%CO1S1DO1pB1!u&$Eg005FS1Fg005`S1Gg006?S1HQ1<f2O2g006_S1IQ!s%~!s%~!s%Dg007>S1J!vb%KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1!s$7S1R!s?9!sC%S!s95T!s73UO1S1V!sO3!s$;S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O3Q1F!xk%7]S1]f3Q1JO2p,3sp0O3g009>S1^g00:kS1_f4O1g00<WS1`g00>CS1aO1f3!sP$@3S1bg00A`g00BYg00DeQ1a!sX$FE!s0'Gd!s0$O4S1cQ1_f5O1f3g00ICS1!sA'g00JnS1eg00KIS1fg00Keg00L`S1gQ1;!tm&2S1hO2S1ig00MJS1jQ1fQ1hg00MeO2S1kQ!zf$N`S1lg00O>!sC%O^S1mQ!|E%n!zq$P<S1oO3S1pO2S1qp,4HvspO3Q1iQ1eQ1kQ1pg00PZ!s7$!sF,O3Q1kg00Q5S1rg00QUS1sg00S=S1tg00TeS1ug00VLS1vQ1oO1Q1m!~1->!s%'!s52!s%+!}:$wO1S1x!x:'yO1S1zO1S1{O1S1|O1S1}O1S1~!xb-2S20Q1QQ1v!t?7!s5/!s/8>Q16O1S21O1S22!tF$23O1S24!tT&25!ys+26!tF-1S27O1S28O3S29Q1rQ1sQ1tQ1uQ!uw84Q!u,/S2:O2S2;Q1QQ!si%<!siH4Q!ux$2=O!ux0>!ux'oO1O3S2?!ssE!v>+|!t^%@!tk/AO2S2B!s{2C!s{H!s/+{!sq%DO1S2E!t'/FO2S2G!up,H!t{N!s2%zO1S2I!sx,J!s1,KO2S2LQ1M!y#'>!s%~!s%~!s%%!#:_$2MO1S2NO1S2O!u^'P!ui,!#6{'S2!#6m/S2!#6_3!s=%T!s=7!s$GS2U!s51VO3S2W!x-/g00X2S2XQ1JO1g00YXS2Y!x8,!u7,Z!zx%[!}r7!s%8:O1S2\O1S2]O1S2^!so'_!t],`O1S2aO1S2bO3!yl0!t_&Q!tZ/14Q!vs%c!sd%dO1S2e!te%f!te-!wN'O1S2g!s~G!zi$!w{%h!tk,i!t$%j!ug9!}61kO1S2l!u:JhO1S2mO1S2nO1S2oO1S2p!t;%q!u=0!#5;$rO1S2sO1S2t!uCJ!#6$'!zM&uO1S2vO1S2wO1S2xO1S2yO1S2z!tD%{!~:$t!u5J!so$!#43%}O1S2~!sl$3!#7|-!tG%31!wDMuO1S32O1S33!sb%4O1S35!t%%6!wJ4>!uh4!uk'2n!w_,!s$1S37O1S38!vdM?O1S39O1S3:O1S3;!sl%<!tc%=!vT$bO3S3>!vWG!so%!sy$@O1S3AO1S3B!sr%C!sr$gO3S3D!vPJ!tk%EO1S3FO1S3G!tk%H!sw%IQ1Qg00Z6S3Jg00[\S3K!ss+!vh&!t^$LO1O3S3MO3S3N!u=H!tA$OO1S3PO1S3QO1S3R!tD%S!u=$XQ1KO1S3TO3S3U!szD2r!we'V!sl%W!x\1!yb&XO1S3YO3S3Z!syE!y_$[O1S3\O1S3]!t#%^Q1QQ!sj%_!uaEwO1S3`!tK%a!sg%b!#5SB!zI1!vD%cO1S3d!zG1e!s51fO3S3g!#<EA!~7/!#<Q02iO1S3!#4i+3!s6$j!s2%k!t7+2S3l!#<W+3!#As$3mO3S3n!v,;!s|$2S3o!up,2_O1S3pO1S3qO3S3r!zoG2m!tl,s!sy%t!vk@!uR+p!s[%u!vN,!sp,vO3S3w!tNH!x<$x!v&,!#:eE!x;-24O1S3yO1S3z!tW5!s$&3S3{!tZ>2z!tH,2VO3S3|!u0H|O1S3}!u0A>!s/1!s+$3zO1S3~O1O1S40!s,%!s'$2!u&,S43O1S44O3S45!u2?~O1S46!tM>!z\1!tE'7!t5'8!tB/9O1S4:O3S4;!uxG3!tr$<!ux1!}}$4=!sf>35O1S4>!sW+qO3S4?!#6\I32O1S4!#=z'S4A!ur8!#9}-!u~/>Q!wx-!s$53S4B!~LB!~F2!zD%!#LI+4C!sw/S4D!yn-4E!t&%g00\HS4F!u]$[O1S4GQ3pO2S4H!sG+^0S4IQ4GQ!#CVD!tc'23O1!s$=S4J!srN1!u]4!#DM+!s$D3S4K!vdH>Q!{_%LO1S4M!sf+2Q1MQ3!sn$N!snE4Q4L!tK,S4O!w8&XQ1PO1S4PO3S4Q!yuE4Q4@O1S4RO1S4SO1S4TO1S4U!yv'!so%V!|#H:O1S4W!t`'X!#3d'XQ1OO1S4!|2$!#;u>3<O1S4[!tJ+!}K$\!tJH?O1S4]!vk/!|&'3A!we'^!tI?BO1S4_!u&+bO3S4`!tIHFO1S4a!tI1!#4r$b!t??HO1S4c!tz2!~A$S4dO3S4e!tLA3dO1S4fO1S4g!#99@>!}m01>Q2!#9p+!s$53S4h!u-?aO1S4iO1S4jO2S4k!ue$!xI$l!#4|G8O1S4!#<n%S4n!u1/!#V$$4o!sn;2]!sT6p!sT;!{0%qO2S4r!xB,s!t'<d!t'6t!sT<o!sT6u!sT<}!sT6v!u/<S!sT6!#?>;3!#8Z'3MO3S4x!sO<Q!y=;!y7/>Q!ye$!y-8y!t%<\!tR+!xx$z!xx<:!sO+JQ!#Iz47O1S4{O1S4|O3O3S4}!vp<n!{Z>!{W41>Q!#=H,!uR8~!t8&!#:?%!tc$nO2S50!s?'I!s?,!#9HI!s%[2!#in=!s$IS5!tt~!tt'`!tD52!s733O1S54!sO3!s$3S55O3S56!w1%g00_XS57!yR3>!t\=!#A09!#S&$!tJC8O1S59O2S5:Q1mQ!s6%;O2S5<!z=81o!{R-5!#C{84{!#9?%XQ1I!s9$!y}$5!#TJ81n!sx&TO3S5!#DD81mQ4@!~w55@!z^1LO1S5AQ!xnl>Q!xC3!s$ES5BO3S5C!th1MO1S5DQ51Q!sE%!#DF+a@S5FQ5:Q5;Q1uQ5A!w%$S5G!uk$6O1O4S5!#ff&!sP0D!wS&nO4S5I!}y,5A!wH$S5J!s:-D!s:&!#C,,5G!#3I+!#:3%3S5L!wG05A!wf+!#=<%PO1S5M!sR%N!sR33L!sR0c!s{'O!s{4mQ4R!#>>1G!sT'P!sT61:O1S5Q!sW/!#?^%3S5R!sW6!#8@+4dO3S5S!tQ7!#9c/mQ!#A{%3S5T!sT62oO1S5U!u&0;!sW'V!sW7\O1S5W!t00W!sW'X!u&7]O1S5Y!sW0<!sW'Z!sW7!vb0n!sO%[!sO7B!u`12u!s}'\!sT7<!#:H'qO3S5]!vZ7T!#9{1w!sx'^!sx75!x[24!sT'_!vW7~!sT'2gO3S5`!sJ7z!#;K=!}u'!#ia&!s$03S5a!sw7p!sw26O1S5b!sW%c!sW7i!vr2nO1S5d!sW%e!sW7e!t02?!t^'f!sT7Z!vQ2EO1S5g!sW%h!sW7!yT$i!ta0M!t0'j!x17!#EW55k!sO7!u`+4|O3S5l!sJ6!w=,xO1O1S5mO1S5!t07o!sd9!{c%!wK22!wy+q!yl7y!xr8!#A3-!#AH03P!x~6!y--r!ti:!$%|$!wS/9!sY's!sY:R!sY,3mO3S5t!vw7!#Lr12v!s}'u!sT7_!sT2h!sT'v!sT7[!u%2:!sT'w!sT7X!wp6x!sO7U!s}23!s}'y!sT7!#Ho'5DO3S5z!sJ7>!uM2O!sx'!#`R0!#:b%Q!#TH&5!#`C&!#Ad$1!#V%8!s%25!#nR82Q!#>pC3sO1S5!#\:82S5!#Gj%g00bhS60Q2aQ2AO2!tq&60!t/1>Q!$#n-Q2:!sP<4Q!#~A-Q2F!sP>1>Q2D!tg/Q2K!sU9>Q!#~8+!uq@>Q!}I$1S6!s}-O1S6!#i&$63!t-3>Q!sA%!s|93i!s]%!#G<-2!xT0!x58>Q!sX/S65!yF+65O!#u12!sh7!#kB+S66O2S67Q1MQ2XQ1NO1S6!#t7+!vD2!s+%!#l/$!s$'!yAC>Q!#lo&S69O1S6!}/$S6!#H^-!y-=!sM/!t87>Q!sv'<!svI<O!u0C>Q!tv%=O1S6>!s|-1S6?!we:!s?%!#XL$!zN?!sv3@!uJ:!{t$S6AO!uJH!sM-!sB3!#R\/!x2'3y!tN'B!t]/!t7B4!sm0!sa%S6!#fm%S6!|x+Q49!vD:!s?%!vDC!t0'47O1S6EO1S6FO1S6GO!u\<!sB/!}85!u3,>Q6F!t~'H!sq7!sw+!tE$IO1S6!~w+O1S6K!xn;!s?$QQ5A!uP<>Q!sq/!y27I!u;-!wM@!s%'!#pK%6LO1S6M!t';>Q!sB/S6N!u:;!s?$!#Fc$!{&@!#h<,!u?5!#q{-!u:/43Q!#hh$!#3^6!#ir+Q!#mG$!tL=4CO1S6O!tO-4J!sX+4IQ68!s[$5!th%2SO1S6PO3S6Q!s|-oQ3pO2g00dPS6RQ1sO1O3!s$OS6S!sKE!s$~!s$&S6T!sKE!s$]Q11!v:$g00e0S6UQ1cg00fRS6Vg00h>S6Wg00ikS6X!|U914Q!#{f4S6YQ1`Q1aO1Q!$ET%Q1\g00kWS6ZQ!#4o5!s/$!#?R4S6[Q1rg00mBS6\Q2XQ1TO1Q1rQ6\Q38!s/'!#b<24qO1O3S6]!sG&1!#MG:!s%$4!#AX7S6^!sd,6@O1S6_!su7!#ut$!$:J/!s^-[!s4+2XQ1U!u2,!s=+t!s/'l!t{@!#5:01:!u%7O1S6`O1S6a!t'4!vI'2V!t4-o!ty/!s42!tP%>Q!$$F+!u#<2g!s/'b!t'J!s4W2XQ1W!s40X!s40Y!s40ZO1Q6RQ6\!~US!s$5!z?%nhS6bg010PS6cQ!$I}$2!#A|%6bQ6cQ!$H/+!s:-!$GS0!s?-B!s?;G!sl6LQ1MQ2V!s:0[Q!#oL%!s:-fQ!#V@%!s:-j!s:$l!s:0q!s:$t!s:0{!s:5!$;]$3!tn0!$:n$3!tn0!$9E+!s:-C!tZ53IQ!#nw%!s:-SQ!#d9%!s:-WQ!#eG%!s:-^!s:6b!s:$f!s:0lQ1MQ3m!s:0oQ!#;;,!s:&t!s:$vO3!y>$b!y>SQ!#9a$!$0D'!$/w'!$-J'!$,7'!$+X'!$+0'!$&`'!$%e&Q!$%M&Q!$#='!#~V'!#}o'!#}/'!#|E'!#{u'!#{4'!#zd'!#z,'!#yP'!#x7'!#wa'!#vz'!#vU-!$GL+o!#K/0!$E~+!s?3j!xm/!s:&!yy$4d!s:0{Q!#W_8!#F<-!s>'3[O1S6d!#5=8!tN1!ze%!t:1!ze%44!s:+!#xY-!zn%!#6f2>!s21!s%$2y!tOD!$A''!$?i'!$>v'!$>+'!$=I-!$<w5!#I431>Q4f!tFB!#zL'!#z#'!#yZ'!#y5'!#xm'!#ws'!#wS'!#vk'!#ub'!#uR'!#qP&Q!#ox'!#o]'!#o8'!#nu'!#nP'!#lo'!#lY&Q!#l3+!#kr&!#kg'!#k\'!#kD'!#jy'!#jY'!#j4'!#id'!#iI'!#h|'!#hT'!#h+'!#g\'!#g<'!#fo'!#fT'!#f/'!#eb'!#eG'!#dW'!#d/'!#c_'!#c:'!#bj'!#bB'!#az'!#a_'!#a&'!#`U'!#_Q'!#_#'!#^_'!#^:'!#]m'!#]H'!#]$'!#\['!#\@'!#[s'!#[]+!x9'!#Z+$63O2Q!#FD~!#FDL!s$eQ1\O5S6eQ6Rg0128S6fO1g013b!s8%5KS6g!#>3+!s-$!#ga$6hf0!s5$f!s=,Q1_f9O1f7g015kQ1cO1S6if8g017NS6jf:!t'$9>g01:[S6kg01<:S6lO2S6mg01=fS6ng01>@S6oQ6og01>`S6pQ11!t7$O2S6qg01@KS6rO2S6sg01B4S6tQ6qQ6rQ6tQ!sT,Q!uN$!s_%4Q6hO4S6uO2Q1FQ!s_%TS6vQ1cQ6Vg01D<S6wQ6WQ6XQ6ZQ!#H:,!#:h%!#HB,O5!t#+7Q6uO3dQ6nQ!u%$!#Iq&!u%/x!s3$g!s3%y!ts$!s9+Q6t!sY3!vw,O4!w8+4S6zO2S6{!u5$yg01D\S6|g01FAS6}Q6eO1S6~!ts+!wp+Q6zO3df4f3g01GfS70Q6fg01HGS71Q1cf7!w}&O3O2S72Q72Q6nQ1BQ1<O1S73g01J5S74!s6&5O2S76!sI$1!uf$<!$qM$77O1S78Q6RQ!s1%9O2S7:Q1AQ1EQ1^Q1_f;!xn$JWS7;!u#$f1O3Q1bQ!$j{$<O1f1f3O4Q1FQ1Ef2g01L=S7<Q1_f=O1f;Q6~O3O3g01MlQ1af>g01Ocg01QGp,3a0sp,4pathO2O1S7=g01S1S7>!$l<%1T\S7?!s3$f4f3Q6jf?!s>$VGS7@!vU+1DO1S7AQ!z]$X3S7Bg01YUQ3XO1S7CQ!zm$7Df2f1g01[6Q1Bg01[TS7E!st$]FS7FQ1aQ!$sn$>O2S7GQ!tT&Q!tO&O4Q!sK&\!sA5g01_7S7HQ7EQ!tg&O2g01_YQ1GQ1BQ7EO1Q1G!si%f0!sh5i201npB0120Q7GQ1\f;O6g01`6!sG%6g01aeS7Ig01bAS7JQ1l!~P%b]S7K!zJ%7K!uF$cIQ1lf1O2S7Lg01cgS7MQ1l!sB$dES7Ng01diS7O!s;'eTS7Pg01f3S7QQ7Qg01fSS7Rg01g3S7SQ1lg01g^Q1lQ1!ye$Tg01hAS7UQ7T!uu$hhS7VO7g01iHQ!t$&Q7RO2S7Wg01ijf0f!ze$6gQ6w!~2&gg01j\f0f2O2Q6wO3dg01kH!t5$of1O3O4S7Xi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!vk$4!sr$ff0f0O2pB1124f0Q1gQ1;g01kgS7YQ1;Q27O2S7ZO2S7[O1S7\i257__arith!s|$5i267liafas!t5%6Q1f!sn+lMS7]g01n3S7^Q1]f>O1Q7=O2S7_Q28O2O2S7`Q7`O2e!s^+Q7]Q7_g01oX!yJ+1!sQ%a!sH121D!sH3bO2eQ7IQ!xv'Q!xq/Q7LQ!x`&Q7N!wT,PQ!xL$Q7RQ!xB&230S7cQ1lQ7TQ7TO3g023SS7dg024:S7e!wQ%O2S7fO4Q7VO7Q7WQ7X!wR%!wF%!w=%!w5-F!t&%4]S7g!w@%Q1oO3!wE%Q7\!vp%!ve'F!tM$gQ!v?&!sQ$e!s=-bQ7aO2g025:S7h!}Z$DQ7AO2S7iO1S7jO3eg025ZS7kQ1lQ2s!tS+f0Q2sO3i271z!tn$7Q6n!sJ%O2!w&'!xo%s!vv%lg0268S7mQ2s!v~&!v{2g027eS7n!vr&!|g'28CS7o!w29!wI>Q7fQ7UQ!w/%2sO2S7p!w/+!s^@pg028gS7qg029NS7r!s<$!sn$3XO2S7sQ1;O3S7t!sv&!x%=Q!$zy%o!tP$g02:1S7uQ2sg02:MS7vQ3XQ5QO2S7w!vE%xf0!x307xeO2S7yO!x>'!z~-Q2t!s[%z!wS$e!sH5g02:j!{H3{Q!x[+6kO2S7|O1S7}O3e!w^9Q!wY2!{`C<US7~!wH'pO3!wM$!vc%sQ13Q2cO1O3!{[BQ1fg02=8S80!v]'Q!vM%1m!sh%2S81O2!vM21fQ80Q7jQ7}O2Q81O2eg02=US82Q1f!{p$g!va06]O2S83O2S84Q5UO2S85O!sR$84!|D%7kQ1<g02=oS86Q7_Q4rO2S87Q1<!#3x0^Q1]f?!#4N&88!#4N%!t@+f0O2S89!t4&:O2i281b!|L$8!t4%!%%U$!t#&7[!tz-!|Y$80Q89Q4qO2!s~$!sn%;O2!si-lQ80Q1h!sK$S8<!x}$!sq&f0!sX&=!sX&7!sX&27!sM%f0Q7gQ8<!sM&>!sM'g02?Ug02@<S8?!yO%!#?B'S8@!%0XR!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%a\!%%U+S8AO1S8BO1S8!&3,'S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1!s$7S8KO1S8LO1S8MO1S8NO1S8O!sA%!%^V>!sd&Q!sIC!s$,S8!%wkc!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$JS8S!%_^$7hQ8@O1S8TQ1mQ2QO1S8UO2S8Vg02@VS8WQ1GQ1lQ8?Q7h!%a^$A;S8XQ8@Q8T!%hV%8TO2Q8SQ8U!s7'UO2O<p,5HplenO4Q!sv$A]!t;$!%e{%8TO2g02BB!%bF%3?O1S8YO2Q7uQ1oQ3X!tq%1oQ!s<-!%bu$8YO2S8ZO2!'jP$!s+%!sS&3XO2S8[Q7Jg02Bj!sU%f1O3pB0000i292HapB0129Q!sM$!t3'!su/129Q7Ii2:6__sat!%d\$:i2;!s6%!%df$;i2<4cstr!s4$<i2=6!uf$!%dT$=S8\!%o?Cg02CNS8]!%k8UeQ1lQ51O2Q!%tm%Q7VO7S8^Q74Q7Q!%gaA!%kr&7O2S8_!si$!%pO$!%gs$T!sF&4qO2O3S8`!t>'U!s6%a!%kT&8!%pWEfQ51!%ef$bQ1fQ27Q7gQ80f1!t,$!%d0%c!wD04f0Q1hf9O2S8d!%hC$i2>;!%ti%_de!%v3$>Q7[Q7m!sy$!%jlH!%oB[8_!%o7G8_Q7qQ!%nlP7!{D%27Q!%nW%8e!%k018eeO2S8fO6!%hr0<!sU%gQ7mQ8<Q!z/FQ!z&XT!%r<+55O2S8h!z,+i!z,+!t$:!zO/!wD]`!wDI`!wD2O8!z`If0!uO&j!zm&1O2S8k!wk,80f2!%lW%l!wu%8l!wu&!#42-!z{/8f9O3!x5->O2S8mO6Q1]f>Q1JO2S8nf:O6!%p;3!%n?&!%sc0D2S8oQ4r!%sa$g02EXS8p!s7+!|X+q!%}5%!sy/87!sE+rO2eQ83g02G=S8sQ7_!'-7+qO3S8tO6O3g02HhS8u!so$b!%r#1g02IB!%u@18v!t-&w!%r0%vQ7aO2!t;$!s7%!uF0Q6aO2S8xO2S8yQ7zO2S8zQ!%rm,8y!%rm&Q!%r]'!si/88!si$!%{G+!s9$!%wK$O2Q8:!%qa/!%rL0!sn,!w0$6`O2S8{O2S8|Q7lO2S8}Q!%rJ4!%r?&8}Q!%r536`!sC'0f0!sj&~Q!%r5+Q!%}k/!tP$6`f0O2S90!sM/!}x^!#8GK!#80$!~'$!up$91Q7pO3S92!|x$!#8%N!#7w$!uC$!%~5$93Q!#7p2Q!#7g&!#7X&lQ7yO6Q8|Q7mQ6`!#7`~fQ7UQ91!#3BG91!#7`S6`!~i%6`!#7`&94!#7`194eO2S95O6Q8gQ!~]$!~S,8zQ!}d+8zQ!}Q'Q!}9%Q!}4%!~f4Jn!}1/S96O2S97Q7{O2S98Q!}7-97!}7%!zb3~!t}$!zX990!sC0!&$2cQ!ym%!vv+!&#j=Q93!tJ$!&&t2!yG,!vf$!vK%7w!vW&98!s2&!%|O2g02LYS99!uCo!#Aa$!#;E'!uC?27Q55!&%j627Q99!u#$[Q!#=i$fQ7`!s:&!#6m$!sF&!w}4!uC/!w}4!u`q!~l&h!w}I!u`993!u@'!x18!uh+98!s2&!&CF%1!&@Z$9:O1S9;Q7HQ9:!&5B$9<!&;z$9;g02MQS9=Q1cf3!#7o%7aO2Q7iO4Q9<O3!v_$9;Q!sJ$Q1<Q74!s~$!#I~$Q8{Q1RO4Q9;!sw%f0!t7&6kO2S9>O3i2?1o!vp$?g02O0!&@:$!tA'!sf&g02Pd!&D7%>O1f3!&@[&Q8P!'%;$!x0$Rf1!uT'sO1g02RIS9?Q1s!sU-O3O2!x%g!#IQ%!v'$!#5U/!zk>a!#8Z%@!#4n2@e!~cn!tg%AO2!ylI2A!&3:96`Q7hQ1!'=T$2AO2eO=!&6s$!x^'f3Q8xQ7|O4Q9>!&6m%!sB-96!sB-g02Rgf?O1Q1F!wh$0!wh$TVS9Ag02UNS9B!&HC%O1!z%%g02V!#A8/S9CO2Q7HQ10g02WnS9DQ9CO1O2!t/%Xf!t/'6gg02ZUS9E!sz,6w!zm$!u8$73g02[TS9F!tB-5!sF$:!sF$8g02\KS9G!sF-9!t4%]CQ!&I_%Q7B!s1%Q6Rg02^nO1!u|$!&LC&7^Q1]g02_dS9HQ1<f@g02`AS9If1O1O3O!&5p%9JQ1!&je'\O1S9K!s7&!&p~'!&pf'!&p1'!&p%'2XQ8AO1S9L!s7-BO1S9M!s7-CO1S9N!s}'!&mp4t!sR-!~v$O!s7-EO1S9P!s7-FO1S9Q!s7-GO1S9R!s7-HO1S9S!s7-IO1S9T!s7-JO1S9U!tN4!&oI~!&oI78K!s40L!s40M!s40N!&oIDS9V!sA;!s$3S9W!&RB,!yC$Q!y>%AQ9If2!y90Xf!tW$1sQ!+8Y'!+9M'!+5y'!+8#'!+73'!+14'!+#['!&dkO!'y\'!'xA'!'wf'!'vG'!&kV~!&kVt!&}rlS9YO4!ww&BQ9If3!&gQ$=Q7kQ1Gg02afS9Z!&U@%CO2S9[!s3%Q9If4!#5#$\O2Q1GQ1FQ1Gf0Q8OO!#Ip$0!sk%Q1S!sE+Q!sr+DO2S9]f0O2!sW6\!sW/f0Q1S!sM16nQ1GQ8OO2Q9[f@O6Q9\g02b=!ta$6!tp'!u'%!tx'3O2g02cj!s;2!&HQ$G!te&!t^'!#P`%1]fDQ1JO2!s3$F!sH$!+Gt&!#O[$f@!{Y,DQ9If!';n%J!t<$dI!s;+Q1J!uU/g02f3S9^Q1J!&Sr$!uv%I!#bm$fKS9_Q!sD$Q1\!#c['1mQ6dO1S9`O2S9aQ!#eL'9^Q7hQ7ug02g6!s[$o!#e8%!'Wa$\Q9`!s7&9`O2O<!#>wafQ7q!#=<%!sv$!#=<A9a!#=4&O4!#>n&]fAO6O4!wF&!w1$1Q!+Kt-Q9YQ!&ao&6U!&cM$!&cE%37Q9WQ9YQ8OQ!'+G5!&qF4}O1S9b!#iX79cQ!#5s$!#:O'!&r@4!+-;0!sM&!'+m32Y!'W0$9!'QQ$9e!sO&!#;54!#;,'!#:}'!#:u+Y!s/<!#:m'!#:e'!#:]'!#:U'!#:M'!#:E'!#:='3!s8'3MQ!#8/NfQ!&gF&!w7$O5S9gQ!&j7'!&jD93O1f6Q6if7Q6jfGO1Q7DQ6nQ6sQ!&iB9!s{,!&iB&9h!&iB&Q!&i=&Q!&i8-!xt%!tk2!sk+7Q9hO3dQ!&gw&Q6|Q6}Q9gO1S9iQ9YQ!&gh25f4Q70Q6fQ!&g^$6!u?&O3O2S9jQ9jQ76Q!&fp15O1Q7;!s}$!&fk06!&fk2Q!&ff$7O1f:Q9iO3O3g02gXQ1cg02i>S9kg02j3S9lg02kSS9mf4!#Kw%9cO2f3Q6iO5Q6jfL!&d^$2m2S9ng02nTQ!':9&!#Ll$oQ7Bg02om!#]S+3XO2S9p!s4&1mQ2P!#EL$S9qg030R!t#'1S9r!&RA$Dg031EQ1a!&gt&LO1Q9pQ7Ag032n!u_&8!+UI$34SS9s!#Ki%QQ6Q!#L7/Q!#L2$!sG,O3O2O8g036>!sn/Q6QO4g037mS9t!&kA$g038GS9u!s4%Q9uQ1lQ1lQ!s80!s/$1jg038aS9vQ1af:f9!u-$9pf2f1f0O9Q1j!#G_$Q!#GZ$RO!#GZ&!s@'8Q!#GT$!s@&9!#YS%!sC$9:Q7AQ7AO3S9w!tL5g03:RS9xQ1af;!'8F>14Q5pO1S9!&~c5S9z!ty$5i2@3rp!&ek$@O2i2A3w!s5&A!wc$!u}0!v-:!v@:<?S9{Q1af?f5f4f3!v=%Q7A!v@+!#LJ%Q9AQ!#L@$XO!#L@'!z$'O2S9|!#L9&Q9DQ9|!s;%}O3!#L,$Q!#L$$!sb%6w!x`$2i2B3ca!&l%$B!#;>%!uW$C5bufs!&bV$CO2i2D4bufp!s6$DO2i2E2w!s4%EO2i2F2w!&Y\$F!#fG$!t&%G3rp!sz%GO2i2H3w!s5&HO2i2I3tid!s5$IO2i2J2t!sw%JO2i2K2s!s4%K!#U{&gQ1hQ5WO2S9~O2S:0Q!zQ'!zCAQ!z>%9f8Q:0!z?@Q!z?<Q!z?3!z17Q!z+%:Q!yL'!vl'!y>fQ!y9%>!y9LW!u$$!y%$!xq4W!xq0!xj3!xa'!xY'!xS'!xM3!xF'!x?'!x8'!x2%!#kj&@O2S:1!wq$!whC8f7Q:0Q:1!wi>P!wi<P!wiN9!wi~=!wiLV!wi>V!wi~!#hf%1]f9Q1NO2O2S:2!|[1!w_17f6!w_+!sc,;!sc$S:3O2S:4!wu9O!wu<O!wuN8!wu~<!wuLU!wu>U!wuvQ7Z!w[,!wR+6f5!wR6:!x7+5Q7Z!wP7N!wP<N!wPN7!wP~;!wPLT!wP>T!wPn!#<P&oO2S:6g03>3S:7!wO&5f4!wO,:2Q7ZQ:6!w>5M!w>+S:8!wA3M!wA+S:9!wDE6!wD:S::O2S:;O2S:<!wMc:!wMLS!wM>S!wM`S:=O2S:>O2S:?O2g03>N!w:<!#Ur%7]!'2v%g03@?S:@Q9fg03AeS:AQ1@Q3XQ7IO3S:B!zk$1!#V?'Q:!#V<'S:C!st&86!st&Q!+0],9dO2S:DO2S:EQ!sQ'!$$0,F!tV$!&sM,9d!t:$!t/,Q6nQ1<Q:0O2!#6~%JO2f7!#S|'!$+q4!tT&8oQ:D!$'9$Q8p!s2,:0!&z2&<Q:E!s5&!s],9eO2Q8s!s5'!u?-3O6g03BHS:Ff5Q:B!w+$ChS:G!sb+f!s?$f3O5O!w'4Q!v~$Q!vy%5b!vy&H!vy41!up31!#PS$!sr06_O2!sQ$eQ!t\%HO2Q!tW3H!tWGg!tW&I!tW39p!tW29p!tW63YO2!sQ$!tW'I!tW6I!tW-lQ9~!|s$fQ1mQ54O1S:J!&xV%YO2S:K!{;&!$+Q~!$+Q+eQ1lQ:JO2S:L!$=r,!'/I'!$7p$WO2O3S:M!s6'!tw$NO3S:O!$+rS!ud$Q7gf1!#Hi$:P!sv$O!$=k5GO2!#rq,>!{I&:0O2S:QQ7mQ9~!vC`!$:0~!$:0+:M!$,lG:M!$:0W8jQ!$9t-7gf2!vv&R!#bT$:R!$9tAFfG!$9t3:S!zm28j!zSfi!zSI:M!$#w/!u|J1fQ:PQ55!y_7F!y_2:QQ!uX4!#wW%3EIS:TQ1cf5!#6Z%:KO2Q8RO4Q6w!~q&7g03FI!#XE%9O1f4!#Xg'1V!#62'59Q5;Q4jQ8Rf2!#YA<1V!#~Mp59O2S:U!#|u+4jO2S:V!#|xE59!sS$!$0e2!thf!w%$:VQ:N!'3@%!s7%!$DZ';O2!'3CFQ80Q4jQ5YO2Q80!w$%O2S:W!#~}94jQ7hQ8!#~}$:WO2eO>!#?\%!xS%4!#=N,4k!xW/g03H2S:XQ1<!#GV%!#m\+!se+6!'1z0j!#<\$!yB08!#n/&f8!#=K$!sc+5!#=S,h!wl&Y!sf/!|{H!$=YFTQ:VO3Q7dQ!#7W'!$FjEF!|h$0f0!tj$!#7\%0Q5WO2!#7Y$3!|r-O1!|p0!sc%:YQ7gQ9~!#9$%ZO3Q:X!s?&!}%'!v'&8!v'%!#qv$!|{1f1Q:Zf0O6i2L1H!t/$Li2M3H!'E1%M!s+%!~426@Q!#<U'3HO1S:[!#q^'7!||m:[O!$-p,!#Wc$\!{/F:[!sS$!zt3!#;$$1O2S:]Q7mQ6@!$A+~!#:>$\!#:>H\!$A+T@!$A+%@!$A+&:^!ug2:^eO2S:_!w}4f0Q:J!wuo:\!uc$L!wbF6@!tJ$!ty3]Q!tv$!$SB^!wkW!yo$!#f2+:`Q!$Ze-!scB!$T>,6P!#x6'S:aO7!#@icq!tTOq!u?,53O1S:b!t\+!$[cI!yl%!u~%!'M:$ff0!uL$S:cO2Q1j!#|S$f1!z4$f1Q!t2$!#>M2:4f2!#>M1!z80!$8L,!#7G&7gf0!~G$O2Q1MO4!$>=$g03HNS:dQ1M!#>h&5!#Ud%!#>d+IVS:e!#>g-f6!$1s'66Q1Mg03K;g03LaS:fQ1JQ1MQ68O4S:g!#>s'6\O1Q7HQ6\Q:gO2S:!#vV%!sA&g03MAS:i!#uI%!t+/O5Q:hO3d!|O&9_Q8?Q1!+[q$Q1M!vc$!#t$'5bO2S:jQ!$fI3Q8!+\N'!sS+!$$'%!zU,kQ1MQ5b!s?&!sr%l!$$6b!{S&e!sy,m!}vC:j!$$92S:n!uv1MQ1Q!uq%5b!+ZL$:o!ul:!uI$:lQ1QQ4{!uR&!sX%p!uRdm!#C%,!sy$q!uRDo!uR5r!#8o~f!#C2+7f!#3N&6!#Ot$s!t|+!t$V:s!#9D/!#:]^!y$'S:t!#E[GsQ:m!#E[%!#N',!#:oG!'Ql$66O2S:u!#3y':uQ7w!s4%!sM%!zh%v!#EZ%:u!s7$!#;I%O2!#>34!t,/!#Zd467!#Zd+!s2%S:w!tK,w!tK27h!+d3$:xO2S:y!tS'wQ:x!tS0eg03NbS:z!#YJ'7Q:xO3eO=!#5[/!#GH-67!#5X/Q!#5S%!#YP+g!#5W&Q!#G_$!sa%:!sa+<!t%06f0!st$S:{!sw6;!sw0!#Gr&!#s+&!wJ$|g03PLS:}!t4+6O2!$IU15Q:|!u&;:!u&1!$Ol$!sM-g03R4S:~Q!#7A&g03S[!tk'1NO2O4O2O2S;0!$P+4!#8h-!#k='<!#oi$;!$e_%O2S;!uS'?!#]?%:3!vF,!sp-f0!sU%3Q!sX+8!sXAQ!t4%Q;3!#]`-!sJ2:3!tV%!#:a&4O2S;4g03U=!s6$3!vo$!uy-Q:3O!sF$o!s3%!#AF$p-0Q!#AImg03WV!s?7f3O6Q!#@L0!#?`D!#C{'!#?NBi2N4__!$',%N!uJ&1jf1Q:c!#?;'J!#?90!s+$Nf0!#<8-!x]+=!#pt&;5O2Q;5f4!#Ya13!zl+;!yN1;!yo$O3e!|:'!{,'!#Lw$O3Htc!sj$O!s+%!#Eu'!#?U;!$-P1!,9U/;6Q!,@s%oO1!#?^6!+15&2S;7O2S;8!#?f,Q!#?a2;!#?a%;7O3dQ:nQ!#:C~!#:C8;!#:C$;9!#9W^;9!#:CG!#9nH;9!#9nb;6O2S;:!#8I';:!#8I'!#9c';:!#9c`!+Ns,!t=%;!#9s+!s2%S;<!tP,<!tP,!#9`&;<!#9`3Q!#9[+;;!#9[C;;!#9[@!zI-=!|j%>!#9f5!sl%!#5l&!#9W;!ss-?O!#9_,S;@!#9b'!v#%AQ!#9]+;!#9]6;A!#9]>!t7-B!u+%C!#9h6Q:6!sD%D!#9G-;D!#8r&S;E!#7k%;DO2S;F!~}+!tM&!~}%P3Hr!$p[$P!s+%!~uJ!+M',!s/0>Q3!,&f'S;GO1S;HO1S;!+VV01S;J!+;$6!t,/4Q!se%KO!$;@2;LO1S;M!#4+6;MO2S;N!#Ld/!#3|4JQ1QO5Q;N!#L_;Q!#L_04{O2S;O!#L_H:!,9:${Q!#Ipe`Q7UQ!#IeD;O!#Ie3;P!uP1Q!uK+4{!uF&Q!uF:!u3&!u<mq!u<JQ!u<5R!#8^~!#8^7J!#8^$S!#8^_S!#K{k!vT'S;T!#93GSQ:q!#93`JO2S;U!#7a+U!#JV1!yS%V!#7l&U!+ra$!#9>f!tH$W!#9>,!s2$S;X!t[,X!#L35QO1S;YO2S;Z!tc'XQ;Y!#9Q<WQ;Y!#9QA!,+Q$!#7K/Q!u/-;M!t#&!#9F5W!#L-9QO4S;[!sw6;!sw0!#L-1!v3%\!#9J-J!#9J6\!t};:!t}1!#9?2Q!t6'L!sI%S;]!#9G/]!#K;'!#9D%]O2!#9A+!tD%f0O6!#94$!s+%!#E1K!#89$!#8k4^!+Lm9!#9c&!#8c6_O1S;`!#8c7`O2S;a!#8cA^!#8c%aO3dQ;PQ!#4%~!#4%9^!#4%$b!#4%_b!#4%G!#3TIb!#3Tc^O2S;!#eL+;c!}w+!#3I+c!#3Il!t=$d!#3I,!s2$S;e!tP,e!tP,!#36'e!#36?d!#36Dd!#36A`!#36<d!#36-!#3#<`!#3#:!ui$f!#3#-^!#3#6f!#3#?`!#3#D_O2S;g!#3&$h!#3&/h!#3&2h!#3&-f!#3&Q;_Q!+XK;!~_'!,O;6S;iO1S;j!~a8jO2S;k!~aB_!~a&k!~a~!~aB_!~a%l!~a`l!~aol!~ad!yO$m!}7,m!~a6m!~am!t=$n!~a-!s2$S;o!tP,o!~a6o!~a@n!~aEn!~aBj!~a=n!~aIj!~a4;g!~V/_!~V7g!~V@j!~VEi!sI%S;p!~S0p!~S3p!~S/g!#>W^!+bJ,6!~E6q!#N1+!sd%f2Q!#\VA!sY+!#\['!#O]7!sJ&!#Ob/!#th+;r!#OgL!s94!#Oqi!%Q'+!#M[:r!#M[4sQ!#Ot'!#4x~!#4x0!%ZE$;!#Lr_;t!#M^k!vW'S;u!#5MGtQ:`!#5M`qO2S;v!#3{+v!#L%1!yo-w!#43&v!s<,!#5bg!tR$x!#5b,!s2$S;y!te,y!#Mh5!,[%&S;zO2S;{!tm'yQ;z!#5z<xQ;z!#5zAxO2!t++!#4B-!|=&!#`6&|!#5{6xO!#Mn8!su>!#`81}!#Ak+!v7$~!#6;-q!#6;6~!t,@!#`-$<0!#6<5!sI&!#`3%<1Q!#rT31rQ1D!t]$CQ1oO2Q7AO3O2S<!#rE'S<3!#6Z%<!sk$4!#6]+!tf-!#N;_!s%$;!,9=%S<5!#6e,<!-7~7!#a'14Q!%%b9<7O1S<8!#Bj6<8O2S<9!#Bj@!tL$O5Q<9!#Bj~!#Bj?<!#m0$<:!#4+^<:!#Bjm<:!#Bjb<6O2S<;!~\+<;!#Bj4<;!#Bjk!t=%<!#4-+!s2%S<=!tP,=!#Bj4<=!#Bj><<!#BjC<<!#Bj@<8O!#Bj:!sa%!#BjC!sh,!#NM1!ui%>!#3`,<!#lr6<>!#Bu>!tn-!#Bu:<7!sI%S<?!#3b-<?!#Bu1<?!#Bu,!tD&!#Bu[!#3#0@Q!,&M+!#BaC!sT$!#B\'!~/~!~/>@!~/%A!~/`A!~/oA!~/d@O2S<B!|],B!~/6B!~/m!t=$C!~/-!s2$S<D!tP,D!~/6D!~/@C!~/EC!~/7!#>m%<E!}~7C!}~>!#>W1<F!}u,!uW$G!}u/@!}u7G!t\6!#>M%H!}l8!#>H&I!}d0I!#>&+J!}g'IO2S<K!}j,G!}j9!$v~+!th0!$2e%!#Y1:!s2%!,2S7S<LO2S<M!t=$S<N!u5/!$2r$O3i2Q3ds!%\p$QQ<M!#3@<<L!~|&<LO1S<O!#>H7OO2S<P!#>HAL!#>H%P!#3?~!#3?@L!#3?$Q!#3?_Q!#3?nQ!#3?c!x[$R!}m,R!#3?5R!#3?l!t=$S!#3?,!s2$S<T!tP,T!#3?5T!#3??S!#3?DS!#>HAO!t#&!#3H5S!#>HH!sh+!#>H'<M!#3F-L!#3F,!|d1!#>0-!tV,!#3B4<M!#3B$U!#3B/U!#>$2U!#>$-M!#3<7O4Q82g03X:Q1af4O2g03Yc!s2&Q:7!vf2!#3S5!#Z7'C!#3D2VO2S<W!w3%<I!$|c$!sr>>Q!,_U+S<XO2S<Y!$/>$;DO3!#3_=V!#?]OV!#?]~!#?]HV!#3D$Z!#3D_Z!#3DnZ!#3Dc!x[$[!}r,[!#3D5[!#3Dl!t=$\!#3D,!s2$S<]!tP,]!#3D5]!#3D?\!#3DD\!#3D&!#?J8\O2Q<Ff0Q<W!~P/V!#>p6!|$'!#>]+<IQ<JQ!#>%-W!#HmQ<X!$B+0!{rBX!$Ad~!$AdG<X!{r%^!{r`^!$Adm<^!$Adb!#4j$_!zH,_!zH+!$Ad'<_!$Adk!t=%`!{r-!s2$S<a!tP,a!tP,!$Ad&<a!$Ad><`!$AdC<`O!$Ad%!$A=7!sE$;@f0Q<Y!{r/X!{r7!#87&!$@$+;DQ;EQ!$?L,!sJ&!#:_4O3!#:F>>Q1>Q!,o~&S<bO2S<c!#`S,<2!%>d'!#;-@>Q14Q!/$21<dO2S<e!#;%+S<f!ssJ!,l\-S<gO2S<h!sn/i!tcM!#I@'!%U,7<jO2S<k!#A&5!su$9z!xk%S<lO3S<m!tBH!s%'2I!t=5nO2S<o!t=;2k!t='pO3S<qO2S<rO2S<sO2!#5,=b!#r@S!sY,!#>'+!#o]~!#o]:<b!#57$!#nq_<!#o]H!#o0H<!#o0c!|T%!$be+<!$be+!#nx'<u!#nxp!tB%v!#5<,!s2$S<w!tU,!$bo+!#n`'<w!#n`><v!#n`C<vO!#n`-!#nH7!sJ$;}f0Q<c!#5A-b!#5A6!#4'/!#m@+<1Q<3Q!#lA,!sO/!#>?47Q<fQ<s!|A>d!#G<Od!#G<~!#G<Hd!|7%x!|7`x!#G<nx!#G<cdO2S<!#vZ+<y!#G<5y!#G<l!t=$z!|2-!/+a$<{!tP,{!#G<5{!#G<?z!#G<Dz!#G<@z!#G<'e!|,/d!|,7e!#G<Ee!#G<97Q<iQ<r!{{>g!{{Pg!{{~!{{Jg!{{%|!{{`|!{{o|!{{dgO2S<}!zQ,}!{{6}!{{m!t=$~!{{-!/4p$=0!tP+=0!{{5=0!{{@~!{{E~!{{A~!{{+h!{{/g!{{7h!{{Fh!{{=mQ<q!{{>!/;:&9zO1S=!$kK7=!vP$2O!#eo@j!|>%=2!|>~!|>Bj!|>$=3!|>_=3!|>n=3!|>djO2S=4!zl,4!|>5=4!|>m!t=$5!|>,!s2%S=6!tP,6!|>66!|>?=5!|>D=5O!#eo?=!$zW&!|Z5!sa%!#eoC!sh,!#eo+k!}2/j!}27k!tc;:!tc1!}N&lQ!#ei-l!#ei2l!#ei-k!#Z|RnQ1QQ2l!}X72lO2S=7!}XBn!}X&!#:p~!#:pAn!}X%8!}X`8!}Xo8!}XdnO2S=9!|-,9!}X69!}Xm!t=$:!}X-!s2$S=!$1=+=;!}X6;!}X@:!}XE:!}XA2l!}X=:!}XH!sh,!}X,o!}X/n!}X7o!}X?!tc-!}X&!$K</<!$K<2<!$K<-!t%&!#\b5!s$$!#\f:80Q2kQ1mQ5mO1S=<O2S==O2S=>!$wN5!#YW&2TO1S=!$#n$2S=@!#],<!t,%5MO2S=AO2S=B!uw6Z!sm%CO3S=D!spBdO2S=EO2S=F!sp%!s]%G!s]A4{O2S=HO2S=I!#@-%IO3S=J!v2?!zy$KO2S=L!sZ/!uB$NO2S=O!#[N>==!#iU%=?O1S=P!#@97PO2S=QO2S=R!#5b>!sr$O5Q=Q!#is~!#is:!s/%eQ1lQ2kO2S=S!s4&!yD%TO3O3S=U!#5{_U!#j4m=U!#j4b!{h%V!#4Q+V!#4Q'!#j4'=V!#j4k!t=%!$rZ,!s2%S=!$rZ+=!$rZ+!#j4'=X!#j4>=W!#j4C=WO!%+r?=P!~@'Y!#5~6!$rJ/!%+j;!sk'!$3w'=Zf0Q=!$>c-==!#6%5!#4/7!#@[+!ti+[!#6+'=@!#6+-=@!$3e'=\!#6/%=@O2S=]!#62'!t2&!#KO6=DQ=O!~<>AQ1QQ2!$IZ728O2S=^O2S=_!~4@A!#@p%^!#@p~!#@p:!|9%!~%'!#7H$`!~%%a!~%`a!#@~na!#@~b!#9l$b!|W,b!#@~5b!#@~k!t=%c!~%-!,vm$=d!tP,d!#@~5d!#@~?c!#@~Dc!#@~A!$G{%S=e!~%7c!#A%H!$In1S=ff0Q=B!~%/A!~%7B!#A+?!ti+g!~%,C!~%0C!~%,h!~%'CO2S=i!~%,B!#VR;=GQ=N!~%>E!~%+!}fBE!}f~!}fSdO2S=j!}f%k!}f`k!}fok!}fdEO2S=l!|<,l!}f6l!}fm!t=$m!}f-!s2$S=n!tP,n!}f6n!}f@m!}fEm!}f'!}G9mO2Q!|l%F!|l/E!|l7!#G/&!|M0=hQ!|+/F!|+=JQ=!$FI==H!#hUN!sT$!#hU~!#hU?!|1':q!{~%o!{~`o!{~oo!{~dHO2S=p!zT,p!{~6p!{~m!t=$q!{~-!s2$S=r!tP,r!{~6r!{~@q!{~EqO!#hX>!sE$<Ff0Q=I!{~/H!{~7!#OP&!#hX=!sJ&!#]mL=K!{uPK!{u~!{uL!#9$$!#R,$s!|$%t!|$`t!|$ot!|$dKO2S=!$'h+=u!|$6u!|$m!t=$!$'c,!s2%S=w!tP,w!|$6w!|$@v!|$Ev!|$Av!|$+L!|$/K!|$7L!|$FLQ!#\=>ONQ:7Q:8Q:?Q76!s2$9Q:>Q7:Q82Q:<Q:=Q:7Q9wQ:;Q6nQ!'8?%!$ZW%::Q:6!&W@,xQ1af5Q9zQ:6!&Lu+Q:6!#]L=9z!#V~%xO2S=y!#P;$!#\yA9z!#LW%zO2S={Q!#Zt,|!s]BdO2S=}O2S=~!s]->0!s]A4{O2S>1O2S>2!s]/3!sZ>!}_$>4O2S>5!sZ/6O2S>7O2S>8!#\f?xQ1MQ=Pf2Q!#\CAx!#\C~!#\CM9zO2S>9Q!#\8%>!$sz_>:!#\8m>:!#\8cxO2S>!#ic+>!#ic+!#\8'>;!#\8l!t=$!$sz,!s2%S>!$sz+>!$sz+!#\8'>=!#\8>><!#\8C><O!#\8%!#[q7!sE$!#[>$y!#4K-x!#4K6!~%'!#Zw/=\Q!#ZV-y!#ZV<|Q>8!|+>z!#=VOz!#=V~!#=VG>9Q!#Z5%>>!{~`>!#=Km>>!#=Kc!~R$?!zT,?!#=K4>?!#=Kl!t=$@!{~-!s2$S>A!tP,A!#=K4>A!#=K>>@!#=KC>@!#=K?!sE$!#=K${!{~/z!{~7{!#=KE{!#OM;>0Q>7!{~>}!{~P}!{~~!{~M!#XM$>B!{~`B!{~oB!{~d}O2S>C!zT,C!{~6C!{~m!t=$!&b_,!s2%S>E!tP,E!{~6E!{~@D!{~ED!{~AD!{~+!%9]-=}!{~7~!{~F~!{~=3Q>!%}e=>1!{~O!sT$!{~~!{~I!#XM%>F!{~`F!{~oF!{~c!#Gj$G!zT,G!{~6G!{~l!t=%H!{~-!0KD$>I!tP,I!{~6I!{~@H!{~EH!{~AH!{~'>2!{~->1!{~6!#K7'!{~>!sJ&!#XML>4!{uP4!#8u~!#8uK!#XB$>J!{u`J!{uoJ!{ud4O2S>K!zK,K!{u6K!{um!t=$L!{u-!s2$S>M!tP,M!{u6M!{u@L!{uEL!{uAL!{u+5!{u/4!{u75!{uF5Q!#XB?!s$%3!s624i2R4Kti!&+8$RO7Q7kg03[LS>NQ6lQ>Ng03\:Q9nQ9oQ7BQ9q!%2p$Q7DO2i2S1fpB012Sg03]ZQ3XQ6l!|5~!|5&!&J6+!sS@!&Iw$!#sy$i!&Ub,!zg?8[Q7uQ3X!sX%!z42O3Q9rg03_CfLO1O6O6g03a1S>OQ1cQ9kQ9lQ!'Gx+g03bWS>PQ9gO1!'H&4Q7DO3ei2T3EQM!vc$Ti2U2HK!s2$Ui2V2HR!s2$Vi2W2M0!s2$Wi2X2R!s2%XOMi2Y3KN!ts%Yi2Z3P0'!s3$Zi2[3HL!s3%[i2\5vals!s5%\!t0%!t&']1!tM%]i2^1!t@%^!'KF+9Jg03d;!'h-+!'KI,9Xf1g03eg!'hL,4Q!v+23!v++gS!'ht-f2!v-+C!v-+!&sH-i2_2M'pB112_i2`2R!s2%`eOPQ!w89Q6[!w-0?!s~$6mO3e!sX;>PQ6e!we2!s]-!w^%!vN/!wL%!wF,a2KN!vt$a!t137!tc'YO2f6!t++9!t+,i2b4SPhi!sf$bi2c4SPlo!s4$c!wj1d2P!xb%di2e2HL!s2$!tl%]!wx%i2f4vals!s4$fi2g3fd!$#_$go").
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
      realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x21d78) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model0) KA.

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)

End Pilot.
