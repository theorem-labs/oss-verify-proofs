(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ModelAmb.
From Stdlib Require ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress3_fuzzer_ubsan.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SimInv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ExitSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SpecConsts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibKnowFrame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ExitBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Exit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8MainEntry OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibTail OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ReadBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U8PilotOOM.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require SymDriveKN.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8 Require U8LfReadErr_defs U8LfReadErr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8 Require Import U8LfBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U8LfOom () := KReplay.lz_vm "#%&aI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option!v<45Logic2or!s@;eq!v,@Z02!tB<3nat00C!ta<lengthK!se@2!sEA1C89OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6SymRun7vals_evC9!t0t=SymExec2Sound4SX2S7regs_okC;!t<t4UnpW4MrP8;U8LfReadErr>S0!s0&_tail3ENVC:!tJ~7U8LfOom6srOOM0!vt~!vt/know_ok!|v;?!s<23Run<run_segments!v1v5WorldRTgtO_!sl:_!sh$1M?loaded!t\,!{SvRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!{$~P88U8LfBase5knLF0C56Stdlib6ZArith6BinInt1Z2leC!#9Y?;bv_unsigned!v0v8ShapeAlg4TSet!~3~!~3,3srA!t7~!t7-knAI!vQ~8realizes00K!#3:M6config!#:,w8PropExec4mkst!t/~c3fx0!zxA7Z_to_bv!tT~c7seg_romC!#?u68eq_ind_rK!#Ck@2I!#9Vt8!#9V&3SX26kentry00K!t7~!t7/1!t7~!t7$5saddr!t6~!t6&4expr01!#E&?!tS~!tS/2!tS@3!xI~!xI05!t7~!t706!t7~!t707!t7~!t704!~fB!#77wSymDrive6rz_run!#;?~8@!#I%,_defs4FUEL!tA~!tA65STOPS!u]~!u]7scr!#6Z~!y\$9sym_state01I!#3x~!#3x'0!#5/~!#5/+3K!#VW?5Instr5aluop!up~!up&6s!#;q~!#;q-!t7&!uH~!uH%8sidecond!uJ~!uJ&7scripts!#Zy=4bool!#ZC-!#Z]1!s`>prod00I!|u~!|u2!t:~!t:%!vN+0K!ulA1C!y;~!y;%ym_execK!x#A!tW~!tW%5carry!t4~!t4%s_log!ub,5Lists7ListDef6Foral!ucy!#[>58sc_denot!ul~!ul$6s_regs!uL~!uL-9mem!uM~!uM-4s_pc!#Aqu4Spec5t_die!t+{7msg_oom!#a%J5State4m_f!x4w4UnpW>U8LibStdioCall@stdio_call_sound!#Ez~8blobs_ev!#Z=~!#Z='4resB!#]i~6t_exit!yS{9exit_code!#V|;transI!y@~!y@-9!y@%res00!z[~!z[/:!z[,!#:V;!#sR&1!vC87f_equal!z/~!z/,7resB_eq!#A374Tru!#uj4!sB/0I4!#fC%9micromega:ZM!s1';!#fX$!u3$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Cw<uni!t\?4kind01K!tXL!sQ77EnvRing5PE!#Y[%!stB3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker!#6x%!sX@=!sX0C!xO<4find!#?P~3SX26edenot!#K6~3SX23env!#C+w!#3s65sc_wb!t;~!t;4p!znE4!znI!{`F1!#s%;3sub!sC<6of_nat!#{h~!#{h,u_small!#53?1!#4mE5!vUI5!vUE7!#7W73and0!#vs>t!w4=pow!y{~!y{/4sc_l!uYE3!tz=add!#Tx8or!#P9~!#P9$6a!#J}$!u759SatDivModCZ_mod_nonneg!s,&!{2=modulo!yVF8!#?UC2!ut~!ut&_base!#S0~3SX25a_off!#FAu9!#Ik&X>!#8{$_add_lit!#6`~!#6`1sp!|x~!|x3s!#OKP9TASK_SIZE!#|4~3rdn!uz{:U8PilotOOM;!#RF%_img!yb~eX8kimg_rdn!~t+!#Zy$4List9nth_errorI!wQP7FdE!#g;$!x1Rfd_lookup!s^Q5m_fds!{n~!{n3fdK!v/Y1!uOQ@m_channel_reader!seQ8m_halted!wMRm_vm_lazy!z9xhapeLaws>!#UD$_has_nil!yyQ5even!$Dn>3app!#Yq~9junk_vals!tQ23Nat3add!}m~eX@!tL+_!$GN$!}u7:!sA%_!v$y!t[,=!$G2%_app_l!#V52Peano2l!#?]6;ZifyClasses;rew_iff_rev!sQB5mkrel!#?|24Znat5Nat2Z6inj_ltK!#]A}!$8Y+3!#^P~6t_em!#^P|1W!$7x@6bv_a!#R\w4UnpW6U8Exit:ref!~i%Z!#;2~X8know_nth!#N;~!#N;+9!$-D$_ok!#wc9x!#]T92ex!#vIw!w:$;U8StdioDefs;!#d?%mmon!#bb|:!xT%Base:file_clean!uV~!uV+>stdout_pending!uYx!#Is/2evK!#R=;!$:Uv!xAA!#P`~!#P`$sr_getK!$^rC!$Fy~c4getr!t/v!$[1&reg_val!#A{J>Riscv!sE+8store_ok!#52~X<kwr_!t8+!zB76!$GC$!u<Z@word_to_le_bytes!#B:~9kread_rdn!$5g~!$5g+7!$'KA2!uc~e5!uc$I!#Al8e!#^S4!#@v3e!#:m~!#:m+4flat!{&~eX;!#]6$_lit!#7P~!$2h$ext!~3%!#4i>C!$R0%_!$Z2~!#3o'=!tb&_zx_id!#_<E3C!#9H~!#9H%5atx_U!t8~!t81R!#Q&~s<exit_leaf_eq!#^w~!#^w2r!t;~!t;3kn!t;~!t;/6sc_ret!#Dg}ReadBase@!$og%_by_index!#;%+!$9A03!#IUx!t^38all!$8&$!$Gq?3Sem5alu64!#A6~5v_add!${==N0!$`HA5bv_eq!$`lAbv_wrap!#TK'!#:-'divAZplus_mod_idemp_r!ug~c=!tY&64_mod!u,A@!#7i&!$jr~!$b|'alu_add!#WgA7!#X:%!#X6Dapp!#>>=8inj_succ!sJ>9is!#q}B>pow_po!sND:pow!sJ&!#yG?3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.

(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Strings.String.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SimInv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ExitSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SpecConsts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibKnowFrame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ExitBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Exit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8MainEntry OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibTail OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ReadBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8.U8LfReadErr_defs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8.U8LfReadErr.S0ReadErr_tail OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8.U8LfReadErr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LiaFast.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
  (* [comment removed for export] *)
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition KEPT_OOM : list nat := [2; 3; 4]%nat.
Definition srOOM0 : list expr := Eval vm_compute in sr_after_call_j srRE_base KEPT_OOM 6.

(* [comment removed for export] *)
Definition ssA0 : sym_state := SS 0x14b6c srOOM0 [] knLF0 39.
Definition rA {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssA0.
Definition srA {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rA)).
Definition knA {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rA knLF0.
Definition ssA0' : sym_state := SS 0x14bac srOOM0 [] knLF0 39.
Definition rA' {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssA0'.
(* [comment removed for export] *)
Definition resB {RCa1 : RunCtx}  : stdio_res :=
  Eval vm_compute in match stdio_call 39 srA knA with Some r => r
                     | None => SCR_ 0 0 0 (ELit 0) (ELit 0) (ELit 0) (ELit 0) (ELit 0) (ELit 0) (ELit 0) [] [] end.
Lemma resB_eq {RCa1 : RunCtx}  : stdio_call 39 srA knA = Some resB.
Proof. vm_compute. reflexivity. Qed.
(* [comment removed for export] *)
Definition srB0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sc_sr resB.
Definition knB0 {RCa1 : RunCtx}  : list kentry := Eval vm_compute in sc_kn resB.
Definition ssB0 {RCa1 : RunCtx}  : sym_state := SS 0x1c680 srB0 [] knB0 71.
Definition rB {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssB0.
Definition srB {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rB)).
Definition knB {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rB knB0.

Lemma itinerary_oom {RCa1 : RunCtx}  :
  (s_pc (fst (fst rA)), snd (fst rA)) = (0x1c914%Z, [])
  /\ (fst (fst rA')) = (fst (fst rA)) /\ snd (fst rA') = []
  /\ (sc_ret resB, sc_f resB, sc_fd resB) = (0x1c680%Z, 0x23fc8%Z, 2%Z)
  /\ (s_pc (fst (fst rB)), snd (fst rB)) = (0x1a444%Z, []).
Proof. (* [comment removed for export] *)
  repeat apply conj; lazymatch goal with |- @eq ?T ?x ?y => vm_cast_no_check (@eq_refl T y) end.
Qed.

(* [comment removed for export] *)
Ltac oom_exit_pre HL P0 MFS :=
  lazymatch goal with
  | HR : regs_ok ?E ?sr ?R, HK : know_ok _ _ ?M ?kn |- realizes _ (mkCfg _ ?model) _ =>
    apply (rz_conseq (run_segments RSEGS rc_inp rc_sp rc_mb) _ (t_emit (W 1 []) (t_exit (bv_and (Z_to_bv 64 2) (Z_to_bv 64 255)) (m_fs model))));
    [ | try rewrite MFS; apply exit_leaf_eq; lia ];
    apply ref_exit_Z;
    let Ktid := fresh "Ktid" in let Hst := fresh "Hst" in let Htc := fresh "Htc" in
    pose proof (know_nth (run_segments RSEGS rc_inp rc_sp rc_mb) _ _ kn ltac:(let i := kidx kn (is_krange (EVar 5)) in exact i) _ HK eq_refl)
      as Ktid; cbn [kentry_ok edenot ev] in Ktid;
    lazymatch type of P0 with vals_ev _ 0 = ?sp0 =>
    exists (Z_to_bv 64 (bv_unsigned sp0 - 128)), (Z_to_bv 64 0x74300), (bv_unsigned (ev E 5)),
           (Z_to_bv 64 0x949c8), (Z_to_bv 64 0);
    split; [|split; [first [reflexivity | assumption] | split; [first [reflexivity | assumption] |]]];
    [ constructor;
      [ regv HR (2 : reg); rewrite edenot_add_lit; unfold adenot, v_addi; cbn [a_base a_off edenot ev];
        rewrite P0; f_equal; lia
      | regv HR (4 : reg); reflexivity
      | regv HR (10 : reg); reflexivity
      | rewrite u_small by lia; lia
      | rewrite u_small by lia; lia
      | rewrite u_small by lia;
        pose proof (kwr_store_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E _ kn ltac:(let i := kidx kn (is_kwr_cov (EVar 0) (-272) 144) in exact i)
                      _ _ _ (-272) 144 HK eq_refl ltac:(lia) ltac:(cbn; lia)) as Hst;
        unfold adenot, v_addi in Hst; cbn [a_base a_off edenot ev] in Hst; rewrite P0 in Hst;
        replace (bv_unsigned sp0 - 128 - 144)%Z with (bv_unsigned sp0 + -272)%Z by lia; exact Hst
      | lit_u; lia
      | lit_u; lia
      | cbn [ev]; cbn [ev] in Ktid; lia
      | lit_u; change (475904 - 168)%Z with 0x74258%Z;
        krd HK 0x74258%Z 4%nat Htc; rewrite Htc; cbn [ev];
        rewrite ext_val_zx_id by (change (2 ^ (8 * Z.of_nat 4))%Z with 4294967296%Z; cbn [ev] in Ktid; lia);
        rewrite Z_to_bv_bv_unsigned; reflexivity
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | exists (Z_to_bv 64 0x23fa0); krd_solve HK                       (* [comment removed for export] *)
      | left; split; krd_solve HK                                   (* [comment removed for export] *)
      | repeat split; krd_solve HK
      | repeat split; krd_solve HK ]
    | left; split; [reflexivity|];
      exists (Z_to_bv 64 0), (Z_to_bv 64 0); repeat split; krd_solve HK ]
    end
  end.

Ltac oom_stdio_exit HL P0 RES_EQ FD2 MFS :=
  (* [comment removed for export] *)
  lazymatch goal with
  | HR : regs_ok ?E _ _, HK : know_ok _ _ _ _ |- _ =>
      let En := eval hnf in E in change E with En in HR; change E with En in HK end;
  lazymatch goal with
  | HR : regs_ok ?E ?sr ?R, HK : know_ok _ _ ?M ?kn |- realizes _ (mkCfg _ ?model) (t_die msg_oom ?fs) =>
    lazymatch type of HL with length ?vals = ?nv =>
    lazymatch type of P0 with vals_ev _ 0 = ?sp0 =>
    lazymatch type of RES_EQ with stdio_call _ _ _ = Some ?res =>
    lazymatch E with Env _ ?ebs =>
      unfold t_die, W;
      apply (stdio_call_sound vals ebs sr kn R M model res [] msg_oom
               (t_exit (exit_code 2) fs) HR HK (eq_trans (f_equal (fun n => stdio_call n sr kn) HL) RES_EQ));
      (* a worker (A1): [res] is now an application of a threaded definition; unfold its head constant *)
      (let rec hd t := lazymatch t with ?f _ => hd f | _ => constr:(t) end in
       let h := hd res in cbn [sc_f sc_fd sc_ret sc_wb sc_wp sc_bufp sc_bufsz sc_s sc_l sc_sp sc_sr sc_kn h]);
      change (Z.of_nat (length msg_oom)) with 19%Z; change (Z.of_nat (@length byte [])) with 0%Z;
      [ cbn [edenot]; lia
      | cbn [edenot]; lia
      | cbn [edenot]; lit_u; reflexivity
      | lia
      | left; rewrite edenot_add_lit; unfold adenot, v_addi; cbn [a_base a_off edenot ev]; rewrite P0;
        rewrite (u_small (bv_unsigned _ + _)) by lia; lit_u; lia
      | left; rewrite edenot_add_lit; unfold adenot, v_addi; cbn [a_base a_off edenot ev]; rewrite P0;
        rewrite (u_small (bv_unsigned _ + _)) by lia; lit_u; try lit_u; lia
      | cbn [edenot]; lit_u; try lit_u; lia
      | cbn [edenot]; lit_u; unfold TASK_SIZE; lia
      | cbn [edenot]; lit_u; try lit_u; unfold TASK_SIZE; lia
      | reflexivity
      | cbn [edenot]; change (length msg_oom) with 19%nat;
        rewrite (kimg_rdn (run_segments RSEGS rc_inp rc_sp rc_mb) E _ kn ltac:(let i := kidx kn (is_kimg_cov 0x10320 19) in exact i)
                   _ _ 0x10320 19 HK eq_refl) by (cbn; lia);
        apply U8PilotOOM.msg_oom_img
      | apply FD2
      | (* a worker port727 (): LibWritev's channel-reader premise (the section's Hrdr) *)
        first [reflexivity | assumption]
      | first [reflexivity | assumption]
      | first [reflexivity | assumption]
      | apply t_exit_has_nil
      | clear HR HK; try clear R M;
        let R2 := fresh "R" in let M2 := fresh "M" in
        intros R2 M2 HR HK;
        let srX := eval vm_compute in (sc_sr res) in change (sc_sr res) with srX in HR;
        let knX := eval vm_compute in (sc_kn res) in change (sc_kn res) with knX in HK;
        let ret := eval vm_compute in (sc_ret res) in change (sc_ret res) with ret;
        let vals2 := fresh "vals" in let HL2 := fresh "HL" in let Q0 := fresh "P0" in
        set (vals2 := vals ++ junk_vals R2) in *;
        assert (HL2 : length vals2 = (nv + 32)%nat) by (subst vals2; rewrite length_app, junk_vals_length, HL; reflexivity);
        cbn [Nat.add] in HL2;
        assert (Q0 : vals_ev vals2 0 = sp0) by (subst vals2; rewrite vals_ev_app_l by (rewrite HL; lia); exact P0);
        clearbody vals2; clear HL P0;
        let NX := eval vm_compute in (nv + 32)%nat in
        OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveKN.run_block_gen_kn FUEL STOPS scr0 NX false;
        oom_exit_pre HL2 Q0 MFS
      ] end end end end
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section OomTail.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variable sp0 : word.
  Variable BL : list (list byte).
  Variable model : Model.
  Hypothesis Hvsp : valid_sp sp0.
  Hypothesis Hh : m_halted model = None.
  Hypothesis Hlazy : m_vm_lazy model = [].
  Hypothesis Hfd2 : fd_lookup (m_fds model) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)).
  (* a worker port727 (): the launch's channel reader (LibWritev's premise), form (B). *)
  Hypothesis Hrdr : m_channel_reader model = true.

  Let SPlo : (0x7fff80000000 <= bv_unsigned sp0)%Z := proj1 Hvsp.
  Let SPhi : (bv_unsigned sp0 <= 0x800000000000)%Z := proj1 (proj2 Hvsp).
  Let SPal : (bv_unsigned sp0 mod 16 = 0)%Z := proj2 (proj2 Hvsp).

  (* [comment removed for export] *)
  Lemma oom_sym : forall (pc : Z) vals R M,
    (pc = 0x14b6c \/ pc = 0x14bac)%Z ->
    length vals = 39%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srOOM0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knLF0 ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 pc) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_die msg_oom (m_fs model)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U8LfOom ()) [] "#,Xdp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g000NS11g000nS12g001QS13g001oS14Q!s%1g002TS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;O1S1<g0039Q!st$3eS1=!sk$!sc&>O1S1?Q1;O2S1@Q1;g004JS1AQ12Q13Q!t#%BO1S1CO1pB1!u#$Dg004lS1Eg005FS1FQ10f3g005`S1G!tv'=Q!t:&!s/8!sJ%!tN$HO1S1I!t_%J!s,%KO1!s$3S1LO3Q!t:&Q!t59!s+%!sc$S1M!sf3NO3O2Q1Fg006>S1Og006]S1PQ1;f3O2g007=S1QQ!s%~!s%9g007\S1R!tu%S!s,%TO1S1UO1S1V!s7%W!u>'X!s,%YO1S1ZO1S1[!uZ,\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1oO1S1p!wN&;g008;S1qf4Q1RO2p,3sp0O3g009]S1rg00;KS1sp,2BLf5!w$$=GS1tf4!sK$?3S1ug00@ag00AZg00Chp,4RCa1O1g00EI!s4/Fi!s4+O4S1vQ!t#'6O2f4g00HIS1wO4p,4SPlog00J5S1x!y@-!s%z=!s%O!}-&yO1S1zO1S1{!x$'|O!{W4}!s93!s$SS1~g00JQS20Q1:!wf&2S21O2!vE$hiQ1xQ21!vC~!vC&!s%A9O1S22O1S23!u9424!s955!s736O1S27!sO3!s$3S28!zC$K;S29Q1@Q1DQ1r!y_+<!sC$L\S2:!z%+f1O3S2;Q1uQ!z1-=O2f1g00NES2<!zU/2=g00OnS2>Q1vg00QUS2?g00RJS2@g00SkS2Af3g00UKS2BQ1:!#4x0!#5r-!s2/!s/+yO1S2CO1S2D!uJ'E!ua9FO2f2g00V1Q1vO1S2GO5p,5modelO2S2Hf4O3!#7x$!s+%i202M'pB1120i212R!s2%1S2IQ1E!#6x%<Q!#7,,<Q1NO3Q!uc$Q2?Q2@Q2Af;Q!uO$!vC$:Q!tE1f2O3f8!se&=!sr$g00WUS2JQ10Q1LQ10!sv3=!sv&!zx$Kf<!sy34O3i222pcpB0122S2Lg00X3S2Mg00XSS2Ng00Z<S2Og00[eS2Pg00]MS2Qg00_4S2RO!{g5!}|A7O1S2SO1S2T!w9/UO1S2VO1S2WO1S2X!wW-2S2YQ1WQ2Q!t91=!t?4!xh8=Q1!{I$ZO1S2[!t<%\O1S2]!tN/^O!xt4_O1S2`O3S2aQ2MQ2NQ2OQ2PQ2QQ!un5!t:$!u2%b!sk/cO2S2d!u5$!sq$e!sqH!st%!v,$fO1S2gO!v,0h!v,&2RO!|r$i!s{E4Q!sk/S2jO2S2k!sn2l!snG!s%>!v}%O1S2mO1S2nO1S2oO1S2p!s>'q!tR/rO2S2s!v:,t!tMH!xD'!s{'O1S2u!s1,vO2S2wQ1T!yF'=!s%~!s%W!#:8/S2x!s5/!s=,y!s=7!s$SS2zO3S2{!vv/g00_RS2|Q1RO1g00a9S2}!v}-{!se+2S2~!wc$|Q1dO1S30O3!wh1!sk%Q!sf04Q1zO1S3!tU,2S32!sn'cO1S33!snG=Q2C!u>+34!sn%5!~f<2f!uo036O1S37!t7F2DO1S38O1S39!t}':!t5-=Q2ZO1S3;O1S3<O1S3=!u5I1!#4,'!#@G$3>O1S3?O!v70@Q1WQ!sxI4Q!sc%S3AO1S3BO1S3C!sl%D!t~-!t;&E!tsJ4Q!tf%F!tf1G!w/74!sa3!u\%38!sb-!s$0S3HO1S3I!vOM!tZ$!#L7$3K!t],L!vE$!z>J!sf%!sc,M!sc$!z3J1H!u3,N!sf%O!z{'bO1S3P!snGIO1S3Q!tQ,R!si'aO1S3S!siF3;!u9/T!sf'[O1S3U!sf=2m!sW%V!sW'!zz$W!{nGSO1S3!#M6$3Y!sl%Z!xt4!{=+4Q1MO1S3[!w2-!sa$\!t:'g00aW!t9+1GQ1!|s$]O2S3^!sI+c@S3_!sL,~Q28O3S3`!sG+diS3a!u'3!#Co-!s%2=!s54!zc%!#Ru5!s$3S3!xP$cO2Q1GQ!s3%dO2S3!#=K&!tx&S!tx%!#Ioh=Q!#Ha2!s$F3S3f!tb'a!#=BU!#BZ$S3g!t-:2!soH!#Ge8!sg%S3h!x1+fRS3iQ1GQ24O1S3jQ!#CM8!wt-!wz&!#D4%S3kO1S3l!s4'm!t9/S3nO2S3o!{G1!v,&3nO2!#9%;1!#7J-!s+'2]O1S3!#@>&3!#@>%S3rO1S3s!tE/t!wN%u!wN'i!#@853mO1S3v!s]/wQ2jO2!s[<!#Dl-Q2c!sP<=Q!#GJ-Q2r!sP?!#BT,Q2v!sP9=Q!#A|+!u@6!vQ/2n!uA%x!s,%!#@9'S3z!s,%{!t13=Q!sA%!s3&!s|0!xY%!#A=/S3!#U$$!sl4!s_5!ti+3C!sh/!s$,!uB=!s5+4Q34!tE%}O1S3~O1S40!sp4!vT:!s|/40O1S4!tOL=Q!t:%2!sO%S43!t=6!#G3=!so'!t@3S44O2S45Q1TQ2|Q1UO1S46!#8R'!y75!tG/!t}7!sK%2O1S47!t/%8!tx6!s~68!s~A=Q4!#Vw2!|$=!sc23!#Gn'S49!si/S4:!t:649O1S4;!t8F=Q!sM/!w84!xc414Q3!#KQ+4<!tZ/!t7@!t@/!s\$S4=!s,%>!tL+3t!xw:!s?$!#=z%TO1!xK<!vJ%rO1S4!#EQ,!uh4?!t~6!z85=!ux4!t,%!#3f,!s$'S4@O2S4AQ1Q!#=M%!#Pu&!w=<!s++!#T;$S4B!sw1C!y$@!s%/=Q2\!ta5!s$-!wY+_Q46!s}$5!uY%2xO1S4DO3S4Eg00h;S4FQ2NO1O3!s$=S4G!sE?!s$,S4H!sC?IQ11!t;$g00h[S4J!#^G$j>S4Kg00l1S4Lg00meS4MQ1LQ1tQ1wQ1pg00oXS4NQ2FQ2Mg011DS4O!y1$VO1Q2MQ4OQ3I!s/%g012kS4Pg014RS4Q!#B6+Q!#Go3!#J3,S4!#Uz$4S!sv&!#J;>!wR118!wP>1S4T!sx,4:O1S4U!s7'|Q1X!u7+2QQ2F!s4,|Q1Y!uS,E!s/'=!s/'7!tv@!}y29!tj;VO1S4W!t'32`!tT-]!tb0^!s40_!s40`!t~,!tu433!s/'0!sX-eO1S4X!s7-fO1S4Y!s7-gO1S4Z!s7-hO1S4[!s7-iO1S4\!s7-jO1S4]!s7-k!tt0l!s40m!s40nO1Q4FQ4O!{wA!s$G!zh%5>S4^g016gS4_Q!#`v%`!#3'$4^Q4_Q!#^{+!s:-!#^?0!s?-k!s?;s!sl6!#[l$z!s:0~!#Px-!s:%!#Wd$!#PO&!s:&5!s:$7!s:0:Q!#T{,!s:&@!s:6D!s:$E!s:0G!s:$I!s:0L!tZ6M!tZ6O!s:$P!s:0R!s:$S!s:0T!s:$U!s:0V!s:$W!s:0Z!s:$\O3!xZ$^!xZMQ!#6T%!#OE%Q!#O,&Q!#MX+!#K}'!#J=%Q!#I0'!#Gp-3wQ3{O2Q!#6W4Q1pO5S4`Q4Fg018PS4aO1g01:;!s8%;eS4b!zd,!s-$b!#4h$cf0!s5$a!s=,!#nT'>O2S4df<Q2Gf=!#j?&f4g01<ES4eg01<_S4fQ4fg01=?S4gQ11!sq$O2S4hg01>kS4iO2S4jg01@US4kQ4hQ4iQ4kQ!sT,Q!u0$!s_%4Q4cO4S4lO2S4mQ1FQ!sb$A5S4nQ1vQ4Kg01B^S4oQ4LQ4MQ4N!#8D%!w]&!#8L$O5!sx+7Q4lO3dQ4eQ!tz$!#9F&!tz/p!s3$b!s3%q!tl$!s9+Q4k!sY3!vR,O4!vk+4S4rO2S4s!u'$qg01C>S4tg01DdS4uQ4`O1S4vQ1w!wF,Q4rO3dS4wf8f7g01FJS4xQ4ag01FkS4yQ1vf<Q4dO3O2S4zQ4zp,2Hhp,5Hlazy!#sy4@O2g01HZS4{!t?$f1O3!#sr1AO2f1f3O4Q1FQ1Df2g01JAS4|!sH+BO2f@Q4vO3O3f8f4f3f2f1O4!#pW24!#pW$g01L1S4}!t?$O2f3!#p_29O3ei233EQMpB0123i242HK!s2$4i252HR!s2$5i262M0!s2$6i272R!s2%7S4~OMi282KNpB2128f>f0O6i291H!sH$9f0O1!#rd+NO3Q!#r_%NQ2LQ!#?'+Q4J!y\%!yT&1N!#>o'!zD-Q!{}8!{q6Q!za'Q!z\'Q!zW0N!zWH!xl$Q!xM64~OM!ug/!ub,n20010!s#$211000!s'$i2:2HT!sL$:i2;1!s1%;Q29Q2I!x+3:!#u]%<O2f9!wy31!#wq,12;f0g01MVg01O4S50g01PTS51!sW+1O2S52!zM&2;Q2=g01QG!#zh%f>g01S?S53!yv$O1Q!#{W,Q!#{7,f3f2!sz'g01TdS54!sO,4FQ1CO1S55Q!tQ$VNS56g01X!#I0'!#fe$57O1S58Q!tn39f1!u>$YSQ1Ag01Z1S5:O1g01[dS5;!t7&Q!$16$>O2S5<!tw;O4Q!sW-p!sM=g01]VS5=Q5:Q!uB-!}\$^8Q1OQ1AQ5:O1Q1O!sy,f0!sx=i2<1n!xF$<Q5<Q1pf:O6g01^U!sK,6g01`BS5>g01`^S5?Q10!#8X$a:S5@!#4w$5@!ur$afQ10f!v?$Ag01bDS5BQ10!sB$bbS5Cg01cFS5D!s;'d1S5Eg01dPS5FQ5Fg01e0S5Gg01ePS5HQ10g01f;!}5$5O2S5Ig01f^S5JQ5I!v1$gES5KO7g01geQ!t$&Q5GO2S5Lg01hGf0f2Q4eQ4bQ4oO2!|r$bg01i9f0f2O2Q4oO3dg01ieQ10Q2Rf1O3O4S5Mi2=4__ff!|E$=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!vo$@!u%$xf0f0O2!{_$@f0Q20Q1!|:&Q2_O2S5NO2S5OO1S5Pi2A7__arith!sw$Ai2B7liafas!t0%BQ1x!si%g01jDS5Qg01kkS5RQ1qf>O1Q!{|+O2S5SQ2`O2O2S5TQ5TO2e!se+Q5QQ5Sg01mQ!y`01!sU%U!sL2o>!sL7VO2eQ5>Q!y$'Q!x{/Q5AQ!xj&Q5C!w^,EQ!xV$Q5GQ!xL&20kS5WQ10Q5IQ5IO3g021NS5Xg0225S5Y!w[%O2S5ZO4Q5KO7Q5LQ5!#4{$=!wP%!wG%!w?-F!t&%2XS5[!wJ%Q2RO3!wO%Q5P!w#%!vt'F!tM$[Q!vG&!sQ$e!s=-VQ5UO2g0235S5\!~4$CQ5!zN$]O1S5^O3e!#8s%3<!tN+f0Q3<O3i2C1z!ti$CQ4!yy$3<O2!xy03<!vq%_g023US5`Q3<!vy&!vv2g025CS5a!vm&!|l'25aS5b!w,9!wD>Q5ZQ5JQ!w&%3<O2S5c!w&+!s^@cg026ES5dg026lS5!uN$!sn%57O2S5fQ1:O3S5g!sv&!w|=g027OS5h!z\$R!tU$g027jS5iQ3<g028FS5jQ57Q1G!#PW$2S5k!vO%lf0!x805leO2S5mO6!x+&!{/-Q3=!s[%n!w]$e!sH5g028c!{Q7oQ!xd,0O2S5pO1S5qO3e!wl9Q!wg2!{iC:OS5r!wV'cO3!w[$!vq%fQ13Q31O1O3!{dBQ1xg02;2S5s!vf'Q!vV+!sh$2S5tO2!vQ21xQ5sQ5^Q5qO2Q5tO2eg02;OS5u!sB$TQ5[!ve04SO2S5vO2S5w!t%$9O1S5xO2S5yO2!sZ$w!|U&JQ1;g02;iS5zQ5S!#sk-4!~0${O2S5|Q1;!#4I0RQ1qf?!#4~2}!#4~%!t_+f!wR$~Q!tK$60O2i2D1b!|y$D!tK%!$>T$!t-&5O!uA,!}-%5sQ5~!tY$!s~%!sn$1O2!si-0Q5sQ2!t~&62!~;$!sq&f0!sX&3!sX&C!sX&2_!sM%f0Q5[Q6!t#'4!sM'g02=PQ21Q3]!vO%2RQ21!s1+!s<,g02>A!sO'O2!$:o-Q5>i2E6__sat3!x9$ES65!#73Cg02>aS66!#31U!~;$1~O2Q!#<k%!zL$S67g02?ES68Q5F!{QB!sk&2_O2S69!sn$!#8H$!{c%I!sF&!wW$3S6:!#3X&x!s6%;!#3R&8!#8PExQ1~!y7$6<!vk$_Q5[Q5sf!x9%!wY&=!vs-!#=8%1!$H2%O2S6!s|%Ai2F;!#<v%_de!#>;$F!xr$`!s~$!~aI!#7E[69!#7:G69Q5dQ!#6oEQ!#6j'2_O2Q5i!u;$!#6P$6?!~}26?eO2S6@O6!|H06!|@$S6AQ5`Q62Q!z9FQ!z4XI!#:?+28O2S6B!z7+CQ!z2'!t$:67!sH+!wD^:!wDI:!wD2O8!zeIf!uO'D!zr&1O2S6E!wk,5sf2!#4,%F!wu%6F!wu&!~o/!{$3hi!{/'3S6G!xB-FO2S6HO6Q1qf>Q1!t#$If9O6!#8=2!#5z'!#;i0?gS6JQ5{!#;c$g02ANS6K!s7+!|j+L!#EH%!#98/|!sE+MO2eQ5vg02C4S6NQ5S!#8j-3S6OO6O3Q1E!sj$V!#9|1g02D`!#=A56P!t,&Q!#6B$6PQ5UO2!t:$!#:n$!uE0Q4WO2S6!uz$SQ5nO2S6TQ!#:f,6S!#:f&Q!#:F'!si0}!si$!#CV'!s9%!#?P$O2Q60!#9C/!#:-1s!w/04VO2S6UO2S6VQ5_O2S6WQ!#:+3!#9y'6WQ!#9o34V!sC&5sf0!sj&XQ!#9o+!#Ez0!tP$4V!#5{$Y!sM/!~+^!}&/!|k@!#8A$!#8>$!up$!#A1$S6[!}+$!#8:N!#80$!uC$!#FD$6\Q!#8%2Q!#7s&!#7d&_Q5mO6Q6VQ5`Q4V!#7l~!#7l$Z!#3NHZ!#7lS4V!~u%4V!#7l']!#7l2]eO2S6^O6Q6AQ!~\$!~R,6TQ!}c+6TQ!}P'Q!}81!~e3FM!}53S6!z/$`Q5oO2S6aQ!};-6`!};%!zf26X!u%$!z\96Y!sC/!#H7dQ!yq%!vz+!#Go=Q6\!tJ$!#J}2!yK,!vj$!vO%5k!v['a!s2&!#D52g02H9S6b!uCp9!yl$B!uCF2_Q28!#Io62_Q6b!x\$OQ6@!#8P'!s:%!#6u$!s2%!w}5!uC-!w}5!u`r[!u`L6\!u`:6\!u`'!x18!uh+6a!s2&4eQ1AQ11!#a]$6cO1S6dQ5=Q6c!#UP$6e!#\:$6dg02I1S6fQ1vf2!#;|&UO2Q5]O4Q6e!#Us%6dQ!sJ$Q1;Q68!s~$pB0000Q6UQ1\O4Q6d!sw%f0!t7'0O2S6gO3i2G1o!vp$Gg02JQ!#`^+!tE'!sj&g02L@Q1vQ5Sf2!#`{-Q1bQ3jQ3n!x4$\f0!uX&!$%D$2MfS6hQ2N!sY2O3O2!x1g!#V`%j!#J[$6Z!x9F3j!#8f%i!#4z2ie!~kn!tg%nO2!ytI3n!#SG94VQ5\Q1\O1O2!sL$eO=!#W+$!xf'f2Q6RQ5pO4Q6g!#V~%!sB/_!sB-p,4Hfd!yv$1Ag02NDS6j!wo$O<S6kg02P4S6l!#hb+!#pL&2Ph!#7=4mO2!yg$jg02RUS6nQ6mO1O2!t7&rdr!#dC&2SM!sz-4oO3S6oep,2Hh!tZ%Q1;!tU$TL!sN-68!s=$O3S6pe!#sV+FQ11Q4fQ1;!$w&$6q!sa$UC!t1/FQ6q!sa%reg02V;Q!#k43Q56!s;3Q4Fg02WgO1!vg$!#th&5RQ1qg02X]S6sQ1;f@g02Y:S6tf!#Y8$!#VP06uQ2!$&X'pO1S6v!s7&!$1B&Q!$0\'!$/k'!$/c/!$uC1p!$-X,6wO1S6x!sS0!s:%yO1S6z!s?1!s:${O1S6|!tQ'!$0@4=!tH96!$[X'S6}O1S6~!t&1}O1S70O1S7!$,@-QQ!s:%2O1S73!s?1!s:$4O1S75!s?1!s:$6O1S77!s?1!s:$8O1S79!s?1!s:$:O1S7;!uF4!$0i<!$0a'!$0Y'!$0Q'!$0I'!$0A'!$09/Q!s%B7:!wj,!s$/S7<O!v=2<O1S7=!s<3=O1S7>!s<3>O1S7?!$13DS7@!sA;!s$3S7A!#|`,!{A$Q!{<%AQ6tf2!{767Bf!tf$2NQ!$i>+!$j:'!$f<'!$h\'!$gu'{Q!$;?0S7CO4!t<&BQ6tf3O!tY$<Q2JQ1Og02Z`S7D!#u6%CO2S7E!s3%Q6tf!$aB$7FO2Q1O!~f$Of0Q7DQ1pQ1iO2S7GO3pB012!sv&Q1i!sP+Q!s}+DO2S7Hf0O2Q!sW5p!sW/f0!s~$!sM/4e!sA$GO2Q7Ef?O6Q7Fg02[7!tl$6!t{'!uX$C!u''3O2g02\e!s;2!#gs$O!te&!t^'!#O}%1qfDQ1RO2!s3$F!sH$!$~k&!#Nx$f?!x%,DQ6tf5!vk%R!t<$]D!s;+Q1R!uU/g02^oS7IQ1Rf!#PV&!#m,%g02_GS7JQ!sD$Q1p!#Zf%R!$D4%!$]3$S7KO2S7Lg02`2S7M!t$$0Q7IQ5\Q5ig02`W!tB$R!#nW%2!u=$pQ7K!s7&7KO2O<!#>:a!#L@$Y!sv+!#<WA7L!#<O&O4!#<Q%7Hf@O6O4!wP&!w;$1Q!%&u-Q7CQ!$&u93HQ7A!sF$QQ7?O1S7NQ4N!$?Z,=!$?]6!$G^$A!#338O1S7O!~_&!#9&'!$_m2!sh%!$_e1!#4a&PQ!$C_322O1S7PO1O3S7Q!sO'!#9m3!#9I'!#99'!#9%+!$A>'!#:B'QQ57O1S7R!sR'!#8j&!#8Z'!#8J'!#8:'!#8&'!#7r'!#7b+!#;U&3PQ!#4xNSQ!$-7&7CQ7NO5S7TQ!$/G?!#lr$!#573Uf6Q2Gf7!#>I&Q59Q4eQ4jQ!$7u9!t6,!$7u&7V!#~C%!$079!yF%!t~2!sk+7Q7VO3dQ!$6Y&Q4tQ4uQ7TO1S7WQ7CQ!$6O1f5f4Q4xQ4aQ!$6B$6Q7UO3O2S7XQ7X!$6B9!uu%5!uu1Q4{!t7$!#8e2f6!sN1!$6Q0Q4|!sM&7!sM2:Q7WO3O3g02a9!$6L6Q7O!$6B5g02b`g02dC!$NW'55O2Q56g02e]!#aq,7O2S7Y!s4&1GQ1|!#EM$!#Cg1O2Q59g02fB!$-2&4f3!xP+7YQ55g02gl!ug,8!y-3Zf3f5Q1oQ4Ef1!#LI,Q6hQ2N!sA$O3O2O8g02iRQ1vQ7Zf3Q4EO4g02kBS7[!#E~$g02k\S7\!s4%Q7\Q10Q10Q!s80!s/$5hg02l6S7]!u+':f9f4f3Q7Yf2f1f0O9Q5hQ6p!s+$rQ1!#fS$F!#PQ$Q55O3S7^!t$5g02mhS7_!s}';!$T63!$U=,2o!#4A+`!#4N-a!tP$5i2H3rp!$,j$HO2i2I3w!s5&I!w@$!uX0!ua:!us:oVS7b!tt'?f5!$=4&f0Q55!us%!#JS$6jO1Q6kQ!#Kx4!yX'O2S7c!#Km&Q6nQ7c!yA&6oO2S7dO2i2J3ca!$3u$J!#;U%!uH$K5bufs!$&A$KO2i2L4bufp!s6$LO2i2M2w!s4%MO2i2N2w!#xr$N!#e{$O2O2i2O3rp!sz%OO2i2P3w!s5&PO2i2Q3tid!s5$QO2i2R2t!sw%RO2i2S2s!s4%S!{^'[!%9,%!#7y$eO2S7fO2S7gQ!y}'!yoAQ!yj,9f8Q7g!ykC!y]7Q!yX,:Q!x}'!vT'!xofQ!xj,>!xj57d!t3&!wq-!wh'!w`'!wZ'!wT3!wM'!wF'!w?'!w9%!#jM&:O2S7h!vp$!vgG8f7Q7gQ7h!vh`9!vh~Ca1f=!vh~!vh+!#fH$g031KS7i!#6Q%9!#6Q2jQ1UO2O2S7k!zu1!vz57f6!vz+!#gM%!s~+;!s~3l!s~$S7mO2S7n!wO[8!wO~Ca1f<!wO~PQ5N!vq,!vh06f5!vh<:!vh3o!wh+pQ5N!vfY7!vf~Ca1f;!vfw!$A8&RO2S7qg032nS7r!ve-5f4!ve,7k!w6$q!v=W6!v=:S7sO2S7tO2S7u!vFg:!vFiS7vO2S7wO2S7xO2g033I!v3@!#z{&QQ7jg035;S7yQ7Sg036bS7zQ1?Q57Q5>O3S7{!y'$1!#RE'Q7g!#RB&S7|!sp'zQ7j!$7P-7PO2S7}O2S7~Q!sM'!#{O,FQ1;!$6N/7P!z;%!t'+Q4e!vW$gO2Q1qf9Q1RO2f7!#Ot'!$$747jQ6JQ7}!#E4%6K!s2,7!#eR&1;Q7~!s5&!sY%7QO2Q6N!u6$!u3,3O6g037ES80f5Q7{!vt$8fS81!sZ$S!s;$f3O5O6!vk/Q!vf$Q!va%1G!%Ez$82!vi%83!vi4h!ud3h!#Km$!sv+4UO2!sM$eQ!tX$83O2Q!tS-83!tSFHO1!tP&4!tP4Y!tP3Y!tP27RO2!sM$!tP'4!tP24!tP-0Q7f!{s$xQ1GQ27O1S85!$;<$1GQ2mO1S86O2S87!z|&!$#]~!$#]+YQ10Q85O2S88!$97,!$J_'!#WM$eO2O3S89!sV'!tw$:O3S8!$#~T!ul$Q5[f1!s~$S8<!sv$O!$$,?!#8I%gO2S8=Q5`Q7f!v=`!$5B~!$5B+8!$9`H89!$5BW6DQ!$5-/[f2!vp&>!#^=$8>!$5-;Q!$4q38?!zg26D!zEfC!zEI8!#}S0!utJ1xQ8<Q28O!$?[9hiO2!y\08=Q!u]4!#rH%3:HS8@Q1vf5!#6>%87O2!#j^D!s%~!s%~Q1QQ7N!#_q0!s$~!s$LS8AO4Q4o!#6x%Cg03;HQ1vQ7jf4f6Q1[!#:$'3cQ3d!$~?%3Y!sc%BQ8A!$]3$!#X=06Q1[!#}QqcO2S8C!#{y+8BO2S8D!#}_Fc!sS$!$/q2!thfr!tW$DQ8:!$RQ%!s7%C!u&'dO2!$RTFQ5sQ8BQ86O2Q5s!w/%O2S8E!#~%98BQ5\Q8AO1O2Q8EO2eO>!|e%Q!|`%4!#A;48BO2O2Q!x]+g03=2S8!#iC&:!#mX-!sn+6!#AM/!si3!#=B$!#n'&f8!#AE$!sc+5!#AM,!tN%S8G!sf/!#5>G!$<rFIQ8DO3Q5XQ!#;d'!$F7E!$^[$sf!ya%!#;i%!#<i$!#;f$3!#55,O1!#5-/!sc%8GQ5[Q7f!#=5%HO3Q8!s?'!#5?&!v'&8Q2K!vX2Cf1Q8H!$o0$2129i2T3H!$dW%T!s+%!#6>14:Q!#@^'3NO1S8I!#qN'C!|ym8I!$/L$!$@j%:O2S8J!{+F8I!sS$!zq2!#?/%hO2S8KQ5`Q4:!$@9~!#>E$J!#>EHJ!$@9T:!$@9%:!$@9&8L!ug28LeO2S8M!w}4f!#C~$!wum8J!uc$8!wbF4:!tJ$!ty3KQ!tv$!$R[^!wkW!yo$!#eO+8NQ!$Z0-!scB!$SW,4D!#wt'S8OO!#Dpdd!tTOd!u?,26O1S8P!t\+!#B0H!yl%!u~&f0O2!y;%4DO2S8QO2Q5h!#|C$f1!z4$f1Q!t2$!#B\3!|q$1qf;!#]p$8RO2S8Sf2!#Bl1!su'Q7k!{+%7k!sw&e!zi1!$7~,!#7l'[f!~x%O2Q1TO4!$=w$g03=NS8TQ1T!#qg&p!#Xv$!#?7,>VS8U!#?:,!%Cv&44Q1Tg03@<g03AcS8VQ1RQ1TQ46O4S8W!#??'4OO1Q5=Q4OQ8WO2S8X!#O~%!sA%g03BCS8Y!#:P%!t+/O5Q8XO3d!||&7Jg03CeS8ZQ1!%Dc%1T!w=$!#sO'8!~2$[Q!$$;'8ZQ5\Q1xg03D?S8\!s`,!sX&!$$7$!{4-]Q1TQ8!u3%0!sw&^!$$Sb!|2&Y!sy,_!~UC8[!$$V2S8`!v$+Q8ZQ1TQ1W!uv%8!%Z/$7O1S8aO2S8b!uy5Q8\!uQ&8^Q1WQ8a!uZ'!sX$c!uZd_!uZ-!sy$d!uZDb!uZ5e!#9V~Z!#Cn+5Z!#45&4!#T\$f!t|+!t$V8f!#:'/!#;D^!y0'S8g!#F?GfQ8_!#F?%!#Rq,!#;VG!$qa$44O2S8h!#4`'8hQ5k!s4%!sM%!zp%i!#F>&h!s7$!#<0%O2!#Hj4!t,/!#_9045!#_9+!s2%S8j!tG,j!tG25\Q1TO1S8kO2S8l!tO'jQ8k!tO0eg03DaS8mQ7jQ45Q8kO3eO=!#5a/!#G|&45!#5Z/Q!#5U$!tp%8W!#5U&Q!#H&$5zQ7o!sY&;!su06f0!sl$S8n!so4l!so-!#H5&!#s}&!w2$og03FLS8p!t+$4O2!$Hy15Q8o!tr9o!tr/!$O<$!sI-g03H5S8qQ!#73'7mO4O!x,$r!$OF4!#8H-!#mC1<O!$+i0!#m@$!uK0G!#a`%8R!v:,!s~-f0!tF%s!t;<1qf<!#;9%t!t&2D!t&AQ!sW%Q8s!#bR-!sJ3!$vV&!#WF%SO2g03I]!s3$R!w:$!vH/8RO4g03JO!s3%!#B4$p-0Q!#B7mg03L7!s?7f3O6Q!#A:0!#@ND!#Di'!#@<Bi2U4__!$'=%U!uJ&5hf1Q!#@6$if1!#FZ%!#@#+!s+$Uf0!#<L-!w}+=!#s@&8uO2Q8u!&4]$!#^^,3!{7+8r!xn67n!x\'e!|]'!{X'!%@[$V3Htc!sr$V!s+%!#Fk'!#?r7!$-_/4Q!%kN/8v!tF$!sP%!#?{6!%Ot&2S8wO2S8x!#@',Q!#?~2!st$O5Q8wO3dQ8`Q!#:N~!#:N88v!#:N$y!#:N_y!#:NG!#9yIy!#9yb8vO2S8z!#8X+z!#8X'!#9n+z!#9n\!%c-,!t9%{!#9~+!s2%S8|!tL,|!tL,!#9k'|!#9k3Q!#9f$8{!#9f?8{!#9f<!z9-}!|^%~!#9q1!sd%!#5Y&!#9b7!sk,90!#6A-S91!#9m'!uk$92Q!#9h$!yX$!#9h29!tt:o!t//3!tt$94!#9s6Q7q!sD%5!#9`-95!#8}&S96!#7L%95O2S97!~Y+!tI&!~Y%W3Hrd!x@$W!s+%!~Q93wQ!%w^8!%rT1k!~i-9!%bG,S99O1S9:!~p79:O2S9;!#Km/!~h4!tO$O5Q9;!#Kh-Q!#Kc-W!#Kc1aO2S9<!#Hh9!#K^18]!#Hr%!#HgeNQ5JQ!#H\D9<!#H\39=!uP1W!#K8+a!uF&>!uF:!u3&!u<md!u<J>!u<5?!#7J~!#7J63wO2O3S9@!#7J^9@!#Jrk!vT'S9A!#7wF9@Q8d!#7w_3wO2S9B!#6Q'9B!#Jr2!yS$C!#6\%9B!s7$!#8&b!tD%D!#8&+!s2%S9E!tW,E!#K&5WO1S9FO2S9G!t_'EQ9F!#8=79DQ9F!#8=<9DO2Q1W!#6G/W!t{&9:!ss&!#820!sY%!#J}5WO4S9H!so4l!so-!#J}1!uw%I!#86%!zD$!#863I!tm9o!tm/!#8'2W!t-&99!sI%S9J!#83/J!#J2'!#80%JO2!#8,+!t@%!#jJ'!#7~?!#7u1!&/B/9K!#8B64Q!#7~0LO1S9M!#7~7MO2S9N!#7~@!t3$O5Q9NO3dQ9=Q!#3D~!#3D89K!#3D$O!#3D_O!#3DG!~oJO!~oc9KO2S9P!}>,P!}>+!~d,P!~dh!t9%Q!~d-!s2$S9R!tL,R!tL,!~Q+R!~Q<Q!~QAQ!~Q>M!~Q9Q!~Q/!~B9M!~B:!uU%S!~B&!yB$!~B4S!~B<M!~BELO2S9T!~E%U!~E0U!~E3U!~E/S!~EN9LQ!&D%5!$V]1!s%%!&H<-!s$-S9VO1S9!#h679WO2S9X!~GBL!~G&X!~G~!~GBL!~G%Y!~G`Y!~GoY!~Gd!yU$Z!|y,Z!~G6Z!~Gi!t9$[!~G-!s2$S9\!tL,\!~G6\!~G<[!~GA[!~G>!#aq8!sY%!~GA!#ab49T!~<'L!~<7T!~<<W!~<EV!sI%S9]!~90]!~93]!~9/T!#=XS!&B@$S9^!#LH'!sF&f2Q!#YY@!sY,!#Y^'!#Mt7!sJ&!#My/!#q~+9_!#M~L!s94!#N0iNO!#KrB_!#Kr4`Q!#N3'!#46~!#460^!#46$a!#46_a!#Kuk!vW'S9b!#4cGaQ8N!#4c`^O2S9c!#3=+c!#JD1!yo-d!#3M&c!s<,!#4xc!tN$e!#4x,!s2$S9f!ta,f!#L#5!{j&1S9gO2S9h!ti'fQ9g!#588eQ9g!#58=eO2!s|+!#3h-!|1&!#]=%9i!#5=2e!#L19!sq=!#]C2j!#@o+!v'$k!#5Y&^!#5Y6k!t%@!#]=%l!#5^5!sI&!#]B&mQ!#o|32MQ1C!tY$BQ2RO2Q55O3O2S9n!#]`+o!#5|&nO2S9p!#6#+!tf-!#L^W!#A3-3lO1S9!&Fz3S9rQ!&Vq>!sq-3BO!#Ar9sO1S9t!#Ar7tO2S9u!#ArAr!#Ar%u!#Ar~!#Ar@r!#4b$v!#4b_v!#Arnv!#ArcrO2S9w!~R,w!#Ar5w!#Arh!t9$x!#3x,!s2$S9y!tL,y!#Ar5y!#Ar;x!#Ar@x!#Ar=!#xM&!#3[1x!#ArD!s`+!#M;2!uU$z!#3J&r!#3J6z!#A};!t^,!#A};s!sI%S9{!#A}/{!#A}2{!#A}-z!#XWZ!~D-!~o7|Q!&El+!#B>D|!}r%!#B9$!}r~!}r>|!}r%}!}r`}!}ro}!}rd|O2S9~!|L,~!}r6~!}ri|O2S:0!}r,!s2%S:1!tL+:1!}r5:1!}r;:0!}r@:0!}r7!#>J%:!}m3!sT%!}m:!#>41:3!}h,!uK$4!}h'|!}h6:4!tT5!#>&%:5!}c8!#=}%:6!}[/:6!#=_':7!}^&:6O2S:8!}a+!t9&!}a4!$v5'!th1!u9%1!&U^92U!}i4:9O2S::!t3$S:;!u'/!$/_$O3i2X3ds!%Y,$XQ::!#3,8:9!~Z&:9O1S:<!#=i6:<O2S:=!#=i@!so$O5Q:=!~u~!~uA:9!~u$:>!~u_:>!~un:>!~uc!xW%?!}O,?!~u5:?!~uh!t9%@!~u-!s2$S:A!tL,A!~u6A!~u<@!~uA@!#=i<:<!ss&!~z2@!#=iC!s`,!#=i'::!~t&!y7$!~t'!|D1!#=Q%!tF-!~l5::!~l%B!~l0B!#=I1:B!#=I,!}Y&!~f3O4Q5ug03L[!$z|&4O2g03NE!s6-Q7r!vV2!#3,8=Q!&k^$!~{,CO2S:D!vz%:6!'Br$!sm>=Q!&l@+S:EO2S:F!$'S$95O3!#3>9C!#>rN!sT$!#>r~!#>rD:C!~{%G!~{`G!~{oG!~{d!xW$H!}U,H!~{6H!~{i!t9$I!~{-!s2$S:J!tL,J!~{6J!~{<I!~{AI!~{'!#>_4IO2Q:3f0Q:D!~7'C!#>,6!{h'!#=r+:6Q:7Q!#=>-D!#GyM:E!$=a0!{ZBE!$=A~!$=AG:E!{Z%K!{Z`K!$=Am:K!$=Ab!#4N$L!z4,L!z4+!$=A':L!$=Ag!t9%M!{Z-!s2$S:N!tL,N!tL,!$=A&:N!$=A::M!$=A?:MO!$;K%!$<v3!sA$91f0Q:F!{Z'E!{Z7!#7_&!$;i+95Q96Q!$;5,!sJ&!#:24O3!#9i:4@O2S:O!#^s,9nO3!ve$!#:?B!'%}$!&{q0:PO2S:Q!#:?+S:R!ss;4CO2S:S!sR/T!tGH!s%$3!'K-/S:UO2S:V!#?\4!sf%7a!wv%S:WO3S:X!t3G!%Q,/:YO2S:Z!t-;36!t-'[O3S:\O2S:]O2S:^O2!#3y84@!#ofS!sY,!#<_+!#m'~!#m':4@!#4'$_!#4'__!#<_H!#lVG:_!#lVb!{n%`!~],`!#;9+!#lF&:`!#lFa4A!#3x+!s2%S:a!tA,a!tA,!#kv&:a!#kv:4A!#kv?4A!#kv/!#k^3!sF$9jf0Q:O!#3}%!xE$!#3}3!~y0!#jV+9mQ9oQ!#iW,!sO/!#R{4rQ:RQ:^!#<l9P!#EHOP!#EH~!#EHHP!{g%b!{g`b!#EHnb!#EHcPO2S:!#u?+:c!#EH5c!#EHh!t9$d!#<l,!s2$S:e!tL,e!#EH5e!#EH;d!#EH@d!#EH<d!#EH'Q!#<l&P!{m7Q!#EHEQ!#EH87rQ:TQ:]!#8V9!#N,O4!#N,~!#N,H4!#N,%!$o<_:f!{cof!{cc!#?q$g!z=,g!{c6g!{ch!t9%h!{c-!s2$S:i!tL,i!{c6i!{c<h!{cAh!{c=h!{c+!$>3&4!#N,7S!{cFS!{c=XQ:\!#8H9U!{c&7aO1S:j!#c&7jO2S:k!#c&AU!{~%:k!#8c~!#8c@U!{~%l!{~`l!{~ol!#8ccUO2S:m!zX,m!{~6m!#8ch!t9$n!{~-!s2$S:o!tL,o!{~6o!{~<n!{~An!#c&=j!ss&!|>2n!#c&D!s`+!#c&+V!#9O&U!|j7V!tS9o!tS/!}&&WQ!#b|-W!#b|2W!#b|-V!#XLNYQ1WQ37!}4737O2S:p!}4BY!}4&p!}4~!}4BY!}4%q!}4`q!}4oq!}4dYO2S:r!{f,r!}46r!}4i!t9$s!}4-!s2$S:t!tL,t!}46t!}4<s!}4As!}4=37!}49s!}4D!s`,!}4,Z!}4'Y!}47Z!}4;!tS-!}4&[!}40[!}43[!}4/Z!}48O4!s$%!#Z&:5sQ36Q1GQ3gO1S:uO2S:vO2S:w!$pO4!#WX'2yO1S:x!t|%S:y!#Z[<!t,,QO1S:zO2S:{O2S:|!u{6N!su%}O3S:~!sxE8O1S;0O2S;1O2S;!#?X&}O3S;!t_B8aO2S;4O2S;5!s]&6O3S;6!sZ>3]O2S;7O2S;8!sZ/9O2S;:O2S;;!#Yn::!$}L&:xO1S;!#{]7;<O2S;=O2S;>!#5N?!$}J%;=!#g/~!#g/:!s/%!$m+$6O2S;?!#5b&uO2S;@O3O3S;A!#5g^;A!#gHm;A!#gHcvO2S;!$lj+;!$lj+!#gH';B!#gHh!t9$C!#5g+!s2%S;D!tL,D!tL,!#gH&;D!#gH:;C!#gH?;CO!$}c;;!#zY%S;E!#5j1!s\%!$}[?;!#{|1S;Ff0Q:w!#5m&!$}H6!#3w6!#5m$!tY,G!#5p+y!#5p/y!$/j';H!#5s&yO2S;I!#5v+w!#hv7Q7rQ:~Q;;!}p:{Q1WQ2`!%097`O2S;JO2S;K!}h@{!#@8$;J!#@8~!#@8:!{m%!}]+zO2S;L!}]%M!}]`M!#@Fm;M!#@Fc{O2S;!#pY+;N!#@F4;N!#@Fh!t9$O!}]-!s2$S;!$l~+;P!#@F4;P!#@F:;O!#@F?;O!#@F<!'6C$O2S;Q!}]3O!#@IC!sc'!}],Rf0Q:|!}]'{!}]7|!#@L:!tY,S!}],}!}]0}!}],T!}]'}O2S;U!}],|!#U&;;3Q;!$9-9;1!}]+!}BA!sO$!}B~!}BO!#@J$V!}B%W!}B`W!}BoW!}Bc!#Bn$X!{t,X!}B6X!}Bh!t9%Y!}B-!+6K$;!$ky+;Z!}B6Z!}B<Y!}BAY!}B'!}#5YO2Q!|P$;!%9Q&;1!|P6!#F#&!|51;TQ!{l-!sJ&!{l86Q;9!{l:4!#fUN!sT$!#fU~!#fU?!{q'8d!{f%[!{f`[!{fo[!{fd4O2S;!$qm+;\!{f6\!{fi!t9$]!{f-!s2$S;^!tL,^!{f6^!{f<]!{fA]!#fX;!sA$:3f0Q;5!{f'!%T{6!#N0'!#fX=!sJ&!#\9H;7!{]P7!{]~!{]L!#MY%]O2S;_!{h%`!{h``!{ho`!{hd7O2S;!$#M+;a!{h6a!{hi!t9$b!{h-!'qd$;!#yM+;c!{h6c!{h<b!{hAb!{h=b!{h+8!{h'7!{h78!{hF8Q!#Zm>ONQ7rQ6pQ7x!&~O$7rQ6rQ7w!&cD'5uQ7uQ7vQ7rQ7^Q7tQ4eQ!'/V%!$UO%7sQ7q!&P],!&H7'5Q7aQ7q!&H8+!sN$!#\/;7a!#UU%dO2S;e!#O-$!#[\A7a!#KR%fO2S;gQ!#YG,h!s]A!#Am$iO2S;j!s]/k!s]A!#[9$lO2S;m!s]/n!sZ>!}V%oO2S;p!sZ/qO2S;rO2S;s!#[9:;dQ1TQ;<f2Q!#Zn@!sO$!#Zn~!#ZnJ7!v?$tQ!#Zc&u!#4>_u!#Zcnu!#Zcb!zX%v!~p,v!~p+!#Zc+v!#Zcg!t9%w!#4>,!s2$S;x!tL,x!tL,!#Zc'x!#Zc;w!#Zc@w!#Zc&!#ZH4wO2Q;Ff0Q;e!#4>&d!#4>6!}i&!#YV0;HQ!#Y5,!sJ&!#Eh7hQ;s!{l:f!#=1Of!#=1~!#=1HtQ!#Xl&!%b0_;y!#<~ny!#<~cfO2S;!%b0+;z!#<~5z!#<~h!t9$!%b0,!s2%S;!%b0+;|!#<~5|!#<~;{!#<~@{!#<~<{!#<~'g!{f'f!{f7g!#<~Eg!#NP<kQ;r!{f:i!{fPi!{f~!{fM!#W8%!$t}_;!$t}n;!$t}c!#>m$!$t}+;!$t}5;!$t}h!t9$<!$t},!s2%S<!$t}+<!$t}5<!$t};<!$t}@<0!{f<!sA$!{f%j!{f'i!{f7j!{fFj!{f=nQ;q!{f:l!{fPl!{f~!{fL!#W8%<2!{f_<2!{fn<2!{fdlO2S<3!z@,3!{f5<3!{fi!t9$4!{f-!'?$$<5!tL,5!{f65!{f<4!{fA4!{f=4!{f+m!{f'l!{f7m!{fFmQ!#W8Mo!{]Po!#8E~!#8EK!#W,$<6!{]`6!{]o6!{]doO2S<7!z7,7!{]67!{]i!t9$8!{]-!s2$S<9!tL,9!{]69!{]<8!{]A8!{]=8!{]+p!{]'o!{]7p!{]FpQ!#W,?!s$%3!s624i2Y4Kti!%zX$YO7g03OoQ57!'UN0!{K~!{K%!$OU+!sS@!$O>$YQ!&L-%3O1S<:!&L-,!z,F!yz$iQ57Q!s`$!yZ2O3O6!+LR9Q4}Q7TO!+LM6Q59O3epB012!#v5$4!s+$!#Z1$!+I%$7!+I=&i2Z2P!&Z6$Zi2[3HL!tO%[i2\5vals!s5%\!sn/i2]1!+MN$]i2^1!+MA$^!'@E+6ug03QY!'\q0!'@=,7Bf1g03SF!'];1!+O533!ua%g03U3!']g2f2!ul7!&mJ3!s+%1eOP!t''HQ52!v='!v7/]!u=%O2i2_4STE!+=t$_i2`3Hhi!s3$`i2a3Hlo!s3$a!v11b2P!+P&$bi2c2HL!s2$ci2d3H!,BV%d!t5/i2e4vals!s4$!t[%2o").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Variables (tid : Z) (R : bvmap 5 word) (M : word -> option byte).
  Hypothesis Rsp : getr R 2 = Z_to_bv 64 (bv_unsigned sp0 - 128).
  Hypothesis Rgp : getr R 3 = Z_to_bv 64 0x10800.
  Hypothesis Rtp : getr R 4 = Z_to_bv 64 0x74300.
  Hypothesis Mstack : stack_writable M sp0.
  Hypothesis Mimg : Forall (fun iv => img_clear M (fst iv) (snd iv)) lf_ivs.
  Hypothesis Mtid : cell M 0x74258 4 tid.
  Hypothesis Htid : (0 < tid < 2 ^ 22)%Z.
  Variable cw : Z.                           (* [comment removed for export] *)
  Hypothesis Mgot : cell M 0x22f88 8 0x94568.
  Hypothesis Mcanary : cell M 0x94568 8 cw.
  Hypothesis Mnl : cell M 0x9458b 1 0.

  Definition valsOOM : list word := valsRE sp0 sp0 tid R cw.
  Let E : env := ENV BL valsOOM.

  Lemma valsOOM_len : length valsOOM = 39%nat.
  Proof. apply valsRE_len. Qed.

  Lemma evOOM_junk : forall i, (i < 32)%nat -> ev E (6 + i) = getr R (Z_to_bv 5 (Z.of_nat i)).
  Proof. intros i Hi. apply (evRE_junk sp0 BL sp0 tid R cw i Hi). Qed.

  Ltac reg_caseOOM :=
    cbn [nth srOOM0 all_regs];
    first [ lazymatch goal with |- _ = edenot _ (EVar ?n) =>
              change (edenot E (EVar n)) with (ev E n);
              first [ rewrite (evOOM_junk (n - 6)) by lia; reflexivity | idtac ]
            | |- _ => cbn [edenot] end ];
    first [ reflexivity
          | exact Rgp | exact Rtp
          | rewrite Rsp, alu_add; change (ev E 0) with sp0; unfold v_add; apply bv_eq;
            rewrite !Z_to_bv_unsigned, !bv_wrap64_mod, Zplus_mod_idemp_r; f_equal; lia
          | idtac ].

  Lemma regs_okOOM : regs_ok E srOOM0 R.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U8LfOom ()) [] "#$oEp%1p%2p%3p'2p,4SPlog00J5S10g005`S11g001oS12Q!s%|g003eS13Q!s%Lg002TS14O1O1S15O1!s${g00JQS16g001QS17!u67!tT&8!s,%9O1S1:O1S1;O1S1<p,3sp0O2S1=O!w%%hiQ10Q1=Q11!v9D!s%~!tn%>O1!s$t2g03Vap,1Eg00=GS1?p,1Rg006>S1@g02^oS1Af0g007=S1BQ!s%~Bg007\S1CO!wd$DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO2S1cQ1@Q1cg005FS1dg000nS1eQ1<O1S1fg037ES1g!vi%3XUS1hQ1eQ17!{y$!zF,iO1S1jO1S1kf1g03Y1S1lg036bS1mQ1jg00_4S1ng01`BS1oO3S1pO4O2g01jDS1qp,1EQ1hg011DS1rf1Q1?g00]MS1sQ1nO1O4O2O3i202HipB1120f1Q1AQ1CQ1b!sn$<ES1tQ!u'$1KS1u!sy%HO2O2Q1dQ1fQ!u?%Q1hQ1k!s_$lQ!tT%Q!tO+Q1r!s@$?Q!tF0epB0120!vL$@!tE$Bf0O1!tI$!t'8Bf1O1!t/<!sD&!t32!uM&0!t-%Q1C!t/+t!t/$!uH&I!uH<!sZ'!tD;!sE&!uRE!uU&O1S1v!uZ>!u?&O1S1w!tD<w!u^AD!x,&0WUS1x!x,$0UKS1yQ1<g022X!#4c&>O1O2S1zO2S1{!t[$dQ1ff0g03Z]g014RS1|!vC+CO2S1}Q!sm&0a9!sg$S1~O2S20O3S21O3i211b!ut$1Q!tJ&3[ES22Q1}Q20O2!t5+Q1{f0O3!sR%g03\gS23Q1e!xs%ef1O1g027O!sT$ef2O1f1f0O3Q!|b%0S24Q16f3f!x%$6f3f1O2O3S25pB1000Q1dQ!sI%2f1!sI%2f0O2!sh$Q1ef3O1!sA$3!sV%S26Q25!sB&4O1!t$$!sB&g03]Ef2!tO%f0n20010!s#$12!s-%0i222b2!uD$2i232b1!s2$3i241n!s1$4Q!uV3Q26!x#$2!s+$!x3%4f0Q1<Q1{!w/'2;2S27!wy$6Q1<!vc$S28O2S29O2S2:Q1xQ24g03]iS2;!sc$zO2S2<!uu$dQ!sy%!sb%:O2S2=O3i251z!td$5!se%Q!s`%29O2!s]+Q2<!wh+!sM1!xb%>!sP/!sg'7Q1=f!tq$?!zW%!sc,g02>AS2@Q1zg028FS2A!#<&&!#5J$2B!s6$;!zU$2CO2S2D!u;/!t1-Q2>O2S2EO2S2F!tr3@Q2EQ2C!uA0D!uA,S2G!sP,1~!sP$S2H!sS/!sj$?!s@$!t'6!wT%~O2!sa&IQ2GQ1t!sE$IO2!sJ,2H!sJ&g03^OQ1~!s;$CO3O6Q2>g03_6S2JQ1~O1O6Q2FQ2JQ2E!s3%<Q2JQ1z!s3%8g03``S2K!wD'O6Q2=Q!s6%29!s6$!xQ%1{O2!s>&1zO2O6O4i262H1pB2126!}2+Q22!#@a$!yg$O3eQ!}<$aO!}_'O6!#4J'mQ1jQ2BQ1oO3O2S2Lp,3RspO!st'2L!#4O%g012kQ1|g00_R!#5q%s!uU%3!t3%!#5K6D!#5?;D!#6XHvO1S2M!#6T?wO1S2N!t7;2N!#6P@E!t&$p,3Rgp!t02!v:$11Q13!{+&!vD&!t/+s!#DNH3Q19O!#Bl?!v];E!v]<E!v]H2MO1S2O!v]?2NO1S2P!v]<P!v]AF!v]+t!v]<8!vXS3!#Af&!s8/2Q!#JdI!vl<F!vl<F!vlIOO1S2Q!vl@PO1S2R!vl<R!vlAG!#@P6M!#@P;G!uG<G!uGIQO1S2S!uG@RO1S2T!uG<T!uGAH!uG7N!uG<H!uG<H!uGISO1S2U!uG@TO1S2V!uG<V!uGAI!uG7O!uG<I!uG<I!uGIUO1S2W!uG@VO1S2X!uG<X!uGAJ!uG7P!uG<J!uG<J!uGIWO1S2Y!uG@XO1S2Z!uG<Z!uGAK!uG7Q!uG<K!uG<K!uGIYO1S2[!uG@ZO1S2\!uG<\!uGAL!uG7R!uG<L!uG<L!uGI[O1S2]!uG@\O1S2^!uG<^!uGAM!uG7S!uG<M!uG<M!uGI]O1S2_!uG@^O1S2`!uG<`!uGAN!uG7T!uG<!#@:;1N!uGI_O1S2a!uG@`O1S2b!uG<b!uGAO!uG7U!uG<O!uG<O!uGIaO1S2c!uG@bO1S2d!uG<d!uGAP!uG7V!uG<!#AE;1P!uGIcO1S2e!uG@dO1S2f!uG<f!uGAQ!uG7W!uG<Q!uG<Q!uGIeO1S2g!uG@fO1S2h!uG<h!uGAR!uG7X!uG<!#BA;1R!uGIgO1S2i!uG@hO1S2j!uG<j!uGAS!uG7Y!uG<S!uG<S!uGIiO1S2k!uG@jO1S2l!uG<l!uGAT!uG7Z!uG<!#Db;1T!uGIkO1S2m!uG@lO1S2n!uG<n!uGAU!uG7[!uG<U!uG<U!uGImO1S2o!uG@nO1S2p!uG<p!uGAV!uG7\!uG<!#G';1V!uGIoO1S2q!uG@pO1S2r!uG<r!uGAW!uG7]!uG<W!uG<W!uGIqO1S2s!uG@rO1S2t!uG<t!uGAX!uG7^!uG<!#IL;1X!uGIsO1S2u!uG@tO1S2v!uG<v!uGAY!uG7_!uG<Y!uG<Y!uGIuO1S2w!uG@vO1S2x!uG<x!uGAZ!uG7`!uG<!#Km;1Z!uGIwO1S2y!uG@xO1S2z!uG<z!uGA[!uG7a!uG<[!uG<[!uGIyO1S2{!uG@zO1S2|!uG<|!uGA\!uG7b!uG<!#N6;1\!uGI{O1S2}!uG@|O1S2~!uG<~!uGA]!uG7BQ1bO1S30!uO<]!uO<]!uOI}O1S3!#w<>Q2~O1S32!t7;32!uOA^!uO930O1S33!uO<!#Pg;1^!uOH31O1S34!uO?32O1S35!uO<5!uOA_!uO:3O1S36!uO<_!uO<_!uOI4O1S37!uO@5O1S38!uO<8!uOA`!uO:6O1S39!uO<!#S@;1`!uOI7O1S3:!uO@8O1S3;!uO<;!uOAa!uO:9O1!uL<a!uL<a!uL@!uI%:!$#v%g03c3!s;';O1S3<!s>&27jS3=Q27!s%~27g0235S3>!$%{$1!#o1$2!s0~!s0~!s0~!s0M:O1S3?O2S3@g02`2Q1@Q24Q1AQ3>Q3=g02`WQ3<Q24Q27f0!sd,i271x!y>$7S3AQ!s%~AQ!x^%O1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1g03cZS3a!~h&24!vd$B!vd$>Q3Ag03d?S3bQ3;Q3`Q!sO=Q3bQ38Q3_!sJC5Q3^!sJC2Q3]!sJB2~Q3\!sJC|Q3[!sJCzQ3Z!sJCxQ3Y!sJCvQ3X!sJCtQ3W!sJCrQ3V!sJCpQ3U!sJCnQ3T!sJClQ3S!sJCjQ3R!sJChQ3Q!sJCfQ3P!sJCdQ3O!sJCbQ3N!sJC`Q3M!sJC^Q3L!sJC\Q3K!sJCZQ3J!sJCXQ3I!sJCVQ3H!sJCTQ3G!sJCRQ3F!sJCPQ3E!sJCNQ3D!sJB1wQ3C!sJC!$>7$3B!sNAf1!#6+%Q!$1^$!#69%2O<!s$aQ1bQ3?!s{'?O2O<f0O4Q3@g03dcf2O1Q10Q1nQ3>f2O!$G{$eHQ!$5A%!$%+$i!$$c$S3cO2Q3=Q1nQ2BO2!s_'!s<-AQ2B!s7$S3dO2!$:;$!$;5&0!s^'S3eg01`^S3fg03f0!sZ%!$;0$!$:I$82HapB0128Q3eQ3f!t8'!sz/128g02=P!$>k&9O1S3g!td+1=!to,!s<,2@Q1=!s7$!tl1p-0Q24g00h;g01a:S3hO1g000NQ!s0%3fTS3i!vc$i!sP$1afQ24f1O2f1g025CS3jQ24O1O4f1Q!s2+g01bD!s2$g02>aS3kg01cFS3l!s;&1d1S3mg01dPS3nQ3ng01e0S3og01bbS3pQ!sQ&Q3mQ!sG$Q!sB$ePS3q!$:S$25S3r!yi$nO2g01f^g01f;!s8$8O2S3s!tV$gES3tO7g02?ES3uQ3nO1Q3k!t-7Q!tE9Q!t@':OS3v!v'$!s+~!s+~24Q3sQ!vS&!#AP&S3wO3Q!s'~!s'bg026E!u'&!~$$4Q3tO7Q!x9&g03L7!w|7f3O6O8O8g01ge!sG,o!yB$hGf0f2Q1tg01;eS3xg01B^S3yO2Q1dQ!s6$i9f0f2O2Q3yO3dg01ie!vW$nf1O3O4i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!$EU$<i2=4__p!s4%=!}=%!}b%f0!#3]$!#K3T!s%Pf!#KV~!#KV~!#KV~!#KVP3?O2f3!#6M/B112<!s+$=f0!#SS9!s%~Bf7!$<L?!s$FS3!#cs;3!#cs4Q3>f7O1f4f5O4i2>7__arith!{Y$>i2?6__sat3!s6$?i2@!s6%4!s6$@i2A!s6%5!s6$Ai2B4cstr!s4$Bi2C3Hi0!s3$C!#U8$i2D1i!s1$Df0O1n0112401020111124!sA$4!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA/f0O!#:5$0!s+$DO4i2E2H!}?%Ei2F1H!s1$Fo").
Qed.

  Lemma know_okOOM : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E M knLF0.
  Proof.
    pose proof SPlo. pose proof SPhi.
    apply (know_okLF sp0 BL Hvsp sp0 tid R M cw Mstack Mimg Mtid Htid Mgot Mcanary Mnl); lia.
  Qed.

  Theorem ref_oom_tail : forall pc : Z, (pc = 0x14b6c \/ pc = 0x14bac)%Z ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 pc) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_die msg_oom (m_fs model)).
  Proof.
    intros pc Hpc.
    eapply (oom_sym pc valsOOM R M Hpc valsOOM_len eq_refl regs_okOOM know_okOOM).
  Qed.
End OomTail.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

