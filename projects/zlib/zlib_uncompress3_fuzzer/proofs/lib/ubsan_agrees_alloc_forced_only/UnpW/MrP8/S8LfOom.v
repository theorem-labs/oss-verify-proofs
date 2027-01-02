(* reloc-zl14c *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SimInv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ExitSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SpecConsts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibKnowFrame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ExitBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Exit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8MainEntry OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibTail OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ReadBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8World.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S8PilotOOM.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require SymDriveKN.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8 Require S8LfReadErr_defs S8LfReadErr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8 Require Import S8LfBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S8LfOom () := KReplay.lz_vm "#%&fI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option!v<45Logic2or!s@;eq!v,@Z02!tB<3nat00C!ta<lengthK!se@2!sEA1C89OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6SymRun7vals_evC9!t0t=SymExec2Sound4SX2S7regs_okC;!t<t4UnpW4MrP8;S8LfReadErr>S0!s0&_tail3ENVC:!tJ~7S8LfOom6srOOM0!vt~!vt/know_ok!|v;?!s<23Run<run_segments!v1v5WorldWSrcO_!sl$!sq:_repro1M?loaded!ta,!{XvRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!{,~P88S8LfBase5knLF0C56Stdlib6ZArith6BinInt1Z2leC!#9^?;bv_unsigned!v0v8ShapeAlg4TSet!~8~!~8,3srA!t7~!t7-knAI!vQ~8realizes00K!#3?M6config!#:2w8PropExec4mkst!t/~c3fx0!zxA7Z_to_bv!tT~c7seg_romC!#?z68eq_ind_rK!#Cp@2I!#9[t8!#9[&3SX26kentry00K!t7~!t7/1!t7~!t7$5saddr!t6~!t6&4expr01!#E/?!tS~!tS/2!tS@3!xI~!xI05!t7~!t706!t7~!t707!t7~!t704!~fB!#77wSymDrive6rz_run!#;?~8@!#I-,_defs4FUEL!tA~!tA65STOPS!u]~!u]7scr!#6Z~!y\$9sym_state01I!#3x~!#3x'0!#5/~!#5/+3K!#V\?5Instr5aluop!up~!up&6s!#;q~!#;q-!t7&!uH~!uH%8sidecond!uJ~!uJ&7scripts!#Z~=4bool!#ZH-!#Zb1!s`>prod00I!|u~!|u2!t:~!t:%!vN+0K!ulA1C!y;~!y;%ym_execK!x#A!tW~!tW%5carry!t4~!t4%s_log!ub,5Lists7ListDef6Foral!ucy!#[C58sc_denot!ul~!ul$6s_regs!uL~!uL-9mem!uM~!uM-4s_pc!#Aqu4Spec5t_die!t+{7msg_oom!#a-J5State4m_f!x4w4UnpW>S8LibStdioCall@stdio_call_sound!#Ez~8blobs_ev!#Z=~!#Z='4resB!#]i~6t_exit!yS{9exit_code!#V|;transI!y@~!y@-9!y@%res00!z[~!z[/:!z[,!#:V;!#sW&1!vC87f_equal!z/~!z/,7resB_eq!#A374Tru!#uo4!sB/0I4!#fC%9micromega:ZM!s1';!#fX$!u3$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Cw<uni!t\?4kind01K!tXL!sQ77EnvRing5PE!#Y[%!stB3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker!#6x%!sX@=!sX0C!xO<4find!#?P~3SX26edenot!#K6~3SX23env!#C+w!#3s65sc_wb!t;~!t;4p!znE4!znI!{`F1!#s%;3sub!sC<6of_nat!#{m~!#{m,u_small!#53?1!#4mE5!vUI5!vUE7!#7W73and0!#vs>t!w4=pow!y{~!y{/4sc_l!uYE3!tz=add!#Tx8or!#P9~!#P9$6a!#J}$!u759SatDivModCZ_mod_nonneg!s,&!{2=modulo!yVF8!#?UC2!ut~!ut&_base!#S0~3SX25a_off!#FAu9!#Ik&X>!#8{$_add_lit!#6`~!#6`1sp!|x~!|x3s!#OKP9TASK_SIZE!#|4~3rdn!uz{:S8PilotOOM;!#RF%_img!yb~eX8kimg_rdn!~t+!#Zy$4List9nth_errorI!wQP7FdE!#g;$!x1Rfd_lookup!s^Q5m_fds!{n~!{n3fdK!v/Y1!uOQ@m_channel_reader!seQ8m_halted!wMRm_vm_lazy!z9xhapeLaws>!#UD$_has_nil!yyQ5even!$Ds>3app!#Yq~9junk_vals!tQ23Nat3add!}m~eX@!tL+_!$GS$!}u7:!sA%_!v$y!t[,=!$G7%_app_l!#V52Peano2l!#?]6;ZifyClasses;rew_iff_rev!sQB5mkrel!#?|24Znat5Nat2Z6inj_ltK!#]A}!$8Y+3!#^P~6t_em!#^P|1W!$7x@6bv_a!#R\w4UnpW6S8Exit:ref!~i%Z!#;2~X8know_nth!#N;~!#N;+9!$-D$_ok!#wc9x!#]T92ex!#vIw!w:$;S8StdioDefs;!#d?%mmon!#bb|:!xT%Base:file_clean!uV~!uV+>stdout_pending!uYx!#Is/2evK!#R=;!$:Uv!xAA!#P`~!#P`$sr_getK!$^wC!$Fy~c4getr!t/v!$[6&reg_val!#A{J>Riscv!sE+8store_ok!#52~X<kwr_!t8+!zB76!$GC$!u<Z@word_to_le_bytes!#B:~9kread_rdn!$5g~!$5g+7!$'KA2!uc~e5!uc$I!#Al8e!#^S4!#@v3e!#:m~!#:m+4flat!{&~eX;!#]6$_lit!#7P~!$2h$ext!~3%!#4i>C!$R0%_!$Z2~!#3o'=!tb&_zx_id!#_<E3C!#9H~!#9H%5atx_U!t8~!t81R!#Q&~s<exit_leaf_eq!#^w~!#^w2r!t;~!t;3kn!t;~!t;/6sc_ret!#Dg}ReadBase@!$ol%_by_index!#;%+!$9A03!#IUx!t^38all!$8&$!$Gq?3Sem5alu64!#A6~5v_add!${B=N0!$`HA5bv_eq!$`lAbv_wrap!#TK'!#:-'divAZplus_mod_idemp_r!ug~c=!tY&64_mod!u,A@!#7i&!$jr~!$b|'alu_add!#WgA7!#X:%!#X6Dapp!#>>=8inj_succ!sJ>9is!#q}B>pow_po!sND:pow!sJ&!#yG?3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.

(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Strings.String.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SimInv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ExitSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SpecConsts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibKnowFrame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ExitBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Exit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8MainEntry OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibTail OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ReadBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8World OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8.S8LfReadErr_defs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8.S8LfReadErr.S0ReadErr_tail OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8.S8LfReadErr.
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
Definition ssA0 : sym_state := SS 0x14b3c srOOM0 [] knLF0 39.
Definition rA {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssA0.
Definition srA {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rA)).
Definition knA {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rA knLF0.
Definition ssA0' : sym_state := SS 0x14b7c srOOM0 [] knLF0 39.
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
Definition ssB0 {RCa1 : RunCtx}  : sym_state := SS 0x1b3a8 srB0 [] knB0 71.
Definition rB {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssB0.
Definition srB {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rB)).
Definition knB {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rB knB0.

Lemma itinerary_oom {RCa1 : RunCtx}  :
  (s_pc (fst (fst rA)), snd (fst rA)) = (0x1b63c%Z, [])
  /\ (fst (fst rA')) = (fst (fst rA)) /\ snd (fst rA') = []
  /\ (sc_ret resB, sc_f resB, sc_fd resB) = (0x1b3a8%Z, 0x22cf0%Z, 2%Z)
  /\ (s_pc (fst (fst rB)), snd (fst rB)) = (0x1916c%Z, []).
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
    exists (Z_to_bv 64 (bv_unsigned sp0 - 128)), (Z_to_bv 64 0x73030), (bv_unsigned (ev E 5)),
           (Z_to_bv 64 0x936f8), (Z_to_bv 64 0);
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
      | lit_u; change (471088 - 168)%Z with 0x72f88%Z;
        krd HK 0x72f88%Z 4%nat Htc; rewrite Htc; cbn [ev];
        rewrite ext_val_zx_id by (change (2 ^ (8 * Z.of_nat 4))%Z with 4294967296%Z; cbn [ev] in Ktid; lia);
        rewrite Z_to_bv_bv_unsigned; reflexivity
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | exists (Z_to_bv 64 0x22cc8); krd_solve HK                       (* [comment removed for export] *)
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
        apply S8PilotOOM.msg_oom_img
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
    (pc = 0x14b3c \/ pc = 0x14b7c)%Z ->
    length vals = 39%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srOOM0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knLF0 ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 pc) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_die msg_oom (m_fs model)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_S8LfOom ()) [] "#,Xvp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g000NS11g000nS12g001QS13g001oS14Q!s%1g002TS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;O1S1<g0039Q!st$3eS1=!sk$!sc&>O1S1?Q1;O2S1@Q1;g004JS1AQ12Q13Q!t#%BO1S1CO1pB1!u#$Dg004lS1Eg005FS1FQ10f3g005`S1G!tv'=!s%-!s8/4!s8-!tN$HO1S1I!t_%JO1!s/%K!s/%!s$,S1LO3Q!t:&Q!t59=Q1KO1S1MO1S1N!sd1OO3O2Q1Fg006>S1Pg006]S1QQ1;f3O2g007=S1RQ!s%~!s%9g007\S1S!tu%T!s,%UO1S1VO1S1W!s7%X!u>'Y!s,%ZO1S1[O1S1\!uZ,]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1oO1S1pO1S1q!wL&;g008;S1rf4Q1SO2p,3sp0O3g009]S1sg00;KS1tp,2BLf5!w$$=GS1uf4!sK$?3S1vg00@ag00AZg00Cmp,4RCa1O1g00EN!s4/Fn!s4+O4S1wQ!t#'6O2f4g00HNS1xO4p,4SPlog00J:S1y!y>-!s%z=!s%O!}+&zO1S1{O1S1|!x$'}O!{U4~!s93!s$SS20g00JVS21Q1:!wf&2S22O2!vE$hiQ1yQ22!vC~!vC&!s%A9O1S23O1S24!u955!s956!s737O1S28!sO3!s$3S29!zC$K@S2:Q1@Q1DQ1s!y_+<!sC$LaS2;!z%+f1O3S2<Q1vQ!z1-=O2f1g00NJS2=!zU/2>g00P3S2?Q1wg00QZS2@g00ROS2Ag00T0S2Bf3g00UPS2CQ1:Q!#6,>!#601!s/+!y\%2DO1S2E!s2%F!uk=GO2f2g00V6Q1wO1S2HO5p,5modelO2S2If4O3!#8$$!s+%i202M'pB1120i212R!s2%1S2JQ1E!#7$%<Q!#75,<Q1OO3Q!um$Q2@Q2AQ2Bf;Q!uY$!vM$:Q!tE1f2O3f8!se&=!sr$g00WZS2KQ10Q1LQ10!sv3=!sv&!{&$Lf<!sy34O3i222pcpB0122S2Mg00X8S2Ng00XXS2Og00ZAS2Pg00[jS2Qg00]RS2Rg00_9S2SO1!{q1!wS5!wP2!z7$TO1S2U!w3%VO1S2WO1S2XO1S2YO1S2ZO1S2[O1S2\!w`-2S2]Q1XQ2R!tB7=!xi:!#<9-6O1S2^O1S2_O1S2`!x_'a!xl/bO1S2c!y$1dO1S2eO3S2fQ2NQ2OQ2PQ2QQ2RQ!uz54Q!u,/S2gO2S2h!u0$!si$i!siG14Q!ux%jO!ux0k!ux&2SO!|x$l!ssE!v>42W!ti'm!s,%n!t}/oO2S2p!t52q!t5H!s+$!x+%rO1S2s!s~/tO2S2u!u},v!u0P2Y!sp,w!s1,xO2S2yQ1U!y+'=!s%~!s%W!#:1/S2z!s5/!s=,{!s=7!s$SS2|O3S2}!vv/g00_WS2~Q1SO1g00a>S30!w$-|!se+2S31!wc$~Q1eO1S32O3!wh1!sk%Q!sf04Q1{O1S33!sn/4!sn'dO1S35!snG!yS%zO1S3!#:J-2S37!~Q74Q!zr038O1S39!u#I36O1S3:O1S3;O1S3<!t8'=!t8-=Q2^O1S3>O1S3?O1S3@!t+C2FO1S3A!st'BQ1XQ!s\E!sb&E!uk1C!tY-!#:Z$3D!veL2DO1S3!#;,$3F!s,%G!s~%H!#6>9!#7Q1=Q!u>&!s$4S3IO1S3J!t[J=!#Kv$3K!sb%L!uX,M!v=$!yzJ3!#LI-2S3N!sc$!yoKH!u3,O!sf%P!z_'cO1S3Q!snG!um$R!tQ,S!si'bO1S3T!siF3>!u9/U!sf'\O1S3V!ysD`!u7%W!sd%X!sd'[O1S3Y!sdD!#<Z$3Z!sd%[!xt4!#4]'4Q1M!w2-!vU&\!t/'g00a\!t-+1GQ1!}0$]O2S3^!sI+cES3_!sL+20Q29O3S3`!sG+dnS3a!tx3!#>v-!s%2=!s54!zc%L!ty3!s$5S3!wg$cO2Q1GQ!s3%dO2S3e!vQ&!tx&T!tx%!#INh=Q!#H@2!s$F3S3!#?C&!v;&!#>X;!s%23ZO1S3g!s|8!#KqO=Q!#5n$hO1S3i!sv8!s|&S3j!x<+fWS3kQ1GQ25O1S3l!t@4!yq+=!s81=!yU&m!s~'S3nO1S3o!s4'p!tA,S3qO2S3r!{O1!v@&3qO2Q!#DH;4!tJ-!#5w$aO1S3!#@''S3t!s,%u!t=/v!wY%w!wY'k!t%3!tl1xQ2oO2!sS<!#CM-Q2g!sP<4Q!#Ak-Q2t!sP>1=Q2r!sS,O1Q2x!sU9=Q!#Aj+!x~7!~]/=Q2VO1S3y!sU%S3!#@A,S3{!s,%|!t63=Q!sA%!s3&1!w:4!s/%!s|'!sy/!#Tv$!sv4!si;!s%+3!#O$;!u[?!sj2!{K+S3!#V;6!vl:!uL3~O1S40!sm$4!tVI!sT%O1S42!t=6!#G9@4Q!t31S43O2S44Q1UQ2~Q1VO1S4!#;c+!zK5!tB/!tp7!s%8=Q3h!tD16O1S47!s2%!#VI-!{l=!sM/!v9947O1S49!t7/!{hA!sR1S4:!uG:=Q4!#79%S4;!t'F=Q!sM/!wJ4!xr24Q!#3U$S4<!s,%=!t1-1!u:C1=Q!sW'S4!#>d'Q3v!y#:!s?$!#>?%UO1!xX<!t-'3tO1S4?O1S4@O!uJ<!sB/!zH>!|U14?!s[-1S4AO2S4BQ1R!#>:%!#PP&!w+<!ss%2b!sm/O1S4C!zWL!sp'2_!sj1!s$6!wL+_Q45!t/$5!uL%2zO1S4DO3S4Eg00h@S4FQ2OO1O3!s$=S4G!sE?!s$,S4H!sC?IQ11!t;$g00h`S4J!#^I$jCS4Kg00l6S4Lg00mjS4MQ1LQ1uQ1xQ1qg00o]S4NQ2GQ2Ng011IS4O!y+$WO1Q2NQ4OQ3J!s/%g0130S4Pg014WS4!#BY+2R!#H<3!#KS,S4RO1O3S4S!sv&!#NH4!s%8!#=j+!s$5S4T!ss,4:O1S4U!s7'~Q1Y!u2+2RQ2G!s4,~Q1Z!uN,D!s/'@!s/'9!tq@!#9919!tj;VO1S4W!t'32e!tT-^!tb0_!s40`!s40a!t~,!tu435!s/'2!sX-fO1S4X!s7-gO1S4Y!s7-hO1S4Z!s7-iO1S4[!s7-jO1S4\!s7-kO1S4]!s7-l!tt0m!s40n!s40oO1Q4FQ4!{rB!s$G!zc%5CS4^g016lS4_Q!#``%e!#3$$4^Q4_Q!#^j+!s:-!#^60!s?-p!s?;u!sl6!#[p$|!s:/!#XD$!#Q@&!s:&4!#Po-!s:&7!s:$9!s:0=Q!#U;,!s:&B!s:6C!s:$D!s:0H!s:$J!s:0M!tZ6N!tZ6P!s:$Q!s:0S!s:$T!s:0U!s:$V!s:0X!s:$Y!s:0[!s:$\O3!xZ$^!xZMQ!#6O%!#Oc%Q!#OK&Q!#Mv+!#LC'!#JP%Q!#I;'!#H'-3xQ3|O2Q!#6R4Q1qO5S4`Q4Fg018US4aO1g01:@!s8%;jS4b!zd,!s-$b!#4c$cf0!s5$a!s=,!#nQ'>O2S4df<Q2Hf=!#j2&f4g01<JS4eg01<dS4fQ4fg01=DS4gQ11!sq$O2S4hg01?0S4iO2S4jg01@ZS4kQ4hQ4iQ4kQ!sT,Q!u0$!s_%4Q4cO4S4lO2S4mQ1FQ!sb$A:S4nQ1wQ4Kg01BcS4oQ4LQ4MQ4N!#8?%!w]&!#8G$O5!sx+7Q4lO3dQ4eQ!tz$!#9A&!tz/p!s3$b!s3%q!tl$!s9+Q4k!sY3!vR,O4!vk+4S4rO2S4s!u'$qg01CCS4tg01DiS4uQ4`O1S4vQ1x!wF,Q4rO3dS4wf8f7g01FOS4xQ4ag01G0S4yQ1wf<Q4dO3O2S4zQ4zp,2Hhp,5Hlazy!#sv4@O2g01H_S4{!t?$f1O3!#so1AO2f1f3O4Q1FQ1Df2g01JFS4|!sH+BO2f@Q4vO3O3f8f4f3f2f1O4!#pJ24!#pJ$g01L6S4}!t?$O2f3!#pR29O3ei233EQMpB0123i242HK!s2$4i252HR!s2$5i262M0!s2$6i272R!s2%7S4~OMi282KNpB2128f>f0O6i291H!sH$9f0O1!#rW+OO3Q!#rR%OQ2MQ!#>~+Q4J!y\%!yT&1O!#>j'!zD-Q!{}8!{q6Q!za'Q!z\'Q!zW0O!zWH!xl$Q!xM64~OM!ug/!ub,n20010!s#$211000!s'$i2:2HT!sL$:i2;1!s1%;Q2:Q2J!x+3:!#uP%<O2f9!wy31!#wd,12;f0g01M[g01O9S50g01PYS51!sW+1O2S52!zM&2<Q2>g01QL!#ze%f>g01SDS53!yv$O1Q!#{T,Q!#{4,f3f2!sz'g01TiS54!sO,4FQ1CO1S55Q!tQ$VSS56g01X6!#@[&!#g-$57O1S58Q!tn39f1!u>$YXQ1Ag01Z6S5:O1g01[iS5!t`'Q!$13$>O2S5<!tw;O4Q!sW-q!sM=g01][S5=Q5:Q!uB-!}\$^=Q1PQ1AQ5:O1Q1P!sy,f0!sx=i2<1n!xF$<Q5<Q1qf:O6g01^Z!sK,6g01`GS5>g01`cS5?Q10!#8X$a?S5@!#4w$5@!ur$akQ10f!v?$Ag01bIS5BQ10!sB$bgS5Cg01cKS5D!s;'d6S5Eg01dUS5FQ5Fg01e5S5Gg01eUS5HQ10g01f@!}5$5O2S5Ig01fcS5JQ5I!v1$gJS5KO7g01gjQ!t$&Q5GO2S5Lg01hLf0f2Q4eQ4bQ4oO2!|r$bg01i>f0f2O2Q4oO3dg01ijQ10Q2Sf1O3O4S5Mi2=4__ff!|E$=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!vo$!u%%yf0f0O2!{_$@f0Q21Q1!|:&Q2dO2S5NO2S5OO1S5Pi2A7__arith!sw$Ai2B7liafas!t0%BQ1y!si%g01jIS5Qg01l0S5RQ1rf>O1Q!{|+O2S5SQ2eO2O2S5TQ5TO2e!se+Q5QQ5Sg01mV!y`01!sU%U!sL2oC!sL7VO2eQ5>Q!y$'Q!x{/Q5AQ!xj&Q5C!w^,EQ!xV$Q5GQ!xL&210S5WQ10Q5IQ5IO3g021SS5Xg022:S5Y!w[%O2S5ZO4Q5KO7Q5LQ5!#4{$=!wP%!wG%!w?-F!t&%2]S5[!wJ%Q2SO3!wO%Q5P!w#%!vt'F!tM$[Q!vG&!sQ$e!s=-VQ5UO2g023:S5\!~4$CQ5!zN$]O1S5^O3e!#8s%3?!tN+f0Q3?O3i2C1z!ti$CQ4e!sJ%O2!xy03?!vq%_g023ZS5`Q3?!vy&!vv2g025HS5a!vm&!|l'25fS5b!w,9!wD>Q5ZQ5JQ!w&%3?O2S5c!w&+!s^@cg026JS5dg0271S5!uN$!sn%57O2S5fQ1:O3S5g!sv&!w|=g027TS5h!z\$S!tU$g027oS5iQ3?g028KS5jQ57Q1G!#PW$2S5k!vO%lf0!x805leO2S5mO6!x+&!{/-Q3@!s[%n!w]$e!sH5g028h!{Q7oQ!xd,0O2S5pO1S5qO3e!wl9Q!wg2!{iC:TS5r!wV'cO3!w[$!vq%fQ13Q33O1O3!{dBQ1yg02;7S5s!vf'Q!vV+!sh$2S5tO2!vQ21yQ5sQ5^Q5qO2Q5tO2eg02;TS5u!sB$TQ5[!ve04!}B$vO2S5w!t%$<O1S5xO2S5yO2!sZ$w!|U&KQ1;g02;nS5zQ5S!#t1-4RO2S5{O2S5|Q1;!#4I0RQ1rf?!#4~2}!#4~%!t_+f!wR$~Q!tK$60O2i2D1b!|y$D!tK%!$>Q$!t-&5O!uA,!}-%5sQ5~!tY$!s~%!sn$1O2!si-0Q5sQ22!t~%62!~;$!sq&f0!sX&3!sX&C!sX&2d!sM%f0Q5[Q6!t#'4!sM'g02=UQ22Q3]!vO%2SQ22!s1+!s<,g02>F!sO'O2!$:b-Q5>i2E6__sat3!x9$ES65!#73Cg02>fS66!#31U!#7/$0O2Q!#<k%!zL$S67g02?JS68Q5F!{QB!sk'dO2S69!sn$!#8H$!{c%I!sF&!wW$3S6:!#3X&x!s6%;!#3R&8!#8PEyQ20!y7$6<!s3$dQ5[Q5sf!z9%!wY&=!vs-!#=8%!$Dh$loO2S6!s|%Ai2F;!#<v%_de!#>;$F!xr$`!s~$!~aI!#7E[69!#7:G69Q5dQ!#6oEQ!#6j'2dO2Q5i!u;$!#6P$6?!~}26?eO2S6@O6!|H06!|@$S6AQ5`Q62Q!z9FQ!z4XI!#:?+29O2S6B!z7+CQ!z2'!t$:67!sH+!wD^:!wDI:!wD2O8!zeIf!uO'D!zr&1O2S6E!wk,5sf!#4,&F!wu%6F!wu&!~o/!{$3hi!{/'3S6G!xB-FO2S6HO6Q1rf>Q1SO2S6If9O6!#8=2!#5z'!#;i0?lS6JQ5{!#;c$g02ASS6K!s7+!|j+L!#EH%!#98/|!sE+MO2eQ5vg02C9S6NQ5S!#8j-3S6OO6O3Q1E!sj$V!#9|1g02De!#=A56P!t,&Q!#6B$6PQ5UO2!t:$!#:n$!uE0Q4WO2S6!v{$SQ5nO2S6TQ!#:f,6S!#:f&Q!#:F'!si0}!si$!#CV'!s9%!#?P$O2Q60!#9C/!#:-1s!w/04VO2S6UO2S6VQ5_O2S6WQ!#:+3!#9y'6WQ!#9o34V!sC&5sf0!sj&XQ!#9o+!#Ez0!tP$4V!#5{$Y!sM/!~+^!}&/!|k@!#8A$!#8>$!up$!#A1$S6[!}+$!#8:N!#80$!uC$!#FD$6\Q!#8%2Q!#7s&!#7d&_Q5mO6Q6VQ5`Q4V!#7l~!#7l$Z!#3NHZ!#7lS4V!~u%4V!#7l']!#7l2]eO2S6^O6Q6AQ!~\$!~R,6TQ!}c+6TQ!}P'Q!}81!~e3FR!}53S6!z/$`Q5oO2S6aQ!};-6`!};%!zf26X!u%$!z\96Y!sC/!#H7dQ!yq%!vz+!#Go=Q6\!tJ$!#J}2!yK,!vj$!vO%5k!v['a!s2&!#D52g02H>S6b!uCp9!yl$B!uCF2dQ29!#Io62dQ6b!x\$OQ6@!#8P'!s:%!#6u$!s2%!w}5!uC-!w}5!u`r[!u`L6\!u`:6\!u`'!x18!uh+6a!s2&4eQ1AQ11!#a]$6cO1S6dQ5=Q6c!#UP$6e!#\:$6dg02I6S6fQ1wf2!#;|&UO2Q5]O4Q6e!#Us%6dQ!sJ$Q1;Q68!s~$pB0000Q6UQ1!sQ$d!sw%f0!t7'0O2S6gO3i2G1o!vp$Gg02JV!#`^+!tE'!sj&g02LEQ1wQ5Sf2!#`{-Q1cQ3lQ3q!x4$]f0!uX&!$%?$2MkS6hQ2O!sY2O3O2!x1g!#V`%l!#J[$6Z!x9F3l!#8f%i!#4z2ie!~kn!tg%qO2!ytI3q!#SG94VQ5\Q1]O1O2!sL$eO=!#W+$!xf'f2Q6RQ5pO4Q6g!#V~%!sB/_!sB-p,4Hfd!yv$1Ag02NIS6j!wo$OAS6kg02P9S6l!#hb+!#pL&2Pm!#7=4mO2!yg$jg02RZS6nQ6mO1O2!t7&rdr!#dC&2SR!sz-4oO3S6oep,2Hh!tZ%Q1;!tU$TQ!sN-68!s=$O3S6pe!#sV+FQ11Q4fQ1;!$v}$6q!sa$UH!t1/FQ6q!sa%reg02V@Q!#k43Q56!s;3Q4Fg02WlO1!vg$!#th&5RQ1rg02XbS6sQ1;f@g02Y?S6tf1O1O3O!#VP06uQ2!$&X'qO1S6v!s7&!$1=&Q!$0W'!$/k'!$/c/!$u@1q!$-X,6wO1S6x!sS0!s:%yO1S6z!s?1!s:${O1S6|!tQ'!$0@4@!tH96!$\}'S6}O1S6~!t&1}O1S70O1S7!$,@-RQ!s:%2O1S73!s?1!s:$4O1S75!s?1!s:$6O1S77!s?1!s:$8O1S79!s?1!s:$:O1S7;!uF4!$0i<!$0a'!$0Y'!$0Q'!$0I'!$0A'!$09/R!s%B7:!wj,!s$/S7<O!v=2<O1S7=!s<3=O1S7>!s<3>O1S7?!$13DS7@!sA;!s$3S7A!#|`,!{A$Q!{<%AQ6tf2!{767Bf!tf$2OQ!$i,+!$iy'!$f@'!$hS'!$gM'}Q!$;:0S7CO4!t<&BQ6tf3O!tY$<Q2KQ1Pg02ZeS7D!#u6%CO2S7E!s3%Q6tf4!t[%FO2Q1P!~f$Pf0Q7DQ1qQ1jO2S7GO3pB012!sv&Q1j!sP+Q!s}+DO2S7Hf0O2Q!sW5q!sW/f0!s~$!sM/4e!sA$GO2Q7Ef?O6Q7Fg02[<!tl$6!t{'!uX$C!u''3O2g02\j!s;2!#gs$P!te&!t^'!#O}%1rfDQ1SO2!s3$F!sH$!$~h&!#Nx$f?!x%,DQ6tf5!vk%S!t<$]I!s;+Q1S!uU/g02_4S7IQ1Sf!#PV&<!#;A$g02_LS7JQ!sD$Q1q!#Zf%S!$Cz%!$]S$S7KO2S7Lg02`7S7M!t$$0Q7IQ5\Q5ig02`\!tB$S!#nW%2!u=$qQ7K!s7&7KO2O<!#>:a!#L@$Y!sv+!#<WA7L!#<O&O4!#<Q%7Hf@O6O4!wP&!w;$1Q!%&r-Q7CQ!$&u93IQ7A!sF$RQ7?O1S7NQ4N!$?Z,!$Px1!$HR$G!#3'8O!~U&!#8x'!$_~2!s/%!%0h/!#32'4PQ!$CP323O1S7PO1O3S7Q!sO'!#9c3!#9?'!#9/'!#8w+!#5y&3V!tb,57O1S7R!sR'!#8`&!#8P'!#8@'!#80'!#7x'!#7h'!#7X+!t]'3QQ!#4nNSQ!$-,&7CQ7NO5S7TQ!$/=?!#lh$!#5,3Uf6Q2Hf7!#>?&Q59Q4eQ4jQ!$7k9!t6,!$7k&7V!#~9%!$0,9!y<%!t~2!sk+7Q7VO3dQ!$6O&Q4tQ4uQ7TO1S7WQ7CQ!$6E1f5f4Q4xQ4aQ!$68$6Q7UO3O2S7XQ7X!$689!uu%5!uu1Q4{!t7$!#8[2f6!sN1!$6G0Q4|!sM&7!sM2:Q7WO3O3g02a>!$6B6Q7O!$685g02beg02dH!$NH'55O2Q56g02eb!#ag,7O2S7YQ!%+,+}!#EC$!#C]1O2Q59g02fG!$-$&4f3!xP+7YQ55g02h1!ug,8!y-3Zf3f5Q1pQ4Ef1!#L?,Q6hQ2O!sA$O3O2O8g02iWQ1wQ7Zf3Q4EO4g02kGS7[!#Et$g02kaS7\!s4%Q7\Q10Q10Q!s80!s/$5hg02l;S7]!u+':f9f4f3Q7Yf2f1f0O9Q5hQ6p!s+$rQ1!#fI$F!#PG$Q55O3S7^!t$5g02mmS7_!s}';!$M+9!s%$2X!#4=$`!#4N2a!tP$5i2H3rp!$,`$HO2i2I3w!s5&I!w@$!uX0!ua:!us:o[S7b!tt'?f5!$=&&f0Q55!us%!#JI$6jO1Q6kQ!#Kn4!yX'O2S7c!#Kc&Q6nQ7c!yA&6oO2S7dO2i2J3ca!$3k$J!#;K%!uH$K5bufs!$&7$KO2i2L4bufp!s6$LO2i2M2w!s4%MO2i2N2w!#xh$N!#eq$O2O2i2O3rp!sz%OO2i2P3w!s5&PO2i2Q3tid!s5$QO2i2R2t!sw%RO2i2S2s!s4%S!{^'[!%8x%!#7y$eO2S7fO2S7gQ!y}'!yoAQ!yj,9f8Q7g!ykC!y]7Q!yX,:Q!x}'!vT'!xofQ!xj,>!xj57d!t3&!wq-!wh'!w`'!wZ'!wT3!wM'!wF'!w?'!w9%!#jC&:O2S7h!vp$!vgG8f7Q7gQ7h!vh`9!vh~Ca1f=!vh~!vh+!#f>$g031PS7i!#6Q%9!#6Q2jQ1VO2O2S7k!zu1!vz57f6!vz+!#gC%!s~+;!s~3l!s~$S7mO2S7n!wO[8!wO~Ca1f<!wO~PQ5N!vq,!vh06f5!vh<:!vh3o!wh+pQ5N!vfY7!vf~Ca1f;!vfw!$A-&SO2S7qg0333S7r!ve-5f4!ve,7k!w6$q!v=W6!v=:S7sO2S7tO2S7u!vFg:!vFiS7vO2S7wO2S7xO2g033N!v3@!#zq&QQ7jg035@S7yQ7Sg036gS7zQ1?Q57Q5>O3S7{!y'$1!#R;'Q7g!#R8&S7|!sp'zQ7j!$7F-7PO2S7}O2S7~Q!sM'!#{E,FQ1;!$6D/7P!z;%!t'+Q4e!vW$gO2Q1rf9Q1SO2f7!#Oj'!$$,47jQ6JQ7!#EE$2Q6K!s2,7!#eH&1;Q7~!s5&!sY%7QO2Q6N!u6$!u3,3O6g037JS80f5Q7{!vt$8kS81!sZ$S!s;$f3O5O6!vk/Q!vf$Q!va%1G!%EZ$82!vi%83!vi4h!ud3h!#Km$!sv+4UO2!sM$eQ!tX$83O2Q!tS-83!tSFHO1!tP&4!tP4Y!tP3Y!tP27RO2!sM$!tP'4!tP24!tP-0Q7f!{s$yQ1GQ28O1S85!$;2$1GQ3WO1S86O2S87!z|&!$#S~!$#S+YQ10Q85O2S88!$9,,!$JU'!#WC$eO2O3S89!sV'!tw$:O3S8!$#tT!ul$Q5[f1!s~$S8<!sv$O!$#{?!#8I%gO2S8=Q5`Q7f!v=`!$58~!$58+8!$9VH89!$58W6DQ!$4|/[f2!vp&>!#^3$8>!$4|;Q!$4g38?!zg26D!zEfC!zEI8!#}I0!utJ1yQ8<Q29O!$?Q9hiO2!y\08=Q!u]4!#r>%3:MS8@Q1wf5!#6>%87O2!#jTD!s%~!s%~Q1RQ7!#_q1!s$~!s$LS8AO4Q4o!#6x%Cg03;MQ1wQ7jf4f6Q1!%BR+3cQ3dQ30Q3gO1S8BQ8A!$\|$!#X806Q1\!#}BqcO2S8C!#{j+8BO2S8D!#}PFc!sS$!$/b2!thfr!tW$DQ8:!$RB%!s7%C!u&'dO2!$REFQ5sQ8BQ86O2Q5s!w&%O2S8E!#}r98BQ5\Q8AO1O2Q8EO2eO>!|`%Q!|[%4!#A648BO2O2Q!xX+g03=7S8!#i4&:!#mI-!sn+6!#AH/!si3!#==$!#mt&f8!#A@$!sc+5!#AH,2!wu&G!sf/!#59G!$<cFIQ8DO3Q5XQ!#;_'!$F$E!$^L$sf!ya%!#;d%!#<d$!#;a$3!#50,O1!#5%/!sc%8GQ5[Q7f!#=0%HO3Q8!s?'!#5:&!v'&8Q2L!vX2Cf1Q8H!$ny$2129i2T3H!$dH%T!s+%!#6914:Q!#@Y'3OO1S8I!#q?'C!|ym8I!$/=$!$@[%:O2S8J!{+F8I!sS$!zq2!#?&%hO2S8KQ5`Q4:!$@&~!#>@$J!#>@HJ!$@&T:!$@&%:!$@&&8L!ug28LeO2S8M!w}4f!#Cy$!wum8J!uc$8!wbF4:!tJ$!ty3KQ!tv$!$RL^!wkW!yo$!#eJ+8NQ!$Yy-!scB!$SH,4D!#we'S8OO!#Dkdd!tTOd!u?,27O1S8P!t\+!#B'H!yl%!u~&f0O2!y;%4DO2S8QO2Q5h!#|4$f1!z4$f1Q!t2$!#BW3!|q$1rf;!#]k$8RO2S8Sf2!#Bg1!su'Q7k!{+%7k!sw&e!zi1!$7o,!#7l'[f!~x%O2Q1UO4!$=h$g03=SS8TQ1U!#qb&p!#Xq$!#?2,>[S8U!#?5,!%CU&43Q1Ug03@Ag03AhS8VQ1SQ1UQ45O4S8W!#??'4OO1Q5=Q4OQ8WO2S8X!#Oy%!sA%g03BHS8Y!#:P%!t+/O5Q8XO3!$]j&7Jg03CjS8ZQ1!%DQ%1U!w=$!#sJ'8!~2$[Q!$$+'8ZQ5\Q1yg03DDS8\!s`,!sX&!$$$$!{4-]Q1UQ8!u3%0!sw&^!$$Db!|2&Y!sy,_!~UC8[!$$G2S8`!v$+Q8ZQ1UQ1!vj$yQ8!%ZH$!{-$aO2S8b!uy5Q8\!uQ&8^Q1XQ8a!uZ'!sX$c!uZd_!uZ-!sy$d!uZDb!uZ5e!#9V~Z!#Cn+5Z!#45&3!#TW$f!t|+!t$V8f!#:'/!#;D^!y0'S8g!#F?GfQ8_!#F?%!#Rl,!#;VG!$qR$43O2S8h!#4`'8hQ5k!s4%!sM%!zp%i!#F>&h!s7$!#<0%O2!#Hj4!t,/!#_4044!#_4+!s2%S8j!tG,j!tG25\Q1UO1S8kO2S8l!tO'jQ8k!tO0eg03DfS8mQ7jQ44Q8kO3eO=!#5a/!#G|&44!#5Z/Q!#5U$!tp%8W!#5U&Q!#H&$5zQ7o!sY&;!su06f0!sl$S8n!so4l!so-!#H5&!#sx&!w2$og03FQS8p!t+$3O2!$Hj15Q8o!tr9o!tr/!$O,$!sI-g03H:S8qQ!#73'7mO4O!x,$r!$O74!#8H-!#m>1<O!$+d0!#m;$!uK0G!#a[%8R!v:,!s~-f0!tF%s!t;<1rf<!#;9%t!t&2D!t&AQ!sW%Q8s!#bM-!sJ3!$vG&!#WA%SO2g03Ib!s3$R!w:$!vH/8RO4g03J!sb&!#B4$p-0Q!#B7mg03L<!s?7f3O6Q!#A:0!#@ND!#Di'!#@<Bi2U4__!$'8%U!uJ&5hf1Q!#@6$if1!#FZ%!#@#+!s+$Uf0!#<L-!w}+=!#s;&8uO2Q8u!&4A$!#^Y,3!{7+8r!xn67n!x\'e!|]'!{X'!%@L$V3Htc!sr$V!s+%!#Fk'!#?r7!$-Z1!%kR/8v!tF$!sP%!#?{6!%Oe&2S8wO2S8x!#@',Q!#?~2!st$O5Q8wO3dQ8`Q!#:N~!#:N88v!#:N$y!#:N_y!#:NG!#9yIy!#9yb8vO2S8z!#8X+z!#8X'!#9n+z!#9n\!%be,!t9%{!#9~+!s2%S8|!tL,|!tL,!#9k'|!#9k3Q!#9f$8{!#9f?8{!#9f<!z9-}!|^%~!#9q1!sd%!#5Y&!#9b7!sk,90!#6A-S91!#9m'!uk$92Q!#9h$!yX$!#9h29!tt:o!t//3!tt$94!#9s6Q7q!sD%5!#9`-95!#8}&S96!#7L%95O2S97!~Y+!tI&!~Y%W3Hrd!x@$W!s+%!~Q93xQ!&1Q7!$Fw-3nO1S98O1S9!%`@1S9:O1S9;!~n79;O2S9<!#Kk/!~f4!tM$O5Q9<!#Kf-Q!#Ka-X!#Ka1aO2S9=!#Hf9!#K\18]!#Hp%!#HeeNQ5JQ!#HZD9=!#HZ39>!uP1X!#K6+a!uF&?!uF:!u3&!u<md!u<J?!u<5@!#7H~!#7H63!%2@$9A!#7H^9A!#Jpk!vT'S9B!#7uF9AQ8d!#7u_3xO2S9C!#6O'9C!#Jp2!yS$D!#6Z%9C!s7$!#8$b!tD%E!#8$+!s2%S9F!tW,F!#K$5XO1S9GO2S9H!t_'FQ9G!#8;79EQ9G!#8;<9EO2Q1X!#6E/X!t{&9;!ss&!#800!sY%!#J{5XO4S9I!so4l!so-!#J{1!uw%J!#84%!zD$!#843J!tm9o!tm/!#8%2X!t-&9:!sI%S9K!#81/K!#J0'!#8-%KO2!#8'+!t@%!#jH'!#7|?1!%|m9!&1L&!#7h-LQ!&1'=!#8?4MO1S9N!#8?7NO2S9O!#8?@!t=$O5Q9OO3dQ9>Q!#3]~!#3]89L!#3]$P!#3]_P!#3]G!#30IP!#30b9LO2S9!#d\+9Q!}W+!~},Q!~}h!t9%R!~}-!s2$S9S!tL,S!tL,!~j+S!~j<R!~jAR!~j>N!~j9R!~j/!~[9N!~[:!uU%T!~[&!yB$!~[4T!~[<N!~[EMO2S9U!~^%V!~^0V!~^3V!~^/T!~^N9MQ!&DL54!s27J!~p3!~G'WO1S9X!~G8XO2S9Y!~GBM!~G&Y!~G~!~GBM!~G%Z!~G`Z!~GoZ!~Gd!yU$[!|y,[!~G6[!~Gi!t9$\!~G-!s2$S9]!tL,]!~G6]!~G<\!~GA\!~G>X!~G9\!~GEX!~G49U!~<'M!~<7U!~<<X!~<E!#b4%S9^!~90^!~93^!~9/U!#=qS!&BO$S9_!#La'!sF&f2Q!#Yp@!sY,!#Yu'!#N57!sJ&!#N:/!#r=+9`!#N?L!s94!#NIiNO!#L3B`!#L34aQ!#NL'!#46~!#460_!#46$b!#46_b!#L6k!vW'S9c!#4cGbQ8N!#4c`_O2S9d!#3=+d!#J]1!yo-e!#3M&d!s<,!#4xc!tN$f!#4x,!s2$S9g!ta,g!#L@5!{j&1S9hO2S9!#_$&9gQ9h!#588fQ9h!#58=fO2!s|+!#3h-!|1&!#]T%9j!#5=2f!#LJ9!sq=!#]Z2k!#@o+!v'$l!#5Y&_!#5Y6l!t%@!#]T%m!#5^5!sI&!#]Y&nQ!#p;32NQ1C!tY$BQ2SO2Q55O3O2S9o!#]w+p!#5|&oO2S9q!#6#+!tf-!#Lw[=Q1=Q9!&L3%S9!&T',S9sQ!#^K8!&JH0!%#,99tO1S9u!#Ah7uO2S9v!#AhAs!#Ah%v!#Ah~!#Ah@s!#4X$w!#4X_w!#Ahnw!#AhcsO2S9x!~H,x!#Ah5x!#Ahh!t9$y!#3n,!s2$S9!#kX+9z!#Ah5z!#Ah;y!#Ah@y!#Ah=uO!#Ah7y!#AhD!s`+!#M12!uU${!#3@&s!#3@6{!#As;!t^,!#As;!#z]%S9|!#As/|!#As2|!#As-{!#XfZ=Q!~[1}Q!&E[+!#A}D}!}c%!#Ax$!}c~!}c>}!}c%~!}c`~!}co~!}cd}O2S:0!|=+:0!}c5:0!}ci!t9$1!}c,!s2%S:2!tL,2!}c5:2!}c;:1!}c@:1!}c7!#>1%:3!}^2!sT%!}^:!#=s1:4!}Y,!uK$5!}Y'}!}Y6:5!tT5!#=i%:6!}T8!#=d%:7!}L/:7!#=F':8!}O&:7O2S:9!}R+!t9&!}R4!$v-'!th1!u9%!#bf2!s/$2!&W11S::O2S:;!t-$S:<!t~/!$/X$O3i2X3ds!%Xo$XQ:;!~q9::!~U&::O1S:=!#=U6:=O2S:>!#=U@!so$O5Q:>!~p~!~pA::!~p$:?!~p_:?!~pn:?!~pc!xW%@!}J,@!~p6@!~ph!t9%A!~p-!s2$S:B!tL,B!~p6B!~p<A!~pAA!#=U<:=!ss&!~u2A!#=UC!s`,!#=U':;!~o&!y7$!~o'!|D1!#==%!tF-!~g5:;!~g%C!~g0C!#=51:C!#=5,!}Y&!~a3O4Q5ug03L`!$zp&4O2g03NJ!s6-Q7r!vV2!#3$5!#Hu0!&l%$!#322DO2S:E!w1%:7!'B^$!s|>=Q!&l/+S:FO2S:G!$'[$95O3!#3M9D!#>|N!sT$!#>|~!#>|D:D!#32$H!#32_H!#32nH!#32c!xW$I!}d,I!#325I!#32h!t9$J!#32,!s2$S:K!tL,K!#325K!#32;J!#32@J!#32&!#>i4JO2Q:4f0Q:E!~F'D!#>76!{h'!#=|+:7Q:8Q!#=H-E!#GtM:F!$=i0!{ZBF!$=I~!$=IG:F!{Z%L!{Z`L!$=Im:L!$=Ib!#4N$M!z4,M!z4+!$=I':M!$=Ig!t9%N!{Z-!s2$S:O!tL,O!tL,!$=I&:O!$=I::N!$=I?:NO!$;S%!$<~3!sA$91f0Q:G!{Z'F!{Z7!#7_&!$;q+95Q96Q!$;=,!sJ&!#:A4O3!#9x:4AO2S:P!#^d,9oO3!ve$!#:NB!&{q$!'Pi0:QO2S:R!#:?+S:S!ss;4CO2S:T!sR/U!tGM14Q3!'KE1S:VO2S:W!#?p4!sk%7a!w{%S:XO3S:Y!t8H!t;$!%Q?3:ZO2S:[!t8;38!t8'\O3S:]O2S:^O2S:_O2!#4084A!#ofS!sY,!#<n+!#m'~!#m':4A!#4:$`!#4:_`!#<nH!#lVG:`!#lVb!{}%a!~l,a!#;H+!#lF&:a!#lFa4B!#4/+!s2%S:b!tA,b!tA,!#5U'b!#kv:4B!#kv?4B!#kv/!#k^3!sF$9kf0Q:P!#44%!xE$!#443!#30/!#jV+9nQ9pQ!#iW,!sO/!#S<4rQ:SQ:_!#<{9Q!#EWOQ!#EW~!#EWHQ!{g%c!{g`c!#EWnc!#EWcQO2S:!#u?+:d!#EW5d!#EWh!t9$e!#<{,!s2$S:f!tL,f!#EW5f!#EW;e!#EW@e!#EW<e!#EW'R!#<{&Q!{m7R!#EWER!#EW87rQ:UQ:^!#8V9C!{cO!sT$!{c~!{cF4C!{c%!#}e_:g!{cog!{cc!#@$$!$n~+:h!{c6h!{ch!t9%i!{c-!s2$S:!$o'+:j!{c6j!{c<i!{cAi!{c=i!{c+!$>3&!xK$!{c4T!{cFT!{c=YQ:]!#8H9V!{c&7aO1S:k!#cH7kO2S:l!#cHAV!{~%:l!#8c~!#8c@V!{~%m!{~`m!{~om!#8ccVO2S:n!zX,n!{~6n!#8ch!t9$o!{~-!s2$S:p!tL,p!{~6p!{~<o!{~Ao!#cH=!ss'!|>2o!#cHD!s`+!#cH+W!#9O&V!|j7W!tS9o!tS/!}&&XQ!#cB-X!#cB2X!#cB-W!#X[NZQ1XQ39!}4739O2S:q!}4BZ!}4&q!}4~!}4BZ!}4%r!}4`r!}4or!}4dZO2S:s!{f,s!}46s!}4i!t9$t!}4-!s2$S:u!tL,u!}46u!}4<t!}4At!}4=39!}49t!}4D!s`,!}4,[!}4'Z!}47[!}4;!tS-!}4&\!}40\!}43\!}4/[!}48O4!s$%!#Z9:5sQ38!#l;/2T!#W#+vO2S:wO2S:x!$pu4!#Wq'2{O1S:y!u3%S:z!#Zy<!t<+3RO1S:{O2S:|O2S:}!v26N!su%~O3S;0!sxE;O1S;1O2S;2O2S;3!#>~%!se$4!seA8aO2S;5O2S;6!s]&7O3S;7!sZ>3]O2S;8O2S;9!sZ/:O2S;;O2S;<!#Y}::w!#g/%:yO1S;!#|27;=O2S;>O2S;?!#5]?w!#gM$;>!#gM~!#gM:!s/%!$mT$!v%$@!#5q&vO2S;AO3O3S;B!#5v^;B!#gfm;B!#gfcwO2S;!$m:+;!$m:+!#gf';C!#gfh!t9$D!#5v+!s2%S;E!tL,E!tL,!#gf&;E!#gf:;D!#gf?;DO!$~1;;!#{-%S;F!#5y1!s\%!$~%?;!#|Q1S;Gf0Q:x!#5|&w!#5|6x!$}n:!tY,H!#6#+z!#6#/z!$0:';I!#6&&zO2S;J!#6,+x!#i<7Q7rQ;0Q;<!}p:|Q1XQ2e!%0_7eO2S;KO2S;L!}h@|!#@G$;K!#@G~!#@G:!{m%!}]+{O2S;M!}]%N!}]`N!#@Um;N!#@Uc|O2S;!#pw+;O!#@U4;O!#@Uh!t9$P!}]-!s2$S;!$m5+;Q!#@U4;Q!#@U:;P!#@U?;P!#@U<!'6Z$O2S;R!}]3P!#@XC!sc'!}],Sf0Q:}!}]'|!}]7}!#@[:!tY,T!}],~!}]0~!}],U!}]'~O2S;V!}],}!#U9;;4Q;!$9[9;2!}]+!}BA!sO$!}B~!}BO!#@J$W!}B%X!}B`X!}BoX!}Bc!#Bn$Y!{t,Y!}B6Y!}Bh!t9%Z!}B-!+6}$;!$l0+;[!}B6[!}B<Z!}BAZ!}B'!}#5ZO2Q!|P$;3!|P&;2!|P6!#F#&!|51;UQ!{l-!sJ&!{l87Q;:!{l:5!#fdN!sT$!#fd~!#fd?!{q'8d!{f%\!{f`\!{fo\!{fd5O2S;!$q|+;]!{f6]!{fi!t9$^!{f-!s2$S;_!tL,_!{f6_!{f<^!{fA^!#fg;!sA$:4f0Q;6!{f'5!{f7!#N0&!#fg=!sJ&!#\HH;8!{]P8!{]~!{]L!#MY%]O2S;`!{h%a!{h`a!{hoa!{hd8O2S;!$#\+;b!{h6b!{hi!t9$c!{h-!s2$S;!#y\+;d!{h6d!{h<c!{hAc!{h=c!{h+9!{h'8!{h79!{hF9Q!#Z|>ONQ7rQ6pQ7x!&~f$7rQ6rQ7w!&ce'5uQ7uQ7vQ7rQ7^Q7tQ4eQ!'/m%!$Uw%7sQ7q!&P~,!&HX'5Q7aQ7q!&HY+!sN$!#\>;7a!#UU%eO2S;f!#O-$!#[\A7a!#KR%gO2S;hQ!#YG,i!s]A!#Am$jO2S;k!s]/l!s]A!#[9$mO2S;n!s]/o!sZ>!}V%pO2S;q!sZ/rO2S;sO2S;t!#[9:;eQ1UQ;=f2Q!#Zn@!sO$!#Zn~!#ZnJ7!v?$uQ!#Zc&v!#4>_v!#Zcnv!#Zcb!zX%w!~p,w!~p+!#Zc+w!#Zcg!t9%x!#4>,!s2$S;y!tL,y!tL,!#Zc'y!#Zc;x!#Zc@x!#Zc&!#ZH4xO2Q;Gf0Q;f!#4>&e!#4>6!}i&!#YV0;IQ!#Y5,!sJ&!#Eh7iQ;t!{l:g!#=1Og!#=1~!#=1HuQ!#Xl&z!{f`z!#<~nz!#<~cgO2S;{!z@,{!#<~5{!#<~h!t9$|!{f-!s2$S;}!tL,}!#<~5}!#<~;|!#<~@|!#<~<|!#<~'h!{f'g!{f7h!#<~Eh!#NP<lQ;s!{f:j!{fPj!{f~!{fM!#W8%!$uM_;!$uMn;!$uMc;jO2S<!$uM+<!$uM5<!$uMh!t9%1!{f,!s2%S<2!tL,2!{f5<!$uM;<!$uM@<1!{f<!sA$!{f%k!{f'j!{f7k!{fFk!{f=oQ;r!{f:m!{fPm!{f~!{fL!#W8%<3!{f_<3!{fn<3!{fdmO2S<4!z@,4!{f64!{fi!t9$5!{f-!%>w$<6!tL,6!{f66!{f<5!{fA5!{f=5!{f+n!{f'm!{f7n!{fFnQ!#W8Mp!{]Pp!#8E~!#8EK!#W,$<7!{]`7!{]o7!{]dpO2S<8!z7,8!{]68!{]i!t9$9!{]-!+-r$<:!tL,:!{]6:!{]<9!{]A9!{]=9!{]+q!{]'p!{]7q!{]FqQ!#W,?!s$%3!s624i2Y4Kti!%z~$YO7g03P4Q57!'Ue0!{K~!{K%!&@9+!sS@!&?z$YQ!&LT%4O1S<;!&LT,!z,F7O2Q5iQ57Q!s`$!yZ2O3O6!+Li9Q4}Q7TO!+Ld6Q59O3epB012!#v5$4!s+$!#Z1$!+I@$7!+IT&i2Z2P!&Z\$Zi2[3HL!tO%[i2\5vals!s5%\!sn/i2]1!+Me$]i2^1!+MX$^!'@f+6ug03Q^!']00!'@^,7Bf1g03SK!']R1!+OL33!ua%g03U8!']~2f2!ul7!&mk3!s+%1eOP!t''IQ52!v='!v7/]!u=%O2i2_4STE!+>3$_i2`3Hhi!s3$`i2a3Hlo!s3$a!v11b2P!+PA$bi2c2HL!s2$ci2d3H!,B`%d!t5/i2e4vals!s4$!t[%2o").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Variables (tid : Z) (R : bvmap 5 word) (M : word -> option byte).
  Hypothesis Rsp : getr R 2 = Z_to_bv 64 (bv_unsigned sp0 - 128).
  Hypothesis Rgp : getr R 3 = Z_to_bv 64 0x10800.
  Hypothesis Rtp : getr R 4 = Z_to_bv 64 0x73030.
  Hypothesis Mstack : stack_writable M sp0.
  Hypothesis Mimg : Forall (fun iv => img_clear M (fst iv) (snd iv)) lf_ivs.
  Hypothesis Mtid : cell M 0x72f88 4 tid.
  Hypothesis Htid : (0 < tid < 2 ^ 22)%Z.
  Variable cw : Z.                           (* [comment removed for export] *)
  Hypothesis Mgot : cell M 0x21cb0 8 0x93298.
  Hypothesis Mcanary : cell M 0x93298 8 cw.
  Hypothesis Mnl : cell M 0x932bb 1 0.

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
    ltac2:(KReplay.run1z (kr_t_S8LfOom ()) [] "#$oEp%1p%2p%3p'2p,4SPlog00J:S10g005`S11g001oS12Q!s%|g003eS13Q!s%Lg002TS14O1O1S15O1!s${g00JVS16g001QS17!u67!tT&8!s,%9O1S1:O1S1;O1S1<p,3sp0O2S1=O!w%%hiQ10Q1=Q11!v9D!s%~!tn%>O1!s$t2g03Vfp,1Eg00=GS1?p,1Rg006>S1@g02_4S1Af0g007=S1BQ!s%~Bg007\S1CO!wd$DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO2S1cQ1@Q1cg005FS1dg000nS1eQ1<O1S1fg037JS1g!vi%3XZS1hQ1eQ17!{y$!zF,iO1S1jO1S1kf1g03Y6S1lg036gS1mQ1jg00_9S1ng01`GS1oO3S1pO4O2g01jIS1qp,1EQ1hg011IS1rf1Q1?g00]RS1sQ1nO1O4O2O3i202HipB1120f1Q1AQ1CQ1b!sn$<JS1tQ!u'$1PS1u!sy%HO2O2Q1dQ1fQ!u?%Q1hQ1k!s_$lQ!tT%Q!tO+Q1r!s@$?Q!tF0epB0120!vL$@!tE$Bf0O1!tI$!t'8Bf1O1!t/<!sD&!t32!uM&0!t-%Q1C!t/+t!t/$!uH&I!uH<!sZ'!tD;!sE&!uRE!uU&O1S1v!uZ>!u?&O1S1w!tD<w!u^AD!x,&0WZS1x!x,$0UPS1yQ1<g022]!#4c&>O1O2S1zO2S1{!t[$dQ1ff0g03Zbg014WS1|!vC+CO2S1}Q!sm&0a>!sg$S1~O2S20O3S21O3i211b!ut$1Q!tJ&3[JS22Q1}Q20O2!t5+Q1{f0O3!sR%g03\lS23Q1e!xs%ef1O1g027T!sT$ef2O1f1f0O3Q!|b%0S24Q16f3f!x%$6f3f1O2O3S25pB1000Q1dQ!sI%2f1!sI%2f0O2!sh$Q1ef3O1!sA$3!sV%S26Q25!sB&4O1!t$$!sB&g03]Jf2!tO%f0n20010!s#$12!s-%0i222b2!uD$2i232b1!s2$3i241n!s1$4Q!uV3Q26!x#$2!s+$!x3%4f0Q1<Q1{!w/'2;7S27!wy$6Q1<!vc$S28O2S29O2S2:Q1xQ24g03]nS2;!sc$zO2S2<!uu$dQ!sy%!sb%:O2S2=O3i251z!td$5!se%Q!s`%29O2!s]+Q2<!wh+!sM1!xb%>!sP/!sg'7Q1=f!tq$?!zW%!sc,g02>FS2@Q1zg028KS2A!#<&&!#5J$2B!s6$;!zU$2CO2S2D!u;/!t1-Q2>O2S2EO2S2F!tr3@Q2EQ2C!uA0D!uA,S2G!sP,1~!sP$S2H!sS/!sj$?!s@$!t'6!wT%~O2!sa&IQ2GQ1t!sE$IO2!sJ,2H!sJ&g03^TQ1~!s;$CO3O6Q2>g03_;S2JQ1~O1O6Q2FQ2JQ2E!s3%<Q2JQ1z!s3%8g03`eS2K!wD'O6Q2=Q!s6%29!s6$!xQ%1{O2!s>&1zO2O6O4i262H1pB2126!}2+Q22!#@a$!yg$O3eQ!}<$aT!}_'O6!#4J'mQ1jQ2BQ1oO3O2S2Lp,3RspO!st'2L!#4O%g0130Q1|g00_W!#5q%s!uU%3!t3%!#5K6D!#5?;D!#6XHvO1S2M!#6T?wO1S2N!t7;2N!#6P@E!t&$p,3Rgp!t02!v:$11Q13!{+&!vD&!t/+s!#DNH3Q19O!#Bl?!v];E!v]<E!v]H2MO1S2O!v]?2NO1S2P!v]<P!v]AF!v]+t!v]<8!vXG3!#AZ&2!s>=!#JdH!vl<F!vl<F!vlIOO1S2Q!vl@PO1S2R!vl<R!vlAG!#@P6M!#@P;G!uG<G!uGIQO1S2S!uG@RO1S2T!uG<T!uGAH!uG7N!uG<H!uG<H!uGISO1S2U!uG@TO1S2V!uG<V!uGAI!uG7O!uG<I!uG<I!uGIUO1S2W!uG@VO1S2X!uG<X!uGAJ!uG7P!uG<J!uG<J!uGIWO1S2Y!uG@XO1S2Z!uG<Z!uGAK!uG7Q!uG<K!uG<K!uGIYO1S2[!uG@ZO1S2\!uG<\!uGAL!uG7R!uG<L!uG<L!uGI[O1S2]!uG@\O1S2^!uG<^!uGAM!uG7S!uG<M!uG<M!uGI]O1S2_!uG@^O1S2`!uG<`!uGAN!uG7T!uG<!#@:;1N!uGI_O1S2a!uG@`O1S2b!uG<b!uGAO!uG7U!uG<O!uG<O!uGIaO1S2c!uG@bO1S2d!uG<d!uGAP!uG7V!uG<!#AE;1P!uGIcO1S2e!uG@dO1S2f!uG<f!uGAQ!uG7W!uG<Q!uG<Q!uGIeO1S2g!uG@fO1S2h!uG<h!uGAR!uG7X!uG<!#BA;1R!uGIgO1S2i!uG@hO1S2j!uG<j!uGAS!uG7Y!uG<S!uG<S!uGIiO1S2k!uG@jO1S2l!uG<l!uGAT!uG7Z!uG<!#Db;1T!uGIkO1S2m!uG@lO1S2n!uG<n!uGAU!uG7[!uG<U!uG<U!uGImO1S2o!uG@nO1S2p!uG<p!uGAV!uG7\!uG<!#G';1V!uGIoO1S2q!uG@pO1S2r!uG<r!uGAW!uG7]!uG<W!uG<W!uGIqO1S2s!uG@rO1S2t!uG<t!uGAX!uG7^!uG<!#IL;1X!uGIsO1S2u!uG@tO1S2v!uG<v!uGAY!uG7_!uG<Y!uG<Y!uGIuO1S2w!uG@vO1S2x!uG<x!uGAZ!uG7`!uG<!#Km;1Z!uGIwO1S2y!uG@xO1S2z!uG<z!uGA[!uG7a!uG<[!uG<[!uGIyO1S2{!uG@zO1S2|!uG<|!uGA\!uG7b!uG<!#N6;1\!uGI{O1S2}!uG@|O1S2~!uG<~!uGA]!uG7BQ1bO1S30!uO<]!uO<]!uOI}O1S3!#w<>Q2~O1S32!t7;32!uOA^!uO930O1S33!uO<!#Pg;1^!uOH31O1S34!uO?32O1S35!uO<5!uOA_!uO:3O1S36!uO<_!uO<_!uOI4O1S37!uO@5O1S38!uO<8!uOA`!uO:6O1S39!uO<!#S@;1`!uOI7O1S3:!uO@8O1S3;!uO<;!uOAa!uO:9O1!uL<a!uL<a!uL@!uI%:!$#v%g03c8!s;';O1S3<!s>&27oS3=Q27!s%~27g023:S3>!$%{$1!#o1$2!s0~!s0~!s0~!s0M:O1S3?O2S3@g02`7Q1@Q24Q1AQ3>Q3=g02`\Q3<Q24Q27f0!sd,i271x!y>$7S3AQ!s%~AQ!x^%O1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1g03c_S3a!~h&24!vd$B!vd$>Q3Ag03dDS3bQ3;Q3`Q!sO=Q3bQ38Q3_!sJC5Q3^!sJC2Q3]!sJB2~Q3\!sJC|Q3[!sJCzQ3Z!sJCxQ3Y!sJCvQ3X!sJCtQ3W!sJCrQ3V!sJCpQ3U!sJCnQ3T!sJClQ3S!sJCjQ3R!sJChQ3Q!sJCfQ3P!sJCdQ3O!sJCbQ3N!sJC`Q3M!sJC^Q3L!sJC\Q3K!sJCZQ3J!sJCXQ3I!sJCVQ3H!sJCTQ3G!sJCRQ3F!sJCPQ3E!sJCNQ3D!sJB1wQ3C!sJC!$>7$3B!sNAf1!#6+%Q!$1^$!#69%2O<!s$aQ1bQ3?!s{'?O2O<f0O4Q3@g03dhf2O1Q10Q1nQ3>f2O!$G{$eMQ!$5A%!$%2$i!$$c$S3cO2Q3=Q1nQ2BO2!s_'!s<-AQ2B!s7$S3dO2!$:;$!$;5&0!s^'S3eg01`cS3fg03f5!sZ%!$;0$!$:I$82HapB0128Q3eQ3f!t8'!sz/128g02=U!$>k&9O1S3g!td+1=!to,!s<,2@Q1=!s7$!tl1p-0Q24g00h@g01a?S3hO1g000NQ!s0%3fYS3i!vc$i!sP$1akQ24f1O2f1g025HS3jQ24O1O4f1Q!s2+g01bI!s2$g02>fS3kg01cKS3l!s;&1d6S3mg01dUS3nQ3ng01e5S3og01bgS3pQ!sQ&Q3mQ!sG$Q!sB$eUS3q!$:S$2:S3r!yi$nO2g01fcg01f!y~$18O2S3s!tV$gJS3tO7g02?JS3uQ3nO1Q3k!t-7Q!tE9Q!t@':TS3v!v'$!s+~!s+~24Q3sQ!vS&!#AP&S3wO3Q!s'~!s'bg026J!u'&!~$$4Q3tO7Q!x9&g03L<!w|7f3O6O8O8g01gj!sG,o!yB$hLf0f2Q1tg01;jS3xg01BcS3yO2Q1dQ!s6$i>f0f2O2Q3yO3dg01ij!vW$nf1O3O4i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!$EU$<i2=4__p!s4%=!}=%!}b%f0!#3]$!#K3T!s%Pf!#KV~!#KV~!#KV~!#KVP3?O2f3!#6M/B112<!s+$=f0!#SS9!s%~Bf7!$<L?!s$FS3!#cs;3!#cs4Q3>f7O1f4f5O4i2>7__arith!{Y$>i2?6__sat3!s6$?i2@!s6%4!s6$@i2A!s6%5!s6$Ai2B4cstr!s4$Bi2C3Hi0!s3$C!#U8$i2D1i!s1$Df0O1n0112401020111124!sA$4!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA/f0O!#:5$0!s+$DO4i2E2H!}?%Ei2F1H!s1$Fo").
Qed.

  Lemma know_okOOM : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E M knLF0.
  Proof.
    pose proof SPlo. pose proof SPhi.
    apply (know_okLF sp0 BL Hvsp sp0 tid R M cw Mstack Mimg Mtid Htid Mgot Mcanary Mnl); lia.
  Qed.

  Theorem ref_oom_tail : forall pc : Z, (pc = 0x14b3c \/ pc = 0x14b7c)%Z ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 pc) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_die msg_oom (m_fs model)).
  Proof.
    intros pc Hpc.
    eapply (oom_sym pc valsOOM R M Hpc valsOOM_len eq_refl regs_okOOM know_okOOM).
  Qed.
End OomTail.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

