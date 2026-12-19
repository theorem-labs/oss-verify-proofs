(* reloc-zl14c *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ModelAmb.
From Stdlib Require ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require PropExec CatExec CatSim SeqExec StoreOk SimInv ExitSim ShapeAlg Nodes Hoare Frame SpecConsts SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX SymDriveH4 LibKnowFrame. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9LibStdioCall. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Spec ShapeLaws LibWritev. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9ExitBase U9StdioDefs U9Exit U9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require LibTail. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9ReadBase U9World.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9PilotOOM.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require SymDriveKN.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require U9LfReadErr_defs U9LfReadErr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require Import U9LfBase.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9LfOom () := KReplay.lz_vm "#%%KI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option!v<45Logic2or!s@;eq!v,@Z02!tB<3nat00C!ta<lengthK!se@2!sEA1C89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only6SymRun7vals_evC9!t/s=SymExec2Sound4SX2S7regs_okC;!t;s4UnpW4MrP9;U9LfReadErr>S0!s0&_tail3ENVC:!tI}7U9LfOom6srOOM0!vq~!vq-know_ok!|q;?!s<23Run<run_segments!v/u5WorldQTgtO_!sk9_!sg$1M?loaded!tZ,!{LuRunCtx6rc_inp!t-|5rc_s!t,~rc_mb!zy~98U9LfBase5knLF0C56Stdlib6ZArith6BinInt1Z2leC!#9N?;bv_unsigned!v-u8ShapeAlg4TSet!~&~!~&+3srA!t6~!t6,knAI!vN}8realizes00K!#30M6config!#9vv8PropExec4mkst!t-~3fx0!zrA7Z_to_bv!tS~7seg_romC!#?c68eq_ind_rK!#CY@2I!#9Hs8!#9H&3SX26kentry00K!t6~!t6-1!t6~3SX25saddr!t5~!t5%4expr01!#Dl?!tR~!tR-2!tR@3!xE~!xE/5!t6~!t6/6!t6~!t6/7!t6~!t6/4!~]B!#7'vSymDrive6rz_run!#;0~@!#Hg,_defs4FUEL!t@~!t@55STOPS!u[~!u[6scr!#6N~3SX29sym_state01I!#3n~!#3n&0!#4|~!#4|'3K!#V5?5Instr5aluop!un~!un%6s!#;a~!#;a,!t6&!uF~!uF$8sidecond!uH~!uH%7scripts!#ZS=4bool!#Yu-!#Z71!s`>prod00I!|n~!|n1!t9~!t9$!vL+0K!ujA1C!y7~!y7$ym_execK!w|A!tV~!tV$5carry!t3~!t3$s_log!u`,5Lists7ListDef6Foral!uax!#Zo58sc_denot!uj~!#3p$_regs!uJ~!uJ,9mem!uK~!uK,4s_pc!#A]t4Spec5t_die!t'z7msg_oom!#`UJ5State4m_f!x0v4UnpW>U9LibStdioCall@stdio_call_sound!#Ec}8blobs_ev!#Yo~!#Yo&4resB!#]@}6t_exit!yNz9exit_code!#VX;transI!y;~!y;,9!y;%res00!zU~!zU-:!zU,!#:G;!#rr&1!vA87f_equal!z&~!z&+7resB_eq!#@x74Tru!#u14!sB/0I4!#em%9micromega:ZM!s1';!#f&$!u2$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Cd<uni!t\?4kind01K!tXL!sQ77EnvRing5PE!#Y9%!stB3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker!#6q%!sX@=!sX0C!xO<4find!#?C~SX26edenot!#Jy~SX23env!#Btv!#3o65sc_wb!t:~!t:3p!zjE4!zjI!{\F1!#rO;3sub!sC<6of_nat!#{/~!#{/+u_small!#5-?1!#4hE5!vTI5!vTE7!#7R73and0!#v@>t!w3=pow!yy~!yy-4sc_l!uXE3!ty=add!#T_8or!#O{~!#3e$a!#Jk$!u659SatDivModCZ_mod_nonneg!s,&!{/=modulo!yTF8!#?MC2!us~!us%_base!#Rq~SX25a_off!#F4t9!#I[&X>!#8r$_add_lit!#6Y~!#6Y0sp!|r~!|r2s!#O7P9TASK_SIZE!#{W~rdn!uxz:U9PilotOOM;!#R0%_img!y]~X8kimg_rdn!~l+!#Z\$4List9nth_errorI!wNP7FdE!#fn$!x-Rfd_lookup!s^Q5m_fds!{i~!{i2fdK!v-Y1!uNQ@m_channel_reader!seQ8m_halted!wLRm_vm_lazy!z7whapeLaws>!#U/$_has_nil!ywQ5even!$C|>3app!#YY}9junk_vals!tP23Nat3add!}i~X@!tK+_!$FZ$!}q7:!sA%_!u~x!tZ,=!$F>%_app_l!#Ux2Peano2l!#?P6;ZifyClasses;rew_iff_rev!sQB5mkrel!#?o24Znat5Nat2Z6inj_ltK!#]$|!$7r+3!#^6~t_em!#^6{1W!$79@6bv_a!#REv4UnpW6U9Exit:ref!~b%Z!#;$~8know_nth!#M~~!#M~'9!$,d$_ok!#w69x!#]:92ex!#uuv!w7$;U9StdioDefs;!#cy%mmon!#bE{:!xP%Base:file_clean!uT~!uT'>stdout_pending!uWw!#I^/2evK!#Q|;!$9lu!x=A!#PG~!#uK$r_getK!$]qC!$F/~4getr!t-u!$Z/&reg_val!#AiJ>Riscv!sE+8store_ok!#5$~<kwr_!t7+!z=76!$FQ$!u;Z@word_to_le_bytes!#B$~kread_rdn!$5'~!$5''7!$&nA2!ua~5!ua$I!#AZ8e!#^24!#@d3e!#:`~!#:`'4flat!z}~X;!#\m$_lit!#7E~3SX27ext!~+%!#4`>C!$Q7%_!$Y3~!#3g&=!ta&_zx_id!#^qE3C!#9<~!#9<$5atx_U!t7~!t70R!#Pf~<exit_leaf_eq!#^T~!#^T1r!t:~!t:2kn!t:~!t:-6sc_ret!#DR|ReadBase@!$nW%_by_index!#:s+!$8Z03!#I=w!t]38all!$7D$!$G$?3Sem5alu64!#@|}5v_add!$z%=N0!$_EA5bv_eq!$_iAbv_wrap!#T+'!#9y'divAZplus_mod_idemp_r!uf~=!tX&64_mod!u+A@!#7^&!$ih}!$ax'alu_add!#WFA7!#Wq%!#WmDapp!#>/=8inj_succ!sJ>9is!#qOB>pow_po!sND:pow!sJ&!#xo?3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.fx0.

(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Strings.String.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SimInv OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ExitSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SpecConsts OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibKnowFrame OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9ExitBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9Exit OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9MainEntry OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibTail OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9ReadBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9World OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.U9LfReadErr_defs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.U9LfReadErr.S0ReadErr_tail OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.U9LfReadErr.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LiaFast.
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
Definition ssA0 : sym_state := SS 0x14b60 srOOM0 [] knLF0 39.
Definition rA {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssA0.
Definition srA {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rA)).
Definition knA {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rA knLF0.
Definition ssA0' : sym_state := SS 0x14ba0 srOOM0 [] knLF0 39.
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
Definition ssB0 {RCa1 : RunCtx}  : sym_state := SS 0x1c5c4 srB0 [] knB0 71.
Definition rB {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssB0.
Definition srB {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rB)).
Definition knB {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rB knB0.

Lemma itinerary_oom {RCa1 : RunCtx}  :
  (s_pc (fst (fst rA)), snd (fst rA)) = (0x1c858%Z, [])
  /\ (fst (fst rA')) = (fst (fst rA)) /\ snd (fst rA') = []
  /\ (sc_ret resB, sc_f resB, sc_fd resB) = (0x1c5c4%Z, 0x23f10%Z, 2%Z)
  /\ (s_pc (fst (fst rB)), snd (fst rB)) = (0x1a388%Z, []).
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
    exists (Z_to_bv 64 (bv_unsigned sp0 - 128)), (Z_to_bv 64 0x74250), (bv_unsigned (ev E 5)),
           (Z_to_bv 64 0x94918), (Z_to_bv 64 0);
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
      | lit_u; change (475728 - 168)%Z with 0x741a8%Z;
        krd HK 0x741a8%Z 4%nat Htc; rewrite Htc; cbn [ev];
        rewrite ext_val_zx_id by (change (2 ^ (8 * Z.of_nat 4))%Z with 4294967296%Z; cbn [ev] in Ktid; lia);
        rewrite Z_to_bv_bv_unsigned; reflexivity
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | exists (Z_to_bv 64 0x23ee8); krd_solve HK                       (* [comment removed for export] *)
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
      (* [res] is now an application of a threaded definition; unfold its head constant *)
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
        apply U9PilotOOM.msg_oom_img
      | apply FD2
      | (* LibWritev's channel-reader premise (the section's Hrdr) *)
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
        OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveKN.run_block_gen_kn FUEL STOPS scr0 NX false;
        oom_exit_pre HL2 Q0 MFS
      ] end end end end
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section OomTail.
Context {RCa1 : RunCtx}.
  Variable sp0 : word.
  Variable BL : list (list byte).
  Variable model : Model.
  Hypothesis Hvsp : valid_sp sp0.
  Hypothesis Hh : m_halted model = None.
  Hypothesis Hlazy : m_vm_lazy model = [].
  Hypothesis Hfd2 : fd_lookup (m_fds model) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)).
  (* the launch's channel reader (LibWritev's premise), form (B). *)
  Hypothesis Hrdr : m_channel_reader model = true.

  Let SPlo : (0x7fff80000000 <= bv_unsigned sp0)%Z := proj1 Hvsp.
  Let SPhi : (bv_unsigned sp0 <= 0x800000000000)%Z := proj1 (proj2 Hvsp).
  Let SPal : (bv_unsigned sp0 mod 16 = 0)%Z := proj2 (proj2 Hvsp).

  (* [comment removed for export] *)
  Lemma oom_sym : forall (pc : Z) vals R M,
    (pc = 0x14b60 \/ pc = 0x14ba0)%Z ->
    length vals = 39%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srOOM0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knLF0 ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 pc) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_die msg_oom (m_fs model)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9LfOom ()) [] "#,Xnp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g000NS11g000nS12g001QS13g001oS14Q!s%1g002TS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;O1S1<g0039Q!st$3eS1=!sk$!sc&>O1S1?Q1;O2S1@Q1;g004JS1AQ12Q13Q!t#%BO1S1CO1pB1!u#$Dg004lS1Eg005FS1FQ10f3g005`S1G!t|2Q1=Q!tC&!s//!sA%!tN$HO1S1I!t_%J!s,%KO1!s$3S1LO3Q!t:&Q!t59!s+%!sc$S1M!sf3NO3O2Q1Fg006>S1Og006]S1PQ1;f3O2g007=S1QQ!s%~!s%9g007\S1R!tu%S!s,%TO1S1UO1S1V!s7%W!u>'X!s,%YO1S1ZO1S1[!uZ,\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1oO1S1p!wN&;g008;S1qf4Q1RO2p,3sp0O3g009\S1rg00;IS1sp,2BLf5!w$$=DS1tf4!sK$>oS1ug00@\g00AUg00Cap,4RCa1O1g00EA!s4/F`!s4+O4S1vQ!t#'6O2f4g00H?S1wO4p,4SPlog00IjS1x!y@7!s%q=!s%O!}-&yO1S1zO1S1{!x$'|O!{W4}!s93!s$SS1~g00JFS20Q1:!wf&2S21O2!vE$hiQ1xQ21!vC~!vC&!s%A9O1S22O1S23!u9424!s955!s736O1S27!sO3!s$3S28!zC$K0S29Q1@Q1DQ1r!y_+<!sC$LPS2:!z%+f1O3S2;Q1uQ!z1-=O2f1g00N8S2<!zU/2=g00O`S2>Q1vg00QFS2?g00R;S2@g00S[S2Af3g00U:S2BQ1:!wA1!#5x44!s51yO1S2CO1S2D!uN/E!ua5FO2f2g00U`Q1vO1S2GO5p,5modelO2S2Hf4O3!#7x$!s+%i202M'pB1120i212R!s2%1S2IQ1E!#6x%<Q!#7,,<Q1NO3Q!uc$Q2?Q2@Q2Af;Q!uO$!vC$:Q!tE1f2O3f8!se&=!sr$g00WCS2JQ10Q1LQ10!sv3=!sv&!zx$Kf<!sy34O3i222pcpB0122S2Lg00WaS2Mg00XAS2Ng00YiS2Og00[QS2Pg00]8S2Qg00^^S2RO1!wL7=!s54!s%+7O1S2SO1S2T!w5'UO1S2VO1S2WO1S2XO1S2YO1S2Z!w]-2S2[Q1WQ2Q!xe:!x\2!s/2=Q1!{O$\O1S2]!tF%^O1S2_!tT'`!xn,aO!x}0bO1S2cO3S2dQ2MQ2NQ2OQ2PQ2QQ!uw54Q!u,/S2eO2S2f!u0$!si$g!siG14Q!ux%hO!ux0i!ux&2RO!|k$j!ssE!v>'2!#;A$2k!tk/!{4$m!s{2n!s{H!s/'2W!sq%oO1S2p!t'/qO2S2r!up,s!t{M!t%&!y&$t!sx,u!s1,vO2S2wQ1T!y#'=!s%~!s%W!#9w/S2x!s5/!s=,y!s=7!s$SS2zO3S2{!v~/g00_<S2|Q1RO1g00`bS2}!w0-{!se+2S2~!wk$|Q1dO1S30O3!wp1!sk%Q!sf04Q1zO1S3!tU,2S32!sn'cO1S33!snG=Q2C!u>+34!sn%5!~G74Q!zz036O1S37!t2F2DO1S38O1S39!tx':!t0-=Q!~t$3;O1S3<O1S3=!u0I1!#3a'!#@%$3>O1S3?O!v20@Q1WQ!sxI4Q!sc'S3AO1S3B!si%C!t{-!t8&D!tpJ4Q!tc%E!tc1F!w#4=!uP4!uS'38!sb-!s$0S3GO1S3H!vLM!tZ$!#Ku$3J!t],K!vB$!z6J!sf%!sc,L!sc$!z'J1H!u3,M!sf%N!zs'bO1S3O!snGIO1S3P!tQ,Q!si'aO1S3R!siF3;!u9/S!sf'[O1S3T!{:G]!u<'U!si%V!si'ZO1S3W!siGSO1S3!#8d$3Y!sl%Z!}/9!s%&M!sR%[!wF-1S3\!t:'g00a@!t9+1GQ1!}&$]O2S3^!sI+bhS3_!sL,~Q28O3S3`!sG+dPS3a!u'3=!t^7!s%%!#Cu4!s%$!yv+!s$>S3!xb$cO2Q1GQ!s3%dO2S3e!v\&!tx&S!tx%!#I`h=Q!#HR2!s$F3S3f!tb'a!#<,;!s%=!#BK$S3g!t-:2!soB!#GL4!s]%S3h!x#+f8S3iQ1GQ24O1S3j!sy4!#6,'!s//=Q!zB%O!tn$kO1S3lO1S3m!s7%n!t<,S3oO2S3p!{@1!u~&3oO2Q!#DM;=!tN-!s/'2_O1S3q!t+,r!s/'s!tB/t!wD%u!wD'i!t-3!tq1vQ2lO2!sS<!#CW-Q2e!sP<4Q!#B&-Q2q!sP>1=Q2o!sS,O1Q2v!sU9=Q!#Ay+!x_@!#90$UO1S3wO!uN$!#@N/S3y!s,%z!t63=Q!sA%!s3&!su/!s/%!so3!#?n$!sl4!s_5!te,B!sh/!s$,!uG=!xo+4Q3!zY$!#V-'S3!#U~2!vV:!sm+3}O1S3~!tGI!sd'!t?'S40O1S4!s2&2!tE6!#GB@4Q!tH1S43O2S44Q1TQ2|Q1UO1S45!#8J'!z=5!tB/!u,7=Q!tk'6!tk6!sv66!svA!sK%!uk$7O1S4!#?10!{9@!sR1S49!t~:7!sE%:O!t~H!sM-!v|4!#31-!w6+!~~&S4;!t]/!t7B4!sm0!sa%S4<!sq'=!tQ+3t!xh:!s?$!#=h%TO1!xA<!t>-!#4n$S4>O1S4!#E[,!uz4?!u86!z65!#7M04>!s[-1S4@O2S4AQ1Q!#=9%!#PL&!w@<!w#2!#St+!s~1B!|[C!sy-2^!sj7!s$+!wc+_Q45!s}$5!uQ%2xO1S4CO3S4Dg00g`S4EQ2NO1O3!s$=S4F!sE?!s$,S4G!sC?HQ11!t;$g00h@S4I!#^'$ibS4Jg00kTS4Kg00mGS4LQ1LQ1tQ1wQ1pg00o9S4MQ2FQ2Mg010dS4N!y6$VO1Q2MQ4NQ3H!s/%g012JS4Og0140S4!#B%,Q!#Gt3!#=o,S4QO1O3S4R!sv&!#D8;!wR418!wP>1S4S!sx,49O1S4T!s7'|Q1X!u7+2QQ2F!s4,|Q1Y!uS,D!s/'=!s/'7!tv@!~$/=Q19!tj;UO1S4V!t'32c!tT-]!tb0^!s40_!s40`!t~,!tu433!s/'0!sX-eO1S4W!s7-fO1S4X!s7-gO1S4Y!s7-hO1S4Z!s7-iO1S4[!s7-jO1S4\!s7-k!tt0l!s40m!s40nO1Q4EQ4!{wB!s$G!zh%4\S4]g016DS4^Q!#`T%c!#32$4]Q4^Q!#^^+!s:-!#^&0!s?-m!s?;r!sl6!#[i$z!s:0~!#P}-!s:%!#Wa$!#PT&!s:&5!s:$7!s:0:Q!#T},!s:&@!s:6C!s:$D!s:0F!s:$H!s:0K!tZ6L!tZ6N!s:$O!s:0Q!s:$R!s:0S!s:$T!s:0V!s:$W!s:0Z!s:$\O3!xZ$]!xZMQ!#6T%!#O8%Q!#Nx&Q!#MK+!#Kp'!#J:%Q!#I&'!#Gm-3vQ3zO2Q!#6W4Q1pO5S4_Q4Eg017lS4`O1g019V!s8%;?S4a!zd,!s-$a!#4h$bf0!s5$`!s=,!#n8'>O2S4cf<Q2Gf=!#i{&f4g01;_S4dg01<9S4eQ4eg01<YS4fQ11!sq$O2S4gg01>DS4hO2S4ig01?mS4jQ4gQ4hQ4jQ!sT,Q!u0$!s_%4Q4bO4S4kO2S4lQ1FQ!sb$@MS4mQ1vQ4Jg01B5S4nQ4KQ4LQ4M!#8D%!w]&!#8L$O5!sx+7Q4kO3dQ4dQ!tz$!#9F&!tz/o!s3$a!s3%p!tl$!s9+Q4j!sY3!vR,O4!vk+4S4qO2S4r!u'$pg01BUS4sg01D:S4tQ4_O1S4uQ1w!wF,Q4qO3dS4vf8f7g01E_S4wQ4`g01F@S4xQ1vf<Q4cO3O2S4yQ4yp,2Hhp,5Hlazy!#s]4@O2g01GnS4z!t?$f1O3!#sV1AO2f1f3O4Q1FQ1Df2g01ITS4{!sH+BO2f@Q4uO3O3f8f4f3f2f1O4!#p;24!#p;$g01KCS4|!t?$O2f3!#pC29O3ei233EQMpB0123i242HK!s2$4i252HR!s2$5i262M0!s2$6i272R!s2%7S4}OMi282KNpB2128f>f0O6i291H!sH$9f0O1!#rH+NO3Q!#rC%NQ2LQ!#?'+Q4I!y\%!yT&1N!#>o'!zD-Q!{}8!{q6Q!za'Q!z\'Q!zW0N!zWH!xl$Q!xM64}OM!ug/!ub,n20010!s#$211000!s'$i2:2HT!sL$:i2;1!s1%;Q29Q2I!x+3:!#uA%<O2f9!wy31!#wU,12;f0g01Lgg01NDS4~g01OcS50!sW+1O2S51!zM&2;Q2=g01PV!#zL%f>g01RMS52!yv$O1Q!#{;,Q!#zs,f3f2!sz'g01T1S53!sO,4EQ1CO1S54Q!tQ$UZS55g01W<!#@[&!#fj$56O1S57Q!tn38f1!u>$X]Q1Ag01Y;S59O1g01ZmS5!t`'Q!$0r$>O2S5;!tw;O4Q!sW-p!sM=g01\^S5<Q59Q!uB-!}\$]@Q1OQ1AQ59O1Q1O!sy,f0!sx=i2<1n!xF$<Q5;Q1pf:O6g01]]!sK,6g01_IS5=g01_eS5>Q10!#8X$`AS5?!#4w$5?!ur$`mQ10f!v?$@g01aKS5AQ10!sB$aiS5Bg01bMS5C!s;'c8S5Dg01cWS5EQ5Eg01d7S5Fg01dWS5GQ10g01eB!}5$5O2S5Hg01eeS5IQ5H!v1$fLS5JO7g01flQ!t$&Q5FO2S5Kg01gNf0f2Q4dQ4aQ4nO2!|r$ag01h@f0f2O2Q4nO3dg01hlQ10Q2Rf1O3O4S5Li2=4__ff!|E$=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!vo$@!u%$xf0f0O2!{_$@f0Q20Q1!|:&Q2bO2S5MO2S5NO1S5Oi2A7__arith!sw$Ai2B7liafas!t0%BQ1x!si%g01iKS5Pg01k1S5QQ1qf>O1Q!{|+O2S5RQ2cO2O2S5SQ5SO2e!se+Q5PQ5Rg01lV!y`01!sU%T!sL2nB!sL7UO2eQ5=Q!y$'Q!x{/Q5@Q!xj&Q5B!w^,DQ!xV$Q5FQ!xL'onS5VQ10Q5HQ5HO3g020QS5Wg0218S5X!w[%O2S5YO4Q5JO7Q5KQ5L!w\%!wP%!wG%!w?-F!t&$21[S5Z!wJ%Q2RO3!wO%Q5O!w#%!vt'F!tM$ZQ!vG&!sQ$e!s=-UQ5TO2g0228S5[!~4$CQ54O2S5\O1S5]O3e!#8s%3<!tN+f0Q3<O3i2C1z!ti$CQ4d!sJ%O2!xy03<!vq%^g022XS5_Q3<!vy&!vv2g024ES5`!vm&!|l'24cS5a!w,9!wD>Q5YQ5IQ!w&%3<O2S5b!w&+!s^@bg025GS5cg025nS5!uN$!sn%56O2S5eQ1:O3S5f!sv&!w|=g026QS5g!z\$R!tU$g026lS5hQ3<g027HS5iQ56Q1G!#PW$2S5j!vO%kf0!x805keO2S5lO6!x+&!{/-Q3=!s[%m!w]$e!sH5g027e!{Q7nQ!xd+4~O2S5oO1S5pO3e!wl9Q!wg2!{iB29PS5q!wV'bO3!w[$!vq%eQ13Q31O1O3!{dBQ1xg02:3S5r!vf'Q!vV+!sh$2S5sO2!vQ21xQ5rQ5]Q5pO2Q5sO2eg02:PS5t!sB$SQ5Z!ve04!}B$uO2S5v!t%$9O1S5wO2S5xO2!sZ$v!|U&JQ1;g02:jS5yQ5R!#s^-4QO2S5zO2S5{Q1;!#4I0QQ1qf?!#4~2|!#4~%!t_+f0O2S5}Q!tK%~O2i2D1b!|y$D!tK%!$>8$!t-&5N!uA,!}-%5rQ5}!tY$!s~%wO2S60O2!si-0Q5rQ2!t~&61!~;$!sq&f0!sX&2!sX&C!sX&2b!sM%f0Q5ZQ61!sM&3!sM'g02<PQ21Q3]!vO%2RQ21!s1+!s<,g02=A!sO'O2!$:S-Q5=i2E6__sat3!x9$ES64!#73Cg02=aS65!#31U!~;$1~O2Q!#<k%!zL$S66g02>ES67Q5E!{QB!sk&2bO2S68!sn$!#8H$!{c%H!sF&!wW$3S69!#3X&w!s6%:!#3R&8!#8PExQ1~!y7$6!ys%bQ5ZQ5rf!x9%!wY&<!vs-!#=8%1!$Gn%O2S6!t&%Ai2F;!#<v%_de!#>;$F!xr$_!s~$!~aI!#7E[68!#7:G68Q5cQ!#6oEQ!#6j'2bO2Q5h!u;$!#6P$6>!~}26>eO2S6?O6!|H06!#5p$6@Q5_Q61Q!z9FQ!z4XH!#:?+28O2S6A!z7+BQ!z2'!t$:66!sH+!wD^9!wDI9!wD2O8!zeIf!uO'C!zr&1O2S6D!wk,5rf2!#4,%E!wu%6E!wu&!~o/!{$3hi!{/'3S6F!xB-FO2S6GO6Q1qf>Q1RO2S6Hf9O6!#8=2!#5z'!#;i0>gS6IQ5z!#;c$g02@MS6J!s7+!|j+K!#EH%!#98/{!sE+LO2eQ5ug02B2S6MQ5R!#8j-3S6NO6O3Q1E!sj$U!#9|1g02C]!#=A56O!t,&P!#6B$6OQ5TO2!t:$!#:n$!uE0Q4VO2S6!v{$RQ5mO2S6SQ!#:f,6R!#:f&Q!#:F'!si0|!si$!#CV'!s9%!#?P$O2Q5~!#9C/!#:-1r!w/04UO2S6TO2S6UQ5^O2S6VQ!#:+3!#9y'6VQ!#9o34U!sC&5rf0!sj&WQ!#9o+!#Ez0!tP$4U!#5{$X!sM/!~+^!}&/!|k@!#8A$!#8>$!up$!#A1$S6Z!}+$!#8:N6!vm'4U!#FD$6[Q!#8%2Q!#7s&!#7d&^Q5lO6Q6UQ5_Q4U!#7l~!#7l$Y!#3NHY!#7lS4U!~u%4U!#7l'\!#7l2\eO2S6]O6Q6@Q!~\$!~R,6SQ!}c+6SQ!}P'Q!}81!~e3EI!}53S6!z/$_Q5nO2S6`Q!};-6_!};%!zf26W!u%$!z\96X!sC/!#H7dQ!yq%!vz+!#Go=Q6[!tJ$!#J}2!yK,!vj$!vO%5j!v['`!s2&!#D52g02G4S6a!uCp8!yl$A!uCF2bQ28!#Io62bQ6a!x\$NQ6?!#8P'!s:%!#6u$!s2%!w}5!uC-!w}5!u`rZ!u`L6[!u`:6[!u`'!x18!uh+6`!s2&4dQ1AQ11!#a]$6bO1S6cQ5<Q6b!#UP$6d!#\:$6cg02GlS6eQ1vf2!#;|&TO2Q5\O4Q6d!#Us%6cQ!sJ$Q1;Q67!s~$pB0000Q6TQ1!sQ$c!sw%f0!t7&4~O2S6fO3i2G1o!vp$Gg02IK!#`^+!tE'!sj&g02K9Q1vQ5Rf2!#`{-Q1bQ3jQ3o!x4$\f0!uX&!$%D$2L^S6gQ2N!sY2O3O2!x1g!#V`%j!#J[$6Y!x9F3j!#8f%h!#4z2he!~kn!tg%oO2!ytI3o!#SG94UQ5[Q1\O1O2!sL$eO=!#W+$!xf'f2Q6QQ5oO4Q6f!#V~%!sB/^!sB-p,4Hfd!yv$1Ag02M<S6i!wo$N4S6jg02NlS6k!#hb+!#pL&2O`!#7=4lO2!yg$ig02QLS6mQ6lO1O2!t7&rdr!#dC&2RD!sz-4nO3S6nep,2Hh!tZ%Q1;!tU$SC!sN-67!s=$O3S6oe!#sV+FQ11Q4eQ1;!$vf$6p!sa$T:!t1/EQ6p!sa%qeg02U2Q!#k43Q55!s;3Q4Eg02V]O1!vg$!#th&5QQ1qg02WSS6rQ1;f@g02X0S6sf!#Y8$!#VP06tQ2!$&X'pO1S6u!s7&!$1B&Q!$0\'!$/k'!$/c/!$u#1!$_$-6vO1S6w!sS0!s:%xO1S6y!s?1!s:$zO1S6{!tQ'!$0@4=!tH96z!tC,|O1S6}!t&1!s:$~O1S70!s?1!s:$1O1S72!s?0!s:%3O1S74!s?1!s:$5O1S76!s?1!s:$7O1S78!s?1!s:$9O1S7:!uF4!$0i<!$0a'!$0Y'!$0Q'!$0I'!$0A'!$09/Q!s%B7!$3P:7;!$0W/QQ7;O1S7<!s<3<O1S7=!s<3=O1S7>!$13DS7?!sA;!s$3S7@!#|`,!{A$Q!{<%AQ6sf2!{767Af!tf$2NQ!$hy+!$im'!$fA'!$hG'!$gS'{Q!$;?0S7BO4!t<&BQ6sf3O!tY$<Q2JQ1Og02YUS7C!#u6%CO2S7D!s3%Q6sf!$a?$7EO2Q1O!~f$Of0Q7CQ1pQ1iO2S7FO3pB012!sv&Q1i!sP+Q!s}+DO2S7Gf0O2Q!sW5p!sW/f0!s~$!sM/4d!sA$FO2Q7Df?O6Q7Eg02Yl!tl$6!t{'!uX$C!u''3O2g02[Y!s;2!#gs$O!te&!t^'!#O}%1qfDQ1RO2!s3$F!sH$!$~O&!#Nx$f?!x%,DQ6sf5!vk%R!t<$\8!s;+Q1R!uU/g02]bS7HQ1Rf!#Om&!#m,%g02^:S7IQ!sD$Q1p!#Zf%R!$D+%!$]8$S7JO2S7Kg02^eS7L!t$$0Q7HQ5[Q5hg02_J!tB$R!#nW%2!u=$pQ7J!s7&7JO2O<!#>:a!#L@$X!sv+!#<WA7K!#<O&O4!#<Q%7Gf@O6O4!wP&!w;$1Q!%&Y-Q7BQ!$&u93GQ7@!sF$QQ7>O1S7MQ4M!$Fa34!$?W0=Q3AO1S7N!#338O!~]&!#9$'!$Wa4!$_Q0!#4Z&OQ!$CX322O1S7PO1O3S7Q!sO'!#9f3!#9B'!#92'!#8z+!#6,&3!#:;'QQ56O1S7!#:^&!#8c'!#8S'!#8C'!#83'!#7{'!#7k'!#7[+!sn'3OQ!#4qNSQ!$-0&7BQ7MO5S7TQ!$/@?!#lk$!#503Uf6Q2Gf7!#>B&Q58Q4dQ4iQ!$7n9!t6,!$7n&7V!#~<%!$009!y?%!t~2!sk+7Q7VO3dQ!$6R&Q4sQ4tQ7TO1S7WQ7BQ!$6H1f5f4Q4wQ4`Q!$6;$6Q7UO3O2S7XQ7X!$6;9!uu%5!uu1Q4z!t7$!#8^2f6!sN1!$6J0Q4{!sM&7!sM2:Q7WO3O3g02_l!$6E6Q7O!$6;5g02aRg02c4!$NP'54O2Q55g02dM!#aj,6O2S7Y!s4&1GQ1|!#EF$!#C`1O2Q58g02e2!$-'&4f3!xP+7YQ54g02f[!ug,8!y-3Zf3f5Q1oQ4Df1!#LB,Q6gQ2N!sA$O3O2O8g02h@Q1vQ7Zf3Q4DO4g02ioS7[!#Ew$g02jIS7\!s4%Q7\Q10Q10Q!s80!s/$5gg02jcS7!$/L&f:f9f4f3Q7Yf2f1f0O9Q5gQ6o!s+$qQ1EQ5gQ1F!#PJ$Q54O3S7^!t$5g02lTS7_!s}';!$O#A3wO1S7!$T;5S7a!tU$5i2H3rp!$,h$HO2i2I3w!s5&I!wE$!u]0!uf:!ux:nAS7b!ty'?f5!$=2&f0Q54!ux%!#JQ$6iO1Q6jQ!#Kv4!y]'O2S7c!#Kk&Q6mQ7c!yF&6nO2S7dO2i2J3ca!$3s$J!#;S%!uH$K5bufs!$&?$KO2i2L4bufp!s6$LO2i2M2w!s4%MO2i2N2w!#xp$N!#ey$O2O2i2O3rp!sz%OO2i2P3w!s5&PO2i2Q3tid!s5$QO2i2R2t!sw%RO2i2S2s!s4%S!{c'Z!%8g%!#7~$eO2S7fO2S7gQ!z&'!ytAQ!yo,9f8Q7g!ypC!yb7Q!y],:Q!x}'!vT'!xofQ!xj,>!xj57d!t3&!wq-!wh'!w`'!wZ'!wT3!wM'!wF'!w?'!w9%!#jK&9O2S7h!vp$!vgG8f7Q7gQ7h!vh`9!vh~Ca1f=!vh~!vh+!#fF$g0305S7i!#6V%9!#6V2jQ1UO2O2S7k!zu1!vz57f6!vz+!#gK%!s~+;!s~3l!s~$S7mO2S7n!wO[8!wO~Ca1f<!wO~PQ5M!vq,!vh06f5!vh<:!vh3o!wh+pQ5M!vfY7!vf~Ca1f;!vfw!$A6&RO2S7qg031WS7r!ve-5f4!ve,7k!w6$q!v=W6!v=:S7sO2S7tO2S7u!vFg:!vFiS7vO2S7wO2S7xO2g0322!v3@!#zy&PQ7jg033cS7yQ7Sg035IS7zQ1?Q56Q5=O3S7{!y'$1!#RC'Q7g!#R@&S7|!sp'yQ7j!$7N-7PO2S7}O2S7~Q!sM'!#{M,FQ1;!$6L/7P!z;%!t'+Q4d!vW$gO2Q1qf9Q1RO2f7!#Or'!$$547jQ6IQ7}!#E9%6J!s2,7g!$=P&;Q7~!s5&!sY%7QO2Q6M!u6$!u3,3O6g035lS80f5Q7{!vt$7LS81!sZ$S!s;$f3O5O6!vk/Q!vf$Q!va%1G!%EV$82!vi%83!vi4h!ud3h!#Kr$!sv+4TO2!sM$eQ!tX$83O2Q!tS-83!tSFHO1!tP&4!tP4Y!tP3Y!tP27RO2!sM$!tP'4!tP24!tP-0Q7f!{s$xQ1GQ27O1S85!$;:$1G!%$'$86O2S87!z|&!$#[~!$#[+XQ10Q85O2S8!$95-!$J]'!#WK$eO2O3S8!$95&!tw%:O3S8;!$#|S!ul$Q5Zf1!s~$S8<!sv$O!$$'?!#8I%gO2S8=Q5_Q7f!v=`!$5@~!$5@+8!$5@H8!$5@X6CQ!$5+/Zf2!vp&>!#^;$8>!$5+;Q!$4o38?!zg26C!zEfB!zEI89!#zo/!utJ1xQ8<Q28O!$?Y9hiO2!y\08=Q!u]4!#rF%38mS8@Q1vf5!#6>%87O2!#j\D!s%~!s%~Q1QQ7M!#S,4!s$~!s$HS8AO4Q4n!#6x%Cg039mQ1vQ7jf4f6Q1[!#:$'3cQ3d!$~=%3Y!sc%BQ8A!$]1$!#XB06Q1[!#}OqcO2S8C!#{w+8BO2S8D!#}]Fc!sS$!$/o2!thfq!tW$DQ8:!$RO%!s7%C!u&'dO2!$RRFQ5rQ8BQ86O2Q5r!w/%O2S8E!#~#98BQ5[Q8AO1O2Q8EO2eO>!|e%Q!|`%4!#A;48BO2O2Q!x]+g03;VS8!#iA&:!#mV-!sn+6!#AM/!si3!#=B$!#n%&f8!#AE$!sc+5!#AM,!tN%S8G!sf/!#5>G!$<pFHQ8DO3Q5WQ!#;d'!$F5E!$^Y$rf!ya%!#;i%!#<i$!#;f$3!#55,O1!#5-/!sc%8GQ5ZQ7f!#=5%HO3Q8!s?'!#5?&!v'&8Q2K!vX2Cf1Q8H!$o-$2129i2T3H!$dU%T!s+%!#6>149Q!#@^'3MO1S8I!#qL'C!|ym8I!$/J$!$@h%9O2S8J!{+F8I!sS$!zq2!#?/%hO2S8KQ5_Q49!$@7~!#>E$J!#>EHJ!$@7T9!$@7%9!$@7&8L!ug28LeO2S8M!w}4f!#C~$!wum8J!uc$8!wbF49!tJ$!ty3KQ!tv$!$RY^!wkW!yo$!#eO+8NQ!$Z--!scB!$SU,4C!#wr'S8OO7!#Dpcc!tTOc!u?,26O1S8P!t\+!#B0H!yl%!u~&f0O2!y;%4CO2S8QO2Q5g!#|A$f1!z4$f1Q!t2$!#B\3!|q$1qf;!#]p$8RO2S8Sf2!#Bl1!su'Q7k!{+%7k!sw&e!zi1!$7|,!#7l'Zf!~x%O2Q1TO4!$=u$g03<2S8TQ1T!#ql&p!#Xv$!#?7,=:S8U!#?:,!%Cl&43Q1Tg03>_g03@ES8VQ1RQ1TQ45O4S8W!#??'4NO1Q5<Q4NQ8WO2S8X!#O~%!sA%g03@eS8Y!#:P%!t+/O5Q8XO3d!||&7Ig03BFS8ZQ1!%Dh%1T!w=$!#sT'8!~2$[Q!$$9'8ZQ5[Q1xg03B`S8\!s`,!sX&!$$5$!{4-]Q1TQ8!u3%0!sw&^!$$Qb!|2&X!sy,_!~UC8[!$$T2S8`!v$+Q8ZQ1TQ1W!uv%8!%Yx$7O1S8aO2S8b!uy5Q8\!uQ&8^Q1WQ8a!uZ'!sX$c!uZd_!uZ-!sy$d!uZDb!uZ5e!#9V~Y!#Cn+5Y!#45&3!#T\$!$NT+!t$V8f!#:'/!#;D^!y0'S8g!#F?GfQ8_!#F?%!#Rq,!#;VG!$q_$43O2S8h!#4`'8hQ5j!s4%!sM%!zp%i!#F>&h!s7$!#<0%O2!#Hj4!t,/!#_9044!#_9+!s2%S8j!tG,j!tG25[Q1TO1S8kO2S8l!tO'jQ8k!tO0eg03CBS8mQ7jQ44Q8kO3eO=!#5a/!#G|&44!#5Z/Q!#5U$!tp%8W!#5U&Q!#H&$5yQ7o!sY&;!su06f0!sl$S8n!so4l!so-!#H5&!#s}&!w2$og03DlS8p!t+$3O2!$Hw15Q8o!tr9o!tr/!$O:$!sI-g03FTS8qQ!#73'7mO4O!x,$r!$OD4!#8H-!#mC1<O!$+n0!#m@$!uK0G!#a`%8R!v:,!s~-f0!tF%s!t;<1qf<!#;9%t!t&2D!t&AQ!sW%Q8s!#bR-!sJ3R!sy%!#WF&SO2g03H;!s3$R!w:$!vH/8RO4g03Hm!s3%!#B4$p-0Q!#B7mg03JT!s?7f3O6Q!#A:0!#@ND!#Di'!#@<Bi2U4__!$'=%U!uJ&5gf1Q!#@6$hf1!#FZ%!#@#+!s+$Uf0!#<L-!w}+=!#s@&8uO2Q8u!&4?$!#^^,3!{7+8r!xn67n!x\'e!|]'!{X'!%@Y$V3Htc!sr$V!s+%!#Fk'!#?r7!$-d1!%kI/8v!tF$!sP%!#?{6!%Or&2S8wO2S8x!#@',Q!#?~2!st$O5Q8wO3dQ8`Q!#:N~!#:N88v!#:N$y!#:N_y!#:NG!#9yIy!#9yb8vO2S8z!#8X+z!#8X'!#9n+z!#9n\!%b|,!t9%{!#9~+!s2%S8|!tL,|!tL,!#9k'|!#9k3Q!#9f$8{!#9f?8{!#9f<!z9-}!|^%~!#9q1!sd%!#5Y&!#9b7!sk,90!#6A-S91!#9m'!uk$92Q!#9h$!yX$!#9h29!tt:o!t//3!tt$94!#9s6Q7q!sD%5!#9`-95!#8}&S96!#7L%95O2S97!~Y+!tI&!~Y%W3Hrd!x@$W!s+%!~Q93vQ!&#S>!%kE$kO1S9!%b:3S99O1S9:!~k79:O2S9;!#Kh/!~c4!tJ$O5Q9;!#Kc-Q!#K^-W!#K^1aO2S9<!#Hc9!#KY18]!#Hm%!#HbeNQ5IQ!#HWD9<!#HW39=!uP1W!#K3+a!uF&>!uF:!u3&!u<md!u<J>!u<5?!#7E~!#7E63!#7E$9@!#7E^9@!#Jmk!vT'S9A!#7rF9@Q8d!#7r_3vO2S9B!#6L'9B!#Jm2!yS$C!#6W%9B!s7$!#7}b!tD%D!#7}+!s2%S9E!tW,E!#J}5WO1S9FO2S9G!t_'EQ9F!#8879DQ9F!#88<9DO2Q1W!#6B/W!t{&9:!ss&!#8,0!sY%!#Jx5WO4S9H!so4l!so-!#Jx1!uw%I!#81%3!#817I!tm9o!tm/!#7~2W!t-&99!sI%S9J!#8-/J!#J,'!#8'%JO2!#8$+!t@%!#jE'!#7y?!#7p5=Q!&1@$!#7c-KQ!&0w@!#8?6LO1S9M!#8?7MO2S9N!#8?@!tB$O5Q9NO3dQ9=Q!#3]~!#3]89K!#3]$O!#3]_O!#3]G!#30IO!#30b9KO2S9P!}W,P!}W+!~},P!~}h!t9%Q!~}-!s2$S9R!tL,R!tL,!~j+R!~j<Q!~jAQ!~j>M!~j9Q!~j/!~[9M!~[:!uU%S!~[&!yB$!~[4S!~[<M!~[ELO2S9T!~^%U!~^0U!~^3U!~^/S!~^N9L!~8:!~>+!s;+!&B<9S9VO1S9!#hJ79WO2S9X!~GBL!~G&X!~G~!~GBL!~G%Y!~G`Y!~GoY!~Gd!yU$Z!|y,Z!~G6Z!~Gi!t9$[!~G-!s2$S9\!tL,\!~G6\!~G<[!~GA[!~G>!#b,8!sY%!~GA!#av49T!~<'L!~<7T!~<<W!~<EV!sI%S9]!~90]!~93]!~9/T!#=qS!&BM$S9^!#La'!sF&f2Q!#Ym@!sY,!#Yr'!#N57!sJ&!#N:/!#r:+9_!#N?L!s94!#NIiNO!#L3B_!#L34`Q!#NL'!#46~!#460^!#46$a!#46_a!#L6k!vW'S9b!#4cGaQ8N!#4c`^O2S9c!#3=+c!#J]1!yo-d!#3M&c!s<,!#4xc!tN$e!#4x,!s2$S9f!ta,f!#L@5!{j&1S9gO2S9h!ti'fQ9g!#588eQ9g!#58=eO2!s|+!#3h-!|1&!#]Q%9i!#5=2e!#LJ9!sq=!#]W2j!#@o+!v'$k!#5Y&^!#5Y6k!t%@!#]Q%l!#5^5!sI&!#]V&mQ!#p832MQ1C!tY$BQ2RO2Q54O3O2S9n!#]t+o!#5|&nO2S9p!#6#+!tf-!#Lw[!s%$3l!#@u&q!#A&-r!#Am3=!#Am5!%#/99sO1S9t!#Ah7tO2S9u!#AhAr!#Ah%u!#Ah~!#Ah@r!#4X$v!#4X_v!#Ahnv!#AhcrO2S9w!~H,w!#Ah5w!#Ahh!t9$x!#3n,!s2$S9y!tL,y!#Ah5y!#Ah;x!#Ah@x!#Ah=!#xW&!#3Q1x!#AhD!s`+!#M12!uU$z!#3@&r!#3@6z!#As;!t^,!#As;s!sI%S9{!#As/{!#As2{!#As-z!#XfZ=Q!~[1|Q!&Ee+!#A}D|!}c%!#Ax$!}c~!}c>|!}c%}!}c`}!}co}!}cd|O2S9~!|=,~!}c6~!}ci|O2S:0!}c,!s2%S:1!tL+:1!}c5:1!}c;:0!}c@:0!}c7!#>1%:!}^3!sT%!}^:!#=s1:3!}Y,!uK$4!}Y'|!}Y6:4!tT5!#=i%:5!}T8!#=d%:6!}L/:6!#=F':7!}O&:6O2S:8!}R+!t9&!}R4!$v0'!th1!u9%!#WY;!&\^$U!#<j7:9O2S::!t=$S:;!u5/!$/d$O3i2X3ds!%Y0$XQ::!#3$8:9!~d&:9O1S:<!#=d6:<O2S:=!#=d@!so$O5Q:=!#3#~!#3#?:9O2O3S:>!#3#^:>!#3#m:>!#3#b!xW%?!}Y,?!#3#4:?!#3#g!t9%@!#3#,!s2$S:A!tL,A!#3#5A!#3#;@!#3#@@!#=d<:<!ss&!#3+1@!#=dC!s`,!#=d'::!~~&!y7$!~~'!|D1!#=L%!tF-!~v5::!~v%B!~v0B!#=D1:B!#=D,!}Y&!~p3O4Q5tg03K8!${%&4O2g03La!s6-Q7r!vV2!#375!#3=&!&kk&!#3$+CO2S:D!w#%:6!'B^$!sr>=Q!&lM+S:EO2S:F!$']$95O3!#3C9C!#?%N!sT$!#?%~!#?%D:C!#3$$G!#3$_G!#3$nG!#3$c!xW$H!}Z,H!#3$5H!#3$h!t9$I!#3$,!s2$S:J!tL,J!#3$5J!#3$;I!#3$@I!#3$&!#>n4IO2Q:3f0Q:D!~<'C!#><6!{h'!#>%+:6Q:7Q!#=M-D!#GyM:E!$=k0!{ZBE!$=K~!$=KG:E!{Z%K!{Z`K!$=Km:K!$=Kb!#4N$L!z4,L!z4+!$=K':L!$=Kg!t9%M!{Z-!'<,$:N!tL,N!tL,!$=K&:N!$=K::M!$=K?:MO!$;U%!$=$3!sA$91f0Q:F!{Z'E!{Z7!#7_&!$;s+95Q96Q!$;?,!sJ&!#:74O3!#9n:4@O2S:O!#^i,9nO3!ve$!#:DB!#FI$!'Pl0:PO2S:Q!#:?+S:R!ss;4BO2S:S!sR/T!tGM!#Gv'!%P>7:UO2S:V!#?p4!su%7a!x,%S:WO3S:X!tBH!s%'!'O&+!t=,YO2S:Z!t=;36!t='[O3S:\O2S:]O2S:^O2!#4?84@!#ozS!sY,!#<}+!#m?~!#m?:4@!#4I$_!#4I__!#<}H!#ljG:_!#ljb!|4%`!~{,`!#;W+!#lZ&:`!#lZa4A!#4>+!s2%S:a!tA,a!tA,!#l2&:a!#l2:4A!#l2?4A!#l2/!#kr3!sF$9jf0Q:O!#4C%!xE$!#4C3!#3?/!#jj+9mQ9oQ!#ik,!sO/!#SP4rQ:RQ:^!#=29P!#EfOP!#Ef~!#EfHP!{g%b!{g`b!#Efnb!#EfcPO2S:!#uS+:c!#Ef5c!#Efh!t9$d!#=2,!s2$S:e!tL,e!#Ef5e!#Ef;d!#Ef@d!#Ef<d!#Ef'Q!#=2&P!{m7Q!#EfEQ!#Ef87rQ:TQ:]!#8V9B!{cO!sT$!{c~!{cF4B!{c%!#}y_:f!{cof!{cc!#@7$g!z=,g!{c6g!{ch!t9%h!{c-!s2$S:i!tL,i!{c6i!{c<h!{cAh!{c=h!{c+!$>G&!xK$!{c4S!{cFS!{c=XQ:\!#8H9U!{c&7aO1S:j!#cM7jO2S:k!#cMAU!{~%:k!#8c~!#8c@U!{~%l!{~`l!{~ol!#8ccUO2S:m!zX,m!{~6m!#8ch!t9$n!{~-!s2$S:o!tL,o!{~6o!{~<n!{~An!#cM=!ss'!|>2n!#cMD!s`+!#cM+V!#9O&U!|j7V!tS9o!tS/!}&&WQ!#cG-W!#cG2W!#cG-V!#XjNYQ1WQ37!}4737O2S:p!}4BY!}4&p!}4~!}4BY!}4%q!}4`q!}4oq!}4dYO2S:r!{f,r!}46r!}4i!t9$s!}4-!s2$S:t!tL,t!}46t!}4<s!}4As!}4=37!}49s!}4D!s`,!}4,Z!}4'Y!}47Z!}4;!tS-!}4&[!}40[!}43[!}4/Z!}48O4!s$%!#ZH:5rQ3!&zY$gO1S:uO2S:vO2S:w!$pw4!#Wg'2yO1S:x!t|%S:y!#Zy<!t,,PO1S:zO2S:{O2S:|!u{6M!su%}O3S:~!sxE8O1S;0O2S;1O2S;!#?X&}O3S;!t_B8aO2S;4O2S;5!s]&6O3S;6!sZ>3]O2S;7O2S;8!sZ/9O2S;:O2S;;!#Yn::!$}t&:xO1S;!#|$7;<O2S;=O2S;>!#5N?!$}r%;=!#gM~!#gM:!s/%!$mY$6O2S;?!#5b&uO2S;@O3O3S;A!#5g^;A!#gfm;A!#gfcvO2S;!$m?+;!$m?+!#gf';B!#gfh!t9$C!#5g+!s2%S;D!tL,D!tL,!#gf&;D!#gf:;C!#gf?;CO!$~3;;!#z|%S;E!#5j1!s\%!$~'?;!#|G1S;Ff0Q:w!#5m&!$le6!#3w6!#5m$!tY,G!#5p+y!#5p/y!$0?';H!#5s&yO2S;I!#5v+w!#i<7Q7rQ:~Q;;!}p:{Q1WQ2c!%0a7cO2S;JO2S;K!}h@{!#@8$;J!#@8~!#@8:!{m%!}]+zO2S;L!}]%M!}]`M!#@Fm;M!#@Fc{O2S;!#pw+;N!#@F4;N!#@Fh!t9$O!}]-!s2$S;!$m:+;P!#@F4;P!#@F:;O!#@F?;O!#@F<!'6i$O2S;Q!}]3O!#@IC!sc'!}],Rf0Q:|!}]'{!}]7|!#@L:!tY,S!}],}!}]0}!}],T!}]'}O2S;U!}],|!#U&;;3Q;!$9Q9;1!}]+!}BA!sO$!}B~!}BO!#@J$V!}B%W!}B`W!}BoW!}Bc!#Bn$X!{t,X!}B6X!}Bh!t9%Y!}B-!+6d$;!$l5+;Z!}B6Z!}B<Y!}BAY!}B'!}#5YO2Q!|P$;!%9y&;1!|P6!#F#&!|51;TQ!{l-!sJ&!{l86Q;9!{l:4!#fUN!sT$!#fU~!#fU?!{q'8d!{f%[!{f`[!{fo[!{fd4O2S;!$r%+;\!{f6\!{fi!t9$]!{f-!s2$S;^!tL,^!{f6^!{f<]!{fA]!#fX;!sA$:3f0Q;5!{f'4!{f7!#N0&!#fX=!sJ&!#\9H;7!{]P7!{]~!{]L!#MY%]O2S;_!{h%`!{h``!{ho`!{hd7O2S;!$#M+;a!{h6a!{hi!t9$b!{h-!s2$S;!#yM+;c!{h6c!{h<b!{hAb!{h=b!{h+8!{h'7!{h78!{hF8Q!#Zm>ONQ7rQ6oQ7x!&~u$7rQ6qQ7w!&cq'5tQ7uQ7vQ7rQ7^Q7tQ4dQ!'/|%!$U|%7sQ7q!&Q,,!&H_'5Q7aQ7q!&H`+!sN$!#\/;7a!#UU%dO2S;e!#O-$!#[\A7a!#KR%fO2S;gQ!#YG,h!s]A!#Am$iO2S;j!s]/k!s]A!#[9$lO2S;m!s]/n!sZ>!}V%oO2S;p!sZ/qO2S;rO2S;s!#[9:;dQ1TQ;<f2Q!#Zn@!sO$!#Zn~!#ZnJ7!v?$tQ!#Zc&u!#4>_u!#Zcnu!#Zcb!zX%v!~p,v!~p+!#Zc+v!#Zcg!t9%w!#4>,!s2$S;x!tL,x!tL,!#Zc'x!#Zc;w!#Zc@w!#Zc&!#ZH4wO2Q;Ff0Q;e!#4>&d!#4>6!}i&!#YV0;HQ!#Y5,!sJ&!#Eh7hQ;s!{l:f!#=1Of!#=1~!#=1HtQ!#Xl&!%bX_;y!#<~ny!#<~cfO2S;!%bX+;z!#<~5z!#<~h!t9$!%bX,!s2%S;!%bX+;|!#<~5|!#<~;{!#<~@{!#<~<{!#<~'g!{f'f!{f7g!#<~Eg!#NP<kQ;r!{f:i!{fPi!{f~!{fM!#W8%!$uR_;!$uRn;!$uRc!#>m$!$uR+;!$uR5;!$uRh!t9$<!$uR,!s2%S<!$uR+<!$uR5<!$uR;<!$uR@<0!{f<!sA$!{f%j!{f'i!{f7j!{fFj!{f=nQ;q!{f:l!{fPl!{f~!{fL!#W8%<2!{f_<2!{fn<2!{fdlO2S<3!z@,3!{f5<3!{fi!t9$!&/$,!s2%S<5!tL,5!{f65!{f<4!{fA4!{f=4!{f+m!{f'l!{f7m!{fFmQ!#W8Mo!{]Po!#8E~!#8EK!#W,$<6!{]`6!{]o6!{]doO2S<7!z7,7!{]67!{]i!t9$8!{]-!s2$S<9!tL,9!{]69!{]<8!{]A8!{]=8!{]+p!{]'o!{]7p!{]FpQ!#W,?!s$%3!s624i2Y4Kti!%{$$YO7g03NJQ56!'Ut0!{K~!{K%e!zF+!sS@e!zs$XQ!&LV%3O1S<:!&LV,!z,F6O2Q5hQ56Q!s`$!yZ2O3O6!+Lx9Q4|Q7TO!+Ls6Q58O3epB012!#v5$4!s+$!#Z1$!+IO$7!+Ic&i2Z2P!&Z^$Zi2[3HL!tO%[i2\5vals!s5%\!sn/i2]1!+Mt$]i2^1!+Mg$^!'@r+6tg03P3!']?0!'@j,7Af1g03Q_!']a1!+O[33!ua%g03SK!'^52f2!ul7!&mr3!s+%1eOP!t''HQ51!v='!v7/]!u=%O2i2_4STEP!uo$_i2`3Hhi!s3$`i2a3Hlo!s3$a!v11b2P!+PP$bi2c2HL!s2$ci2d3H!,B`%d!t5/i2e4vals!s4$!t[%2o").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Variables (tid : Z) (R : bvmap 5 word) (M : word -> option byte).
  Hypothesis Rsp : getr R 2 = Z_to_bv 64 (bv_unsigned sp0 - 128).
  Hypothesis Rgp : getr R 3 = Z_to_bv 64 0x10800.
  Hypothesis Rtp : getr R 4 = Z_to_bv 64 0x74250.
  Hypothesis Mstack : stack_writable M sp0.
  Hypothesis Mimg : Forall (fun iv => img_clear M (fst iv) (snd iv)) lf_ivs.
  Hypothesis Mtid : cell M 0x741a8 4 tid.
  Hypothesis Htid : (0 < tid < 2 ^ 22)%Z.
  Variable cw : Z.                           (* [comment removed for export] *)
  Hypothesis Mgot : cell M 0x22ed0 8 0x944b8.
  Hypothesis Mcanary : cell M 0x944b8 8 cw.
  Hypothesis Mnl : cell M 0x944db 1 0.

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
    ltac2:(KReplay.run1z (kr_t_U9LfOom ()) [] "#$oEp%1p%2p%3p'2p,4SPlog00IjS10g005`S11g001oS12Q!s%|g003eS13Q!s%Lg002TS14O1O1S15O1!s${g00JFS16g001QS17!u67!tT&8!s,%9O1S1:O1S1;O1S1<p,3sp0O2S1=O!w%%hiQ10Q1=Q11!v9D!s%~!tn%>O1!s$t2g03U8p,1Eg00=DS1?p,1Rg006>S1@g02]bS1Af0g007=S1BQ!s%~Bg007\S1CO!wd$DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO2S1cQ1@Q1cg005FS1dg000nS1eQ1<O1S1fg035lS1g!vi%3VkS1hQ1eQ17!{y$!zF,iO1S1jO1S1kf1g03WGS1lg035IS1mQ1jg00^^S1ng01_IS1oO3S1pO4O2g01iKS1qp,1EQ1hg010dS1rf1Q1?g00]8S1sQ1nO1O4O2O3i202HipB1120f1Q1AQ1CQ1b!sn$;_S1tQ!u'$05S1u!sy%HO2O2Q1dQ1fQ!u?%Q1hQ1k!s_$lQ!tT%Q!tO+Q1r!s@$?Q!tF0epB0120!vL$@!tE$Bf0O1!tI$!t'8Bf1O1!t/<!sD&!t32!uM&0!t-%Q1C!t/+t!t/$!uH&I!uH<!sZ'!tD;!sE&!uRE!uU&O1S1v!uZ>!u?&O1S1w!tD<w!u^AD!x,&0WCS1x!x,$0U:S1yQ1<g021[!#4c&>O1O2S1zO2S1{!t[$dQ1ff0g03Y2g0140S1|!vC+CO2S1}Q!sm&0`b!sg$S1~O2S20O3S21O3i211b!ut$1Q!tJ&3YZS22Q1}Q20O2!t5+Q1{f0O3!sR%g03[;S23Q1e!xs%ef1O1g026Q!sT$ef2O1f1f0O3Q!|b%0S24Q16f3f!x%$6f3f1O2O3S25pB1000Q1dQ!sI%2f1!sI%2f0O2!sh$Q1ef3O1!sA$3!sV%S26Q25!sB&4O1!t$$!sB&g03[Yf2!tO%f0n20010!s#$12!s-%0i222b2!uD$2i232b1!s2$3i241n!s1$4Q!uV3Q26!x#$2!s+$!x3%4f0Q1<Q1{!w/'2:3S27!wy$6Q1<!vc$S28O2S29O2S2:Q1xQ24g03\=S2;!sc$zO2S2<!uu$dQ!sy%!sb%:O2S2=O3i251z!td$5!se%Q!s`%29O2!s]+Q2<!wh+!sM1!xb%>!sP/!sg'7Q1=f!tq$?!zW%!sc,g02=AS2@Q1zg027HS2A!#<&&!#5J$2B!s6$;!zU$2CO2S2D!u;/!t1-Q2>O2S2EO2S2F!tr3@Q2EQ2C!uA0D!uA,S2G!sP,1~!sP$S2H!sS/!sj$?!s@$!t'6!wT%~O2!sa&IQ2GQ1t!sE$IO2!sJ,2H!sJ&g03\cQ1~!s;$CO3O6Q2>g03]JS2JQ1~O1O6Q2FQ2JQ2E!s3%<Q2JQ1z!s3%8g03_3S2K!wD'O6Q2=Q!s6%29!s6$!xQ%1{O2!s>&1zO2O6O4i262H1pB2126!}2+Q22!#@a$!yg$O3eQ!}<$_b!}_'O6!#4J'mQ1jQ2BQ1oO3O2S2Lp,3RspO!st'2L!#4O%g012JQ1|g00_<!#5q%s!uU%3!t3%!#5K6D!#5?;D!#6XHvO1S2M!#6T?wO1S2N!t7;2N!#6P@E!t&$p,3Rgp!t02!v:$11Q13!{+&!vD&!t/+s!#DNH3Q19O!#Bl?!v];E!v]<E!v]H2MO1S2O!v]?2NO1S2P!v]<P!v]AF!v]+t!v]<8!vXG3!s+-!s//!s5/!#JdH!vl<F!vl<F!vlIOO1S2Q!vl@PO1S2R!vl<R!vlAG!#@P6M!#@P;G!uG<G!uGIQO1S2S!uG@RO1S2T!uG<T!uGAH!uG7N!uG<H!uG<H!uGISO1S2U!uG@TO1S2V!uG<V!uGAI!uG7O!uG<I!uG<I!uGIUO1S2W!uG@VO1S2X!uG<X!uGAJ!uG7P!uG<J!uG<J!uGIWO1S2Y!uG@XO1S2Z!uG<Z!uGAK!uG7Q!uG<K!uG<K!uGIYO1S2[!uG@ZO1S2\!uG<\!uGAL!uG7R!uG<L!uG<L!uGI[O1S2]!uG@\O1S2^!uG<^!uGAM!uG7S!uG<M!uG<M!uGI]O1S2_!uG@^O1S2`!uG<`!uGAN!uG7T!uG<!#@:;1N!uGI_O1S2a!uG@`O1S2b!uG<b!uGAO!uG7U!uG<O!uG<O!uGIaO1S2c!uG@bO1S2d!uG<d!uGAP!uG7V!uG<!#AE;1P!uGIcO1S2e!uG@dO1S2f!uG<f!uGAQ!uG7W!uG<Q!uG<Q!uGIeO1S2g!uG@fO1S2h!uG<h!uGAR!uG7X!uG<!#BA;1R!uGIgO1S2i!uG@hO1S2j!uG<j!uGAS!uG7Y!uG<S!uG<S!uGIiO1S2k!uG@jO1S2l!uG<l!uGAT!uG7Z!uG<!#Db;1T!uGIkO1S2m!uG@lO1S2n!uG<n!uGAU!uG7[!uG<U!uG<U!uGImO1S2o!uG@nO1S2p!uG<p!uGAV!uG7\!uG<!#G';1V!uGIoO1S2q!uG@pO1S2r!uG<r!uGAW!uG7]!uG<W!uG<W!uGIqO1S2s!uG@rO1S2t!uG<t!uGAX!uG7^!uG<!#IL;1X!uGIsO1S2u!uG@tO1S2v!uG<v!uGAY!uG7_!uG<Y!uG<Y!uGIuO1S2w!uG@vO1S2x!uG<x!uGAZ!uG7`!uG<!#Km;1Z!uGIwO1S2y!uG@xO1S2z!uG<z!uGA[!uG7a!uG<[!uG<[!uGIyO1S2{!uG@zO1S2|!uG<|!uGA\!uG7b!uG<!#N6;1\!uGI{O1S2}!uG@|O1S2~!uG<~!uGA]!uG7BQ1bO1S30!uO<]!uO<]!uOI}O1S3!#w<>Q2~O1S32!t7;32!uOA^!uO930O1S33!uO<!#Pg;1^!uOH31O1S34!uO?32O1S35!uO<5!uOA_!uO:3O1S36!uO<_!uO<_!uOI4O1S37!uO@5O1S38!uO<8!uOA`!uO:6O1S39!uO<!#S@;1`!uOI7O1S3:!uO@8O1S3;!uO<;!uOAa!uO:9O1!uL<a!uL<a!uL@!uI%:!$#v%g03aE!s;';O1S3<!s>&26lS3=Q27!s%~27g0228S3>!$%{$1!#o1$2!s0~!s0~!s0~!s0M:O1S3?O2S3@g02^eQ1@Q24Q1AQ3>Q3=g02_JQ3<Q24Q27f0!sd,i271x!y>$7S3AQ!s%~AQ!x^%O1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1g03alS3a!~h&24!vd$B!vd$>Q3Ag03bQS3bQ3;Q3`Q!sO=Q3bQ38Q3_!sJC5Q3^!sJC2Q3]!sJB2~Q3\!sJC|Q3[!sJCzQ3Z!sJCxQ3Y!sJCvQ3X!sJCtQ3W!sJCrQ3V!sJCpQ3U!sJCnQ3T!sJClQ3S!sJCjQ3R!sJChQ3Q!sJCfQ3P!sJCdQ3O!sJCbQ3N!sJC`Q3M!sJC^Q3L!sJC\Q3K!sJCZQ3J!sJCXQ3I!sJCVQ3H!sJCTQ3G!sJCRQ3F!sJCPQ3E!sJCNQ3D!sJB1wQ3C!sJC!$>7$3B!sNAf1!#6+%Q!$1^$!#69%2O<!s$aQ1bQ3?!s{'?O2O<f0O4Q3@g03c5f2O1Q10Q1nQ3>f2O!$G{$cZQ!$5A%!$%+$i!$$c$S3cO2Q3=Q1nQ2BO2!s_'!s<-AQ2B!s7$S3dO2!$:;$!$;5&0!s^'S3eg01_eS3fg03dB!sZ%!$;0$!$:I$82HapB0128Q3eQ3f!t8'!sz/128g02<P!$>k&9O1S3g!td+1=!to,!s<,2@Q1=!s7$!tl1p-0Q24g00g`g01`AS3hO1g000NQ!s0%3dfS3i!vc$i!sP$1`mQ24f1O2f1g024ES3jQ24O1O4f1Q!s2+g01aK!s2$g02=aS3kg01bMS3l!s;&1c8S3mg01cWS3nQ3ng01d7S3og01aiS3pQ!sQ&Q3mQ!sG$Q!sB$dWS3q!$:S$18S3r!yi$nO2g01eeg01eB!s8$8O2S3s!tV$fLS3tO7g02>ES3uQ3nO1Q3k!t-7Q!tE9Q!t@'9PS3v!v'$!s+~!s+~24Q3sQ!vS&!#AP&S3wO3Q!s'~!s'bg025G!u'&!~$$4Q3tO7Q!x9&g03JT!w|7f3O6O8O8g01fl!sG,o!yB$gNf0f2Q1tg01;?S3xg01B5S3yO2Q1dQ!s6$h@f0f2O2Q3yO3dg01hl!vW$nf1O3O4i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!$EU$<i2=4__p!s4%=!}=%!}b%f0!#3]$!#K3T!s%Pf!#KV~!#KV~!#KV~!#KVP3?O2f3!#6M/B112<!s+$=f0!#SS9!s%~Bf7!$<L?!s$FS3!#cs;3!#cs4Q3>f7O1f4f5O4i2>7__arith!{Y$>i2?6__sat3!s6$?i2@!s6%4!s6$@i2A!s6%5!s6$Ai2B4cstr!s4$Bi2C3Hi0!s3$C!#U8$i2D1i!s1$Df0O1n0112401020111124!sA$4!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA/f0O!#:5$0!s+$DO4i2E2H!}?%Ei2F1H!s1$Fo").
Qed.

  Lemma know_okOOM : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E M knLF0.
  Proof.
    pose proof SPlo. pose proof SPhi.
    apply (know_okLF sp0 BL Hvsp sp0 tid R M cw Mstack Mimg Mtid Htid Mgot Mcanary Mnl); lia.
  Qed.

  Theorem ref_oom_tail : forall pc : Z, (pc = 0x14b60 \/ pc = 0x14ba0)%Z ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 pc) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_die msg_oom (m_fs model)).
  Proof.
    intros pc Hpc.
    eapply (oom_sym pc valsOOM R M Hpc valsOOM_len eq_refl regs_okOOM know_okOOM).
  Qed.
End OomTail.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

