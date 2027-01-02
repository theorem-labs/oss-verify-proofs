(* reloc-zl14c *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require PropExec CatExec CatSim SeqExec StoreOk SimInv ExitSim ShapeAlg Nodes Hoare Frame SpecConsts SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX SymDriveH4 LibKnowFrame. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9LibStdioCall. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Spec ShapeLaws LibWritev. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9ExitBase S9StdioDefs S9Exit S9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require LibTail. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9ReadBase S9World.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9PilotOOM.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require SymDriveKN.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require S9LfReadErr_defs S9LfReadErr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require Import S9LfBase.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9LfOom () := KReplay.lz_vm "#%%PI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option!v<45Logic2or!s@;eq!v,@Z02!tB<3nat00C!ta<lengthK!se@2!sEA1C89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only6SymRun7vals_evC9!t/s=SymExec2Sound4SX2S7regs_okC;!t;s4UnpW4MrP9;S9LfReadErr>S0!s0&_tail3ENVC:!tI}7S9LfOom6srOOM0!vq~!vq-know_ok!|q;?!s<23Run<run_segments!v/u5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,!{QuRunCtx6rc_inp!t-|5rc_s!t,~rc_mb!z~~98S9LfBase5knLF0C56Stdlib6ZArith6BinInt1Z2leC!#9S?;bv_unsigned!v-u8ShapeAlg4TSet!~/~!~/+3srA!t6~!t6,knAI!vN}8realizes00K!#35M6config!#9{v8PropExec4mkst!t-~3fx0!zrA7Z_to_bv!tS~7seg_romC!#?h68eq_ind_rK!#C^@2I!#9Ms8!#9M&3SX26kentry00K!t6~!t6-1!t6~3SX25saddr!t5~!t5%4expr01!#Dq?!tR~!tR-2!tR@3!xE~!xE/5!t6~!t6/6!t6~!t6/7!t6~!t6/4!~]B!#7'vSymDrive6rz_run!#;0~@!#Hl,_defs4FUEL!t@~!t@55STOPS!u[~!u[6scr!#6N~3SX29sym_state01I!#3n~!#3n&0!#4|~!#4|'3K!#V:?5Instr5aluop!un~!un%6s!#;a~!#;a,!t6&!uF~!uF$8sidecond!uH~!uH%7scripts!#ZX=4bool!#Yz-!#Z<1!s`>prod00I!|n~!|n1!t9~!t9$!vL+0K!ujA1C!y7~!y7$ym_execK!w|A!tV~!tV$5carry!t3~!t3$s_log!u`,5Lists7ListDef6Foral!uax!#Zt58sc_denot!uj~!#3p$_regs!uJ~!uJ,9mem!uK~!uK,4s_pc!#A]t4Spec5t_die!t'z7msg_oom!#`ZJ5State4m_f!x0v4UnpW>S9LibStdioCall@stdio_call_sound!#Ec}8blobs_ev!#Yo~!#Yo&4resB!#]@}6t_exit!yNz9exit_code!#VX;transI!y;~!y;,9!y;%res00!zU~!zU-:!zU,!#:G;!#rw&1!vA87f_equal!z&~!z&+7resB_eq!#@x74Tru!#u64!sB/0I4!#em%9micromega:ZM!s1';!#f&$!u2$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Cd<uni!t\?4kind01K!tXL!sQ77EnvRing5PE!#Y9%!stB3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker!#6q%!sX@=!sX0C!xO<4find!#?C~SX26edenot!#Jy~SX23env!#Btv!#3o65sc_wb!t:~!t:3p!zjE4!zjI!{\F1!#rO;3sub!sC<6of_nat!#{4~!#{4+u_small!#5-?1!#4hE5!vTI5!vTE7!#7R73and0!#v@>t!w3=pow!yy~!yy-4sc_l!uXE3!ty=add!#T_8or!#O{~!#3e$a!#Jk$!u659SatDivModCZ_mod_nonneg!s,&!{/=modulo!yTF8!#?MC2!us~!us%_base!#Rq~SX25a_off!#F4t9!#I[&X>!#8r$_add_lit!#6Y~!#6Y0sp!|r~!|r2s!#O7P9TASK_SIZE!#{W~rdn!uxz:S9PilotOOM;!#R0%_img!y]~X8kimg_rdn!~l+!#Z\$4List9nth_errorI!wNP7FdE!#fn$!x-Rfd_lookup!s^Q5m_fds!{i~!{i2fdK!v-Y1!uNQ@m_channel_reader!seQ8m_halted!wLRm_vm_lazy!z7whapeLaws>!#U/$_has_nil!ywQ5even!$D%>3app!#YY}9junk_vals!tP23Nat3add!}i~X@!tK+_!$F_$!}q7:!sA%_!u~x!tZ,=!$FC%_app_l!#Ux2Peano2l!#?P6;ZifyClasses;rew_iff_rev!sQB5mkrel!#?o24Znat5Nat2Z6inj_ltK!#]$|!$7r+3!#^6~t_em!#^6{1W!$79@6bv_a!#REv4UnpW6S9Exit:ref!~b%Z!#;$~8know_nth!#M~~!#M~'9!$,d$_ok!#w69x!#]:92ex!#uuv!w7$;S9StdioDefs;!#cy%mmon!#bE{:!xP%Base:file_clean!uT~!uT'>stdout_pending!uWw!#I^/2evK!#Q|;!$9lu!x=A!#PG~!#uK$r_getK!$]vC!$F/~4getr!t-u!$Z4&reg_val!#AiJ>Riscv!sE+8store_ok!#5$~<kwr_!t7+!z=76!$FQ$!u;Z@word_to_le_bytes!#B$~kread_rdn!$5'~!$5''7!$&nA2!ua~5!ua$I!#AZ8e!#^24!#@d3e!#:`~!#:`'4flat!z}~X;!#\m$_lit!#7E~3SX27ext!~+%!#4`>C!$Q7%_!$Y3~!#3g&=!ta&_zx_id!#^qE3C!#9<~!#9<$5atx_U!t7~!t70R!#Pf~<exit_leaf_eq!#^T~!#^T1r!t:~!t:2kn!t:~!t:-6sc_ret!#DR|ReadBase@!$n\%_by_index!#:s+!$8Z03!#I=w!t]38all!$7D$!$G$?3Sem5alu64!#@|}5v_add!$z-=N0!$_EA5bv_eq!$_iAbv_wrap!#T+'!#9y'divAZplus_mod_idemp_r!uf~=!tX&64_mod!u+A@!#7^&!$ih}!$ax'alu_add!#WFA7!#Wq%!#WmDapp!#>/=8inj_succ!sJ>9is!#qOB>pow_po!sND:pow!sJ&!#xo?3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.fx0.

(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Strings.String.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SimInv OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ExitSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SpecConsts OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibKnowFrame OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9ExitBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9Exit OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9MainEntry OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibTail OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9ReadBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9World OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.S9LfReadErr_defs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.S9LfReadErr.S0ReadErr_tail OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.S9LfReadErr.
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
Definition ssA0 : sym_state := SS 0x14b34 srOOM0 [] knLF0 39.
Definition rA {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssA0.
Definition srA {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rA)).
Definition knA {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rA knLF0.
Definition ssA0' : sym_state := SS 0x14b74 srOOM0 [] knLF0 39.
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
Definition ssB0 {RCa1 : RunCtx}  : sym_state := SS 0x1b324 srB0 [] knB0 71.
Definition rB {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssB0.
Definition srB {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rB)).
Definition knB {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rB knB0.

Lemma itinerary_oom {RCa1 : RunCtx}  :
  (s_pc (fst (fst rA)), snd (fst rA)) = (0x1b5b8%Z, [])
  /\ (fst (fst rA')) = (fst (fst rA)) /\ snd (fst rA') = []
  /\ (sc_ret resB, sc_f resB, sc_fd resB) = (0x1b324%Z, 0x22c70%Z, 2%Z)
  /\ (s_pc (fst (fst rB)), snd (fst rB)) = (0x190e8%Z, []).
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
    exists (Z_to_bv 64 (bv_unsigned sp0 - 128)), (Z_to_bv 64 0x72fb0), (bv_unsigned (ev E 5)),
           (Z_to_bv 64 0x93678), (Z_to_bv 64 0);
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
      | lit_u; change (470960 - 168)%Z with 0x72f08%Z;
        krd HK 0x72f08%Z 4%nat Htc; rewrite Htc; cbn [ev];
        rewrite ext_val_zx_id by (change (2 ^ (8 * Z.of_nat 4))%Z with 4294967296%Z; cbn [ev] in Ktid; lia);
        rewrite Z_to_bv_bv_unsigned; reflexivity
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | krd_solve HK
      | exists (Z_to_bv 64 0x22c48); krd_solve HK                       (* [comment removed for export] *)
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
        apply S9PilotOOM.msg_oom_img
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
    (pc = 0x14b34 \/ pc = 0x14b74)%Z ->
    length vals = 39%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srOOM0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knLF0 ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 pc) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_die msg_oom (m_fs model)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9LfOom ()) [] "#,Y:p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g000NS11g000nS12g001QS13g001oS14Q!s%1g002TS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;O1S1<g0039Q!st$3eS1=!sk$!sc&>O1S1?Q1;O2S1@Q1;g004JS1AQ12Q13Q!t#%BO1S1CO1pB1!u#$Dg004lS1Eg005FS1FQ10f3g005`S1G!tv'=!s+'=!s8-=!sA-4Q!tN%HO1S1I!t_%JO1!s/%K!s/%!s$,S1LO3Q!t:&Q!t59=Q1KO1S1M!sa3NO3O2Q1Fg006>S1Og006]S1PQ1;f3O2g007=S1QQ!s%~!s%9g007\S1R!tu%S!s,%TO1S1UO1S1V!s7%W!u>'X!s,%YO1S1ZO1S1[!uZ,\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1oO1S1p!wI&;g008;S1qf4Q1RO2p,3sp0O3g009\S1rg00;IS1sp,2BLf5!w$$=DS1tf4!sK$>oS1ug00@\g00AUg00Cfp,4RCa1O1g00EF!s4/Fe!s4+O4S1vQ!t#'6O2f4g00HDS1wO4p,4SPlog00IoS1x!y;-!s%z=!s%O!}%&yO1S1zO1S1{!x$'|O!{R4}!s93!s$SS1~g00JKS20Q1:!wf&2S21O2!vE$hiQ1xQ21!vC~!vC&!s%A9O1S22O1S23!u9424!s955!s736O1S27!sO3!s$3S28!zC$K5S29Q1@Q1DQ1r!y_+<!sC$LUS2:!z%+f1O3S2;Q1uQ!z1-=O2f1g00N=S2<!zU/2=g00OeS2>Q1vg00QKS2?g00R@S2@g00S`S2Af3g00U?S2BQ1:!wA1!y>+!#6#4!s5/!y\%2CO1S2D!s2%E!uk=FO2f2g00UeQ1vO1S2GO5p,5modelO2S2Hf4O3!#7}$!s+%i202M'pB1120i212R!s2%1S2IQ1E!#6}%<Q!#72,<Q1NO3Q!um$Q2?Q2@Q2Af;Q!uY$!vM$:Q!tE1f2O3f8!se&=!sr$g00WHS2JQ10Q1LQ10!sv3=!sv&!{&$Kf<!sy34O3i222pcpB0122S2Lg00WfS2Mg00XFS2Ng00YnS2Og00[VS2Pg00]=S2Qg00^cS2RO1!wV74!wM-!wP27O1S2SO1S2T!w3%UO1S2VO1S2WO1S2XO1S2YO1S2ZO1S2[!w`-2S2\Q1WQ2Q!xr:!t?8!s;/!{\$]O1S2^O1S2_O1S2`!tU%a!xo/bO1S2c!y'1dO1S2eO3S2fQ2MQ2NQ2OQ2PQ2QQ!u}54Q!u0/S2gO2S2h!u3$!si$i!siG14Q!u{%jO!u{0k!u{&2RO!|{$l!ssE!vA12W!td%m!s,%n!tx/oO2S2p!t02q!t0H!s+$!x&%rO1S2s!s~/tO2S2u!ux,v!u'P2X!sp,w!s1,xO2S2yQ1T!y&'=!s%~!s%W!#://S2z!s5/!s=,{!s=7!s$SS2|O3S2}!vv/g00_AS2~Q1RO1g00`gS30!w$-!tG,2S31!wc$~Q1dO1S32O3!wh1!sk%Q!sf04Q1zO1S33!sn/4!sn'cO1S35!snG!yS%yO1S36!uJ-2S37!~O74Q!zr038O1S39!u#I36O1S3:O1S3;O1S3<!t8'=!t8-=Q2]O1S3>O1S3?O1S3@!t+C2EO1S3A!st'BQ1WQ!s\E!sb&D!uk1C!tY-!#:X$3D!veL2CO1S3E!s]%F!s,%G!s~%H!vk4!#7R9!u>&!s$4S3IO1S3J!t[J=!#Kq$3K!sb%L!uX,M!v=$!yzJ3!#LD-2S3N!sc$!yoKH!u3,O!sf%P!z_'bO1S3Q!snG!um$R!tQ,S!si'aO1S3T!siF3>!u9/U!sf'[O1S3V!ysD_!u7%W!sd%X!sd'ZO1S3Y!sdD!#<X$3Z!sd%[!xt:!s+%M!sR%\!w9-1S3]!t2'g00aE!t1+1GQ1!}3$^O2S3_!sI+bmS3`!sL,~Q28O3S3a!sG+dUS3b!t{3=!w7-!s%2=!s54!zf%L!tu/!s$9S3cO1S3dO2Q1GQ!s3%eO2S3!#=]&!tx&S!tx%!#IOh=Q!#HA2!s$F3S3g!tb'b!#;\;!s%73!xw$h!s|82!uIO=Q3:O!vS$i!ss8!sy&S3j!x9+f=S3kQ1GQ24O1S3l!t=4=!x,<!yR%mO1S3!#7v'S3o!s/'p!tA,S3qO2S3r!{O1!v=&3qO2Q!#DF;!tG24Q2!}j$!#@''S3t!s,%u!t=/v!wV%w!wV'k!t%3!tl1xQ2oO2!sS<!#CH-Q2g!sP<4Q!#Ak-Q2t!sP>1=Q2r!sS,O1Q2x!sU9=Q!#Aj+!x{7!vF/=Q2UO!uI$y!s,%!#@A,S3{!s,%|!t63=Q!sA%!s3&!s~,!s+-!sw%!st/!#AS$!sq4!sd8!tv,=Q!#:t$!s$9!uV=!sj2!{F&S3~!so8!vg:!s+,!s8'3~O1S40O1S4!sw%42O!t^G!sT%O1S43!tE6!#G<@4Q!t31S44O2S45Q1TQ2~Q1UO1S46!#8e'!zN5!tB/!tp7!sN+!uN$7O1S4!#dU$49!t{6!t-69!t-A=Q48O1S4:!st-1!{RA!sR1S4;!u-:=Q4!#W}%S4<!t'F=Q!sM/!w14!yL1!ya/!#PG$!ta/=!s71!uFA1=Q!sW'S4!#>Z'Q3v!xr:!s?$!#>5%TO1!xK<!t-'3tO1S4?O1S4@!tb,!ur4@!t~6!z;5!v#14?!s[-1S4AO2S4BQ1Q!#=a$!#PF'!w8<!v_&b!sm/O1S4C!zJ=!s%8=Q2^!sj1!s$6!wL+`Q46!t/$5!uL%2zO1S4DO3S4Eg00geS4FQ2NO1O3!s$=S4G!sE?!s$,S4H!sC?IQ11!t;$g00hES4J!#^=$igS4Kg00kYS4Lg00mLS4MQ1LQ1tQ1wQ1pg00o>S4NQ2FQ2Mg010iS4O!y+$VO1Q2MQ4OQ3J!s/%g012OS4Pg0145S4Q!#BL'2Q!#H23EO1S4!#F`&1S4SO1O3S4T!sy&!#NA4!s%83m!wP=S4U!ss,4;O1S4V!s7'~Q1X!u5+2QQ2F!s4,~Q1Y!uQ,D!s/'@!s/'9!tq@!#9F-=Q19!tj;WO1S4X!t'32e!tT-]!tb0^!s40_!s40`!t~,!tu435!s/'2!sX-eO1S4Y!s7-fO1S4Z!s7-gO1S4[!s7-hO1S4\!s7-iO1S4]!s7-jO1S4^!s7-k!tt0l!s40m!s40nO1Q4FQ4O!{uA!s$G!zf%4aS4_g016IS4`Q!#`W%e!#3'$4_Q4`Q!#^^+!s:-!#^&0!s?-p!s?;u!sl6!#[i$|!s:/!#X=$!#Q9&!s:&4!#Ph-!s:&7!s:$9!s:0=Q!#U4,!s:&B!s:6C!s:$D!s:0H!s:$J!s:0M!tZ6N!tZ6P!s:$Q!s:0S!s:$T!s:0U!s:$V!s:0X!s:$Y!s:0[!s:$]O3!xZ$_!xZMQ!#6R%!#OY%Q!#OA&Q!#Ml+!#L9'!#JI%Q!#I4'!#G|-3xQ3|O2Q!#6U4Q1pO5S4aQ4Fg0181S4bO1g019[!s8%;DS4c!zd,!s-$c!#4c$df0!s5$b!s=,!#nH'>O2S4ef<Q2Gf=!#j%&f4g01;dS4fg01<>S4gQ4gg01<^S4hQ11!sq$O2S4ig01>IS4jO2S4kg01@2S4lQ4iQ4jQ4lQ!sT,Q!u0$!s_%4Q4dO4S4mO2S4nQ1FQ!sb%RS4oQ1vQ4Kg01B:S4pQ4LQ4MQ4N!#8B%!w]&!#8J$O5!sx+7Q4mO3dQ4fQ!tz$!#9D&!tz/q!s3$c!s3%r!tl$!s9+Q4l!sY3!vR,O4!vk+4S4sO2S4t!u'$rg01BZS4ug01D?S4vQ4aO1S4wQ1w!wF,Q4sO3dS4xf8f7g01EdS4yQ4bg01FES4zQ1vf<Q4eO3O2S4{Q4{p,2Hhp,5Hlazy!#sm4@O2g01H3S4|!t?$f1O3!#sf1AO2f1f3O4Q1FQ1Df2g01IYS4}!sH+BO2f@Q4wO3O3f8f4f3f2f1O4!#pA24!#pA$g01KHS4~!t?$O2f3!#pI29O3ei233EQMpB0123i242HK!s2$4i252HR!s2$5i262M0!s2$6i272R!s2%7S50OMi282KNpB2128f>f0O6i291H!sH$9f0O1!#rN+NO3Q!#rI%NQ2LQ!#?%+Q4J!y\%!yT&1N!#>m'!zD-Q!{}8!{q6Q!za'Q!z\'Q!zW0N!zWH!xl$Q!xM650OM!ug/!ub,n20010!s#$211000!s'$i2:2HT!sL$:i2;1!s1%;Q29Q2I!x+3:!#uG%<O2f9!wy31!#w[,12;f0g01Llg01NIS51g01OhS52!sW+1O2S53!zM&2;Q2=g01P[!#z\%f>g01RRS54!yv$O1Q!#{K,Q!#{',f3f!sz+g01T6S55!sO,4FQ1CO1S56Q!tQ$U_S57g01WA!#@[&!#g#$58O1S59Q!tn3:f1!u>$XbQ1Ag01Y@S5;O1g01[2S5!tT'Q!$1&$>O2S5=!tw;O4Q!sW-p!sM=g01\cS5>Q5;Q!uB-!}\$]EQ1OQ1AQ5;O1Q1O!sy,f0!sx=i2<1n!xF$<Q5=Q1pf:O6g01]b!sK,6g01_NS5?g01_jS5@Q10!#8X$`FS5A!#4w$5A!ur$a2Q10f!v?$Bg01aPS5CQ10!sB%nS5Dg01bRS5E!s;'c=S5Fg01c\S5GQ5Gg01d<S5Hg01d\S5IQ10g01eG!}5$5O2S5Jg01ejS5KQ5J!v1$fQS5LO7g01g1Q!t$&Q5HO2S5Mg01gSf0f2Q4fQ4cQ4pO2!|r$cg01hEf0f2O2Q4pO3dg01i1Q10Q2Rf1O3O4S5Ni2=4__ff!|E$=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!vo$!vE$1xf0f0O2!{_$@f0Q20Q1!|:&Q2dO2S5OO2S5PO1S5Qi2A7__arith!sw$Ai2B7liafas!t0%BQ1x!si%g01iPS5Rg01k6S5SQ1qf>O1Q!{|+O2S5TQ2eO2O2S5UQ5UO2e!se+Q5RQ5Tg01l[!y`01!sU%V!sL2nG!sL7WO2eQ5?Q!y$'Q!x{/Q5BQ!xj&Q5D!w^,FQ!xV$Q5HQ!xL&203S5XQ10Q5JQ5JO3g020VS5Yg021=S5Z!w[%O2S5[O4Q5LO7Q5MQ5!#7d$=!wP%!wG%!w?-F!t&%1`S5\!wJ%Q2RO3!wO%Q5Q!w#%!vt'F!tM$\Q!vG&!sQ$e!s=-WQ5VO2g022=S5]!~4$CQ56O2S5^O1S5_O3e!#8s%3?!tN+f0Q3?O3i2C1z!ti$CQ4f!sJ%O2!xy03?!vq%`g022]S5aQ3?!vy&!vv2g024JS5b!vm&!|l'24hS5c!w,9!wD>Q5[Q5KQ!w&%3?O2S5d!w&+!s^@dg025LS5eg0263S5!uN$!sn%58O2S5gQ1:O3S5h!sv&!w|=g026VS5!$7H$R!tU$g0271S5jQ3?g027MS5kQ58Q1G!#PW$2S5l!vO%mf0!x805meO2S5nO6!x+&!{/-Q3@!s[%o!w]$e!sH5g027j!{Q7pQ!xd,!tM$qO1S5rO3e!wl9Q!wg2!{iC9US5s!wV'dO3!w[$!vq%gQ13Q33O1O3!{dBQ1xg02:8S5t!vf'Q!vV+!sh$2S5uO2!vQ21xQ5tQ5_Q5rO2Q5uO2eg02:US5v!sB$UQ5\!ve04TO2S5wO2S5x!t%$<O1S5yO2S5zO2!sZ$x!|U&JQ1;g02:oS5{Q5T!#t#-4SO2S5|O2S5}Q1;!#4I0SQ1qf?!#4~2~!#4~%!t_+f0O2S60Q!tK$61O2i2D1b!|y$D!tK%!$>H$!t-&5P!uA,!}-%5tQ60!tY$!s~%!sn$2O2!si-0Q5tQ2!t~&63!~;$!sq&f!tH'4!sX&C!sX&2d!sM%f0Q5\Q63!sM&5!sM'g02<UQ21Q3^!vO%2RQ21!s1+!s<,g02=F!sO'O2!$:Y-Q5?i2E6__sat3!x9$ES66!#73Cg02=fS67!#31U!~;$1~O2Q!#<k%!zL$S68g02>JS69Q5G!{QB!sk&2dO2S6:!sn$!#8H$!{c%J!sF&!wW$3S6;!#3X&y!s6%<!#3R&8!#8PExQ1~!y7%=!vk$dQ5\Q5tf!x9%!wY&>!vs-!#=8%1!$G~%O2S6?!|8%i2F;!#<v%_de!#>;$F!xr$a!s~$!~aI!#7E[6:!#7:G6:Q5eQ!#6oEQ!#6j'2dO2Q5j!u;$!#6P$6@!~}26@eO2S6AO6!|H063!sU%BQ5aQ63Q!z9FQ!z4XJ!#:?+28O2S6C!z7+DQ!z2'!t$:68!sH+!wD^;!wDI;!wD2O8!zeIf!uO'E!zr&1O2S6F!wk,5tf2!#4,%G!wu%6G!wu&!~o/!{$3hi!{/'3S6H!xB-FO2S6IO6Q1qf>Q1RO2S6Jf9O6!#8=2!#5z'!#;i0>lS6KQ5|!#;c$g02@RS6L!s7+!|j+M!#EH%!#98/}!sE+NO2eQ5wg02B7S6OQ5T!#8j-3S6PO6O3Q1!v5$5W!#9|1g02Cb!#=A56Q!t,&R!#6B$6QQ5VO2!t:$!#:n$!uE0Q4XO2S6!v{$TQ5!~S$UQ!#:f,6T!#:f&Q!#:F'!si0~!si$!#CV'!s9%!#?P$O2Q61!#9C/!#:-1t!w/04WO2S6VO2S6WQ5`O2S6XQ!#:+3!#9y'6XQ!#9o34W!sC&5tf0!sj&YQ!#9o+!#Ez0!tP$4W!#5{$Z!sM/!~+^!}&/!|k@!#8A$!#8>$!up$!#A1$S6\!}+$!#8:N!#80$!uC$!#FD$6]Q!#8%2Q!#7s&!#7d&`Q5nO6Q6WQ5aQ4W!#7l~!#7l$[!#3NH[!#7lS4W!~u%4W!#7l'^!#7l2^eO2S6_O6Q6BQ!~\$!~R,6UQ!}c+6UQ!}P'Q!}81!~e3EN!}53S6!z/$aQ5pO2S6bQ!};-6a!};%!zf26Y!u%$!z\96Z!sC/!#H7dQ!yq%!vz+!#Go=Q6]!tJ$!#J}2!yK,!vj$!vO%5l!v['b!s2&!#D52g02G9S6c!uCp:!yl$C!uCF2dQ28!#Io62dQ6c!x\$PQ6A!#8P'!s:%!#6u$!s2%!w}5!uC-!w}5!u`r\!u`L6]!u`:6]!u`'!x18!uh+6b!s2&4fQ1AQ11!#a]$6dO1S6eQ5>Q6d!#UP$6f!#\:$6eg02H1S6gQ1vf2!#;|&VO2Q5^O4Q6f!#Us%6eQ!sJ$Q1;Q69!s~$pB0000Q6VQ1\O4Q6e!sw%f0!t7'!|d$hO3i2G1o!vp$Gg02IP!#`^+!tE'!sj&g02K>Q1vQ5Tf2!#`{-Q1bQ3lQ3q!x4$\f0!uX&!$%B$2LcS6iQ2N!sY2O3O2!x1g!#V`%l!#J[$6[!x9F3l!#8f%j!#4z2je!~kn!tg%qO2!ytI3q!#SG94WQ5]Q1\O1O2!sL$eO=!#W+$!xf'f2Q6SQ5qO4Q6h!#V~%!sB/`!sB-p,4Hfd!yv$1Ag02MAS6k!wo$N9S6lg02O1S6m!#hb+!#pL&2Oe!#7=4nO2!yg$kg02QQS6oQ6nO1O2!t7&rdr!#dC&2RI!sz-4pO3S6pep,2Hh!tZ%Q1;!tU$SH!sN-69!s=$O3S6qe!#sV+FQ11Q4gQ1;!$vq$6r!sa$T?!t1/FQ6r!sa%seg02U7Q!#k43Q5!s;4Q4Fg02VbO1!vg$!#th&5SQ1qg02WXS6tQ1;f@g02X5S6uf1O1O3O!#VP06vQ2!$&X'pO1S6w!s7&!$1@&Q!$0W'!$/k'!$/c/!$u71!$E2-6xO1S6y!sS0!s:%zO1S6{!s?1!s:$|O1S6}!tQ'!$0@4@!tH96!$p`'S6~O1S70!t&1!s:$1O1S7!$-x-QQ!s:%3O1S74!s?1!s:$5O1S76!s?1!s:$7O1S78!s?1!s:$9O1S7:!s?1!s:$;O1S7<!uF4!$0i<!$0a'!$0Y'!$0Q'!$0I'!$0A'!$09/Q!s%B7;!wj,!s$/S7=!$0W/QQ7=O1S7>!s<3>O1S7?!s<3?O1S7@!$13DS7A!sA;!s$3S7B!#|`,!{A$Q!{<%AQ6uf2!{767Cf!tf$2NQ!$hy+!$im'!$f9'!$hG'!$gF'}Q!$;=0S7DO4!t<&BQ6uf3O!tY$<Q2JQ1Og02YZS7E!#u6%CO2S7F!s3%Q6uf4!t[%GO2Q1O!~f$Of0Q7EQ1pQ1iO2S7HO3pB012!sv&Q1i!sP+Q!s}+DO2S7If0O2Q!sW5p!sW/f0!s~$!sM/4f!sA$HO2Q7Ff?O6Q7Gg02Z1!tl$6!t{'!uX$C!u''3O2g02[^!s;2!#gs$O!te&!t^'!#O}%1qfDQ1RO2!s3$F!sH$!$~_&!#Nx$f?!x%,DQ6uf5!vk%R!t<$\=!s;+Q1R!uU/g02]gS7JQ1R!#sK$!#wN$?Q5@g02^?S7KQ!sD$Q1p!#Zf%R!$C}%!$]L$S7LO2S7Mg02^jS7N!t$$0Q7JQ5]Q5jg02_O!tB$R!#nW%2!u=$pQ7L!s7&7LO2O<!#>:a!#L@$Z!sv+!#<WA7M!#<O&O4!#<Q%7If@O6O4!wP&!w;$1Q!%&i-Q7DQ!$&u93IQ7B!sF$QQ7@O1S7OQ4N!$FZ3!$JM-4Q3G!#3'8P!~U&!#8x'!$_w2=Q!$_j0!#4R&PQ!$CN322O1S7QO1O3S7R!sO'!#9^3!#9:'!#9&'!#8r+!#5}&3!#:3'QQ58O1S7S!s7&!#8['!#8K'!#8;'!#8''!#7s'!#7c'!#7S+!#;F&3QQ!#4iNTQ!$-$&7DQ7OO5S7UQ!$/8?!#lc$!#5$3Vf6Q2Gf7!#>:&Q5:Q4fQ4kQ!$7f9!t6,!$7f&7W!#~4%!$0$9!y7%!t~2!sk+7Q7WO3dQ!$6J&Q4uQ4vQ7UO1S7XQ7DQ!$6@1f5f4Q4yQ4bQ!$63$6Q7VO3O2S7YQ7Y!$639!uu%5!uu1Q4|!t7$!#8V2f6!sN1!$6B0Q4}!sM&7!sM2:Q7XO3O3g02`1!$6=6Q7P!$635g02aWg02c9!$NF'56O2Q57g02dR!#ab,8O2S7Z!s4&1GQ1!#aK$3!#CX1O2Q5:g02e7!$,{&4f3!xP+7ZQ56g02f`!ug,8!y-3[f3f5Q1oQ4Ef1!#L:,Q6iQ2N!sA$O3O2O8g02hEQ1vQ7[f3Q4EO4g02j4S7\!#Eo$g02jNS7]!s4%Q7]Q10Q10Q!s80!s/$5ig02jhS7^!u+':f9f4f3Q7Zf2f1f0O9Q5iQ6q!s+$sQ1EQ5iQ1F!#PB$Q56O3S7_!t$5g02lYS7`!s}';!$M#9!#4T&2V!#4=&a!#4N2b!tU$5i2H3rp!$,`$HO2i2I3w!s5&I!wE$!u]0!uf:!ux:nFS7c!ty'?f5!$=&&f0Q56!ux%!#JI$6kO1Q6lQ!#Kn4!y]'O2S7d!#Kc&Q6oQ7d!yF&6pO2S7eO2i2J3ca!$3k$J!#;K%!uH$K5bufs!$&7$KO2i2L4bufp!s6$LO2i2M2w!s4%MO2i2N2w!#xh$N!#eq$O2O2i2O3rp!sz%OO2i2P3w!s5&PO2i2Q3tid!s5$QO2i2R2t!sw%RO2i2S2s!s4%S!{c'\!%8o%!#7~$fO2S7gO2S7hQ!z&'!ytAQ!yo,9f8Q7h!ypC!yb7Q!y],:Q!x}'!vT'!xofQ!xj,>!xj57e!t3&!wq-!wh'!w`'!wZ'!wT3!wM'!wF'!w?'!w9%!#jC&;O2S7i!vp$!vgG8f7Q7hQ7i!vh`9!vh~Ca1f=!vh~!vh+!#f>$g030:S7j!#6V%9!#6V2kQ1UO2O2S7l!zu1!vz57f6!vz+!#gC%!s~+;!s~3m!s~$S7nO2S7o!wO[8!wO~Ca1f<!wO~PQ5O!vq,!vh06f5!vh<:!vh3p!wh+qQ5O!vfY7!vf~Ca1f;!vfw!$A-&RO2S7rg031\S7s!ve-5f4!ve,7l!w6$r!v=W6!v=:S7tO2S7uO2S7v!vFg:!vFiS7wO2S7xO2S7yO2g0327!v3@!#zq&RQ7kg033hS7zQ7Tg035NS7{Q1?Q58Q5?O3S7|!y'$1!#R;'Q7h!#R8&S7}!sp'{Q7k!$7F-7QO2S7~O2S80Q!sM'!#{E,FQ1;!$6D/7Q!z;%!t'+Q4f!vW$hO2Q1qf9Q1RO2f7!#Oj'!$$,47kQ6KQ7~!#E9%6L!s2,7!#eH&1;Q8!u9%e!sY&7RO2Q6O!u6$!u3,3O6g0361S81f5Q7|!vt$7QS82!sZ$T!s;$f3O5O6!vk/Q!vf$Q!va%1G!%EQ$83!vi%84!vi4i!ud3i!#Kr$!sv+4VO2!sM$eQ!tX$84O2Q!tS-84!tSFHO1!tP&5!tP4Z!tP3Z!tP27SO2!sM$!tP'5!tP25!tP-0Q7g!{s$xQ1GQ27O1S86!$;2$1GQ3WO1S87O2S88!z|&!$#S~!$#S+ZQ10Q86O2S89!$9,,!$JU'!#WC$fO2O3S8:!sV'!tw$;O3S8!$#tT!ul$Q5\f1!s~$S8=!sv$O!$#{?!#8I%hO2S8>Q5aQ7g!v=`!$58~!$58+8!$9VH8:!$58W6EQ!$4|/\f2!vp&?!#^3$8?!$4|;Q!$4g38@!zg26E!zEfD!zEI8!#}I0!utJ1xQ8=Q28O!$?Q9hiO2!y\08>Q!u]4!#r>%392S8AQ1vf5!#6>%88O2!#jTD!s%~!s%~Q1QQ7O!#S%0!s$~!s$LS8BO4Q4p!#6x%Cg03:2Q1vQ7kf4f6Q1[!#:$'3dQ3eQ30Q3hO1S8CQ8B!$\|$!#X=06Q1[!#}BqdO2S8D!#{j+8CO2S8E!#}PFd!sS$!$/b2!thfs!tW$EQ8;!$RB%!s7%D!u&'eO2!$REFQ5tQ8CQ87O2Q5t!w&%O2S8F!#}r98CQ5]Q8BO1O2Q8FO2eO>!|`%Q!|[%4!#A648CO2O2Q!xX+g03;[S8GQ1;Q1qf:!#mI-!sn+6!#AH/!si3!#==$!#mt&f8!#A@$!sc+5!#AH,!tN%S8H!sf/!#59G!$<cFJQ8EO3Q5YQ!#;_'!$F$E!$^L$tf!uO%!#;d%!#<d$!#;a$3!#50,O1!#5%/!sc%8HQ5\Q7g!#=0%IO3Q8G!s?&!#5:&!v'&8Q2K!vX2Cf1Q8I!$ny$2129i2T3H!$dH%T!s+%!#6914;Q!#@Y'3OO1S8J!#q?'C!|ym8J!$/=$!$@[%;O2S8K!{+F8J!sS$!zq2!#?&%iO2S8LQ5aQ4;!$@&~!#>@$K!#>@HK!$@&T;!$@&%;!$@&&8M!ug28M!}s$N!w}4f!#Cy$!wum8K!uc$9!wbF4;!tJ$!ty3LQ!tv$!$RL^!wkW!yo$!#eJ+8OQ!$Yy-!scB!$SH,4D!#we'S8PO7!#Dkce!tTOe!u?,26O1S8Q!t\+!#B'H!yl%!u~&f0O2!y;%4DO2S8RO2Q5i!#|4$f1!z4$f1Q!t2$!#BW3!|q$1qf;!#]k$8SO2S8Tf2!#Bg1!su'Q7l!{+%7l!sw&e!zi1!$7o,!#7l'\f!~x%O2Q1TO4!$=h$g03<7S8UQ1T!#qg&q!#Xq$!#?2,=?S8V!#?5,!%CX&44Q1Tg03>dg03@JS8WQ1RQ1TQ46O4S8X!#??'4OO1Q5>Q4OQ8XO2S8Y!#Oy%!sA%g03@jS8Z!#:P%!t+/O5Q8YO3!$]j&7Kg03BKS8[Q1!%DT%1T!w=$!#sO'83O2S8\Q!$$+'8[Q5]Q1xg03BeS8]!s`,!sX&!$$$$!{4-^Q1TQ83!s?&!sw%_!$$Db!|2&Z!sy,`!~UC8\!$$G2S8a!v$+Q8[Q1TQ1W!uv%8!&0d$7O1S8bO2S8c!uy5Q8]!uQ&8_Q1WQ8b!uZ'!sX$d!uZd`!uZ-!sy$e!uZDc!uZ5f!#9V~[!#Cn+5[!#45&4!#TW$g!t|+!t$V8g!#:'/!#;D^!y0'S8h!#F?GgQ8`!#F?%!#Rl,!#;VG!$qR$44O2S8i!#4`'8iQ5l!s4%!sM%!zp%j!#F>&i!s7$!#<0%O2!#Hj4!t,/!#_4045!#_4+!s2%S8k!tG,k!tG25]Q1TO1S8lO2S8m!tO'kQ8l!tO0eg03CGS8nQ7kQ45Q8lO3eO=!#5a/!#G|&45!#5Z/Q!#5U$!tp%8X!#5U&Q!#H&$5{Q7p!sY&;!su06f0!sl$S8o!so4m!so-!#H5&!#sx&!w2$pg03E1S8q!t+$4O2!$Hj15Q8p!tr9p!tr/!$O,$!sI-g03FYS8rQ!#73'7nO4O2O2S8s!$O74!#8H-!#m>1<O!$+i0!#m;$!uK0G!#a[%8S!v:,!s~-f0!tF%t!t;<1qf<!#;9%u!t&2D!t&AQ!sW%Q8t!#bM-!sJ3!$vG&!#WA%TO2g03H@!s3$S!w:$!vH/8SO4g03I2!s3%!#B4$p-0Q!#B7mg03JY!s?7f3O6Q!#A:0!#@ND!#Di'!#@<Bi2U4__!$'8%U!uJ&5if1Q!#@6$jf1!#FZ%!#@#+!s+$Uf0!#<L-!w}+=!#s;&8vO2Q8v!&48$!#^Y,3!{7+8s!xn67o!x\'!|]+!{X'!%@L$V3Htc!sr$V!s+%!#Fk'!#?r7!$-_1!%kK/8w!tF$!sP%!#?{6!%Oe&2S8xO2S8y!#@',Q!#?~2!st$O5Q8xO3dQ8aQ!#:N~!#:N88w!#:N$z!#:N_z!#:NG!#9yIz!#9yb8wO2S8{!#8X+{!#8X'!#9n+{!#9n\!%bh,!t9%|!#9~+!s2%S8}!tL,}!tL,!#9k'}!#9k3Q!#9f$8|!#9f?8|!#9f<!z9-~!|^$90!#9q1!sd%!#5Y&!#9b7!sk,91!#6A-S92!#9m'!uk$93Q!#9h$!yX$!#9h293!#9h:!t/-!#9B$95!#9s6Q7r!sD%6!#9`-96!#8}&S97!#7L%96O2S98!~Y+!tI&!~Y%W3Hrd!x@$W!s+%!~Q93xQ!&1J71!$Gf7!%xg+99O1S9!%mI01S9;O1S9<!~}79<O2S9=!#Kz/!~u4!t\$O5Q9=!#Ku-Q!#Kp-W!#Kp1bO2S9>!#Hu9!#Kk18^!#I#%!#HteOQ5KQ!#HiD9>!#Hi39?!uP1W!#KE+b!uF&@!uF:!u3&!u<me!u<J@!u<5A!#7W~!#7W63xO2O3S9B!#7W^9B!#K#k!vT'S9C!#8+F9BQ8e!#8+_3xO2S9D!#6^'9D!#K#2!yS$!$x$&9D!s7$!#87b!tD%F!#87+!s2%S9G!tW,G!#K75WO1S9HO2S9I!t_'GQ9H!#8J79FQ9H!#8J<9FO2Q1W!#6T/W!t{&9<!ss&!#8?0!sY%!#K25WO4S9J!so4m!so-!#K21!uw%K!#8C%!zD$!#8C3K!tm9p!tm/!#882W!t-&9;!sI%S9L!#8@/L!#J?'!#8=%LO2!#8:+!t@%!#jW'!#83?1!%}39!&1T&!#7h-MQ!&13=!#8?4NO1S9O!#8?7OO2S9P!#8?@!t=$O5Q9PO3dQ9?Q!#3]~!#3]89M!#3]$Q!#3]_Q!#3]G!#30IQ!#30b9MO2S9!#dk+9R!}W+!~},R!~}h!t9%S!~}-!s2$S9T!tL,T!tL,!~j+T!~j<S!~jAS!~j>O!~j9S!~j/!~[9O!~[:!uU%U!~[&!yB$!~[4U!~[<O!~[ENO2S9V!~^%W!~^0W!~^3W!~^/U!~^N9NQ!&DT5!#C_,!s%,J!~p3!~G'XO1S9Y!~G8YO2S9Z!~GBN!~G&Z!~G~!~GBN!~G%[!~G`[!~Go[!~Gd!yU$\!|y,\!~G6\!~Gi!t9$]!~G-!s2$S9^!tL,^!~G6^!~G<]!~GA]!~G>Y!~G9]!~GEY!~G49V!~<'N!~<7V!~<<Y!~<E!#bC%S9_!~90_!~93_!~9/V!#=qS!&B\$S9`!#La'!sF&f2Q!#Z#@!sY,!#Z+'!#N57!sJ&!#N:/!#rL+9a!#N?L!s94!#NIiOO!#L3Ba!#L34bQ9?!#46~!#467`!#46$c!#46_c!#L6k!vW'S9d!#4cGcQ8O!#4c``O2S9e!#3=+e!#J]1!yo-f!#3M&e!s<,!#4xc!tN$g!#4x,!s2$S9h!ta,h!#L@5!{j&1S9iO2S9!#_7&9hQ9i!#588gQ9i!#58=gO2!s|+!#3h-!|1&!#]c&k!#5=2g!#LJ9!sq=!#]i2l!#@o+!v'$m!#5Y&`!#5Y6m!t%@!#]c%n!#5^5!sI&!#]h&oQ!#pJ32MQ1C!tY$BQ2RO2Q56O3O2S9p!#^-+q!#5|&pO2S9r!#6#+!tf-!#Lw[=Q1=Q9!&?0%S9!&oM-9t!#Am9!#Ay4!s%$!&BP+!s$5S9uO1S9v!#Aw7vO2S9w!#AwAt!#Aw%w!#Aw~!#Aw@t!#4g$x!#4g_x!#Awnx!#AwctO2S9y!~W,y!#Aw5y!#Awh!t9$z!#3},!s2$S9!#kv+9{!#Aw5{!#Aw;z!#Aw@z!#Aw=vO!#Aw7z!#AwD!s`+!#M@2!uU$|!#3O&t!#3O6|!#B&;!t^,!#B&;!#z{%S9}!#B&/}!#B&2}!#B&-|!#XuZ=Q!~j1~Q!&Ey+!#B4D~!}c%!#B/$!}c~!}c>~!}c$:0!}c_:0!}cn:0!}cd~O2S:1!|=+:1!}c5:1!}ci!t9$2!}c,!s2%S:3!tL,3!}c5:3!}c;:2!}c@:2!}c7!#>@%:4!}^2:2!}^>!#>&1:5!}Y,!uK$6!}Y'~!}Y6:6!tT5!#=x%:7!}T8!#=s%:8!}L/:8!#=U':9!}O&:8O2S::!}R+!t9&!}R4!$vL'!th1!u9%1!%=744Q2!&WO1S:;O2S:<!t-$S:=!t~/!$/v$O3i2X3ds!%Y5$XQ:<!~q9:;!~U&:;O1S:>!#=U6:>O2S:?!#=U@!so$O5Q:?!~p~!~pA:;!~p%@!~p`@!~po@!~pc!xW%A!}J,A!~p6A!~ph!t9%B!~p-!s2$S:C!tL,C!~p6C!~p<B!~pAB!#=U<:>!ss&!~u2B!#=UC!s`,!#=U':<!~o&!y7$!~o'!|D1!#==%!tF-!~g5:<!~g%D!~g0D!#=51:D!#=5,!}Y&!~a3O4Q5vg03K=!${6&4O2g03Lf!s6-Q7s!vV2!#3$5!s%7!&x|+!#3<2EO2S:F!w;%:8!'B}$!t->=Q!&lZ+S:GO2S:H!$+'$96O3!#3W9E!#?-N!sT$!#?-~!#?-D:E!#3<$I!#3<_I!#3<nI!#3<c!xW$J!}n,J!#3<5J!#3<h!t9$K!#3<,!s2$S:L!tL,L!#3<5L!#3<;K!#3<@K!#3<&!#>s4KO2Q:5f0Q:F!~P'E!#>A6!{h'!#>-+:8Q:9Q!#=R-F!#G~M:G!$>90!{ZBG!$=q~!$=qG:G!{Z%M!{Z`M!$=qm:M!$=qb!#4N$N!z4,N!z4+!$=q':N!$=qg!t9%O!{Z-!'<Z$:P!tL,P!tL,!$=q&:P!$=q::O!$=q?:OO!$=q%!$=N3!sA$92f0Q:H!{Z'G!{Z7!#7_&!$<A+96Q97Q!$;e,!sJ&!#:K4O3!#:&:4AO2S:Q!#^},9pO3!ve$!#:XB!&|D$!'Q,0:RO2S:S!#:?+S:T!ss;4CO2S:U!sR/V!tGM14Q3!'Kf1S:WO2S:X!#?z4!sk%7b!w{%S:YO3S:Z!t8H!t;$!%Qg3:[O2S:\!t8;38!t8']O3S:^O2S:_O2S:`O2!#4084A!#p#S!sY,!#<n+!#mD~!#mD:4A!#4:$a!#4:_a!#<nH!#loG:a!#lob!{}%b!~l,b!#;H+!#l_&:b!#l_a4!#Hy,!s2%S:c!tA,c!tA,!#5U'c!#l7:4B!#l7?4B!#l7/!#kw3!sF$9lf0Q:Q!#44%!xE$!#443!#30/!#jo+9oQ9qQ!#ip,!sO/!#SF4sQ:TQ:`!#<{9R!#EWOR!#EW~!#EWHR!{g%d!{g`d!#EWnd!#EWcRO2S:!#uX+:e!#EW5e!#EWh!t9$f!#<{,!s2$S:g!tL,g!#EW5g!#EW;f!#EW@f!#EW<f!#EW'S!#<{&R!{m7S!#EWES!#EW87sQ:VQ:_!#8V9C!{cO!sT$!{c~!{cF4C!{c%!#}~_:h!{coh!{cc!#@$$!$oN+:i!{c6i!{ch!t9%j!{c-!s2$S:!$oS+:k!{c6k!{c<j!{cAj!{c=j!{c+!$>L&!xK$!{c4U!{cFU!{c=ZQ:^!#8H9W!{c&7bO1S:l!#cR7lO2S:m!#cRAW!{~%:m!#8c~!#8c@W!{~%n!{~`n!{~on!#8ccWO2S:o!zX,o!{~6o!#8ch!t9$p!{~-!s2$S:q!tL,q!{~6q!{~<p!{~Ap!#cR=!ss'!|>2p!#cRD!s`+!#cR+X!#9O&W!|j7X!tS9p!tS/!}&&YQ!#cL-Y!#cL2Y!#cL-X!#X[N!'<U$9!}4739O2S:r!}4B[!}4&r!}4~!}4B[!}4%s!}4`s!}4os!}4d[O2S:t!{f,t!}46t!}4i!t9$u!}4-!s2$S:v!tL,v!}46v!}4<u!}4Au!}4=39!}49u!}4D!s`,!}4,\!}4'[!}47\!}4;!tS-!}4&]!}40]!}43]!}4/\!}48O4!s$%!#Z9:5tQ38!#l;/2S!#W#+wO2S:xO2S:y!$qE4!#Wq'2{O1S:z!u3%S:{!#Zy<!t<+3RO1S:|O2S:}O2S:~!v26O!su$;0O3S;1!sxE;O1S;!sX$3O2S;4!sx%!se%5!seA8bO2S;6O2S;7!#?]%8O3S;8!sZ>3^O2S;9O2S;:!sZ/;O2S;<O2S;=!#Y}::x!#g/%:zO1S;!#|<7;>O2S;?O2S;@!#5]?x!#gM$;?!#gM~!#gM:!s/%!$mm$8O2S;A!#5q&wO2S;BO3O3S;C!#5v^;C!#gfm;C!#gfcxO2S;!$mS+;!$mS+!#gf';D!#gfh!t9$E!#5v+!s2%S;F!tL,F!tL,!#gf&;F!#gf:;E!#gf?;EO!$~Y;;!#{8%S;G!#5y1!s\%!$~Q?;!#|[1S;Hf0Q:y!#5|&!$ly6!#3w6!#5|$!tY,I!#6#+{!#6#/{!$0D';J!#6&&{O2S;K!#6,+y!#i<7Q7sQ;1Q;=!}p:}Q1WQ2e!%1/7eO2S;LO2S;M!}h@}!#@G$;L!#@G~!#@G:!{m%!}]+|O2S;N!}]%O!}]`O!#@Um;O!#@Uc}O2S;!#pw+;P!#@U4;P!#@Uh!t9$Q!}]-!s2$S;!$mN+;R!#@U4;R!#@U:;Q!#@U?;Q!#@U<!'7&$O2S;S!}]3Q!#@XC!sc'!}],Tf0Q:~!}]'}!}]7~!#@[:!tY,U!}]+;0!}]/;0!}],V!}]&;0O2S;W!}],~!#U9;;5Q;!$9e9;3!}]+!}BA!sO$!}B~!}BO!#@J$X!}B%Y!}B`Y!}BoY!}Bc!#Bn$Z!{t,Z!}B6Z!}Bh!t9%[!}B-!s2$S;!$lI+;\!}B6\!}B<[!}BA[!}B'!}#5[O2Q!|P$;4!|P&;3!|P6!#F#'!|50;VQ!{l-!sJ&!{l88Q;;!{l:6!#fdN!sT$!#fd~!#fd?!{q'8e!{f%]!{f`]!{fo]!{fd6O2S;!$r=+;^!{f6^!{fi!t9$_!{f-!s2$S;`!tL,`!{f6`!{f<_!{fA_!#fg;!sA$:5f0Q;7!{f'6!{f7!#N0&!#fg=!sJ&!#\HH;9!{]P9!{]~!{]L!#MY%^O2S;a!{h%b!{h`b!{hob!{hd9O2S;!$#\+;c!{h6c!{hi!t9$d!{h-!s2$S;!#y\+;e!{h6e!{h<d!{hAd!{h=d!{h+:!{h'9!{h7:!{hF:Q!#Z|>ONQ7sQ6qQ7y!'#6$7sQ6sQ7x!'mx+vQ7vQ7wQ7sQ7_Q7uQ4fQ!'0=%!$V%%7tQ7r!&QN,!&I$'5Q7bQ7r!&I%+!sN$!#\>;7b!#UU%fO2S;g!#O-$!#[\A7b!#KR%hO2S;iQ!#YG,j!s]A!#Am$kO2S;l!s]/m!s]A!#[9$nO2S;o!s]/p!sZ>!}V%qO2S;r!sZ/sO2S;tO2S;u!#[9:;fQ1TQ;>f2Q!#Zn@!sO$!#Zn~!#ZnJ7!v?$vQ!#Zc&w!#4>_w!#Zcnw!#Zcb!zX%x!~p,x!~p+!#Zc+x!#Zcg!t9%y!#4>,!s2$S;z!tL,z!tL,!#Zc'z!#Zc;y!#Zc@y!#Zc&!#ZH4yO2Q;Hf0Q;g!#4>&f!#4>6!}i&!#YV0;JQ!#Y5,!sJ&!#Eh7jQ;u!{l:h!#=1Oh!#=1~!#=1HvQ!#Xl&{!{f`{!#<~n{!#<~chO2S;|!z@,|!#<~5|!#<~h!t9$}!{f-!s2$S;~!tL,~!#<~5~!#<~;}!#<~@}!#<~<}!#<~'i!{f'h!{f7i!#<~Ei!#NP<mQ;t!{f:k!{fPk!{f~!{fM!#W8$<!$uW_<!$uWn<!$uWc;kO2S<!$uW+<!$uW5<!$uWh!t9%!$uW,!s2%S<!$uW+<!$uW5<!$uW;<!$uW@<2!{f<!sA$!{f%l!{f'k!{f7l!{fFl!{f=pQ;s!{f:n!{fPn!{f~!{fL!#W8%<4!{f`4!{fo4!{fdnO2S<5!z@,5!{f65!{fi!t9$6!{f-!s2$S<7!tL,7!{f67!{f<6!{fA6!{f=6!{f+o!{f'n!{f7o!{fFoQ!#W8Mq!{]Pq!#8E~!#8EK!#W,$<8!{]`8!{]o8!{]dqO2S<9!z7,9!{]69!{]i!t9$:!{]-!s2$S<;!tL,;!{]6;!{]<:!{]A:!{]=:!{]+r!{]'q!{]7r!{]FrQ!#W,?!s$%3!s624i2Y4Kti!%{N$YO7g03NOQ58!'V50!{K~!{K%!&@a+!sS@!&@J$ZQ!&L|%3O1S<<!&L|,!z,F8O2Q5jQ58Q!s`$!yZ2O3O6!+M99Q4~Q7UO!+M46Q5:O3epB012!#v5$4!s+$!#Z1$!+Ih$7!+I|&i2Z2P!&[+$Zi2[3HL!tO%[i2\5vals!s5%\!sn/i2]1!+N5$]i2^1!+N$$^!'A;+6vg03P8!']X0!'A3,7Cf1g03Qd!']z1!+Ot33!ua%g03SP!'^N2f2!ul7!&n;3!s+%1eOP!t''HQ53!v='!v7/]!u=%O2i2_4STEP!uo$_i2`3Hhi!s3$`i2a3Hlo!s3$a!v11b2P!+Pi$bi2c2HL!s2$ci2d3H!,C#%d!t5/i2e4vals!s4$!t[%2o").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Variables (tid : Z) (R : bvmap 5 word) (M : word -> option byte).
  Hypothesis Rsp : getr R 2 = Z_to_bv 64 (bv_unsigned sp0 - 128).
  Hypothesis Rgp : getr R 3 = Z_to_bv 64 0x10800.
  Hypothesis Rtp : getr R 4 = Z_to_bv 64 0x72fb0.
  Hypothesis Mstack : stack_writable M sp0.
  Hypothesis Mimg : Forall (fun iv => img_clear M (fst iv) (snd iv)) lf_ivs.
  Hypothesis Mtid : cell M 0x72f08 4 tid.
  Hypothesis Htid : (0 < tid < 2 ^ 22)%Z.
  Variable cw : Z.                           (* [comment removed for export] *)
  Hypothesis Mgot : cell M 0x21c30 8 0x93218.
  Hypothesis Mcanary : cell M 0x93218 8 cw.
  Hypothesis Mnl : cell M 0x9323b 1 0.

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
    ltac2:(KReplay.run1z (kr_t_S9LfOom ()) [] "#$oEp%1p%2p%3p'2p,4SPlog00IoS10g005`S11g001oS12Q!s%|g003eS13Q!s%Lg002TS14O1O1S15O1!s${g00JKS16g001QS17!u67!tT&8!s,%9O1S1:O1S1;O1S1<p,3sp0O2S1=O!w%%hiQ10Q1=Q11!v9D!s%~!tn%>O1!s$t2g03U=p,1Eg00=DS1?p,1Rg006>S1@g02]gS1Af0g007=S1BQ!s%~Bg007\S1CO!wd$DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO2S1cQ1@Q1cg005FS1dg000nS1eQ1<O1S1fg0361S1g!vi%3W0S1hQ1eQ17!{y$!zF,iO1S1jO1S1kf1g03WLS1lg035NS1mQ1jg00^cS1ng01_NS1oO3S1pO4O2g01iPS1qp,1EQ1hg010iS1rf1Q1?g00]=S1sQ1nO1O4O2O3i202HipB1120f1Q1AQ1CQ1b!sn$;dS1tQ!u'$0:S1u!sy%HO2O2Q1dQ1fQ!u?%Q1hQ1k!s_$lQ!tT%Q!tO+Q1r!s@$?Q!tF0epB0120!vL$@!tE$Bf0O1!tI$!t'8Bf1O1!t/<!sD&!t32!uM&0!t-%Q1C!t/+t!t/$!uH&I!uH<!sZ'!tD;!sE&!uRE!uU&O1S1v!uZ>!u?&O1S1w!tD<w!u^AD!x,&0WHS1x!x,$0U?S1yQ1<g021`!#4c&>O1O2S1zO2S1{!t[$dQ1ff0g03Y7g0145S1|!vC+CO2S1}Q!sm&0`g!sg$S1~O2S20O3S21O3i211b!ut$1Q!tJ&3Y_S22Q1}Q20O2!t5+Q1{f0O3!sR%g03[@S23Q1e!xs%ef1O1g026V!sT$ef2O1f1f0O3Q!|b%0S24Q16f3f!x%$6f3f1O2O3S25pB1000Q1dQ!sI%2f1!sI%2f0O2!sh$Q1ef3O1!sA$3!sV%S26Q25!sB&4O1!t$$!sB&g03[^f2!tO%f0n20010!s#$12!s-%0i222b2!uD$2i232b1!s2$3i241n!s1$4Q!uV3Q26!x#$2!s+$!x3%4f0Q1<Q1{!w/'2:8S27!wy$6Q1<!vc$S28O2S29O2S2:Q1xQ24g03\BS2;!sc$zO2S2<!uu$dQ!sy%!sb%:O2S2=O3i251z!td$5!se%Q!s`%29O2!s]+Q2<!wh+!sM1!xb%>!sP/!sg'7Q1=f!tq$?!zW%!sc,g02=FS2@Q1zg027MS2A!#<&&!#5J$2B!s6$;!zU$2CO2S2D!u;/!t1-Q2>O2S2EO2S2F!tr3@Q2EQ2C!uA0D!uA,S2G!sP,1~!sP$S2H!sS/!sj$?!s@$!t'6!wT%~O2!sa&IQ2GQ1t!sE$IO2!sJ,2H!sJ&g03\hQ1~!s;$CO3O6Q2>g03]OS2JQ1~O1O6Q2FQ2JQ2E!s3%<Q2JQ1z!s3%8g03_8S2K!wD'O6Q2=Q!s6%29!s6$!xQ%1{O2!s>&1zO2O6O4i262H1pB2126!}2+Q22!#@a$!yg$O3eQ!}<$_g!}_'O6!#4J'mQ1jQ2BQ1oO3O2S2Lp,3RspO!st'2L!#4O%g012OQ1|g00_A!#5q%s!uU%3!t3%!#5K6D!#5?;D!#6XHvO1S2M!#6T?wO1S2N!t7;2N!#6P@E!t&$p,3Rgp!t02!v:$11Q13!{+&!vD&!t/+s!#DNH3Q19O!#Bl?!v];E!v]<E!v]H2MO1S2O!v]?2NO1S2P!v]<P!v]AF!v]+t!v]<8!vXG3!#AZ&!#Jg12!s+'2Q!#JdI!vl<F!vl<F!vlIOO1S2Q!vl@PO1S2R!vl<R!vlAG!#@P6M!#@P;G!uG<G!uGIQO1S2S!uG@RO1S2T!uG<T!uGAH!uG7N!uG<H!uG<H!uGISO1S2U!uG@TO1S2V!uG<V!uGAI!uG7O!uG<I!uG<I!uGIUO1S2W!uG@VO1S2X!uG<X!uGAJ!uG7P!uG<J!uG<J!uGIWO1S2Y!uG@XO1S2Z!uG<Z!uGAK!uG7Q!uG<K!uG<K!uGIYO1S2[!uG@ZO1S2\!uG<\!uGAL!uG7R!uG<L!uG<L!uGI[O1S2]!uG@\O1S2^!uG<^!uGAM!uG7S!uG<M!uG<M!uGI]O1S2_!uG@^O1S2`!uG<`!uGAN!uG7T!uG<!#@:;1N!uGI_O1S2a!uG@`O1S2b!uG<b!uGAO!uG7U!uG<O!uG<O!uGIaO1S2c!uG@bO1S2d!uG<d!uGAP!uG7V!uG<!#AE;1P!uGIcO1S2e!uG@dO1S2f!uG<f!uGAQ!uG7W!uG<Q!uG<Q!uGIeO1S2g!uG@fO1S2h!uG<h!uGAR!uG7X!uG<!#BA;1R!uGIgO1S2i!uG@hO1S2j!uG<j!uGAS!uG7Y!uG<S!uG<S!uGIiO1S2k!uG@jO1S2l!uG<l!uGAT!uG7Z!uG<!#Db;1T!uGIkO1S2m!uG@lO1S2n!uG<n!uGAU!uG7[!uG<U!uG<U!uGImO1S2o!uG@nO1S2p!uG<p!uGAV!uG7\!uG<!#G';1V!uGIoO1S2q!uG@pO1S2r!uG<r!uGAW!uG7]!uG<W!uG<W!uGIqO1S2s!uG@rO1S2t!uG<t!uGAX!uG7^!uG<!#IL;1X!uGIsO1S2u!uG@tO1S2v!uG<v!uGAY!uG7_!uG<Y!uG<Y!uGIuO1S2w!uG@vO1S2x!uG<x!uGAZ!uG7`!uG<!#Km;1Z!uGIwO1S2y!uG@xO1S2z!uG<z!uGA[!uG7a!uG<[!uG<[!uGIyO1S2{!uG@zO1S2|!uG<|!uGA\!uG7b!uG<!#N6;1\!uGI{O1S2}!uG@|O1S2~!uG<~!uGA]!uG7BQ1bO1S30!uO<]!uO<]!uOI}O1S3!#w<>Q2~O1S32!t7;32!uOA^!uO930O1S33!uO<!#Pg;1^!uOH31O1S34!uO?32O1S35!uO<5!uOA_!uO:3O1S36!uO<_!uO<_!uOI4O1S37!uO@5O1S38!uO<8!uOA`!uO:6O1S39!uO<!#S@;1`!uOI7O1S3:!uO@8O1S3;!uO<;!uOAa!uO:9O1!uL<a!uL<a!uL@!uI%:!$#v%g03aJ!s;';O1S3<!s>&271S3=Q27!s%~27g022=S3>!$%{$1!#o1$2!s0~!s0~!s0~!s0M:O1S3?O2S3@g02^jQ1@Q24Q1AQ3>Q3=g02_OQ3<Q24Q27f0!sd,i271x!y>$7S3AQ!s%~AQ!x^%O1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1g03b1S3a!~h&24!vd$B!vd$>Q3Ag03bVS3bQ3;Q3`Q!sO=Q3bQ38Q3_!sJC5Q3^!sJC2Q3]!sJB2~Q3\!sJC|Q3[!sJCzQ3Z!sJCxQ3Y!sJCvQ3X!sJCtQ3W!sJCrQ3V!sJCpQ3U!sJCnQ3T!sJClQ3S!sJCjQ3R!sJChQ3Q!sJCfQ3P!sJCdQ3O!sJCbQ3N!sJC`Q3M!sJC^Q3L!sJC\Q3K!sJCZQ3J!sJCXQ3I!sJCVQ3H!sJCTQ3G!sJCRQ3F!sJCPQ3E!sJCNQ3D!sJB1wQ3C!sJC!$>7$3B!sNAf1!#6+%Q!$1^$!#69%2O<!s$aQ1bQ3?!s{'?O2O<f0O4Q3@g03c:f2O1Q10Q1nQ3>f2O!$G{$c_Q!$5A%!$%/$i!$$c$S3cO2Q3=Q1nQ2BO2!s_'!s<-AQ2B!s7$S3dO2!$:;$!$;5&0!s^'S3eg01_jS3fg03dG!sZ%!$;0$!$:I$82HapB0128Q3eQ3f!t8'!sz/128g02<U!$>k&9O1S3g!td+1=!to,!s<,2@Q1=!s7$!tl1p-0Q24g00geg01`FS3hO1g000NQ!s0%3dkS3i!vc$i!sP$1a2Q24f1O2f1g024JS3jQ24O1O4f1Q!s2+g01aP!s2$g02=fS3kg01bRS3l!s;&1c=S3mg01c\S3nQ3ng01d<S3og01anS3pQ!sQ&Q3mQ!sG$Q!sB$d\S3q!$:S$1=S3r!yi$nO2g01ejg01eG!s8$8O2S3s!tV$fQS3tO7g02>JS3uQ3nO1Q3k!t-7Q!tE9Q!t@'9US3v!v'$!s+~!s+~24Q3sQ!vS&!#AP&S3wO3Q!s'~!s'bg025L!u'&!~$$4Q3tO7Q!x9&g03JY!w|7f3O6O8O8g01g1!sG,o!yB$gSf0f2Q1tg01;DS3xg01B:S3yO2Q1dQ!s6$hEf0f2O2Q3yO3dg01i1!vW$nf1O3O4i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!$EU$<i2=4__p!s4%=!}=%!}b%f0!#3]$!#K3T!s%Pf!#KV~!#KV~!#KV~!#KVP3?O2f3!#6M/B112<!s+$=f0!#SS9!s%~Bf7!$<L?!s$FS3!#cs;3!#cs4Q3>f7O1f4f5O4i2>7__arith!{Y$>i2?6__sat3!s6$?i2@!s6%4!s6$@i2A!s6%5!s6$Ai2B4cstr!s4$Bi2C3Hi0!s3$C!#U8$i2D1i!s1$Df0O1n0112401020111124!sA$4!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA/f0O!#:5$0!s+$DO4i2E2H!}?%Ei2F1H!s1$Fo").
Qed.

  Lemma know_okOOM : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E M knLF0.
  Proof.
    pose proof SPlo. pose proof SPhi.
    apply (know_okLF sp0 BL Hvsp sp0 tid R M cw Mstack Mimg Mtid Htid Mgot Mcanary Mnl); lia.
  Qed.

  Theorem ref_oom_tail : forall pc : Z, (pc = 0x14b34 \/ pc = 0x14b74)%Z ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 pc) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_die msg_oom (m_fs model)).
  Proof.
    intros pc Hpc.
    eapply (oom_sym pc valsOOM R M Hpc valsOOM_len eq_refl regs_okOOM know_okOOM).
  Qed.
End OomTail.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

