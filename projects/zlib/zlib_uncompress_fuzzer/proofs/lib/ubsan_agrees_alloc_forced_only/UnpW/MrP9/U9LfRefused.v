(* reloc-zl14c *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Memory Require CopyTargetUWindow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Prelude Instr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require PropExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX RefMemcpyLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require SymDriveH4. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9LibStdioCall.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require LiaFast.
From Stdlib Require ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require PropExec CatExec CatSim SeqExec StoreOk ShapeAlg Nodes Hoare Frame SpecConsts MmapSim AllocSim FileSim AgentLib SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX SymDriveH4 Spec ShapeLaws LibWritev. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9ExitBase U9StdioDefs U9Exit U9LibStdioCall. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RefMemcpyLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9MemcpyBase U9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require LibTail. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9ReadBase U9World.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require U9LfReadErr_defs U9LfReadErr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require Import U9LfBase.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9LfRefused () := KReplay.lz_vm "#%AtI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option00!sH25Logic2eq!s@4!sb,3nat00C!t%<lengthK!se@2!sEA1C89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only6SymRun7vals_evC9!t/s=SymExec2Sound4SX2S7regs_okC;!t;s4UnpW4MrP9;U9LfReadErr>S0!s0&_tail3ENV!tI~!tI'fused!tI$!s0$_defs4srH0!w&~!w&-know_ok!|J;?!s<23Run<run_segmentsC:!tts5WorldQTgtO_!sk9_!sg$1M?loaded!tZ,!{]uRunCtx6rc_inp!t-|5rc_s!t,~rc_mb!{2~!{2@knH0C56Stdlib6ZArith6BinInt1Z2le!#8m=Z02C!#9V?;bv_unsignedK!#:H@2I!|^t8!|^'3SX26kentry00K!t6~!t6-1!t6~3SX25saddr!t5~!t5%4expr01!xs@!tR~!tR-2!tR@3!tR~!tR,3K!#@R?5Instr5aluop!v4~!v4%!z#'5!t6~!t6/6!t6~!t6/7!t6~!t6/4!#4?A!#C+u8SymDrive6rz_run!#=3t!#8A+@!#Ap,!#87$FUEL!t@~!t@55STOPS!u[~!u[6scr!#80~3SX29sym_state01I!#3|~!#3|&0!#;a~SX26s!#;a~!#;a,!t6&!vT~!vT$8sidecond!uH~!uH%7scripts!#QB=4bool00!#3SuPropExec7seg_rom!#4^vhapeAlg6t_exit!t0u4Spec9exit_code!#LUJ5State4m_fsK!#U9:!wY>prod!|d~!|d%!#3,,!t9~!t9$!zE+0K!ujA1C!}0~!}0$ym_execK!{uA!tV~!tV$5carry!t3~!t3$s_log!u`,5Lists7ListDef6Foral!uax!#U~58sc_denot!uj~!#7i$_regs!uJ~!uJ,9mem!uK%K!#50|8realizes!#IR<!#YZ66config!#DSw!#7~&4mkst!t-~3fx0!#Tm@7Z_to_bv!#9P~t_em!#9P{1W!uWA6bv_and!{5u4UnpW6U9Exit:ref_exit_Z!u]u9!#Jq&X8know_nth!#\7~!#\7=3knHC4!#\6%!#5b$4List9nth_error!#3<~!#3<+!#OE$_ok!#>X9x!#>X3!s@,!#m,,!#Vb5!#me83an!#?3w!w;$;U9StdioDefs;!#A]%mmon00!#AaP8m_halt!#_l=!#pB&2!t#Q9m_vm_lazy!vs9or00!|mz:!|m%Base:file_clean!wO~!wO'>stdout_pending00I!vQP7FdE!#N-$!w1Rfd_lookup!s^Q5m_fds!xgD1K!u<Y1!t\Q@m_channel_reader!#hJ;3subK!}$<!#_Eu!}$A1C!tZ78eq_ind_r!#BW~SX26e!#Ce~!#Ce+r_getK!#~sC1!w_84True!#IS~!ts%a!v%%!yN<add!tQ~!tQ%_base!#K#~SX25a_off!#>r~>!yl%_add_li!#EC~4getr!$%-|reg_valI!zT=0I!#@&&9micromega:ZM!s1';!y[%!tc$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#X3<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PE!#sQ%!stB3Op203!spE!$04<!ur%!t[F4!v|<8B!uJ&C!yM@CZ!sT$Checker_sound!sXA=!sX0C!ya<4fi!#K_v!$,:6u_small!xyF5!x'I5!w@E7!$#Y=!#8%=pow!#?UJ>Riscv!sE+8store_ok!#6N~<kwr_!t7'!#3K?!z[F3!u}<6of_nat!#?w76!#?w$!woI!#We~3rdn!wrZ@word_to_le_bytes!#w1}9kread_rdn!$#$~!$#$'7!#dHA2!ua~5!ua$!#3y5;ZifyClasses;rew_iff_rev!#<=2Peano2le!#:47!sk/5mkrel!z~34Znat5Nat2Z6inj_le!#56~!#56'4flat!~T~X;!#Eg$_lit0!#DA~SX27ext_val!t5~3SX22ev!#^w@C!#aP%_!$7G,!#Cd{=!uk&_zx_id!#:EE3K!#W2:1C!#PD~!#PD$5atx_U!t7~!t70R!#]I=N0!#f_A5bv_eq!#f]}4t_eq!#XmP5event!#{xw!#lc't_eq_sym!#fw~it?!#iR$_nil_exitI!uH~!#o,'!#40~3SX24s_pc!$MN~!$MN@F0!$Ff~!$Ff@F0!$4:~!tJ/5SUF16!t<~!t<09suf16_img!#n^~8kimg_rdn!#n^~!#n^@F!#ajy<U9MemcpyBase3mcH01!#I2<to_na!#LQ=max!#IO77iff_sym!#B4=7inj_iff!#B|Dapp!sK68ZifyInst@!#K#$_!tz%_eq!t}<8max_specK!#RT?!#YU/2!#KcC5Psatz06!sOK4!#Md=3Pol!#VtE!sp&2!u>N!#Y3F6I!z1~!z10!#>%A4BvWf!#OU}5v_ad!#D2u7LibTail7vadd_wZ!t0}6ed_var!t/~e!#e<y!t//!#isw!z1$8!z1':ref_m!s1$!uBu5Hoare;ret_ok_even!#Amt6CatSim6msteps!#EAv7CatExec6w!#Wfy<Ref!wT%Lib5keeps!#GW}9rz_!vK%!#>`~@regs_after_!uH|!t;&8blobs_ev!wa~yLib;callee_kept!#S#{:sr_vars_l!#X6~X?!uB-_no!$M3~3SX23env!#|d3!$ua,app!y7~9junk_val!zD~e?sr!{V&call_j!uc,!$D;03map!#O>~SX24ridx!#Hi~!#Hi=5logM5!#O?~!#O?@G0!}Q|;carry!xS%!}R~X:flat_intro!#e'~!#e''8log_flat!w|~!w|07!s-&=!#?_$5!$Ku%!vq~<env_app_know!#7b|kn!#7b'!#5A03Nat3!#Gzw!#<a,!#5<'_!%,o$!$B`6:!sA%_!#6ow!tZ,=!%,S%!w:$lC!#n:8t!#mkC!zP~!zP97rf_segG!#6;~!#6;>srR!#]0~P98U9LfBase5knL!#^C~!#^C1PRE14!#^C~!#^C/pre14_img!#]6~!#]6@B!#<n~!#<nB1!#<n~!#<n@C0!#9<~!#9<=1!#9<%!#38~!#38<C".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.fx0.

(* [comment removed for export] *)
Module S0Refused_defs.
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefMemcpyLib OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9MainEntry OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.U9LfReadErr_defs.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LiaFast.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import ListNotations. Import SX2. Import SX2S.

(* [comment removed for export] *)
Definition KEPT_RF : list nat := [2; 3; 4]%nat.
Definition srRF0 : list expr := Eval vm_compute in sr_after_call_j srRE_base KEPT_RF 6.

(* [comment removed for export] *)
Definition ssB0 : sym_state := SS 0x14b40 srRF0 [] knLF0 39.
Definition rB {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssB0.
Definition srB {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rB)).
Definition knB {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rB knLF0.
(* [comment removed for export] *)
Definition logM1 : list sentry :=
  [SE (SA (EVar 0) (-548)) 2 (ELit 8253);
   SE (SA (EVar 0) (-552)) 4 (ELit 1042314357);
   SE (SA (EVar 0) (-560)) 8 (ELit 8101528366825958499)].
Definition knC0 {RCa1 : RunCtx}  : list kentry := Eval vm_compute in fst (fst (carry logM1 knB [])).
Definition srC0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sr_after_call_j srB KEPT_MC 39.

(* [comment removed for export] *)
Definition ssC0 {RCa1 : RunCtx}  : sym_state := SS 0x1c508 srC0 [] knC0 71.
Definition rC {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssC0.
Definition srC {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rC)).
Definition knC {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rC knC0.
Definition srD0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sr_after_call_j srC KEPT_MC 71.

(* [comment removed for export] *)
Definition ssD0 {RCa1 : RunCtx}  : sym_state := SS 0x1c508 srD0 [] knC 103.
Definition rD {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssD0.
Definition srD {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rD)).
Definition knD {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rD knC.
Definition srE0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sr_after_call_j srD KEPT_MC 103.

(* [comment removed for export] *)
Definition ssE0 {RCa1 : RunCtx}  : sym_state := SS 0x1c508 srE0 [] knD 135.
Definition rE {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssE0.
Definition srE {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rE)).
Definition knE {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rE knD.
(* [comment removed for export] *)
Definition logM4 : list sentry := [SE (SA (EVar 0) (-546)) 8 (ELit 3762256352692483894)].
Definition knF0 {RCa1 : RunCtx}  : list kentry := Eval vm_compute in fst (fst (carry logM4 knE [])).
Definition srF0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sr_after_call_j srE KEPT_MC 135.

(* [comment removed for export] *)
Definition ssF0 {RCa1 : RunCtx}  : sym_state := SS 0x1c508 srF0 [] knF0 167.
Definition rF {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssF0.
Definition srF {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rF)).
Definition knF {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rF knF0.
Definition logM5 : list sentry :=
  [SE (SA (EVar 0) (-530)) 8 (ELit 748834984615634290);
   SE (SA (EVar 0) (-538)) 8 (ELit 2318354787771965984)].
Definition knG0 {RCa1 : RunCtx}  : list kentry := Eval vm_compute in fst (fst (carry logM5 knF [])).
Definition srG0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sr_after_call_j srF KEPT_MC 167.

(* [comment removed for export] *)
Definition ssG0 {RCa1 : RunCtx}  : sym_state := SS 0x1c508 srG0 [] knG0 199.
Definition rG {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssG0.
Definition srG {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rG)).
Definition knG {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rG knG0.
Definition scRF {RCa1 : RunCtx}  : stdio_res := Eval vm_compute in
  match stdio_call 199 srG knG with Some r => r | None => SCR_ 0 0 0 (ELit 0) (ELit 0) (ELit 0) (ELit 0) (ELit 0) (ELit 0) (ELit 0) [] [] end.
Definition srH0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sc_sr scRF.
Definition knH0 {RCa1 : RunCtx}  : list kentry := Eval vm_compute in sc_kn scRF.

(* [comment removed for export] *)
Definition ssH0 {RCa1 : RunCtx}  : sym_state := SS (sc_ret scRF) srH0 [] knH0 231.
Definition rH {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssH0.
Definition srH {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rH)).
Definition knH {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rH knH0.

Lemma itinerary_rf {RCa1 : RunCtx}  :
  (s_pc (fst (fst rB)), snd (fst rB)) = (0x21450%Z, [])
  /\ (s_pc (fst (fst rC)), snd (fst rC)) = (0x21450%Z, [])
  /\ (s_pc (fst (fst rD)), snd (fst rD)) = (0x21450%Z, [])
  /\ (s_pc (fst (fst rE)), snd (fst rE)) = (0x21450%Z, [])
  /\ (s_pc (fst (fst rF)), snd (fst rF)) = (0x21450%Z, [])
  /\ (s_pc (fst (fst rG)), snd (fst rG)) = (0x1c858%Z, [])
  /\ stdio_call 199 srG knG = Some scRF
  /\ (sc_ret scRF, sc_f scRF, sc_fd scRF) = (0x1cbb8%Z, 0x23f10%Z, 2%Z)
  /\ (sc_wb scRF, sc_wp scRF, sc_l scRF) = (EAlu ALU_ADD (EVar 0) (ELit (-560)), EAlu ALU_ADD (EVar 0) (ELit (-522)), ELit 0)
  /\ (s_pc (fst (fst rH)), snd (fst rH)) = (0x1a388%Z, []).
Proof. (* [comment removed for export] *)
  repeat apply conj; lazymatch goal with |- @eq ?T ?x ?y => vm_cast_no_check (@eq_refl T y) end.
Qed.
End S0Refused_defs.

(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Strings.String.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SpecConsts OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.MmapSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.AllocSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.FileSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9ExitBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9Exit OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefMemcpyLib OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9MemcpyBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9MainEntry OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibTail OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9ReadBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U9World OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.U9LfReadErr_defs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.U9LfReadErr.S0ReadErr_tail OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.U9LfReadErr.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LiaFast.
Import S0Refused_defs.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Definition PRE14 : list byte := s2b "cli: input >= "%string.
Definition DIG8 : list byte := s2b "67108864"%string.
Definition SUF16 : list byte := s2b " bytes, refused"%string ++ [Z_to_bv 8 10].

Lemma msg_refused_split : msg_refused = PRE14 ++ DIG8 ++ SUF16.
Proof. reflexivity. Qed.

Lemma PRE14_words :
  word_to_le_bytes 8 (Z_to_bv 64 8101528366825958499) ++ word_to_le_bytes 4 (Z_to_bv 64 1042314357)
  ++ word_to_le_bytes 2 (Z_to_bv 64 8253) = PRE14.
Proof. vm_compute. repeat (apply (f_equal2 cons); [apply bv_eq; reflexivity|]). reflexivity. Qed.
Lemma DIG8_word : word_to_le_bytes 8 (Z_to_bv 64 3762256352692483894) = DIG8.
Proof. vm_compute. repeat (apply (f_equal2 cons); [apply bv_eq; reflexivity|]). reflexivity. Qed.
Lemma DIG8_bytes :
  word_to_le_bytes 1 (Z_to_bv 64 54) ++ word_to_le_bytes 1 (Z_to_bv 64 55) ++ word_to_le_bytes 1 (Z_to_bv 64 49)
  ++ word_to_le_bytes 1 (Z_to_bv 64 48) ++ word_to_le_bytes 1 (Z_to_bv 64 56) ++ word_to_le_bytes 1 (Z_to_bv 64 56)
  ++ word_to_le_bytes 1 (Z_to_bv 64 54) ++ word_to_le_bytes 1 (Z_to_bv 64 52) = DIG8.
Proof. vm_compute. repeat (apply (f_equal2 cons); [apply bv_eq; reflexivity|]). reflexivity. Qed.
Lemma SUF16_words :
  word_to_le_bytes 8 (Z_to_bv 64 2318354787771965984) ++ word_to_le_bytes 8 (Z_to_bv 64 748834984615634290) = SUF16.
Proof. vm_compute. repeat (apply (f_equal2 cons); [apply bv_eq; reflexivity|]). reflexivity. Qed.
Lemma pre14_img {RCa1 : RunCtx}  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) (fun _ => None) (Z_to_bv 64 0x103d1) 14 = Some PRE14.
Proof. vm_compute. reflexivity. Qed.
Lemma suf16_img {RCa1 : RunCtx}  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) (fun _ => None) (Z_to_bv 64 0x103e1) 16 = Some SUF16.
Proof. vm_compute. reflexivity. Qed.
Lemma PRE14_len : length PRE14 = 14%nat. Proof. reflexivity. Qed.
Lemma DIG8_len : length DIG8 = 8%nat. Proof. reflexivity. Qed.
Lemma SUF16_len : length SUF16 = 16%nat. Proof. reflexivity. Qed.

Section Refused.
Context {RCa1 : RunCtx}.
  Variable sp0 : word.
  Ltac at_addr k H :=
    lazymatch goal with |- rdn _ _ (Z_to_bv 64 ?a) _ = _ => replace a with (bv_unsigned sp0 + k)%Z by lia; exact H end.
  Variable BL : list (list byte).
  Variable model : Model.
  Hypothesis Hvsp : valid_sp sp0.
  Hypothesis Hh : m_halted model = None.
  Hypothesis Hlazy : m_vm_lazy model = [].
  Hypothesis Hfd2 : fd_lookup (m_fds model) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)).
  Hypothesis Hrdr : m_channel_reader model = true.

  Let SPlo : (0x7fff80000000 <= bv_unsigned sp0)%Z := proj1 Hvsp.
  Let SPhi : (bv_unsigned sp0 <= 0x800000000000)%Z := proj1 (proj2 Hvsp).
  Let T : TSet := t_emit (W 2 msg_refused) (t_exit (exit_code 2) (m_fs model)).

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rf_segH : forall vals R M,
    length vals = 231%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srH0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knH0 ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1cbb8) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_exit (exit_code 2) (m_fs model)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9LfRefused ()) [] "#,5Ip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000PS11g0013S12g001QS13Q!s%1g0026S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1g002[Q!st$3GS1<!sk$!sc&=O1S1>Q1;O2S1?Q1;g003lS1@Q11Q12Q!t#%AO1S1BO1pB1!tw$Cg004NS1Dg004hS1Eg005GQ1;f2O2g005gS1FQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Wg006FS1G!|%%H!s,%IO1S1JO1!s4%K!s/%!s5'LO1S1M!s6,NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\!t3/!s$eS1]!sKE!s$3S1^!sKE!s$_S1_!sKE!s$oS1`!s3/aO1S1bO1S1c!sL1dO1S1eO1S1fO1S1gO1S1hO!sy:iO1S1jO1S1kO1S1lO1S1mO3Q1D!#6J$6eS1nf3Q1GO2p,3sp0O3g008FS1og00:3S1pp,2BLf4O2g00;nS1qp,4RCa1O1f3!sT$=jS1rg00?Wg00@Pg00B\!sJ+g00D<!s4/E[!s4+O4S1sQ!t0'5O2f3g00G:S1t!sJ-p,4SPlog00I6S1ug00IRS1vQ!#9n3!s%p<!s%O!#:L%wO1S1xO1S1yO1S1zO1S1{O1S1|!w`5}!wu5!s$QS1~g00J0S20Q1:!x'&2S21O2!vP$hiQ1uQ21Q!vI~!vI%!s%A9O1S22O1S23!u,$24!u<025!uO426!s,%7!s:/8O1S29!sR3!s$3S2:!zf$JZS2;g00K:S2<g00LbS2=g00NJS2>g00P1S2?g00QWS2@O!vB5<!s21!s%26O1S2AO1S2BO1S2CO1S2DO1S2EO1S2FO1S2GO1S2!#7I$2IO1S2J!tq,KO2S2LQ1IQ2?!tH$=!s>%MO3S2NQ2;Q2<Q2=Q2>Q2?Q!tn;!s%$!t6%OO1S2PO1S2Q!v'-2S2RQ1K!sj'O3!t$E!um$2P!vp1SO2S2T!sp&!sU3!vG2!s/8<Q15O1S2UO1S2VO1S2WO1S2XO1S2Y!t4'Z!t?,[!tN/O1S2\!u2L13Q!v+%]O1S2!#8q,S2_O2S2`!v/U!w-%HO1S2aO1S2b!tj-2S2c!sxR3Q!sh/S2dO2S2e!sk<g00R5S2fQ1GO1g00S[S2g!w'47O1S2hO1S2iO1S2j!tm'!w{1<!uL313!s+1!xA2!s28!s+2<!s21!t-P!s>;=O1S2kO1S2lO1S2m!w7-!s$~!s$-3S2n!x81!wF%Q!wA0<Q!w9%oO1S2p!sa&2!|67!ub2!s25!vC8!vI8!vyG!wQ;!sM4!#7=$q!v+B!s$s3S2r!v|?!tu1!#37$sO1S2t!sk-!w-/!uT5!s%/9O1S2u!tZ=v!tZE3Q!tJ82KO1S2wO3S2x!uGH3Q!u?%y!ss6!}Z,!{e$zO1S2{!tr'|!trHyO1S2}O1S2~O1S30O1S31!vJ;<!vM:!s%/!#@2/S32!s1,3!s@/!tr$34!trD2D!sV+!ta2!s%-!t%/S35!t+'6!uxHC!s^'7!t432W!sp'8!wqKBO1S3!#?X-2!#;J9!s2/!}85wO1S3:O1S3;O1S3<!sw-!s$33S3=!#3~D!ua%AO1S3>O1S3?O1S3@!tr9!t`8<!s>=!uA5!s%2!s>8<!s>L!tF8!sA+!s+%!#Gs$3!uW$B!s2%CO1S3DO1S3E!v]>!s$y3S3F!#4]I!wV%GO1S3H!sf+2!#=r/S3I!ssD3@O1S3J!sf21v!#EO$3KO1S3LO3S3M!{{G3G!so%S3N!sv,!sf%O!#7,J<Q!{$%PO1S3!#E:/Q1F!s\&!z2-3!|I$RO1S3S!tI%TO3S3U!t}H9O1S3VO1S3WO1S3XO1S3Y!}4>!z}12uO1S3Z!tq-!s$,3S3[!tQ<!zj-3QO1S3\O1S3]O1S3^!ua9<Q3R!t$,_!uS>!sh=!uj&!{R$`O1S3a!sx,b!tz?3Q!tj%c!t$93Q3aO1S3d!ss'e!tm?!sk=;O1S3fO1S3gO1S3hO3S3i!vbB3Q!vZ%jO1S3k!t%2!si%l!t\?!sY4!yS$m!v+B!#Fr,!u<03C!uy'n!{TG3?!sn%S3o!su'!}t0p!{&G1z!t[&1!#9{17!t%%qO3S3!#A:;!#=O$s!s_$g00T9S3tg00U_S3u!sN,?!u032k!tA'S3vO1S3wO1O3O3S3!#@';!uZ$2Q1H!zO1!{q'!#DH33S3y!sr<N!sr%I!sr4!#8W:!s>8!sG2!s%%!#Af%S3z!t_2!s$E3S3{!u%<XO1S3|O!#?s4!tT/!s58!s//!uG5!uYJ!se5!sn;!tF53Q!}M%}O1S3~!v#F!s$s3S40!|_G2o!s[-!#E`4!u_5!s2k<Q35O1S4!tH$S42!u@<!s$K3S43!uhD!#Oo'1O!#Fb<!s%E3!sPK!uN?S44!sC=!s$03S45!x;E{!sV+!#<z4!u,+!s2[3`O1S46!tu@!s$93S47!#7<G<Q18O1S48!sc-!#M2=!s2-2YO1S4!#J&%S4:!tP5;!tP;24!#@J@!x['4:O1S4!#J<%S4=!t,,S4>O1S4?O3S4@!u_A!#A/'!#:U14A!}aG!v753tQ!#9j03s!#9K%4B!~[Hi!sxD!wk33Q1x!up,!#O7%O3S4DO3S4E!}7EjO1S4F!se%G!tEI!wM$2UO1S4!#I-+1S4I!uc'J!tE1!#ek93Q2aO1S4K!uk3!wO-L!spE<Q2I!tT/M!sk4!#gJE!|n12FO1S4O!sz,!#fa'S4Q!#=L2!s%R!#3kNR!|4<~!vJ4!sQ;!}=$!sQI!wa/!xH'S4S!s/$!shF4I!t6J3W!taL37!zQH2!#6j'S4T!vZ%U!s{>JO1S4VO2S4W!tT$fQ1IO1S4X!ve>F!u&+fQ1VO1S4Y!sT=23!sT/!|8$Z!t^>z!sT/TO1S4[!tX>C!sT/SO1S4\!xBF3!{&&S4]!sf/MO1S4^!tj>!z$+4?!t4C!#Qt$!xJ-!#;6/!|w/!s%'3!#w}<!t`=E!t`+U!unF!#;j,!s[%!xS?S!v9/P!|:H2lO1S4_O1S4`!us-fQ1O!sf<3w!sL,N!|^=T!{`&q!v'>@!t@/R!u$?2}!sQ/Q!uSE!#Rl%!s[-LO1S4a!v3F1<Q2zO!z+$b!sk0!#A:4<!y6-!s5'2mO1S4c!sg%dO!y35!u2+g00VK!tQ+1v!#r:$4eO2!sF+X3S4f!sI,~Q2:!sd-Y[S4g!u=3!#@_-!s%2<!s54!#7|$b!tt8!s$0S4hO1S4iO2Q1vQ!s3%j!tw'Q!tr&H!tr%!#;r4!s%W<Q2!#DPT!xL'!v5&!#=S;!s%%3Y!sg42!u4N3<O1S4k!tW8!st'!wq'[CS4lQ1vQ25!$#i;!yg-!#b2$S4!yb$nO1S4o!s7%!#K9+1S4q!wG+!{4&!uf&!s?$!#5L0!tK%!t@/!sq1rQ2K!x=,!sS/<Q!$$^+Q4M!sK9!sx%!#AC,Q2d!sP<3Q!#}D-Q2_!sP>1<Q2!$8A/Q2S!tQ>!$%K-Q4Q!uH;!#AJ+!x]@<!#@:$1S4s!tQ/S4!#s$$!t'2<Q!s>%!s3&!sj+!tD,!sl2u!sl9!s_5!s++!#j1:!u<=!yj+3Q4]O1S4v!tN,w!sm2!vK:!sm+4wO1S4x!tGI!sd'!t?'S4yO1S4!#6W%{!tE6!{&1!xG213Q!tH1S4|O2S4}Q1IQ2fQ1JO1S4~!{V?{!u,A<Q!tk&50!tk6!sv5!sM/!u}:<Q!uk$5!s|$!#Tk0!{X@!sR1S53!t~95!sE&4!s~F<Q!sM/!v|4!#:m-!w6+!#Rb&5!$6u3!u7C!tC,!sa$S5!#7p%S5!$7N'Q4>!#4l:>!#@{3!t36!t0'!#SM$S58O1S5!#wh,!uu49!u36!z15!#=k-<Q5!#S+-1S5:O2S5;!#hD-!#Ix/!w;5!vz22!#nk7S5<!|VC!sy-2X!sj7!s$+!w^+fQ4!#<y$4!uQ%32O1S5=O3S5>g00\kS5?Q2<O1O3!s$~!s$-S5@!sKE!s$]Q10!uE$g00]KQ1sg00^mS5Ag00`_S5Bg00bRS5C!wi:!s2-!#=i:S5DQ!$FP,Q!$EP,Q1mg00dDS5E!t-4!t:43DO1S5F!t19GQ2;g00eoS5HQ2fQ1`O1Q2;Q5HQ!#\C5!s2-!#EB8!sa&!#Q762!y#$IO1O3S5J!t2:!s%'4G!t$:2?Q53O1S5K!s7'fQ1a!sE,fQ1b!s40c!s4+4a!s/'^!tL4!#~W$5LO1S5M!sM'X!s/32fQ1d!t+0e!s40f!s40g!s40h!tV,\!s/'[!s/'Z!s/'Y!sX-W!sf0X!s40Y!s40Z!s40[!s40\!s40i!s40j!s40k!s40lO1Q5?Q5H!}heS5N!y|%gUS5Og00i=S5PQ!$E>%M!#4~$5OQ5PQ!$DE5!s?&!$Cl$\!s:0`!sS;c!s?;!$@\15?Q5O!uW1Q!#7Q+!sS$4D!s:0!t$$!#cB4|!{=%Q!sR0!tm$!s:/!#xu'!#wG'!$80'!#vG'!$6N&!$4c'!$3f'!$2}'!$1@'!$+l'!$+$'!$'>'!$&_'!$%Q'!$$/'!$#6'!#~E'!#}Y'!#|o'!#|5'!#{c'!#{&'!#zF'!#y]'!#xT'!#wi'!#uo'!#r#'!#oF'!#l|'!#jx'!#iW'!#hQ'!#gz'!#g1'!#et'!#d^'!#cu'!#c9'!#a9/R!#SI+!#Vj%!w`/T!w`3NQ!#8|~O3Q1mO5S5RQ5?g00jeS5SO1g00lO!s8%n8S5T!}$,!s-$!#`'$5Uf0!s5$S!s=,!$W>'9O2S5Vf7g00nXQ1sO1S5Wf8p,5modelg010;S5Xg011]Q!#54$Yg013>S5Z!sK'O1O2S5[g0141S5\g014KS5]Q5]g014kS5^Q10!tM$O2S5_g016VS5`O2S5ag018?S5bQ5_Q5`Q5bQ!sT,Q!ud$!s_%4Q5UO4S5cO2Q1DQ!s_%_Q1sQ5Ag01:GS5dQ5BQ5CQ5EQ!#;>1!}[&!#;F1O5!t++7Q5cO3dQ5\Q!u-$!#=1&!u-/e!s3$T!s3%f!tx$!s9+Q5b!sY3!w:,O4!wS+4S5g!u7&fg01:gg01<LQ5RO1S5h!tn0!x-+Q5gO3df4f3g01>1Q5Sg01>RQ1sf7Q5VO3O2S5iQ5ip,2Hhp,5HlazyQ1?Q1CQ1o!xX+;O2g01@@!t<$f1O3Q1rQ!$]8,<O2f1f3O4Q1DQ1Cf2g01Af!sE+=O2f;Q5hO3O3g01CUQ1sg01E;S5jg01F0S5kg01GPS5lf4g01HoS5mQ1:Q5GO2f3Q5WO5!yH+2g01IUS5ng01K7!#C|'5?Q1BO1S5oO2Q!z4$LP!si$!so%LO2S5p!s4&1vQ1|O1O2O3S5qQ!zM1O2S5rQ!zR$M5!vs&f4f3!sJ'Q5pQ5og01N^!uz/>O2S5s!w0$PCS5!yE/^Q5>f1Q5\Q1@!#C=%1R>S5uQ2<Q!sP1O3O2O8g01R\!z_$sf3Q5>O4g01TKS5vQ1;Q1;g01TeS5w!s4%Q5wg01U?S5xQ5xQ!s=-!sT+U]S5yg01V8S5z!uJ':f9f4f3Q5pf2f1f0O9Q5y!x0$@Q!$t-$1Wi!v8,g01X`S5{!sB$O3S5|!sU'0!{]$;!$t<$5}!sQ$YB!s`,!zO$}!s[%~g01Z:S60!sc,!w}$61Q5oQ5oO3S62!u:8ZTS63!u2';!#Jc;3!#DE3S64!uU$5i203rp1pB0120O2i213w!s5&!xf$Q5wQ!vb+!vk:!s/7yg01\AS6!yD+?f5f4f3!vu%Q5o!vx-g01^5S66!vC$^mg01_e!vH/!z^+4O1O2S67!{V$`YS68Q66g01a;Q67!zz%!~k$Tg01b3!si/d!~6$69O2i223can!uX$2O2!uo,35bufsz!s7$3O2i244bufp!s6$4O2i252w!s4%5O2i262wb!s4$6O2!s$'i273rp!sz%7O2i283w!s5&8O2i293tid!s5$!tW$:2t!sw%:O2i2;2s!s4%;!uh%g01c2S6:!$em%22O1S6;O2S6<O2S6=Q!{`'!w`@yQ!{C,9f8Q6=!{D4!zs%5~Q!z?%!z%7Q!y|,:Q!yQ'!vY'!yCfQ!y>,>!y>569!t3&!wv-!wm'!we'!w_'!wY3!wR'!wK'!wD'!w>%!#5`&!y3$>Q5v!vgI8f7Q6=Q6>!vh`9!vh~Ca1f=!vh~!vh+Q20!}T$nf?Q1JO2O2S6?!zY0!v^67f6!v^+!sg,A!sg$S6@O2S6A!vt[8!vt~Ca1f<!vt~8!zN&2!uy$B!ve-!v\/6f5!v\6@!wE+CQ6B!vZY7!vZ~Ca1f;!vZwQ6Bg01cOS6D!vC-5f4!vC,6?Q6BQ6B!v2W6!v2:S6EO2S6FO2S6G!v;g:!v;iS6HO2S6IO2S6JO2g01cj!v3@g01e[S6K!#?8$f9S6L!#CG'?O2S6Mg01g_S6NQ5Ng01iES6OQ1>Q5Lg01ihS6PO3S6Q!y;$1;!$~m$f0Q6=O3i2<1!#;l$<S6RQ!t3'jDS6SQ6M!#zY-5!u$$TO2S6UQ!sR'!$zH$!s|+!#;_'kjS6V!{b%f0O2S6W!sf$O2!tD$!t?%Q5\!x8$=O2!#4M%GO2f;O6!sr/Q!sm'Q6LQ!u`$lGS6XQ6T!#Fu$g01mmS6Y!s7+!t/$e!si&6U!s5&!sc$Q5!w6%oR!uQ$!uN,3O6g021=S6Zf5Q6QO2g022]S6[!s\$N!s;$f3O5O6!um%!sv&!w8$Q!w3%1v!$uo$6\Q!w6%]!w64>!up3>!#M2$!sv+5KO2!sM$eQ!tX%]O2Q!tS/]!tSE2kO1!tP&^!tP35p!tP25p!tP3MO2!sM$!tP'^!tP2^!tP,5xQ6<Q5xQ1u!tG$9O1S6_Q6:f0!s6$}O1S6`O2S6aO2i2=1!#CA$=Q6Pg024>S6b!}>$?g024ZS6c!#P[$6cO1g025FQ5xf1O2S6dg025dS6eQ5x!sB$6BS6fg026fS6g!s;'7QS6hg0280S6iQ6ig028PS6jg0290S6kQ!sQ&Q6hQ!sG$Q!sB%TS6lQ5xg02:?S6m!uG$~!xp$:bS6ng02;I!s;$4O2S6oO4g02;lS6pO7S6qQ5{Q6iO1Q!t/9Q!t&$Q!s}%6_O2S6rQ!s{$<LS6s!s<$!s+%o!sK';O2O3S6t!s6'!v`$uO3S6vO4Q6pO7O8g02<o!t>,jO2S6wg02=Qf0f2Q5\Q5TQ5d!#T%%Tg02>Cf0f2O2Q5dO3dg02>oQ5xQ2@f1O3O4S6xi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x!#KP$A!xu'~f0O2Q1uQ!xw$Q6:f1!uH$S6y!u@$O2!%Bu$pB112Af0Q21!%20%O2i2B7__arith!t1$Bi2C;liafast_de!tU%C!~l'=O2S6zg02?NS6{Q6<Q6PQ!yh'Q!yc/Q6dQ!yR&Q6f!wl9!x'@oQ6n!wT&2:O2S6|!wO&S6}!xn,!t$:!y8+g02A;S6~!tOV!tI%@O2S70!tZ$t!tO&!s^Btg02A_S71g02BF!sq,5LO2Q1:O3S72!yj'7O8O8Q6wQ6x!xp%!xd%!x[%!xS/f0!u|%73!x`&1O2Q5yQ1uQ2@Q6:f2!x`%74!|S$BiS75Q74g02CEQ5LQ1vQ19O1O2S76!y#0!y,6hi!y4'3!y%%!xr%O2S77!#43173!#3d'!xu]}!~,Jt!wL$!xu'!vVG!vL%6y!vZ$!uc;O2!u\/Q6zQ!u]4!~-'CbS78Q1sf5!#;n&aO2Q1_O4!~@$!v&%g02DbQ1sQ6Mf4!#ZS0]!#;F'4iQ4jQ4VQ1_!#3A$!#[6%Q!#[15]O3O2!w$'!v}1g02FKS79!vR&!w/'!{>E4iO2S7:!|r,4VO2S7;!{I+!vy9Q1u!u1$VO2f0!#36&D7!#36%!s7$D!tx9Q!tsOg02FiS7!yy%;Q6uO3Q6nQ!s7&:!u%'jO2O3!u$F6VQ4VQ6`O2!s1$i!s`$S7=!u;,!u0&!sR'g02GLS7>Q1_O1O2Q7=O2eO>!xv%Q!xq%4Q!#C3$4W!xq/g02GlS7?Q1;!#KE%G!#>L'!sa+6!#BD+6W!vk$!y\4<f0!#Cl$f<!#By$!sc+5!#C%,1!w}&@!sf/!}BI!y9?!w-%6oQ7;!uH$HHQ!#;M'!#4[ED!sd$Vf0!tl$!#:0%0Q6;O2!#:,$3!};-O1!}40!sc%7@!s\$<!#<v$7AO3Q7?!s?&!}E'!v,&!#P'%!#;H$!}?1f1Q7Af0O6i2E1H!t/$Ei2F3H!zh&F!s+%!~P253Q!#B<'3vO1S7Bf!#K#&=!{Bf!z{&7BO2!}4,53O2S7C!{2F7B!sS$!zw2!#=5%>O2S7DQ6{Q53!tyK!#;aU!#;V$!t}-!sS@CQ71Q!#;9,!uT<!#:m'53O2Q75Q53Q!#:L$S7E!ug27EeO2S7F!w}4f0Q6_!wuo7C!wm$r!wbF53!tJ$!ty3DQ!tv%!#;i]!#@N[!#gF+7G!u>$o!#@SH!#B\,5=O!x''S7HO7!#=D+!yQY71!tTN71!u?,28O1S7IO!#At-!#4=D!yl%!u~&!#GO%f0!uL$S7J!#A|$75!#Hb$2Q75f1Q!t2$!#>n26Af2!#>i2!z8/DQ1@Q61O1S7Kg02HoS7L!#7V/:f0!~T$O2Q1IO4Q68Q61g02JNS7MQ1I!sN'C!#Zg%!#?5+KVS7N!#?8&f6!$=i+|Q1Ig02M;g02NaS7OQ1GQ1IQ4~O4S7P!#?@'5HO1Q68Q5HQ7PO2S7Q!#Q8%!sA%g02OAS7R!#::$!t+0O5Q7QO3d!z|%g02PbS7Sg02QMS7T!$=I'1I!#KG$!#va&6\O2S7Ug02QgS7VQ1E!xk$TQ7>Q1ug02RLS7W!se,!#w@&\!zr2XQ1IQ6\!s?&!s|%YO<!~0bG!{C,!sy%Z!~;C7U!~3'O4!~5%S7[!~0&7SQ7TQ1IQ1K!#ND%\Q3KO2S7\Q!uq4Q7W!uI&7YQ1KQ3K!uR&!sX%]!uRdZ!uR,!sy%^!uRD\!uR5_!#94~!#94$<!s2'!#CR$|O2O3S7`!t|+!t$W`!#9a/!tl_!y$'S7a!#AbF7`Q7Z!#E{%!#4M,!#;4G6VQ2@!uw$S7b!#4>'7bQ76!#OJ/!zh$c!#Ez%7b!s7$!#;f%O2!#9l3!t,0!#`Y+Q6XQ4}!#`C&Y!s2&S7d!tG,d!tG27>!$j%$7eO2S7f!tO'dQ7e!tO0eg02RnS7gQ6MQ4}Q7eO3eO=Q1DQ7KQ!#5c$!#G['}!#5\/Q!#5W$!tp%7P!#5W&Q!#Gn$6S!#eP'@O2S7h!se&;!t%06f0!sx$S7i!s{3!sd'AO2S7j!t/-!#H9&!#6y%!wJ%kg02TXS7lQ7h!zV%6!t705Q7k!u287h!u2/6KQ7K!sI/g02V@S7mQ!#7M&g02WgQ7j!#na$4O2O2S7nQ7K!t=%f0!t/0!#oj%!#o?&B!#ru$7o!wE'S7pO3i2G1o!uL$G!#c5&@!vG,!su-f0!sZ%qQ7!#b}+!sX@Q!t9%Q7q!#cU-!sJ26@!t[%!#:j&!w8$rg02YI!s6$@!vl$!uz-Q6@O4g02Z;!s3%!#3~$p-0Q!#A_mg02[b!s?7f3O6Q!#@b0!#?vE!#D9&!#?dBi2H4__!$+e%H!uJ'yf1Q7J!#?Q&!#F&$!#?O+!s+$Hf0!#<;-!xb+C!#t{&7sO2Q7sf4!#Z@13!zi,n!x&1r!zT%e!|;'!{&'!#M5$I3Htc!sj$I!s+%!#F3'!#?^7!$/w1!%&H/7tQ!${Q$2@O1!#?g6!$El&2S7uO2S7v!#?o,Q!#?j2!st$O5Q7uO3dQ7[Q!#:8~!#:887t!#:8$w!#9L_w!#:8G!#9cIw!#9cb7tO2S7x!#8B+x!#8B'!#9X+x!#9X\!$[D,!t9%y!#9h+!s2%S7z!tL,z!tL,!#9U'z!#9U3Q!#9P$7y!#9P?7y!#9P<!z9-{!|V%|!#9[-7h!sd&!#9O'!#9@37j!sk/}O!#9<,S7~!#9?'!uk$80Q!#9:$!yX$!#9:280!#9::!t/,8!$>b$8!#9E7Q6B!sD%3!#9$-83!t^&GS84!#7G%83O2S85!~Y+!tI&!~Y%J3Hrd!x@$J!s+%!~Q94r!$wR3!s%/!$c`$mO1S8!$sd3S87O1S88!~k788O2S89!#KT/!~c4!tJ$O5Q89!#KO'!#HC&!#J^&K!#KE03KO2S8:!#HM9!#K;17X!#HW%!#HLeG!}K$!#HAC8:!#HA38;!uP1K!uK+3K!uF&<!uF:!u3&!u<m^!u<J<!u<5=!#JW~!#JW7rO2O3S8>!#7E^8>!#JWk!vT'S8?!#7rF8>Q7^!#JW`rO2S8@!#6L'8@!#I61!yS%A!#6W%8!s7%!#7}b!tD%B!#7}+!s2%S8C!tW,C!#Jg5KO1S8DO2S8E!t_'CQ8D!#8878BQ8D!#88<8BO2Q1K!#6B/K!t{&88!ss&!#8,0!sY%!#JV5KO4S8F!so37j!so-!#JJ2!uw$G!#81%!zD$!#813G!tm87h!tm/!#7~2K!t-&87!sI%S8H!#8-/H!#8-&!#8'&HO2!#8$+!t@%f0O6!#7s$!s+%!#CLG!#7m$4o!#7c2I!#8G6!$lN,!#8?6JO1S8K!#8?7!zK$L!#8?@!tB$O5Q8LO3dQ8;Q!#3]~!#3]88I!#3]$M!#3]_M!#3]G!#30IM!#30b8IO2S8N!}W,N!}W+!~},N!~}h!t9%O!~}-!s2$S8P!tL,P!tL,!~j+P!~j<O!~jAO!~j>K!~j9O!~j/!~[9K!~[:!uU%Q!~[&!yB$!~[4Q!~[<K!~[EJO2S8R!~^%S!~^0S!~^3S!~^/Q!~^N8J!~8:!~>+!#OG'c!~A3!~G'TO1S8U!~G8UO2S8V!~GBJ!~G&V!~G~!~GBJ!~G%W!~G`W!~GoW!~Gd!yU$X!|y,X!~G6X!~Gi!t9$Y!~G-!s2$S8Z!tL,Z!~G6Z!~G<Y!~GAY!~G>U!~G9Y!~GEU!~G48R!~<'J!~<7R!~<<U!~<ET!sI%S8[!~90[!~93[!~9/R!#=qS!%:h$S8\!%0$2f2Q!#Ym@!sY,!#Yr'!#N57!sJ&!#N:/!#qt+8]!#N?L!s94!#NIiGO!#L3B]!#L34^Q!#NL'!#46~!#460\!#46$_!#46__!#L6k!vW'S8`!#4cG_Q7G!#4c`\O2S8a!#3=+a!#J]1!yo-b!#3M&a!s<,!#4xc!tN$c!#4x,!s2$S8!#p%+8!#p%6!{j&1S8eO2S8!#]W&8dQ8!#]W88cQ8!#]W=8cO!%|/'!#3h/!|1&!#]Q%8g!#5=2c!#LJ9!sq>!#]W08h!#@o+!v'$i!#5Y&\!#5Y6i!t%?!#]Q&j!#5^5!sI&!#]V&kQ!#oX32;Q1B!tY$AQ2@O2Q5oO3O2S8l!#]t+m!#5|&lO2S8n!#6#+!tf-!#Lw[!#A,$n!#@u&!#M',S8pQ!%Vt8!#Am0!%9?98qO1S8r!#Ah7rO2S8s!#AhAp!#Ah%s!#Ah~!#Ah@p!#4X$t!#4X_t!#Ahnt!#AhcpO2S8u!~H,u!#Ah5u!#Ahh!t9$v!#3n,!s2$S8w!tL,w!#Ah5w!#Ah;v!#Ah@v!#Ah=!#ru$!#Ah3v!#AhD!s`+!#M12!uU$x!#3@&p!#3@6x!#As;!t^,!#As;q!sI%S8y!#As/y!#As2y!#As-x!#XfZ<Q!~[1zQ!%;_+!#A}Dz!}c%!#Ax$!}c~!}c>z!}c%{!}c`{!}co{!}cdzO2S8|!|=,|!}c6|!}ci!t9$!$/V,!s2%S8~!tL,~!}c6~!}c<}!}cA}!}c7!#>1%90!}^3}!}^>!#=s191!}Y,zO2S92!}Y'z!}Y69!tT6!#=i%93!}T8!#=d%94!}L/94!#=F'95!}O&94O2S96!}R+!t9&!}R4!$wL'!th1!u9%!#WY;!%T~$!%_v7S97O2S98!t=$S99!u5/!$/5$O3i2K3ds!$/h$KQ98!#3$897!~d&97O1S9:!#=d69:O2S9;!#=d@!so$O5Q9;!#3#~!#3#?97O2O3S9<!#3#^9<!#3#m9<!#3#b!xW%=!}Y+9=!#3#49=!#3#g!t9%>!#3#+!s2%S9?!tL,?!#3#49?!#3#:9>!#3#?9>!#=d<9:!ss&!#3+0!sY%!#=d?!s`,!#=d'98!~~&!y7$!~~'!|D1!#=L%!tF-!~v598!~v%@!~v0@!#=D19@!#=D,!}Y&!~p3O4g02\FS9Ag02\`!$|l&!$i#$^I!s6-Q6D!v[2!#3<5!#3B&5!#n~1S9BO2S9C!w+%94!%:[$!sr><Q!%dm+S9DO2S9E!$'b$83O3!#3H9B!#?-N!sT$!#?-~!#?-D9B!#3,$F!#3,_F!#3,nF!#3,c!xW$G!}_,G!#3,5G!#3,h!t9$H!#3,,!s2$S9I!tL,I!#3,5I!#3,;H!#3,@H!#3,&!#>s3!sA$91f0Q9C!~A'B!#>A6!{h'!#>-+94Q95Q!#=R-C!#G~M9D!$=p0!{ZBD!$=P~!$=PG9D!{Z%J!{Z`J!$=Pm9J!$=Pb!#4N$K!z4,K!z4+!$=P'9K!$=Pg!t9%L!{Z-!s2$S9M!tL,M!tL,!#^w&9M!$=P:9L!$=P?9LO!$=P%!$=,3!sA$7~f0Q9E!{Z'D!{Z7!#7_&!#:j+83Q84Q!$;D,!sJ&!#:<4O3!#9n:5:O2S9N!#^n,8lO3!ve$!#:DB!#FN$!'&,/S9OO2S9P!#:?+S9Q!ss;5<O2S9R!sR/S!tGM!#G{'30!#;k0!tV%TO2S9U!#?u4!su%64!x,%S9VO3S9W!tBH!%rK'O!t=5XO2S9Y!t=;2!#|E%S9ZO3S9[O2S9\O2S9]O2!#4?85:!#p#S!sY,!#<}+!#mD~!#mD:5:!#4I$^!#4I_^!#<}H!#loG9^!#lob!|4%_!~{,_!#;W+!#l_&9_!#l_a5;!#4>+!s2%S9`!tA,`!tA,!#4>'`!#l7:5;!#l7?5;!#l7/!#kw3!sF$8hf0Q9N!#4C%!xE$!#4C3!#3?/!#jo+8kQ8mQ!#ip,!sO/!#=%36DQ9QQ9]!#=29O!#EfOO!#Ef~!#EfHO!{g%a!{g`a!#Efna!#EfcOO2S9!$fA+9b!#Ef5b!#Efh!t9$!#uC,!s2%S9!#uC+9d!#Ef5d!#Ef;c!#Ef@c!#Ef<c!#Ef'P!#=2&O!{m7P!#EfEP!#Ef86DQ9SQ9\!#8V9<!{cO!sT$!{c~!{cF5<!{c%e!{c`e!{coe!{cc!#@7$f!z=,f!{c6f!{ch!t9%g!{c-!s2$S9h!tL,h!{c6h!{c<g!{cAg!{c=g!{c+!$36&!xK$!{c4R!{cFR!{c=WQ9[!#8H9!'IM&64O1S9i!#cR7iO2S9j!#cRAT!{~%9j!#8c~!#8c@T!{~%k!{~`k!{~ok!#8ccTO2S9l!zX,l!{~6l!#8ch!t9$m!{~-!s2$S9n!tL,n!{~6n!{~<m!{~Am!#cR=i!ss&!|>2m!#cRD!s`+!#cR+U!#9O&T!|j7U!tS87h!tS/!}&&VQ!#cL-V!#cL2V!#cL-U!#XjNX!}<$w!$oW7wO2S9o!}4BX!}4&o!}4~!}4BX!}4%p!}4`p!}4op!}4dXO2S9q!{f,q!}46q!}4i!t9$r!}4-!s2$S9s!tL,s!}46s!}4<r!}4Ar!}4=2w!}49r!}4D!s`,!}4,Y!}4'X!}47Y!}4;!tS-!}4&Z!}40Z!}43Z!}4/Y!}48O4!s$%!#ZH:6VQ2KQ1vQ3VO1S9tO2S9uO2S9v!$p|4!#Wg'41O1S9!t|&S9x!#Zy<!t,+4_O1S9yO2S9zO2S9{Q!#Z?,|!seA3gO2S9}O2S9~!s]-:0!s]BKO2S:1O2S:2!s]/3!sZ>4eO2S:4O2S:5!sZ/6O2S:7O2S:8!#YS:9u!#fl%9wO1S:9!#506:9O2S::O2S:;!#53?u!#g2$::!#g2~!#g29!s/%!#59$2!vb$<!#5G&tO2S:=O3O3S:!$mV_:>!#gKm:>!#gKcuO2S:!#z`+:!#z`+!#gK':?!#gKh!t9$@!#5L+!s2%S:A!tL,A!tL,!#Z3&:A!#gK::@!#gK?:@O!$}u;:9!}y&:B!#5O1!s\%!$}m?!sc'!$0?':Cf0Q9v!#5R&u!#5R6v!$}Z:!tY,D!#5U+x!#5U/x!$0%':E!#5X&xO2S:F!#5[+v!#hy7Q6DQ9|Q:!$-\:!$:BO9!$:B~!$:BB!{W&!}G+yO2S:G!}G%H!}G`H!#?mm:H!#?mczO2S:!#xz+:I!#?m4:I!#?mh!t9$J!}G-!s2$S:!#s:+:K!#?m4:K!#?m::J!#?m?:J!#R{;!sA$!#R{${!|U'!$9c7{!#R{E{!#R{;:0Q:7!{q:}!{qP}!{q~!{qR3gO2S:L!{q%!$t3_:!$t3n:!$t3c9}O2S:!$t3+:!$t35:!$t3h!t9%!$t3,!s2%S:!$t3+:!$t35:!$t3;:!$t3@:O!{q=O!{q+~!{q'}!{q7~!{qF~!{q=3Q:!%BR9:1!{qO!sT$!{q~!{qI7^!{f%Q!{f`Q!{foQ!{fc!#I8$R!z@,R!{f6R!{fh!t9%S!{f-!&['$:T!tL,T!{f6T!{f<S!{fAS!{f=S!{f':!$K>&:1!{f6!#LI'!{f>:!$JO9!{]94!{]P4!#8P~!#8PP!#Nz$U!{h%V!{h`V!{hoV!{hd4O2S:W!zB,W!{h6W!{hi!t9$X!{h-!s2$S:Y!tL,Y!{h6Y!{h<X!{hAX!{h=X!{h+5!{h'4!{h75!{hF5Q!#Xk>ONQ6DQ5|Q6Jp,2Hh!s4$~Q6I!&de'9AQ6GQ6HQ6DQ62Q6FQ5\Q61Q!&bp$v!u+$EQ!&LY-!&HH+5Q64!&L9$!&HI%Q6B!#Z,=64!#Sn%ZO2S:[!#MG$!#YZA64!#J%%\O2S:]Q!#W`,^!s]A!#Am$_O2S:`!s]/a!s]BKO2S:bO2S:c!s]/d!sZ>!}V%!s'$f!sZ/!tP$hO2S:i!#YR::ZQ1IQ:9f2Q!#Y/@!sO$!#Y/~!#Y/J6!|W$jQ!#X|&!#qX_:k!#X|nk!#X|b!zX%!#qX+:!#qX+!#X|+l!#X|g!t9%!#qX,!s2%S:!#qX+:!#qX+!#X|+n!#X|;m!#X|@m!#X|&!#Xa4mO2Q:Cf0Q:[!#4>&Z!#4>6!}i&!#Wo0:EQ!#WN,!sJ&!#Eh7^Q:i!{l:\!#=1O\!#=1~!#=1HjQ!#WC&o!{f`o!#<~no!#<~c\O2S:p!z@,p!#<~5p!#<~h!t9$q!{f-!s2$S:r!tL,r!#<~5r!#<~;q!#<~@q!#<~<q!#<~']!{f'!%$u6!#9u'!#<~>]!#NP<aQ:h!{f:_!{fP_!{f~!{fM!#W8%s!{f`s!{fos!{fd_O2S:t!z@,t!{f6t!{fi!t9$u!{f-!s2$S:v!tL,v!{f6v!{f<u!{fAu!{f=u!{f+`!{f'_!{f7`!{fF`!{f=dQ:g!{f:b!{fPb!{f~!{fL!#W8&!%r'_:w!{fow!{fdbO2S:!%r'+:x!{f6x!{fi!t9$!%r',!s2%S:!%r'+:z!{f6z!{f<y!{fAy!{f=y!{f+c!{f'b!{f7c!{fFcQ!#W8Me!{]Pe!#8E~!#8EK!#W,%!%+t_:!%+tn:!%+tc!#Ny$!%+t+:!%+t5:!%+th!t9%!%+t,!s2%S:!%+t+:!%+t5:!%+t;:!%+t@:}!{]=}!{]+f!{]'e!{]7f!{]FfQ!#W,?!s$%3!s624i2L4Kti!%y'$LO7g02`2S;0Q11f0O1Q11f1O1!vy$DQ11f2O1f1f0!'2c%xQ20f3f2O2!s/%1O2O3S;!,+#%!sI,2f1!sI%2f0O2!+uF%1f3O1!sA$3!,+W%;2Q;1!sB&4O1!t$$!sB&g02`P!'+v%3f0n20010!s#$12!s-%0i2M2b!&OR$Mi2N2b!&0z$Ni2O1!'4:$OQ!uO4;2pB112M!s+$N!s+$Of!yR$5YQ5qQ!&Bn$!yd%5!%:L$!%Ph$E!tv$;!sM%!xF+5YQ1;g02a4S;3Q5n!&pi$bTS;4O1Q5Xf0!'>43Q5[!&QX%<g02cJQ5[!s_%Q!sZ%[O2g02dn!t8$!sb13Q5q!x_+EQ;3Q5r!sW$eO6g02f!'=b$jQ5kQ5l!#Y$&g02hBQ5RO1!'@r5Q5[O3ei2P3EQM!tc$Pi2Q2HK!s2$Qi2R2HR!s2$Ri2S2M0!s2$Si2T2R!s2%TOMi2U2KN!tc$Ui2V3Hhi!s3$Vi2W3Hlo!s3$W!sx%!sr'X2P!sf%Xi2Y2HL!s2$Yi2Z1!tU%Zi2[1!tH%[i2\4vals!s4$\o").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rf_segG : forall vals R M,
    length vals = 199%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srG0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knG0 ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1c508) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
  Proof.
    intros vals R M HL P0 HR HK.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi.
    run_blk scr0 199%nat.
    (* [comment removed for export] *)
    krdv HK 0%nat (-560)%Z 8%nat Hw0. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-552)%Z 4%nat Hw1. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-548)%Z 2%nat Hw2. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-546)%Z 8%nat Hw3. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-538)%Z 8%nat Hw4. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-530)%Z 8%nat Hw5. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    unfold adenot, v_addi in Hw0, Hw1, Hw2, Hw3, Hw4, Hw5.
    cbn [a_base a_off edenot ev ENV] in Hw0, Hw1, Hw2, Hw3, Hw4, Hw5.
    rewrite P0 in Hw0, Hw1, Hw2, Hw3, Hw4, Hw5.
    assert (MSG : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) M (Z_to_bv 64 (bv_unsigned sp0 + -560)) ((8 + (4 + 2)) + (8 + (8 + 8)))
                  = Some msg_refused).
    { rewrite msg_refused_split, <- PRE14_words, <- DIG8_word, <- SUF16_words.
      apply rdn_app_Z; [ | | lia | lia].
      - apply rdn_app_Z; [exact Hw0 | | lia | lia].
        apply rdn_app_Z; [at_addr (-552)%Z Hw1 | at_addr (-548)%Z Hw2 | lia | lia].
      - apply rdn_app_Z; [at_addr (-546)%Z Hw3 | | lia | lia].
        apply rdn_app_Z; [at_addr (-538)%Z Hw4 | at_addr (-530)%Z Hw5 | lia | lia]. }
    (* [comment removed for export] *)
    unfold T.
    replace (W 2 msg_refused) with (map (WriteEv (Z_to_bv 64 2)) (msg_refused ++ []))
      by (unfold W; rewrite app_nil_r; reflexivity).
    pose proof itinerary_rf as (_ & _ & _ & _ & _ & _ & SC & _).
    lazymatch goal with |- realizes _ (mkCfg (mkst ?Rc _ ?Mc _) _) _ =>
    apply (stdio_call_sound vals (blobs_ev BL) srG knG Rc Mc model scRF msg_refused []
             (t_exit (exit_code 2) (m_fs model)) HR HK (eq_trans (f_equal (fun n => stdio_call n srG knG) HL) SC));
      cbn [sc_f sc_fd sc_ret sc_wb sc_wp sc_bufp sc_bufsz sc_s sc_l sc_sp sc_sr sc_kn scRF];
      change (@length byte msg_refused) with 38%nat; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] end.
    - ed_lin ltac:(cbn [ev ENV]; rewrite ?P0). unorm. lia.
    - ed_lin ltac:(cbn [ev ENV]; rewrite ?P0). unorm. lia.
    - cbn [edenot]. reflexivity.
    - lia.
    - right. ed_lin ltac:(cbn [ev ENV]; rewrite ?P0). unorm. lia.
    - left. ed_lin ltac:(cbn [ev ENV]; rewrite ?P0). unorm. lia.
    - cbn [edenot]. unorm. lia.
    - ed_lin ltac:(cbn [ev ENV]; rewrite ?P0). unorm. unfold TASK_SIZE. lia.
    - cbn [edenot]. unorm. unfold TASK_SIZE. lia.
    - ed_lin ltac:(cbn [ev ENV]; rewrite ?P0). unorm.
      change 38%nat with ((8 + (4 + 2)) + (8 + (8 + 8)))%nat. exact MSG.
    - reflexivity.
    - exact Hfd2.
    - exact Hrdr.
    - exact Hh.
    - exact Hlazy.
    - apply t_exit_has_nil.
    - (* [comment removed for export] *)
      clear HR HK. intros R2 M2 HR HK.
      eapply (rf_segH (vals ++ junk_vals R2));
        [ rewrite length_app, junk_vals_length, HL; reflexivity
        | rewrite vals_ev_app_l by (rewrite HL; lia); exact P0
        | exact HR | exact HK ].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma memcpy1_denot : forall vals M, vals_ev vals 0 = sp0 ->
    mem_denot (ENV BL vals) M logM1 = wbytes M (Z_to_bv 64 (bv_unsigned sp0 - 560)) PRE14.
  Proof.
    intros vals M P0. pose proof SPlo. pose proof SPhi.
    rewrite <- PRE14_words. cbn [mem_denot logM1]. rewrite !wbytes_app.
    unfold adenot, v_addi, at_. cbn [a_base a_off edenot ev ENV length Z.of_nat Pos.of_succ_nat Pos.succ]. rewrite P0.
    rewrite !length_N_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. unorm.
    repeat (f_equal; try (f_equal; lia)).
  Qed.
  Lemma memcpy4_denot : forall vals M, vals_ev vals 0 = sp0 ->
    mem_denot (ENV BL vals) M logM4 = wbytes M (Z_to_bv 64 (bv_unsigned sp0 - 546)) DIG8.
  Proof.
    intros vals M P0. pose proof SPlo. pose proof SPhi.
    rewrite <- DIG8_word. cbn [mem_denot logM4].
    unfold adenot, v_addi. cbn [a_base a_off edenot ev ENV]. rewrite P0.
    repeat (f_equal; try (f_equal; lia)).
  Qed.
  Lemma memcpy5_denot : forall vals M, vals_ev vals 0 = sp0 ->
    mem_denot (ENV BL vals) M logM5 = wbytes M (Z_to_bv 64 (bv_unsigned sp0 - 538)) SUF16.
  Proof.
    intros vals M P0. pose proof SPlo. pose proof SPhi.
    rewrite <- SUF16_words. cbn [mem_denot logM5]. rewrite !wbytes_app.
    unfold adenot, v_addi, at_. cbn [a_base a_off edenot ev ENV length Z.of_nat Pos.of_succ_nat Pos.succ]. rewrite P0.
    rewrite !length_N_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. unorm.
    repeat (f_equal; try (f_equal; lia)).
  Qed.

  (* [comment removed for export] *)
  Ltac after_memcpy HL Hms Hkeep :=
    replace (Z_to_bv 64 136272) with (0x21450 : word) by (apply bv_eq; reflexivity);
    eapply rz_msteps; [exact Hh | exact Hlazy | exact Hms |]; clear Hms;
    replace (0x1c508 : word) with (Z_to_bv 64 0x1c508) by (apply bv_eq; reflexivity);
    lazymatch goal with H : regs_ok ?E ?sr ?Rc |- realizes _ (mkCfg (mkst ?R2 _ _ _) _) _ =>
      pose proof (regs_after_keeps _ (blobs_ev BL) sr Rc R2 callee_kept
                    ltac:(rewrite HL; vm_compute; reflexivity) H Hkeep callee_kept_no0) as HR2;
      rewrite HL in HR2; clear H Hkeep; rename HR2 into HR
    end.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rf_segF : forall vals R M,
    length vals = 167%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srF0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knF0 ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1c508) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9LfRefused ()) [] "#&Iwp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000PS11g0013S12g001QS13Q!s%1g0026S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g002[Q!sw$3GS1=!sn$!sf&>O1S1?Q1;O2S1@Q1;g003lS1AQ11Q12Q16!sN%BO1pB1!tw$Cg004NS1Dg004hS1Eg005GS1FQ1;f2O2g005gS1GQ!s%~!s%~!s%~!s%~!s%~!s%Mg006FS1H!yI%I!s,%JO1S1KO1!s4%L!s/%!s5'MO1S1NO1S1O!s9'PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^!t6/!s$}S1_!s/'`O1!s$~!t1$a!s3/bO1S1cO1S1d!sL1eO1S1fO1S1gO1S1hO1S1iO!sy:jO1S1kO1S1lO1S1mO1S1nO3Q1D!~j%6eS1of3Q1HO2p,3sp0O3g008FS1pg00:3S1qp,2BLf4O2g02ifS1rp,4RCa1O1f3!sT$=jS1sg00?Wg00@Pg00B\!sJ+g00D<!s4/E[!s4+O4S1tQ!t0'5O2f3g02kbS1u!sJ-p,4SPlog00I6S1vg00IRS1wQ!#693!s%p=!s%O!#6l%xO1S1yO1S1zO1S1{O1S1|!w]7}!s;5!s$QS1~g00J0S20Q1:!x$&2S21O2!vM$hiQ1vQ21Q!vF~!vF%!s%A9O1S22O1S23!u,$24!u<025!uO42!#:0$27!s@3!s$?S28O2g00JZS29g00K:S2:g00LbS2;g00NJS2<g00R5S2=Q1H!zG$S[S2>!tz-!x9%!s2+5O1S2?O1S2@O1S2AO1S2B!tC-2S2CQ1Lg00P1S2D!w0$=!su4!s%/!v'$E!u$'FO1S2G!u>3HO3Q29Q2:Q2;Q2<Q!t}&Q!tx03Q!tX'S2I!t['JQ1LQ!tV&3!tV1!tb>6O1S2KO1S2LO1S2MO1S2N!t$%OO1S2PO1S2Q!s7%RO1S2S!tz,TO1S2UO3S2V!u&E!tU$!vd%WO!vd0X!u/1=Q1>O1S2YO1S2Z!t8%[!v4JWO1S2\O1S2]O1S2^!t1'_!t1-=!v71=!s%@!}_0S2!#8S'S2!#7S,!s7%b!trF!vy%O!td&c!td1!s%-!t+/S2d!s,%eO3S2f!u~HM!sa'g!t:'h!t:0!{9%i!sJ%jO3S2k!x0K!y=$l!tm,O2S2m!z97!z65!|r2xO1S2nO1S2oO1S2p!sz-!s$2S2q!v{3Dg00QWS2rO1!tE4!va%QO1S2sO1S2t!t|1u!}l%T9S2vg00U_S2w!uh,D!uk'!u#/7O1S2!t~$yO1S2z!tc%{O1S2|O1S2}O3S2~!xoA!v--!}#$30O1S31O1S32!u]&33O2!{s4!vW5=!s>=!w85!s%2!s>8=!s>L!tF8!sA+!s+%!#;S$34O1S35!s2%!#7z$3!#7zO!s$h3S38!{@H=Q!wV%9O1S3:!sf+!wU'2rO1!~>F32O1S3;!sc21w!#6f$3<O1S3=!#4zH39!sl%S3>!ss,!scI!w}'!|k$3?O1S3@!v2-2Q1G!{S+!y~+35O1S3AO1S3B!tF%C!#6sI!~k$S3DO1S3EO1S3F!ur2!tg2!yE-2!sV$!#;K1!s$&!tK=!zU-3@O1S3HO1S3IO1S3J!uX9=Q3A!s}D3Q!se=!wZ&!{:$!}s$L!ttG3Q!td%M!s}93Q3LO1S3N!tgE!sh<2oO1S3OO!wI$P!vSD3Q!vK%QO1S3R!s{2!sf@3Q!sV5C!uuDQ!vE&!u03!~p%!{3I3!si%1S3S!sr'!}JO13Q1{!tU&1!zX1!#E;$S3T!sm=2^O1S3U!s\&vQ!#8y7!{8-1>O1S3VO1S3WO1S3X!t0%YO1S3ZO1O3!t9=!uU$2Q1I!z51!{T+=Q22O1S3[!uC-!vc@3>!sw%J!sw4!#8&:!s>8!sG2!s%%z!wZ'\!t\2!s$E!t~=!~l$]!#3B/!tr5!s58!s//!uD5!uVJ!se5!sn;!tF53Q3OO1S3!yE$_!u|F!s$s!|YH2y!sX-2!#G;3!u\5!s2k=Q!#FD$O1S3!#Y@d!ubE!#C%$!s$$2!#H4;!s%E3!sPK!uK?S3a!sC=!s$0!x2F!#VM+!#<P4!u&+!s2[!#:y$b!tr@!s$9!#7,H=Q18O1S3c!s`-2!#NY<!s242iO1S3dO1S3eO1S3f!sj%S3g!t]Z3!#QA-!tZ'=Q1JO1S3h!#8d=4!wG8!yE/!t-%gO1S3!#`+3S3jO1S3k!tvC!#AP'!#;9R=Q!w&6!#:[23U!#:-@!uK03Q2xO1S3!#O`'S3m!t$<!w/33Q1!#4#'S3n!s1&3S3o!wpI3lO1S3pO1S3q!sj%r!tJI!wQ$2?O1S3sO1S3!#Op%S3uO1S3v!uvM!#=^$!vm0=Q1^!wTE3Y!s[3]!x1K!w=%!#?2$wO1S3!wG$!vg$S3z!s{1\!{[K!sk%{!uB5[!teL3Q!t]%|!v17Z!tWL|O1S3}O1S3~!sk3Y!{LLt!tR4!}F%>!vD$40!sm@3u!s^4!wE4!um/!tB&e!t>%S4!tI,!s$1!veLsO1S42!s`-!tY/4!srK3Q!sj%S43O1S44!sp,!#3hD!tZ%2i!tR:!uy42F!u`0!tpC3fO1S45!s|+U!sT=2I!wQG!#6],2pO1S46!t^4!tf:!#6;$!t$13Q!#[b-S47!vU&o!scI13Q2!x1$8!tE-!u9'!#7Q6!sm7=Q2R!tR/9!shV!sq,PO1S4:O1S4;O1S4<!t$/=!t$&!#8V3]O1O3S4>!t;J!t>/O!t//?!s1,@O!#K>1!s%R!#AiZ!wo:!sz$!v6%AO1S4!#l6/!z2,3}!szK!uz$4A!tY/S4C!sr%!vg<2T!v4%!#4E>2]!yZB!sQ,3f!sQL44!sQI3v!tJKD!tJL2g!sQ+!#=B>!#lY$!vg%D!zO%E!tN>;!#5:'!#C,=3q!#9L-X!tt@3!sQ/W!ur@\!sQ/V!sQ@n!sQ/UO!#7vF3?O1S4F!v$%G!sf/N!t9@_!v0+!#E-DB!{b51!#3S3!}F0!$&O<!t`=7!t0'!x8?!un,!#K>+!xGD4!wt0R!tT@~!sQ/Q!{a=Z!sL,P!sL<4D!tk&!#[y=32!t@/T!z4@!ya0S!y6E!#ab%!s[-M!ykH1=Q2YO!yi$H!sh0!#PN4=!xv-!xj%{!xd6!s$%!tG&g00VK!tF+1w!#p?$4IO2!sF+X3S4J!sI,~Q28!sd-Y[S4K!u23!#?c-!s%2=!s54!#80$H!tx<!s$+S4LO1S4MO2Q1wQ!s3%N!tw'Q!tr&I!tr%!#>-4!s%W=Q26!tfE!s$2!xA'!v5&!#?g;!s%%3!#Bu42!u4K!#Ay=1!x/-[CS4OQ1wQ25O1S4P!#<R6!#>^-=Q!#pU,!w>$Q!s3/R!w9+!zs&!uX&!s?$!#4s0!tE%!t7/!sq/!#<D$!sP6=Q!$$:+Q49!sK9!su%!#CF,Q47!sP<3Q!#B/-Q4=!sP>1=Q4;!sS,O1Q4C!tQ?!#?x,Q4@!uH;!#BA+!xL@=!#?,$1S4S!tQ/S4T!s/$!t'2=Q!s>%!s3&!sj+!tD,!sl0!si9!s\5!s++!#xE:!u9=!y[+3Q4GO1S4U!sZ'S4V!sm2!vH:!sm+4VO1S4W!tGI!sd'!t?'S4XO1S4!#68%Z!tE6!z|1!xD213Q4!#\P3!#3h$KO1S4[!{J?Z!u#A=Q!te'\!te6!sv6\!svA!sK%!ue$]O1S4!#>/0!{OA!sR0S4_!t~:!zR&`O!t~H!sM-!vv4!#:H-!sT%!$#O$4!#JU6!u2@!sh,!sa6Q3j!xW:!s?$!#@30!t,6!t&'!#a8$S4bO1S4!#`#,!uj4!#`C0!yx;!#=;-=Q4!#f-0!#vh/!#Hh/!w&5!vi2!#Ww8!|<C!u^/d!sg7!s$+!wO+JQ4[!s}$4!t,%2`O1O3g00\kS4dQ2:O1O3!s$~!s$~!s$5S4e!s;7fQ10!u`$g00]KQ1tg00^mS4gg00`_S4hg00bRS4i!w{43!s54=Q3O!w<;S4jQ!$HA,Q!$GA,Q1ng00dDS4k!|$:=Q3m!sw5lQ29g00eoS4mQ2=Q1aO1Q29Q4mQ2DQ4jO1S4n!s7'!#OZ84!$C?&3!s_,!y~83r!tN3!t8-_!s4,=Q1b!s40c!s40d!s4,U!sg-IO1S4o!s7'~!tZ1!w11!$BI0S4pO1S4q!sX&!sj,=Q1e!tH0f!s40g!s40h!s40i!s4+!s~+!#V8'!u12H!tF3!sX:3=!sO3!s8+2=Q1j!tN0k!s40l!s40mO1Q4dQ4m!}PeS4r!yV%gUS4sg00i=S4tQ2CQ1LQ!$F>&4sQ4tQ!$Ej%U!s:0!$Cu$[!s:0!$B~$b!s:0!$AT$e!s:0!$@T$j!s:0!$?c$q!s:0u!s:$~O3!uk$s!uk5Q!#4x$!$8k/!u7$4!$?P,!$FT-!$E{,2n!{`,!sD&!$E6&!#Y@0!$C2'!$B;-!$Ab=!#8c,!#8i%!#J54!s$,!tN/!uf%!#aO33!uo%Q!#4p6Q1nO5S4uQ4dg00jeS4vO1g00lO!s8%n8S4w!yL,!s-$wO1O3S4xf0!s5$v!s=,!$Ts'9O2S4yf7g00nXQ1tO1S4zf8p,5modelp,1Tg0141S4{g014KS4|Q4|g014kS4}Q10!s}$O2S4~g016VS50O2S51g018?S52Q4~Q50Q52Q!sT,Q!u<$!s_%4Q4xO4S53O2Q1DQ!s_%_Q1tQ4gg01:GS54Q4hQ4iQ4kQ!#6Z1!yC&!#6b1O5!t++7Q53O3dQ4{Q!u-$!#8R&!u--55!s3$w!s3%6Q52Q!s9,Q52!sY3!vj,O4!w'+4S57!u7&6g01:gS58g01<LQ4uO1S59!tq0!wa+Q57O3df4f3g01>1S5:Q4vg01>RS5;Q1tf7Q4yO3O2S5<Q5<p,2Hhp,5HlazyQ1@Q1CQ1p!x9+;O2g01@@!tB$f1O3Q1sQ!$ZN,<O2f1f3O4Q1DQ1Cf2g01AfS5=!sH+=O2f;Q59O3O3g01HoS5>Q1:g01c2S5?!$WF%2{O1S5@O2S5AO2S5BQ1;g01e[S5CQ1AQ10Q1BO1S5DO1S5Eg02HoS5F!tY$;g01X`S5G!sI$pB0000Q!t3$Q4pO2S5HQ1OO4Q5E!vk$Ef0g01`YQ5Dg02m^S5IO2S5JO3i201opB0120g02oL!v|,!t8$f4Q!sq&S5Kg031>!v$/?O2f4g032cS5!s`-1`Q4PQ4RQ4pQ1Of2Q4{Q1A!#>s%1R>S5MQ2:Q!sY1O3!w=$ihS5Ng024>S5!}H%24ZS5P!yO%5PO1g02FKS5Qg01U?S5R!s8$5dS5SQ!s3&90S5Tg026fS5U!s;'7QS5Vg0280S5WQ5Wg028PS5Xg029TS5YQ5Rg02:?S5ZQ5RQ4PO2g02:bS5[Q!s9&!vw$\O4g02;lS5]O7g02<oQ!t3&Q5XO2S5^g02=Qf0!un%4wQ54O2S5_Q1DQ4wg02>Cf0f2O2Q54O3dg02>oQ5RQ2rf1O3O4S5`i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1v!w7$!tn$af0i247__arith!sG$4i257liafas!sX%5Q5aeQ5NQ!w%$Q!v|/Q5Q!uC&!vm%Q5T!uV,VQ!vY$Q5XQ!vO'FiS5bQ5RQ5\!vE'!yq$cO3S5dQ!v[,RO2O4Q5]O7Q5^Q5`!uR%!uF%!u=+g01kjS5eQ4p!sn&f!s`$f0!u?%!u4&1vQ!sJ$g02GLS5gQ1OO1S5hO2!sT$eO=O6!{^%Q5KQ5JO3g02Db!zy/!},$if5!zD1_!#9='4MQ4NQ2|Q1Of3!{#-Q!zz6_O3O2!vmf!vI'MO2S5j!vZ,2|O2S5k!v]EQ4M!sS$!vM2!thg!xR%kQ5cO3!th$!s7%j!u&'NO2O3!tpF5eQ2|!xJ$!x1$M!s`$S5l!xR:2|Q!xE$5lO2eO>!|R+CbS5mQ1tf5g01jDQ5i!#e\/!vO$nO2!#5[%4!xo$GlS5oQ1;Q1ofAQ1HO2!s3$D!}Z$!ss$7!#6A%5eQ20Q1:f0O2S5p!sv&q!sv/i261bpB0126f0!$hV$f!z4&!su+6!su-!tc'rO2S5s!sn,!wc&5R!wf3g025FQ5Rf1O2S5t!wmNg02;IQ5RQ14O2S5uQ5kO3S5vg02HHS5wg02<L!sT$u!x+&5@O2O3S5x!x/Bi274__x1!un$7!t1$D!sf$ef0!uV$Q5?f0!su&pB1127f0Q21O!sl%4i28;!#46%_de!#4{$8!sj'rQ5AO3Q5o!s4'R!vk09!vk%f0!wL191z!t\$9f1Q5Af0O6i2:1H!t%$:i2;3H!#5J%;!s+%!sz05f1!y8/34^!~4&f6f2Q5HQ4IQ5I!|NIg02A;S5y!wd9!~TE2!y0$z!|j$c!wN+!s^@cg02A_S5{g02BF!sq,!#H1%!$\~$5|O2Q1:O3S5}!s}&!xO=g01U]S5~Q1vQ2r!}]$g02BiS60Q4Ig02CEQ5|!t/$9O1O2S61O2O2S6!}t362!#9V%g02PbS6!$vx$EQ1Og036HS64!#Q{$65!$w;$5R!t-$36hS66!tI'S67!}o$QgS68Q1E!y%&1EO1Q5g!s]%O1!s}$Eg037E!ya'gf1!sI$f0O1!$xC%Ef1f0!xS$7b!s1$2O3i2<1y!yT$<i2=1x!s1$=Q1OQ4IQ4{Q!#:k&69Q65Q67g038!tS%!s+$5RQ64Q5Rf0!s_&5g!s:$6Q2rf0O2!s<%g038j!sw$IQ69O<O<g039W!v},1Z:S6:Q5~Q60!up,;!uB&67Q4I!#9V$!w\$4I!y@%6<!sG,2rO3O2O2Q67Q5Rp-0p-0!yi$9Q5Pg03:9g03:e!~y$3;N!s-%<!}v$2>!y>%2g03<XS6=!uU$!#_o$O2O3Q!s8&HO2!v[$=AO2!{p'O3!{r,t!{m-6BS6>!zv7g03=mS6?!{:9!|H8g02[bS6@!sB7f3O6S6A!|3BuQ5w!|`,O7Q!}YXc!}N$z!}N'!t_:4O6!t1%GQ5WO1!szEwQ5u!th'8!}K;!#6l$i2>4__p!#6z$>i2?4__p!yz%?!xa,!y_$f1!y2%f0!yR-6<f2!y;$!||'f1O3!%4j$!#7P$!s+$>!s+$?f0!sh&1!ys$Q6;f1f2O4!#7m&@2z!~N%@i2A2H!s2%AO!#=R'!~J%FQ1BQ5IO2Q65O3ef1f0Q5C!ur$A!t{&1v!#93$!{[%B!#<e$Q5HO2S6CO2!#>D%6C!sG$!}l$!ui%9!so&4p!so/Q5A!sp&D!#8v$vQ6BQ5A!s]/NQ5O!vK&!#7x3!#<T+!{#9!#7nF1~O2!yC$!xG'S6E!y#+!{b:!{'D!#Go$!#=5&!yCE!y;%!u]&1vQ1~f0O2S6FQ6:f!vt%fQ5?f1Q5@O2S6G!v@%!x{3f0!va$D!#Jy$6HQ21!%,k%O3!#8=,8Q6:Q6H!s}'!w5$eQ6Cg02?NS6I!wl$!#EZH!}RW!#;z$\!#;zH\Q5{Q!#;PEQ!#;K+pO2Q60Q4pQ!#;4$!#;10O2S6JO6!zx'BO2S6KQ6I!{J$!#Cb9!z$du!#J;,8!#Mo'S6L!z$,!s}9!zJ-!w2^x!w2Ix!w22O8!zvC!zm%f0!uL$S6M!zz&1!#;E'2rQ5?f2!zu&N!w`%6N!w`&!{$+!{-+f0!zr'hi!zy8O2S6OO6!#3U00Q6B!sy$!#3;$S6P!#MZgd!v-0!z8<60Q5f!tM$S6Q!#B62QeQ6CQ!z0$!#6I'!tm+!z$X!yK-!#OiFx!#Oi%!xH/!xDF6M!uN$eQ6G!#Od$!v}%!wp9O2S6R!wl/!wY$D!sZ$eQ6KQ6OO6O=g03>Q!#I$6!v;%1;g01f9S6S!#UL'!}T$Tg01g_S6UQ4rg01iES6VQ1?!#x#'5NO3S6W!#;s$;Q1DQ1;f0Q6VQ1:Q4j!sF&XO!uT%6g02`2S6YQ11f0O1Q11!#ET$~!s`$1f2O1!#ER$!#<h%20f3f2O2!s/%1O2O3S6Z!v%%!sI,2!{[$!s/$0O2!#FC%1f3O1!sA$!#=P%S6[Q6Z!sB&4O1!t$$!sB&g02`Pf2!tJ%f0n20010!s#$12!s-%0i2B2b!{K%Bi2C2b!#?D$Ci2D1n!s1$DS6\Q!uR46[!wz$B!s+$C!s+$DS6]f!#5Y$!#bd$jO2S6^Q6X!#Gp%!#5v$6XO2O!#?/&:S6_!v}%Q6SQ6TQ4nO2Q6XO3eg021=S6`f8Q6WO2g022]S6a!sK$r!s;$f6O5!#Sv$1;Q!sO%!x42g03@;S6b!s<-O2dO3O2!x:/Q6b!t~'dO3Q1;eS6!{G$C!tf&!yR'CO2S6dQ!yM$!t:,3VO1S6e!y'&f!yK2f5!y<'!zO'3@^S6g!uf$d!#WV&O2S6h!s9'}O2S6i!z915B!sm'S6j!th&!w,%2|O2S6k!sS+Q!t&%!u&'DO2S6l!t6,f0O2!st-!tc'2WgQ6dQ1HO2S6m!ss/f0Q6k!sZ0S6n!s]%!#XC$Q!s5'Q5sQ6jQ4{!s2$BO2Q6g!sI'kO2g03B?!s6&2|O2O6Q1ofC!tB$f?!x7,gQ6m!tA,S6oeQ!s&$hg03Ca!tt'O6Q6ig03EB!vR$!sv%!v_&~!t;$Fc!w#-Q2}O3O6Q6`f9Q6fO2Q6!sq$4r!s6$f7!ya19!xM&!xE$!y6$?Q6e!yR&f4!y3/6l!y#32YO1S6p!y#&q!#3L25H!wC+!vI&H!#Hb$!sv+4qO2!sM$eQ6`f:Q6q!t~&lQ4r!s6$f8!t~1:!t~'p!t~-p!{R'5H!{47EO2S6r!{44KO1S6s!u3&t!u34!~9%IO2S6u!u>26u!u>0rQ4oO2Q6u!u>&;Q6t!u>&rQ4r!s6$f9!u>1;!u>'s!u>-s!}j+uO3g03HD!#8@&;f7!#ZB+4zf4f<Q6cg03Io!#3},rO2S6vO2f3!#5b%?g01TeS6wQ1@Q1@Q5~g03KSS6xQ1tg01F0S6yg01GPS6zf=!#32&l!#32,l!#32,{f<Q4zO5Q6yQ6zf0!tQ%M5S6|f<f8Q5IO3!sG$!u4$NVS6}f=!#L8$i2E5regs'!vg$EO2Q!tc-Q!t^$!s|&>!tT/O3S6~f=!tD2XQ6|f=f9!t?/Q6}f>!#ML,Eg02f\S70!u`%E;S71!t0+!xK&lO2S72!t,&!#z]&O2p,1TO3f0!tk6@Q6~f?!t]7?f;!t]3@!t]%!sj3AQ6~f@!sj/1!sj&@f<!sj3Af1O2Q!u<$Q!u7+BQ72fA!u+;!t:/CQ6~fB!t:/3!t:&Bf>!t:3Df4O2Q6\Q!#:}&6~Q72!#:r/72!#:r-!{5'{Q72!#cU$1;Q6~Q1;!u$3Gf0fF!u#8!#??&3P;!u,,FQ6~fE!u,/6!u,&EfA!u,,!$#X-!#{//f2Q!#<]+^Q6XQ1;e!tp,^!tp68f0Q6|fGfC!t-5!tz4Q`fQg03SMS73p,2BLO1Q4rfGf7g03U1S74Q5CQ1EQ1n!s+$!#l8$3V\S75f0Q4r!#uh%!#?^$Q!#v/&Q75Q1n!sE,dQ!%e$$QO2S76fNO6fEf2g03X@O:Q1pg03YlS77Q1og03[QS78!sU$g03[nS79f7O1O3O1Q!tt+O2g03]SS7:Q4rg03_>Q11Q1?O1!#b6$_ZQ74O4S7;Q76O3f7!vS&!#X0$;fRO2!s3$pQ!tD$Q!t?%SQ79f9!t:5Q!t5$Q7;f0O3f9!uf'f0Q1nfOO6!sn3RQ79f8!sn>Q1nO3f8!tc&CQ!$#n,SO2S7<fHg03a>S7=O3Q1C!$$\1TO2f0g03c;S7>!%\+-B!#~R$3e7!y&$<fHQ7=!#uO/!$/&&!s^-Q!$/F24{Q!$+;EQ!$Cy/!$Zf0=Q3!%LQ%S7?O2S7@!$2h0!$N9-=!$2q3!sA/!s2>!$3O7!sS8!t-D!u%%z!$40=!s$s!$5$,5n!$5}63!t|1!s25!uE8=!sY7!u{G!vS;!sM1!%<~3!s$~!s$$3Q4f!$7}$!$3>4!#dF%6Q58!{L:O3!{+E!{o6!t303dg01cOS7Ag02QMS7BQ1LQ1LO2S7CQ5~g02RnS7DQ7<Q7@Q5gQ1LO1S7EO3S7FQ5~Q!sM$Q!sH%5nQ!s@%GQ5OO2S7HO2S7I!$#q'63Q7CQ1vQ3<Q3<O2S7JQ!#pV'7B!t,$vg02RLQ1LQ3<!#:s%!sQ%K!s:&7KO<Q!$$ce!s|%LQ5[Q7L!#XPB7J!#XE&!#gy&S7MQ7AQ7FQ7Ig03f\S7NQ7!#32+7?Q7E!#K^/1;!#[v&eQ5pQ!#3A$O!#A?%6!#Y#_E!#Y#Iz!$%_,!#|Y&7?O2O3S7P!#Y2NF!uA+f1!u@&Q!#Y4:loO2S7!#Y401ofS!#OD$7S!#9Z$!v8'!#TD%S!vj-O2O2S7T!t6&UO2!$2Hf!v'&!xiE!th%3<!$+>62rQ7EO2eS7V!xY360Q7O!#`A+6!#^O~!#^O&7P!#^DY7Q!#^<3Q!#^-1!wn&60Q7U!#^5%!{C55eQ7O!v1$!up~!up7!{:%7PQ7L!$2+%!u{R!u3&Q!xW$!v'K!s[&U!uh,eO8!~t$CQ7HQ!#3$%GQ5OQ!~{12|!~{=q!~p~!~p;v!~Z\2|O2S7W!vM27!vM;!~B%7T!s^&XO2eQ!|J85q!yX~!yX8v!|J[W!|JOX!|J?5q!|J~!|JB5v!|JcW!|JWX!|J15NO4!s$%g03hCQ7<Q7=O2efFQ5:Q4vQ!$Ll$HQ7<O3O2O=Q6|fHQ5BQ5IO3g03j1fSfHfOO3O6!#Jv%7<!sK$fD!#PA$!#Jr/g03koQ1tfTQ79f:!#L?-Q6|fIfE!s[$S7Y!#B%/!#PE6mXS7Zf0!t-0!#PN9ZQ1n!sN6!#PW&TO2fQO6f0O8!u9'!#N=,!tx'!#N=4!tr0O4!sV&UQ79f;!$/C$<!u0%g03o<S7[!t>&VO2S7\!s3%Q79f<O1O2S7]!#PT%DQ1Ef0!&2f7!s%pn!#GXE!s$@S7^!w3,!wh%]!u8+Q!ue+WO2S7_f0O2Q!sW5n!sW/f0Q1]!sM14{!sA$^O2Q7\fSO6Q7]g03oS!vT$6!vc'!w@$V!vk'3O2g041@!s;2!#bG$!#Tc&!t^'!#dH%1ofW!$CY-1;!$Bt&!#X0&fS!y',WQ79f=!xS%H!t<%_!s;+Q1H!uU/g043IS7`Q1H!$7{'D!#Hp,`Q1HQ1nO2!$7e%!$eX$!%Ku%7aO2S7b!#I,,`Q5gQ60g043aQ1HQ2rQ6v!{G$a!#I6%7aO2!#I&czQ5{!#F0&a!$N8D7b!#I#2Q7_fTO6O4!#f_'1of1Q!&5F044Cf2f>Q6|fMfI!~Z$f1f0f5f3O7i2F2Q!s|%Fi2G3HL!tB%Gi2H5vals!s5%Hi2I2HK!s2$Ii2J3HK!td%Ji2K3HR!s3%!sF%KQ6Xf0O6!s3$:O9Q72!s5,i2L5Hkeep!wi$Li2M3Hms!s3$M!$>0$n21!#vA$1012!#vJ%!sF$:i2N2R!xJ%N!sR'01!sR,12=000i2O1e!t;$Oi2P3A1!tj%Pi2Q3A1!uE%Qi2R3A1!un%Ri2S2A!s?%Si2T2MC!s2$Ti2U4Hd!$Ep%Ui2V4Hsrc!s4$Vi2W3!sA'W!#``24!#fe$g02hBQ4uO1O2f!#`f8ei2X3EQM!uK$X!s+$Ii2Y2HR!s2$Yi2Z2M!uu%Zi2[2R!s2%[OMi2\2KN!tN$\i2]3Hhi!s3$]i2^3Hlo!s3$^!sx%!sr'_2P!sf%_i2`2HL!s2$`i2a1!tO%ai2b1!tH%bi2c4val!wa%co").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rf_segE : forall vals R M,
    length vals = 135%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srE0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knD ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1c508) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
  Proof.
    intros vals R M HL P0 HR HK.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi.
    run_blk scr0 135%nat.
    set (dst := Z_to_bv 64 (bv_unsigned sp0 - 546)).
    set (src := Z_to_bv 64 (bv_unsigned sp0 - 952)).
    (* [comment removed for export] *)
    krdv HK 0%nat (-952)%Z 1%nat Hd0. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-951)%Z 1%nat Hd1. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-950)%Z 1%nat Hd2. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-949)%Z 1%nat Hd3. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-948)%Z 1%nat Hd4. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-947)%Z 1%nat Hd5. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-946)%Z 1%nat Hd6. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    krdv HK 0%nat (-945)%Z 1%nat Hd7. { apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia. }
    unfold adenot, v_addi in Hd0, Hd1, Hd2, Hd3, Hd4, Hd5, Hd6, Hd7.
    cbn [a_base a_off edenot ev ENV] in Hd0, Hd1, Hd2, Hd3, Hd4, Hd5, Hd6, Hd7.
    rewrite P0 in Hd0, Hd1, Hd2, Hd3, Hd4, Hd5, Hd6, Hd7.
    assert (Hsrc : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) M src (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))) = Some DIG8).
    { subst src. replace (bv_unsigned sp0 - 952)%Z with (bv_unsigned sp0 + -952)%Z by lia. rewrite <- DIG8_bytes.
      apply rdn_app_Z; [exact Hd0 | | lia | lia].
      apply rdn_app_Z; [at_addr (-951)%Z Hd1 | | lia | lia].
      apply rdn_app_Z; [at_addr (-950)%Z Hd2 | | lia | lia].
      apply rdn_app_Z; [at_addr (-949)%Z Hd3 | | lia | lia].
      apply rdn_app_Z; [at_addr (-948)%Z Hd4 | | lia | lia].
      apply rdn_app_Z; [at_addr (-947)%Z Hd5 | | lia | lia].
      apply rdn_app_Z; [at_addr (-946)%Z Hd6 | at_addr (-945)%Z Hd7 | lia | lia]. }
    assert (Hdst : store_ok (run_segments RSEGS rc_inp rc_sp rc_mb) M dst 8 = true).
    { pose proof (kwr_store_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) _ knE ltac:(let i := kidx knE (is_kwr_cov (EVar 0) (-546) 8) in exact i)
                    _ _ _ (-546) 8 HK eq_refl ltac:(lia) ltac:(cbn; lia)) as Hst.
      unfold adenot, v_addi in Hst. cbn [a_base a_off edenot ev ENV] in Hst. rewrite P0 in Hst.
      subst dst. replace (bv_unsigned sp0 - 546)%Z with (bv_unsigned sp0 + -546)%Z by lia. exact Hst. }
    assert (MC : mcH M dst src 8 DIG8).
    { constructor; subst dst src; rewrite ?u_small by lia; try (cbn; lia).
      - exact Hsrc.
      - exact Hdst. }
    lazymatch goal with |- realizes _ (mkCfg (mkst ?Rc _ _ _) _) _ =>
      assert (A1 : getr Rc 1 = (0x1c508 : word)) by (regv HR (1 : reg); apply bv_eq; reflexivity);
      assert (A10 : getr Rc 10 = dst)
        by (regv HR (10 : reg); subst dst; ed_lin ltac:(cbn [ev ENV]; rewrite ?P0); f_equal; lia);
      assert (A11 : getr Rc 11 = src)
        by (regv HR (11 : reg); subst src; ed_lin ltac:(cbn [ev ENV]; rewrite ?P0); f_equal; lia);
      assert (A12 : getr Rc 12 = Z_to_bv 64 8) by (regv HR (12 : reg); reflexivity);
      destruct (CopyTargetUWindow.ref_memcpy M dst src 8 _ (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb)) MC Rc (0x1c508 : word)
                  ltac:(apply ret_ok_even; reflexivity) A1 A10 A11 A12) as (R2 & Hms & Hkeep);
      clear A1 A10 A11 A12
    end.
    after_memcpy HL Hms Hkeep.
    assert (HK2 : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) (wbytes M dst DIG8) knF0).
    { subst dst. rewrite <- (memcpy4_denot vals M P0).
      eapply (carry_after (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M logM4 knE [] knF0 [] []);
        [vm_compute; reflexivity | | exact HK | constructor].
      cbn [log_flat logM4].
      repeat match goal with
             | |- flat _ _ _ => apply flat_intro; cbn [edenot ev ENV]; rewrite ?P0; lia
             | |- (_ <= _)%nat => lia
             | |- True => exact I
             | |- _ /\ _ => split
             end. }
    clear HK.
    pose proof (env_app_know (run_segments RSEGS rc_inp rc_sp rc_mb) vals (junk_vals R2) (blobs_ev BL) (wbytes M dst DIG8) knF0
                  ltac:(rewrite HL; vm_compute; reflexivity) HK2) as HK.
    clear HK2.
    set (vals1 := vals ++ junk_vals R2) in *.
    assert (HL1 : length vals1 = 167%nat) by (subst vals1; rewrite length_app, junk_vals_length, HL; reflexivity).
    assert (Q0 : vals_ev vals1 0 = sp0) by (subst vals1; rewrite vals_ev_app_l by (rewrite HL; lia); exact P0).
    clearbody vals1.
    change (Env (vals_ev vals1) (blobs_ev BL)) with (ENV BL vals1) in HR, HK.
    eapply (rf_segF vals1); eassumption.
  Qed.

  (* [comment removed for export] *)
  Ltac memcpy0_step HL P0 srcZ :=
    let dst := fresh "dst" in
    set (dst := Z_to_bv 64 (bv_unsigned sp0 - 546));
    lazymatch goal with HR : regs_ok _ _ ?Rc |- realizes _ (mkCfg (mkst ?Rc _ ?Mc _) _) _ =>
      assert (MC : mcH Mc dst (Z_to_bv 64 srcZ) 0 [])
        by (constructor; subst dst; rewrite ?u_small by lia; cbn [length]; try lia; reflexivity);
      assert (A1 : getr Rc 1 = (0x1c508 : word)) by (regv HR (1 : reg); apply bv_eq; reflexivity);
      assert (A10 : getr Rc 10 = dst)
        by (regv HR (10 : reg); subst dst; ed_lin ltac:(cbn [ev ENV]; rewrite ?P0); f_equal; lia);
      assert (A11 : getr Rc 11 = Z_to_bv 64 srcZ) by (regv HR (11 : reg); reflexivity);
      assert (A12 : getr Rc 12 = Z_to_bv 64 0) by (regv HR (12 : reg); reflexivity);
      destruct (CopyTargetUWindow.ref_memcpy Mc dst (Z_to_bv 64 srcZ) 0 _ (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb)) MC Rc (0x1c508 : word)
                  ltac:(apply ret_ok_even; reflexivity) A1 A10 A11 A12) as (R2 & Hms & Hkeep);
      clear A1 A10 A11 A12 MC;
      after_memcpy HL Hms Hkeep;
      change (wbytes Mc dst []) with Mc
    end.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rf_segD : forall vals R M,
    length vals = 103%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srD0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knC ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1c508) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
  Proof.
    intros vals R M HL P0 HR HK.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi.
    run_blk scr0 103%nat.
    memcpy0_step HL P0 0x10298%Z.
    lazymatch goal with |- realizes _ (mkCfg (mkst ?R2 _ ?Mc _) _) _ =>
      pose proof (env_app_know (run_segments RSEGS rc_inp rc_sp rc_mb) vals (junk_vals R2) (blobs_ev BL) Mc knD ltac:(rewrite HL; vm_compute; reflexivity) HK) as HK2;
      clear HK; rename HK2 into HK;
      set (vals1 := vals ++ junk_vals R2) in *
    end.
    assert (HL1 : length vals1 = 135%nat) by (subst vals1; rewrite length_app, junk_vals_length, HL; reflexivity).
    assert (Q0 : vals_ev vals1 0 = sp0) by (subst vals1; rewrite vals_ev_app_l by (rewrite HL; lia); exact P0).
    clearbody vals1.
    change (Env (vals_ev vals1) (blobs_ev BL)) with (ENV BL vals1) in HR, HK.
    eapply (rf_segE vals1); eassumption.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rf_segC : forall vals R M,
    length vals = 71%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srC0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knC0 ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1c508) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
  Proof.
    intros vals R M HL P0 HR HK.
    pose proof SPlo as Hlo. pose proof SPhi as Hhi.
    run_blk scr0 71%nat.
    memcpy0_step HL P0 0x103df%Z.
    lazymatch goal with |- realizes _ (mkCfg (mkst ?R2 _ ?Mc _) _) _ =>
      pose proof (env_app_know (run_segments RSEGS rc_inp rc_sp rc_mb) vals (junk_vals R2) (blobs_ev BL) Mc knC ltac:(rewrite HL; vm_compute; reflexivity) HK) as HK2;
      clear HK; rename HK2 into HK;
      set (vals1 := vals ++ junk_vals R2) in *
    end.
    assert (HL1 : length vals1 = 103%nat) by (subst vals1; rewrite length_app, junk_vals_length, HL; reflexivity).
    assert (Q0 : vals_ev vals1 0 = sp0) by (subst vals1; rewrite vals_ev_app_l by (rewrite HL; lia); exact P0).
    clearbody vals1.
    change (Env (vals_ev vals1) (blobs_ev BL)) with (ENV BL vals1) in HR, HK.
    eapply (rf_segD vals1); eassumption.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rf_segB : forall vals R M,
    length vals = 39%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srRF0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knLF0 ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x14b40) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9LfRefused ()) [] "#&RXp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000PS11g0013S12g001QS13Q!s%1g0026S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g002[Q!sw$3GS1=!sn$!sf&>O1S1?Q1;O2S1@Q1;g003lS1AQ11Q12Q16!sN%BO1pB1!tw$Cg004NS1Dg004hS1Eg005GS1FQ1;f2O2g005gS1GQ!s%~!s%9g006FS1H!u%%I!s,%JO1S1KO1S1L!s7%MO1!s$%S1NO1S1OO1S1PO1S1Q!s@,RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1d!t/%eO3Q1D!w7%6eS1ff3Q1HO2p,3sp0O3g008FS1gg00:3S1hp,2BLf4O2g046;S1if3!sK$=jS1jg00?Wg00@Pg00B\p,4RCa1O1g00D<!s4/E[!s4+O4S1kQ!t#'5O2f3g0488S1lO4p,4SPlog00I6S1mg00IRS1nQ!zL4!s%p=!s%O!{#&oO1S1pO1S1q!s7%r!x3'!s$,S1s!s;5!s$QS1tg00J0S1uQ1:!wk&2S1vO2!vJ$hiQ1mQ1vQ!vC~!vC%!s%A!~Z$wO1S1x!u,%y!u<1z!uO5{!s,%|!s@3!s$?S1}!~G$JZS1~g00K:S20g00LbS21g00NJS22g00R5S2!{>$1g00S[S24!tz-!x6%!s2+5O1S2!s'$6O1S27O1S28!tC-2S29Q1Mg00P1S2:!w0$!y&2!yZ29O1S2;!u+-2<!u;02=O3Q1~Q20Q21Q22Q!tz&Q!tu03Q!tU'S2>!tX'?Q1MQ!tS&3!uJ1!uV2!s%/!uO$@O1S2AO1S2BO1S2C!t$%DO1S2EO1S2F!s7%GO1S2H!tz,IO1S2J!u#G!tR$!v^%KO!v^0L!u+%g00QWS2MO1!uvJKO1S2NO1S2OO1S2P!sv'Q!u|-=!s%O!}F0S2R!s5/!s;'S!s,%T!trF!vc%O!td&U!td$T!uRJB!t>'V!sf'W!uL0!zL%X!sJ%Y!wFM!xP$Z!uI-2S2[!yL7!yI5!|&2oO1S2\O1S2]O1S2^O1!s$;S2_!toJ!s%%!y:$`O1S2a!tw1b!xG1!}c5!s2n=Q!xY%O1S2cO1!s$aS2d!xfJ!uh2e!{1[!#3}4!s%=!uV?S2f!sC=!s$/S2g!uYG!#;N+2S2h!z74!u0+!s2e!#<x$2iO1S2jO1S2kO1!s$SS2l!w~I1=Q18O1S2m!se-2S2n!zp43!s/-!s212XO1S2!|e$pO1S2q!tR'!#>z1S2s!tcM!t-%>O1S2tO1S2u!sr02S2v!tp$3Q1JO1S2w!t$>y!sW%x!#349!t;+=Q2rO1S2!#=z/!u/%zO1S2{!#69F;!tr/|!tA&!#8jJ=Q!wN3}!#=9$T9S2~g00U_S30!sb,:Q24Q2PO1S31O1O3S32!#6PL`O1S33!uZ+34!t@$35!u&$~Q!t6413!s%1p!sa,6!s1&3S37!xQI!tG%S38!s,%9!tJ%:!tJE!~W%5O1S3;O1S3!#?i%S3=O1S3>!tS%?!u|MuO1S3@!w;03A!yq'!vA$B!uHJ!sk$S3C!sn,D!sn'_O1S3E!#9BL3Q!{[$3FO1S3G!tk1H!s{'^O1S3I!tkJGO1S3J!sn/K!sn']O1S3L!vPL!tc%M!tc1N!ss'\O1S3O!tcJMO1S3!z|$Q!sq,R!sq'[O1S3S!tfI3<!t^1T!~J->O!w^$U!sp@3=!sa'V!#3,<!v#1!s/%2!{m&S3W!tQ-!s$-S3X!vzM!{9$YO!uB0Z!t_-!#8j$3[!w#J!sp$S3!w[$]!sv'^!sv${!#4>IX!t[1_!#8f63Q!#J$-S3!|E$a!t/@2qO1S3b!s{%c!s{$!#H[=2>!sO%d!wbC!#7u,2!|-$eO1S3!#>H9S3!#>83!#7Q$!#8q82!{_$hO1S3iO!v30j!#4eC!#F8$S3kO1S3lO1S3mO1S3nO3S3o!tSG3Q!tC/S3pO2S3qQ1MQ!#6p4!sf913Q!u3%r!u31s!vr&!#:B6!v,92!#4@,S3tO2S3u!skT!st,EO1S3vO1S3wO1S3x!t'/yO2S3z!u]$o!wrM!t%+D!sr/{!s1,|O2S3}Q1JQ!#EyY=Q!#E5:S3~!s9440!wiJ!t$$!v&$4!s^$2!sm-2S43!{e,3P!t$%4!w4L4!tb25O2S46!vy@2IO2S47Q1JQ!#6=;3!th$8!{hD!tV&>O1S49!tV/:O1O3S4;!~\>O!uu%<!y{>!sT-q!sT%=!sTH3]!sT%>!sTE3>O2S4?!s}Ik!s}%@!u%IV!sT%AQ1MQ!v$?!vl/2@O1S4BO1S4CO1S4D!y<'E!tB$!#G7=38!sO%F!sO$3Q1ZO1S4G!tE>x!sW%!#?a'YO1S4!#?aG!#J&&4J!si%!#?\'XO1S4!#?\=36!sW%M!sW'WO1S4N!tBG=Q2\!tC%O!s,%P!sq%Q!sq'QO1S4R!sqF2]O1S4SO1S4TO1S4U!so%!#>a$!#<0I1=Q2iO1S4!#>^-2S4X!~',!sR,!s[-!s%+4TO1!s$9S4!#Y7G3Q!tJ,S4Z!tM%[!z&L!#Q6,2S4\!ytD\!sO%]!w4'!vX$^!sW>Q!sW%_!sW'!w6$`!sW>C!sW%a!sW'RO1S4b!sW:4:O2S4c!w4-|!v#%!#X$=!|[$2S4e!t0'VO1S4f!}x>N!sW%g!sW'UO1S4h!~$Jj!xC-2S4i!sk'PO1S4j!y}I!#6S$S4k!sn,l!yx7=!y~'!s++=Q!#J7,1S4!#Q8-!s7$n!tP'g00VK!tO+1nQ17!t8%o!sF+X3S4p!sI,tQ1}O3S4q!sG+Y[S4r!u>3!#H&-!s%2=!s54!{{%!#XcES4sO1S4tO2Q1nQ!s3%uO2S4v!vo&!tx&I!tx&n!tT=!s%M=Q1{!tiE!s$23S4w!tb'!v;%!#CJ;!s%+3l!so62!u<K3e!sd6!sl+S4x!ww+[CS4y!s}$zO1S4z!#@C63!yn1!wh%BO1S4!v&2S4!#o~,S4}O2S4~!{E1!up&4}O2!#6e&S50!v<'y!#@h2!sw05!#@B$!sS7=Q!#ll+Q3t!sK9!sN$!#GG-Q3p!sP<3Q!#F&-Q3y!sP>1=Q3w!sS,O1Q45!tQ>!#D#-Q3|!uH;!#FQ+!xe@=!#Ax$1S5!#D~-1S5!#Yz$54!t-3=Q!sA%!s3&!sm+!s/+!so1!s$$!si4!s\5!s++4Z!se4!s$$!u<=!yt+3Q4PO1S55!sZ'S56!sm2!vK:!sm+56O1S57!tGI!sd'!t?'S58O1S5!#6k$5:!tE6!{,1!xG213Q!tH1O2Q1JQ23Q1KO1S5!#<~+!y'5!t</!u#7=Q!te'<!te6!sv6<!svA!sK%!ue$=O1S5>O1!s~F!s\%!sR0S5?!t~:=!sE%@O!t~H!sM-!vv4!#:x-!s8$3b!t&%A!tX/!t2B3!sh0!sa7Q2z!xW:!s?%!#AQ/!t,6!t&'!#h2$S5BO1S5!#vl+!uN4!sB/!yx>!#6{05B!u'02Q1G!#<Y%!#KO1!w&5!vi2!#]j8!|<C!u^/o!sg7!s$+!wO+pQ5;!s}$4!t,%2RO1O3g00\kS5DQ20O1O3!s$=S5E!sE?!s$~!s$HS5FQ10!u<$g00]KQ1kg00^mS5Gg00`_S5Hg00bRS5I!vz6!#Bo0S5JQ1iQ1lQ1eg00dDS5K!{+:=Q34!w93S5LQ1~g00eoS5!#E<$LO1Q1~Q5!#_@7!s|74S!s|3!t+,NO1S5O!sv'!#Ug8!}Q%!zF'!tF6!s%'39!t/3!sW,5?!s4/!{p%!s4%3Q1N!s40O!s4,J!t@02\O1S5PO1S5Q!s?&3o!s/'a!s/&!sA+2g!sA'?!u-4!#4&-3Q!#[I4!sW0!#QM$!sj16O1S5R!s<+!tL+!uR2!u6+=!tl3!sX+3L!s/'I!sJ4B!se'3Q1a!vB0b!s40c!s40dO1Q5DQ5M!};A!s$GS5S!z=%gUS5Tg00i=S5UQ29Q1MQ!$2^&5TQ5UQ!$22%J!s:0!$0@%!#4u,!s?&!#U2$T!s:0U!s:6!$,c$Y!s:0!$+u$_!s:0!$'8$dO3S5V!s=-!#Ow$gO3S5W!s=-!#~N$lO3S5X!s=-!#|3$sO3S5Y!s=-v!#8v&S5Z!s=-x!#Fm+[!s=-!#y:0S5\!sB-}Q1MQ32O3S5]!s=,!#wi$37O3S5^!s=-:!s=$?O3S5_!s=-A!s=$BO3S5`!s=-D!s=$EO3S5a!s=-H!s=$IO3S5b!s=-K!s=$LO3S5c!s=-N!s=$OO3S5d!s=-R!s=$SO3S5e!s=-T!s=$U!wO/!#qE$!#pQ&!s:&Z!s:$[!s:0!#o<'S5f!s=-_!sQ$aO3S5g!s=-!#n0'S5h!s=-d!sT$g!t#0jQ!#dQ,!s:&!#k?/!s:&!#jf4!s?&u!s?;z!t$6}Q1JQ!#gV&!s:%!#fu$!#fh&!s:&6!sb6z!t7;j!s?;q!s?:!#fr05TQ!{k,!{]+!{O+!{A+!{3+!z}+!zj+!z\+!zN+!z@+!z2+!y|+!yn+!y`+!yR+!yD4!#c=&!s:&!yD$!#bx&!s:&!yD$!#bI&5TQ!y6,!y$+!xr4!#sj8!#AP-!$2|:!vd/8Q!#_J,!s:&<!w9;=!s?;>!s?;?!s?;@!s?;A!t_6!#gU/!s:&F!vy5!#f{$!vy1!#fL$!vy/UQ!#f/$!#f#&!s:&Q!s:$R!s:0!#ds/!s:&X!sN$!#7D/!#c/0!s:&\!u&6]!sN$^!s:0!~\$!#b%&!s:&a!s:$b!s:0!~m$!#aG&!s:&e!s:$f!s:0g!s:$h!s:0i!s:$j!s:0l!s:$nO3Q5DQ5T!#;~d!s$~!s$<Q!#Hj%!#`k%Q!#`S&Q!#^~+!#]K'!#[u%Q!#Zk'!#ZP-51Q54O2Q!#Hs4Q1eO5S5iQ5Dg00jeS5jO1g00lO!s8%n8S5k!#?d+!s-$k!#;M$lf0!s5$j!s=,!$SD'9O2S5mf7g00nXQ1kO1S5nf8p,5modelp,1Tg0141S5og014KS5pQ5pg014kS5qQ10!s}$O2S5rg016VS5sO2S5tg018?S5uQ5rQ5sQ5uQ!sT,Q!u<$!s_%4Q5lO4S5vO2Q1DQ!s_%_Q1kQ5Gg01:GS5wQ5HQ5IQ5KQ!#IG$!y?&!#IO$O5!sr+7Q5vO3dQ5oQ!tt$!#Jg&!tt/x!s3$!#sy$5y!tf$!s9+Q5u!sY3!vX,O4!vq+4S5z!t}&yg01:gS5{g01<LQ5iO1S5|Q1l!wF,Q5zO3df4f3g01>1S5}Q5jg01>RS5~Q1kf7Q5mO3O2S60Q60p,2Hhp,5HlazyQ1@Q1CQ1g!wv+;O2g01@@!t9$f1O3Q1jQ!$X\,<O2f1f3O4Q1DQ1Cf2g01AfS6!x`,=O2f;Q5|O3O3g01HoS62Q1:g01c2S63!$U`%3lO1S64O2S65O2S66Q1;g01e[S67Q1AQ10Q1BO1S68O1S69g02HoS6:!tY$;g01X`S6;!sI$pB0000Q!t3$Q3`O2S6<Q1PO4Q69Q1DQ69f0g01`YQ68g049cS6=O2S6>O3i201opB0120g04;Q!$[H'Q!t8$f4Q!sq&S6?g031>!v$/?O2f4g04=CS6@!s`,1G!s%|!#gN>!s$>S6!#Y4%S6BQ4zQ4}Q3`Q1Pf2Q5oQ1A!#Rk%1R>S6CQ20Q!uE/6BO3!y%$ihS6Dg024>S6E!~q$24ZS6F!{2%6FO1g02FKS6Gg01U?S6H!s8$5dS6IQ!s3&90S6Jg026fS6K!s;'7QS6Lg0280S6MQ6Mg028PS6Ng029TS6OQ6Hg02:?S6PQ6HQ4zO2g02:bS6QQ!s9%!xc%RO4g02;lS6SO7g02<oQ!t3&Q6NO2S6Tg02=Qf0!un%5kQ5wO2S6U!|w$kg02>Cf0f2O2Q5wO3dg02>oQ6HQ2Mf1O3O4S6Vi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1mQ4z!tn&Wf0i247__arith!sG$4i257liafas!sX%5Q6WeQ6DQ!w%$Q!v|/Q6G!uC&!vm%Q6J!uV,LQ!vY$Q6NQ!vO'FiS6XQ6HQ6R!vE&5PO2S6YO3S6ZQ!v[+4}O2O4Q6SO7Q6TQ6V!uR%!uF%!u=+g01kjS6[Q3`!sn&\!s`$f0!u?%!u4&1mQ!sJ$g02GLS6]!#v6$6^O2!sT$eO=O6!}J%Q6?Q6>O3g02Db!|e/@O2S6_f5!zD1A!#Wa'4tQ4uQ3mQ1Pf3!{#-Q!zz6AO3O2!vmf!vI'tO2S6`!vZ,3mO2S6a!v]EQ4t!sS$!vM2!thg!xR%aQ6YO3!th$!s7%`!u&'uO2O3!tpF6[Q3m!xJ$Q6[!w+%O2S6b!xR;mQ!xE$6bO2eO>!|R+CbS6cQ1kf5g01jDQ6_!#yW-!vO%dO2!#7G$5w!xo$GlS6eQ1;Q1ffAQ1HO2!s3$DQ5kQ!ss%7!#8,%6[Q1uQ1:f0O2S6f!sv&g!sv/i261bpB0126f0!$h\$f!z4&!su+6!su-v!sk&hO2S6i!sn,!wc&6H!wf3g025FQ6Hf1O2S6j!wmNg02;IQ6HQ14O2S6kQ6aO3S6lg02HHS6mg02<L!sT$k!x+&64O2O3S6n!x/Bi274__x1!un$7!t1$D!sf$[f0!uV$Q63f0!su&pB1127f0Q1vO!sl%4i28;!#46%_de!#4{$8!sj'hQ65O3Q6e!s4'H!vk09!vk%f0!wL191z!t\$9f1Q65f0O6i2:1H!t%$:i2;3H!#5J%;!s+%!sz05f1!y8/34^!~4&f6f2Q6<Q5PQ6=!|NIg02A;S6o!wd9!~TE2MO2S6p!|j$Y!wN+!s^@Yg02A_S6qg02BF!sq,!#Q~%!$Ip$6rO2S6sQ1:O3S6t!t$&!xR=g01U]S6uQ1mQ2M!}`$g02BiS6vQ5Pg02CEQ6r!t2$!$T1$6wO2O2S6x!#3|2x!#9Y%g02PbS6yQ1DQ1EQ1Pg036HS6zQ5PO1S6{O3!xr&5!sA$hS6|!tI'S6}!}r$QgS6~Q1E!y+&1EO1Q6]!s]%O1!s}$Eg037E!yd']f1!sI$f0!#Ro$DQ1Ef1f0!xV$7b!s1$2O3i2<1y!yW$<i2=1x!s1$=Q1PQ5PQ5oQ!#:n&70Q6{Q6}g038!tS%!s+$6HQ6zQ6Hf0!s_&6]!s:$|Q2Mf0O2!s<%g038j!sw$PQ70O<O<g039W!v},1Z:S71Q6uQ6v!up+72!uB'}Q5P!#9Y$!w\$5P!yC%73!sG,2MO3O2O2Q6}Q6Hp-0p-0!tu$~Q6Fg03:9g03:e!~|$3;N!s-%<!}y$24!yA%2g03<XS74!s^$!#sF$O2O3Q!s8&HO2!v[$=AO2!{s'O3!{u,j!{p-6BS75!zy7g03=mS76!{=9!|K8g02[bS77!sB7f3O6S78!|6BkQ6m!|c,O7Q!}\XY!}Q$p!}Q'!t_:4O6!t1%;Q6MO1!szEmQ6k!th'8!}K;!#6o$i2>4__p!#6}$>i2?4__p!yz%?!xa,!y_$f1!y2%f0!yR-73f2!y;$!||'f1O3!%,'$!#7S$!s+$>!s+$?f0!sh&1!ys$Q72f1f2O4!#7p&@2z!~N%@i2A2H!s2%AO!#=U'!~J%FQ1BQ6=O2Q6{O3ef1f0Q6!z5$65!t{&1m!#96$!{[%9!#<h$Q6<O2S7:O2!#>G%7:!sG$!}l$!ui%9!so&3`!so/Q65!sp&;!#8y$mQ79Q65!s]/DQ6E!vK&!#7{3!#<W+!{#9!#7qF1tO2!yC$!xG'S7<!y#+!{b:!{'D!#Gr$!#=8&!yCE!y;%!~e'mQ1tf0O2S7=Q71f!vt%\Q63f1Q64O2S7>!v@%!x{3f0!va$;!#J|$7?Q1v!%,q%O3!#8=,8Q71Q7?!s}'!w5$eQ7:g02?NS7@!wl$!#E]H!}RW!#;}$R!#;}HRQ6qQ!#;PEQ!#;K'3`O2Q6v!u;$wO2!#F&2O2S7AO6!zx'6O2S7BQ7@!{J$!#Ce9!z$dk!#J>+1!#Mr+S7C!z$,!s}9!zJ-!w2^n!w2In!w22O8!zvC!zm%f0!uL$S7D!zz&1!#;E'2MQ63f2!zu&E!w`%7E!w`&!{$+!{-+f0!zr'hi!zy8O2S7FO6!#3U/6vQ79!sy$!#3;$S7G!#M]gZ!v-0!z8=v!|U$wO2S7H!#B617HeQ7:Q!z0$!#6I'!tm+!z$X!yK-!#OlFn!#Ol%!xH/!xDF7D!uN$[Q7>!#Og%w!#3x0!wp/O2S7I!wl/!wY$;!sZ$eQ7BQ7FO6O=g03>Q!#I'6!v;%1;g01f9S7J!#UO'BO2S7Kg01g_S7LQ5Sg01iES7MQ1?!$3V'6DO3S7N!#;s$;Q1DQ1;f0Q7MQ1:Q5N!sF&OO!uT%6g02`2S7PQ11f0O1Q11!#ET$u!s`$1f2O1!#ER$!#<h%1uf3f!t&$uf3f1O2O3S7Q!v%%!sI,2!{[$!s/$0O2!#FC%1f3O1!sA$!#=P%S7RQ7Q!sB&4O1!t$$!sB&g02`Pf2!tJ%f0n20010!s#$12!s-%0i2B2b!{K%Bi2C2b!#?D$Ci2D1n!s1$DS7SQ!uR47R!wz$B!s+$C!s+$DS7Tf0Q1:!#RU%5NO2S7UQ7O!#Gp%!#5v$7OO2O!#?/&:S7V!v}%Q7JQ7KQ5OO2Q7OO3eg021=S7Wf8Q7NO2g022]S7X!sK$S!s;$f6O5!#Sy$1;Q!sO%!x42g03@;S7Y!s<-O2dO3O2!x:/Q7Y!t~'dO3Q1;eS7ZO3!yW%Q!yR-CO2S7[Q!yM$!t:,2tO1S7\!y'&]!yK2f5!y<'!zO'3@^S7^!uf$[!#WY&O2S7_!s9&3nO2S7`!z9166!sm'S7a!th&!#hZ%mO2S7b!sS+Q!t&%!u&'DO2S7c!t6,f0O2!st-!tc'2WgQ7[Q1HO2S7d!ss/f0Q7b!sZ0S7e!s]%!#XF$Q!s5'Q6iQ7aQ5o!s2$6O2Q7^!sI'bO2g03B?!s6&3mO2O6Q1ffC!tB$f?!x7,^Q7d!tA,S7feQ!s&$_g03Ca!tt'O6Q7`g03EB!vR$!sv%!v_&o!t;$Fc!w#-Q3nO3O6Q7Wf9Q7]O2Q7XQ7[Q5S!s6$f7!ya19!xM&!xE$!y6$?Q7\!yR&f4!y3/7c!y#349O1S7g!y#&h!#3L26<!wC+!vI&<!#Hb$!sv+3aO2!sM$eQ7Wf:Q7h!t~&cQ5S!s6$f8!t~1:!t~'g!t~-g!{R'6<!{47EO2S7i!{44jO1S7j!u3&k!u34!~9%PO2S7l!u>27l!u>0iQ5QO2Q7l!u>&;Q7k!u>&iQ5S!s6$f9!u>1;!u>'j!u>-j!}j+lO3g03HD!#8@&;f7!#ZE+5nf4f<Q7Zg03Io!#3}+!#S3$mO2f3!#5b%?g01TeS7nQ1@Q1@Q6ug03KSS7oQ1kg01F0S7pg01GPS7qf=!#32&L!#32,L!#32,rf<Q5nO5Q7pQ7qf0!tQ%M5S7sf<f8Q6=O3!sG$!u4$NVS7tf=!#L8$i2E5regs'!vg$EO2Q!tc-Q!t^$!s|&>!tT/O3S7uf=!tD2OQ7sf=f9!t?/Q7tf>!#ML,Eg02f\S7v!u`%E;S7w!t0+!xK&LO2S7x!t,&!#|1&O2p,1TO3f0!tk6@Q7uf?!t]7?f;!t]3@!t]%!sj3AQ7uf@!sj/1!sj&@f<!sj3Af1O2Q!u<$Q!u7+BQ7xfA!u+;!t:/CQ7ufB!t:/3!t:&Bf>!t:3Df4O2Q7SQ!#:}&7uQ7x!#:r0x!#:r-!{5'rQ7x!#cX$1;Q7u!s+$!u$1Gf0fF!u#8!#??&3P;!u,,FQ7ufE!u,/6!u,&EfA!u,,!$%+-!#|v/f2Q!#<]+UQ7OQ1;e!tp,U!tp68f0Q7sfGfC!t-5!tz4Q`fQg03SMS7yp,2BLO1Q5SfGf7g03U1S7zQ67Q1EQ1e!s+$!#l;$3V\S7{f0Q5S!#uk%!#?^$Q!#v2&Q7{Q1e!sE,dQ!%]A$QO2S7|fNO6fEf2g03X@O:Q1gg03YlS7}Q1fg03[QS7~!sU$g03[nS80f7O1O3O1Q!tt+O2g03]SS81Q5Sg03_>Q11Q1?O1!#b6$_ZQ7zO4S82Q7|O3f7!vS&!#X0$;fRO2!s3$gQ!tD$Q!t?%SQ80f9!t:5Q!t5$Q82f0O3f9!uf'f0Q1efOO6!sn3RQ80f8!sn>Q1eO3f8!tc&CQ!$%],SO2S83fHg04?>S84O3Q1C!$&K1TO2f0g04A;S85!%\M,!te$0g03e7Q1kQ83fHQ84!#uR/!$0V&!s^-Q!$0r25oQ!$,yEQ!$WP/!$np3=Q4!$X#'S86O2S87Q1IQ!%2w/!$<_-w!$$033!t1B3Q!$hJ+S88O2S89!%'w03!t74!$RH3!s>3!sG-4J!ta4!s$C!u%-6!$?L-!tK5!s58!s//!tu5!u/J!se5!sn;!tF14U!uWF!s$s3Q5F!$8w%!$4_5!#@,$5yQ5{!{/:O3!zgE!{R6!t303dg01cOS8:g02QMS8;Q1IQ1MO2S8<Q6ug02RnS8=Q83Q87Q6]Q1IO1S8>O3S8?Q6uQ8;Q1J!sX&@!s7$!sS%9!sS$JO1S8AO3S8B!sS'M!sS&C!sS,6d!sS$MO1S8DO3S8EQ6EO2S8FO2S8GO2S8HO2S8IO!$$I&6yQ8<Q1mQ6rQ5RO2S8JQ!#q''8;!su$mg02RLS8KQ1I!sN$oQ6HQ6rO2Q1MQ5R!#pB&!se$LO<!#X}as!#]{+!sy%M!#Y0B8J!#X}&!#hY'8:Q8?Q8Ig03f\S8NQ83!~\+86Q8>!#L;/1;!#\S&[Q6fQ!#3q$O!#At%6!#Y\_<!#Y\Ip!$&?,!#}9&86O2O3S8P!#YgN=!uA+f1!u@&Q!#Yi:loO2S8R!#Yi/1ffS!#Oy$8S!#:7$!v8'!#A,%J!vj-O2O2S8T!t6&UO2!$3$f!v''s!xfC!th&r!$+v62MQ8>!t^$!xV16vQ8O!#`s+6!#_%~!#_%&8P!#^vY8Q!#^n3Q!#^`1!wk&6vQ8U!#^g%!{@56[Q8O!v-$!up~!up7!{7%8PQ6s!$2a%!u{R!u3&Q!#3u$!v'J!s[&U!uh,eO8!~q$@Q8H!#5P,@Q1mQ1n!%o+$8V!#3v%W!#5X4Q8KQ1JQ8V!#5B%8V!#5S'!#5HeP!sy'S8XQ6QQ!#5HEW!#5H7BQ8GQ!#5C18Q8A!#5C?8O2S8Y!#5C~!#5CH8!#5C$Z!#5C\!u@$[!y92!#551!#5'28T!s^&\!#4ko8X!#4kH8V!#4k:A!#4k9Y!#4k~!#4k6Z!#4kZ[!#4kN\!#4k?Y!v-$!#4k~!#4k<ZQ8X!#4k_[!#35$!#4kP\!uh,!#4k&CQ8F!#4k,CQ1mQ5R!#4c%]!#4c9!#4R%!#4[k8M!#4PI]!#4P7EQ6E!#4P13mQ8D!#4P9g!#4E~!#4E9l!#4/[3mO2S8^!#4/S!s^%_!#4/pM!#4/H5R!#4/:D!#4/86g!}=~!}=8l!#4/Z^!#4/N_!#4/>6g!v-$!#4/~!#4/;6lQ8M!#4/_^!xT$!#4/Q_!uh,eO8Q6DO4!s$,g03hCQ83Q84O2efFQ5}Q5jQ!$`c$HQ83O3O2O=Q7sfHQ66Q6=O3g04C7fSfHfOO3O6!#\~%83!sK$fD!#bI$!#\z/g03koQ1kfTQ80f:!#^G-Q7sfIfE!s[$S8`!#TN/!#bM6mXS8af0!t-0!#bV88aQ1e!sN6!#b_&TO2fQO6f0O8!u9&!#`E-!tx'!#`E4!tr0O4!sV&UQ80f;!#[<$<!u0%g03o<S8b!t>&VO2S8c!s3%Q80f<O1O2S8d!#b\%DQ1Ef0!$_m%6BO1O1S8e!uM,!v&%_!sR+Q!t#+WO2S8ff0O2Q!sW5e!sW/f0Q1_!sM15o!sA$eO2Q8cfSO6Q8dg03oS!tn$6!t}&!uZ%V!u,'3O2g041@!s;2!#ri$!#e,&!t^'!#tj%1ffW!$S~-1;!$SA&!#hR&fS!wE,WQ80f=!vm%H!t<%_!s;+Q1H!uU/g043IS8gQ1H!$HE'D!#<N,gQ1HQ1eO2!$H/%1nQ3<O1S8hO2S8i!#<^,gQ6]Q6vg043aQ1HQ2MQ7m!y\$h!#JN&hO2!#JEcpQ6q!#GS&h!$^XD8i!#<p4ffTO6O4!#v|'1ff1Q!&EW04E5f2f>Q7sfMfI!|o$f1f0f5f3O7i2F2Q!s|%Fi2G3HL!tB%Gi2H5vals!s5%Hi2I2HK!s2$Ii2J3HK!td%Ji2K3HR!s3%!sF%KQ7Of0O6!s3$:O9Q7x!s5,i2L5Hkeep!wd$Li2M3Hms!s3$M!$NM$n21!$-^$1012!$-g%!sF$:i2N2R!xE%N!sR'01!sR,12=000i2O1e!t;$Oi2P3A1!tj%Pi2Q3A1!uE%Qi2R3A1!un%Ri2S2A!s?%Si2T2MC!s2$Ti2U4Hd!$V8%Ui2V4Hsrc!s4$Vi2W3!sA'W!#p}24!#w&$g02hBQ5iO1O2f!#q'8ei2X3EQM!uK$X!s+$Ii2Y2HR!s2$Yi2Z2M!uu%Zi2[2R!s2%[OMi2\2KN!tN$\i2]3Hhi!s3$]i2^3Hlo!s3$^!sx%!sr'_2P!sf%_i2`2HL!s2$`i2a1!tO%ai2b1!tH%bi2c4val!wa%co").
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
  Variable cw : Z.                        (* [comment removed for export] *)
  Hypothesis Mgot : cell M 0x22ed0 8 0x944b8.
  Hypothesis Mcanary : cell M 0x944b8 8 cw.
  Hypothesis Mnl : cell M 0x944db 1 0.

  Let E : env := ENV BL (valsRE sp0 sp0 tid R cw).

  Lemma evRF_junk : forall i, (i < 32)%nat -> ev E (6 + i) = getr R (Z_to_bv 5 (Z.of_nat i)).
  Proof. intros i Hi. apply (evRE_junk sp0 BL sp0 tid R cw i Hi). Qed.

  Ltac reg_caseRF :=
    cbn [nth srRF0 all_regs];
    first [ lazymatch goal with |- _ = edenot _ (EVar ?n) =>
              change (edenot E (EVar n)) with (ev E n);
              first [ rewrite (evRF_junk (n - 6)) by lia; reflexivity | idtac ]
            | |- _ => cbn [edenot] end ];
    first [ reflexivity
          | exact Rgp | exact Rtp
          | rewrite Rsp, alu_add; change (ev E 0) with sp0; unfold v_add; apply bv_eq;
            rewrite !Z_to_bv_unsigned, !bv_wrap64_mod, Zplus_mod_idemp_r; f_equal; lia
          | idtac ].

  Lemma regs_okRF : regs_ok E srRF0 R.
  Proof.
    pose proof SPlo. pose proof SPhi.
    apply regs_ok_by_index.
    intros i Hi.
    destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; [ .. | lia]; reg_caseRF.
  Qed.

  Theorem ref_refused_tail :
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x14b40) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_die msg_refused (m_fs model)).
  Proof.
    pose proof SPlo. pose proof SPhi.
    unfold t_die.
    eapply (rf_segB (valsRE sp0 sp0 tid R cw) R M (valsRE_len sp0 sp0 tid R cw) eq_refl regs_okRF).
    apply (know_okLF sp0 BL Hvsp sp0 tid R M cw Mstack Mimg Mtid Htid Mgot Mcanary Mnl); lia.
  Qed.
End Refused.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
