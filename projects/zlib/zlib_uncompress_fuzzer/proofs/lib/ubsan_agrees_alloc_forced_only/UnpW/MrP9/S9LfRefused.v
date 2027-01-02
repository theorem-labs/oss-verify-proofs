(* reloc-zl14c *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Memory Require CopySourceUWindow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Prelude Instr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require PropExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX RefMemcpyLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require SymDriveH4. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9LibStdioCall.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require LiaFast.
From Stdlib Require ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require PropExec CatExec CatSim SeqExec StoreOk ShapeAlg Nodes Hoare Frame SpecConsts MmapSim AllocSim FileSim AgentLib SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX SymDriveH4 Spec ShapeLaws LibWritev. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9ExitBase S9StdioDefs S9Exit S9LibStdioCall. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RefMemcpyLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9MemcpyBase S9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require LibTail. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9ReadBase S9World.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require S9LfReadErr_defs S9LfReadErr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require Import S9LfBase.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9LfRefused () := KReplay.lz_vm "#%N&I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option00!sH25Logic2eq!s@4!sb,3nat00C!t%<lengthK!se@2!sEA1C89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only6SymRun7vals_evC9!t/s=SymExec2Sound4SX2S7regs_okC;!t;s4UnpW4MrP9;S9LfReadErr>S0!s0&_tail3ENV!tI~!tI'fused!tI$!s0$_defs4srH0!w&~!w&-know_ok!|J;?!s<23Run<run_segmentsC:!tts5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,!{buRunCtx6rc_inp!t-|5rc_s!t,~rc_mb!{7~!{7@knH0C56Stdlib6ZArith6BinInt1Z2le!#8r=Z02C!#9[?;bv_unsignedK!#:M@2I!|ct8!|c'3SX26kentry00K!t6~!t6-1!t6~3SX25saddr!t5~!t5%4expr01!xs@!tR~!tR-2!tR@3!tR~!tR,3K!#@W?5Instr5aluop!v4~!v4%!z#'5!t6~!t6/6!t6~!t6/7!t6~!t6/4!#4?A!#C1u8SymDrive6rz_run!#=8t!#8A+@!#Au,!#87$FUEL!t@~!t@55STOPS!u[~!u[6scr!#80~3SX29sym_state01I!#3|~!#3|&0!#;a~SX26s!#;a~!#;a,!t6&!vT~!vT$8sidecond!uH~!uH%7scripts!#QG=4bool00!#3SuPropExec7seg_rom!#4^vhapeAlg6t_exit!t0u4Spec9exit_code!#LZJ5State4m_fsK!#U>:!wY>prod!|d~!|d%!#3,,!t9~!t9$!zE+0K!ujA1C!}0~!}0$ym_execK!{uA!tV~!tV$5carry!t3~!t3$s_log!u`,5Lists7ListDef6Foral!uax!#V'58sc_denot!uj~!#7i$_regs!uJ~!uJ,9mem!uK%K!#50|8realizes!#IR<!#Y_66config!#DSw!#7~&4mkst!t-~3fx0!#Tm@7Z_to_bv!#9P~t_em!#9P{1W!uWA6bv_and!{5u4UnpW6S9Exit:ref_exit_Z!u]u9!#Jq&X8know_nth!#\7~!#\7=3knHC4!#\6%!#5b$4List9nth_error!#3<~!#3<+!#OE$_ok!#>X9x!#>X3!s@,!#m2,!#Vb5!#mj83an!#?3w!w;$;S9StdioDefs;!#A]%mmon00!#AaP8m_halt!#_l=!#pG&2!t#Q9m_vm_lazy!vs9or00!|mz:!|m%Base:file_clean!wO~!wO'>stdout_pending00I!vQP7FdE!#N-$!w1Rfd_lookup!s^Q5m_fds!xgD1K!u<Y1!t\Q@m_channel_reader!#hJ;3subK!}$<!#_Eu!}$A1C!tZ78eq_ind_r!#BW~SX26e!#Ce~!#Ce+r_getK!#~xC1!w_84True!#IS~!ts%a!v%%!yN<add!tQ~!tQ%_base!#K#~SX25a_off!#>r~>!yl%_add_li!#EC~4getr!$%3|reg_valI!zT=0I!#@&&9micromega:ZM!s1';!y[%!tc$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#X3<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PE!#sQ%!stB3Op203!spE!$09<!ur%!t[F4!v|<8B!uJ&C!yM@CZ!sT$Checker_sound!sXA=!sX0C!ya<4fi!#K_v!$,?6u_small!xyF5!x'I5!w@E7!$#Y=!#8%=pow!#?UJ>Riscv!sE+8store_ok!#6N~<kwr_!t7'!#3K?!z[F3!u}<6of_nat!#?w76!#?w$!woI!#We~3rdn!wrZ@word_to_le_bytes!#w1}9kread_rdn!$#$~!$#$'7!#dHA2!ua~5!ua$!#3y5;ZifyClasses;rew_iff_rev!#<=2Peano2le!#:47!sk/5mkrel!z~34Znat5Nat2Z6inj_le!#56~!#56'4flat!~T~X;!#Eg$_lit0!#DA~SX27ext_val!t5~3SX22ev!#^w@C!#aP%_!$7G,!#Cd{=!uk&_zx_id!#:EE3K!#W2:1C!#PD~!#PD$5atx_U!t7~!t70R!#]I=N0!#f_A5bv_eq!#f]}4t_eq!#XmP5event!#{xw!#lc't_eq_sym!#fw~it?!#iR$_nil_exitI!uH~!#o,'!#40~3SX24s_pc!$MS~!$MS@F0!$Ff~!$Ff@F0!$4:~!tJ/5SUF16!t<~!t<09suf16_img!#n^~8kimg_rdn!#n^~!#n^@F!#ajy<S9MemcpyBase3mcH01!#I2<to_na!#LQ=max!#IO77iff_sym!#B4=7inj_iff!#B|Dapp!sK68ZifyInst@!#K#$_!tz%_eq!t}<8max_specK!#RT?!#YU/2!#KcC5Psatz06!sOK4!#Md=3Pol!#VtE!sp&2!u>N!#Y3F6I!z1~!z10!#>%A4BvWf!#OU}5v_ad!#D2u7LibTail7vadd_wZ!t0}6ed_var!t/~e!#e<y!t//!#isw!z1$8!z1':ref_m!s1$!uBu5Hoare;ret_ok_even!#Amt6CatSim6msteps!#EAv7CatExec6w!#Wfy<Ref!wT%Lib5keeps!#GW}9rz_!vK%!#>`~@regs_after_!uH|!t;&8blobs_ev!wa~yLib;callee_kept!#S#{:sr_vars_l!#X6~X?!uB-_no!$M3~3SX23env!#|d3!$uf,app!y7~9junk_val!zD~e?sr!{V&call_j!uc,!$D;03map!#O>~SX24ridx!#Hi~!#Hi=5logM5!#O?~!#O?@G0!}Q|;carry!xS%!}R~X:flat_intro!#e'~!#e''8log_flat!w|~!w|07!s-&=!#?_$5!$Ku%!vq~<env_app_know!#7b|kn!#7b'!#5A03Nat3!#Gzw!#<a,!#5<'_!%,t$!$B`6:!sA%_!#6ow!tZ,=!%,X%!w:$lC!#n:8t!#mkC!zP~!zP97rf_segG!#^S~!#^S@E0!#YJ~!#YJ@D!#]<~!#]<-4DIG8!#Hxu!#MR%9rdn!z8$Z!uG~!uG0:DIG8!#z~%!x,~!x,AE!#>1~!#>1B4!#93~!#93=4!#93%!#3/~!#3/<F!w9~!w9@srR!#i9~P98S9LfBase5knL!#jL~!#jL1PRE14!#jL~!#jL/pre14_img!}l~!}lBB!}l~!}lD1!#Hw~!#Hw@C0!#38~!#38=1!#38~!#38CC".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.fx0.

(* [comment removed for export] *)
Module S0Refused_defs.
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefMemcpyLib OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9MainEntry OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.S9LfReadErr_defs.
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
Definition ssB0 : sym_state := SS 0x14b14 srRF0 [] knLF0 39.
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
Definition ssC0 {RCa1 : RunCtx}  : sym_state := SS 0x1b268 srC0 [] knC0 71.
Definition rC {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssC0.
Definition srC {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rC)).
Definition knC {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rC knC0.
Definition srD0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sr_after_call_j srC KEPT_MC 71.

(* [comment removed for export] *)
Definition ssD0 {RCa1 : RunCtx}  : sym_state := SS 0x1b268 srD0 [] knC 103.
Definition rD {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssD0.
Definition srD {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rD)).
Definition knD {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rD knC.
Definition srE0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sr_after_call_j srD KEPT_MC 103.

(* [comment removed for export] *)
Definition ssE0 {RCa1 : RunCtx}  : sym_state := SS 0x1b268 srE0 [] knD 135.
Definition rE {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssE0.
Definition srE {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rE)).
Definition knE {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rE knD.
(* [comment removed for export] *)
Definition logM4 : list sentry := [SE (SA (EVar 0) (-546)) 8 (ELit 3762256352692483894)].
Definition knF0 {RCa1 : RunCtx}  : list kentry := Eval vm_compute in fst (fst (carry logM4 knE [])).
Definition srF0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sr_after_call_j srE KEPT_MC 135.

(* [comment removed for export] *)
Definition ssF0 {RCa1 : RunCtx}  : sym_state := SS 0x1b268 srF0 [] knF0 167.
Definition rF {RCa1 : RunCtx}  := Eval vm_compute in run scr0 ssF0.
Definition srF {RCa1 : RunCtx}  : list expr := Eval vm_compute in s_regs (fst (fst rF)).
Definition knF {RCa1 : RunCtx}  : list kentry := Eval vm_compute in kn_after rF knF0.
Definition logM5 : list sentry :=
  [SE (SA (EVar 0) (-530)) 8 (ELit 748834984615634290);
   SE (SA (EVar 0) (-538)) 8 (ELit 2318354787771965984)].
Definition knG0 {RCa1 : RunCtx}  : list kentry := Eval vm_compute in fst (fst (carry logM5 knF [])).
Definition srG0 {RCa1 : RunCtx}  : list expr := Eval vm_compute in sr_after_call_j srF KEPT_MC 167.

(* [comment removed for export] *)
Definition ssG0 {RCa1 : RunCtx}  : sym_state := SS 0x1b268 srG0 [] knG0 199.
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
  (s_pc (fst (fst rB)), snd (fst rB)) = (0x201b0%Z, [])
  /\ (s_pc (fst (fst rC)), snd (fst rC)) = (0x201b0%Z, [])
  /\ (s_pc (fst (fst rD)), snd (fst rD)) = (0x201b0%Z, [])
  /\ (s_pc (fst (fst rE)), snd (fst rE)) = (0x201b0%Z, [])
  /\ (s_pc (fst (fst rF)), snd (fst rF)) = (0x201b0%Z, [])
  /\ (s_pc (fst (fst rG)), snd (fst rG)) = (0x1b5b8%Z, [])
  /\ stdio_call 199 srG knG = Some scRF
  /\ (sc_ret scRF, sc_f scRF, sc_fd scRF) = (0x1b918%Z, 0x22c70%Z, 2%Z)
  /\ (sc_wb scRF, sc_wp scRF, sc_l scRF) = (EAlu ALU_ADD (EVar 0) (ELit (-560)), EAlu ALU_ADD (EVar 0) (ELit (-522)), ELit 0)
  /\ (s_pc (fst (fst rH)), snd (fst rH)) = (0x190e8%Z, []).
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
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Nodes OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SpecConsts OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.MmapSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.AllocSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.FileSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveH4 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibWritev OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9ExitBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9Exit OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9LibStdioCall OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefMemcpyLib OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9MemcpyBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9MainEntry OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.LibTail OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9ReadBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9World OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.S9LfReadErr_defs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.S9LfReadErr.S0ReadErr_tail OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9.S9LfReadErr.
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1b918) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_exit (exit_code 2) (m_fs model)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9LfRefused ()) [] "#,51p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000PS11g0013S12g001QS13Q!s%1g0026S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1g002[Q!st$3GS1<!sk$!sc&=O1S1>Q1;O2S1?Q1;g003lS1@Q11Q12Q!t#%AO1S1BO1pB1!tw$Cg004NS1Dg004hS1Eg005GQ1;f2O2g005gS1FQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Wg006FS1G!|%%H!s,%IO1S1JO1!s4%K!s/%!s5'LO1S1M!s6,NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\!t3/!s$eS1]!sKE!s$3S1^!sKE!s$_S1_!sKE!s$oS1`!s3/aO1S1bO1S1c!sL1dO1S1eO1S1fO1S1gO1S1hO!sy:iO1S1jO1S1kO1S1lO1S1mO3Q1D!#6J$6eS1nf3Q1GO2p,3sp0O3g008FS1og00:3S1pp,2BLf4O2g00;nS1qp,4RCa1O1f3!sT$=jS1rg00?Wg00@Pg00Ba!sJ+g00DA!s4/E`!s4+O4S1sQ!t0'5O2f3g00G?S1t!sJ-p,4SPlog00I;S1ug00IWS1vQ!#9n3!s%p<!s%O!#:L%wO1S1xO1S1yO1S1zO1S1{O1S1|!w`5}!wu5!s$QS1~g00J5S20Q1:!x'&2S21O2!vP$hiQ1uQ21Q!vI~!vI%!s%A9O1S22O1S23!u,$24!u<025!uO426!s,%7!s:/8O1S29!sR3!s$3S2:!zf$J_S2;g00K?S2<g00LgS2=g00NOS2>g00P6S2?g00Q\S2@O!vB5!xH+!s82!s/%6O1S2AO1S2BO1S2CO1S2DO1S2EO1S2FO1S2GO1S2!#7I$2IO1S2J!tq,KO2S2LQ1IQ2?!tH$=!s>%MO3S2NQ2;Q2<Q2=Q2>Q2?Q!tn;!tb'!t>%OO1S2PO1S2QO1S2R!v3-2S2SQ1K!sr'O3!t0E!t,$2Q!vx1TO2S2U!sp&!sU3!vO2!vL/!s;/5O1S2VO1S2WO1S2XO1S2Y!t,%Z!t:/[O1S2!#9^1S2]!u2L!u8&!v4$^O1S2_O1S2!#6_-2aO2S2b!v7U!t$%!s{$cO1S2d!tr-2S2e!sxR3Q!sh/S2fO2S2g!sk<g00R:S2hQ1GO1g00S`S2i!un-!s/%7O1S2jO1S2kO1S2l!tm'!x'1!wt2!vW-1!x75!s2;!s+2!xg;!t-G!s>;=O1S2mO1S2nO1S2o!w7-!s$~!s$-3S2p!x81!wF%Q!wA0<Q!w9%qO1S2rO1S2s!sd$2!|A7!ue2!s25!vF8!vL8!v|G!wT;!sM4!#7P$t!v1D!s$q3S2u!w#?3Q2ZO1S2vO1S2w!vr2!u@5!s%/9O1S2x!tF=y!tFA!tL&YO1S2z!s^+!tM'2KO1S2{O3S2|!snE!tw$!#5J$!#><-!}L5!{W$~O1S30!tu&31!tuH}O1S32O1S33O1S34!t-4!xs/!vM8!s%/!#@1/S3!#=?'S36!s@/!to%7!uvH!s%$2AO1S38O1S3!#=g-!tv2!s%-!t>/S3:!tA';!v2G!t1'S3<!t462WO1S3=!sx'>!x3J!u3%?!u3:3!w':!s8;!#Dl$3@O1S3!v9$BO1S3CO1S3D!t1-!s$13S3E!#4BD3Q2!ss$FO1S3G!tz9<!te13!tq7!yN23!s>43!s>C<!s>L!tF8!s%$3A!vH%!#B6$3I!v;<!s${3S3J!w;;2G!~w/@!sT%K!ygD3GO1S3LO!uH$M!wd26O1S3NO1S3OO3S3P!~cHC!t{%S3!#CF$!sv$!sf%R!}ZM13Q1wO1S3SO1S3TO1S3U!v#-2Q1F!sd&!y^'!zt%V!tI%WO3S3X!}VH?O1S3YO1S3ZO1S3[!u',!#E=8!s2+3Q2xO1S3!#W583S3]!tN<!u\-3UO1S3^O1S3_O1S3`!uV83C!s{'a!uK>!sc:!u++!~A%bO1S3cO1S3d!s{'e!tx?3Q!th%f!w@<!ss$g!ss'h!tp?!sk<13Q!xZ%iO1S3jO1S3kO1S3lO3S3m!vhB3Q!v`%nO1S3o!t12!si%!#Aw>!sY5!yV$q!v4Bn!xY&!ws4H!v%'r!{WG3F!sn%S3!#C60!}z't!{,G1!#>[+!z|0!#Q{$S3uO3S3v!sp;34O1S3w!s_$g00T>S3xg00UdS3y!sN,?!u032m!tA'S3zO1S3{O1O3O3S3!#?t;!uZ$2Q1H!zZ1!{w'!#D$33S3}!sr<Q!sr%I!sr4!#7~:!#8V=3!s;1y!uN'~!t_2!s$E3S40!u%<[O1S4!#3f0!#9u:!s52!s//!uG5!uYJ!se5!sn;!tF53Q3jO1O1S42!uzD!s$u3S43!|\G2q!sY'S44O!w04!u_8!s2k<Q3:O1S45!tM%6O1!s$b3S4!#FVD2r!sV+!#FA<!s%E3!sPK!uN?S48!sC=!s$03S49!x>E{!sV+!#=$4!u,+!s2[3bO1S4:!tu@!s$93S4!#IsG1<Q18O1S4<!sc-!#L~=!s24!#J9%1S4=!tW;!#JR;24!#@WF!s8'2v!s{'S4?!s,%@!t7,S4AO1S4BO3S4C!upA!#AF'!#:f14D!}uG!vH53xQ!#9{03w!#9\%4E!~oHk!sxD!w|33Q1!#T`'S4!#=5%O3S4GO3S4H!}HElO1S4I!se%J!tEI!wZ$2VO1S4!#vC,S4L!uc'M!tE1!#eo93Q2cO1S4N!uk3!wO-O!spE<Q2!#LL,S4P!sk4Q!skG!uL&P!sm'!#g='S4S!#=P2!s%R!#3oNT!#<};3!v=4!sQ;!}7$!sQI!wT/!x;'S4!#L,$!shF4L!t6J3Z!taL3<!zDH!#[6%!t~$V!vZ%W!s{>LO1S4XO2S4Y!tT$hQ1IO1S4Z!ve>I!u&+hQ1!{U$[!sT=23!sT/UO1S4\!t^>~!sT/TO1S4]!tX>F!sT/SO1S4^!xBF3T!yp+!sc+MO1S4_!t9>2!sT'4B!t1C!#Qx%4`!xJ-!#;:/3!s21<Q4`O!{^7!x|?!wK+!xM?!{&,:O1S4a!tf%b!sa+!xT?U!v=/P!|;H2nO1S4cO1S4d!v}1O!sf<3{!sL,N!|_=V!{a&u!v1>G!t@/R!v\@2!sQ/Q!uSE!#Ry%!s[-!|G$e!v3F1<Q2~!w?%f!sk0?!#8H3<!y4-!s2'2oO1S4!tM&S4!$',6!tR&g00VP!tQ+1v!#qz$4iO2!sF+X8S4j!sI,~Q2:!sd-Y`S4k!u=3!#?L1!t}2!u45<Q!u]+!s$>S4lO1S4mO2Q1vQ!s3%n!tw'Q!tr&H!tr%!#;f4!s%W<Q2!#ICT!xL'!v5&!#=G;!s%%3M!sg42!u4O<Q3iO!v;$!#tN>!x<,[HS4pQ1vQ25!$#f;3Q4!$%c%S4!#Mm'O1S4r!w4+!zy&!uS&!s?$!#5=0!t3%!t$/!sq1sQ2K!x&,!sS/<Q!$$C+Q4P!sK9!sx%!#@|,Q2f!sP<3Q!#|q-Q2a!sP>1<Q2!$6@/Q2T!tQ>!$%$-Q4S!uH;!#A8+!xJ7!}y12DO!v@$t!s,%u!t/,S4!#H{$!t32<Q!s>%!s3&!s{,!s+-4!#YW1S4w!sq9!sd8!ts,<Q!#8_$!s$9!uS=!sj2!zj&S4!#ux8!vd:!s+,!vv+xO1S4yO1S4z!sw%{O!t^G!sT%O1S4|!tE6!{C1!x`213Q!t31S4}O2S4~Q1IQ2hQ1JO1S50!{o?|!tpA!sN+yO1S51O1S52!t7$53!t{6!t-5!sM/!ux952O1S5!$5#/!{yA!sR1S55!u-:<Q5!sJ+6!t'F<Q!sM/!w14!yL1!s%+!#{X,!t8$!$6o,!t<@!sr'!sW'S5!#Jk'Q4A!#52:A!#A-3!s~6!ww%?O1S59O1S5!#V\,!uh4:!ty6!z15!uu15!$99/S5;O2S5<!#hO-!#J#/!w-5!ss%2[!sm/O1S5=!z@=!s%-!#W,91!w3/jQ50!ss$4!u8%35O1S5>O3S5?g00]0S5@Q2<O1O3!s$~!s$-S5A!sKE!s$]Q10!uE$g00]PQ1sg00_2S5Bg00`dS5Cg00bWS5D!{<:!s5+3Q!#|]:S5EQ!$F5,Q!$E5,Q1mg00dIS5F!t-4!|A/3Q4b!t%9GQ2;g00f4S5HQ2hQ1`O1Q2;Q5HQ!#_U5!#9>'!#Dz5!s\&!#Pp622O1S5IO1O3S5J!t,7!y{/J!t$:2?Q5!yc$K!s7'hQ1a!sE,hQ1b!s40c!s4+4e!s/'_!tL4!$%6$5LO1S5M!sM'Z!s/32hQ1d!t+0e!s40f!s40g!s40h!tV,^!s/']!s/'\!s/'[!sX-W!sf0X!s40Y!s40Z!s40[!s40\!s40i!s40j!s40k!s40lO1Q5@Q5H!}[eS5N!yw%gZS5Og00iBS5PQ!$Dn%M!#4X$5OQ5PQ!$Cm5!s?&!$C<$]!s:0b!sS;e!s?;!$?|15@Q5O!uW1Q!#7'+!sS$4G!s:0!t$$!{E441!{=%Q!sR0!tm$!s:/!#yw'!$8x'!$7a'!#v+&!$5|'!$4<'!$3&'!$29'!$0D'!$+8'!$'k'!$&~'!$&G'!$%9'!$#r'!#~~'!#~2'!#}F'!#|T'!#{r'!#{H'!#zg'!#z''!#yB'!#x9'!#wN'!#uT'!#qg'!#o''!#la'!#j]'!#i5'!#g}'!#gN'!#f]'!#eH'!#d2'!#cI'!#be'!#`r/S!#S%+!#VJ%!w`/U!w`3NQ!#8o~O3Q1mO5S5RQ5@g00jjS5SO1g00lT!s8%n=S5T!}$,!s-$T!yj%Uf0!s5$S!s=,!$Vn'9O2S5Vf7g00n]Q1sO1S5Wf8p,5modelg010@S5Xg011bQ!#54$Yg013CS5Z!sK'O1O2S5[g0146S5\g014PS5]Q5]g0150S5^Q10!tM$O2S5_g016[S5`O2S5ag018DS5bQ5_Q5`Q5bQ!sT,Q!ud$!s_%4Q5UO4S5cO2Q1DQ!s_%dQ1sQ5Bg01:LS5dQ5CQ5DQ5FQ!#;11!}[&!#;91O5!t++7Q5cO3dQ5\Q!u-$!#<|&!u-/e!s3$T!s3%f!tx$!s9+Q5b!sY3!w:,O4!wS+4S5g!u7&fg01:lg01<QQ5RO1S5h!tn0!x-+Q5gO3df4f3g01>6Q5Sg01>WQ1sf7Q5VO3O2S5iQ5ip,2Hhp,5HlazyQ1?Q1CQ1o!xX+;O2g01@E!t<$f1O3Q1rQ!$\h,<O2f1f3O4Q1DQ1Cf2g01Ak!sE+=O2f;Q5hO3O3g01CZQ1sg01E@S5jg01F5S5kg01GUS5lf4g01I4S5mQ1:Q5GO2f3Q5WO5!yH+2g01IZS5ng01K<!#Co'5@Q1BO1S5oO2Q!z4$LU!si$!so%LO2S5p!s4&1vQ1|O1O2O3S5qQ!zM1O2S5rQ!zR$M:!vs&f4f3!sJ'Q5pQ5og01Nc!uz/>O2S5s!w0$PHS5!yE/^Q5?f1Q5\Q1!#EO$g01RCS5uQ2<Q!sP1O3O2O8g01Ra!z_$sf3Q5?O4g01TPS5vQ1;Q1;g01TjS5w!s4%Q5wg01UDS5xQ5xQ!s=-!sT+UbS5yg01V=S5z!uJ':f9f4f3Q5pf2f1f0O9Q5y!x0$@Q!$s^$1Wn!v8,g01XeS5{!sB$O3S5|!sU'0!{]$;!$sl$5}!sQ$YG!s`,!zO$}!s[%~g01Z?S60!sc,!w}$61Q5oQ5oO3S62!u:8ZYS63!u2';!#Lg8!#DM'2E!#C?$S6!#Pk01S65!ub$5i203rp1pB0120O2i213w!s5&!xs$Q5wQ!vo+!vx:!s/7yg01\FS66!ty'?f5f4f3!w&%Q5o!w,-g01^:S67!vP$_2g01_j!vU/!zk+4O1O2S68!{c$`^S69Q67g01a@Q68!{/%!~x$Tg01b8!si/d!~C$6:O2i223can!uX$2O2!uo,35bufsz!s7$3O2i244bufp!s6$4O2i252w!s4%5O2i262wb!s4$6O2!s$'i273rp!sz%7O2i283w!s5&8O2i293tid!s5$9O2i2:2t!sw%!te$;2s!s4%;!uh%g01c7S6;!$eR%22O1S6<O2S6=O2S6>Q!{m'!w`@yQ!{P,9f8Q6>!{Q4!{$%5~Q!zL%!z67Q!z1,:Q!yQ'!vY'!yCfQ!y>,>!y>56:!t3&!wv-!wm'!we'!w_'!wY3!wR'!wK'!wD'!w>%!#5m&5O2S6?Q5v!vgI8f7Q6>Q6?!vh`9!vh~Ca1f=!vh~!vh+Q20!}T$nf?Q1JO2O2S6@!zY0!v^67f6!v^+!sg,A!sg$S6AO2S6B!vt[8!vt~Ca1f<!vt~8!zN&2@O2S6C!ve-!v\/6f5!v\6@!wE+DQ6C!vZY7!vZ~Ca1f;!vZwQ6Cg01cTS6E!vC-5f4!vC,6@Q6CQ6C!v2W6!v2:S6FO2S6GO2S6H!v;g:!v;iS6IO2S6!|X$KO2g01co!v3@g01e`S6L!#?E$f>S6M!#CT'?O2S6Ng01gdS6OQ5Ng01iJS6PQ1>Q5Lg01imS6QO3S6R!y;$1;!$~R$f0Q6>O3i2<1!#;l$<S6SQ!t3'jIS6TQ6N!#zF-5!u,$UO2S6VQ!sR'!$z,$!s|+!#;_'koS6W!{b%f0O2S6X!sf$O2!tD$!t?%Q5\!x8$>O2!#4M%GO2f;O6!sr/Q!sm'Q6MQ!u`$lLS6YQ6U!#G&$g01n2S6Z!s7+!t/$e!si&6V!s5&!sc$Q5J!sW$oW!uQ$!uN,3O6g021BS6[f5Q6RO2g022bS6\!s\$N!s;$f3O5O6!um%!sv&!w8$Q!w3%1v!$uL$6]Q!w6%^!w64?!up3?!#M?$!sv+5KO2!sM$eQ!tX%^O2Q!tS/^!tSE2mO1!tP&_!tP35p!tP25p!tP3MO2!sM$!tP'_!tP2_!tP,5xQ6=Q5xQ1u!tG$9O1S6`Q6;f0Q1vQ32O1S6aO2S6bO2i2=1!#CA$=Q6Qg024CS6c!}>$@g024_S6d!#Ph$6dO1g025KQ5xf1O2S6eg025iS6fQ5x!sB$6GS6gg026kS6h!s;'7VS6ig0285S6jQ6jg028US6kg0295S6lQ!sQ&Q6iQ!sG$Q!sB%YS6mQ5xg02:DS6n!uG$~!xp$:gS6og02;N!s;$4O2S6pO4g02<1S6qO7S6rQ5{Q6jO1Q!t/9Q!t&$Q!s}%6`O2S6sQ!s{$<QS6t!s<$!s+%p!sK'<O2O3S6u!s6'!v`$vO3S6wO4Q6qO7O8g02=4!t>,kO2S6xg02=Vf0f2Q5\Q5TQ5d!#T6%Tg02>Hf0f2O2Q5dO3dg02?4Q5xQ2@f1O3O4S6yi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x!#KP$A!xu'~f0O2Q1uQ!xw$Q6;f1!uH$S6z!u@$O2!%BZ$pB112Af0Q21!%1m%O2i2B7__arith!t1$Bi2C;liafast_de!tU%C!~l'>O2S6{g02?SS6|Q6=Q6QQ!yh'Q!yc/Q6eQ!yR&Q6g!wl9!x'@pQ6o!wT&2:O2S6}!wO&S6~!xn,!t$:!y8+g02A@S70!tOV!tI%@O2S71!tZ$u!tO&!s^Bug02AdS72g02BK!sq,5LO2Q1:O3S73!yj'7O8O8Q6xQ6y!xp%!xd%!x[%!xS/f0!u|%74!x`&1O2Q5yQ1uQ2@Q6;f2!x`%75!|S$BnS76Q75g02CJQ5LQ1vQ19O1O2S77!y#0!y,6hi!y4'3!y%%!xr%O2S78!#43174!#3d'!xu]~!~,Ju!wL$!xu'!vVG!vL%6z!vZ$!uc;O2!u\/Q6{Q!u]4!~-'CgS79Q1sf5!#;n&bO2Q1_O4!~@$!v&%g02DgQ1sQ6Nf4!#Z`0]!#;F'4mQ4nQ4XQ1_!#3A$!#[C%Q!#[>5]O3O2!w$'!v}1g02FPS7:!vR&!w/'!{>E4mO2S7;!|r,4XO2S7<!{I+!vy9Q1u!u1$XO2f0!#36&D7!#36%!s7$D!tx9Q!tsOg02FnS7!yy%<Q6vO3Q6oQ!s7&;!u%'nO2O3!u$F6WQ4XQ6aO2!s1$m!s`$S7>!u;,!u0&!sR'g02GQS7?Q1_O1O2Q7>O2eO>!xv%Q!xq%4Q!#C3$4Y!xq/g02H1S7@Q1;!#KE%G!#>L'!sa+6!#BD+6X!vk$!y\4<f0!#Cl$f<!#By$!sc+5!#C%,1!w}&A!sf/!}BI!y9?!w-%6pQ7<!uH%MQ!#;M'!#4[ED!sd$Wf0!tl$!#:0%0Q6<O2!#:,$3!};-O1!}40!sc%7A!s\$=!#<v$7BO3Q7@!s?&!}E'!v,&!#P'%!#;H$!}?1f1Q7Bf0O6i2E1H!t/$Ei2F3H!zh&F!s+%!~P255Q!#B<'3zO1S7Cf!#K#&=!{Bf!z{&7CO2!}4,55O2S7D!{2F7C!sS$!zw2!#=5%?O2S7EQ6|Q55!tyJ!#;aV!#;V$!t}-!sS@DQ72Q!#;9,!uT<!#:m'55O2Q76Q55Q!#:L$S7F!ug27FeO2S7G!w}4f0Q6`!wuo7D!wm$s!wbF55!tJ$!ty3EQ!tv%!#;i\!#@N\!#gF+7H!u>$p!#@SH!#B\,5>O2!#BY&7IO7!#=D'!yQZ72!tTN72!u?,28O1S7J!t\+!#>BH!yl%!u~&!#GO%f0!uL$S7K!#A|$76!#Hb$2Q76f1Q!t2$!#>n26Bf2!#>i2!z8/DQ1@Q61O1S7Lg02I4S7M!#7V/;f0!~T$O2Q1IO4Q69Q61g02JSS7NQ1I!sN'D!#Zg%!#?5+K[S7O!#?8&f6!$=K+}Q1Ig02M@g02NfS7PQ1G!sp$0O4S7Q!#?@'5HO1Q69Q5HQ7QO2S7R!#Q8%!sA%g02OFS7S!#::$!t+0O5Q7RO3d!z|%g02PgS7Tg02QRS7U!$=0'1I!#KG$!#vn&6]O2S7Vg02QlS7WQ1E!xk$UQ7?Q1ug02RQS7X!se,!#wM&\!zr2YQ1IQ6]!s?&!s|%ZO<!~0bH!{C,!sy%[!~;C7V!~3'O4!~5%S7\!~0&7TQ7UQ1IQ1K!#ND%]Q3NO2S7]Q!uq4Q7X!uI&7ZQ1KQ3N!uR&!sX%^!uRd[!uR,!sy%_!uRD]!uR5`!#94~!#94$=!s2'!#CR$}O2O3S7a!t|'!t$Xa!#9a/!tl_!y$'S7b!#AbF7aQ7[!#E{%!#OC,!#;4G6WQ2@!uw$S7c!#4>'7cQ77!#OJ/!zh$d!#Ez%7c!s7$!#;f%O2!#9l3!t,0!#`Y+Q6YQ4~!#`C&Z!s2&S7e!tG,e!tG27?!$io$7fO2S7g!tO'eQ7f!tO0eg02S3S7hQ6NQ4~Q7fO3eO=Q1DQ7LQ!#5c$!#G['~!#5\/Q!#5W$!tp%7Q!#5W&Q!#Gn$6T!#eP'@O2S7i!se&;!t%06f0!sx$S7j!s{3!sd'AO2S7k!t/-!#H9&!#6y%!wJ%lg02T]S7mQ7i!zV%6!t705Q7l!u287i!u2/6LQ7L!sI/g02VES7nQ!#7M&g02WlQ7k!#na$4O2O2S7oQ7L!t=%f0!t/0!#oj%!#o?&B!#ru$7p!wE'S7qO3i2G1o!uL$G!#c5&A!vG,!su-f0!sZ%rQ7q!#b}'!sX@Q!t9%Q7r!#cU-!sJ26A!t[%!#:j&BO2S7sg02YN!s6$A!vl$!uz-Q6AO4g02Z@!s3%!#3~$p-0Q!#A_mg02[!sV8f3O6Q!#@b/!#?vF!#D9&!#?dBi2H4__!$+e%H!uJ'yf1Q7K!#?Q&!#F&$!#?O+!s+$Hf0!#<;-!xb+C!#t{&7tO2Q7tf4!#Z@13!zi,o!x&1s!zT%e!|;'!{&'!#M5$I3Htc!sj$I!s+%!#F3'!#?^7!$0+1!%&%/7uQ!${?$2@O1!#?g6!$Ey&2S7vO2S7w!#?o,Q!#?j2!st$O5Q7vO3dQ7\Q!#:8~!#:887u!#:8$x!#9L_x!#:8G!#9cIx!#9cb7uO2S7y!#8B+y!#8B'!#9X+y!#9X\!$[',!t9%z!#9h+!s2%S7{!tL,{!tL,!#9U'{!#9U3Q!#9P$7z!#9P?7z!#9P<!z9-|!|V%}!#9[-7i!sd&!#9O'!#9@37k!sk/~O!#9<,S80!#9?'!uk$81Q!#9:$!yX$!#9:281!#9::!t/,8!#8#$83!#9E6Q6C!sD%4!#9$-84!t^&GS85!#7G%84O2S86!~Y+!tI&!~Y%J3Hrd!x@$J!s+%!~Q94s!$w?9!$Z'0!%e'$S87O1S8!%-B1S89O1S8:!~s78:O2S8;!#K\/!~k4!tR$O5Q8;!#KW'!#HK&!#Jf&K!#KM03NO2S8<!#HU9!#KC17Y!#H_%!#HTeH!}S$!#HIC8<!#HI38=!uP1K!uK+3N!uF&>!uF:!u3&!u<m_!u<J>!u<5?!#J_~!#J_7sO2O3S8@!#7M^8@!#J_k!vT'S8A!#7zF8@Q7_!#J_`sO2S8B!#6T'8B!#I>1!yS%C!#6_%8B!s7$!#8,b!tD%D!#8,+!s2%S8E!tW,E!#Jo5KO1S8FO2S8G!t_'EQ8F!#8@78DQ8F!#8@<8DO2Q1K!#6J/K!t{&8:!ss&!#850!sY%!#J^5KO4S8H!so37k!so-!#JR2!uw$I!#89%!zD$!#893I!tm87i!tm/!#8-2K!t-&89!sI%S8J!#86/J!#86&!#83&JO2!#80+!t@%f0O6!#7{$!s+%!#CTG!#7{'4!$LK1O1S8K!#8T6!$M0&!#8?4LO1S8M!#8?7MO2S8N!#8?@!t=$O5Q8NO3dQ8=Q!#3]~!#3]88K!#3]$O!#3]_O!#3]G!#30IO!#30b8KO2S8P!}W,P!}W+!~},P!~}h!t9%Q!~}-!s2$S8R!tL,R!tL,!~j+R!~j<Q!~jAQ!~j>M!~j9Q!~j/!~[9M!~[:!uU%S!~[&!yB$!~[4S!~[<M!~[ELO2S8T!~^%U!~^0U!~^3U!~^/S!~^N8LQ!%B#5!$ug-!#OO'g!~p3!~G'VO1S8W!~G8WO2S8X!~GBL!~G&X!~G~!~GBL!~G%Y!~G`Y!~GoY!~Gd!yU$Z!|y,Z!~G6Z!~Gi!t9$[!~G-!s2$S8\!tL,\!~G6\!~G<[!~GA[!~G>W!~G9[!~GEW!~G48T!~<'L!~<7T!~<<W!~<EV!sI%S8]!~90]!~93]!~9/T!#=qS!%:c$S8^!%/o2f2Q!#Yu@!sY,!#Yz'!#N57!sJ&!#N:/!#q|+8_!#N?L!s94!#NIiHO!#L3B_!#L34`Q8=!#46~!#467^!#46$!#oo_8!#ool!vW'S8!#]2G8aQ7H!#4c`^O2S8!#oo+8!#oo2!yo-!#]B&8c!s<,!#4xc!tN$e!#4x,!s2$S8f!ta,f!#L@5!{j&1S8gO2S8h!ti'fQ8g!#588eQ8g!#58=eO!%|%'!#3h/!|1&!#]Y%8i!#5=2e!#LJ9!sq>!#]_1j!#@o+!v'$k!#5Y&^!#5Y6k!t%?!#]Y&l!#5^5!sI&!#]^&mQ!#o`32;Q1B!tY$AQ2@O2Q5oO3O2S8n!#]|+o!#5|&nO2S8p!#6#+!tf-!#Lw[<Q1<Q8!%A?&8!%NZ-8r!#Am9!#Ay4<Q3dO!#Ap7O1S8sO1S8t!#Ar7tO2S8u!#ArAr!#Ar%u!#Ar~!#Ar@r!#4b$v!#4b_v!#Arnv!#ArcrO2S8w!~R,w!#Ar5w!#Arh!t9$x!#3x,!s2$S8!#kg+8y!#Ar5y!#Ar;x!#Ar@x!#Ar=t!ss&!#3[1x!#ArD!s`+!#M;2!uU$z!#3J&r!#3J6z!#A};!t^,!#A};!#u2$2S8{!#A}/{!#A}2{!#A}-z!#XpZ<Q!~e1|Q!%;~+!#B/D|!}c%!#B&$!}c~!}c>|!}c%}!}c`}!}co}!}cd|O2S8~!|=,~!}c6~!}ci|O2S90!}c,!s2%S91!tL+91!}c591!}c;90!}c@90!}c7!#>;%9!}^3!sT%!}^:!#=}193!}Y,!uK$4!}Y'|!}Y694!tT5!#=s%95!}T8!#=n%96!}L/96!#=P'97!}O&96O2S98!}R+!t9&!}R4!$w^'!th1!u9%1!%OE43Q!&ez$!}d-99O2S9:!t-$S9;!t~/!$/8$O3i2K3ds!$/k$KQ9:!~q999!~U&99O1S9<!#=U69<O2S9=!#=U@!so$O5Q9=!~p~!~pA99!~p$9>!~p_9>!~pn9>!~pc!xW%?!}J,?!~p59?!~ph!t9%@!~p-!#}T$9A!tL,A!~p6A!~p<@!~pA@!#=U<9<!ss&!~u2@!#=UC!s`,!#=U'9:!~o&!y7$!~o'!|D1!#==%!tF-!~g59:!~g%B!~g0B!#=519B!#=5,!}Y&!~a3O4g02\KS9Cg02\e!$|o&4O2g02^N!s6-Q6E!v[2!#3,5!s%42wO!#Hq69DO2S9E!w;%96!%:m$!t%><Q!%da+S9FO2S9G!$'t$84O3!#3W9D!#?-N!sT$!#?-~!#?-D9D!#3<$H!#3<_H!#3<nH!#3<c!xW$I!}n,I!#3<5I!#3<h!t9$J!#3<,!s2$S9!$VQ+9K!#3<5K!#3<;J!#3<@J!#3<&!#>s4JO2Q93f0Q9E!~P'D!#>A6!{h'!#>-+96Q97Q!#=R-E!#G~M9F!$>&0!{ZBF!$=b~!$=bG9F!{Z%L!{Z`L!$=bm9L!$=bb!#4N$M!z4,M!z4+!$=b'9M!$=bg!t9%N!{Z-!s2$S9O!tL,O!tL,!$=b&9O!$=b:9N!$=b?9NO!$=b%!$=?3!sA$80f0Q9G!{Z'F!{Z7!#7_&!$<2+84Q85Q!$;V,!sJ&!#:K4O3!#9}:5;O2S9P!#^x,8nO3!ve$!#:SB!%tP$!&dE/S9QO2S9R!#:?+S9S!ss;5=O2S9T!sR/U!tGM13Q!&&J-!tL%VO2S9W!#?z4!sk%65!w{%S9XO3S9Y!t8H!t;$!%R}39ZO2S9[!t8;2K!t8'\O3S9]O2S9^O2S9_O2!#4085;!#ozS!sY,!#<n+!#m?~!#m?:5;!#4:$`!#4:_`!#<nH!#4:H`!#ljb!{}%a!~l,a!#;H+!#4:'a!#lZa5<!#4/+!s2%S9b!tA,b!tA,!#l2&9b!#l2:5<!#l2?5<!#l2/!#kr3!sF$8jf0Q9P!#44%!xE$!#443!#30/!#jj+8mQ8oQ!#ik,!sO/!#<r36EQ9SQ9_!#<{9Q!#EWOQ!#EW~!#EWHQ!{g%c!{g`c!#EWnc!#EWcQO2S9d!zL,d!#EW5d!#EWh!t9$!#u>,!s2%S9!#u>+9f!#EW5f!#EW;e!#EW@e!#EW<e!#EW'R!#<{&Q!{m7R!#EWER!#EW86EQ9UQ9^!#8V9=!{cO!sT$!{c~!{cF5=!{c%g!{c`g!{cog!{cc!#@$$h!z=,h!{c6h!{ch!t9%i!{c-!s2$S9j!tL,j!{c6j!{c<i!{cAi!{c=i!{c+!$31&!xK$!{c4T!{cFT!{c=YQ9]!#8H9V!{c&65O1S9k!#cR7kO2S9l!#cRAV!{~%9l!#8c~!#8c@V!{~%m!{~`m!{~om!#8ccVO2S9n!zX,n!{~6n!#8ch!t9$o!{~-!s2$S9p!tL,p!{~6p!{~<o!{~Ao!#cR=k!ss&!|>2o!#cRD!s`+!#cR+W!#9O&V!|j7W!tS87i!tS/!}&&XQ!#cL-X!#cL2X!#cL-W!#X[NZ!}<${!$oZ7{O2S9q!}4BZ!}4&q!}4~!}4BZ!}4%r!}4`r!}4or!}4dZO2S9s!{f,s!}46s!}4i!t9$t!}4-!s2$S9u!tL,u!}46u!}4<t!}4At!}4=2{!}49t!}4D!s`,!}4,[!}4'Z!}47[!}4;!tS-!}4&\!}40\!}43\!}4/[!}48O4!s$%!#Z9:6WQ2KQ1vQ3YO1S9vO2S9wO2S9x!$q#4!#Wb'45O1S9y!t|%S9z!#Zj<!t,+4cO1S9!~7$|O2S9}Q!#Z0,~!seA3kO2S:0O2S:1!s]-:2!s]BNO2S:3O2S:4!s]/5!sZ>4iO2S:6O2S:7!sZ/8O2S:9O2S::!#YS:9w!#f]%9yO1S:;!#506:;O2S:<O2S:=!#53?w!#f{$:<!#f{~!#f{9!s/%!#59$2KO2S:>!#5G&vO2S:?O3O3S:!$mQ_:@!#g<m:@!#g<cwO2S:!#z`+:!#z`+!#g<':A!#g<h!t9$B!#5L+!s2%S:C!tL,C!tL,!#g<&:C!#g<::B!#g<?:BO!$}x;:;!}y&:D!#5O1!s\%!$}p?!sc'!$00':Ef0Q9x!#5R&w!#5R6x!$}]:!tY,F!#5U+z!#5U/z!$/r':!#5X'zO2S:H!#5[+x!#hj7Q6EQ9~Q:!$-\:!$:3O9!$:3~!$:3B!{W&!}G+{O2S:I!}G%J!}G`J!#?mm:J!#?mc|O2S:!#xk+:K!#?m4:K!#?mh!t9$L!}G-!s2$S:!#s'+:M!#?m4:M!#?m::L!#?m?:L!#R{;!sA$!#R{$}!|U'!$9T7}!#R{E}!#R{;:2Q:9!{q9:0!{qO!sT$!{q~!{qO!#>c$N!{q%!$t-_:!$t-n:!$t-c!#A/$!$t-+:!$t-5:!$t-h!t9%!$t-,!s2%S:!$t-+:!$t-5:!$t-;:!$t-@:Q!{q=Q!{q':!%8#&:0!{q6!#D@'!{q>!sJ&!{q85Q:8!{q:3!{qP3!{q~!{qL7_!{f%S!{f`S!{foS!{fd3O2S:T!z@,T!{f6T!{fi!t9$U!{f-!s2$S:V!tL,V!{f6V!{f<U!{fAU!{f=U!{f+!$K/&:3!{f74!{fF!$J@9!{]96!{]P6!#8P~!#8PP!#Nz$W!{h%X!{h`X!{hoX!{hd6O2S:Y!zB,Y!{h6Y!{hi!t9$Z!{h-!s2$S:[!tL,[!{h6[!{h<Z!{hAZ!{h=Z!{h+7!{h'6!{h77!{hF7Q!#Xk>ONQ6EQ5|Q6Kp,2Hh!s4$~Q6J!&du'9CQ6HQ6IQ6EQ62Q6GQ5\Q61Q!&c$$v!u+$FQ!&L\-!&HK+5Q65!&L<$!&HL%Q6C!#Z,=65!#Sn%\O2S:]!#MG$!#YZA65!#J%%^O2S:_Q!#W`,`!s]A!#Am$aO2S:b!s]/c!s]BNO2S:dO2S:e!s]/f!sZ>!}V%gO2S:h!sZ/!s=$jO2S:k!#YR::\Q1IQ:;f2Q!#Y/@!sO$!#Y/~!#Y/J65O2S:lQ!#X|&!#qX_:m!#X|nm!#X|b!zX%!#qX+:!#qX+!#X|+n!#X|g!t9%!#qX,!s2%S:!#qX+:!#qX+!#X|+p!#X|;o!#X|@o!#X|&!#Xa4oO2Q:Ef0Q:]!#4>&\!#4>6!}i&!#Wo0:GQ!#WN,!sJ&!#Eh7`Q:k!{l:^!#=1O^!#=1~!#=1HlQ!#WC&q!{f`q!#<~nq!#<~c^O2S:r!z@,r!#<~5r!#<~h!t9$s!{f-!s2$S:t!tL,t!#<~5t!#<~;s!#<~@s!#<~<s!#<~'_!{f'!%$p6!#9u'!#<~>_!#NP<cQ:j!{f:a!{fPa!{f~!{fM!#W8%u!{f`u!{fou!{fdaO2S:v!z@,v!{f6v!{fi!t9$w!{f-!s2$S:x!tL,x!{f6x!{f<w!{fAw!{f=w!{f+b!{f'a!{f7b!{fFb!{f=fQ:i!{f:d!{fPd!{f~!{fL!#W8&y!{f`y!{foy!{fddO2S:z!z@,z!{f6z!{fi!t9${!{f-!s2$S:|!tL,|!{f6|!{f<{!{fA{!{f={!{f+e!{f'd!{f7e!{fFeQ!#W8Mg!{]Pg!#8E~!#8EK!#W,%!%+e_:!%+en:!%+ec!#Ny$!%+e+:!%+e5:!%+eh!t9$;!%+e,!s2%S;!%+e+;!%+e5;!%+e;;!%+e@;0!{]<!sA$!{]%h!{]'g!{]7h!{]FhQ!#W,?!s$%3!s624i2L4Kti!%y-$LO7g02`7S;2Q11f0O1Q11f1O1!vy$DQ11f2O1f1f0!'2f%xQ20f3f2O2!s/%1O2O3S;3!&/-$!sI,2f1!sI%2f0O2!+u-%1f3O1!sA$!sV&S;4Q;!sB'4O1!t$$!sB&g02`U!'+y%3f0n20010!s#$12!s-%0i2M2b!&OU$Mi2N2b!&0}$Ni2O1!'4=$OQ!uO4;4pB112M!s+$N!s+$Of!yR$5YQ5qQ!&Bq$!yd%5q!xg$!%Pc$E!tv$;!sM%!xF+5YQ1;g02a9S;5Q5n!&pl$bYS;6O1Q5Xf0!'>D3Q5[!&Q[%<g02cOQ5[!s_%Q!sZ%[O2g02e3!t8$!sb13Q5q!x_+EQ;5Q5r!sW$eO6g02f!'=r$jQ5kQ5l!#Y$&g02hGQ5RO1!'A&5Q5[O3ei2P3EQM!tc$Pi2Q2HK!s2$Qi2R2HR!s2$Ri2S2M0!s2$Si2T2R!s2%TOMi2U2KN!tc$Ui2V3Hhi!s3$Vi2W3Hlo!s3$W!sx%!sr'X2P!sf%Xi2Y2HL!s2$Yi2Z1!tU%Zi2[1!tH%[i2\4vals!s4$\o").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rf_segG : forall vals R M,
    length vals = 199%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srG0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knG0 ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1b268) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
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
    replace (Z_to_bv 64 131504) with (0x201b0 : word) by (apply bv_eq; reflexivity);
    eapply rz_msteps; [exact Hh | exact Hlazy | exact Hms |]; clear Hms;
    replace (0x1b268 : word) with (Z_to_bv 64 0x1b268) by (apply bv_eq; reflexivity);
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1b268) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9LfRefused ()) [] "#&I_p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000PS11g0013S12g001QS13Q!s%1g0026S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g002[Q!sw$3GS1=!sn$!sf&>O1S1?Q1;O2S1@Q1;g003lS1AQ11Q12Q16!sN%BO1pB1!tw$Cg004NS1Dg004hS1Eg005GS1FQ1;f2O2g005gS1GQ!s%~!s%~!s%~!s%~!s%~!s%Mg006FS1H!yI%I!s,%JO1S1KO1!s4%L!s/%!s5'MO1S1NO1S1O!s9'PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^!t6/!s$}S1_!s/'`O1!s$~!t1$a!s3/bO1S1cO1S1d!sL1eO1S1fO1S1gO1S1hO1S1iO!sy:jO1S1kO1S1lO1S1mO1S1nO3Q1D!~j%6eS1of3Q1HO2p,3sp0O3g008FS1pg00:3S1qp,2BLf4O2g02ikS1rp,4RCa1O1f3!sT$=jS1sg00?Wg00@Pg00Ba!sJ+g00DA!s4/E`!s4+O4S1tQ!t0'5O2f3g02kgS1u!sJ-p,4SPlog00I;S1vg00IWS1wQ!#693!s%p=!s%O!#6l%xO1S1yO1S1zO1S1{O1S1|!w]7}!s;5!s$QS1~g00J5S20Q1:!x$&2S21O2!vM$hiQ1vQ21Q!vF~!vF%!s%A9O1S22O1S23!u,$24!u<025!uO42!#:0$27!s@3!s$?S28O2g00J_S29g00K?S2:g00LgS2;g00NOS2<g00R:S2=Q1H!zG$S`S2>!tz-!x9%!s2+5O1S2?O1S2@O1S2AO1S2B!t;%CO1S2D!tI$2S2EQ1Lg00P6S2F!w6$=!s{4!s%/!v1$G!u-'HO1S2I!uD3JO3Q29Q2:Q2;Q2<Q!u'&Q!t~03Q2BO1S2K!sZ%L!t^'MQ1LQ!tY&3!tY7!uh5=Q16O1S2NO1S2OO1S2PO1S2Q!t$%RO1S2S!tj'TO1S2U!tz,VO1S2WO3S2X!u&E!t=$!vj%Y!ui-2S2Z!u+1=Q1>O1S2[O1S2\!t8%]!v4JYO1S2^O1S2_O1S2`!t1'a!t1-!xX/!~LD!}e0S2b!s1,c!s@/O1S2d!trG!t#'!w6%eO1S2fO!v+0g!ty1!s%-!tA/S2h!s,%iO3S2j!v;H!t7&S2k!t:'l!t:0!{T%m!sJ%nO3S2o!xEK!u?$p!u?1q!zK7!w:2!s8;!#6T$2rO1S2sO1S2tO1S2uO1S2v!t4-!s$0S2w!wH3Fg00Q\S2xO1!tU4!xu-!{M%yO1S2zO1S2{O1S2|!uD1}!~I%T>S2~g00UdS30!v0,F!v3'!uD/7O1S31O1S32O1S3!#5]$34O1S35O1S36O3S37!yLA!tt'!}Q$38O1S39!ue&3:O2!|H4=!uU6!s><!v,83!s>C=!s>L!tF8!s%$2s!u9%;!s,%<O1!s$~!s$73S3=!w>;2SO1!vy+2xO1!~7F39O1S3>O!uE$?!sf-1w!#6_$3@O1S3A!#4vIP!tu%S3B!s/$!ss$!scI!wL/xO1S3CO1S3DO1S3E!uv-2Q1G!zz+!yU%!|r$3F!tF%G!twJ!~R$S3HO1S3I!tz,!~U6!z712GO1S3JO!wb8!tH<!uS-3EO1S3KO1S3LO1S3M!uM82u!sxB3Q!s`:!t~+2rO1S3NO1S3O!toG3Q!t_%P!s}93Q3!~%$Q!tgE!sh<13Q!xE%RO1S3SO!wI$T!vVD3Q!vN%UO1S3V!t'2!sf@3Q!sV5G!u}D!#>h&!u83!~T%!{3I38!sk%S3W!sr'!}MO13Q1{!tU&1!z[1!#E=$S3X!sm=2`O1S3Y!s\&~Q!#8@7!{;-1>O1S3ZO1S3[O1S3!#@K$3]O1S3^O1O3!t9=!uU$2Q1I!z=1!{W+=Q22O1S3_!uC-!vc@3B!sw%J!sw4!#7Q:!#8%=3!s;1z!wZ'!#RxT!t~=IO1S3a!#3E/!#9E:!s52!s//!uD5!uVJ!se5!sn;!tF53Q!};'b!uwD!s$u!|VI2!sV'S3c!#7L1!u\;!s2k=Q!#F'$O1S3dO1!s$b!ueE!#BH$!s$$2!#Gs;!s%E3!sPK!uK?S3e!sC=!s$0!x5F!#Ei+!#<S4!u&+!s2[!#;%$f!tr@!s$9!#7,H=Q18O1S3g!s`-2!#NU<!s24!#K_$O1S3h!tT`3[!s]0!tQ%=Q1JO1S3i!#8[=4!w>8!vi2!s8'!#Uz%!t~$j!tx1S3kO1S3l!u$C!#AT'!#;:R=Q!w'6!#:\23Y!#:/@!uU03Q!#L6$m!s}D!w633Q1y!uo,n!s1&3S3o!wwI3mO1S3pO1S3q!sj%r!tJI!w[$2?O1S3sO1S3t!tR'uO1S3v!usM!#=\$!uk0=Q1^!wQE3]!s[3]!x-K!w:&ZO1S3wO1S3xO1S3!vg$S3z!s{1\!{bK!sk%{!uB5[!teL3Q!t]%|!v17Z!tWL|O1S3}O1S3~!sk3Y!{ILt!tR4!}M%!#NB$40!sm@3u!s^4!wE2!#5v32C!t?,S4!tJ,!s$'!v`LsO1S42O!u494!srK3Q!sj%S43O1S44!sp,!#3`D!tZ%2m!tR:!#7#32H!u`0!tpC3hO1S45!s|+W!sT=2L!wLG!t_'!#[B<!t03!#6'$!sx13Q!#Zr-S46!vM&o!scI13Q2{O1S4!#hm-!u1'!#7A6!sm7=Q2T!tR/8!shV!sn&zO1S49O1S4:!sx/;!sx&!#8>3aO1O3S4<!t3J!s%'2yO1S4=!t,'>!t8,?O!#J}1!s%R!#APZ!we:!v7$4=O1S4@O1S4A!sh-!yx-3}!szK!sw%@!tY/S4B!sr%!ve<2V!v4%!#4->2_!yPB!sQ,3h!sQL44!sQI3v!tJKH!tJL2k!sQ+!#='>2!#<9'S4C!zM%D!tN>>!#5$'!#Bu=3q!#95-X!tt@3!sQ/W!ur@`!sQ/V!sQ@n!sQ/UO!#7dF3D!zY2=Q1N!t3@b!v&+!#DfDFO1S4EO1S4F!#6\7!#H/4=Q!sQ$!s$7!ta=<!t''!x3?!ui,fO1S4G!ul/!xE?4!wr0R!tW@~!sQ/Q!{_=^!sL,P!sL<4C!tk&!#[^=39!t@/T!z2@^!sQ/S!y4E!#aO%!s[-M!yiH1=Q2[O!|i$H!sh0F!#6$6!#@i0!#DC,!s$3!tG&g00VP!tF+1w!#oC$4IO2!sF+X8S4J!sI,~Q28!sd-Y`S4K!u23!#ML1!tr2!u%5=Q4H!tx<!s$+S4LO1S4MO2Q1wQ!s3%N!tw'Q!tr&I!tr%!#=z4!s%W=Q!$$I$!s$P!xA'!v5&!#?[;!s%%3?!sg42!u4O=Q3RO!v;$O!tZ6!sy,!wv'[HS4PQ1wQ25O1S4Q!y[<3!#z3%S4R!so,S4S!w7+!zq&!uV&!s?$!#4u0!t6%!t$/!sq/!#<@$!sP6=Q!$#q+Q48!sK9!su%!#C8,Q46!sP<3Q!#B%-Q4;!sP>1=Q49!sS,O1Q4B!tQ?!#?t,Q4?!uH;!#B=+!xJ7!}n1!$'%%4!#D~,!s7%!v4%!t02=Q!s>%!s3&!sx,!s+-!sq3!sn9!sa8!tm,=Q!#83'!s$6!uM=!sj2!$>3&4V!so8!v^:!s+,!vp+VO1S4WO1S4X!sw%!$,S-!t^=!sT%O1S4Z!tE6!{:1!xZ213Q!t31O!#GN$=Q1KO1S4[!{`?Z!tjA!sN+!uH$\O1S4]!tu%^!tu6!t-6^!t-A=Q4]O1S4!#m}0!{mA!sR0S4`!u-:=Q4!#D,%S4a!t'F=Q!sM/!w'4!yF1!s%+!$5%$!t\,!#kW2!uA@1=Q!sW3Q3k!xd:!s?$!#@T0!s{6!s~$3jO1S4cO1S4!#gQ,!ue4d!tv6!z$5!ur14!$3M0!#vi/!#I&/!v}5!zi&!se/!z4@!s%'45O1S4!#N{8!v}+JQ4[!sq$4!sy%2bO1O3g00]0S4fQ2:O1O3!s$~!s$~!s$5S4g!s;7hQ10!u`$g00]PQ1tg00_2S4ig00`dS4jg00bWS4k!w`4!{I/!y2%E!w581S4lQ!$G|,Q!$F|,Q1ng00dIS4m!{Q9!s/+23!t%9nQ29g00f4S4oQ2=Q1aO1Q29Q4oQ2FQ4lO1S4p!s7'!#O^5!y:&3!sZ,!yr83r!tI3!t3-`!s4,=Q1b!s40c!s40d!s4,W!sg-IO1S4q!s7&37!tZ1!#8z-3Q!$B'0S4rO1S4s!sX&!sj+2=Q1e!tH0f!s40g!s40h!s40i!s4+!s~+!#V7'!u12J!tF3!sX:3A!sO3!s8+2=Q1j!tN0k!s40l!s40mO1Q4fQ4o!}PeS4t!yQ%gZS4ug00iBS4vQ2EQ1LQ!$Ex&4uQ4vQ!$EI%W!s:0!$CW$]!s:0!$B`$d!s:0!$@y$i!s:0!$?y$n!s:0!$?0$w!s:0}Q1LQ37O3!uk$u!uk5Q!#4x$!$85/!u7$4s!sC+!$F6/!$E],3C!{`,!sD&!$Dp&!#Y?0!$BW'!$A`-!$A/=!s52=!$#_%!s$:!tN/!uf$!#aL4!#7-%Q!#4p6Q1nO5S4wQ4fg00jjS4xO1g00lT!s8%n=S4y!yL,!s-$yO1O3S4zf0!s5$x!s=,!$T['9O2S4{f7g00n]Q1tO1S4|f8p,5modelp,1Tg0146S4}g014PS4~Q4~g0150S50Q10!s}$O2S51g016[S52O2S53g018DS54Q51Q52Q54Q!sT,Q!u<$!s_%4Q4zO4S55O2Q1DQ!s_%dQ1tQ4ig01:LS56Q4jQ4kQ4mQ!#6_1!yC&!#6g1O5!t++7Q55O3dQ4}Q!u-$!#8R&!u-/7!s3$y!s3%8!tx$!s9+Q54!sY3!vj,O4!w'+4S59!u7&8g01:lS5:g01<QQ4wO1S5;!tq0!wa+Q59O3df4f3g01>6S5<Q4xg01>WS5=Q1tf7Q4{O3O2S5>Q5>p,2Hhp,5HlazyQ1@Q1CQ1p!x9+;O2g01@E!tB$f1O3Q1sQ!$Z6,<O2f1f3O4Q1DQ1Cf2g01AkS5?!sH+=O2f;Q5;O3O3g01I4S5@Q1:g01c7S5A!$W-%34O1S5BO2S5CO2S5!$\q$1e`S5EQ1AQ10Q1BO1S5FO1S5Gg02I4S5H!tY$;g01XeS5I!sI$pB0000Q!t3$Q4rO2S5JQ1OO4Q5G!vk$Gf0g01`^Q5Fg02mcS5KO2S5LO3i201opB0120g02oQ!v|,!t8$f4Q!sq&S5Mg031C!v$/?O2f4g032hS5N!yQ-`Q4QQ4SQ4rQ1Of2Q4}Q1A!#>s%1RCS5OQ2:Q!sY1O3!w=$imS5Pg024CS5Q!}H$24_S5R!yO%5RO1g02FPS5Sg01UDS5T!s8$5iS5UQ!s3&95S5Vg026kS5W!s;'7VS5Xg0285S5YQ5Yg028US5Zg029YS5[Q5Tg02:DS5\Q5TQ4QO2g02:gS5]Q!s9&!vw$^O4g02<1S5_O7g02=4Q!t3&Q5ZO2S5`g02=Vf0!un%4yQ56O2S5aQ1DQ4yg02>Hf0f2O2Q56O3dg02?4Q5TQ2xf1O3O4S5bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1v!w7$!tn$cf0i247__arith!sG$4i257liafas!sX%5Q5ceQ5PQ!w%$Q!v|/Q5S!uC&!vm%Q5V!uV,XQ!vY$Q5ZQ!vO'FnS5dQ5TQ5^!vE'IO2S5eO3S5fQ!v[,SO2O4Q5_O7Q5`Q5b!uR%!uF%!u=+g01koS5gQ4r!sn&h!s`$f0!u?%!u4&1vQ!sJ$g02GQS5iQ1OO1S5jO2!sT$eO=O6!{^%Q5MQ5LO3g02Dg!zy/@O2S5kf5!zD1_!#9='4MQ4NQ35Q1Of3!{#-Q!zz6_O3O2!vmf!vI'MO2S5l!vZ,35O2S5m!v]EQ4M!sS$!vM2!thg!xR%mQ5eO3!th$!s7%l!u&'NO2O3!tpF5gQ35!xJ$!x1$M!s`$S5n!xR:35Q!xE$5nO2eO>!|R+CgS5oQ1tf5g01jIQ5k!#j3/!vO$pO2!#5[%6!xo$H1S5qQ1;Q1ofAQ1HO2!s3$D!}Z$!ss$7!#6A%5gQ20Q1:f0O2S5r!sv&s!sv/i261bpB0126f0!$h>$f!z4&!su+6!su-!tc'tO2S5u!sn,!wc&5T!wf3g025KQ5Tf1O2S5v!wmNg02;NQ5TQ14O2S5wQ5mO3S5xg02HMS5yg02<!t@$5w!x+&5BO2O3S5z!x/Bi274__x1!un$7!t1$D!sf$gf0!uV$Q5Af0!su&pB1127f0Q21O!sl%4i28;!#46%_de!#4{$8!sj'tQ5CO3Q5q!s4'T!vk09!vk%f0!wL191z!t\$9f1Q5Cf0O6i2:1H!t%$:i2;3H!#5J%;!s+%!sz05f1!y8/34c!~4&f6f2Q5JQ4IQ5K!|NIg02A@S5{!wd9!~TE2xO2S5|!|j$e!wN+!s^@eg02AdS5}g02BK!sq,!#H1%!$ae$5~O2Q1:O3S60!s}&!xO=g01UbS61Q1vQ2x!}]$g02BnS62Q4Ig02CJQ5!#mw$9O1O2S63O2O2S64!}t264!#9V%g02PgS65Q1DQ1EQ1Og036MS66!#Q{$67!$v{$5T!t-$36mS68!tI'S69!}o$QlS6:Q1E!y%&1EO1Q5i!s]%O1!s}$Eg037J!ya'if1!sI$f0O1!$x'%Ef1f0!xS$7g!s1$2O3i2<1y!yT$<i2=1x!s1$=Q1OQ4IQ4}Q!#:k&6;Q67Q69g038J!tS$!tY$5TQ66Q5Tf0!s_&5i!s:$8Q2xf0O2!s<%g038o!sw$IQ6;O<O<g039\!v},1Z?S6<Q61Q62!up,=!uB&69Q4IO3O2Q!w\%4I!y@%6>!sG,2xO!wM$Q69Q5Tp-0p-0!yi$9Q5Rg03:>g03:j!~y$3;S!s-%<<!sI$>!y>%2g03<]S6?!uU$!#_T$O2O3Q!s8&HO2!v[$=FO2!{p'O3!{r,v!{m-6GS6@!zv7g03>2S6A!{:9!|H8g02[gS6B!sB7f3O6S6C!|3BwQ5y!|`,O7Q!}YXe!}N$|!}N'!t_:4O6!t1%IQ5YO1!szEyQ5w!th'8!}K;!#6l$i2>4__p!#6z$>i2?4__p!yz%?!xa,!y_$f1!y2%f0!yR-6>f2!y;$!||'f1O3!%4R$!#7P$!s+$>!s+$?f0!sh&1!ys$Q6=f1f2O4!#7m&@2z!~N%@i2A2H!s2%AO!#=R'!~J%FQ1BQ5KO2Q67O3ef1f0Q5!|I%C!t{&1v!#93$!{[%D!#<e$Q5JO2S6EO2!#>D%6E!sG$!}l$!ui%9!so&4r!so/Q5C!sp&F!#8v$vQ6DQ5C!s]/PQ5Q!vK&!#7x3!#<T+!{#9!#7nF1~O2!yC$!xG'S6G!y#+!{b:!{'D!#Go$!#=5&!yCE!y;%!u]&1vQ1~f0O2S6HQ6<f!vt%hQ5Af1Q5BO2S6I!v@%!x{3f0!va$F!#Jy$6JQ21!%,S%O3!#8=,8!z5$J!s}'!w5$eQ6Eg02?SS6K!wl$!#EZH!}RW!#;z$^!#;zH^Q5}Q!#;PEQ!#;K+rO2Q62Q4rQ!#;4$!#;10O2S6LO6!zx'DO2S6MQ6K!{J$!#Cb9!z$dw!#J;+28!#Mo'S6N!z$,!s}9!zJ-!w2^z!w2Iz!w22O8!zvC!zm%f0!uL$S6O!zz&1!#;E'2xQ5Af2!zu&P!w`%6P!w`&!{$+!{-+f0!zr'hi!zy8O2S6QO6!#3U02Q6D!sy$!#3;$S6R!#MZgf!v-0!z8=2Q5h!tM$S6S!#B62SeQ6EQ!z0$!#6I'!tm+!z$X!yK-!#OiFz!#Oi%!xH/!xDF6O!uN$gQ6I!#Od$!v}%!wp9O2S6T!wl/!wY$F!sZ$eQ6MQ6QO6O=g03>V!#I$6!v;%1;g01f>S6U!#UL'!yL$Vg01gdS6WQ4tg01iJS6XQ1?!#x#'5PO3S6Y!#;s$;Q1DQ1;f0Q6XQ1:Q4l!sF&ZO!uT%6g02`7S6[Q11f0O1Q11f1O1!zn$DQ11f2O1!#ER$!#<h%20f3f2O2!s/%1O2O3S6\!v%%!sI,2!{[$!s/$0O2!#FC%1f3O1!sA$!#=P%S6]Q6\!sB&4O1!t$$!sB&g02`Uf2!tJ%f0n20010!s#$12!s-%0i2B2b!{K%Bi2C2b!#?D$Ci2D1n!s1$DS6^Q!uR5]!wz$B!s+$C!s+$DS6_f!#5Y$!#bd$lO2S6`Q6Z!#Gp%!#5v$6ZO2O!#?/&:S6a!v}%Q6UQ6VQ4pO2Q6ZO3eg021BS6bf8Q6YO2g022bS6c!sK$t!s;$f6O5!#Sv$1;Q!sO%!x42g03@@S6d!s<-O2d!#AF$!x:,Q6d!t~'dO3Q1;eS6!{G$E!tf&!yR'CO2S6fQ!yM$!t:,3ZO1S6g!y'&h!yK2f5!y<'!zO'3@cS6i!uf$f!#WV&O2S6j!s9&36O2S6k!z915D!sm'S6l!th&!w,%35O2S6m!sS+Q!t&%!u&'DO2S6n!t6,f0O2!st-!tc'2WlQ6fQ1HO2S6o!ss/f0Q6m!sZ0S6p!s]%!#XC$Q!s5'Q5uQ6lQ4}!s2$DO2Q6i!sI'mO2g03BD!s6&35O2O6Q1ofC!tB$f?!x7,iQ6o!tA,S6qeQ!s&$jg03Cf!tt'O6Q6kg03EG!vR$!sv%!v_&7!t;$Fh!w#-Q36O3O6Q6bf9Q6hO2Q6cQ6fQ4t!s6$f7!ya19!xM&!xE$!y6$?Q6g!yR&f4!y3/6n!y#32[O1S6r!y#&s!#3L25J!wC+!vI&J!#Hb$!sv+4sO2!sM$eQ6bf:Q6s!t~&nQ4t!s6$f8!t~1:!t~'r!t~-r!{R'5J!{47EO2S6t!{44NO1S6u!u3&v!u34!~9%IO2S6w!u>26w!u>0tQ4qO2Q6w!u>&;Q6v!u>&tQ4t!s6$f9!u>1;!u>'u!u>-u!}j+wO3g03HI!#8@&;f7!#ZB+4|f4f<Q6eg03J4!#3},xO2S6xO2f3!#5b%?g01TjS6!#rX$@Q61g03KXS6zQ1tg01F5S6{g01GUS6|f=!#32&n!#32,n!#32,}f<Q4|O5Q6{Q6|f0!tQ%M:S6~f<f8Q5KO3!sG$!u4$N[S70f=!#L8$i2E5regs'!vg$EO2Q!tc-Q!t^$!s|&>!tT/O3S71f=!tD2ZQ6~f=f9!t?/Q70f>!#ML,Eg02faS72!u`%E@S73!t0+!xK&nO2S74!t,&!#z]&O2p,1TO3f0!tk6@Q71f?!t]7?f;!t]3@!t]%!sj3AQ71f@!sj/1!sj&@f<!sj3Af1O2Q!u<$Q!u7+BQ74fA!u+;!t:/CQ71fB!t:/3!t:&Bf>!t:3Df4O2Q6^Q!#:}&71Q74!#:r/74!#:r-!{5'}Q74!#cU$1;Q71!s+$!u$1Gf0fF!u#8!#??&3P@!u,,FQ71fE!u,/6!u,&EfA!u,,!$#X-!#{//f2Q!#<]+`Q6ZQ1;e!tp+6`!tp68f0Q6~fGfC!t-5!tz4QefQg03SRS75p,2BLO1Q4tfGf7g03U6S7!#9e$EQ1n!s+$!#l8$3VaS77f0Q4t!#uh%!#?^$Q!#v/&Q77Q1n!sE,dQ!%dh$QO2S78fNO6fEf2g03XEO:Q1pg03Z1S79Q1og03[VS7:!sU$g03\3S7;f7O1O3O1Q!tt+O2g03]XS7<Q4tg03_CQ11Q1?O1!#b6$__Q76O4S7=Q78O3f7!vS&!#X0$;fRO2!s3$pQ!tD$Q!t?%SQ7;f9!t:5Q!t5$Q7=f0O3f9!uf'f0Q1nfOO6!sn3RQ7;f8!sn>Q1nO3f8!tc&CQ!$#n,SO2S7>fHg03aCS7?O3Q1C!$$\1TO2f0g03c@S7@!%[l-B!#~R$3e<!y&$>fHQ7?!#uO/!$/&&!s^-Q!$/F24}Q!$+;EQ!$C^/!$Zg0=Q3!%Lr%S7AO2S7B!$2h0!$>O,!$=Y/!sA5!s2>!s+2!$>I0!t-Q!u%%z!$40=!s$s!$5$,5pQ!$]u83!tp3!s20!uE8=!sY7!u{G!vS;!sM1!%<d3!s$~!s$$3Q4h!$7}$!$3>4!#dF%8Q5:!{L:O3!{+E!{o6!t303dg01cTS7Cg02QRS7DQ1LQ1LO2S7EQ61g02S3S7FQ7>Q7BQ5iQ1LO1S7GO3S7HQ61Q!sM$Q!sH%5pQ!s@%IQ5QO2S7JO2S7K!$#q'65Q7EQ1vQ3@Q3@O2S7LQ!#pV'7D!t,$vg02RQQ1LQ3@!#:s%!sQ%M!s:&7MO<Q!$$ce!s|%NQ5]Q7N!#XPB7L!#XE&!#gy&S7OQ7CQ7HQ7Kg03faS7PQ7>!#32'7AQ7G!#K^/1;!#[v&gQ5rQ!#3A$Q!#A?%6!#Y#_G!#Y#I|!$%_,!#|Y&7AO2O3S7R!#Y2NH!uA+f1!u@&S!#Y4:loO2S7!#Y401ofS!#OD$7U!#9Z$!v8'!#TD%U!vj-O2O2S7V!t6&WO2!$2Hf!v'&!xiE!th%3@!$+>62xQ7GO2eS7X!xY362Q7Q!#`A+6!#^O~!#^O&7R!#^DY7S!#^<3Q!#^-1!wn&62Q7W!#^5%!{C55gQ7Q!v1$!up~!up7!{:%7RQ7N!$2+$!u{S!u3&S!xW$!v'K!s[&W!uh,eO8!~t$EQ7JQ!#3$%IQ5QQ!~{135!~{=s!~p~!~p;x!~Z\35O2S7Y!vM27!vM;!~B%7V!s^&ZO2eQ!|J85s!yX~!yX8x!|J[Y!|JOZ!|J?5s!|J~!|JB5x!|JcY!|JWZ!|J15PO4!s$%g03hHQ7>Q7?O2efFQ5<Q4xQ!$Ll$HQ7>O3O2O=Q6~fHQ5DQ5KO3g03j6fSfHfOO3O6!#Jv%7>!sK$f!sJ%!#AI-!t4$l4Q1tfTQ7;f:!#L?-Q6~fIfE!s[$S7[!#B%/!#PE6m]S7\f0!t-0!#PN9\Q1n!sN6!#PW&TO2fQO6f0O8!u9'!#N=,!tx'!#N=4!tr0O4!sV&UQ7;f;!$/C$<!u0%g03oAS7]!t>&VO2S7^!s3%Q7;f<O1O2S7_!#PT%DQ1Ef0!&2N7!s%pn!#GXE!s$@S7`!w3,!wh%]!u8+Q!ue+WO2S7af0O2Q!sW5n!sW/f0Q1]!sM14}!sA$`O2Q7^fSO6Q7_g03oX!vT$6!vc'!w@$V!vk'3O2g041E!s;2!#bG$!#Tc&!t^'!#dH%1ofW!$CY-1;!$Bt&!#X0&fS!y',WQ7;f=!xS%H!t<%d!s;+Q1H!uU/g043NS7bQ1H!$7{'D!#Hp,bQ1HQ1nO2!$7e%!$eX$!%K]%7cO2S7d!#I,,bQ5iQ62g043fQ1HQ2xQ6x!{G$c!#I6%7cO2!#I&c|Q5}!#F0&c!$N8D7d!#I#2Q7afTO6O4!#f_'1of1Q!&5-044Hf2f>Q6~fMfI!~Z$f1f0f5f3O7i2F2Q!s|%Fi2G3HL!tB%Gi2H5vals!s5%Hi2I2HK!s2$Ii2J3HK!td%Ji2K3HR!s3%!sF%KQ6Zf0O6!s3$:O9Q74!s5,i2L5Hkeep!wi$Li2M3Hms!s3$M!$>0$n21!#vA$1012!#vJ%!sF$:i2N2R!xJ%N!sR'01!sR,12=000i2O1e!t;$Oi2P3A1!tj%Pi2Q3A1!uE%Qi2R3A1!un%Ri2S2A!s?%Si2T2MC!s2$Ti2U4Hd!$Ep%Ui2V4Hsrc!s4$Vi2W3!sA'W!#``24!#fe$g02hGQ4wO1O2f!#`f8ei2X3EQM!uK$X!s+$Ii2Y2HR!s2$Yi2Z2M!uu%Zi2[2R!s2%[OMi2\2KN!tN$\i2]3Hhi!s3$]i2^3Hlo!s3$^!sx%!sr'_2P!sf%_i2`2HL!s2$`i2a1!tO%ai2b1!tH%bi2c4val!wa%co").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rf_segE : forall vals R M,
    length vals = 135%nat -> vals_ev vals 0 = sp0 ->
    regs_ok (ENV BL vals) srE0 R -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (ENV BL vals) M knD ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1b268) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9LfRefused ()) [] "#+=]p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g000PS11g0013S12g001QS13Q!s%1g0026S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g002[Q!sw$3GS1=!sn$!sf&>O1S1?Q1;O2S1@Q1;g003lS1AQ11Q12Q16!sN%BO1pB1!tw$Cg004NS1Dg004hS1Eg005GS1FQ1;f2O2g005gS1GQ!s%~!s%~!s%~!s%~!s%Hg006FS1H!xA%I!s,%JO1S1KO1!s4%L!s/%!s5'MO1S1N!s6,OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]!t3/!s${S1^!sKE!s$%S1_!s3/`O1S1aO1S1b!sL1cO1S1dO1S1eO1S1fO1S1gO!sy:hO1S1iO1S1jO1S1kO1S1lO3Q1D!|t%6eS1mf3Q1HO2p,3sp0O3g008FS1ng00:3S1op,2BLf4O2g046@S1pp,4RCa1O1f3!sT$=jS1qg00?Wg00@Pg00Ba!sJ+g00DA!s4/E`!s4+O4S1rQ!t0'5O2f3g048<S1s!sJ-p,4SPlog00I;S1tg00IWS1uQ!#4C3!s%p=!s%O!#4v%vO1S1wO1S1xO1S1yO1S1z!w]7{!s;5!s$QS1|g00J5S1}Q1:!x$&2S1~O2!vM$hiQ1tQ1~Q!vF~!vF%!s%A9O1S20O1S2!u,%22!u<023!uO42!vj%25!s@3!s$?S26O2g00J_S27g00K?S28g00LgS29g00NOS2:g00R:S2;Q1H!zG$S`S2<!tz-!x9%!s2+5O1S2=O1S2>O1S2?O1S2@!t;%AO1S2B!tI$2S2CQ1Lg00P6S2D!w6$=!uz1!yB2!v1$E!u-'F!uA5GO3S2HQ27Q28Q29Q2:Q!u'&Q!t~03Q2@O1S2!#6A$2J!t^'KQ1LQ!tY&!tV8!uh5=Q16O1S2LO1S2MO1S2NO1S2O!t$%PO1S2Q!tm'RO1S2S!t},TO1S2UO3S2V!u&E!t=$!vj%W!ul-2S2X!u+1vO1S2Y!t0%ZO3S2[!v/HWO1S2\O1S2]O1S2^!t+'_!t+%g00Q\S2`O1O3S2a!t~H!s%$!v8%bO1S2c!u-1d!u--=!s%O!~b0S2e!s5/!s;'f!s,%gO3S2h!uwH!tl&S2iO!to&j!to0!{3%k!sJ%lO3S2m!w|K!ut$n!to-2S2o!z&7!{f5!s;-2YO1S2pO1S2q!ug3!s$,S2rO3!tg1DQ2`O1!t84!}i-!zg%sO1S2tO1S2uO1S2v!u#1w!}c%T>S2xg00UdS2y!uk,D!un'!t|+!{s$zO1S2!wv$S2|O1S2}O1S2~O3S30O3S31!va;!|D$2!vB&!z5&32!w7D2{O1S33!t?$34!si-1u!}_%35O1S36O3S37!y,H!#At%S38!v#%Q1LQ!sf%9!{kNYO1S3:O1S3;!wo+3<O1S3=O2S3>Q1G!vg+!wn&=!xn-!#8$$3?O1S3@O1S3AO1S3BO1S3CO1S3DO3S3E!uFH!zE$S3FO1S3G!uI,!zH6!#7y-3Q2EO1S3HO1!s$63S3I!tK<!}m+3Q3;O1S3JO1S3KO1S3L!tZ%MO2S3N!uy3=Q!u\%OO1S3PO1S3QO3S3R!u\>!sw'SO2S3T!sw5!uF%!ve%UO1S3V!sV%WO1S3XO3S3Y!u=?3Q!u,%Z!s\%[O2S3\!x$53VO1S3]O1S3^O1S3_O3S3`!u,?!sw&aO2S3b!sw22qO1S3cO1S3dO3S3e!w/B3Q!w#%fO1S3g!t#%hO2S3i!t#+!so%j!t`?!s_&kO2S3l!s_,!y~$m!vBBf!y+%S3nO2S3o!{A63Q3!#>N$3pO1S3!uX$rO3S3s!|aG2!#DG%S3tO1!#3+5u!{nG1y!z|+!{h0!#At$S3vO3S3w!#4L;!xG$x!s_&xQ!#5`7!|K-1>O1S3yO1S3zO1S3!#5h$3|O1S3}O1O3O3S3~!t<;!u^$2Q1I!{01!#;Y,20O!}J4!st<8!st%J!st4!sz/!u62!s>5!sG2!s%%x!w`&4!t^5!s$C!t~=GO1S4!#4U0!tr5!s58!s//!uD5!uVJ!se5!sn;!tF53!}u%42O1S43!u|F!s$s3!#:BL17O1S44O1S45O1S46!si%S47O!wC4!ur8!s2k=Q2!#3I&48O1!s$b!uxF3Q4!#MJ-2!#EnZ!ya2!s%@!uP?S49!sC=!s$0!uSF!#SL+!#=~4!u&+!s2[3UO1S4:!tr@!s$9!w]H1=Q18O1S4;!s`-!zI53!s/-!s21!#H}$O1S4<!tT`3!#W20!tQ%;Q1JO1S4=!sm=22!#B>F!s8'!#Rw%!t~$>!tx1S4?O1S4@!u$C!#C#'!#;[0!~dG!w'6!#:w23x!#:J$!#3[G3Q!#3S$A!s}D!w633Q1w!uo,!v3'3S4C!~+J!tA$S4D!s,%E!tGI!wX$2=O1S4FO1S4G!tO'HO1S4I!upM3{!uh4;Q1]!wNE3|!s[3\!#7iN3Q3yO1S4!zS$K!tR7[!#5fKKO1S4L!sh5Z!t_L3Q!tW%M!tW7Y!tWLMO1S4NO1S4O!sk3X!{@LG!tR4!}D%!|s$S4P!sm@4H!s^4!w?2!#5m32!{Z-S4Q!tL-!s$%!v`L!zG$RO!u494!srK3Q!sj%S4SO1S4T!sp,!#3WD!tZ%!#6F&!tR4!#6v3!#_}4!v{A<O1S4U!s|+U!sT=2J!wLG!t_-3O!tY4!tc<!#Xq63Q!#XQ-S4V!vR&C!scI13Q2uO1S4!#`=/Q!#7=<!#ZE82!xm-S4X!shV!sn&tO1S4YO1S4Z!sx/[!sx&!#5r24!vD$S4\!t3J!s%'2sO1S4!#s%%S4!#q{'S4_O!#K<1!s%R!#ALZ!we:!|p%]O1S4`O1S4a!sh-!y}-4N!szK!sw%`!tY/S4b!yK&!ve;2T!v4%!#43>2]!yPB!sQ,4<!sQMT!sQI4I!swJ3F!tJL2i!sQ+!#>KB=!#SC$4!#gc,S4d!zZ%e!t[>3!#5:'!#B~=4D!#9G-W!u%@1!sQ/V!vx@0!sQ/U!sQ@B!sQ/TO!#7vF3:!zf2;Q1N!t3@!v&,!#DoDBO1S4fO1S4g!#6n7!#H84=Q4!#|49!t;Dp!x=%h!tn+e!uvF4:O1S4i!uy/!xR@S!vG/Q!vG@O!sQ/P!sQ<3}!sL,O!|G=d!sL%3v!yl>{!t@/S!z?@\!sQ/R!v|F]!y<3M!yvH1=Q!||%S4j!sh0D!#6B6!#A004LO!xx9!tG+g00VP!tF+1uQ1!#V^$!sC'X8S4k!sF,|Q26!sa-Y`S4l!u/3!#M_1!to2!t~5=Q!uO+!s$>S4mO1S4nO2Q1uQ!s3%o!tw'Q!tr&I!tr%!#>94!s%W=Q!#}Y$!s$P!x>'!v5&!#?r;!s%%3!t/52!u4O=Q2!}j&p!tZ6!sy,!wv'[HS4qQ1uQ23!#<q8!#;{$7!s_%S4r!sl,S4sO!#rO1!uS&!s?$!#4|0!t3%!t$/!sq/!#<T$!sP6=Q!#|~+Q4X!sK9!su%!#CL,Q4V!sP<3Q!#B=-Q4[!sP>1=Q4Y!sS,O1Q4b!tQ?!#@0,Q4_!uH;!#BQ+!xG7!}h1!$$6%4t!tT/O1S4u!s/$!t02=Q!s>%!s3&!sx,!s+-!sq3!sn9!sa8!tm,=Q!#8,'!s$6!uM=!sj2!za&S4v!so8!v^:!s+,!vp+vO1S4wO1S4x!sw%!#mS-!t^=4!#j,'z!tE6!{:1!xZ213Q!t31O!#Gb$;Q1KO1S4{!{`?z!tjA!sN+!uH$|O1S4}!tu%~!tu6!t-6~!t-A=Q4}O1S5!#lr0!{m@!sR1S5!u-;=Q4!#Xr%S52!t'F=Q!sM/!w'4!yF1!s%+!$26$!t\,!#l#2!uA@1=Q!sW3Q4?!#4x:?!#@N3!s{6!uo%>O1S54O1S5!#h{,!ue45!tv6!z$5!ur15!#8c02!#wX-!#I>/!v}5!zi&!#X11!z4=!s%'4UO1S56!s]1!tN+!t<&kQ4{!sq$4!sy%2eO1O3g00]0S57Q28O1O3!s$~!s$rS58!sKE!s$/S59Q10!u^$g00]PQ1rg00_2S5:g00`dS5;g00bWS5<!w^4!{G/!yV%f!w381S5=Q!$E/,Q!$D/,Q1lg00dIS5>!{O9!s/+2!t%:?Q27g00f4S5@Q2;Q1_O1Q27Q5@Q2DQ5=O1S5A!s7'!#Op5!y8&3!sZ,!yp84E!tI3!t3-!s4-;Q1`!s40a!s40b!s4,U!s/&36!s/'0!tu;3!u<$BO3S5C!s\32;Q1c!t20d!s40e!s40f!s40g!s4+!s~+!#V3'!ts12G!sF8!s]:!uI,6!t}7h!tS0i!s40j!s40kO1Q57Q5@!}=eS5D!y@%gZS5Eg00iBS5FQ2CQ1LQ2G!xo&EQ5FQ!$BC%U!s:0!$@Q$Z!s:0!$?_%!#4p,!s?&!$>v$g!s:0!$=A$l!s:0!$<P$r!s:0wQ1LQ30O3!up$E!up5Q!#6q%!$Dt'!$By'!$A}'!$A3'!$?>'!$/x-o!#N%9!#:G342O1!s$:!tT'!$;7'!$:J'!$9k'!$8<'!$6x'!$5p'!$4s'!$3{'!$3;'!$2S'!$1{'!$1%'!$0E'!$/\'!$-O'31Q!#5QRQ1lO5S5GQ57g00jjS5!$JX$lT!s8%n=S5I!z>,!s-$IO1O3S5Jf0!s5$H!s=,!$RG'9O2S5Kf!sh$]Q1rO1S5Lf8p,5modelp,1Tg0146S5Mg014PS5NQ5Ng0150S5OQ10!s}$O2S5Pg016[S5QO2S5Rg018DS5SQ5PQ5QQ5SQ!sT,Q!u<$!s_%4Q5JO4S5TO2Q1DQ!s_%dQ1rQ5:g01:LS5UQ5;Q5<Q5>Q!#7@1!z0&!#7H1O5!t++7Q5TO3dQ5MQ!u-$!#93&!u-/V!s3$I!s3%W!tx$!s9+Q5S!sY3!vj,O4!w'+4S5X!u7&Wg01:lS5Yg01<QQ5GO1S5Z!tq0!wa+Q5XO3df4f3g01>6S5[Q5Hg01>WS5\Q1rf7Q5KO3O2S5]Q5]p,2Hhp,5HlazyQ1@Q1CQ1n!x9+;O2g01@E!tB$f1O3Q1qQ!$Wz,<O2f1f3O4Q1DQ1Cf2g01AkS5^!sH+=O2f;Q5ZO3O3g01I4S5_Q1:g01c7S5`!$Tr%2|O1S5aO2S5bO2S5cQ1;Q!sO$Q!sJ+3<O1S5dO2S5eO2S5fQ1;g03faS5g!t=+@O2S5h!#90'3=g02GQS5!$<F'O1S5jg01e`S5kQ1;!$VZ$Q1;Q1tQ2`g01koS5lQ1}Q1:f0O2S5mQ3=O2S5nO2i201bpB0120g01imS5og024CS5pg01UDS5q!|I$24_S5r!xP&rO1g025KQ5qf!y$$sg025iS5tQ5q!sB$6GS5ug026kS5v!s;'7VS5wg0285S5xQ5xg028US5yg0295S5zQ!sQ&Q5wQ!sG$Q!sB%YS5{Q5qg02:DS5|Q5qQ1|O2g02:gS5}g02;N!s;$4O2S5~O4g02<1S60O7S61g01XeS62Q5xO1Q!t49Q!t/$Q!t&%2`O2S63Q!t$$FnS64!sB$~!sE&3=O2O3S65O4Q60O7O8g02=4!s},yO2S66g02=Vf0f2!|f$IQ5UO2S67!{e$Ig02>Hf0f2O2Q5UO3dg02?!t5$2`f1O3O4S68i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!x;$!sr$1tQ1|!x`$69!x{%Q5lf1!xk%6:O2!$kb$pB1124f0Q1~!$`H%O2S6;i257__arith!t/$5i26;liafast_de!tS%6S6<Q1mf@Q1HO2S6=f<O6!t:+!z2%g01f>S6>Q!{,,O2O2!tU&?O2eQ5oQ5p!~Q$!yy1FPS6@!vu&!yr%!x/A!w|$!wn&!#Ix%O2S6A!wq&Q66Q68!vn%!vb%!vY%!u#&!sX+f0!uh'77!uh&!s7$7!uP'jO2eS6BQ!}#1g02BnS6CQ5ng02CJ!#<{&!$M]$6!#=3$9!ta%EO2!}+%!ur'q!uu3Q5s!uk,u!uk9!{3@~!v&,26O2!uz&S6FQ!{sH65g02AdS6Gg02BK!|-,6DO2Q1:O3S6H!{j+!vy;!zL/f0!tW$S6IQ6CQ6:Q!u|%!zB7hiO2S6J!wM%!z$%Q!ys&6CQ6?!sa$eQ!#5G45lQ5n!wg$Q!w&i!vML!u[$65Q6AO3S6KQ5}Q!v>P6I!u6&6:!zz/L!vD4Q!v69!sc&?!us,eO8g02S3S6MQ5hQ3>Q5jO3g02K[S6N!#;<-AO2S6Of6f8!#9_,!$N>,f4Q5MQ1AQ5@O1g01`^S6PQ5@Q3DO2S6QO2S6RQ1D!sI,2OFS6SQ1r!sy8O5Q6QO3d!w_%g02PgS6Tg02QRS6U!tG+!sT'2Q1t!#U$-!v:'Vg02QlS6WQ1E!va$UQ5iQ1tg02RQS6X!so,!sb&5M!~x2Y!sI46YO<!y=4!#43PA!xj$!#3{C6V!#3n&O4!#3e$S6Z!zi&6TQ!u~/L!uy135O2S6[Q!uo4Q!uj66YQ1LQ35!us&!sb%\!u[i!#;X%!sy$]!ufD[!uf5^f0O=!yO&10Q1BO1S6_O1S6`g02I4S6aQ1rf6g01jIS6bQ6OQ3>!#\Z+O4Q6PQ6_g02JSS6c!ut+6>!sQ$DO2!s$$3Q!#B1,BO2S6d!zU,MQ5j!#3Q5!#:a$5mQ3MO2S6e!#3Tg1!#3TI3!yZ$!#?`1M!#?`$f!#3\N!#>80!u@$g!#3V2;!#3V/1mfB!#=e%hf>!#=e3!vy$d!#=`0!s}$iO2eQ!#;[3Q6CQ6e!#73~!#736fQ6G!#6}S6CQ6g!#6mD!v3%6CQ6i!#9}>6e!#9}~!#9}AfQ6AO3!#9z]g!#5|+!v0K!s`&i!#9w/Q6MQ6dQ3NQ5jO3Q!#9m0CO2S6jf8f!$%Z,M!#9m+Qf6!#9m,Q!#9h%QO2S6k!#PW$!sA+SQ1r!sl8O5Q6kO3dQ6ZQ!#3t+6`Q!#3_$8Q6bQ6jQ3N!#3Z4Q!#3U1j!tJ$!#3U4DO2S6l!tJ,S!#3UBSO2S6m!#3U~!#3UHS!#3U$n!#3U\!u@$o!#3UCD!#3U%pf@!#3U8l!#3U0!s}$q!#3U<m!|c~!|c8n!#3UZo!|KE!v3%6CQ6q!#3U?m!#3U~!#3UAn!#3Ubo!#3UN!y=+5lQ6q!#3U4lQ3T!#3U6EO2S6rf:f<!}C/!#3U'Xf8!#3U5XO2S6s!#3U6!sl7O5Q6s!#3U<:Q6bQ6rQ3T!#3UDr!tJ$!#3U4FO2S6t!tJ,[!#3UB[O2S6u!#3U~!#3UH[!#3U$v!#3U\!u@$w!#3UCF!#3U%xfB!#3U8t!#3U0!s}$y!#3U<u!|c~!|c8v!#3UZw!|KE!v3%6CQ6y!#3U?u!#3U~!#3UAv!#3Ubw!#3UN!y=+5lQ6y!#3U4tQ3\!#3U6GO2S6zf<f>!}C/!#3U'_f:!#3U5_O2S6{!#3U6!sl7O5Q6{!#3U<<Q6bQ6zQ3\!#3UDz!tJ$!#3U4!|8$|!tJ,a!#3UBaO2S6}!#3U~!#3UHa!#3U$~!#3U\aO2S70!#3UCH!#3U$71fD!#3U8|!#3U0!s}$2!#3U<}!|c~!|c8~!#3UY70!|KD!v3&6CQ72!#3U?}!#3U~!#3UA~!#3Ua70!#3UM!y=,5lQ72!#3U4|Q3b!#3U6IO2S73f>f@!}C/!#3U'df<!#3U5dO2S74O2S75!#3X4!so7O5Q74!#3X<>Q6bQ73Q3b!#3XC73!tM$!#3X4JO2S76!tJ,h!#3XBhO2S77!#3X~!#3XHhO2O3S78!#3X\!u@$9!#3XCJ!#3X%:fF!#3X7!v\,!#3X$!s}$;!#3X;77!|f~!|f778!#3XZ9!|NE!v3%6CQ7;!#3X>77!#3X~!#3X@78!#3Xb9!#3XN!y=+5lQ7;!#3X376Q3i!#3X6KO2S7<f@fB!}C/!#3X,>Q!#3=6!sT7!#3=A@Q6bQ7<Q3i!#3=D<!#3=9LO2S7=!tJ,k!#3=BkO2S7>!#3=~!#3=Hk!#3=$?!#3=\!u@$@!#3=CL!#3=%AfH!#3=8=!#3=0!s}$B!#3=<>!#3=~!#3=6?!#3=Z@!|3E!v3%6CQ7B!#3=?>!#3=~!#3=A?!#3=b@!#3=N!y=+5lQ7B!#3=4=Q3l!#3=6MO2S7CfBfD!}C/!#3='Df@Q!#ws/!#3=%!sT7!#wn'!#3=8BQ6bQ7CQ3l!#3=DC!#qc9NO2S7!tJ-n!#3=BnO2S7E!#3=~!#3=Hn!#3=$F!#3=\!u@$G!#3=CN!#3=%HfJ!#3=8D!#3=0!s}$I!#3=<E!#3=~!#3=6F!#3=ZG!|3E!v3%6CQ7I!#3=?E!#3=~!#3=AF!#3=bG!#3=N!y=+5lQ7I!#3=4DQ3o!#3=6OO2S7JfDfF!}C/!#3='rfB!#L-5rO2S7K!#X]6!sl7O5Q7K!#3U<DQ6bQ7JQ3o!#3UDJ!tJ$!#3U$g02H1S7L!x]$mfP!|>$!s3$!t'-F!$B<&n!t'A!sL%3CO2O2S7MO2S7NO!w\%0f>!yn%fLO6!t'0E!t''lQ1~!$:W$7!vn$P!t9-7NO3Q!tt+Q!tt8G!so&6e!ttHP!tt%QO2S7R!tt+=!tt&M!tt2F!tt1!uR$S!t607R!tq/R!tq8H!tq'm!tqHW!tq%TO2S7U!tq+<!tq&N!tq2G!tq1SO2S7V!tq1U!tq/S!tq8I!tq'u!tqH^!tq%WO2S7X!tq+!#3J%fO!tq2H!tq1[O2S7Y!tq1X!tq/T!tq8J!tq'}!tqHc!tq%ZO2S7[!tq+!%xv%fP!tq2I!tq1aO2S7!#bA07[!tq/U!tq8K!sl&77!sa4!tN&9!tN&Q!tN2J!tN1hO2S7]!tN>V!tN8L!tN'!$2-0!}E-8!tN&R!tN2K!tN1kO2S7^!sk4!tN,W!tN8M!tN'E!wiHq!wi%_O2S7`!tq+7!tq&S!tq2L!tq1nO2S7a!tq1`O3!#:CH!#9y?5g02HMS7bg02<QS7c!#@T/5d!#@T$d!#:6%!#:4D1D!s^$lf0!#5>%eQ5`f0!sp$S7fO3!#:5$f0Q1~O1S7g!#@]0!sd$7OQ5e!wG%!s4&q!v;0O!v;%f0O2S7hg03oAS7!%gO+!s1e!w+'2S7jO2S7!y8$lO2S7mO2S7!wT$oO2S7p!x_'g04:7S7qO2S7rO3i281z!v3$8Q7L!sF$3[VS7sQ1BQ7MQ!s/&Q!s/'T!s/'W!s/'Z!s/4MQ7_O3S7tO3S7uO3S7vO3S7wO3S7xO3S7yO3Q6_!vH27PQ!tt,f0O2O3i291l!tk$9g04;dS7zQ1rfNQ7O!v',o!t?$yf8Q!sD'5l!wQ$!v/${!sO,n!u=$x!zIffQ7bQ6K!z%XMO2!to$e!$B|,7|!z+'Q!y}9SQ7{!y},S!y}3PQ7!#Xo+4S7}Q!#<3'8f8Q7{f0O6i2:1H!s}$:!vH0{!vH&~!vH,m!xV$w!vHfn!vH$!#D4$K!$JP$80!vVXS!vV&|!vV-81!vVBVQ7~!vV,V!vV,7}Q!#=['8f7Q7~f0O6!v<6~!v<%8!#5#'Q7l!{c$v!v<fv!v<,80!v<&3!v<X[!v<%8!$JT-84!v<BYQ82!v<,Y!v<1!#>~&8f6Q82!v<98!#ml$S85!v<,k!~g$u!v<f~!v<-3!v<&6!v<Xa!v<&4!v</7!v<B\Q85!v<,\!v<1!#>y&8S88f5Q85!v?:5!v?&9!v?,j!v?$t!v?e78!v?-6!v?&:!v?Xh!v?&7!v?/;!v?B]Q89!v?,]Q88f4Q89!v$:9!v$&<!#:Z2!#8~$!v,f?!v,-:!v,&=!v,Xk!v,&;!v,/>!v,B^Q8<!v,,^!yF1!#Cq&8f3Q8<!vA-!umeF!um-=!um&?!umXn!um&>!um,!ujBa!sV$<!xI&@!uu,a!uu1!#Du&8f2Q8@!uuS!#^3f!xx+!#]uQ!s%06L!y#/A!s3/B!s3/C!s3/D!s3/E!#^c@!#Zi~!#Zi%8!#irZ5lQ8E!#Z^LO;!xK~!xK3:!xKW8D!wS~!wSJ=!wSZ8E!wF~!wFU6!wFXC!wF~!wFJ:!wF[D!wF~!wFU3!wFXB!wF~!wFJ6!wF[C!wF~!wFU0!wFXA!wF~!wFJ3!wF[B!wF~!wFT!#T9'!wFP6L!wF~!wFJ0!wF[A!wFF6<!u:~!u:+6K!$OKZL!u:F7qg04=HO6Q5e!#Df,!#ce/fH!#\$$7rO3g02Dg!#rl-YO2S8FfNg04?;S8G!%8&,^!#r8'4nQ4oQ2}Q1LfL!#r|%!%J5$1RCQ28Q!s^1O3O2!vy'!vv2!$sbO!#cA$4nO2S8HQ!%$S+}O2S8I!#I:AQ1tQ4n!sS$!$su&!s+$7!thg!#Jn%IQ6]O!#~s,8H!u&'oO2O3!tpF5lQ2}Q35!#Jy$!w-$O2S8J!u'4!sR+5iQ1LO1S8KO2Q8JO2eO>Q1!%2k%CgS8L!#Pc$6bQ8F!%hy/!vU$MO2Q1LO4Q5!#pn/ZQ!#j8,5IQ!sl%P!#i3+5m!sg&N!sg/!zr$0f0!#is%V!#is$!sf+O!#is/!sf%OO2S8P!tR-!#OIc!$'7'8IO3S8QQ7bQ!#iu2!$PS$8R!#O_V2}O2!#ir%aO2S8S!#O\@8OQ5b!#OQ'8!#ik&!v3+RQ7h!v`28f1Q5b!}v,i2;3H!%32%!#6s$!w^1NfJ!sh,g034c!}5&fOfKfJQ35Q7q!{NIg02A@S8T!v~9!#9RE!$~,&S8U!sVB]!#5_0!wK<g01UbS8V!#9~%35O2S8WQ6CQ35Q6EO2O2S8X!|-28X!%8L&6TQ1DQ1EQ1Lg036MS8YQ35O1S8Z!&uV$5qQ35g036mS8[!t0,\O3!%&#+!sh$O1!||$D!uH%1EQ1Eg037J!y3'if1!sI$f0O1!&vY%Ef1f0!wZ$7g!s1$2O3i2<1y!xV$<i2=1x!s1$=!%&k%6\Q8ZQ8\g038J!tH$!tN$5qQ8YQ5qf0!sT&5i!s:$[Q2`f0!$-Z%=g038oQ35!so%O<O<g039\!uJ'g01Z?S8]Q8VQ6C!u`,^!zh'\Q35O3O2Q!w3%35!%@B$8_!sG,2`O3O2O2Q8\Q5qp-0p-0Q5qQ27Q5rg03:>g03:jQ5qg03;S!s-%<<!sI$<!#Rj%g03<]S8`!uU$!#qH&O3Q!s8&H!$'b$3=FO2!zm'O3!#<yLg03>2S8a!z:8!{@9g02[gS8b!sB7f3O6!#:6A!#eQ$]!{0,!|NX]!|N$!#8t'!t\:4O6!|;%!#?SG]Q7bQ5!$^jJi2>4__p!%Cq$>i2?4__p!yr%?!xY,!yW$f1!y&%f0!yJ-8_f2!y3$!|d'f!#n0$!#@?'!s+$>!s+$?f0!sh&1!yk$Q8^f1f2!%1y%5i2@2z!~1%@i2A2H!s2%A!%2A&!~2'FQ1BQ7qO2Q8ZO3ef1f0Q5k!w\$b!t{&1t!#`?%!{S$c!$;G%5fO2S8dO2!#<9%8d!sG$!}Y$!ui%8!so'e!so/Q5b!sp&ef0!sd%8cQ5b!s]/!#:`E!z]:!#?LFRQ6]O3S8fQ5}Q!#}X+!saF7d!sa&gQ5}Q!#;D'!#;FF!uu+8S!#@,$7f!vY+7f!s9%8S!u{%!#;R6!sf%8eQ5e!s^+5e!vh&h!v^&eQ8dg02?SS8i!w=$!#H]h!#MJC!#;5\!wEJ7d!#;21O8!$=`L1|f1O2S8jQ!#;J'5`f2!$&X$8kO2Q6CQ8k!#;Q%!|}+!}'+!%F|-!%NG&3S8l!wf/O2S8mO6!|&'cO2S8nQ8i!|T$!wL~!wLi!#CN+!#PM@R!wL[!wB5aO2S8o!wB&o!wB<Q!w,5pO6!#3_/6CQ8c!$E7+8S8q!#SR~!#SR'g!#iO\5`f1!z=$!~V%!$E1B6CQ8h!$H4%8dQ!z#$!#7J'!ud~!ud/f!udca!udOe!ud'nQ8pO6O=g03>V!#Hc5!v$%1;Q6>!#T1'[O2S8rg01gdS8sQ5Dg01iJS8tQ1?!#mg&Q5!}z$u!#<\$;Q1DQ1;f0Q8t!}v$=!sF&v!#NQ&g02`7S8wQ11f0O1Q11f1O1!{;$DQ11f2O1!#F$$!#=Q%1}f3f!t&$}f3f1!#MD$x!um%!sI,2f1!sI%!#;}$!#Fq$1f3O1!sA$!#>9%S8yQ8x!sB&4O1!t$$!sB&g02`Uf2!tJ%f0n20010!s#$12!s-%0i2B2b!|&%Bi2C2b!#@,$Ci2D1n!s1$DS8zQ!uR5y!wf$B!s+$C!s+$DS8{f0!v@$!#Q>$=O2S8|Q8v!%O$&}Q1:Q8vO2O!#?p&:S8}!v}%Q6>Q8rQ5AO2Q8vO3eg021BS8~fQQ8uO2g022bS90!sK$D!s;$fOO5!#Rb$1;Q!sO%!x42g03@@S91!s<-O2d!#B/$!x:,Q91!t~'dO3Q1;eS92O3!yR5\O2S93Q!yM$!t:,3yO1S94!y'%95!yK2f!$AO'S9!zM&g03@cS97Q6>Q93!$U}+S98!s9'~O2S99!z<15c!sp,:!tk&!w0%2}O2S9;!sS+Q!t&%!u,']O2S9<!t6/=f0O2!sw-!tf'2WlS9!tP$1HO2S9?!sy/f0Q9;!s]0S9@!$U//!s5'Q8PQ9!%'-$;Q5cO2Q9!$BP%!sh$g03BDS9A!s9&2}O2O6Q1mf\!tE$fX!xC+97Q9?!tD,S9BeQ!s&$8g03CfS9C!tz'O6Q99g03EGS9D!va$!s|%!vn%30!tD$FhS9E!w9-Q2~O3O6Q8~fRQ95O2Q90Q93Q5D!s6$fP!yv1R!xb&!xZ$!yK$?Q94!yg&fM!yH/9<!y<34cO1S9F!y<&G!y<$!y#'!u^$=!s^&5BO2S9H!xj2f!w:,I!xj03=O2S9J!xj;^O2S9K!xj,!xg%f!xg1Q9!tH$!xb%L!xb3J!sX0S9M!xb1!s5&Q7PQ9I!xb'f!xb0JO2Q!x]+3=!x]']!x]%Y!x]0L!t?,S9NeQ!s&$=Q9C!tp'O6Q9HQ9DQ9<!sr'!vW&CO2Q9EQ!{Q,Q5B!xN'SQ9G!xN&<Q5D!s6$fQ!xN1S!xN'F!xN-F!xN9K!~d4UO1S9O!xN&P!#912!ws&5O2S9Q!wD,!vL$9Q!#O;$!t%+36O2Q9QO3eQ8~fTQ9P!u1&KQ5D!s6$fR!u11T!u1'O!u1-O!#5B&9QO3g03HI!#;j&TfPfO!#]O&Lf4fUQ92g03J4!#7T+2`O2S9RO2f3!#99%?g01TjS9SQ1@Q1@Q8Vg03KXS9TQ1rg01F5S9Ug01GUS9VfV!#6a&?!#6a,?!#6a,WfUQ5LO5Q9UQ9Vf0!tQ%M:S9XfUfQQ7qO3!sG$!u3$N[S9YfV!#PP$i2E5regs'!vf$EO2Q!tc-Q!t^$!s|&W!tT/O3S9ZfV!tD18vQ9XfVfR!t?/Q9YfW!#Qd,Eg02faS9[!u`%E@S9\!t0+!#;5%?O2S9]!t,&!&#L&O2p,1TO3f0!tk6YQ9ZfX!t]7XfT!t]3Y!t]%!sj3ZQ9ZfY!sj/1!sj&YfU!sj3Zf1O2Q!u<$Q!u7+[Q9]fZ!u+;!t:/\Q9Zf[!t:/3!t:&[fW!t:3]f4O2Q8zQ!#>T&9ZQ9]!#>I/9]!#>I-!~c'WQ9]!#jL'9Z!s+$!u$1`f0f_!u#8!#Bn&3P@!u,,_Q9Zf^!u,/6!u,&^fZ!u,,!&+G-!&#v/f2Q!#@4'!#@^$1;e!tp+8|!tp68f0Q9Xf`f\!t-5!tz4Qefjg03SRS9^p,2BLO1Q5Df`f7g03U6S9_Q5kQ1EQ1l!s+$!#n=$3VaS9`f0Q5DO2!#iT+DQ!%zM&Q9`Q1l!sE,dQ!'eM$jO2S9afgO6f^f2g03XEO:Q1ng03Z1S9bQ1mQ7s!sP$g03\3S9cf7O1O3O1Q!to+O2g03]XS9dQ5Dg03_CQ11Q1?O1!#f6$__Q9_O4S9eQ9aO3f7!vN&!#\C$;fkO2!s3$nQ!t?/lQ9cf9!t:5Q!t5$Q9ef0O3f9!ua'f0Q1lfhO6!sn3kQ9cf8!sn>Q1lO3f8!tc&CQ!&+X,lO2S9ffag04A6S9gO3Q1C!&,F1mO2f0g02kgS9h!'^B,i2F1o!tj$Fg03e<!y&$ffaQ9g!#w\/5!&3q%!sc-!s:$H!sB-5MQ!&1&E!&64%29Q8M!&8[0=!&Ca8!s><!&C44!&9H7!&9]:!s>D!tF14h!&:/;!s${3Q59O3!w-'!&4Q-!#e&%WQ5Y!wp:O3!wPE!x;6!t303dg01cTS9iQ6UQ1LQ1LO2S9jQ8VQ6MQ9fQ8MQ8KO3S9kQ5p!#}l'6TQ9j!#mH%!#?#$l!%sJ9!#oJ&!s/'!%s5c]!#s{/!#|I;9l!%s&2Q9iQ!u<$Q5gQ9f!#{],Q8KQ!$x[42`Q8NO!$~|~!$~|78Q!#WYN!$~f/!#N2$m!$1+@1mfl!#G}%n!#4V$!$~f3!v;,O2O2!s}&oO!&0,:!x/48U!w]<8W!$$e42`Q8K!$}#56CQ8N!#^f+!$|w~!$|w'8Q!#[}Y9m!#[nC!w6&6CQ9!#av$!%#i98N!v-$!up~!up7!#n&%Q!$-P+!%#iW9m!#^sH!z;,5lQ9o!uh,eO8Q5oO4O4g03hHQ9fQ9gO2ef_Q5[Q5HQ!&BJ$aQ9fO3O2O=Q9XfaQ5cQ7qO3g04C3flfafhO3O6!#;j%9f!sK$f]!#A0$!#;f/g03l4Q1rfmQ9cf:!#=3-Q9Xfbf^!s[$S9p!#6L0!#A45m]S9qf0!t-0!#A=9qQ1l!sN6!#AF&mO2fjO6f0O8!u9'!#?1,!tx'!#?14!tr0O4!sV&nQ9cf;!#|B$<!u0&7i!t9&oO2S9r!s3%Q9cf<!#Z,$s!#AC%DQ1Ef0Q1G!s%~1GQ1l!#;tE!s$@S9t!w-+!wc&\!u8+!ue,pO2S9uf0O2Q!sW5l!sW/f0Q1\!sM2MQ1EQ9tO2Q9rflO6Q9sg03oX!vT$6!vc&!w;%o!vk'3O2g041E!s;2!#S0$!#ER&!t^'!#T}%1mfpQ1!#Yg0!#3,$!#Hr&fl!x~,pQ9cf=!xN%H!t<%d!s;+Q1H!uU/g043NS9vQ1H!$+u'D!#=l,vQ1HQ1l!#oN$!&?q$46O1S9wO2S9x!#=|+9vQ5iQ6Cg043fQ1HQ2`Q9R!{=$w!#Mh%9wO2!#>-c3Q6G!$7'%!sv$!#>6Bx!#>64ufmO6O4!#WC'1mf1!vH$!vq'g04E1f2f>Q9Xfffb!~P$f1f0f5f3O7i2G2Q!s|%Gi2H3HL!tB%Hi2I5vals!s5%Ii2J2HK!s2$Ji2K3HK!td%Ki2L3HR!s3%L!s+%Q8v!$7U+O9Q9]!$7d-M5Hkeep!wd$Mi2N3Hms!s3$N!$2r$n21!#jU$1012!#j^%!sF$:i2O2R!xE%O!sR'01!sR,12=000i2P1e!t;$Pi2Q3A1!tj%Qi2R3A1!uE%Ri2S3A1!un%Si2T2A!s?%Ti2U2MC!s2$Ui2V4Hd!$9a%Vi2W4Hsrc!s4$Wi2X3Hd7!s3$Xi2Y3Hd!uX%Yi2Z3Hd!#8Z$Zi2[3Hd!wt%[i2\3Hd3!s3$\i2]3Hd!tj%]i2^3Hd!tQ%^i2_3Hd!tj%_!t/'`5Hfla!tY%`!t7%!s2-Z!s2-[!s2-\!s2-]!s2-^!s2-!t1%`i2a3!uT'ai2b3!uo'b!#Ss24!#Yx$g02hGQ5GO1O2f!#Sy8ei2c3EQM!wy$c!s+$Ji2d2HR!s2$di2e2M!xK%ei2f2R!s2%fOMi2g2KN!tN$gi2h3Hhi!s3$hi2i3Hlo!s3$i!sx%!sr'j2P!sf%ji2k2HL!s2$ki2l1!tO%li2m1!tH%mi2n4val!z7%no").
Qed.

  (* [comment removed for export] *)
  Ltac memcpy0_step HL P0 srcZ :=
    let dst := fresh "dst" in
    set (dst := Z_to_bv 64 (bv_unsigned sp0 - 546));
    lazymatch goal with HR : regs_ok _ _ ?Rc |- realizes _ (mkCfg (mkst ?Rc _ ?Mc _) _) _ =>
      assert (MC : mcH Mc dst (Z_to_bv 64 srcZ) 0 [])
        by (constructor; subst dst; rewrite ?u_small by lia; cbn [length]; try lia; reflexivity);
      assert (A1 : getr Rc 1 = (0x1b268 : word)) by (regv HR (1 : reg); apply bv_eq; reflexivity);
      assert (A10 : getr Rc 10 = dst)
        by (regv HR (10 : reg); subst dst; ed_lin ltac:(cbn [ev ENV]; rewrite ?P0); f_equal; lia);
      assert (A11 : getr Rc 11 = Z_to_bv 64 srcZ) by (regv HR (11 : reg); reflexivity);
      assert (A12 : getr Rc 12 = Z_to_bv 64 0) by (regv HR (12 : reg); reflexivity);
      destruct (CopySourceUWindow.ref_memcpy Mc dst (Z_to_bv 64 srcZ) 0 _ (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb)) MC Rc (0x1b268 : word)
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1b268) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x1b268) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x14b14) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) T.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9LfRefused ()) [] "#&RYp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000PS11g0013S12g001QS13Q!s%1g0026S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g002[Q!sw$3GS1=!sn$!sf&>O1S1?Q1;O2S1@Q1;g003lS1AQ11Q12Q16!sN%BO1pB1!tw$Cg004NS1Dg004hS1Eg005GS1FQ1;f2O2g005gS1GQ!s%~!s%9g006FS1H!u%%I!s,%JO1S1KO1S1L!s7%MO1!s$%S1NO1S1OO1S1PO1S1Q!s@,RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1d!t/%eO3Q1D!w7%6eS1ff3Q1HO2p,3sp0O3g008FS1gg00:3S1hp,2BLf4O2g04FiS1if3!sK$=jS1jg00?Wg00@Pg00Bap,4RCa1O1g00DA!s4/E`!s4+O4S1kQ!t#'5O2f3g04HfS1lO4p,4SPlog00I;S1mg00IWS1nQ!zL4!s%p=!s%O!{#&oO1S1pO1S1q!s7%r!x3'!s$,S1s!s;5!s$QS1tg00J5S1uQ1:!wk&2S1vO2!vJ$hiQ1mQ1vQ!vC~!vC%!s%A!~Z$wO1S1x!u,%y!u<1z!uO5{!s,%|!s@3!s$?S1}!~G$J_S1~g00K?S20g00LgS21g00NOS22g00R:S2!{>$1g00S`S24!tz-!x6%!s2+5O1S2!s'$6O1S27O1S28!t;$29O1S2:!tI$2S2;Q1Mg00P6S2<!w6$!y02!y`2!sc$=!u2-2>!uA02?O3Q1~Q20Q21Q22Q!u$&Q!t{03Q28O1S2@!sZ%A!t['BQ1MQ!tV&3!uS4=!ue7=Q1!uX$CO1S2DO1S2EO1S2F!t$%G!tg,HO1S2I!s6,JO1S2K!t|G!t7$!va%L!uc-2S2M!t~%g00Q\S2NO1!usJLO1S2OO1S2PO1S2Q!sv'R!uv-=!s%O!}I0S2S!s5/!s;'T!s,%U!uiJ!s%$!vu%VO1S2WO!uq0X!ty$U!ugJ!sc&S2Y!sf'Z!ua0!zd%[!sJ%\!w[M!th$]!th1^!y[7!{02!s8;!#5^$2_O1S2`O1S2a!s7%bO1!s$9S2c!vnO1!y\$dO1S2e!si,f!u/%g!xl1!~35!s2n=Q!x~%O1S2h!uS;!s$KS2i!xvJe!s]-2S2j!{V[!x'2!s%@!uV?S2k!sC=!s$/S2l!uYG!#;v+2S2m!zG4!u0+!s2^!z[%nO1S2o!u$?!s$9S2p!wqI1=Q18O1S2q!se-2S2r!zc43!s/-!s21!~/%O1S2!#>q7S2t!tZM!s}%>O1S2uO1S2v!sr02S2w!tg$3Q1JO1S2x!t$>y!sW%y!#3-9=!tJ3!#;s%!u$$!#>11S2{O1S2|!u>F!#;|,2S2}!tK&!#9'J=Q!wO3~!#=O$T>S30g00UdS31!sb,<Q24Q2QO1S32O1O3S33!#6TLdO1S34!t=035Q1MQ30Q!t34!vK03Q1p!v:+36!s1&3S37!xXI!tD%S3!#@9$39!tJ%:!tJE!~H%5O1S3;O1S3<!tR'=O1S3>!tS%?!uyMvO1S3@!uy1A!yx'`O1S3B!uHJ!#@r$3C!sn,D!sn'_O1S3E!#96L3Q!{b$3FO1S3G!tk1H!s{'^O1S3I!tkJGO1S3J!sn/K!sn']O1S3L!vPL!tc%M!tc1N!ss'\O1S3O!tcJMO1S3PO1S3Q!sq,R!sq'[O1S3S!tfI!xu'!sk'T!~Q->O!w^$!#@P@3=!sa'V!#34<!#7L329!tE,S3!#Ao-!s9&X!vuM!{4$YO!u=0!#Ar-!|?&[!vzJ!sp$S3!wV$]!sv'!#Ah$|!#46I[!t[1_!#8_63Q!#J6-S3!|@$a!t/@2sO1S3b!s{%c!s{$!#Hl=2A!sO%d!w]C!ta'!#CI$S3!#?h-!to-f!t93!#7A$!#8k<=Q2!|K$gO1S3hO1S3iO1S3jO!v;0k!#4hC!#F<$S3lO1S3mO1S3nO1S3oO3S3p!tcG3Q!tC/S3qO2S3r!tF$7!sfI13Q!u3%s!u31tQ!#:B<!v=92H!tX/uO2S3v!skT!s+%!vr%wO1S3x!s{/yO2S3z!uU$p!wzM!s%$!wr%{!sp'!#TR'S3}O2S3~Q1JQ!#EcY=Q!#Dw:S40!s951!w_J!~a%{O1S42O1S43!sm-2S44!{c,3P!t$%5!w&L42!tb16O2S47!vw@2JO2S48Q1JQ!#66;32O2S49Q!#>lF=!#CW$4:!tV/;O1O3S4<!~Z>P!uu%=!yq>!sT-s!sT%>!sTH3]!sT%?!sTE3>O2S4@!s}Il!s}%A!u%IY!sT%BQ1MQ!v$?!vi+2DO1S4CO1S4!s0$E!sg%F!t=$!#G2=38!sO%G!sO$3Q1ZO1S4H!t@>x!sW%I!sW'YO1S4J!tqF!#b1$O1S4K!si%L!si'XO1S4M!ts>6!sW%!#?4'WO1S4!#?4G!#3T$oO1S4!|/&!#?9+4!#?9'QO1S4!#?9G3Q4PO1S4!#SB&4U!sq%!#>\$!#I}G!#VP$4!u:$X!sd%YQ!#:c2=!u:4=Q!sT$!s$6S4Z!u1I2`!s]-2S4[!yuM!v`$\!sa,]!yoD\!sO%^!w&'TO1S4_!sW>Q!sW%`!sW'SO1S4!#>q=3C!sW%b!sW'RO1S4!#Z+:4;O2S4!#>l-|!vZ%e!t0=4D!t0%f!t0'VO1S4g!}n>O!sW%h!sW'UO1S4!#XjJn!wd1j!sk'!z/$k!{TI!#6I$S4l!sn,!#W+4!ym+!#F40!#I~+S4!tZ/!s9&o!tP'g00VP!tO+1nQ17!t8%p!sF+X8S4q!sI,tQ1}O3S4r!sG+Y`S4s!u>3=!to1!t{2!u25=Q!u^+!s$>S4tO1S4uO2Q1nQ!s3%vO2S4w!vo&!tx&I!tx&n!tT=!s%M=Q!#lx$!s$P3S4x!tb'!v;%!#C6;!s%/4E!st82!uAO=Q!#5%$S4y!ss8!sy&S4z!x1+[HS4{!t2$zO1S4|!yw<2f!se%S4}!sr,S4~O2S50!{;1!uf&4~O2!#6O&S51!v2'{!#@T2!sw052Q2JO2!sS7=Q!#lg+Q3u!sK9!sN$!#G%-Q3q!sP<3Q!#El-Q3y!sP>1=Q3w!sS,O1Q46!tQ>!#Ck-Q3}!uH;!#F=+!xV7!~;1!#ot%5!#Dm-!s7$!#PK$55!t33=Q!sA%!s3&!s{,!s+-!st3!s$$!sn4!sa8!tp,=Q!#9L'!s$6!uP=!sj2!zs&S56!so8!va:!s+,!s8'56O1S57O1S5!#\p$5!#Tx,!t^>!sT%O1S5:!tE6!{C1!x]213Q!t31O2Q1JQ23Q1KO1S5;!#8G'!yA5!t</!tj7!sN+!uH$<O1S5=!tu%>!tu6!t-6>!t-A=Q5=O1S5?O1!svF!sW%!sR0S5@!u-:=Q5!#`Q&5A!t'F=Q!sM/!w'4!yF1!s%+2@!t\1B!s5/!uAC1=Q!sW3Q2{!xd:!s?%!#Aj/!s{6!s~$2zO1S5CO1S5D!t%-!ue3D!tv6!z$5!ur15C!t~02Q1G!#<m%!#KY1!v}5!sm%!#]c2!z4=!s%'3bO1S5!#:A;!t<%qQ5;!sq$4!sy%2SO1O3g00]0S5FQ20O1O3!s$=S5G!sE?!s$~!s$HS5HQ10!u<$g00]PQ1kg00_2S5Ig00`dS5Jg00bWS5K!vn-!#4N,!#Bm2S5LQ1iQ1lQ1eg00dIS5M!z_9!s/,x!wH7S5NQ1~g00f4S5OQ23Q1LO1Q1~Q5OQ!#|1>!s8'4W!s}7O1S5PO1S5Q!sq&!#U`6!y&&3!t<:!yV+9!t&3!sW,5@!s4/!{Z%!s4%3Q1!s41O!s4,K!t@04!tw$RO1S5S!t|'p!s/'a!s/&!sA+2l!sA'?!u-4!v8/3Q!#[=4!tE1Q!s9416O1S5T!s<+!tL+!uR2!u6+?!tl3!sX+3L!s/'I!sJ4B!se'3Q1a!vB0b!s40c!s40dO1Q5FQ5O!}@A!s$GS5U!z3%gZS5Vg00iBS5WQ2;Q1MQ!$2^&5VQ5WQ!$2/%K!s:0!$0C%!#4_,!s?&!#T~$U!s:0X!s:6!#j]$\!s:0!#Q^$c!s:0!$&n$iO3S5X!s=-!#NW$lO3S5Y!s=-!#M~$pO3S5Z!s=-!#{v$tO3S5[!s=-w!#8[&S5\!s=-y!#Fu+]!s=-!#x|0S5^!sB-~Q1MQ3!vv$_!s=,!#wV%7O3S5`!s=-!#vI$?O3S5a!s=-A!s=$BO3S5b!s=-D!s=$EO3S5c!s=-H!s=$IO3S5d!s=-K!s=$LO3S5e!s=-N!s=$OO3S5f!s=-!wt$3SO3S5g!s=-T!s=$!ww0!#q2$!#pC&!s:&!x3$!#o]&!s:&!#o-'S5h!s=-_!sQ$aO3S5i!s=-!#mz'S5j!s=-d!sT$f!t#0!#l5$p!s:0!#k%/!s:&!#jP4!s?&v!s?;z!t$6~Q1JQ4!sN0!#fi$!#f\&!s:&7!sb6z!t7;k!s?;r!s?:!#ff05VQ!{k,!{]+!{O+!{A+!{3+!z}+!zj+!z\+!zN+!z@+!z2+!y|+!yn+!y`+!yR+!yD4!#c6&!s:&!yD$!#bq&!s:&!yD$!#bB&5VQ!y6,!y$+!xr4!#s\8!#;O&!#sO8!v_09Q!#_F,!s:&=!w4;>!s?;?!s?;@!s?;A!s?;B!t_6!#gI/!s:&G!vt5!#fo$!vt1!#f@$!vt/WQ!#e{$!#es&!s:&!~I$!#e7&!s:&!#d`/!s:&Y!sN$Z!s:0[!u&6]!u&6!~Z$!#b?&!s:&`!s:$a!s:0b!s:$!#87/!#aM$!#a@&!s:&f!s:$g!s:0h!s:$i!s:0j!s:$k!s:0m!s:$oO3Q5FQ5V!#;yd!s$~!s$<Q!#Hj%!#`d%Q!#`L&Q!#^w+!#]D'!#[\%Q!#Zn'!#ZS-52Q55O2Q!#Hs4Q1eO5S5kQ5Fg00jjS5lO1g00lT!s8%n=S5m!#?_+!s-$m!#;H$nf0!s5$l!s=,!$SE'9O2S5of7g00n]Q1kO1S5pf8p,5modelp,1Tg0146S5qg014PS5rQ5rg0150S5sQ10!s}$O2S5tg016[S5uO2S5vg018DS5wQ5tQ5uQ5wQ!sT,Q!u<$!s_%4Q5nO4S5xO2Q1DQ!s_%dQ1kQ5Ig01:LS5yQ5JQ5KQ5MQ!#IB$!y?&!#IJ$O5!sr+7Q5xO3dQ5qQ!tt$!#Jg&!tt/z!s3$m!s3%{!tf$!s9+Q5w!sY3!vX,O4!vq+4S5|!t}&{g01:lS5}g01<QQ5!v^$~Q1l!wF,Q5|O3df4f3g01>6S60Q5lg01>WS61Q1kf7Q5oO3O2S62Q62p,2Hhp,5HlazyQ1@Q1CQ1g!wv+;O2g01@E!t9$f1O3Q1jQ!$X],<O2f1f3O4Q1DQ1Cf2g01AkS63!sH+=O2f;Q5~O3O3g01I4S64Q1:g01c7S65!$Ua%3mO1S66O2S67O2S68Q1;g01e`S69Q1AQ10Q1BO1S6:O1S6;g02I4S6<!tY$;g01XeS6=!sI$pB0000Q!t3$Q3`O2S6>Q1PO4Q6;Q1DQ6;f0g01`^Q6:g04JQS6?O2S6@O3i201opB0120g04L?!$[I'Q!t8$f4Q!sq&S6Ag031C!v$/?O2f4g04N1S6B!s`,1G!s%|!#;+8!s$DS6!#Vh%S6DQ4|Q4~Q3`Q1Pf2Q5qQ1A!#Rk%1RCS6EQ20Q!uE/6DO3!y%$imS6Fg024CS6G!~q$24_S6H!{2%6HO1g02FPS6Ig01UDS6J!s8$5iS6KQ!s3&95S6Lg026kS6M!s;'7VS6Ng0285S6OQ6Og028US6Pg029YS6QQ6Jg02:DS6RQ6JQ4|O2g02:gS6SQ!s9%!xc%TO4g02<1S6UO7g02=4Q!t3&Q6PO2S6Vg02=Vf0!un%5mQ5yO2S6W!|w$mg02>Hf0f2O2Q5yO3dg02?4Q6JQ2Nf1O3O4S6Xi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1mQ4|!tn&Yf0i247__arith!sG$4i257liafas!sX%5Q6YeQ6FQ!w%$Q!v|/Q6I!uC&!vm%Q6L!uV,NQ!vY$Q6PQ!vO'FnS6ZQ6JQ6T!vE&5RO2S6[O3S6\Q!v[+4~O2O4Q6UO7Q6VQ6X!uR%!uF%!u=+g01koS6]Q3`!sn&^!s`$f0!u?%!u4&1mQ!sJ$g02GQS6_!#v/$6`O2!sT$eO=O6!}J%Q6AQ6@O3g02Dg!|e/@O2S6af5!zD1C!#WW'4uQ4vQ3nQ1Pf3!{#-Q!zz6CO3O2!vmf!vI'uO2S6b!vZ,3nO2S6c!v]EQ4u!sS$!vM2!thg!xR%cQ6[O3!th$!s7%b!u&'vO2O3!tpF6]Q3n!xJ$Q6]!w+%O2S6d!xR;nQ!xE$6dO2eO>!|R+CgS6eQ1kf5g01jIQ6a!#yP-!vO%fO2!#7G$5y!xo$H1S6gQ1;Q1ffAQ1HO2!s3$DQ5mQ!ss%7!#8,%6]Q1uQ1:f0O2S6h!sv&i!sv/i261bpB0126f0!$h]$f!z4&!su+6!su-v!sk&jO2S6k!sn,!wc&6J!wf3g025KQ6Jf1O2S6l!wmNg02;NQ6JQ14O2S6mQ6cO3S6ng02HMS6og02<!sT%m!x+&66O2O3S6p!x/Bi274__x1!un$7!t1$D!sf$]f0!uV$Q65f0!su&pB1127f0Q1vO!sl%4i28;!#46%_de!#4{$8!sj'jQ67O3Q6g!s4'J!vk09!vk%f0!wL191z!t\$9f1Q67f0O6i2:1H!t%$:i2;3H!#5J%;!s+%!sz05f1!y8/34c!~4&f6f2Q6>Q5RQ6?!|NIg02A@S6q!wd9!~TE2NO2S6r!|j$[!wN+!s^@[g02AdS6sg02BK!sq,!#Qy%!#x8$6tO2S6uQ1:O3S6v!t$&!xR=g01UbS6wQ1mQ2N!}`$g02BnS6xQ5Rg02CJQ6!$%j$!$Sq$6yO2O2S6z!#3|2z!#9Y%g02PgS6{Q1DQ1EQ1Pg036MS6|Q5RO1S6}O3!xr&5Rg036mS6~!tI'S70!}r$QlS71Q1E!y+&1EO1Q6_!s]%O!s?$1Eg037!zP+_f1!sI$f0!#Ro$DQ1Ef1f!st$37g!s1$2O3i2<1y!yW$<i2=1x!s1$=Q1PQ5RQ5qQ!#:n&72Q6}Q70g038J!tS$!tY$6JQ6|Q6Jf0!s_&6_!s:$~Q2Nf0O2!s<%g038o!sw$RQ72O<O<g039\!v},1Z?S73Q6wQ6x!up,4!uB&70Q5R!#9Y$!w\$5R!yC%75!sG,2NO3O2O2Q70Q6Jp-0p-0!tu$~Q6Hg03:>g03:j!~|$3;S!s-%<<!z7$4!yA%2g03<]S76!s^$!#s'$O2O3Q!s8&HO2!v[$=FO2!{s'O3!{u,l!{p-6GS77!zy7g03>2S78!{=9!|K8g02[gS79!sB7f3O6S7:!|6BmQ6o!|c,O7Q!}\X[!}Q$r!}Q'!t_:4O6!t1%=Q6OO1!szEoQ6m!th'8!}K;!#6o$i2>4__p!#6}$>i2?4__p!yz%?!xa,!y_$f1!y2%f!yR/75f2!y;$!||'f1O3!%,+$!#7S$!s+$>!s+$?f0!sh&1!ys$Q74f1f2O4!#7p&@2z!~N%@i2A2H!s2%AO!#=U'!~J%FQ1BQ6?O2Q6}O3ef1f0Q69!ur$7!t{&1m!#96$!{[%;!#<h$Q6>O2S7<O2!#>G%7<!sG$!}l$!ui%9!so&3`!so/Q67!sp&=!#8y$mQ7;Q67!s]/FQ6G!vK&!#7{3!#<W+!{#9!#7qF1tO2!yC$!xG'S7>!y#+!{b:!{'D!#Gr$!#=8&!yCE!y;%!~e'mQ1tf0O2S7?Q73f!vt%^Q65f1Q66O2S7@!v@%!x{3f0!va$=!#J|$7AQ1v!%,r%O3!#8=,8Q73Q7A!s}'!w5$eQ7<g02?SS7B!wl$!#E]H!}RW!#;}$T!#;}HTQ6sQ!#;PEQ!#;K'3`O2Q6x!u;$yO2!#F&2O2S7CO6!zx'8O2S7DQ7B!{J$!#Ce9!z$dm!#J>+1}!#Mr'S7E!z$,!s}9!zJ-!w2^p!w2Ip!w22O8!zvC!zm%f0!uL$S7F!zz&1!#;E'2NQ65f2!zu&G!w`%7G!w`&!{$+!{-+f0!zr'hi!zy8O2S7HO6!#3U/6xQ7;!sy$!#3;$S7I!#M]g\!v-0!z8=x!|U$yO2S7J!#B617JeQ7<Q!z0$!#6I'!tm+!z$X!yK-!#OlFp!#Ol%!xH/!xDF7F!uN$]Q7@!#Og%y!#3x0!wp/O2S7K!wl/!wY$=!sZ$eQ7DQ7HO6O=g03>V!#I'6!v;%1;g01f>S7L!#UO'BO2S7Mg01gdS7NQ5Ug01iJS7OQ1?!$3V'6FO3S7P!#;s$;Q1DQ1;f0Q7OQ1:Q5P!sF&QO!uT%6g02`7S7RQ11f0O1Q11!#ET$w!s`$1f2O1!#ER$!#<h%1uf3f!t&$uf3f1O2O3S7S!v%%!sI,2!{[$!s/$0O2!#FC%1f3O1!sA$!#=P%S7TQ7S!sB&4O1!t$$!sB&g02`Uf2!tJ%f0n20010!s#$12!s-%0i2B2b!{K%Bi2C2b!#?D$Ci2D1n!s1$DS7UQ!uR47T!wz$B!s+$C!s+$DS7Vf0Q1:!#RU%5PO2S7WQ7Q!#Gp%!#5v$7QO2O!#?/&:S7X!v}%Q7LQ7MQ5QO2Q7QO3eg021BS7Yf8Q7PO2g022bS7Z!sK$U!s;$f6O5!#Sy$1;Q!sO%!x42g03@@S7[!s<-O2dO3O2!x:/Q7[!t~'dO3Q1;eS7\O3!yW%Q!yR-CO2S7]Q!yM$!t:,2uO1S7^!y'&_!yK2f5!y<'!zO'3@cS7`!uf$]!#WY&O2S7a!s9&3oO2S7b!z9168!sm'S7c!th&!#hZ%nO2S7d!sS+Q!t&%!u&'DO2S7e!t6,f0O2!st-!tc'2WlQ7]Q1HO2S7f!ss/f0Q7d!sZ0S7g!s]%!#XF$Q!s5'Q6kQ7cQ5q!s2$8O2Q7`!sI'dO2g03BD!s6&3nO2O6Q1ffC!tB$f?!x7,`Q7f!tA,S7heQ!s&$ag03Cf!tt'O6Q7bg03EG!vR$!sv%!v_&p!t;$Fh!w#-Q3oO3O6Q7Yf9Q7_O2Q7ZQ7]Q5U!s6$f7!ya19!xM&!xE$!y6$?Q7^!yR&f4!y3/7e!y#34:O1S7i!y#&j!#3L26>!wC+!vI&>!#Hb$!sv+3aO2!sM$eQ7Yf:Q7j!t~&eQ5U!s6$f8!t~1:!t~'i!t~-i!{R'6>!{47EO2S7k!{44nO1S7l!u3&m!u34!~9%RO2S7n!u>27n!u>0kQ5SO2Q7n!u>&;Q7m!u>&kQ5U!s6$f9!u>1;!u>'l!u>-l!}j+nO3g03HI!#8@&;f7!#ZE+5pf4f<Q7\g03J4!#3}+!#S3$oO2f3!#5b%?g01TjS7pQ1@Q1@Q6wg03KXS7qQ1kg01F5S7rg01GUS7sf=!#32&N!#32,N!#32,tf<Q5pO5Q7rQ7sf0!tQ%M:S7uf<f8Q6?O3!sG$!u4$N[S7vf=!#L8$i2E5regs'!vg$EO2Q!tc-Q!t^$!s|&>!tT/O3S7wf=!tD2QQ7uf=f9!t?/Q7vf>!#ML,Eg02faS7x!u`%E@S7y!t0+!xK&!vN$z!t,&!#|1&O2p,1TO3f0!tk6@Q7wf?!t]7?f;!t]3@!t]%!sj3AQ7wf@!sj/1!sj&@f<!sj3Af1O2Q!u<$Q!u7+BQ7zfA!u+;!t:/CQ7wfB!t:/3!t:&Bf>!t:3Df4O2Q7UQ!#:}&7wQ7z!#:r0z!#:r-!{5'tQ7z!#cX$1;Q7w!s+$!u$1Gf0fF!u#8!#??&3P@!u,,FQ7wfE!u,/6!u,&EfA!u,,!$%+-!#|v/f2Q!#<]+WQ7QQ1;e!tp,W!tp68f0Q7ufGfC!t-5!tz4QefQg03SRS7{p,2BLO1Q5UfGf7g03U6S7|Q69Q1EQ1e!s+$!#l;$3VaS7}f0Q5U!#uk%!#?^$Q!#v2&Q7}Q1e!sE,dQ!%]B$QO2S7~fNO6fEf2g03XEO:Q1gg03Z1S80Q1fg03[VS81!sU$g03\3S82f7O1O3O1Q!tt+O2g03]XS83Q5Ug03_CQ11Q1?O1!#b6$__Q7|O4S84Q7~O3f!#hw%!#X0%;fRO2!s3$gQ!tD$Q!t?%SQ82f9!t:5Q!t5$Q84f0O3f9!uf'f0Q1efOO6!sn3RQ82f8!sn>Q1eO3f8!tc&CQ!$%],SO2S85fHg04OlS86O3Q1C!$&K1TO2f0g04QiS87!%\N,!te$0g03e<Q1kQ85fHQ86!#uR/!$0V&!s^-Q!$0r25qQ!$,yEQ!$W5/!$ni3=Q4!$W/'S88O2S89Q1IQ!%2d/!$ZH-w!$$033!t1B3Q2!$Vr'S8:O2S8;!%'f03!t74!$RH7!s>/!sG-4K!ta4!s$C!u%-6!$sY$!%,B-!$?M4!$?\4!u+/3!s>4!u/G!se5!sn;!tF14U!uWF!s$s3Q5H!$8w%!$4_5!#@,$5{Q5}!{/:O3!zgE!{R6!t303dg01cTS8<g02QRS8=Q1IQ1MO2S8>Q6wg02S3S8?Q85Q89Q6_Q1IO1S8@O3S8AQ6wQ8=Q1J!sX&B!s7$!sS%;!sS$JO1S8CO3S8D!sS'M!sS&E!sS,6f!sS$MO1S8FO3S8GQ6GO2S8HO2S8IO2S8JO2S8KO!$$I&6{Q8>Q1mQ6tQ5TO2S8LQ!#q''8=!su$mg02RQS8MQ1I!sN$qQ6JQ6tO2Q1MQ5T!#pB&!se$NO<!#X}au!#]{+!sy%O!#Y0B8L!#X}&!#hY'8<Q8AQ8Kg03faS8PQ85!~\+88Q8@!#L;/1;!#\S&]Q6hQ!#3q$Q!#At%6!#Y\_>!#Y\Ir!$&?,!#}9&88O2O3S8R!#YgN?!uA+f1!u@&S!#Yi:loO2S8T!#Yi/1ffS!#Oy$8U!#:7$!v8'!#A,%L!vj-O2O2S8V!t6&WO2!$3$f!v''u!xfC!th&t!$+v62NQ8@!t^$!xV16xQ8Q!#`s+6!#_%~!#_%&8R!#^vY8S!#^n3Q!#^`1!wk&6xQ8W!#^g%!{@56]Q8Q!v-$!up~!up7!{7%8RQ6u!$2a%!u{R!u3&S!#3u$!v'J!s[&W!uh,eO8!~q$BQ8J!#5P,BQ1mQ1n!%o,$8X!#3v%Y!#5X4Q8MQ1JQ8X!#5B%8X!#5S'!#5HeR!sy'S8ZQ6SQ!#5HEY!#5H7DQ8IQ!#5C1:Q8C!#5C?:O2S8[!#5C~!#5CH:!#5C$\!#5C\!u@$]!y92!#551!#5'28V!s^&^!#4ko8Z!#4kH8X!#4k:C!#4k9[!#4k~!#4k6\!#4kZ]!#4kN^!#4k?[!v-$!#4k~!#4k<\Q8Z!#4k_]!#35$!#4kP^!uh,!#4k&EQ8H!#4k,EQ1mQ5T!#4c%_!#4c9!#4R%!#4[k8O!#4PI_!#4P7GQ6G!#4P13nQ8F!#4P9i!#4E~!#4E9n!#4/[3nO2S8`!#4/S!s^%a!#4/pO!#4/H5T!#4/:F!#4/86i!}=~!}=8n!#4/Z`!#4/Na!#4/>6i!v-$!#4/~!#4/;6nQ8O!#4/_`!xT$!#4/Qa!uh,eO8Q6FO4!s$,g03hHQ85Q86O2efFQ60Q5lQ!$`c$HQ85O3O2O=Q7ufHQ6!#j+$g04SefSfHfOO3O6!#\~%85!sK$fD!#bI$!#\z/g03l4Q1kfTQ82f:!#^G-Q7ufIfE!s[$S8b!#TN/!#bM6m]S8cf0!t-0!#bV88cQ1e!sN6!#b_&TO2fQO6f0O8!u9'!#`E,!tx'!#`E4!tr0O4!sV&UQ82f;!#[<$<!u0%g03oAS8!t>'VO2S8e!s3%Q82f<O1O2S8f!#b\%DQ1Ef0!$_m%6DO1O1S8g!uM,!v&%_!sR+Q!t#+WO2S8hf0O2Q!sW5e!sW/f0Q1_!sM15q!sA$gO2Q8efSO6Q8fg03oX!tn$6!t}'!uZ$V!u,'3O2g041E!s;2!#ri$!#e,&!t^'!#tj%1ffW!$S~-1;!$SA&!#hR&fS!wE,WQ82f=!vm%H!t<%d!s;+Q1H!uU/g043NS8iQ1H!$HE'D!#<N,iQ1HQ1eO2!$H/%1nQ3<O1S8jO2S8k!#<^,iQ6_Q6xg043fQ1HQ2NQ7o!y\$j!#JN&jO2!#JEcrQ6s!#GS&j!$^XD8k!#<p4hfTO6O4!#v|'1ff1Q!&EX04Ucf2f>Q7ufMfI!|o$f1f0f5f3O7i2F2Q!s|%Fi2G3HL!tB%Gi2H5vals!s5%Hi2I2H!#3d$Ii2J3HK!td%Ji2K3HR!s3%!sF%KQ7Qf0O6!s3$:O9Q7z!s5,i2L5Hkeep!wd$Li2M3Hms!s3$M!$NM$n21!$-^$1012!$-g%!sF$:i2N2R!xE%N!sR'01!sR,12=000i2O1e!t;$Oi2P3A1!tj%Pi2Q3A1!uE%Qi2R3A1!un%Ri2S2A!s?%Si2T2MC!s2$Ti2U4Hd!$V8%Ui2V4Hsrc!s4$Vi2W3!sA'W!#p}24!#w&$g02hGQ5kO1O2f!#q'8ei2X3EQM!uK$X!s+$Ii2Y2HR!s2$Yi2Z2M!uu%Zi2[2R!s2%[OMi2\2KN!tN$\i2]3Hhi!s3$]i2^3Hlo!s3$^!sx%!sr'_2P!sf%_i2`2HL!s2$`i2a1!tO%ai2b1!tH%bi2c4val!wa%co").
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
  Variable cw : Z.                        (* [comment removed for export] *)
  Hypothesis Mgot : cell M 0x21c30 8 0x93218.
  Hypothesis Mcanary : cell M 0x93218 8 cw.
  Hypothesis Mnl : cell M 0x9323b 1 0.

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
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x14b14) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model)
               (t_die msg_refused (m_fs model)).
  Proof.
    pose proof SPlo. pose proof SPhi.
    unfold t_die.
    eapply (rf_segB (valsRE sp0 sp0 tid R cw) R M (valsRE_len sp0 sp0 tid R cw) eq_refl regs_okRF).
    apply (know_okLF sp0 BL Hvsp sp0 tid R M cw Mstack Mimg Mtid Htid Mgot Mcanary Mnl); lia.
  Qed.
End Refused.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
