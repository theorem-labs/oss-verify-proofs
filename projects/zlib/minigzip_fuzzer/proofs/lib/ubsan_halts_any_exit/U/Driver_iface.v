(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link (                ) *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* kreplay: replayed numerals moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* kreplay: replayed numerals moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (gu-mu) *)
(* kreplay (earlier pass, note): replayed numerals moved to the unpatched link *)
(* reloc_lits (earlier pass, note): moved to the unpatched link (gzio-ubsan5) *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Startup Printf_stdio_iface Zlib_iface.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation usegs := Usegs.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import CeilWin.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Usegs.
(* u2_fix_libimage: t3k-ue-1's Lib.Image.usegs is GzU.Usegs.usegs here (k1r's Lib.Image has no usegs) *)
Ltac2 kr_t_Driver_iface () := "C5ARocqVerifyHarness?AgentSubmission4Spec6Malloc4aptrC5ARocqVerifyHarness?AgentSubmission4Spec5Monad1MC5ARocqVerifyHarness?AgentSubmission4Spec6Driver>read_loop_bodyC5ARocqVerifyHarness?AgentSubmission1U4Exit7at_exitC5ARocqVerifyHarness?AgentSubmission6Malloc<MallocBlocks5blockC47Corelib4Init9Datatypes3appC5ARocqVerifyHarness?AgentSubmission4Spec6Malloc4optrC5ARocqVerifyHarness?AgentSubmission4Spec4Prog4bptrC46Stdlib5Lists4List2hdI5ARocqVerifyHarness?AgentSubmission4Spec6Driver9rd_result00I47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface=lx_pres_transI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03c5ARocqVerifyHarness?AgentSubmission1U<Driver_iface4DRVWI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface7lx_presK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2leC46Stdlib5Lists4List2InC5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface7rin_ivsK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2or01C47Corelib4Init5Logic7and_indI47Corelib4Init5Logic2or00K47Corelib4Init5Logic2or02C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic6or_indC5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface>lx_pres_weakenI47Corelib4Init5Logic5False00C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface6LXW_ZHC5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface:LXW_STDERRI46Stdlib9micromega:ZMicromega;ZArithProof00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface:ZH_STATICSC5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface>LX_STDERR_FILEC5ARocqVerifyHarness?AgentSubmission1U8F_atexit:RINIT_FLAGC5ARocqVerifyHarness?AgentSubmission1U8F_atexit8RATX_FINC5ARocqVerifyHarness?AgentSubmission7MallocU=RMalloc_iface:rheap_presC5ARocqVerifyHarness?AgentSubmission1U:Zlib_ifaceDlx_pres_of_heap_presC5ARocqVerifyHarness?AgentSubmission6Malloc:MallocTree3mem".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition RMAIN : Z := (symaddr Symbols.Ubsan.s_main).
Definition RTARGET_ALLOC_INIT : Z := (symaddr Symbols.Ubsan.s_target_alloc_init).
Definition RTARGET_ALLOC_COUNT : Z := (symaddr Symbols.Ubsan.s_target_alloc_count).
Definition RTARGET_RUN : Z := (symaddr Symbols.Ubsan.s_target_run).
Definition REMIT_PRINTF : Z := (symaddr Symbols.Ubsan.s_emit_printf).

Definition RGOT_LLVMINIT : Z := (symaddr (Symbols.Ubsan.Sec.s_got + 0x48)%Z).
Definition REMPTY : Z := LX_EMPTY.

Definition RTARGET_RUN_STACK : Z := 80 + LX_FUZZ_STACK.

Definition ceil_ok (sp0 : word) : Prop := alloc_ceiling <= bv_unsigned sp0 - 8388608.

Definition DRVW : list (Z * Z) :=
  [LXW_ZH; LXW_STDERR; (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024); (RINIT_FLAG, RINIT_FLAG + 5); (RATX_FIN, RATX_FIN + 296)].

Definition rdrv_pres (LB : list block) (SP : Z) (m m' : mem) : Prop := lx_pres LB SP DRVW m m'.

Lemma rdrv_pres_trans : forall LB SP m1 m2 m3, rdrv_pres LB SP m1 m2 -> rdrv_pres LB SP m2 m3 -> rdrv_pres LB SP m1 m3.
Proof.
ltac2:(KReplay.run1 (kr_t_Driver_iface ()) ["WithCeiling0"] "h02LBh12SPh22m1h32m2h42m3p;1p;6p10000p4p70R0p1000ep4p710R1p8P0p1001Vp4p710R2p8P0p1002Up4p710R0p8g003HR3p4p70p1004Fp4p710p8p1004cp4p70R4P1p8P4P2p8P4P0p8p1005Xp4p70R0p1006Kp4p710p8P0p1006bp4p710p8g007^j15Tg008>j10Tg008cj12Tg009Aj11Tg009dj14Tg00:Fj63T%53g00;Eg00;c#0#0#0R3#0#0#0#2#1%23#1#4[R3f4f3g00<Hf2f1f0E3X43X33W2W1W0o"). Qed.

Lemma rdrv_pres_of_lx : forall LB SP m m', lx_pres LB SP [LXW_ZH; LXW_STDERR] m m' -> rdrv_pres LB SP m m'.
Proof.
ltac2:(KReplay.run1 (kr_t_Driver_iface ()) ["WithCeiling0"] "p% p/I47Corelib4Init9Datatypes4list00S  p/C5ARocqVerifyHarness?AgentSubmission6Malloc<MallocBlocks5blockS !O1p/I47Corelib7Numbers7BinNums1Z00S #p/I45stdpp9bitvector;definitions2bv00S $p/K47Corelib7Numbers7BinNums1N02S %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1p/I47Corelib4Init9Datatypes6option00Q $Q %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1[S %Q %p/C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface7lx_presf3f2p/K47Corelib4Init9Datatypes4list02S %p/I47Corelib4Init9Datatypes4prod00Q #Q #O2S $p/C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface6LXW_ZHQ %Q $p/C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface:LXW_STDERRp/K47Corelib4Init9Datatypes4list01S %Q $O1O3O3S $f1f0O5p/C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface>lx_pres_weakenf4f4f3f3Q $p/c5ARocqVerifyHarness?AgentSubmission1U<Driver_iface4DRVWS &f2f1f0Q #Q %p/I46Stdlib9micromega:ZMicromega;ZArithProof00S %O1Q  Q %O1p/K46Stdlib9micromega6VarMap1t02Q #f1O2p/I46Stdlib9micromega6VarMap1t00Q #O1p/K46Stdlib9micromega5Tauto8GFormula04p/I46Stdlib9micromega=RingMicromega7Formula00Q #O1S %p/C46Stdlib9micromega5Tauto5eKindp/I47Corelib4Init9Datatypes4unit00S  Q  p/K46Stdlib9micromega5Tauto4kind01S  p/K46Stdlib9micromega=RingMicromega7Formula01Q #p/K46Stdlib9micromega7EnvRing5PExpr02Q #p/K47Corelib7Numbers7BinNums8positive03O2S 'p/K46Stdlib9micromega=RingMicromega3Op203Q 'O4p/K47Corelib4Init9Datatypes4unit01O7p/C46Stdlib9micromega5Tauto8BFormulaQ %Q  O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2p/K47Corelib4Init5Logic2eq01p/I47Corelib4Init9Datatypes4bool00S  p/K47Corelib4Init9Datatypes4bool01S %O2p/I47Corelib4Init5Logic2eq00Q  p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q %O3dp/C46Stdlib9micromega6VarMap4findQ #p/K47Corelib7Numbers7BinNums1Z01f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q #p/C56Stdlib6ZArith6BinInt1Z2leS %f0f0O2h04__x1]0f0f4O1h07__arithb0Q !p/C46Stdlib5Lists4List2InQ !f0f5O3f0h02H0W0h01bW0Q #p/C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface7rin_ivsS #Q $f0O2p/C47Corelib4Init5Logic6or_indS $p/I47Corelib4Init5Logic3and00S !Q %p/C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface:ZH_STATICSS  f1O2p/C56Stdlib6ZArith6BinInt1Z2ltS 'f1p/C56Stdlib6ZArith6BinInt1Z3addS (Q  p/K47Corelib7Numbers7BinNums1Z02S )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O2S *O2O2S +p/I47Corelib4Init5Logic2or00S ,Q !Q %p/C5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface>LX_STDERR_FILES -f1O2Q 'f1Q (Q -Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1S .O2S /O2O2S 0p/I47Corelib4Init5Logic5False00S 1O2S 2Q ,Q +Q ,Q 0Q ,Q !Q %Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S 0f1O2Q 'f1Q (Q 0Q .O2S .O2O2Q ,Q !Q %Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S 3f1O2Q 'f1Q (Q 3Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O2S 4O2O2Q ,Q !Q %p/C5ARocqVerifyHarness?AgentSubmission1U8F_atexit:RINIT_FLAGS 5f1O2Q 'f1Q (Q 5Q )p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O2S 6O2O2Q ,Q !Q %p/C5ARocqVerifyHarness?AgentSubmission1U8F_atexit8RATX_FINS 7f1O2Q 'f1Q (Q 7Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O2S )O2O2Q 1O2O2O2O2O2O2Q +p/C47Corelib4Init5Logic7and_indS +Q %Q  f2O2S (Q 'f2Q *O2S 8Q ,Q !Q (Q 8O2Q ,Q !Q %Q -f2O2Q 'f2Q /O2O2S 8Q ,Q !Q %Q 0f2O2Q 'f2Q .O2O2Q ,Q !Q %Q 3f2O2Q 'f2Q 4O2O2Q ,Q !Q %Q 5f2O2Q 'f2Q 6O2O2Q ,Q !Q %Q 7f2O2Q 'f2Q )O2O2Q 1O2O2O2O2O2O2S 9Q (Q 'f3Q *O2S (p/K47Corelib4Init5Logic2or01S :Q !Q %Q  f4O2S ;Q 'f4Q *O2S <O2Q ,Q !Q %Q -f4O2Q 'f4Q /O2S =O2Q ,Q !Q %Q 0f4O2Q 'f4Q .O2O2Q ,Q !Q %Q 3f4O2Q 'f4Q 4O2O2Q ,Q !Q %Q 5f4O2Q 'f4Q 6O2O2Q ,Q !Q %Q 7f4O2Q 'f4Q )O2O2Q 1O2O2O2O2O2p/K47Corelib4Init5Logic3and01S >Q ;Q <f1f0O4O3h02H2W0h02H1W0f0O5h02H0W0Q 2Q $Q 8Q 1Q 9Q 8Q +Q %Q -f3O2S +Q 'f3Q /O2S 8Q ,Q !Q %Q  f3O2Q (O2Q ,Q !Q +Q 8O2Q ,Q !Q %Q 0f3O2Q 'f3Q .O2O2Q ,Q !Q %Q 3f3O2Q 'f3Q 4O2O2Q ,Q !Q %Q 5f3O2Q 'f3Q 6O2O2Q ,Q !Q %Q 7f3O2Q 'f3Q )O2O2Q 1O2O2O2O2O2O2S 8Q +Q =p/K47Corelib4Init5Logic2or02Q !Q %Q  f5O2Q 'f5Q *O2O2Q ,Q !Q %Q -f5O2S -Q 'f5Q /O2S /O2S *Q ,Q !Q %Q 0f5O2Q 'f5Q .O2O2Q ,Q !Q %Q 3f5O2Q 'f5Q 4O2O2Q ,Q !Q %Q 5f5O2Q 'f5Q 6O2O2Q ,Q !Q %Q 7f5O2Q 'f5Q )O2O2Q 1O2O2O2O2S )O2Q :Q *Q )Q >Q -Q /f1f0O4O3O3h02H2W0h02H0W0f0O5h02H1W0Q 1p/C47Corelib4Init5Logic9False_indQ 8f0O2h02H1W0f0O6h02H0W0f0O6Q #Q &f1O2eh02HaW0h01aW0O<h01HW0h02m'W0h01mW0h02SPW0h02LBW0o"). Qed.

Lemma rdrv_pres_of_heap : forall LB SP m m', rheap_pres LB SP m m' -> rdrv_pres LB SP m m'.
Proof.
ltac2:(KReplay.run1 (kr_t_Driver_iface ()) ["WithCeiling0"] "h01Hh12LBh22SPh31mh42m'p;1p;4p;6g007^j12Tg00Y8j41Tg00Z=j60Tg003H#2g00;Eg00[CR0f3R1f2R2f1R3f0R4C1f4P1g00<HP2P3P4E0W0X40W3W2W1o"). Qed.

Definition rtarget_run_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (B lo : Z) (m : mem)
    (r : Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ 0 <= r <= 2
    /\ mem_inv usegs m' /\ frm0 fc' /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' (errno_addr tp) [C4 errv']
    /\ rauxv_ok m' B
    /\ (exists LK, RHEAP s' (LK ++ LB) m')
    /\ lx_statics m' /\ zl_statics m' /\ stderr_wfile m' /\ ssp_cells m' rr_guard
    /\ stdout_file m' (ps_so s')
    /\ adp_cells ATX1 m'
    /\ rdrv_pres LB (bv_unsigned sp) m m'.

Definition rtarget_run_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z)
         (errv : word),
  RHEAP s LB m -> In (p, A, cap) LB ->
  bytes_at usegs m A (to_bytes content) -> Forall (fun c => 0 <= c < 256) content ->
  zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
  lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m rr_guard ->
  stdout_file m (ps_so s) ->
  rdrv_statics m -> rw_cells usegs m RGOT_LLVMINIT [C8 (wz 0)] ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - RTARGET_RUN_STACK ->
  rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv usegs m -> frm0 fc ->
  bv_unsigned sp mod 16 = 0 ->
  a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
  implM usegs (run (if 0 <? L then znth content 2 else 0) (skipn (Z.to_nat (6 + L)) content)) s
        (rtarget_run_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB B lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz RTARGET_RUN) fc None m (seg_rom usegs)).


End WithCeiling0.
