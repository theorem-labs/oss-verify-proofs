(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link (                ) *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (gu-mu) *)
(* reloc_lits (earlier pass, note): moved to the unpatched link (gzio-ubsan5) *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_wfile.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation usegs := Usegs.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Usegs.
(* u2_fix_libimage: t3k-ue-1's Lib.Image.usegs is GzU.Usegs.usegs here (k1r's Lib.Image has no usegs) *)
Ltac2 kr_t_Zlib_iface () := "K5ARocqVerifyHarness?AgentSubmission4Spec4ZApi4zapi01C47Corelib4Init9Datatypes3fstI5ARocqVerifyHarness?AgentSubmission4Spec7ZTarget:target_ops00C5ARocqVerifyHarness?AgentSubmission4Spec6Malloc4aptrC5ARocqVerifyHarness?AgentSubmission4Spec5Monad1MC5ARocqVerifyHarness?AgentSubmission4Spec6Target<lib_free_optC5ARocqVerifyHarness?AgentSubmission6Malloc<MallocBlocks5blockC46Stdlib5Lists4List2hdC47Corelib5Lists7ListDef3mapC47Corelib4Init9Datatypes6lengthC47Corelib4Init9Datatypes3appC5ARocqVerifyHarness?AgentSubmission4Spec7ZTarget<deflate_initC5ARocqVerifyHarness?AgentSubmission4Spec6Malloc4optrC5ARocqVerifyHarness?AgentSubmission4Spec4Prog4bptrK5ARocqVerifyHarness?AgentSubmission4Spec7ZTarget:target_ops01C5ARocqVerifyHarness?AgentSubmission4Spec5Monad5implMI47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4prod00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface7lx_presC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00c5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface9lx_clientC5ARocqVerifyHarness?AgentSubmission3Lib3Mem2waI47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes6option02C47Corelib4Init5Logic8eq_transK47Corelib4Init5Logic3and01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC47Corelib4Init5Logic3notC5ARocqVerifyHarness?AgentSubmission3GzU5Usegs5usegsI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01c5ARocqVerifyHarness?AgentSubmission1U:Zlib_iface7rin_ivsK47Corelib7Numbers7BinNums8positive01I47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2or01C5ARocqVerifyHarness?AgentSubmission6Malloc<Malloc_iface8in_blockC5ARocqVerifyHarness?AgentSubmission6Malloc<MallocBlocks8blk_addrC5ARocqVerifyHarness?AgentSubmission6Malloc<MallocBlocks8blk_sizeC56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or02C46Stdlib5Lists4List2InC5ARocqVerifyHarness?AgentSubmission7MallocU=RMalloc_iface=ralloc_staticK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2ex00C5ARocqVerifyHarness?AgentSubmission7MallocU=RMalloc_iface:rheap_presC5ARocqVerifyHarness?AgentSubmission7MallocU=RMalloc_iface<rclient_addrC5ARocqVerifyHarness?AgentSubmission6Malloc:MallocTree3mem".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition lops : target_ops (M PState) bptr := Target.ops raw_malloc raw_free ps_so set_so_ps.
Notation za := the_zapi.

Definition LX_FUZZ : Z := (symaddr (Symbols.Ubsan.s_gz_uncompress + 0xc4)%Z).
Definition ZH_TEST_DEFLATE : Z := (symaddr (Symbols.Ubsan.s_target_run + 0x130)%Z).

Definition Z_COMPRESSBOUND : Z := (symaddr (Symbols.Ubsan.s_main + 0x14)%Z).
Definition Z_DEFLATEINIT_ : Z := (symaddr (Symbols.Ubsan.s_main + 0x34)%Z).
Definition Z_DEFLATE : Z := (symaddr Symbols.Ubsan.s_deflate).
Definition Z_DEFLATEEND : Z := (symaddr Symbols.Ubsan.s_deflateEnd).
Definition Z_INFLATEINIT_ : Z := (symaddr (Symbols.Ubsan.s_deflateEnd + 0xb8)%Z).
Definition Z_INFLATE : Z := (symaddr Symbols.Ubsan.s_inflate).
Definition Z_INFLATEEND : Z := (symaddr Symbols.Ubsan.s_inflateEnd).

Definition R_CALLOC : Z := (symaddr (Symbols.Ubsan.s_init_block + 0x250)%Z).
Definition R_BCMP : Z := (symaddr (Symbols.Ubsan.s_printf_core + 0xc1c)%Z).
Definition R_FPRINTF : Z := (symaddr Symbols.Ubsan.s_fprintf).
Definition R_FWRITE : Z := (symaddr Symbols.Ubsan.s_fwrite).

Definition A_ZVERSION : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x65)%Z).
Definition A_FMT_ERR : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x75)%Z).
Definition A_N_DEFLATEINIT : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x31)%Z).
Definition A_N_DEFLATE1 : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x21c)%Z).
Definition A_N_DEFLATE2 : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x396)%Z).
Definition A_N_DEFLATEEND : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x8e)%Z).
Definition A_N_INFLATEINIT : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x25)%Z).
Definition A_N_INFLATE : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x30b)%Z).
Definition A_N_INFLATEEND : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0xc9)%Z).
Definition A_BAD_INFLATE : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0xe)%Z).

Definition LX_GOT_STDERR : Z := (symaddr (Symbols.Ubsan.Sec.s_got + 0x40)%Z).
Definition LX_STDERR_PTR : Z := (symaddr Symbols.Ubsan.s_stderr).
Definition LX_STDERR_FILE : Z := (symaddr Symbols.Ubsan.s___stderr_FILE).
Definition LX_EMPTY : Z := (symaddr Symbols.Ubsan.s_oft_aligned_copy_empty).
Definition ZH_STATICS : Z := (symaddr Symbols.Ubsan.s____environ).
Definition ZL_MREPL : Z := (symaddr Symbols.Ubsan.s___malloc_replaced).

Definition ZL_RELRO_LO : Z := (symaddr Symbols.Ubsan.s_configuration_table).
Definition ZL_RELRO_HI : Z := (symaddr (Symbols.Ubsan.Sec.s_got)%Z).

Definition ZL_GOT_LO : Z := (symaddr (Symbols.Ubsan.Sec.s_got)%Z).
Definition ZL_GOT_HI : Z := (symaddr (Symbols.Ubsan.Sec.s_got + 0x88)%Z).

Definition ZS_SIZEOF : Z := 112.
Definition ZS_PUB : Z := 48.

Definition LX_PRINTF_STACK : Z := 8192.
Definition Z_DEFLATE_STACK : Z := 4096.
Definition Z_DEFLATEINIT_STACK : Z := 256 + RMALLOC_STACK.
Definition Z_DEFLATEEND_STACK : Z := 64 + RFREE_STACK.
Definition Z_INFLATEINIT_STACK : Z := 128 + RMALLOC_STACK.
Definition Z_INFLATE_STACK : Z := 1024 + RMALLOC_STACK.
Definition Z_INFLATEEND_STACK : Z := 64 + RFREE_STACK.
Definition ZH_TEST_STACK : Z := 160 + LX_PRINTF_STACK + 4096.
Definition LX_FUZZ_STACK : Z := 48 + ZH_TEST_STACK.

Definition lx_statics (m : mem) : Prop :=
  rw_cells usegs m LX_GOT_STDERR [C8 (wz LX_STDERR_PTR)]
  /\ rw_cells usegs m LX_STDERR_PTR [C8 (wz LX_STDERR_FILE)].

Definition zl_statics (m : mem) : Prop :=
  (forall a : word, ZL_RELRO_LO <= bv_unsigned a < ZL_RELRO_HI -> m a = None)
  /\ (forall a : word, ZL_GOT_LO <= bv_unsigned a < ZL_GOT_HI -> m a = None)
  /\ (exists v1 v2 : word, rw_cells usegs m ZH_STATICS [C8 v1; C8 v2])
  /\ rw_cells usegs m ZL_MREPL [C4 (wz 0)].

Definition LXW_ZH : Z * Z := (ZH_STATICS, ZH_STATICS + 16).
Definition LXW_STDERR : Z * Z := (LX_STDERR_FILE, LX_STDERR_FILE + 232).

Fixpoint rin_ivs (X : list (Z * Z)) (a : Z) : Prop :=
  match X with [] => False | iv :: X' => (fst iv <= a < snd iv) \/ rin_ivs X' a end.

Definition lx_client (LB : list block) (SP : Z) (X : list (Z * Z)) (a : Z) : Prop :=
  ~ rin_ivs X a /\ (SP <= a \/ in_block LB a \/ ((symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ ralloc_static a)).

Definition lx_pres (LB : list block) (SP : Z) (X : list (Z * Z)) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> lx_client LB SP X a ->
    m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None).

Lemma lx_pres_trans : forall LB SP X m1 m2 m3,
  lx_pres LB SP X m1 m2 -> lx_pres LB SP X m2 m3 -> lx_pres LB SP X m1 m3.
Proof.
ltac2:(KReplay.run1 (kr_t_Zlib_iface ()) ["WithCeiling0"] "h02a0h12E1h22E2h31Hh42H1h52H2h62Hah72Hch82LBh92SPh:2W1h;2W2h<1Xh=1ah>2m1h?2m2h@2m3p;1p;2p;5p;4p;3p;6p10000p4p710p1000ep4p710p8p1001BR0p4p7210R1P0p4p7200R2p8p1002@p4p70R3p10035R4p4p710R5p8P3p1003fR3p4p710R6p8g004cR7p4p70R8p1005ap4p710p8P8p10068p4p710p8P8p1006Tp4p710p8P8p10074p4p710R8p8P4p4p7211R9P0p4p7201p8P9p1007QR9p4p7201p8p1008Op4p70R0P5p8P0P6p8p1009Dp4p70R6P2p8P6P1p8P6p100:7p4p741100p8P6P9p4p7210p8P6P3p4p7210p8P6p100;5p4p73110p8P6P8p8P4p4p7210R4P2p8P2P4p8P4P9p4p7200R9p8P9P4p8g00;jj19Tg00<Jj2DTg00<jj13Tg00=Oj16Tg00=mj18Tg00>Pj1BTg00?2j55Tg00?kj2=Tg00@Gj17Tg00@ej2<Tg00ABj2;Tg00A^R4j24Tg00B9j4:Tg00C4j11Tg00Ccj32Tg00D=j1CTg00D_j6ATg00E=j4?Tg00EXj3>Tg00FUj1@Tf3R9g00Fnf2R2f1R83>f0R632#@p=0%97g00GbR71D77#9g00H@#3R3#3#3R1#3#3#3R0#6#8%61#8R1#BR5[R:f5R;f4R<P9P2P8D5f6R=P;P<P2P8D5g00He/=6%73%70'<,;6'4f9R0f8R3f7R>P8C:P<P2P8P6O3P=%12R?O1P>P?O1525P5P>P?%C1R1C0P5P>%19R9P1C0['4P4P>P9O1P3P9O1525P5P3P9P1C0P5P3%1<R9P1C0[P>P9O1P0P9O1525P5P0P9P1C0P5P3%1;R9P1C0['4P6P0P9O1f:R?P9O1525P5f;R9%1=P1C0P5P9%1>R@P1C0RA[P3P>P=P;O3P?P@O1P9P@O1525P5P9%13R3P1C0\A'4P4P9P3O1f<R4P3O1525P5P4P3P1C0P5P4%10R0P1C0[P4P0O1f>R3P0O1525P5P3P0P1C0P5f=R0%1?R?P1C0['4P6P0P?O1P3P?O1525P5f?R?%19P1C0P5P?%14R4P1C0[P?P4O1R?fAR9P4O1R3525P5P9P4P1C0R9P5f@RA%10P1C0[P5P?PAP4O1P3P8P=EAP8P=P6O1O1X39C?W;W2P8P6O2n2001000000120000000b0W:W1P8P6O2n2001000000121000000b0W7W6X=7P>P=P;P<P2D5eW5W4X@:X?:W>W<W9W8o"). Qed.

Lemma lx_pres_weaken : forall LB LB' SP SP' X X' m m',
  lx_pres LB SP X m m' -> SP <= SP' -> (forall b, In b LB' -> In b LB) -> (forall a, rin_ivs X a -> rin_ivs X' a) ->
  lx_pres LB' SP' X' m m'.
Proof.
ltac2:(KReplay.run1 (kr_t_Zlib_iface ()) ["WithCeiling0"] "p'0h02H0h11bh22Hah32Hch46__sat1h54__x1h64__x2h74__x3h81ah91Hh:2HLh;2HSh<2HXh=2Hbh>2Hrh?2Hxh@3Hx'hA2LBhB3LB'hC2SPhD3SP'hE1XhF2X'hG7__arithhH4__ffhI6__sat0hJ8__varmaphK5__withL1mhM2m'i001xp;1p;2p;5p;4p;3p;7p;8g00;jj1FTg00<Jj2mTg00<jj15Tg00=Oj1VTg00=mj1TTg00>Pj1bTg00?2j5QTg00?kj20Tg00ICj2<Tg00@Gj1BTg00@ej2YTg00ABj22Tg00B9j4jTg00FUj1;Tg00J<j17Tg00JaR0j21Tg00C4j1PTg00Ccj3?Tg00EXj3OTg00D=j1NTg00A^R1j28Tg00K;j2_Tg00Kcj3^Tg00LGj2]Tg00Lhj2MTg00MBj1LTg00Maj2DTg00NJj3KTg00O3j2\Tg00O_j1[Tg00P?j3ZTg00P_j2ITg00Q=j4XTg00Q[j1WTg00R9j1lTg00Rdj2HTg00SGj2kTg00Sij2iTg00TUj3hTg00U4j4eTg00Ufj3STg00V@j2=Tg00WAj1ATg00XBj1@Tg00YCj2>Tg00E=j4RTg00Y`j4dTg00Z:j3CTg00ZTj3cTg00Zkj1aTg00\3j4fTg00\^j7gTg00]Bj8`Tf0R2#5#5p=Jg004cR3f1R4;c2p=6f2R5/04/82p=9%52#5#5#5p=:f4R6f3R7'01254'8%a2#;'8p=41=54/12p=3g00GbR8P4g00]fP2Cfp=EP4g00^MR9g00^lR:P:g00_LR;P2g00_lFgp=GP7P9P:P:P;P5P4P2G`p=U%F3R91m88#FR<g00H@R=#5R>#JR?#5#JR@#V#T%V?#TR?#bRA[RBf7RCf5RDP7P4P2DQf6RE/0Df9RF,62f;RG,64[^131<C21<C4[^88g00HeRH%B>RI%B@R@'YRJ,22792f<RKf:RLf8RMP4CjP11<F5#;10G5f=RN%7>#5#7#7#:#:#:Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00J<g00<jg00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00J<g00J<g00J<g00<jg00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#BROP5P5%7=RP#7#7#7#7#:#:#:Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00J<g00<jg00<jg00<jg00<jg00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00<jg00<jg00<jg00<jg00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00<jg00<jg00<jg00J<g00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#BRQP5D4735'1PM%P7RRO1PFPRO15?Ag00FnRS?OFR%N?R?5?A#;%P69OSF=?A?#;['8P21<G6#;f>R?/0Df@RAPOPDPDPQPDD473D'1PLPEPD1<?ERS#;RR10AEfBRTPOPEPEPQPED4RU73E'1P5PMPCP2O2O1X@SPReP0f?RR/0EfARS?3EU10SCfCRUPOPCPCPQPCD4RV73C'1P210AC10TMfDRAPOPMPMPQPMD4RW73M1_I@12HIRX10H@12HJ[RY[10HIRZg00`LR[A^I@4UW210HJ\[^2ZP4g00`h1]HI'MPXeO1PYg00aNRYg00b:RX#LRI#L,D81D8I1D8X5K85K8g00bY'\%[Y3Z%FYP81I85P41I87CX%W8%l8RY1H8PRP1H8>R>'E,GY%N:R:PY1H8=R=/EP,GYP:1E=>,GYCUCU1kY;P2P5g00cERYg00ceR;'M1i25=?Y;dAh8H4CebHbJbKX58X68X78105410471057[[^58^68^78P2fER5PKfFRKP6PRO5bGb4bIb43SW3P2O1A3TCVP01=UMPW10UFPOPFPFPQPFD4RW935F'1P21=AFg00dEP3162K%A2RF%@2,>FR0,2G79G'8X13105GfGPOPGPGPQPGD473G'1P2fH,6212N099FN'8P1fIR1,64%A4RN%@4,>N,2?79?101RfKR1POPRPRPQPRD473R'1P21671%A6R1%@6,>1,2S79SfL/0TfNRS/=TR1POPTPTPQPTD4R7'1P3fO,6212U099FU'8X13PD16DS%ADRS%@D,>S,2T79TPAPDP4O2P2CRCd9S173CW>W=P4P2O2n2001000000120000000W0X13P4P2O2n2001000000121100000W0P2O110AL1=KLRKPOPLPLPQPLD4RQ'1ACKQ23CX3WP2O1n200100000021100010000W0P2O1n200100000021100011000CRO3W3W?P4P2O2n2001000000121000000W0W2X88PLPMPEPDP6DQeW<W:W;W9XMBWLXF<WEXD8XC8XB9WAo"). Qed.

Lemma lx_pres_of_heap_pres : forall LB SP X m m', rheap_pres LB SP m m' -> lx_pres LB SP X m m'.
Proof.
ltac2:(KReplay.run1 (kr_t_Zlib_iface ()) ["WithCeiling0"] "h02Hch12H0h21Hh32Hah42LBh52SPh61Xh72_Hh81ah91mh:2m'p;1p;2p;4p;3p;5g00;jj1CTg00<Jj2MTg00d_j4GTg00<jj12Tg00@Gj1:Tg00@ej2KTg00B9j4ETg00ICj2?Tg00FUj10Tg00?kj26Tg00V@j27Tg00J<j15Tg00Zkj18Tg00A^R0j21Tg00JaR1j24Tg00=Oj1LTg00=mj1JTg00>Pj1HTg00C4j1=Tg00Ccj3;Tg00EXj3>Tg00D=j1FTg00edj3ATg00Ufj3@Tg00Z:j3<Tg00?2j5DTg00ABj2ITf0R2#2#2p=Bf3R3f2R4'6f1R5/I2'1p=3%22#2#2#2p=9g004c#Cg00GbR61M66#Cg00fkR7f4R8P3P5P2CGg00HeP2P2g00H@R9#2R:#:%B:R;#2#B#:'KC3f7R<f6R=f5R>P5CEP01?=4#016<4f8R0/74%5:#2#5#5#9#9#9Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00J<g00<jg00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00J<g00J<g00J<g00<jg00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#:R:P4P4%59#5#5#5#5#9#9#9Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00J<g00<jg00<jg00<jg00<jg00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00<jg00<jg00<jg00<jg00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00<jg00J<g00<jg00<jg00<jg00J<g00H@O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#:R9C3%84#0'1'4'4%L;#JR;#HR?P>%=3R@O1P=P@O13;g00FnRA?>=@%F;R;5;?#0%=89>A==;?;#0['1P21?08#0f:R;/6>f;R?/7>P:P>P>P9C3%8>#0'1'4'4P<P=P>P116?=f<R?/7=P:P=P=P9C3%8=#0'1'4f=R=?A?<P216?<16=0P:P0P0P9C3%80#0'1R?f>RA/70R0'4;@2W0P2O117=<P:P<P<P9C3%8<#0'1'4P1P0P?f?R?f9R07AAP217?016?;R?P:P;P;P9C3%8;#0'1RAf@/7;R;'4R1A<A;23<W0P2O1P:P0P0P9C3%80#0'1A@A;29<?1W0P2O1n200100000021000010000W1P2O1n200100000021000011000O3W0W7P5P2O2n2001000000121000000W1W3X86P>P8P3P4P5DDeW2X:7W9W6W5W4o"). Qed.

Definition payload_ok (m : mem) (LB : list block) (D : Z) (d : list Z) : Prop :=
  bytes_at usegs m D (to_bytes d) /\ Forall (fun c => 0 <= c < 256) d
  /\ 0 < D /\ D + zlength d < 2^63 /\ zlength d < 2^30
  /\ (d = [] \/ exists b, In b LB /\ blk_addr b <= D /\ D + zlength d <= blk_addr b + blk_size b).

Definition lx_env (m : mem) (s : PState) (OW LB : list block) (sp tp : word) (B lo : Z) (errv canary : word) : Prop :=
  RHEAP s (OW ++ LB) m /\ lx_statics m /\ zl_statics m /\ stderr_wfile0 m /\ ssp_cells m canary
  /\ rauxv_ok m B /\ bv_unsigned sp <= B /\ B < 2^63
  /\ stk usegs m lo (bv_unsigned sp) /\ alloc_ceiling <= lo /\ GLOBALS_TOP <= lo
  /\ rw_cells usegs m (errno_addr tp) [C4 errv] /\ tp = wz RATP
  /\ mem_inv usegs m.

Definition lx_post_env (m m' : mem) (s s' : PState) (OW' LB : list block) (sp tp : word) (B lo : Z) (canary : word)
    (X : list (Z * Z)) (fc' : bv 32) : Prop :=
  (exists errv' : word, lx_env m' s' OW' LB sp tp B lo errv' canary)
  /\ frm0 fc'
  /\ lx_pres LB (bv_unsigned sp) X m m'
  /\ ps_so s' = ps_so s /\ ps_fa s' = ps_fa s.

Definition zs_pub (next_in avail_in total_in next_out avail_out total_out : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz next_in); C4 (wz avail_in); CB 4 pad1; C8 (wz total_in); C8 (wz next_out); C4 (wz avail_out); CB 4 pad2; C8 (wz total_out)].

Definition wint (rc : Z) : word := wz (rc mod 2^64).

Definition blk5_blocks (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) : list block :=
  let '(sp, wp, pp, hp, bp) := b in
  [(bp, Ab, z_dpend za); (hp, Ah, z_dhead za); (pp, Ap, z_dprev za); (wp, Aw, z_dwin za); (sp, As, z_dstate za)].

Definition iblocks (w : option bptr) (Aw : Z) (sp : bptr) (As : Z) : list block :=
  match w with Some wp => [(wp, Aw, z_wsize za)] | None => [] end ++ [(sp, As, z_isize za)].

Record zreps : Type := mkZreps {
  zr_d : mem -> Z -> list block -> DS za -> Prop;
  zr_i : mem -> Z -> list block -> IS za -> Prop;
  zr_d_frame : forall m m' S LBz ds, zr_d m S LBz ds ->
    (forall a, 0 <= a < 2^64 -> (S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_block LBz a) ->
       m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None)) ->
    zr_d m' S LBz ds;
  zr_i_frame : forall m m' S LBz is, zr_i m S LBz is ->
    (forall a, 0 <= a < 2^64 -> (S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_block LBz a) ->
       m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None)) ->
    zr_i m' S LBz is;

  zr_d_stream : forall m S LBz ds, zr_d m S LBz ds -> exists j : list byte, rw_cells usegs m (S + ZS_PUB) [CB 64 j];
  zr_i_stream : forall m S LBz is, zr_i m S LBz is -> exists j : list byte, rw_cells usegs m (S + ZS_PUB) [CB 64 j]
}.

Section Api.
Variable R : zreps.

Definition strm_in_frame (sp : word) (S B : Z) : Prop :=
  bv_unsigned sp <= S /\ S + ZS_SIZEOF <= B /\ S mod 8 = 0.

Definition compressBound_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (n : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom usegs)
    /\ (1 <= n <= ZH_MAX -> a0 = wz (z_bound za n)).

Definition compressBound_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (n : Z),
  0 <= n < 2^30 -> a0 = wz n -> mem_inv usegs m ->
  evt usegs (compressBound_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_COMPRESSBOUND) fc None m (seg_rom usegs)).

Definition deflateInit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : option (bptr * bptr * bptr * bptr * bptr)) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ match r with
       | Some b => exists As Aw Ap Ah Ab,
           lx_post_env m m' s s' (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_OK
           /\ rw_cells usegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
           /\ zr_d R m' S (blk5_blocks b As Aw Ap Ah Ab) (d_init za)
       | None =>
           lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_MEM_ERROR
           /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j])
       end.

Definition deflateInit_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint (-1) -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM usegs (deflate_init lops za) s
        (deflateInit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT_) fc None m (seg_rom usegs)).

Definition deflate_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S D C : Z) (LBz : list block) (d out : list Z) (ds : DS za) (ai ao flush : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' p1' p2',
    let '(ds', ai', ao', bs, rc) := d_deflate za d ds ai ao flush in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch ([(lo, bv_unsigned sp); (S, S + ZS_SIZEOF); (C + d_total_out za ds, C + d_total_out za ds + zlength bs)]
              ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ a0 = wint rc
    /\ rw_cells usegs m' S (zs_pub (D + d_total_in za ds') ai' (d_total_in za ds') (C + d_total_out za ds') ao' (d_total_out za ds') p1' p2')
    /\ zr_d R m' S LBz ds'
    /\ u8arr usegs m' C (to_bytes (zstore out (d_total_out za ds) bs))
    /\ bytes_at usegs m' D (to_bytes d).

Definition deflate_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (S D C cl : Z) (LBz : list block) (d out : list Z) (ds : DS za) (ai ao flush : Z) (p1 p2 : list byte) (lo B : Z),
  rw_cells usegs m S (zs_pub (D + d_total_in za ds) ai (d_total_in za ds) (C + d_total_out za ds) ao (d_total_out za ds) p1 p2) ->
  zr_d R m S LBz ds ->
  bytes_at usegs m D (to_bytes d) -> Forall (fun c => 0 <= c < 256) d -> 0 < D -> D + zlength d < 2^63 ->
  u8arr usegs m C (to_bytes out) -> zlength out = cl -> 0 < C -> C + cl < 2^63 ->
  0 <= ai <= 1 -> d_total_in za ds + ai <= zlength d -> 0 <= ao <= 1 ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->

  C + cl <= lo -> D + zlength d <= lo -> (C + cl <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= C) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= C \/ C + cl <= blk_addr b) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= D \/ D + zlength d <= blk_addr b) ->
  (D + zlength d <= C \/ C + cl <= D) ->
  d_total_out za ds + zlength (snd (fst (d_deflate za d ds ai ao flush))) <= cl ->
  zl_statics m ->
  strm_in_frame sp S B -> stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo ->
  lo <= bv_unsigned sp - Z_DEFLATE_STACK -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= B -> B < 2^63 ->
  mem_inv usegs m ->
  a0 = wz S -> a1 = wz flush ->
  evt usegs (deflate_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S D C LBz d out ds ai ao flush lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE) fc None m (seg_rom usegs)).

Definition deflateEnd_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK
    /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j]).

Definition deflateEnd_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) (ds : DS za)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_d R m S (blk5_blocks b As Aw Ap Ah Ab) ds ->
  d_end za ds = Z_OK ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM usegs (deflate_end lops b) s
        (deflateEnd_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEEND) fc None m (seg_rom usegs)).

Definition inflateInit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ match r with
       | Some p => exists As,
           lx_post_env m m' s s' (iblocks None 0 p As) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_OK
           /\ rw_cells usegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
           /\ zr_i R m' S (iblocks None 0 p As) (i_init za)
       | None =>
           lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_MEM_ERROR
           /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j])
       end.

Definition inflateInit_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz A_ZVERSION -> a2 = wz ZS_SIZEOF ->
  implM usegs (lib_malloc lops (z_isize za)) s
        (inflateInit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEINIT_) fc None m (seg_rom usegs)).

Definition i_wants (comprc : list Z) (is : IS za) (w : option bptr) : bool :=
  i_wants_window za comprc is && (match w with None => true | Some _ => false end).
Definition i_ok (comprc : list Z) (is : IS za) (w r : option bptr) : bool :=
  if i_wants comprc is w then (match r with Some _ => true | None => false end) else true.
Definition i_window (comprc : list Z) (is : IS za) (w r : option bptr) : option bptr :=
  if i_wants comprc is w then r else w.

Definition inflate_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S C U : Z) (comprc uc : list Z) (is : IS za) (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z)
    (lo B : Z) (canary : word) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' p1' p2' Aw' ni',
    let '(is', ai', ao', bs, rc) := i_inflate za comprc is 1 1 (i_ok comprc is w r) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' (iblocks (i_window comprc is w r) Aw' sp_ As) LB sp tp B lo canary
                   [(S, S + ZS_SIZEOF); (U + i_total_out za is, U + i_total_out za is + zlength bs)] fc'
    /\ (w <> None -> Aw' = Aw)
    /\ a0 = wint rc

    /\ rw_cells usegs m' S (zs_pub ni' ai' (i_total_in za is') (U + i_total_out za is') ao' (i_total_out za is') p1' p2')
    /\ (rc = Z_OK -> ni' = C + i_total_in za is')
    /\ zr_i R m' S (iblocks (i_window comprc is w r) Aw' sp_ As) is'
    /\ u8arr usegs m' U (to_bytes (zstore uc (i_total_out za is) bs)).

Definition inflate_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S C U cl size : Z) (comprc uc : list Z) (is : IS za)
         (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub (C + i_total_in za is) 1 (i_total_in za is) (U + i_total_out za is) 1 (i_total_out za is) p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  (exists b, In b LB /\ blk_addr b = C /\ blk_size b = cl) -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl ->
  Forall (fun c => 0 <= c < 256) comprc ->
  (exists b, In b LB /\ blk_addr b = U /\ blk_size b = size) -> u8arr usegs m U (to_bytes uc) -> zlength uc = size ->
  0 <= i_total_in za is < cl -> 0 <= i_total_out za is < size ->
  (U + size <= C \/ C + cl <= U) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATE_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz Z_NO_FLUSH ->
  implM usegs (if i_wants comprc is w then lib_malloc lops (z_wsize za) else ret lops None) s
        (inflate_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is w Aw sp_ As lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATE) fc None m (seg_rom usegs)).

Definition inflateEnd_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK
    /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j]).

Definition inflateEnd_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (is : IS za) (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  i_end za is = Z_OK ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM usegs (bind lops (lib_free lops w) (fun _ => lib_free lops (Some sp_))) s
        (inflateEnd_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEEND) fc None m (seg_rom usegs)).

Definition zlib_ok : Prop :=
  compressBound_stmt /\ deflateInit_stmt /\ deflate_stmt /\ deflateEnd_stmt
  /\ inflateInit_stmt /\ inflate_stmt /\ inflateEnd_stmt.

End Api.

Definition rfuzz_one_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' LK,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' LK LB sp tp B lo canary [LXW_ZH; LXW_STDERR] fc'
    /\ (length LK <= 2)%nat
    /\ r = 0 /\ a0 = wz 0
    /\ payload_ok m' LB D d.

Definition rfuzz_one_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (errv canary : word),
  RHEAP s LB m -> lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m canary ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - LX_FUZZ_STACK ->
  rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv usegs m ->
  bv_unsigned sp mod 16 = 0 ->
  payload_ok m LB D d ->
  frm0 fc ->
  a0 = wz D -> a1 = wz (zlength d) ->
  implM usegs (fuzz_one lops za d) s
        (rfuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz LX_FUZZ) fc None m (seg_rom usegs)).
End WithCeiling0.
