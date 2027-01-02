(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B14 combined 1.4 edition (            ,           , DEV;                ,                   ): from the b3 TM copy (                       ) with the return addresses mapped by call ordinal (                  ), the read-only objects found by their bytes (                      ), the static ranges by section delta, the 1.4 GOT read off the ELF, and the ASan 1.4 WILD form (                , option (a)): the combined image has the same uncompress2_z + wrapper split. *)
(* w5b-carry (          ): A/RT_iface.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* pkg-both-p3-r2 (          ,           ): ALLOC_RAS +=         and SITE_TRACES += [       ;        ], [       ;        ], the RT-both traces the ordinal lift from RT-ASan missed (unit-d audit       ;                   /        /       ). The 4 rows that never happen stay. *)
(* w5a-carry (            ): A/RT_iface.v, source md5                                 , mover md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* reloc-w5rta                                  *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.StrFun Asan.Spec.Canon ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.K1A.Spec.PrintfFormats.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.IcptSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB. Local Notation symaddr x :=
  ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_iface () := "C46Stdlib5Lists4List2hdC47Corelib5Lists7ListDef3mapI47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3appK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3lebK47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface5mcostI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes4bool01c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface4MEMKc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface:MCOST_PRIMK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8mcost_eqC47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib6ZArith6BinInt1Z6leb_leC47Corelib4Init5Logic5proj2C35stdpp4base6FilterC4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic8eq_transC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsI45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9unwind_okC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z6moduloC47Corelib4Init5Logic3notI47Corelib4Init5Logic2or00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9unwind_chC46Stdlib5Lists4List2InC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>R_unwind_chain8uw_chainI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00C46Stdlib5Lists4List:in_map_iffK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or01C46Stdlib5Lists4List9in_or_appK46Stdlib9micromega6VarMap1t03K47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>R_unwind_chain7fp_stopc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9ALLOC_RASc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface;SITE_TRACESc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface:USTACK_TOPC46Stdlib5Lists4List8map_consK46Stdlib9micromega=RingMicromega3Op205c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface3rtsC4ELinuxProcessSemantics5Riscv7Prelude5bvmapc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS:mat_stableC45stdpp9bitvector;definitions7Z_to_bvI47Corelib4Init9Datatypes4prod00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7rt_liveC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9rt_creditc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface3ARTC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7call_okc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface<unwind_ok_chc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface?malloc_contractI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8LIVE_MAXC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_ifaceBmalloc_contract_okK47Corelib4Init9Datatypes4prod01c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface=free_contractc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface@free_contract_okc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_ifaceBfree_null_contractc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_ifaceEfree_null_contract_okC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface4PMfdI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation mem := (word -> option byte).

Definition SEGTOP_A : Z := 0x5ff000.

Definition USTACK_TOP : Z := 0x800000000000.
Definition STACK_WIN : Z := 0x800000.

Definition RT_STACK : Z := 0x10000.

Definition LIVE_MAX : Z := 64.
Definition FRAMES_MAX : nat := 16.

Definition MEMK : Z := 64.
Definition MCOST_PRIM : Z := 2 ^ 20.

Definition mcost (n : Z) : Z := if n <=? 64512 then 134217728 else 64 * (2 * n + 1196032).

Lemma mcost_eq : forall n, mcost n = MEMK * (MCOST_PRIM + (if n <=? 64512 then MCOST_PRIM else 2 * n + 16384 + 131072)).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iface ()) [] "p'0h02Hah16__sat1h24__x1h37__arithh44__ffh56__sat0h68__varmaph75__with81bi001bh91np;1p;2p;3p;4p;7p-1R0p10000p4p710p8P0p1000GR1p4p710p8P0P1p4p7210p8P0p1000cp4p710p8P0p1001DR1p4p710p8P0P1p4p7210p8P0p1001ap4p710p8g002>j14Tg002cj15Tg003Aj2QTg003^j12Tg004Cj23Tg004`j21Tg005=j2BTg005Zj39Tg0064j2;Tg006Nj2>Tg0076j2=Tg007Rj2<Tg007nj3PTg008Rj2OTg0093j1MTg009Sj1LTg00:3j2KTg00:Qj1ETg00:oj1DTg00;Zj27Tg00<=j2CTg00<`j3:Tg00=Cj38Tg00=fj1FTg00>Dj3GTg00>gj4HTg00?Rj7ATg00@6j2ITg00@Xj2JTg00ADj3@Tg00Acj4?Tg00BUj1NTf0R0#2#2p=6%20#2#2#2p=0g00D7R1g00DUR2#4#4#4#4#4#6#0#0#5,Q0R3g00E:R4P4P4P1P0%22R5#2R6#0R7#0#0R8#2#6R9#6#0#0#5%57R7%55R:f2R;'3R<%46#6#4#6#0#0#0#5R6'1'3n0100000020000%45#6R5#5R=,B:R>P4P1P0P>%58R8,1<%59R9'1n0100000020000'1,37591P011>>,37,;11>:=g00EZR</=:R?1<<=1=<>[R@[1<<:RAg00F8RBf1RC9P:=UW01<<>\B^0APCg00FT1O<:';P?eO1P@g00G:R@#M%L@1K1C%E1%D1R@g00Gfg00HER?P?g00HeR?P11717RA171:RB1C125:1R217165815:1g00IE%F59G1B1718981217195815819:1ACHg00IlFA1I@?P0P;g00JLR?,;41J0;=94?dA@1<CC?b4b6b7X2113:0R:/16,3711:8/19R9,1>,37591^21P0f5O1b3b1b5b1n0110000020001b8%N0g00Jlg00LMR0P4P1P3P0P9n0100000020000'1'3591eW9o"). Qed.

Lemma mcost_prim_le : forall n, 0 <= n -> MEMK * MCOST_PRIM <= mcost n.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iface ()) [] "p'0h06__sat1h12Hah27__arithh34__ffh46__sat0h58__varmaph65__with74__x1h82Hnh91bi001bh:1nh;1zp;2p;1p;3p;4p;8p;6p;7g007Rj21Tg002>j14Tg002cj15Tg003Aj2UTg003^j10Tg004Cj23Tg004`j22Tg005=j2ETg006Nj2DTg0076j2?Tg007nj3ATg008Rj2^Tg0064j2@Tg0093j1VTg009Sj1TTg00N4j1NTg00:Qj1MTg00:oj1LTg00;Zj26Tg00=fj1KTg00>Dj3GTg00<`j38Tg00=Cj39Tg00@6j2FTg00@Xj2HTg005Zj3ITg00ADj3JTg00Acj4CTg00NRj2=Tg00O;j1>Tg00OZj3BTg00PCj2OTg00Poj2PTg00Q[j3QTg00:3j2RTg00<=j2STg00R;j1]Tg00R]j8\Tg00BUj1[Tg00SAj1WTg00Tfj6XTg00>gj4YTg00?Rj7ZTf0R0#0#0p=:%00#0#0#0p=7g00D7R1f1R2g00UDP0CYp=<P2g00GfR3g00HER4P4g00HeR5P0g00IlFZp=;g00EZR6/10R7P1g00JlR8g00LMR9g00E:R:P1g00DUR;#4#4#4#4#4#:#7#7#5,U2R<P9%0;R=#5R>/32%0=#7R?#7#7R@#5RA'2%0@#:#5R@'2RBn0100000020000'2'3RC1389R9/10X;1P<P:P:%5?R?%4=#:R=#5R<,E>R8'3RDP:P1P0P8f3,3>/2A/2@n0100000020000,28,3?'1P01D><RE1?6>RF116<1?68[RG[RH116>RIg00F8RJAA><2UW1R<1168\J^1IRIP2g00FT1^6>'@PFeO1RFPGg00G:RJ#VRK%TJRL%N1%M1RM%L1RN161?RO161>R>%K=5G1R=581RPA91==981O'<';1FN5RQP0f2RRg00JLRS,@:1H0R=I:SdAJ162CCRSb3b5b61288,3?,1DP0b2b0b4b0PEPHP<PIPFPGg00UkRG,=1RF%>G#>,=19B1Fg00VJ'O'P=QJKPL1R12PMPNP3P4P4P516161S1;R;'<,;N%]4A81>;161A591161@591991=981O,<P,;NG\PQPSb3b5b6X71128B,3?,1D\7^71P0f6f5O2b2b0b4b0n0110000020101b9119Ce%[2%W2EXW8X:1o"). Qed.
Lemma mcost_small : forall n, n <= 64512 -> mcost n = 2 * (MEMK * MCOST_PRIM).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iface ()) [] "h02Hnh11bh21np;1p;2p;3p;4p;6g002>j12Tg002cj13Tg007Rj27Tg003^j11Tg004Cj24Tg004`j2<Tg005=j2;Tg005Zj35Tg0064j29Tg003Aj28Tg00W6j2:Tg00WVj4?Tg00Tfj6>Tg00BUj1=Tf0R0#1#1p=6%10#1#1#1p=0g00D7R1g00DUR2#2#2#2#2#2#6#0#0#3R3,70g00E:R4g00JLR5P4P1P0%12R2#1R6#0R7#1#0#0#0#0#0#3%37R7%32R8f2R9'4%26#6#2#6#0#0#0#3'<'4n0100000020000%22#6#3,;8,47,48R7551X141917f1R7/83R2A54251793[17731893=545[1:73P0C?E>%=7g00Jlg00LM'4,48551eW0W2o"). Qed.

Definition e_malloc : Z := 0x578f4.
Definition e_free : Z := 0x578f0.
Definition e_calloc : Z := 0x564c0.
Definition e_strlen : Z := 0x468d8.
Definition e_strnlen : Z := 0x468dc.
Definition e_memchr : Z := 0x468f0.
Definition e_memset : Z := 0x56598.
Definition e_memcpy : Z := 0x5659c.
Definition e_asan_memcpy : Z := 0x565a0.
Definition e_asan_memset : Z := 0x56a3c.
Definition e_read : Z := 0x468f8.
Definition e_fwrite : Z := 0x468fc.
Definition e_vprintf : Z := 0x46908.
Definition e_vfprintf : Z := 0x4690c.
Definition e_fprintf : Z := 0x46914.

Definition e_stack_malloc (k : nat) : Z :=
  match k with 0%nat => 0x41458 | 2%nat => 0x4175c | _ => 0x415cc end.

Definition set_shadow_vals : list Z := [0; 1; 2; 3; 4; 5; 6; 7; 0xf1; 0xf2; 0xf3; 0xf5; 0xf8].
Definition e_set_shadow (v : Z) : Z :=
  match v with
  | 0 => 0x59460 | 1 => 0x59478 | 2 => 0x59490 | 3 => 0x594a8 | 4 => 0x594c0 | 5 => 0x594d8 | 6 => 0x594f0
  | 7 => 0x59508 | 241 => 0x59520 | 242 => 0x59538 | 243 => 0x59550 | 245 => 0x59568 | _ => 0x59580
  end.

Definition fs_size (k : nat) : Z := Z.shiftl 64 (Z.of_nat k).

(* B14 1.4: the zlib and harness returns read off the 1.4 combined image (                                    ),
   each the instruction after its call, matched by the call's ordinal in its function (                  ):
   deflateInit2_'s five ZALLOCs                                         (1.3.1:                                
          ); inflateInit2_'s ZALLOC(1, 7176)         and ZFREE         (1.3.1:                ); inflateInit_'s own
   ZALLOC         (1.3.1:        ; at 1.4 inflateInit_ is still its own copy at        , not ASan's tail jump);
   the harness's malloc / free calls                         (1.3.1:                        ; harness code +0x5c). *)
Definition ALLOC_RAS : list Z :=
  [0x85008; 0x8505c; 0x85080; 0x851b0; 0x852e8; 0x8537c; 0x88494; 0x88628; 0x88670; 0x886b8;
   0x88744; 0x88d04; 0x88d5c; 0x88db4; 0x88e0c; 0x88e3c; 0xa08c8; 0xa0964; 0xa75ec; 0xa7b58;
   0xa7b88; 0x85474; 0x854ac; 0x877b8; 0xa0b84].

Definition SITE_TRACES : list (list Z) :=
  map (fun r => [r]) ALLOC_RAS ++
  [[0x86a88; 0x85350];
   [0x86a38; 0x85350];
   (*         (AUSCAN /         STATE r1 item): the two rows above are the v6 file-pass frees of
      LLVMFuzzerTestOneInput, returning at +0xf74 (UB_rt_entry_file f8f, after a failed open) and +0xf24
      (f10, after the close), each under target_run+0xcc; the first row held a bundle pc before. *)
   [0x8630c; 0x85350];
   [0x86314; 0x85350];
   [0x8686c; 0x85350];
   [0x86b50; 0x85350];
   [0x86b58; 0x85350];
   [0x854ac; 0x85350];
   (* B14 1.4: inflate's window ZALLOC (       ) under uncompress2_z's two inflate calls (       ,        ), then
      the uncompress2 wrapper's return        .  The wrapper (       ) holds destLen in s0 (`mv s0,a1`), so the
      next record is read at the caller's &dstLen: the chain stops on the fuzzer's fake arm (these finite traces)
      and reads stale stack on its real arm (WILD_SITES below), as at ASan 1.4.  1.3.1's 4-word traces ended
             ;        . *)
   [0xa75ec; 0x9fb60; 0x9fcd8];
   [0xa75ec; 0x9fba4; 0x9fcd8];
   [0x85474; 0x8796c];
   (* B14 1.4: 1.3.1's [       ;        ;        ] (inflateInit_'s ZALLOC under uncompress2) has no 1.4 entry, as at
      ASan 1.4: inflateInit_ (       ) runs its ZALLOC (       ) with s0 = strm + 80 inside uncompress2_z's fake
      frame, so the chain stops at once and the trace is [       ], already in ALLOC_RAS. *)
   [0x86590; 0x85350];
   [0x86b48; 0x85350]].

Record rt_sig : Type := mkRTS {
  rts : Type;
  ART : rts -> mem -> Prop;
  ARTM : rts -> Model -> Prop;
  rt_live : rts -> list (Z * Z);
  rt_frames : rts -> list (Z * nat);
  rt_allow : rts -> list (Z * Z);
  rt_sp0 : rts -> Z;
  rt_credit : rts -> Z;
  rt_vsh : rts -> list byte
}.

Definition rt_ceil (RT : rt_sig) (Σ : rts RT) : Z := 2 ^ 47 - 8 * Z.of_nat (length (rt_vsh RT Σ)).

Lemma rt_ceil_nil : forall (RT : rt_sig) (Σ : rts RT), rt_vsh RT Σ = [] -> rt_ceil RT Σ = USTACK_TOP.
Proof. intros RT Σ H. unfold rt_ceil. rewrite H. reflexivity. Qed.

(*                        , option (A) of the RT frame (         ): what every RT memory node keeps, the non-VM
   parts and the VmMaps scalars (new = old).  fdfs_only is now the class of model predicates kept across every such
   step: weaker than the old fd-table / fs-image class, so every reader that passed it through is unchanged, and a
   caller that picks PMc := equal to its entry model on these parts gets them back from any contract's post. *)
Definition rt_frame (mo mo' : Model) : Prop :=
  m_fd mo' = m_fd mo /\ m_io mo' = m_io mo /\ m_fsys mo' = m_fsys mo /\ m_proc mo' = m_proc mo
  /\ m_lim mo' = m_lim mo /\ m_time mo' = m_time mo
  /\ vm_reserved (m_vmmaps mo') = vm_reserved (m_vmmaps mo)
  /\ vm_start_brk (m_vmmaps mo') = vm_start_brk (m_vmmaps mo)
  /\ vm_brk (m_vmmaps mo') = vm_brk (m_vmmaps mo)
  /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo)
  /\ vm_mmap_base (m_vmmaps mo') = vm_mmap_base (m_vmmaps mo)
  /\ vm_init_sp (m_vmmaps mo') = vm_init_sp (m_vmmaps mo).

Definition fdfs_only (PMc : Model -> Prop) : Prop :=
  forall mo mo', rt_frame mo mo' -> PMc mo -> PMc mo'.

Definition ASTA (RT : rt_sig) (Σ : rts RT) (PMc : Model -> Prop) (Pm : machine_state -> Prop) : config -> Prop :=
  AST SEGTOP_A (rt_allow RT Σ) Pm (fun mo => ARTM RT Σ mo /\ PMc mo).

Definition CLIENT_STATIC : list (Z * Z) :=
  [(0xc0ea0, 0xc10a0); (0xc57b8, 0xc6b18); (0x5ec7d0, 0x5fc7d0); (0x5fc7d0, 0x5fea78)].

Definition RT_STATIC : list (Z * Z) :=
  [(0xc0f40, 0xc0f60); (0xc0fb0, 0xc0fe0); (0xc1000, 0xc1020); (0xc1040, 0xc1060); (0xc1080, 0xc10a0); (0x5fc7f8, 0x5fc7f8); (0x5fc800, 0x5fc800); (0x5fd0f8, 0x5fd100); (0x5fd148, 0x5fd168); (0x5fd170, 0x5fd180); (0x5fd458, 0x5fd460); (0x5fe540, 0x5fe548)].

Definition in_ranges (l : list (Z * Z)) (a : Z) : Prop := exists lo hi, In (lo, hi) l /\ lo <= a < hi.
Definition client_static (a : Z) : Prop := in_ranges CLIENT_STATIC a /\ ~ in_ranges RT_STATIC a.

Definition in_live (live : list (Z * Z)) (a : Z) : Prop := exists p n, In (p, n) live /\ p <= a < p + n.

Definition in_fframe (frames : list (Z * nat)) (a : Z) : Prop :=
  exists f k, In (f, k) frames /\ f <= a < f + fs_size k - 8.

Definition in_fframe_shadow (frames : list (Z * nat)) (a : Z) : Prop :=
  exists f k, In (f, k) frames /\ shad f <= a < shad (f + fs_size k).

Definition aclient (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) (a : Z) : Prop :=
  (sp <= a < USTACK_TOP) \/ client_static a \/ in_live live a \/ in_fframe frames a \/ in_fframe_shadow frames a.

Definition rt_pres (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) (m m' : mem) : Prop :=
  forall a : word, aclient live frames sp (bv_unsigned a) -> m' a = m a.

Definition rt_pres_ex (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) (d n : Z) (m m' : mem) : Prop :=
  forall a : word, aclient live frames sp (bv_unsigned a) -> ~ (d <= bv_unsigned a < d + n) -> m' a = m a.

Definition rng_class (RT : rt_sig) (Σ : rts RT) (s n : Z) : Prop :=
  (exists p k, In (p, k) (rt_live RT Σ) /\ p <= s /\ s + n <= p + k)
  \/ (exists f k, In (f, k) (rt_frames RT Σ) /\ f <= s /\ s + n <= f + fs_size k - 8)
  \/ (rt_sp0 RT Σ - STACK_WIN + 64 <= s /\ s + n <= USTACK_TOP - 10)
  \/ (0x10000 <= s /\ s + n <= SEGTOP_A).

Definition call_ok (RT : rt_sig) (Σ : rts RT) (m : mem) (sp : word) (lo : Z) : Prop :=
  stk asegs m lo (bv_unsigned sp) /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= bv_unsigned sp
  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0.

Definition unwind_ok (ra s0 sp : word) : Prop :=
  In (bv_unsigned ra) ALLOC_RAS
  /\ (bv_unsigned s0 < bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0).

Definition unwind_ch (m : mem) (ra s0 sp : word) : Prop :=
  exists ras, In (bv_unsigned ra :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras.

Lemma unwind_ok_ch : forall (m : mem) ra s0 sp, unwind_ok ra s0 sp -> unwind_ch m ra s0 sp.
Proof.
  intros m ra s0 sp (H1 & H2). exists []. split.
  - unfold SITE_TRACES. apply in_or_app. left. apply in_map_iff. exists (bv_unsigned ra). split; [reflexivity | exact H1].
  - cbn [uw_chain]. unfold fp_stop. destruct H2 as [H2|[H2|H2]]; [left; lia | right; left; exact H2 | right; right; exact H2].
Qed.

(* B14 1.4: the ASan 1.4 block below, copied, with the combined image's traces. *)
(* ASan 1.4 (            ,           , DEV, not built;                 , option (a)): the WILD site form.
   On the fuzzer's real arm (__asan_stack_malloc(1408) answered 0: ZL2W/UA_rt_arm_s1r) dstLen sits in a frame on the
   real stack, and the record the unwinder reads at &dstLen (frame + 432 / + 440, compLen's right redzone, never
   written) is stale.  So inflate's window malloc under uncompress2_z has the finite traces of SITE_TRACES (fake arm)
   or a known prefix and then stale words (real arm).
   unwind_ch is UNCHANGED, so no text that builds it moves (its likely builders: the 59 texts of W5A, ZL2W, W5AD,
   W5AR and W5D that name SITE_TRACES at ASan, a raw-text census,                                    ; their proofs are
   KReplay payloads).  The wild form is a second premise, [unwind_wild], taken only by [malloc_contract_w] below;
   the RT side proves malloc_contract_w, and malloc_contract follows from it ([malloc_contract_of_w]). *)
Definition WILD_SITES : list (list Z) :=
  [[0xa75ec; 0x9fb60; 0x9fcd8];
   [0xa75ec; 0x9fba4; 0x9fcd8]].

(* the page boundary the unwinder takes as its stack top (RT_state's layout: l_sp0 - 0xa0 <= l_top <
   l_sp0 - 0xa0 + 4096, l_top mod 4096 = 0, so l_top is this value of l_sp0) *)
Definition stack_top_of (sp0 : Z) : Z := (sp0 - 0xa0 + 4095) / 4096 * 4096.

Definition unwind_wild (m : mem) (rtop : Z) (ra s0 sp : word) : Prop :=
  exists ras, In (bv_unsigned ra :: ras) WILD_SITES /\ uw_open USTACK_TOP rtop m (bv_unsigned sp) (bv_unsigned s0) ras.

Definition unwind_chw (m : mem) (rtop : Z) (ra s0 sp : word) : Prop :=
  unwind_ch m ra s0 sp \/ unwind_wild m rtop ra s0 sp.

Lemma unwind_ch_w : forall (m : mem) rtop ra s0 sp, unwind_ch m ra s0 sp -> unwind_chw m rtop ra s0 sp.
Proof. intros m rtop ra s0 sp H. left. exact H. Qed.

(* ASan 1.4 (            , DEV; g-residue         it fits the inflate keystone;           s4): inflate's window
   allocation chain as ONE named premise, stated at inflate's entry.  [zra] is the allocation's trace head
   (Zlib_iface's ZA_UPDW_RA), [ra] inflate's return, (sp, s0) its entry sp and the caller's frame pointer.  The finite
   form is the 1.3.1 premise as the texts spell it out; the wild form is uncompress2's stream on the fuzzer's real arm.
   The 1.4 inflate texts carry updw_chw whole; the provider builds it (updw_chw_fin, or the wild disjunct) and the
   malloc call turns it into malloc_contract_w's premise (updw_chw_unwind).  The transport across inflate's own writes
   is R_unwind_wild.uw_open_transport (wild) and the texts' existing uw_chain transport (finite). *)
Definition updw_chw (m : mem) (rtop zra : Z) (ra s0 sp : word) : Prop :=
  (exists ras, In (zra :: bv_unsigned ra :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras)
  \/ (exists ras, In (zra :: bv_unsigned ra :: ras) WILD_SITES /\ uw_open USTACK_TOP rtop m (bv_unsigned sp) (bv_unsigned s0) ras).

Lemma updw_chw_fin : forall (m : mem) rtop zra ra s0 sp ras,
  In (zra :: bv_unsigned ra :: ras) SITE_TRACES -> uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras ->
  updw_chw m rtop zra ra s0 sp.
Proof. intros m rtop zra ra s0 sp ras H1 H2. left. exists ras. split; assumption. Qed.

(* at the malloc call: inflate's frame pointer is its entry sp, its record there holds (s0, ra), and malloc runs
   below it (zcalloc tail-calls malloc, so malloc's ra is zra and its s0 is inflate's frame pointer) *)
Lemma updw_chw_unwind : forall (m : mem) rtop zra (ra s0 sp sp' : word),
  updw_chw m rtop zra ra s0 sp -> 0 <= zra < 2 ^ 64 ->
  bv_unsigned sp' + 16 <= bv_unsigned sp -> bv_unsigned sp mod 8 = 0 -> bv_unsigned sp <= USTACK_TOP ->
  rw_cells asegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
  unwind_chw m rtop (Z_to_bv 64 zra) sp sp'.
Proof.
  intros m rtop zra ra s0 sp sp' UW Hz H1 H2 H3 C.
  assert (C' : rw_cells asegs m (bv_unsigned sp + -16)
                 [C8 (Z_to_bv 64 (bv_unsigned s0)); C8 (Z_to_bv 64 (bv_unsigned ra))]).
  { rewrite !Z_to_bv_bv_unsigned. exact C. }
  pose proof (bv_unsigned_in_range 64 s0) as Rs. unfold bv_modulus in Rs.
  destruct UW as [(ras & IN & CH) | (ras & IN & UO)].
  - left. exists (bv_unsigned ra :: ras). rewrite unsigned_lit by exact Hz. split; [exact IN|].
    cbn [uw_chain]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    exists (bv_unsigned s0). split; [exact Rs|]. split; [exact C' | exact CH].
  - right. exists (bv_unsigned ra :: ras). rewrite unsigned_lit by exact Hz. split; [exact IN|].
    cbn [uw_open]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    exists (bv_unsigned s0). split; [exact Rs|]. split; [exact C' | exact UO].
Qed.

Definition entry_st (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (pc : Z) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom asegs).

Definition ret_st (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (fc : bv 32) (m' : mem)
    (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) fc None m' (seg_rom asegs).

Definition rt_after (RT : rt_sig) (Σ' : rts RT) (sp lo : Z) (m m' : mem) : Prop :=
  ART RT Σ' m' /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo sp.

Definition rt_after_f (RT : rt_sig) (Σ' : rts RT) (sp lo : Z) (m m' : mem) : Prop :=
  ART RT Σ' m' /\ mem_inv asegs m' /\ stk asegs m' lo sp.

Definition icpt_post (RT : rt_sig) (Σ : rts RT) (PMc : Model -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (fc : bv 32) (lo d n : Z) (m : mem) (Q : mem -> Prop) : config -> Prop :=
  ASTA RT Σ PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
                    /\ rt_after RT Σ (bv_unsigned sp) lo m m'
                    /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) d n m m' /\ Q m').

Section Contracts.
Variable RT : rt_sig.

Definition malloc_post (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (n lo : Z) (m : mem) : config -> Prop :=
  fun c => exists (Σ' : rts RT) (p : Z),
    ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' p n /\ acc asegs m' p n) c
    /\ rt_live RT Σ' = (p, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP.

Definition malloc_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  1 <= n <= 0x8000000 -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fd150 ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_malloc m)))
            (malloc_post Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).

Definition malloc_contract_ok : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  1 <= n <= 0x8000000 -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fd150 ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_malloc m)))
            (malloc_post Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).

Lemma malloc_contract_ok_of : malloc_contract -> malloc_contract_ok.
Proof.
  intros H Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  exact (H Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
           H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 (unwind_ok_ch m ra s0 sp H11)).
Qed.

(* B14 1.4: the ASan 1.4 wide malloc contract, copied, with the combined image's tp. *)
(* ASan 1.4 (            , DEV): malloc with the WIDE unwind premise [unwind_chw] (the finite chain, or the wild
   form readable up to the unwinder's stack top).  Same post as malloc_contract.  The RT side proves this one; the
   finite contract follows. *)
Definition malloc_contract_w : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  1 <= n <= 0x8000000 -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fd150 ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_chw m (stack_top_of (rt_sp0 RT Σ)) ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_malloc m)))
            (malloc_post Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).

Lemma malloc_contract_of_w : malloc_contract_w -> malloc_contract.
Proof.
  intros H Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  exact (H Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
           H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 (unwind_ch_w m _ ra s0 sp H11)).
Qed.

Definition live_remove (p : Z) (live : list (Z * Z)) : list (Z * Z) := filter (fun e => negb (fst e =? p)) live.

Definition free_post (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (p lo : Z) (m : mem) : config -> Prop :=
  fun c => exists (Σ' : rts RT) (v : word),
    ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ') (rt_frames RT Σ) (bv_unsigned sp) m m') c
    /\ rt_live RT Σ' = live_remove p (rt_live RT Σ) /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ rt_credit RT Σ' = rt_credit RT Σ.

Definition free_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (p n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  In (p, n) (rt_live RT Σ) -> a0 = Z_to_bv 64 p -> tp = Z_to_bv 64 0x5fd150 ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_free m)))
            (free_post Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m).

Definition free_contract_ok : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (p n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  In (p, n) (rt_live RT Σ) -> a0 = Z_to_bv 64 p -> tp = Z_to_bv 64 0x5fd150 ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_free m)))
            (free_post Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m).

Lemma free_contract_ok_of : free_contract -> free_contract_ok.
Proof.
  intros H Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
    H1 H2 H3 H4 H5 H6 H7 H8 H9.
  exact (H Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
           H1 H2 H3 H4 H5 H6 H7 H8 (unwind_ok_ch m ra s0 sp H9)).
Qed.

Definition free_null_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 0 -> tp = Z_to_bv 64 0x5fd150 ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_free m)))
            (fun c => exists v, icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc lo 0 0 m (fun _ => True) c).

Definition free_null_contract_ok : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 0 -> tp = Z_to_bv 64 0x5fd150 ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_free m)))
            (fun c => exists v, icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc lo 0 0 m (fun _ => True) c).

Lemma free_null_contract_ok_of : free_null_contract -> free_null_contract_ok.
Proof.
  intros H Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    H1 H2 H3 H4 H5 H6 H7 H8.
  exact (H Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
           H1 H2 H3 H4 H5 H6 H7 (unwind_ok_ch m ra s0 sp H8)).
Qed.

Definition calloc_post (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (n lo : Z) (m : mem) : config -> Prop :=
  fun c => exists (Σ' : rts RT) (p : Z),
    ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' p n /\ acc asegs m' p n /\ bytes_at asegs m' p (repeat (Z_to_bv 8 0) (Z.to_nat n))) c
    /\ rt_live RT Σ' = (p, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP.

Definition calloc_contract : Prop :=
  let _ := RT in True.

Definition checked_src (Σ : rts RT) (m : mem) (sp : word) (lo s n : Z) : Prop :=
  (0 < n -> acc asegs m s n /\ rng_class RT Σ s n) /\ (s + n <= lo \/ bv_unsigned sp <= s).

Definition checked_dst (Σ : rts RT) (m : mem) (sp : word) (d n : Z) : Prop :=
  (0 < n -> acc asegs m d n /\ rng_class RT Σ d n)
  /\ (forall i, 0 <= i < n -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (d + i)) /\ wr_at asegs m d n.

Definition memcpy_icontract (entry : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d s : Z) (bs : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 s -> a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  0 <= d <= 2^47 -> 0 <= s <= 2^47 -> Z.of_nat (length bs) < 2^40 -> bytes_at asegs m s bs ->
  checked_src Σ m sp lo s (Z.of_nat (length bs)) -> checked_dst Σ m sp d (Z.of_nat (length bs)) ->
  (d + Z.of_nat (length bs) <= s \/ s + Z.of_nat (length bs) <= d) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc entry m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 d) fc lo d (Z.of_nat (length bs)) m
               (fun m' => bytes_at asegs m' d bs)).

Definition memset_icontract (entry : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d n : Z) (c : byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 (bv_unsigned c) -> a2 = Z_to_bv 64 n ->
  0 <= d <= 2^47 -> 0 <= n < 2^40 -> checked_dst Σ m sp d n ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc entry m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 d) fc lo d n m
               (fun m' => bytes_at asegs m' d (repeat c (Z.to_nat n)))).

Definition memchr_icontract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (s cz n : Z) (buf : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 s -> a1 = Z_to_bv 64 cz -> a2 = Z_to_bv 64 n ->
  0 < s <= 2^47 -> 0 <= cz < 256 -> 0 <= n < 2^40 -> bytes_at asegs m s buf -> memchr_ok s cz n buf ->
  (s + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= s)   ->
  checked_src Σ m sp lo s (memchr_chk cz n buf) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_memchr m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (memchr_res s cz n buf)) fc lo 0 0 m
               (fun _ => True)).

Definition strlen_icontract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (s : Z) (str slack : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 s ->
  bytes_at asegs m s (str ++ Z_to_bv 8 0 :: slack) -> ~ In (Z_to_bv 8 0) str -> Z.of_nat (length str) < 2^40 ->
  (- (s + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack) ->
  0 < s <= 2^47 -> (s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo \/ bv_unsigned sp <= s) ->
  checked_src Σ m sp lo s (Z.of_nat (length str) + 1) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_strlen m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (Z.of_nat (length str))) fc lo 0 0 m
               (fun _ => True)).

Definition strnlen_icontract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (s n : Z) (buf : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 s -> a1 = Z_to_bv 64 n ->
  0 < s <= 2^47 -> 0 <= n < 2^40 -> bytes_at asegs m s buf -> strnlen_ok s n buf ->
  (s + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= s)   ->
  checked_src Σ m sp lo s (strnlen_chk n buf) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_strnlen m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (strnlen_res n buf)) fc lo 0 0 m
               (fun _ => True)).

Definition stack_malloc_contract (k : nat) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> (k = 0 \/ k = 2 \/ k = 1)%nat -> tp = Z_to_bv 64 0x5fd150 ->
  (length (rt_frames RT Σ) < FRAMES_MAX)%nat -> 1 <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc (e_stack_malloc k) m)))
    (fun c => exists (Σ' : rts RT) (f : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 f) fc m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' f (fs_size k - 8) /\ wr_at asegs m' (shad f) (fs_size k / 8)) c
       /\ rt_frames RT Σ' = (f, k) :: rt_frames RT Σ /\ rt_live RT Σ' = rt_live RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ' = rt_credit RT Σ - 1 /\ 0 < f /\ f mod 64 = 0 /\ f + fs_size k < USTACK_TOP).

Definition set_shadow_contract (v : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d n : Z) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> In v set_shadow_vals -> a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 n ->
  0 <= n < 2^20 -> (forall i, 0 <= i < n -> in_fframe_shadow (rt_frames RT Σ) (d + i)) -> wr_at asegs m d n ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc (e_set_shadow v) m)))
    (fun c => exists v0, icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 fc lo d n m
               (fun m' => bytes_at asegs m' d (repeat (Z_to_bv 8 v) (Z.to_nat n))) c).

Definition client_consts (m : mem) : Prop :=
  ro_cells asegs m g_GOT_shadow_offset_cell [C8 (Z_to_bv 64 g_shadow_memory_dynamic_address)]
  /\ ro_cells asegs m g_shadow_memory_dynamic_address [C8 (Z_to_bv 64 SHB)]
  /\ ro_cells asegs m g_GOT_detect_uar [C8 (Z_to_bv 64 g_detect_stack_use_after_return)]
  /\ ro_cells asegs m g_detect_stack_use_after_return [C4 (Z_to_bv 64 1)].

(* B14 1.4: every object found by its bytes in the 1.4 combined ELF (                      ): the inflate tables are
   reordered at 1.4 (lbase / lext / dbase / dext before lenfix / distfix), the two version strings are "1.4" (4
   bytes), lext's 1.4 tail differs (16, 71, 77); the rest moved -0x40. *)
Definition ACC_LITS : list (Z * Z) :=
  [(0x21340, 13); (0x213a0, 26); (0x21440, 36); (0x21440, 35); (0x21400, 53); (0x21180, 4); (0x21240, 16); (0x21260, 11); (0x21280, 1); (0x212a0, 11); (0x212c0, 13); (0x212e0, 11); (0x21300, 20); (0x21340, 13); (0x21360, 21); (0x21400, 1024); (0x21900, 4096); (0x22d60, 512); (0x22fe0, 256); (0x23120, 1152); (0x236c0, 120); (0x23760, 116); (0x23800, 120); (0x238a0, 76); (0x23920, 19); (0x23960, 116); (0x23a00, 120); (0x23b00, 4); (0x23c00, 38); (0x23c60, 23); (0x23ca0, 27); (0x23ce0, 20); (0x23d20, 25); (0x23d60, 20); (0x23da0, 19); (0x23de0, 29); (0x23e20, 36); (0x23e80, 25); (0x23ec0, 26); (0x23f00, 37); (0x23f60, 28); (0x23fa0, 22); (0x23fe0, 28); (0x24020, 22); (0x24060, 30); (0x240a0, 21); (0x240e0, 23); (0x24300, 2048); (0x24d00, 128); (0x24180, 62); (0x241e0, 62); (0x24240, 64); (0x242a0, 64); (0x24e00, 30); (0x24e40, 22); (0x24e80, 28);

   (0x21020, 20); (0x20fe0, 20); (0x21080, 20); (0x252d8, 6);

   (0x212a0, 7); (0x212c0, 3); (0x212e0, 3); (0x21340, 13); (0x213a0, 39); (0x21440, 39); (0x23da0, 19); (0x23de0, 29); (0x23e20, 36); (0x23e80, 23); (0x23f60, 28);

   (*             (          ,               LLIT): the file walk's two bcmp literals in .rodata of the v6 image,
      "sys" (3 bytes, ZL2W/UB_rt_entry_file.lffb_sys) and "proc" (4 bytes, lffb_proc); each starts a granule;
      witnessed by the start-up's computed shadow check (hs_static_ok over CS_ACC) *)
   ((symaddr (RtSymsB.sec_rodata + 0x10e00)), 3); ((symaddr (RtSymsB.sec_rodata + 0x10de0)), 4)].

Record art_facts : Prop := mkAF {
  af_client_consts : forall Σ m, ART RT Σ m -> client_consts m;

  af_frame : forall Σ (m m' : mem) (sp : Z), ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= sp ->
    (forall a : word, ~ aclient (rt_live RT Σ) (rt_frames RT Σ) sp (bv_unsigned a) -> m' a = m a) ->
    wmono asegs m m' -> ART RT Σ m';

  af_with_fds : forall Σ mo fds, ARTM RT Σ mo -> ARTM RT Σ (with_fds fds mo);
  af_mat_stable : forall Σ, mat_stable (ARTM RT Σ);

  af_acc_live : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> wr_at asegs m p n /\ acc asegs m p n;

  af_live_slack : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
    exists slack, bytes_at asegs m (p + n) slack /\ (- (p + n)) mod 8 <= Z.of_nat (length slack)
      /\ p + n + Z.of_nat (length slack) <= rt_sp0 RT Σ - STACK_WIN;

  af_acc_stack : forall Σ m a n, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= a -> a + n <= rt_ceil RT Σ -> acc asegs m a n;

  af_acc_static : forall Σ m a n, ART RT Σ m -> 0 <= a ->
    (forall i, 0 <= i < n -> client_static (a + i) /\ ~ (0xc5af0 <= a + i < 0xc6ab0)) -> acc asegs m a n;

  af_live_range : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
    0 < p /\ p + n <= rt_sp0 RT Σ - STACK_WIN /\ (p + n <= 0x10000 \/ SEGTOP_A <= p);
  af_live_disj : forall Σ m p1 n1 p2 n2 l1 l2, ART RT Σ m -> rt_live RT Σ = l1 ++ (p1, n1) :: l2 -> In (p2, n2) (l1 ++ l2) ->
    p1 + n1 <= p2 \/ p2 + n2 <= p1;
  af_frames_range : forall Σ m f k, ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
    0 < f /\ f + fs_size k <= rt_sp0 RT Σ - STACK_WIN /\ (f + fs_size k <= 0x10000 \/ SEGTOP_A <= f)
    /\ forall p n, In (p, n) (rt_live RT Σ) -> f + fs_size k <= p \/ p + n <= f;
  af_sp0_range : forall Σ m, ART RT Σ m -> SEGTOP_A + STACK_WIN <= rt_sp0 RT Σ <= USTACK_TOP;

  af_sp0_win : forall Σ m, ART RT Σ m -> 0x7fff80000000 <= rt_sp0 RT Σ;

  af_frame_release : forall Σ (m : mem) f k fr, ART RT Σ m -> rt_frames RT Σ = (f, k) :: fr ->
    exists (Σ' : rts RT) (fl : Z), rw_cells asegs m fl [C1 (Z_to_bv 8 1)]
      /\ ~ aclient (rt_live RT Σ) (rt_frames RT Σ) USTACK_TOP fl

      /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ - STACK_WIN

      /\ ro_cells asegs m (f + fs_size k - 8) [C8 (Z_to_bv 64 fl)]
      /\ forall m', munch [(fl, fl + 1)] m m' -> wmono asegs m m' -> rw_cells asegs m' fl [C1 (Z_to_bv 8 0)] ->
           ART RT Σ' m' /\ rt_frames RT Σ' = fr /\ rt_live RT Σ' = rt_live RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
           /\ rt_credit RT Σ' = rt_credit RT Σ /\ rt_allow RT Σ' = rt_allow RT Σ /\ (forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo);

  af_frames_align : forall Σ m f k, ART RT Σ m -> In (f, k) (rt_frames RT Σ) -> f mod 64 = 0 /\ SEGTOP_A <= f;
  af_frames_disj : forall Σ m f1 k1 f2 k2 l1 l2, ART RT Σ m -> rt_frames RT Σ = l1 ++ (f1, k1) :: l2 -> In (f2, k2) (l1 ++ l2) ->
    f1 + fs_size k1 <= f2 \/ f2 + fs_size k2 <= f1;
  af_fshadow_apart : forall Σ m f k, ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
    (forall p n, In (p, n) (rt_live RT Σ) -> p + n <= shad f \/ shad (f + fs_size k) <= p)
    /\ (forall f' k', In (f', k') (rt_frames RT Σ) -> f' + fs_size k' <= shad f \/ shad (f + fs_size k) <= f');

  af_got_lib : forall Σ m, ART RT Σ m ->
  (* B14 1.4: the 1.3.1 zlib GOT block at         (the fixed tables, a static, zcalloc, zcfree) is gone, as at ASan
     1.4: inflate_fixed and zcalloc / zcfree are reached pc-relative.  The slot left is the static's, now at        
     (read by deflateInit2_ / deflate at        ,        ,        ,        ,        ), and the stack guard's
     address slot moved         ->         (its value          ->         , .bss +0x800).  Read off
     `objdump -s -j .got` of the 1.4 combined ELF. *)
    ro_cells asegs m 0xc1ea8 [C8 (Z_to_bv 64 0xc0f60)] /\ ro_cells asegs m 0xc1ec0 [C8 (Z_to_bv 64 0x5fd1d8)];

  af_acc_lits : forall Σ m, ART RT Σ m -> Forall (fun r => acc asegs m (fst r) (snd r)) ACC_LITS;

  af_frames_hi : forall Σ m f k, ART RT Σ m -> In (f, k) (rt_frames RT Σ) -> f + fs_size k <= 0x7fff7000 \/ 0x10007fff8000 <= f;

  af_frames_wr : forall Σ m f k, ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
    wr_at asegs m f (fs_size k - 8) /\ wr_at asegs m (shad f) (fs_size k / 8);

  af_vsh_bytes : forall Σ m, ART RT Σ m -> bytes_at asegs m (shad (rt_ceil RT Σ)) (rt_vsh RT Σ)
}.

Record rt_contracts : Prop := mkRTC {
  rc_malloc : malloc_contract;
  rc_free : free_contract;
  rc_free_null : free_null_contract;
  rc_calloc : calloc_contract;
  rc_memcpy : memcpy_icontract e_memcpy;
  rc_asan_memcpy : memcpy_icontract e_asan_memcpy;
  rc_memset : memset_icontract e_memset;
  rc_asan_memset : memset_icontract e_asan_memset;
  rc_memchr : memchr_icontract;
  rc_strlen : strlen_icontract;
  rc_strnlen : strnlen_icontract;
  rc_stack_malloc_0 : stack_malloc_contract 0;
  rc_stack_malloc_2 : stack_malloc_contract 2;
  rc_stack_malloc_1 : stack_malloc_contract 1;
  rc_set_shadow : forall v, In v set_shadow_vals -> set_shadow_contract v;
  rc_facts : art_facts
}.

End Contracts.

Definition PMfd (F0 : list (word * FdEntry)) (fs0 : Fs) : Model -> Prop := fun mo => m_fds mo = F0 /\ m_fs mo = fs0.

Lemma PMfd_fdfs_only : forall F0 fs0, fdfs_only (PMfd F0 fs0).
Proof.
  intros F0 fs0 mo mo' (Efd & _ & Efs & _) [H1 H2]. unfold PMfd, m_fds, m_fs in *.
  rewrite Efd, Efs. split; assumption.
Qed.

Definition rt_pres_fp (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) (W : list (Z * Z)) (m m' : mem) : Prop :=
  forall a : word, aclient live frames sp (bv_unsigned a) -> outside W (bv_unsigned a) -> m' a = m a.

Definition errno_cell (tp : word) : Z := bv_unsigned tp - 164.

Definition FMT_usage : Z := 0x15864.
Definition FMT_cannot_open : Z := 0x1d7ed.
Definition FMT_read_error : Z := 0x1d802.
Definition FMT_too_big : Z := 0x1971f.
Definition FMT_emit : Z := 0x147c8.

Definition STDERR_FILE : Z := 0xc57f8.

Inductive fp_case : Type :=
| FPusage (argv0 : Z) (s : list byte)
| FPcannot_open (path : Z) (s : list byte)
| FPread_error (path : Z) (s : list byte)
| FPtoo_big.

Definition fp_fmt (c : fp_case) : Z :=
  match c with FPusage _ _ => FMT_usage | FPcannot_open _ _ => FMT_cannot_open
             | FPread_error _ _ => FMT_read_error | FPtoo_big => FMT_too_big end.
Definition fp_arg (c : fp_case) : Z :=
  match c with FPusage a _ | FPcannot_open a _ | FPread_error a _ => a | FPtoo_big => 67108864 end.

Definition fp_str (c : fp_case) : option (Z * list byte) :=
  match c with FPusage a s | FPcannot_open a s | FPread_error a s => Some (a, s) | FPtoo_big => None end.

Definition fp_msg (c : fp_case) : list Z :=
  match c with
  | FPusage _ s => msg_usage (map bv_unsigned s)
  | FPcannot_open _ s => msg_cannot_open (map bv_unsigned s)
  | FPread_error _ s => msg_read_error (map bv_unsigned s)
  | FPtoo_big => msg_too_big
  end.

Definition so_lines (k : nat) : stdout_st := mkStdout true (zeros_out k) false false.

Definition io_ssp (m : mem) : Prop :=
  exists g : word, ro_cells asegs m 0xc1ec0 [C8 (Z_to_bv 64 0x5fd1d8)] /\ ro_cells asegs m 0x5fd1d8 [C8 g].

Section IO.
Variable RT : rt_sig.

Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.

Variable IO_FP : list (Z * Z).

Definition read_icontract_file : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (fd buf count : Z) p off data (lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 buf -> a2 = Z_to_bv 64 count ->
  buf = g_read_stage   ->
  3 <= fd < 2^32 -> 0 < count <= 65536 -> 0 < buf -> buf + count <= SEGTOP_A -> checked_dst RT Σ m sp buf count ->
  fd_lookup F0 (Z_to_bv 64 fd) = Some (FdFile p off) -> Fs.fs_ino_data fs0 p = data ->
  (* R1 (       's vendored lps): off the -EINVAL position *)
  rw_pos_einvalb off count = false ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  let bs := file_read data off (Z_to_bv 64 count) in
  cps asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                    s10 s11 t3 t4 t5 t6 F fc e_read m)))
    (ASTA RT Σ (PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) fs0)
       (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (len_word bs) fc m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m'
          /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(buf, buf + Z.of_nat (length bs))] m m'
          /\ bytes_at asegs m' buf bs)).

Definition read_icontract_dir : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (fd buf count : Z) (lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 buf -> a2 = Z_to_bv 64 count ->
  buf = g_read_stage   ->
  3 <= fd < 2^32 -> 0 < count <= 65536 -> 0 < buf -> buf + count <= SEGTOP_A -> checked_dst RT Σ m sp buf count ->
  (exists q, fd_lookup F0 (Z_to_bv 64 fd) = Some (FdDir q)) ->
  (forall i, 0 <= i < 4 -> client_static (errno_cell tp + i)) ->
  tp = Z_to_bv 64 0x5fd150 -> (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                    s10 s11 t3 t4 t5 t6 F fc e_read m)))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (-1)) fc m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m'
          /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(errno_cell tp, errno_cell tp + 4)] m m')).

Definition fprintf_stderr_icontract : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (c : fp_case) (errp : Z) (lo : Z),
  a0 = Z_to_bv 64 errp -> a1 = Z_to_bv 64 (fp_fmt c) -> a2 = Z_to_bv 64 (fp_arg c) ->
  errp = STDERR_FILE ->
  (forall a s, fp_str c = Some (a, s) -> bytes_at asegs m a (s ++ [Z_to_bv 8 0]) /\ ~ In (Z_to_bv 8 0) s
       /\ Z.of_nat (length s) < 131072 /\ checked_src RT Σ m sp lo a (Z.of_nat (length s) + 1)

       /\ bv_unsigned sp <= a
       /\ exists slack, bytes_at asegs m (a + Z.of_nat (length s) + 1) slack
            /\ (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack)
            /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= USTACK_TOP - 8) ->
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  ERR_rep m -> io_ssp m ->
  ART RT Σ m -> bv_unsigned sp <= rt_ceil RT Σ -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cpsE asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_fprintf m)))
    (evw 2 (fp_msg c))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists v m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m' /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
          /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m'))).

Definition fwrite_stderr_icontract : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (sa : Z) (s : list byte) (errp : Z) (lo : Z),
  a0 = Z_to_bv 64 sa -> a1 = Z_to_bv 64 (Z.of_nat (length s)) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 errp ->
  errp = STDERR_FILE -> 0 < Z.of_nat (length s) <= 64 ->
  (sa = (symaddr (RtSymsB.sec_rodata + 0xf6b2)) \/ sa = 0x15875)   ->
  bytes_at asegs m sa s -> checked_src RT Σ m sp lo sa (Z.of_nat (length s)) ->
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  ERR_rep m -> io_ssp m ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cpsE asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_fwrite m)))
    (evw 2 (map bv_unsigned s))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists v m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m' /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
          /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m'))).

Definition emit0_out (so : stdout_st) : list Z := if so_first so then [48; 10] else [].
Definition emit0_next (so : stdout_st) : stdout_st :=
  if so_first so then so_lines 0 else mkStdout true (so_buf so ++ [48; 10]) false false.

Definition vprintf_emit0_icontract : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (so : stdout_st) (ap : Z) (lo : Z),
  a0 = Z_to_bv 64 FMT_emit -> a1 = Z_to_bv 64 ap ->
  rw_cells asegs m ap [C8 (Z_to_bv 64 0)]   ->
  ap = bv_unsigned sp + 24   ->
  (so = stdout_init \/ exists k, (k < 500)%nat /\ so = so_lines k) ->
  fd_lookup F0 (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  OUT_rep so m -> io_ssp m ->
  ART RT Σ m -> bv_unsigned sp <= rt_ceil RT Σ -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cpsE asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_vprintf m)))
    (evw 1 (emit0_out so))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists v m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m' /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
          /\ OUT_rep (emit0_next so) m' /\ (ERR_rep m -> ERR_rep m'))).

Record io_contracts : Prop := mkIOC {
  ioc_read_file : read_icontract_file;
  ioc_read_dir : read_icontract_dir;
  ioc_fprintf : fprintf_stderr_icontract;
  ioc_fwrite : fwrite_stderr_icontract;
  ioc_vprintf : vprintf_emit0_icontract
}.

End IO.
