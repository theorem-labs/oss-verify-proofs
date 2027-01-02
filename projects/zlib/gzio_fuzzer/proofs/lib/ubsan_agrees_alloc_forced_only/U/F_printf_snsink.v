(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/F_printf_snsink.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 6 of its 26 lines of code are new or changed and 3 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SFModel Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Printf_lib F_memset F_memcpy F_fwritex Printf_mlib F_printf_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_snsink_r2 () := "I47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions7Z_to_bvC46Stdlib5Lists4List:length_mapC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1U:Printf_lib2zbC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes3nat00I47Corelib4Init9Datatypes4prod00I47Corelib5Lists7ListDef6Forall00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic3and01C47Corelib5Lists7ListDef:Forall_indC47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstI47Corelib4Init5Logic2or00K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums1Z01K47Corelib4Init5Logic4True01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01".

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Lemma zb_length : forall l, length (zb l) = length l.
Proof.
ltac2:(KReplay.run1 (kr_t_F_printf_snsink_r2 ()) [] "h01lh11zp;1p;2p;4p;3g0000j18Tg000Pj10Tg0015j13Tg001Sj12Tg0026j27Tg002\j46Tg003;j14Tg004Rj21Tg0052j35Tg005LR0#8P0g005j#0#0#0#3R1#2R2f0R3,71X10P3C6g006O%43,12110335eW0o"). Qed.

Lemma Forall_disjoint_from : forall (W : list (Z * Z)) A N a n,
  Forall (fun iv => snd iv <= A \/ A + N <= fst iv) W -> A <= a -> a + n <= A + N -> 0 <= n -> disjoint_from W a n.
Proof.
ltac2:(KReplay.run1 (kr_t_F_printf_snsink_r2 ()) [] "p'0h02ivh11Wh24__x1h34__x2h44__x3h54__x4h64__x5h74__x6h81Ah91Hh:2Hah;3Hivh<2Hnh=3Hn0h>2IHh?1Nh@2W'hA2_HhB7__arithhC4__ffhD8__varmaphE5__withF1ahG2hihH1lhI2lohJ1nhK1xi001pi011zp;2p;1p;3p;4p;7p;8g006nR0j2]Tg0000j1ITg007Nj3?Tg007oj22Tg008Kj28Tg008hj33Tg00:Gj1ETg00:gj39Tg00;Gj4GTg00;gj1;Tg00<Fj27Tg00<oj3:Tg00=Xj2HTg00>Dj2ATg00>bj4@Tg00?@j1VTg00?^j1UTg00@<j1TTg00@gj25Tg000Pj1>Tg00AJj3FTg00Amj1DTg00BRj1NTg00C4j2MTg00CVj2LTg00D0j2OTg0052j3KTg00D\j3PTg00E;j4QTg00Emj4JTg00FHj7RTg00Fkj3STg00GHj3\Tg00Gej2[Tg00H?j4ZTg00Hjj7WTg00INj7XTg00J2j8YTg005LR1f0R27S1p=<A\112p=Bf2R3f1R4'8/22p=11234/[2p=0P1P4g00JVP2CZp=6P4g00K=R5g00K\R6P6g00L<R7P2g00L\FWp=4P3P5P6P6P7P4P2FXp=Cf3R8P5P6P6P7P3P4P2GYp==1]11R5#IR9%<2R:f4R;%B2R<91;830X05=?5;12;3f5R=/8;9183g00M<R>/28P5f8R?f7R@=1?<50:X05f6RA=32=X19g00MZ%E5?3=;eP0P1P1%<4f:R0f9RB%B451030f<RCf;RD=1C<50:X05=?54A330BA95;8?3D0[[[^H9P2P1P1P3P4CGR0#<f=RB%B091BC30f?R0f>RE=10<50:X05=?54A33BC18EB12;E70=A38EBg00N6R:g00NbR<#;RF#;RG#;RH#;,71171GRG171F5:15:1g00OARF'H171H171<9:1G5:1/HF%E:59:39%I:P1P11A1;P31A1AC@P4P11A1=P8%V1C@C@%U1%T1R:g005jRF,51RG%>FR<,515F1RH%D<,51RI%DFRF#>,515F1RJ'6,4:%N6R6P:16IG,4:P6P:%><,51R</6I,4:151FRF,6J,4:5C:P616HF,4:16<G,4:5C:C=C=C=1M:7P2P3g00OmR:g00PMR7'L1O23=K:7dAP1>4CQbCbDbEX21X31X41X51X61X7118;=912412=4A1A@;90=A188;12A870=[[[^21^31^41^51^61^71P2f@fAP=PAPEP0PDPCP8O9bBP2CJP1P1P=P;CG=958?3EBeW>WAW;X@9XG1XI1P4P2O2n2001100000121101101XK5P?P8FRW=W<W:W9XJ1XF1X?1X81W1o"). Qed.

Section SnProofs.
  Variables (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (frest : list cell) (B TOP : Z).
  Let SINK := SINK_sn Fp fl0 j1 j2 lbfw frest B TOP.

End SnProofs.
