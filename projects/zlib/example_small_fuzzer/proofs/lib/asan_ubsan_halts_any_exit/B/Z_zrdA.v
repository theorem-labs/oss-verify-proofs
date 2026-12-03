(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateSafe ZApiInst ZTaint BoundPat.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_kit Zlib_iface Z_dimgA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_zrdA () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z8ZApiInst4dz_zC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZTaint4DRELI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z8BoundPat3PAT00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z;DeflateSafe9zstrm_okPI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep7dchunksI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep4dl_SI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep5DREPqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_dimgA3haIC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsK47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep4dlay00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z8ZApiInst7dstream00I47Corelib7Numbers7BinNums1Z00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Z_zrdA5zr_dAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep3dzqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep3DSTC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep6st_layI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep8dlay_okA00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep<dlayA_rangesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5dl_AsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5dl_AbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep6di_topC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep:in_dblocksC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep:in_dchunksK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep?ag_blocks_of_pwC56Stdlib6ZArith6BinInt1Z3addC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A8ZG_dview>agree_iv_of_pwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep;DREPq_agreeC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z6moduloK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface6ZS_PUBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface9ZS_SIZEOFK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep3dsBI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac?rw_cells_forgetC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6zs_msgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface<zs_data_typeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8zs_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep=zs_priv_cellsI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K47Corelib4Init9Datatypes3nat01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition zr_dA (m : mem) (S : Z) (ch : list (Z * Z)) (x : dstream) : Prop :=
  exists (L : dlay) (sa : deflate_state),
    ch = dchunks L /\ dl_S L = S /\ DREPq haI bsegs m L sa (dz_z x) /\ DREL sa x /\ PAT sa /\ zstrm_okP (dz_z x).

Lemma zr_dA_intro : forall m L sa x, DREPq haI bsegs m L sa (dz_z x) -> DREL sa x -> PAT sa -> zstrm_okP (dz_z x) ->
  zr_dA m (dl_S L) (dchunks L) x.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_zrdA ()) [] "h02sah11Lh22H1h32H2h42H3h52H4h61mh71xp;1p;2p;3p;4p;6g0000j11Tg000Uj1?Tg0013j1<Tg001Vj1ATg0028j14Tg003Sj28Tg004lj1;Tg006Hj16Tg007kj2BTg008Kj1@Tg008kj15Tg00:Hj32Tg00:bj1:Tg00<;j20Tg00<Vj2DTg00=0j2>Tg00=Jj43Tg00=ej4=Tg00>?j6CTg00?Zg00A3f3R0f2R1f1R2f0R3ECp=91023,01p=7g00BO#1#1#1R4#1#1#1#?#<%?4#<#A[g00C4R4g00DOR5g00F9P0P1P2%43C91812%;0%40#6P4g00GYR6/B6#@R7f8R8#5%5232%:2%:8526f9P2P3f6R9#4R:C91839%;3R;%6:'03737X05,D5X14P9P5f7R4#5R:=27:%:4R:=26:P8P4P3f5R8#4R:C91838%6:,0;3737X05P8%59R5=275%:9R;=26;R:P4P9P8f4R9#4R4C9R<1889R9%;8R8%64R4'0R='0R>'0R?'01>75P:P?1>6;P<P>P0P9P=P1P8P4P2P3C3C3C3C3C3C=C=W5W4W3W2W7W0W1W6o"). Qed.

Lemma in_dblocks_live : forall L x, in_dblocks L x -> in_live (dchunks L) x.
Proof.
  intros L x H. unfold in_dblocks in H. unfold in_live.
  destruct H as [H|[H|[H|[H|H]]]].
  - exists (dl_As L), 5968. split; [unfold dchunks; simpl; right; right; right; right; left; reflexivity | lia].
  - exists (dl_Aw L), 65536. split; [unfold dchunks; simpl; right; right; right; left; reflexivity | lia].
  - exists (dl_Ap L), 65536. split; [unfold dchunks; simpl; right; right; left; reflexivity | lia].
  - exists (dl_Ah L), 65536. split; [unfold dchunks; simpl; right; left; reflexivity | lia].
  - exists (dl_Ab L), 65536. split; [unfold dchunks; simpl; left; reflexivity | lia].
Qed.

Lemma zr_dA_frame : forall m m' S ch x, zr_dA m S ch x ->
  agree_on (fun a => S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_live ch a) m m' -> zr_dA m' S ch x.
Proof.
  intros m m' S ch x H AG.
  destruct H as (L & sa & Hch & HS & DQ & DR & PT & Z).
  subst S ch.
  pose proof (st_lay dsB haI bsegs m L sa (proj2 DQ)) as LAY.
  pose proof (ag_blocks_of_pw haI (fun a => dl_S L + ZS_PUB <= a < dl_S L + ZS_SIZEOF \/ in_live (dchunks L) a)
    m m' L LAY (fun a Ha => AG a Ha) (fun y Hy => or_intror (in_dblocks_live L y Hy))) as AB.
  destruct (dlayA_ranges haI L LAY) as (_ & _ & _ & _ & _ & (Hs1 & _ & Hs2 & _)).
  assert (AGi : agree_iv (dl_S L + 48) (dl_S L + 112) m m').
  { apply agree_iv_of_pw with (P := fun x => dl_S L + ZS_PUB <= x < dl_S L + ZS_SIZEOF \/ in_live (dchunks L) x).
    - exact (fun a Ha => AG a Ha).
    - lia.
    - lia.
    - intros y Hy. left. unfold ZS_PUB, ZS_SIZEOF. lia. }
  unfold zr_dA. exists L, sa.
  exact (conj eq_refl (conj eq_refl (conj (DREPq_agree haI bsegs m m' L sa (dz_z x) DQ AB AGi)
    (conj DR (conj PT Z))))).
Qed.

Lemma zr_dA_stream : forall m S ch x, zr_dA m S ch x -> exists j : list byte, rw_cells bsegs m (S + ZS_PUB) [CB 64 j].
Proof.
ltac2:(KReplay.run1 (kr_t_Z_zrdA ()) [] "p'0h01jh11Hh24resvh32sah41Lh51Sh64junkh72p3h82DZh92_Hh:3_H0h;3_H1h<2chh=1eh>1mh?1xi001xp;1p;2p;4p;3p;5p;6p;7g0000j14Tg000Uj1PTg0013j1KTg001Vj1TTg007kj2^Tg008Kj1NTg00H7j4XTg008kj1@Tg00:Hj3<Tg00:bj11Tg0028j10Tg004lj1HTg00<VR0j22Tg01B8j2BTg00enj1WTg01CTj3ATg00<;R1j27Tg00LKj5MTg00Unj1VTg00UPj1UTg00c3j25Tg01D4j5STg01EWj1GTg00=ej4RTg013Aj6QTg006Hj1ITg003Sj2LTg00>?j6JTg01G7j1;Tg01GVj4OTg00Mdj5]Tg01I3j1\Tg01JNj1[Tg01Koj1ZTg01MLj7YTg00GYR2f1R3f0R43<p=9%I4,73p=Ef2R5/L3/74p=Fg00?ZR6g00A3R7f4R8f3R9P5P3EJ/74p=>1734,75p=?%;4#;#;#;#;#;#;#;p=8P7P5g017E,53P4COp=3P6P7P9P5P3P4EJp=D1L95%H3%I4'7'7p=6P6P7P5P3P4D]p=CP6f5R:%\8%[9%Z5P3P4FYp=:P7P5P3P4COp==g00BOR;#4#4#4R<#4#4#4#P#KR=%P<#KR<#T[1^22#NR>g00F9P9P5P3P4CXP0g00C4R?g00DOR@%@3RA9<>8%13RB/9:f6RCP3P4%09RD%H4RE/ED9F49D>3?X3@'2X4?%N<R<g01NoRDg01PK#8#8#8#8#8#8#8#8RF/B4%WDRG3ARH93C:X0<'2P4A<>CAf7RA,9Bf8RBP3P4%0:RI1EEI9F4:D>3?X3@,2@P0P@%@59<>A%15/9Bf9RIP5P4%0CRJ1EEJ9F4CD>3?X3@f:RC?3IHX0<,2<P4%@89<>I%18/9Cf;RJP8P4%0BRK1EEK9F4BD>3?P1%@:9<>C%1:/9Jf<RCP:P3%0IRKCDP3PIP3PKC63?f>RKf=RE;3HX0<,2<P4%@A9<>C%1B/9Kf?RKPBP8%0CR>CDP8PCP8P>C63?P1%1I/9Kf@R>PIP:%0ERLP:PEP:PLC6D>fBRLfARM;3HX0<,2<P4%1J/9MP2%1CfDRNPEPI%0MROCDRPPIPMPIPOC6RO'7fFRQ?35HX0<,2<[X52fCRRPCPB%0>RSPBP>PBPSC6D>P1PPPO%1K=3QHX0<,2<P4PQPKPJ%0RCDP1P6P7fGR1P>%0NDMAC1>CPEfERCPE%0CC6fJRE%1R;3HX0<,2<[P4P6P7fIR6PL%0QDMP0P<fLRQ%1C%V;#4#4#4#4#UR;'5PC%06RRPRPRP3P4E:3=X2=,2=X7<fKRK?CN>PMP6PMPRC6fNRR%11RM;3HX0<,2<[[P415M;P1%0KRMPMPMP3P4E:5=RX2=,2=P0P=fORMfHR6#1/5;P6%0QRQPQPQP5P4E:3=X2=ACM6NPCfMRNPC%0NC6fRRC%1K;3HX0<,2<[[P4fQRQ%1E/5;PE%0RREPEPEP8P4E:3=ACCK1P6fPRKP6%0KC6P7fT%1N/5;PN%0QRNPNPNPAP9E:P5DSfUR5%1R/5;PR%0CRRPRPRPBP8E:#G/B4=ADG3=X6<,2<P0P<fV%1M/5;PMfSRM#0R0P0P0PIP:E:#G/B4=ADG3=X6<fW%1K;3HX0<,2<P4fX%1Q/5;PQ%05R5P5P5PJPAE:#G/B4=ADG3=P<fZ%1M;3HX0<P3P4fY%1C1BF3=ADG33eCRW1X0<P3P4O2n2001000000121100000b=W;W:W8X2=P3P4O2n2001000000121100000W1X7<P3P4O2n2001000000121100000W1P3P4O2n2001000000121000000W1P3P4O2n2001000000121000000W1PLP4EQW1P3P4O2n2001000000121000000W1W9P3P4O2n2001000000121000000W1X3@P3P4O2n2001000000121100000W1X4?P3P4O2n2001000000121100000W1W?W<X52W>o"). Qed.
