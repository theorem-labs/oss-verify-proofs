(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateSafe ZApiInst ZTaint.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface D_kit Zlib_iface ZG_dview ZGp_drep Zp_dimgA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zp_zrdA () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z8ZApiInst4dz_zC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZTaint4DRELC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z;DeflateSafe9zstrm_okPI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep7dchunksI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep4dl_SI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5DREPqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8Zp_dimgA3haIC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsK47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep4dlay00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z8ZApiInst7dstream00I47Corelib7Numbers7BinNums1Z00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7Zp_zrdA5zr_dAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7in_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit8agree_onC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep3dzqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep3DSTC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep6st_layI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep8dlay_okA00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep<dlayA_rangesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_ApC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AhC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep6di_topC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep:in_dblocksC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep:in_dchunksK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep?ag_blocks_of_pwC56Stdlib6ZArith6BinInt1Z3addC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>agree_iv_of_pwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep;DREPq_agreeC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_wsC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_hsC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_lbK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:Zlib_iface6ZS_PUBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:Zlib_iface9ZS_SIZEOFK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep3dsBI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac?rw_cells_forgetC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface6zs_msgC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface<zs_data_typeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface8zs_adlerC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep=zs_priv_cellsI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00K47Corelib4Init9Datatypes3nat01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section WithPat.
Variable PAT : deflate_state -> Prop.

Definition zr_dA (m : mem) (S : Z) (ch : list (Z * Z)) (x : dstream) : Prop :=
  exists (L : dlay) (sa : deflate_state),
    ch = dchunks L /\ dl_S L = S /\ DREPq haI asegs m L sa (dz_z x) /\ DREL sa x /\ PAT sa /\ zstrm_okP (dz_z x).

Lemma zr_dA_intro : forall m L sa x, DREPq haI asegs m L sa (dz_z x) -> DREL sa x -> PAT sa -> zstrm_okP (dz_z x) ->
  zr_dA m (dl_S L) (dchunks L) x.
Proof using.
ltac2:(KReplay.run1 (kr_t_Zp_zrdA ()) ["WithPat"] "h02sah11Lh22H1h32H2h42H3h52H4h61mh71xp;1p;2p;3p;4p;6g0000j12Tg000Uj1>Tg0013j1<Tg001Vj1?Tg0028j14Tg003Vj29Tg0052j17Tg006Xj2ATg0078j1@Tg007Xj15Tg0099j31Tg009Sj16Tg00;0j20Tg00;Kj2CTg00;ej2=Tg00<?j43Tg00<Zj4;Tg00=4j6BTg00>Sg00@0f3R0f2R1f1R2f0R3EBp=81023,01p=:g00AO#2#2#2R4#2#2#2#>#<%>4#<#?[g00B4R4g00CSR5g00E@P0P1P2%43C81912p,3PATR6P0O1%40#7P4g00FcR7/A7#@R8f8R9#5%5231%62%69517f9P2P3f6R:#4R;C8193:P6P3O1R<%7;'03:3:X05,C5X14P:P5f7R4#5R;=18;%64R;=17;P9P4P3f5R9#4R;C81939%7;,0<3:3:X05P9%5:R5=185%6:R<=17<R;P4P:P9f4R:#4R4C8R=199:R:P6P9O1R9%74R4'0R6'0R>'0R?'01=85P;P?1=7<P=P>P0P:P6P1P9P4P2P3C3C3C3C3C3C;C;W5W4W3W2W7W0W1W6o"). Qed.

Lemma zr_dA_frame : forall m m' S ch x, zr_dA m S ch x ->
  agree_on (fun a => S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_live ch a) m m' -> zr_dA m' S ch x.
Proof using.
  intros m m' S ch x H AG.
  unfold zr_dA in *.
  destruct H as (L & sa & Hch & HS & DQ & DR & Pt & Zs).
  subst ch. subst S.
  unfold ZS_PUB, ZS_SIZEOF in *.
  pose proof (st_lay dsB haI asegs m L sa (proj2 DQ)) as LAY.
  pose proof (dlayA_ranges haI L LAY) as RG.
  repeat match goal with H0 : _ /\ _ |- _ => destruct H0 end.
  assert (Bnd : forall a, in_dblocks L a -> 0 <= a < 2^64).
  { intros a Ha. unfold in_dblocks in Ha.
    destruct Ha as [Q1|[Q2|[Q3|[Q4|Q5]]]]; lia. }
  exists L, sa.
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  - eapply DREPq_agree.
    + exact DQ.
    + unfold ag_blocks. intros a Ha.
      apply AG. cbv beta.
      rewrite (wa_unsigned a (Bnd a Ha)).
      right. apply in_dchunks. exact Ha.
    + unfold agree_iv. intros a Ha.
      apply AG. cbv beta.
      rewrite (wa_unsigned a ltac:(lia)).
      left. lia.
  - split; [exact DR | split; assumption].
Qed.

Lemma zr_dA_stream : forall m S ch x, zr_dA m S ch x -> exists j : list byte, rw_cells asegs m (S + ZS_PUB) [CB 64 j].
Proof using.
ltac2:(KReplay.run1 (kr_t_Zp_zrdA ()) ["WithPat"] "p'0h01jh11Hh24resvh32sah41Lh51Sh64junkh72p3h82DZh92_Hh:3_H0h;3_H1h<2chh=1eh>1mh?1xi001xp;1p;2p;4p;3p;5p;6p;7g0000j15Tg000Uj1KTg0013j1GTg001Vj1PTg006Xj2[Tg0078j1ITg00GAj4UTg007Xj1@Tg0099j3<Tg009Sj11Tg0028j10Tg00;KR0j22Tg01GLj2BTg00f:j1VTg01Hkj3ATg00;0R1j2=Tg00K_j5HTg00UZj1TTg00U<j1STg00c?j26Tg01IKj5RTg01K1j1ETg00<Zj4OTg013Tj6NTg003Vj2MTg0052j1QTg00=4j6FTg01LTj18Tg01M3j4JTg00M<j5LTg01NSj1ZTg01P1j1YTg01QUj1XTg01S5j7WTg00FcR2f1R3f0R43<p=7f3R5f2R6'M%Q4,=3'=p=3g00>SR7g00@0R8f4R9P5P6P3EF/=4p=?1=34,=6p=>%84#8#8#8#8#8#8#8p=9P8P6g01<O,63P4CJp=4P7P8P5P6P3P4EFp=DP7P8P6P3P4DLp=CP7f5R:%Z9%Y5%X6P3P4FWp=:P8P6P3P4CJp=;g00AOR;#5#5#5R<#5#5#5#K#GR=%K<#GR<#P[1[22#IR>g00E@P5P6P3P4CUP0g00B4R?g00CSR@%@3RA9<>9%13RB/7:f6RCP3P4%05RDP4P5p,3PATREP4O1RFPDC3D?3>X3@'2X4?%I<R<g01T\RDg01V;#9#9#9#9#9#9#9#9RG/B4%VDRH3ARI94C:X0<'2P4A<>CAf7RA,7Bf8RBP3P4%0:RJP4P:PFPJC3D?3>X3@,2@P0P@%@69<>A%16/7Bf9RJP6P4%0CRKP4PCPFPKC3D?3>X3@f:RK?4JIX0<,2<P4%@99<>J%19/7Kf;RCP9P4%0BRLP4PBPFPLC3D?3>P1%@:9<>K%1:/7Cf<RKP:P3%0JRLCDP3PJPEP3O1PLC33>f>RLf=RF;4IX0<,2<P4%@A9<>K%1B/7Lf?RLPBP9%0KR>CDP9PKPEP9O1P>C33>P1%1J/7Lf@R>PJP:%0FRMP:PFPEP:O1PMC3D?fBRMfARN;4IX0<,2<P4%1C/7NP2%1KfDROPFPJ%0NRPCDRQPJPNPEPJO1PPC3RP'=fFRR?46IX0<,2<[X52fCRSPKPB%0>RTPBP>PEPBO1PTC3D?P1PQPP%1L=4RIX0<,2<P4PRPLPC%0SCDP1P7P8fGR1P>%0ODHAC1>KPFfERKPEPFO1%0KC3fJRF%1S;4IX0<,2<[P4P7P8fIR7PM%0RDHP0P<fLRR%1K%T;#5#5#5#5#SR;'6PK%07RSPSPSP3P4E:3;X2=,2=X7<fKRL?CO>PNP7PEPNO1PSC3fNRS%11RN;4IX0<,2<[[P416N;P1%0LRNPNPNP3P4E:5;SX2=,2=P0P=fORNfHR7#1/6;P7%0RRRPRPRP6P4E:3;X2=ACN7OPKfMROPEPKO1%0OC3fRRK%1L;4IX0<,2<[[P4fQRR%1F/6;PF%0SRFPFPFP9P4E:3;ACKL1P7fPRLPEP7O1%0LC3P8fT%1O/6;PO%0RROPOPOPAP5E:P6DRfUR6%1S/6;PS%0KRSPSPSPBP9E:#E/B4=ADH3;X6<,2<P0P<fV%1N/6;PNfSRN#0R0P0P0PJP:E:#E/B4=ADH3;X6<fW%1L;4IX0<,2<P4fX%1R/6;PR%06R6P6P6PCPAE:#E/B4=ADH3;P<fZ%1N;4IX0<P3P4fY%1K1BG3=ADH34eCOW1X0<P3P4O2n2001000000121100000b=W;W:W8X2=P3P4O2n2001000000121100000W1X7<P3P4O2n2001000000121100000W1P3P4O2n2001000000121000000W1P3P4O2n2001000000121000000W1PMP4ENW1P3P4O2n2001000000121000000W1W9P3P4O2n2001000000121000000W1X3@P3P4O2n2001000000121100000W1X4?P3P4O2n2001000000121100000W1W?W<X52W>o"). Qed.

End WithPat.
