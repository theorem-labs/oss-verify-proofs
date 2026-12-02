(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/F_vsnprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 6 of its 85 lines of code are new or changed and 11 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SFModel Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Printf_lib F_memset F_memcpy F_fwritex F_pop_arg Printf_mlib F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf Printf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_vsnprintf_r2 () := "C46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells8cells_atC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells;cells_bytesI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem8bytes_atC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01C47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5CellsBcells_bytes_lengthC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem5wr_atC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Image5usegsK47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells4cell00I47Corelib4Init5Logic3and00I47Corelib4Init9Datatypes3nat00K99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells4cell02C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem3le4C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells<cells_wf_appC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells7cell_wfC47Corelib4Init9Datatypes3appK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells?cells_bytes_appc99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1U;F_vsnprintf?rw_cells_recastK47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1U:Printf_lib2zbC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Image:ro_bytes_bC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6Prelim7zlengthC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powK99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells4cell05K47Corelib4Init9Datatypes4list01C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1U:F_sn_write9zb_lengthC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Image>ro_cells_imageC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib7SysStepAro_cells_bytes_atC46Stdlib5Lists4List9app_nil_rI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01".

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call usegs m mm MU WM end end.
Import ListNotations.
Import ITree.Exc.

Local Ltac clear_big := repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
Local Ltac tslia ::= first [ exact I | clear_big; first [ tlia | split; [ tlia | exact I ] ] ].
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= clear_big; lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.

Lemma rw_cells_recast : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells usegs m A cs'.
Proof.
ltac2:(KReplay.run1 (kr_t_F_vsnprintf_r2 ()) [] "h01Hh11lh21Ah31Bh41Eh51Rh61Wh72W'h82csh93cs'h:1mh;1np;1p;4p;3p;6p;2p10000p4p710g000MR0p4p710p8g000ij14Tg001Nj1=Tg001lj1<Tg002Oj1ATg0031j1@Tg003Qj49Tg004jj48Tg006Dj15Tg007`j11Tg008@j12Tg009Zj10Tg00;7j37Tg00;Qj46Tg00<ij6;Tg00=Gj4?Tg00=bj2:Tg00>Bj2>TP0j6CTg00?fj4BTg00A;R0f2R1f1R2f0R3CBp=3g00BR#4#4#4R4#4#4#4#=#<%=4#<R4#A[g00C7g00CU#@R5P0f3R6P1P2C9g00DmR7P0f4R8P6P1C8%51#19386%21%@4R9%06%0837P0f7R:f6R;P8C9[[P3P0P;f5R<P8C8P7%2<P0P:P;%0<C6f8R<%5;#173:%2;%0:%0<R;579P0f;R7f:R=P<C9[[[P3%2:P0P=f9R:P;C6%5:#1937=%2:%0=%07R=579P0f>R:f=R;P7C8%57R<#193:;%27P0P:P;P=C6P2P9f<R;#0R>P0f?R0P:P3C6X19P6P=P3E;C?g00EHR61:4=%13930:X;6R?P9P>1:43#1930:X19P6%5;P?P11:4>1>;8E;P=P3E;P<1>72ECC?W4W7W5W3W6P2P3O2n2001000000120000000W0P2P3O2n2001000000121000000W0X95W8W2W:o"). Qed.

Lemma rw_cells_C4_eqv : forall m A pre v v' post, rw_cells usegs m A (pre ++ C4 v :: post) -> le4 v = le4 v' -> rw_cells usegs m A (pre ++ C4 v' :: post).
Proof.
ltac2:(KReplay.run1 (kr_t_F_vsnprintf_r2 ()) [] "h01Hh11ah21bh31lh41Wh52_Hh61Ah71Eh82W1h92W2h:3_H0h;1mh<4posth=3preh>1vh?2v'p;1p;4p;3p;2p;6p;7g000ij17Tg001Nj1ITg001lj1ETg002Oj1JTg0031j1HTg00Egj11Tg003Qj4NTg00G?j1<Tg00;7j38Tg004jj4GTg006Dj1@Tg007`j1>Tg00?fj4=Tg008@j10Tg009Zj13Tg00;Qj4FTg00DmR0j2:Tg00HRj2MTg00J0j1?Tg00=Gj4DTg00KIj32Tg00Kfj2LTg00<ij6;Tg00L@j2CTg00Maj7KTg00OFj3ATg00CUR1f2R2f1R3f0R45A132p=6AA134p=5A2134p=B%13=A14p=9A2134#0p=4g00BR#7#7#7R5#7#7#7#I#ER6%I5#ER5#J[g00C7%H1R1g00A;R7f5R8f4R9f3R:%12;64CN%H5R;%<:R<%<238f7R=f6R>%19R?/52R@,B8RA19:2RB,B8RCP3P0P7P=P>PACGP7P=P>%@A#>C=15?:R?,4>P3P7f9RDf8RE%1>=6=9CGP0%1==6E8RF#0P7f:RGPD%3FCFP7f;RFPG%1ERH=6D>#@#>C=15H=,4G[P419D=,4GP7f=R=f<RH%1G=6FE#3CFP7f>R7P=%1F=6HD#@#>C=P01434%02RD%03RE':RG[RI%04,:E1423RE[RJ%0:/:D\E1M34REP3n2001000000120000000X21X11PI^21^11P4P719=FRFP:O3%07%0F':P0f?RF#0%17R7/5H#0f@RH157='4P4fAR7#0197F#0P0fB#1RF#?%0HfDRH15F7'4P4%1H#?fC#0P0PIPJ14:2\GPEP4n2001000000120000000X21X11PJ^21^11P4fHRJfF#1REfERG'5RI%0J%0IP>%?E%0Gg00OfP3CDCDO3b0W9W5P3P4O2n2001000000120000000W0W8P3P4O2n2001000000120000000b4b0W:W5W4P3P4O2n2001000000121000000W0P3P4O2n2001000000121000000P;%38R3%3B525RG%18=6>:#398;4X3;P;%3@9253RE%3>R>%3?525=8;4X3;P;P<%<9R9%3:R:525925>A254:925>58;X3;%32925<9253,L;P9P4E;A8;GEe%3A1C8@E;%3C1C8BE;FKW7W0X<1X?6X>6W=W6W;o"). Qed.

Ltac c4_eqv H k v' :=
  lazymatch type of H with rw_cells _ ?m ?A ?cs =>
    let pre := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let post := eval cbv beta iota delta [skipn] in (skipn (S k) cs) in
    lazymatch eval cbv beta iota delta [nth_error] in (nth_error cs k) with Some (C4 ?v) =>
      let H' := fresh in
      pose proof (rw_cells_C4_eqv m A pre v v' post) as H'; cbn [app] in H';
      specialize (H' H ltac:(unfold le4; cbn [Z_to_le_bytes]; repeat (apply (f_equal2 cons); [apply bv_eq; vm_compute; reflexivity|]); reflexivity)); clear H; rename H' into H
    end end.

Lemma fmt_bytes_at : forall m A f, mem_inv usegs m -> ro_bytes_b usegs A (zb f) = true -> 0 <= A -> A + zlength f <= 2^64 ->
  bytes_at usegs m A (zb f).
Proof.
ltac2:(KReplay.run1 (kr_t_F_vsnprintf_r2 ()) [] "h01Bh12Hah24__x1h34__x2h41Ah52H0h62H1h72MIh82RBh97__arithh:4__ffh;6__sat2h<6__sat3h=8__varmaph>5__with?4cstrh@1fhA1lhB1mhC1np;1p;2p;3p;4p;7p;8p;6p;5g000ij11Tg001Nj1>Tg001lj1:Tg002Oj1BTg0031j18Tg00PBj2WTg00QYj13Tg00S0j3JTg00;7j39Tg00TLj20Tg00Thj2ATg00VCj22Tg00V`j1<Tg00W>j2aTg00=bj27Tg00W[j2XTg00Y3j15Tg00OFj3UTg007`j14Tg00YSj1RTg00Z8j2QTg00Z`j2;Tg00[<j3ITg00[`j2HTg00\>j1ETg00\\j4DTg00]:j1FTg00]Xj1GTg00^Cj2=Tg00^fj3CTg00_Ij2KTg00_lj3LTg00`Oj4MTg00a:j7NTg00a^j1@Tg00b@j8OTg00bdj2PTg00Kfj2?Tg00cFj2STg00d2j3TTg00dQj4`Tg00eCj1_Tg00<ij6^Tg00faj8]Tg00hAj5\Tg009Zj1YTg00;Qj46Tg00KIj3ZTg00ifj2[Tg000Mj6VTg00BRR0#1R1#1#1R2#1#1#1R3#>R4#:%>2#:R2#B[g00C7R5%85g00A;R6f2R7'Wg00jDR8f1R9#39J67g00jdR:39g00kDR;f3R<'0f4R=1A5<'2%<1R>%<3R3'aR?'0P6f6R@f5RAg00CURB%3=RC,72RD/XC%5B3URBP6P@PAPCP<P7P9g00EHR<175=RCf0RE#4,2@/0?XC<%RC%4C,0;1Q>31;;>10;31;;?[[10;>RCg00kbR<AI>39UW110;?\<^1Cg00l>RC#5%8CP51H57P9%E5CD%F5%G5RCg00ljR<g00mIR3P3g00miRFPCP<P3P3PFP51=501=515C5g00nI1K5>=L54CMg00o0FNR4%@3P4GO1PCFPEP71?8:1SE7=98:dAT5;9C`b:b=b>X25X3512E9/0?1297/0?[^25^35PEf8R?,75#4f9P=O3b9b;b<b?PD%_=E^G]D\P6P@PA%YBC6%82RB%3ARA%525Z2P6P?f7R?PEC6XABPEPA1[2AEVP6P?P@PAC6PEb0b0W6W5W8W7W@W4WBo"). Qed.

Ltac forall_range := repeat (apply Forall_cons; [lia|]); apply Forall_nil.
