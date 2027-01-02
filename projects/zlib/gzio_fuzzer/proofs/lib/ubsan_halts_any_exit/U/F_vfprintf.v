(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/F_vfprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 6 of its 84 lines of code are new or changed and 11 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import SFModel Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Printf_lib F_memset F_memcpy F_fwritex F_pop_arg Printf_mlib F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import F_printf_snsink F_sn_write F_towrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_vfprintf () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C5ARocqVerifyHarness?AgentSubmission1U>F_printf_iface6arg_okC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init9Datatypes4prod00K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C5ARocqVerifyHarness?AgentSubmission3Lib5Frame5munchI47Corelib4Init9Datatypes4list00K5ARocqVerifyHarness?AgentSubmission4Spec;PrintfModel4parg01C45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z2ltC5ARocqVerifyHarness?AgentSubmission4Spec6Prelim7zlengthI47Corelib4Init5Logic2ex00C5ARocqVerifyHarness?AgentSubmission1U:Printf_lib2zbC47Corelib4Init9Datatypes3appC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic3and00C47Corelib4Init9Datatypes6lengthC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6of_natK47Corelib4Init9Datatypes3nat02I47Corelib4Init5Logic2or00C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses8or_morphC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z=mod_pos_boundC5ARocqVerifyHarness?AgentSubmission3Lib9LiaTuning9zify_doneK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC5ARocqVerifyHarness?AgentSubmission1U:F_sn_write9zb_lengthC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List:length_appC5ARocqVerifyHarness?AgentSubmission3Lib5Frame=disjoint_fromC5ARocqVerifyHarness?AgentSubmission3Lib5FrameBbytes_at_transportK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01K5ARocqVerifyHarness?AgentSubmission4Spec;PrintfModel4parg03K5ARocqVerifyHarness?AgentSubmission4Spec;PrintfModel4parg04K5ARocqVerifyHarness?AgentSubmission4Spec;PrintfModel4parg05K5ARocqVerifyHarness?AgentSubmission4Spec;PrintfModel4parg06K47Corelib4Init9Datatypes4prod01I47Corelib5Lists7ListDef6Forall00C5ARocqVerifyHarness?AgentSubmission3Lib3Mem8bytes_atC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01C5ARocqVerifyHarness?AgentSubmission3Lib5Image5usegsI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I5ARocqVerifyHarness?AgentSubmission4Spec;PrintfModel4parg00C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K5ARocqVerifyHarness?AgentSubmission4Spec;PrintfModel4parg02C5ARocqVerifyHarness?AgentSubmission1U>F_printf_iface7args_okc5ARocqVerifyHarness?AgentSubmission1U:F_vfprintf9arg_ok_vfC47Corelib4Init9Datatypes8list_indC5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsC47Corelib4Init5Logic6eq_indI5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Local Definition zpk__ (P : Prop) : Prop := P.
Local Ltac zpk1__ H := let T := type of H in change (zpk__ T) in H.
Local Ltac zpk_nf__ H A q := lazymatch A with context [q] => fail | _ => zpk1__ H end.

Local Ltac zidleF__ q n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(q, q + n)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zpk_nf__ H A q
    | H : ro_cells segs m ?A _ |- _ => zpk_nf__ H A q
    | H : u8arr segs m ?A _ |- _ => zpk_nf__ H A q
    | H : bytes_at segs m ?A _ |- _ => zpk_nf__ H A q
    end
  end.
Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).

Module DJR.
  Import Ltac2.
  Ltac2 is_hidden (t : constr) : constr option := lazy_match! t with sf_hide ?p => Some p | _ => None end.
  Ltac2 unhide_rel () : unit :=
    let gv := SF2.vars_of [] (Control.goal ()) in
    let rm := List.map_filter (fun h => let (id, body, ty) := h in
      match body with
      | Some _ => None
      | None =>
          match is_hidden ty with
          | Some p => if SF2.meets (SF2.vars_of [] p) gv
                      then (let c := Control.hyp id in ltac1:(c |- unfold sf_hide in c) (Ltac1.of_constr c); None)
                      else Some id
          | None => None
          end
      end) (Control.hyps ()) in
    match rm with [] => () | _ :: _ => Std.clear rm end.
  Ltac2 unhide_rel1 () : unit := Control.enter unhide_rel.
End DJR.
Local Ltac dj_unhide_rel := ltac2:(DJR.unhide_rel1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | dj_unhide_rel; Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
Local Ltac lia ::= lia3.
Notation z64 := (Z_to_bv 64 0) (only parsing).
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.

Lemma arg_ok_vf : forall Fp B BS m m' lo sp sp' ap w a,
  arg_ok Fp B BS m lo sp ap w a -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> arg_ok Fp B BS m' lo sp' ap w a.
Proof.
ltac2:(KReplay.run1 (kr_t_F_vfprintf ()) [] "p'0h01Hh15slackh24__x1h34__x2h44__x3h54__x4h64__x5h74__x6h81xi001xh91nh:2H0h;2H1h<7__arithh=4__ffh>6__sat5h?8__varmaph@5__withA1mhB1ui011uhC1BhD2BShE2BYhF2D1hG2D2hH2D3hI2D4hJ2FphK2HFhL3HsphM2MUhN2NZhO3PADhP1ahQ2aphR1chS4cstrhT5cstr0hU1di021dhV1ii031ihW2lohX2m'hY1si041shZ2sph[3sp'h\1wh]1yi051pp%0p&0p;1p;9p;2p;3p;4p;6p;5p;<p;Bp;7p;8g0000j1=Tg000Uk107Tg0013j1zTg001Vk10GTg0028l98Tg0034R0j21Tg003Pk20UTg0040j1ZTg004Uj1TTg0053R1j20Tg005Pj1xTg0060j3@Tg006Pk30`Tg007Dj1hTg007dk106Tg008`j23Tg009Jk20VTg00:0j2OTg00:Lj2:Tg00;DR2j2DTg00;^j1^Tg00<Rj3VTg00<oj1<Tg00=Lj2MTg00=lR3j25Tg00>Gj2BTg00>gj2]Tg00?>R4j17Tg00?^R5j1\Tg00@=j29Tg00@Wj1_Tg00A5k40STg00AXj6|Tg00B@j6{Tg00Bij1yTg00CNj2vTg00D?j2uTg00D`j3XTg00E:k10NTg00ESj2tTg00F0j2wTg00FMj2gTg00Fgj3sTg00GNj2rTg00HJj2eTg00Hhk10MTg00IFk10LTg00Idk10KTg00JOk200Tg00K2j2pTg00KUk10ITg00L7k50HTg00L[k20FTg00M=k20ETg00Mik30DTg00NHk40ATg00O:k40@Tg00Oek10?Tg00P`j6mTg00Q>k30CTg00Q]k30>Tg00RYm90=Tg00SZj2dTg00TCj3kTg00Tlk20<Tg00UXj4LTg00V3k40;Tg00VMk105Tg00WIj1jTg00XEk101Tg00YAj1~Tg00Z=k409Tg00Z]j3[Tg00[>j4UTg00\3m<03Tg00\XmB04Tg00]>m<08Tg00]ck40_Tg00^Ak30^Tg00^dk40]Tg00_Ok70\Tg00`3k70[Tg00`Wk70ZTg00a;k80YTg00a_R6P6f1R7f0R8H09p=Yg00b=R9/O7/58p>0Tf2R:1:67'0/08p=6f4R;f3R<'110:7/18'9p=4f5R=/1;10<:/17'9/58p=21O9=11;<11:7'9/58'5p=;A[6=;%<</M:/17/58'5p=Cg00b[R>P=P;%^:=V<7CU/58p=AP>P;P<AV:78CUp=o%<</M:/17/58p=cP>P=P;P<CUA[6:7/58'5p>0BA[678p=b1M:7/18p=f1578,5:p=q%<7/M8p>0:f7R?f6R@5[611=;1O9<19:7/58'5'5'5p>021:6<,0;/0:1:78'0p=?1O98p=a10:7/18p=F11@=/9;11<:/97/58'5p=`11:7/98p=>1:78,0:p=i11?@/9=11;<10:7/18'9'5p>0XP>P:P7P8CUp>0Wg00cORA,58p=G11<:/97/58p=S1B68p=I1g68p=Hg00ckRBPBP6P6P5P4P4P<g00dJP:P7P8N<03p>0RPBPBPBP6P6P6g00dnP4P4P4P1g00eNP=P;P<P:P7P8NB04p>0QPBP6P6P6P4P4P=P;P<P:P7P8N<03p>0PP6P6P6P6P6P6P1P8P7P:P1P<P;P=P@P?f8R1f9R4NB04p>0OP6P6P0P?P0P@P=P;P<P:P7P8N<08p=}1198p=K10:7/08p=JP6P:P7P8H0_p=P20068p=QB0^678p=NP:g00f1R0g00fPR5P5g00g0RCP6P7g00gPP8H0]g00h7K0\p=EP:P0P5P5PCP7P8K0[p=RP:P0P5P5PCP7P8K0Zp=nP<P0P5P5PCP:P7P8L0Yp=W1178,9:p=l1:68p>0Jg00hWRD#=RE#=RF#=RG#=#=#=RH$07RI#zS00&07GRJ#zRK$0G[S01Q01Q00g00i<RLf:RMP4P1P?P=P;P:P7P8M9811;=S0220U66RN1Y?@f<RO%ZDRP#ZS03#=#Z#=#=#=#TRQ,0O'Y%xNRR5@N3@@0`41PLf>RLf=RSPOf;RTP4P1P@P=P8M98f?RUPLPSPTPMP1P?P@P7M98]0P<%h6PUPLPSPOPMP4P?P@&068M98P2%hKR2PL13I1RVPKP:20VJ9RJ=@K8RW%=H#=#T,O8-0T8XR6RHP:%TDRX96V:RY%TGRG1:K8RZPV10YZRYPOPTPVPYfAR[P[PQPVPYf@R\P\PUPVPYP4P4PGPVD4E2E2E;ECEAX12PL13I4RVPKP<PWPHP<A6V<XRYPGPZPV10YZRYPSPTPVPYfBR]P]PQPVPYP[P[P\PVPYPMPMPGPVD4E2E2E;ECEAX12,D2P8P\13IMRVPKP;PWPHP;A6V;XRYPGPZPV10YZRYPLPSPVPYfCR^P^PQPVPYP]P]P[PVPYPTPTPGPVD4E2E2E;ECEAP3P[13ITRVPK%^=A@KJ7DoPHP=A6V=XRYPG1:K7R_PV10Y_R_PUPLPVP_fDRYPYPQPVP_P^P^P]PVP_POPOPGPVD4E2E2E;ECP]13ISRV%^?R_=VKWPHP?A6V?XR`PGPZPV10`ZR`P[PUPVP`fFRaPaPQPVP`fERbPbPYPVP`PLPLPGPVD4E2E2E;CcJ0BX12,D2P8P^PVPKP_A@KJ<DoPHP113ILR_?61XRVPG1:K;R`P_10V`R`P]P[P_P`fGRVPVPQP_P`PaPaPbP_P`PUPUPGP_D4E2E2E;ECP31bH413IUR_?64XR`PG1:K=RcP_10`cRcP^P]P_PcfHR`P`PQP_PcPVPVPaP_PcP\P\PGP_D4E2E2E;CcPa13I[R_PKPTPW1bHTS04A6_TXRc#<?fGZP_10cZRcPbP^P_PcfJRdPdPQP_PcfIRePeP`P_PcP]P]PGP_D4E2E2E;3qEAX12,D2P8Q0413I]R]?6OXR_PG1:K1RcP]10_cRcPaPbP]PcfKR_P_PQP]PcPdPdPeP]PcP^P^PGP]D4E2E2E;CcP313I^R]?6SXRc#<1:K4Rf7fGP]10cfRfPVPaP]PffLRcPcPQP]PfP_P_PdP]PfPYPYPGP]D4E2E2E;Pd13IbR]PKPUPWPHPUA6]UXRf00:GRgPZP]10fZRf/1e11V]PffNRhPhPQP]PffMRiPiPcP]PfPaPaPGP]D4E2E2L02EAX12,D2P81:KT,1g13IaRaPaP\PXPKPOD?RgPdPePaPgfOR]P]PQPaPgPhPhPiPaPgPVPVPGPaD4E2E2E;P313IVRa#aPaP[PXPKPSD?RgP_11daPgfPRfAFfQaPgP]P]PhPaPgP`P`PGPaD4E2F`Ph13IeRaPKP^PWPHP^A6a^XRgPGPZ%aaS0510gZRg11_a7>iPgfRRjPjPQPaPgfQRkPkPfPaPgPdPdPGPaD4E2E23qECEAX12,D2P8Q0513IdRdPYPXPKP\D?RaPh11idPafSRgAFgQdPaPjPjPkPdPaP_P_PGPdD4E2F`P313I_RdPbPXPKP[D?Ra11hd7>]PafTRlPlPQPdPaPgPgPjPdPaPcPcPGPdD4E2E2Pj13IiRdPKPVPWPHPVA6dVXRaPGPZPd10aZRmPkP]PdPmfVRnPnPQPdPmfURoPoPlPdPmPhPhPGPdD4E2E2E;ECEAX12,D2P8AiaK^11fd7>k13IhRdP`PXPKPYD?RYfWRaPaPQPdPYPnPnPoPdPYP]P]PGPdD4E2E2P313I]RdPePXPKPbD?RYfXR^P^PQPdD4PYPaPaPnPdPYPfPfPGPdD4E2Pn13IkRdPKP_PWPHP_A6d_XRYPGPZPd10YZRmPoPgPdPmfZRpAFpQdRqPmfYRrAFr^dPmPjPjPGPdD4F`E;ECEAX12,D2P8AiYKV?>pq13IjRqPcPXPKP`D?R`PpPpPrPqP`PgPgPGPqD4E2P313IgR3PiPXPKPeD?Rqf[R`P`PpP3D4PqPlPlPGP3D4Pp13IoR3PKP]PWPHP]A63]XR]PGPZP310]ZRqPrPaP3Pqf^RYPYPQP3Pqf]RVf\Rd=FV3RmPqPnPnPGP3L0XE2E;ECEAX12,D2P8Ai]K_?>Vm13InRmPfPXPKPcD?PaPaPGPmD4P2PV13I^RmPKPjPWPHPjA6mjXRW#<S06/MGPZPm10WZRW/1d11pmPWfaRZAFZQmRcPWf`Rff_R]=FfmPWPrPrPGPmD4F`L02EAX12Pi13IaRW%^kR_A@KJiR35VKRq60Wd1bHkS07A6WkXRH#<Rs1:KiRt7fGS08%aWS0910HtRt11rW7>`S0:10fQRH/1WRu9>tfS0;PtP]P]PYPWD4S0<PtP^P^PGPWD4S0='5S0>'5S0?'5S0@'5S0A'5S0B'5P>1Y`p1YfH=@NR5@NRNPVPdPWPqPePgPB1BK_S0C1BK3Re']%78RR,0mRHPd11`mR>A>HZc#GCSX9BPB%IkRHA@KJh,BK,]8#7,0mRmPdP>A>mZc#GCSX9B1BKiRi#\S0D,]HS0E#7S0F,0WRm/1`Rc11pWR>'9RJ11mfS0G/9uS0H#GRt'5S0I%7HRv%7iRw/0XRx'0Ry,0WRz/1`R{/9>R|11zfS0J/9uR}#GR~'5PJPtP|P~PcP>P{P>P8X86R{1178#_X]6X86RcPmPzP{P{P{P6P6g00j81078H0S#HXA6X96PWPW%HWQ0FPyP{P{%HRX8BQ0EPyPHPv%HvQ0DPx108XX86PiPw%HwH0RJ0QJ0PN:0ORwP`P`%H`G}%_>E|Q0HPAP}PAQ0GPuQ0JPuP{PcPmPzPwPfPf%HfG}%_uE|%_AE{E{%yH%Kv1BKhRh#y%7h#K13IrRh%Ig#7;JX#<Rv/vG%Kv%KGRv13I`RA%Io#7;JX#<Rw/MGRz#KRm[[13IpRp%Il#7;JX#</uGAX6G9$0NRc1twG,wG/0z9X6w[g00j\g00kB'g%aGeR{9swG1OzG,5mg00khS0J13IdS0G%In#7;JX#</rGRdePdg00lDRd#xRm%hdS0H1e6;Rz1e6@Rw7P:1e6=R}&0M6Ri7P<7P7&0L6S0D&0K6Rx2006DRD%QERy'N1p6XRB'N%QPRR'NR~%=P#QRP5Ex1p6Q,NP=ExDR|5Rx&0I5RtPx%QFRF9Ex~R~%ZE#QRE=ExDRJ5RxS0EPt1NRB,Ny,NDRy=ExF=RxJAExyP=Rx|PxP0P5P5PCI0H5nx5nxCWCW20FxCRCP8P:g00m0R5g00mPR0'g20E8:=X50dB0D697H0AR9b=b?b@X26X36X46X56X66X761087?JX:P=P=PQP8D4AJ7:X?F<;R0?l=710;X,0<,0:R5P=11@:R|P5P?P?PQP:D4#GCS[[^26^36^46^56^66^76P8fgPZfb1BKl#7%I^#713IYPOP\O8b<13IVRI%Ia#71BKg#7/0X'0'0RaPZ11fIPaffRaPaPQPID4#GCSeb;b:b0b>bTbSH0@Q0Ie1]He#7,0WRHP`P>A>Hfu#GCSeQ0C&0?kEm1BKqRqB0CK_3Em%7q:0>NWeN90=Q07Q0BPbQ08Q0AP[Q09Q0@PSQ0:Q0?1vsG%KsA6hgX#<Rh/MGRg#KRs\v[Q06/uG1thG,wG/0g9X6h\cAshG{1OgG,5sQ0JA6plX#</rGRGePGg00n0RG#\#\Rp#\,d61d6p1d6G5k65k6g00nO+0<=@dmQ0HAPz:iAP}<w7P7Q0DPxQ03#QR}9ExEPtPxAEx}D9Rx~PtQ0ECWCWPCP9b=b?b@X26X36X46X56X66X76Q02Al0@710:<?JX;?>=|[[^26^36^46^56^66^76P8P]PYPf1:Kj&0JnQ0GPrPLO8b<PAPoPXPKPkD?11VA7>]eb;b:b0b>Q0;Q0>P=Q0<Q0=P7P8CLCLCLCLCLCLCLH0;WIWHP7P8O2n2001000010121000000W0WGP7P8O2n2001000010121000000W0WFP7P8O2n2001000010121000000W0WNP7P8O2n2011000010121000000W0WOP7P8O2n2011000010121000000W0WKP7P8O2n2011000010121000000W0WEP7P8O2n2011000010121000000W0X12P7P8O2n2011000010121100000P\PUPLPOPTP4P1P?&067M98eW0WYP8O1PSPOPTPMP1P?P=P;g00o;R;M98P8PLPSPOPMP4P?P@P=P;M98eW0PUPLPSPOPMP4P?P@&058M98P8P\PUPLPOPTP4P1P?&057M98eW0XV6P8O1PUPLPSPOPMP4P?P@%j8M98P8P\PUPLPOPTP4P1P?%j7M98eW0XB6P8O1PUPLPSPOPMP4P?P@&018M98P8P\PUPLPOPTP4P1P?&017M98eW0XB6P8O1PUPLPSPOPMP4P?P@%~8M98P8P\PUPLPOPTP4P1P?%~7M98eW0XU6P8O1n011050006111040010103101011010110102P:O1WMWLW0WPW\XQ6X[6XZ6XW6WXWAXD6XC6XJ6o"). Qed.
Lemma args_ok_vf : forall Fp B BS m m' lo sp sp' ap ws args,
  args_ok Fp B BS m lo sp ap ws args -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> args_ok Fp B BS m' lo sp' ap ws args.
Proof.
ltac2:(KReplay.run1 (kr_t_F_vfprintf ()) [] "p'0h01Hh12wsh24argsh33Hsph42MUh51Bh62BSh72Fph82H1h92H2h:2IHh;1ah<2aph=1bi001bh>2loh?1mh@2m'hA2sphB3sp'hC1wi011lp;1p;9p;2p;3p;>p;4p;6g0000j11Tg000Uj1<Tg0013j1;Tg001Vj1>Tg007DR0j1=Tg0107l90Tg0034j25Tg003Pj2@Tg0040j19Tg004Uj1?Tg0053j24Tg005Pj18Tg006Pj37Tg0060j36Tg0028l9:Tg0114l>DTg00UXj4CTg011oj6BTg00Z=j4ATf3R1g00a_R2P2f2R3f1R4CAf0R536p=2g00i<R6?645p=3g00hWR7#1#1#1R8#1#1#1#<#;R9%<8#;#>[R8%=9R:%=6R;P6f<R<f;R=f:R>f9R?f7R@f6RAf4RBP5P4M9015A@1@22RCP?f8RDPCf>RE%97#9#1#9#1#1#1#?R7,4E%8CRFC2C2?7=>f?RGPEf=RHP=P>PDP@P1PBM90[[[^1:X2;P=P>P?PDPAf5RIP1P5%86RJM9015IAPCPDP@PCPH14H7PFC2C2?7>?P0P9PGPEPHP<P>P?P@P5PJM90f@RKPGPEP<P=P?PDP4PJM90]0P1PEPHP<P=P?PDPA%89RLPJM90g00khRMW0fBRNfAROPKPGPHP<P>A6945RPPJM90PMW0X1:X=9P4P5O2n10110100020020100101P3O1W4W3W0X1:PHP<P=P>PDP@PIP5P4M9015@DPCP>P?PCPG14G7PFC2C2?7<=PKPGPEP<P=P?PDP1PBM90[[[^1:PEPHP<P=P?PDPAP51313M9015D?PCP=P>PCPK14K7PFC2C2?7H<P0P9PNPOPKPGPHP<P>P513@AM90fCR0PNPOPGPEP<P=P413D@M90]0P1POPKPGPEP<P=P?PL13AIRLM90P5W0fERDfDR@P0PNPKPGPHPP13>?M90g00=lfFRPPDP@P0POPKPEP3P=M9:PPPDP@P0POPKPEP4P>M90fGRFPPPDP0PNPKPGA691313<=M90P5fHR=PFPPPDP0PNPKPBPHM9:fIR7P=PFPPP@P0POPBPHM90fJRBP7P=PPPDP0PNPAPGM9:PBP7P=PPPDP0PNPIPEM90PBP7P=PFPPPDP@P0PNPAPGP4P>P?M>DPHPIP5P>P?O4CCW9W8P4P5O2n2001000000120000000W0X1:XC9P4P5O2n10110100020020100101P3O1POPKPGPHP<P>P?P1PLM90eW4W3W0X1:W:X2;X;6P5P4EBW2W1X<2XB2XA2X>2X@8W?X62X52X72o"). Qed.

Lemma rwc_eq : forall m A A' cs, rw_cells usegs m A cs -> A = A' -> rw_cells usegs m A' cs.
Proof.
ltac2:(KReplay.run1 (kr_t_F_vfprintf ()) [] "h02A'h11Ah21Hh32H0h42csh51mp;1p;4p;3p;6g0000j10Tg000Uj13Tg0013j12Tg001Vj14Tg007Dj17Tg012Qj41Tg00D`j36Tg013Gj65Tg00hW#0#0#0R0#0#0#0#3#2%30#2#4[g00a_R0g013c#7g00b[R1f3R2f2R3f0R4C1A6023P0f4P1f6P4P2C1X00f1P2P4E5W3W2W4X00W1W5o"). Qed.
Ltac piece H := eapply rwc_eq; [exact H | cbn [cells_size csize Nat.add app]; lia].

Definition VF_FRAME : Z := 368.

