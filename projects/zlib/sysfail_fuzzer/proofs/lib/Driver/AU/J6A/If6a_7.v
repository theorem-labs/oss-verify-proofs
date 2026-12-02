(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate If6a_7 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/If6_5.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import If6a_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import If6a_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import If6a_4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import If6a_4Wk.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state} {c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall} {r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.iff_pre OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.ROD6a_LO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.ROD6a_HI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_of s c r).
Local Notation IN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input c)).
Local Notation ON := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_outbuf c)).
Local Notation WN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s)).
Local Notation LC := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lencode s)).
Local Notation DC := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s)).
Local Notation LCN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lencode s)).
Local Notation DCN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.ffshA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mem sp ZP S I0 P0 WB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_outbuf c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a.
Let Hret := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_ret C.
Let Hzin := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_zs_in C. Let Hzain := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_zs_ain C. Let Hzout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_zs_out C. Let Hzaout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_zs_aout C. Let Hzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_zs_state C.
Let Hsc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_scalars C. Let Hcodes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_codes C. Let Hcodes_b := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_codes_b C.
Let Hwin := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_win C. Let Hwin_b := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_win_b C. Let Hinp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_in C. Let Hinp_b := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_in_b C.
Let Hout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_out C. Let Hout_b := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_out_b C. Let Hrod := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_rod C.
Let Hsp0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= sp := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_sp C). Let Hsp1 : sp + 272 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_ZP C).
Let HS0 : 0 < S := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_S C).
Let HI0 : 0 <= I0 := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_WB C)).
Let Hd_spZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_spZ C. Let Hd_spS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_spS C. Let Hd_spI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_spI C. Let Hd_spP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_spP C. Let Hd_spW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_spW C.
Let Hd_PZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_PZ C. Let Hd_PS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_PS C. Let Hd_PI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_PI C. Let Hd_PW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_PW C.
Let Hd_ZS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_ZS C. Let Hd_ZI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_ZI C. Let Hd_ZW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_ZW C. Let Hd_SI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_SI C. Let Hd_SW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_SW C.
Let Hmap_sp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_map_sp C. Let Hmap_P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_map_P C. Let Hmap_Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_map_Z C. Let Hmap_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_map_S C.
Let Hnin0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_in c := proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_in C)). Let Hnin1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_in c <= IN := proj2 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_in C)).
Let Hain0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_in c := proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_in C)). Let Hain1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_in c < 2 ^ 32 := proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_in C)).
Let Hnout0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out c := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_out C). Let Haout0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_out c := proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_out C)).
Let Hroom : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out c + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_out c <= ON := proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_out C)).
Let Hbeg0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_out c := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_start C). Let Hbeg1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_out c <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_start C).
Let HON : ON < 2 ^ 32 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_room C.
Let Hhold0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_hold s := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_hold C). Let Hhold1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_hold s < 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_bits s := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_hold C).
Let Hbits0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_bits s := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_bits C). Let Hbits1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_bits s < 64 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_bits C).
Let Hwsize0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize s := proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_w C)). Let Hwsize1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize s < 2 ^ 31 := proj2 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_w C)).
Let Hwhave0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave s := proj1 (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_w C))). Let Hwhave1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_w C))).
Let Hwnext0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wnext s := proj1 (proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_w C))). Let Hwnext1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_w C))).
Let Hlenbits0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lenbits s := proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_lb C)). Let Hlenbits1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lenbits s <= 15 := proj2 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_lb C)).
Let Hdistbits0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distbits s := proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_lb C)). Let Hdistbits1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distbits s <= 15 := proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_lb C)).
Let Hsane0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_sane s := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_sane C). Let Hsane1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_sane s < 2 ^ 31 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_sane C).
Let Hlmask0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_lmask X := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_lmask_range C). Let Hlmask1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_lmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_lmask_range C).
Let Hdmask0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_dmask X := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_dmask_range C). Let Hdmask1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_dmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_dmask_range C).
Let Hlast0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_last X := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_last_range C). Let Hlast1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_last X <= IN + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_last_range C).
Let Hend0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_end X := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_end_range C). Let Hend1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_end X <= ON + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_end_range C).
Let Hxbeg0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_beg X := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_beg_range C). Let Hxbeg1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.dc_bounds C)).
Let Hhold64 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_hold s < 2 ^ 64 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lenbits s := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.lenbits_pow C). Let Hpow_lb1 : 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lenbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distbits s := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.distbits_pow C). Let Hpow_db1 : 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.distbits_pow C).
Let Hlmask_eq : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_lmask X = 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lenbits s - 1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_lmask_eq C. Let Hdmask_eq : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_dmask X = 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distbits s - 1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_dmask_eq C.
Let Hbeg_eq : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_beg X = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out c - (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_out c) := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ffx_beg_eq C.
Let HalZ : ZP mod 8 = 0 := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_align C). Let HalS : S mod 8 = 0 := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_align C).
Let HI17 : 0 < I0 := proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_hi C).
Let Hrng_f := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?i = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?i = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | idtac]
  end.
Local Ltac kra_destr HK :=
  destruct HK as (K2 & K20 & K12 & K22 & K18 & K16 & K17 & K27 & K31 & K21 & K23 & K1 & K8 & K9).
 
Local Ltac shf SV m ob HM :=
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).

 
Local Ltac ct0fin := first [ assumption | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_lencode C) | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S cp i 0); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S cp i 1); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S cp i 2); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S cp i 3); ct0fin] ].

Local Notation KRa := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_1.KREGSa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lenbits s) LC DC).
Local Notation MEMIa := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMINV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mem sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_outbuf c)) ZP S P0).

Local Notation KC := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_3.KCa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K20 & K12 & K22 & K18 & K16 & K17 & K27 & K31 & K21 & K23 & K1 & K8 & K9).

Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.
Local Ltac slow1 x k E Ha := first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.addr_slow1 x k ltac:(lia) Ha E) | pose proof I ].
Local Ltac post_bnd := first [ lia | rewrite ?Z.mod_small by lia; lia | mlia ].
Local Ltac frs Hr := first [ reflexivity | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.



Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := symex_cbn; symex_auto.
 
Local Ltac wtripW_fin R HR Hfr Hms HK' :=
  lazymatch goal with
  | |- exists R0, _ =>
      exists R; split; [exact Hms|];
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_3.KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      repeat lazymatch goal with
        | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia; lia|]
        | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R ?q = _ => let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia; lia
        | |- forall q, _ => fr_weak Hfr
        end
  | |- ?G => idtac "WTRIPW-LEFT" G
  end.






Lemma blk_W1ha : forall SV m ob opw len o regs,
  KC regs -> MEMIa SV m ob -> In (136, 8%nat, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wsize X) SV -> In (32, 8%nat, WB) SV -> 0 < WB ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw opw -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw o ->
  0 < opw -> opw <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wsize X -> opw < 2 ^ 17 -> 0 <= len < 2 ^ 17 -> 0 <= o < 2 ^ 63 ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0x98c)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if opw <? len then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0x9cc)) : word) else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xaf0)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wsize X - opw))
   /\ (opw < len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wsize X - opw)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw o /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (len - opw))
   /\ (len <= opw -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw len)
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [5; 10; 11; 15; 24]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  intros SV m ob opw len o regs HK HM H136 H32 HWB H28 H15 H19 Hop0 Hop1 Hop2 Hlen Ho.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H136) as S136. unfold cell in S136.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H32) as S32. unfold cell in S32.
  cbn [x_wsize ffx_of] in *.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.ltb_spec opw len) as [Hl|Hg].
  2: symex_open s6a_segs fastCa 30%nat [false; false; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(28, EVar 32%nat); (15, EVar 33%nat); (19, EVar 34%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^31); (38%nat, 2^63)] NoRegions
        [opw; len; o; ZP + 8; sp; is_wsize s; WB] NoVals F0 F0'
        (mkst regs ((waddr! (AddrAUS.f_inflate_fast + 0x98c)) : word) m s6a_rom) R HR Hfr Hms.
  6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
  1: symex_open s6a_segs fastCa 30%nat [false; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(28, EVar 32%nat); (15, EVar 33%nat); (19, EVar 34%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^31); (38%nat, 2^63)] NoRegions
        [opw; len; o; ZP + 8; sp; is_wsize s; WB] NoVals F0 F0'
        (mkst regs ((waddr! (AddrAUS.f_inflate_fast + 0x98c)) : word) m s6a_rom) R HR Hfr Hms.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: try side. all: try ub_nullkeep. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "W1HA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (24%bv : reg) as A24.
  all: split; [rewrite A24; f_equal; first [ post_bnd ]|].
  all: split; [intros Hc; first [lia |
         symex_reg HR (5%bv : reg) as A5; symex_reg HR (11%bv : reg) as A11; symex_reg HR (15%bv : reg) as A15;
         split; [rewrite A5; f_equal; first [ post_bnd ]|];
         split; [rewrite A11; reflexivity | rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia]] |].
  all: split; [intros Hc; first [lia | rewrite (Hfr 15%bv eq_refl); exact H15] |].
  all: fr_weak Hfr.
Qed.



Lemma blk_W3ha : forall SV m ob opw len o regs,
  KC regs -> MEMIa SV m ob -> In (32, 8%nat, WB) SV -> 0 < WB ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw opw -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw o -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wnext X) ->
  0 < opw -> opw <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wnext X -> opw < 2 ^ 17 -> 0 <= len < 2 ^ 17 -> 0 <= o < 2 ^ 63 ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xa44)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if opw <? len then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xa80)) : word) else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xaf0)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wnext X - opw))
   /\ (opw < len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.x_wnext X - opw)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw o /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (len - opw))
   /\ (len <= opw -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw len)
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [5; 10; 11; 15; 24]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  intros SV m ob opw len o regs HK HM H32 HWB H28 H15 H19 H14 Hop0 Hop1 Hop2 Hlen Ho.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H32) as S32. unfold cell in S32.
  cbn [x_wnext ffx_of] in *.
  pose proof HK as HK'. kca_destr HK. clear_layout. clear HM.
  destruct (Z.ltb_spec opw len) as [Hl|Hg].
  2: symex_open s6a_segs fastCa 30%nat [false; false; true] [RVal (EVar 37%nat)]
        [(28, EVar 32%nat); (15, EVar 33%nat); (19, EVar 34%nat); (14, EVar 35%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
        [opw; len; o; is_wnext s; sp; WB] NoVals F0 F0'
        (mkst regs ((waddr! (AddrAUS.f_inflate_fast + 0xa44)) : word) m s6a_rom) R HR Hfr Hms.
  6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
  1: symex_open s6a_segs fastCa 30%nat [false; false; false] [RVal (EVar 37%nat)]
        [(28, EVar 32%nat); (15, EVar 33%nat); (19, EVar 34%nat); (14, EVar 35%nat); (2, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
        [opw; len; o; is_wnext s; sp; WB] NoVals F0 F0'
        (mkst regs ((waddr! (AddrAUS.f_inflate_fast + 0xa44)) : word) m s6a_rom) R HR Hfr Hms.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: try side. all: try ub_nullkeep. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "W3HA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (24%bv : reg) as A24.
  all: split; [rewrite A24; f_equal; first [ post_bnd ]|].
  all: split; [intros Hc; first [lia |
         symex_reg HR (5%bv : reg) as A5; symex_reg HR (11%bv : reg) as A11; symex_reg HR (15%bv : reg) as A15;
         split; [rewrite A5; f_equal; first [ post_bnd ]|];
         split; [rewrite A11; reflexivity | rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia]] |].
  all: split; [intros Hc; first [lia | rewrite (Hfr 15%bv eq_refl); exact H15] |].
  all: fr_weak Hfr.
Qed.



Lemma blk_STUBa : forall m o len regs,
  KC regs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw o -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw len -> 0 <= len < 2 ^ 17 -> 0 <= o < 2 ^ 63 ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xaf0)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if len <? 3 then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xc24)) : word) else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xb10)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw o
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [6; 10]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  intros m o len regs HK H19 H15 Hlen Ho.
  pose proof HK as HK'. kca_destr HK. clear_layout.
  destruct (Z.ltb_spec len 3) as [Hl|Hg];
    [ symex s6a_segs fastCa 10%nat [true] NoReads
        [(19, EVar 32%nat); (15, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 2^17)] NoRegions
        [o; len] NoVals F0 F0'
        (mkst regs ((waddr! (AddrAUS.f_inflate_fast + 0xaf0)) : word) m s6a_rom) R HR Hfr Hms
    | symex s6a_segs fastCa 10%nat [false] NoReads
        [(19, EVar 32%nat); (15, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 2^17)] NoRegions
        [o; len] NoVals F0 F0'
        (mkst regs ((waddr! (AddrAUS.f_inflate_fast + 0xaf0)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "STUBA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (6%bv : reg) as A6.
  all: split; [rewrite A6; reflexivity|]. all: fr_weak Hfr.
Qed.



Lemma blk_WJa : forall m opw len o dist regs,
  KC regs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (len - opw) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + o) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + o) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dist ->
  0 <= opw <= len -> len < 2 ^ 17 -> 1 <= dist <= o -> dist < 2 ^ 17 -> o < 2 ^ 32 ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xb00)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if len - opw <? 3 then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xc24)) : word) else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xb10)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + o - dist)
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [10; 24]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  intros m opw len o dist regs HK H15 H7 H6 H30 Hop Hlen Hd Hd17 Ho.
  pose proof HK as HK'. kca_destr HK. clear_layout.
  destruct (Z.ltb_spec (len - opw) 3) as [Hl|Hg];
    [ symex s6a_segs fastCa 10%nat [false; true] NoReads
        [(15, EVar 32%nat); (7, EAdd (EVar 34%nat) (EVar 35%nat)); (6, EAdd (EVar 34%nat) (EVar 35%nat)); (30, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17)] NoRegions
        [len - opw; opw; P0; o; dist] NoVals F0 F0'
        (mkst regs ((waddr! (AddrAUS.f_inflate_fast + 0xb00)) : word) m s6a_rom) R HR Hfr Hms
    | symex s6a_segs fastCa 10%nat [false; false] NoReads
        [(15, EVar 32%nat); (7, EAdd (EVar 34%nat) (EVar 35%nat)); (6, EAdd (EVar 34%nat) (EVar 35%nat)); (30, EVar 36%nat)]
        [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17)] NoRegions
        [len - opw; opw; P0; o; dist] NoVals F0 F0'
        (mkst regs ((waddr! (AddrAUS.f_inflate_fast + 0xb00)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: try (rewrite ?szwrap32_small by lia; lia). all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WJA-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (24%bv : reg) as A24.
  all: split; [rewrite A24; f_equal; post_bnd|]. all: fr_weak Hfr.
Qed.



Definition wtripW_stmt (hd : word) : Prop :=
  forall SV m ob w i k regs,
    KC regs -> MEMIa SV m ob ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
    1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON ->
    exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs hd m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if k =? 1 then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xb00)) : word) else hd)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i)) (Z_to_le_bytes 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w))) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
     /\ KC R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1)
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k - 1)
     /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14; 19; 24; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs q).

Local Ltac wtripW_tac R HR Hfr Hms :=
  let HK' := fresh "HK'" in
  intros SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMI_win C SV m ob HM) as Hwin_m; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_win_b C) as Hwb;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMI_map_P SV m ob HM) as WP; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_PW C) as HdPW;
  destruct (Hwb w ltac:(lia)) as [Hv0 Hv1]; assert (HWB : 0 < WB) by (apply HWpos; lia);
  pose proof HK as HK'; kca_destr HK; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_4Wk.sh_bounds A) as (HZb & HSb & HIb & HPb & HWb);
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD);
  specialize (ShP ltac:(lia)); specialize (ShW ltac:(lia)); clear_layout;
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.sh_byte OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m WB WN (WB + w) ShW ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1);
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.sh_byte OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m P0 ON (P0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2);
  destruct (Z.eqb_spec k 1) as [Kk1|Kk1];
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (WB + w) k1 E1 Ha1; slow1 (P0 + i) k2 E2 Ha2;
    let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end;
  try side; try post_bnd; guards;
  lazymatch goal with
  | |- exists R0, _ =>
      exists R; split; [exact Hms|];
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_3.KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      repeat lazymatch goal with
        | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia; lia|]
        | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R ?q = _ => let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia; lia
        | |- forall q, _ => fr_weak Hfr
        end
  | |- ?G => idtac "WTRIPW-LEFT" G
  end.

  Local Lemma wtripW_8b8_k1 :
  forall SV m ob w i k regs,
    KC regs -> MEMIa SV m ob ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
    1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON -> k = 1 ->
    exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0x9cc)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if k =? 1 then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xb00)) : word) else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0x9cc)) : word))
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i)) (Z_to_le_bytes 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w))) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
     /\ KC R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1)
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k - 1)
     /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14; 19; 24; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs q).
Proof.
  intros SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi Kk.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMI_win C SV m ob HM) as Hwin_m.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_win_b C) as Hwb.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMI_map_P SV m ob HM) as WP.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_PW C) as HdPW.
  destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  assert (HWB : 0 < WB) by (apply HWpos; lia).
  pose proof HK as HK'.
  kca_destr HK.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_4Wk.sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).
  specialize (ShP ltac:(lia)).
  specialize (ShW ltac:(lia)).
  clear_layout.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.sh_byte OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m WB WN (WB + w) ShW ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.sh_byte OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m P0 ON (P0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k 1) as [Kk1|Kk1]; [ | exfalso; exact (Kk1 Kk) ]; clear Kk;
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (WB + w) k1 E1 Ha1; slow1 (P0 + i) k2 E2 Ha2.
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  8: ob_sok. 7: ob_fb. 6: ob_vb. 5: ob_pins. 4: ob_sc.
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  7: ob_sok. 6: ob_fb. 5: ob_vb. 4: ob_pins. 3: ob_sc.
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  16: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  15: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  14: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  13: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  12: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  11: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  10: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  9: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  8: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  7: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  6: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  5: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  4: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  3: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  2: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  1: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  all: wtripW_fin R HR Hfr Hms HK'.
Qed.
  Local Lemma wtripW_8b8_kn :
  forall SV m ob w i k regs,
    KC regs -> MEMIa SV m ob ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
    1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON -> k <> 1 ->
    exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0x9cc)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if k =? 1 then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xb00)) : word) else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0x9cc)) : word))
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i)) (Z_to_le_bytes 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w))) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
     /\ KC R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1)
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k - 1)
     /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14; 19; 24; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs q).
Proof.
  intros SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi Kk.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMI_win C SV m ob HM) as Hwin_m.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_win_b C) as Hwb.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMI_map_P SV m ob HM) as WP.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_PW C) as HdPW.
  destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  assert (HWB : 0 < WB) by (apply HWpos; lia).
  pose proof HK as HK'.
  kca_destr HK.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_4Wk.sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).
  specialize (ShP ltac:(lia)).
  specialize (ShW ltac:(lia)).
  clear_layout.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.sh_byte OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m WB WN (WB + w) ShW ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.sh_byte OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m P0 ON (P0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k 1) as [Kk1|Kk1]; [ exfalso; exact (Kk Kk1) | ]; clear Kk;
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (WB + w) k1 E1 Ha1; slow1 (P0 + i) k2 E2 Ha2.
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  8: ob_sok. 7: ob_fb. 6: ob_vb. 5: ob_pins. 4: ob_sc.
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  7: ob_sok. 6: ob_fb. 5: ob_vb. 4: ob_pins. 3: ob_sc.
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  16: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  15: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  14: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  13: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  12: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  11: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  10: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  9: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  8: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  7: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  6: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  5: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  4: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  3: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  2: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  1: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  all: wtripW_fin R HR Hfr Hms HK'.
Qed.
Lemma wtripW_8b8 : wtripW_stmt ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0x9cc)) : word).
Proof. unfold wtripW_stmt.
  intros SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi.
  destruct (Z.eq_dec k 1) as [Kk|Kk].
  - exact (wtripW_8b8_k1 SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi Kk).
  - exact (wtripW_8b8_kn SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi Kk).
Qed.
  Local Lemma wtripW_950_k1 :
  forall SV m ob w i k regs,
    KC regs -> MEMIa SV m ob ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
    1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON -> k = 1 ->
    exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xa80)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if k =? 1 then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xb00)) : word) else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xa80)) : word))
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i)) (Z_to_le_bytes 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w))) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
     /\ KC R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1)
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k - 1)
     /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14; 19; 24; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs q).
Proof.
  intros SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi Kk.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMI_win C SV m ob HM) as Hwin_m.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_win_b C) as Hwb.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMI_map_P SV m ob HM) as WP.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_PW C) as HdPW.
  destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  assert (HWB : 0 < WB) by (apply HWpos; lia).
  pose proof HK as HK'.
  kca_destr HK.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_4Wk.sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).
  specialize (ShP ltac:(lia)).
  specialize (ShW ltac:(lia)).
  clear_layout.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.sh_byte OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m WB WN (WB + w) ShW ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.sh_byte OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m P0 ON (P0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k 1) as [Kk1|Kk1]; [ | exfalso; exact (Kk1 Kk) ]; clear Kk;
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (WB + w) k1 E1 Ha1; slow1 (P0 + i) k2 E2 Ha2.
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  8: ob_sok. 7: ob_fb. 6: ob_vb. 5: ob_pins. 4: ob_sc.
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  7: ob_sok. 6: ob_fb. 5: ob_vb. 4: ob_pins. 3: ob_sc.
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  16: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  15: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  14: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  13: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  12: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  11: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  10: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  9: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  8: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  7: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  6: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  5: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  4: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  3: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  2: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  1: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  all: wtripW_fin R HR Hfr Hms HK'.
Qed.
  Local Lemma wtripW_950_kn :
  forall SV m ob w i k regs,
    KC regs -> MEMIa SV m ob ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
    1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON -> k <> 1 ->
    exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xa80)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if k =? 1 then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xb00)) : word) else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xa80)) : word))
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i)) (Z_to_le_bytes 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w))) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
     /\ KC R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1)
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k - 1)
     /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14; 19; 24; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs q).
Proof.
  intros SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi Kk.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMI_win C SV m ob HM) as Hwin_m.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_win_b C) as Hwb.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMI_map_P SV m ob HM) as WP.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.ifp_d_PW C) as HdPW.
  destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  assert (HWB : 0 < WB) by (apply HWpos; lia).
  pose proof HK as HK'.
  kca_destr HK.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_4Wk.sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).
  specialize (ShP ltac:(lia)).
  specialize (ShW ltac:(lia)).
  clear_layout.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.sh_byte OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m WB WN (WB + w) ShW ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.sh_byte OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m P0 ON (P0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k 1) as [Kk1|Kk1]; [ exfalso; exact (Kk Kk1) | ]; clear Kk;
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (WB + w) k1 E1 Ha1; slow1 (P0 + i) k2 E2 Ha2.
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  8: ob_sok. 7: ob_fb. 6: ob_vb. 5: ob_pins. 4: ob_sc.
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  7: ob_sok. 6: ob_fb. 5: ob_vb. 4: ob_pins. 3: ob_sc.
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    lazymatch goal with |- exists R0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps _ ?st _ /\ _ =>
      symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat)]
        [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat)); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat));
         (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
        [WB; w; P0; i; k; k1; k2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) w] NoVals F0 F0' st R HR Hfr Hms end).
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  16: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  15: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  14: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  13: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  12: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  11: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  10: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  9: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  8: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  7: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  6: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  5: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  4: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  3: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  2: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  1: lazymatch goal with |- @ex _ _ => idtac | |- _ => (try side); (try post_bnd); (guards) end.
  all: wtripW_fin R HR Hfr Hms HK'.
Qed.
Lemma wtripW_950 : wtripW_stmt ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xa80)) : word).
Proof. unfold wtripW_stmt.
  intros SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi.
  destruct (Z.eq_dec k 1) as [Kk|Kk].
  - exact (wtripW_950_k1 SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi Kk).
  - exact (wtripW_950_kn SV m ob w i k regs HK HM H24 H5 H11 H19 H28 Hk Hw Hi Kk).
Qed.

 
Lemma wlegW_loop : forall hd, wtripW_stmt hd -> forall k SV m ob w i regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + i) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.of_nat k) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 17 -> 0 <= w -> w + Z.of_nat k <= WN -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs hd m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0xb00)) : word) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.InffastModel.cblit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window s) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.FWin w) ob i k)
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + (i + Z.of_nat k)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + (i + Z.of_nat k)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + (i + Z.of_nat k))
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (WB + w + Z.of_nat k)
   /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14; 19; 24; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs q).
Proof.
  intros hd TRIP. induction k as [|k IH]; intros SV m ob w i regs HK HM H24 H5 H11 H19 H28 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  pose proof (ifp_win_b C) as Hwb. destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  destruct (TRIP SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H24 H5 H11 H19 H28 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & HK1 & A24 & A5 & A11 & A19 & A7 & A6 & A28 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get (is_window s) w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit fval from_succ]; exact HM1|].
    split; [rewrite A19; f_equal; lia|]. split; [rewrite A7; f_equal; lia|]. split; [rewrite A6; f_equal; lia|].
    split; [rewrite A24; f_equal; lia| exact Hfr1].
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A24; f_equal; lia) ltac:(rewrite A5; f_equal; lia)
                 ltac:(rewrite A11; f_equal; lia) ltac:(rewrite A19; f_equal; lia) ltac:(rewrite A28; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B19 & B7 & B6 & B24 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit fval from_succ]; exact HM2|].
    split; [rewrite B19; f_equal; lia|]. split; [rewrite B7; f_equal; lia|]. split; [rewrite B6; f_equal; lia|].
    split; [rewrite B24; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
