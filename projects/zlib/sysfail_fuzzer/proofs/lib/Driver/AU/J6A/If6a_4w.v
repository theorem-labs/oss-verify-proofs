(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAStr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require If6_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require If6_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require If6_4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import MsgA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import If6a_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import If6a_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import If6a_4.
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
Local Ltac guards_a := lazymatch goal with | |- @ex _ _ => fail | |- _ => brc end.
Local Ltac guards_b := lazymatch goal with | |- @ex _ _ => fail | |- _ => mlia end.
Local Ltac guards_c := lazymatch goal with | |- @ex _ _ => fail | |- _ => progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia end.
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
Local Ltac ct0_0 cp i := solve [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S cp i 0); ct0fin].
Local Ltac ct0_1 cp i := solve [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S cp i 1); ct0fin].
Local Ltac ct0_2 cp i := solve [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S cp i 2); ct0fin].
Local Ltac ct0_3 cp i := solve [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.IfSpec6a.DFIX6a S cp i 3); ct0fin].

Local Notation KRa := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_1.KREGSa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lenbits s) LC DC).
Local Notation MEMIa := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InffastCtxa.MEMINV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mem sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_outbuf c)) ZP S P0).

Local Notation KC := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.If6a_3.KCa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K20 & K12 & K22 & K18 & K16 & K17 & K27 & K31 & K21 & K23 & K1 & K8 & K9).

 
Lemma sh_bounds : ZP + 112 <= 2 ^ 60 /\ S + 7176 <= 2 ^ 60 /\ I0 + IN <= 2 ^ 60 /\ P0 + ON <= 2 ^ 60 /\ WB + WN <= 2 ^ 60.
Proof.
  pose proof Hrng_Z as A1. pose proof Hrng_S as A2. pose proof Hrng_I as A3. pose proof Hrng_P as A4. pose proof Hrng_W as A5.
  unfold amem_rng, SHB, HIGHMEM_LO in A1, A2, A3, A4, A5. change (2 ^ 47) with 140737488355328 in *. lia.
Qed.



Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.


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
Local Ltac ob_vb_a := cbn [vb_goals]; repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac ob_vb_b := symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.

Lemma blk_DXa_2n : forall SV m ob didx hold bits fin regs,
  KC regs -> MEMIa SV m ob -> 0 <= didx < DCN ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (DC + 4 * didx) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s) didx)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hold -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (I0 + fin) ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> 0 <= fin <= IN ->
  (bits < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s) didx) mod 2 ^ 4 -> fin + 1 <= IN) ->
  (bits + 8 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s) didx) mod 2 ^ 4 -> fin + 2 <= IN) ->
  bits + 8 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s) didx) mod 2 ^ 4 ->
  (forall bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((I0 + fin) / 2 ^ 3 + 2147450880)) 1 = Some bs -> bytes_le_to_Z bs <> 0) ->
  let '(fin', hold', bits') := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.If6_4.dpull (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input c) fin hold bits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s) didx) mod 2 ^ 4) in
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.msteps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0x640)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast + 0x6c0)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ KC R
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s) didx) mod 2 ^ 4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hold'
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 30 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_val (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s) didx)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (I0 + fin')
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [5; 6; 10; 11; 13; 14; 25; 26; 30]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r)
   /\ 0 <= hold' < 2 ^ bits' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s) didx) mod 2 ^ 4 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob didx hold bits fin regs HK HM Hdidx H11 H13 H22 H23 H14 Hbits Hhold Hfin Hin1 Hin2 Hcase Hk1case.
  pose proof (distcode_cellsA C m (MEMI_FINV _ m ob HM)) as Htab.
  set (here := code_at s (is_distcode s) didx) in *. set (op := code_op here) in *.
  pose proof (ctab_read_val s6a_segs m DC DCN (code_at s (is_distcode s)) didx (DC + 4 * didx + 2) Htab Hdidx ltac:(lia)) as RDval.
  pose proof (code_op_range here) as Hop. pose proof (code_val_range here) as Hval.
  pose proof (MEMI_in C _ m ob HM) as Hin_m. pose proof Hinp_b as Hinb.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  set (e := op mod 2 ^ 4) in *.
  assert (He : 0 <= e < 16) by (subst e; apply Z.mod_pos_bound; lia).
  assert (He15 : Z.land op 15 = e) by (subst e; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0.
  pose proof Hd_spI as HdspI. unfold sep in HdspI.
  pose proof sh_bounds as (HZb & HSb & HIb & HPb & HWb).
  assert (HP1' : P0 + x_beg X < 2 ^ 63) by lia.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K20.
  shf SV m ob HM. clear_layout. clear HM Htab. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.If6_4.dpull.
  destruct (Z.ltb_spec bits e) as [Hbe|Hbe].
  - specialize (Hin1 Hbe). destruct (Hinb fin ltac:(lia)) as [Hv0 Hv1]. specialize (ShI ltac:(lia)).
    pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 15) with 32768 in Hpb.
    assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits)
      by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
    pose proof (pull1_lt hold bits (arr_get (ic_input c) fin) Hhold ltac:(lia) ltac:(lia)) as Hh1.
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)) as Hpb0.
    destruct (sh_byte s6a_segs m I0 IN (I0 + fin) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
    assert (K1v : k1 <> 0) by (destruct RK1 as (bs & Hb & Hv); rewrite <- Hv; exact (Hk1case bs Hb)).
    destruct (Z.ltb_spec (bits + 8) e) as [Hbe8|Hbe8].
    + specialize (Hin2 Hbe8). destruct (Hinb (fin + 1) ltac:(lia)) as [Hv10 Hv11].
      assert (Z1 : zalu ALU_SLL (arr_get (ic_input c) (fin + 1)) (bits + 8) = arr_get (ic_input c) (fin + 1) * 2 ^ (bits + 8))
        by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
      pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia)) as Hh2.
      pose proof (Z.pow_le_mono_r 2 (bits + 16) 63 ltac:(lia) ltac:(lia)) as Hh2'. change (2 ^ 63) with 9223372036854775808 in Hh2'.
      pose proof (Z.pow_pos_nonneg 2 (bits + 8) ltac:(lia) ltac:(lia)) as Hpb8.
      destruct (sh_byte s6a_segs m I0 IN (I0 + (fin + 1)) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
      replace (I0 + (fin + 1)) with (I0 + fin + 1) in RK2, Ha2 by lia.
      destruct (Z.eqb_spec k1 0) as [E1|E1]; [exfalso; exact (K1v E1) |].
      destruct (Z.eqb_spec k2 0) as [E2|E2];
        [ pose proof (addr_slow1 (I0 + fin) k1 ltac:(lia) Ha1 E1) as SL1; pose proof I as SL2
        | pose proof (addr_slow1 (I0 + fin) k1 ltac:(lia) Ha1 E1) as SL1; pose proof (addr_slow1 (I0 + fin + 1) k2 ltac:(lia) Ha2 E2) as SL2 ].
        2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symex_open s6a_segs fastCa 60%nat ([false; false; false] ++ d1 ++ [false; false] ++ d2)
          [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
          [(27, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (14, EVar 34%nat); (25, EVar 35%nat); (26, EVar 36%nat);
           (13, EAdd (EVar 37%nat) (EVar 38%nat)); (20, ELit 2147450880); (31, ELit (-1)); (21, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 32768); (36%nat, 16); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
           (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 8); (45%nat, 256); (46%nat, 8); (47%nat, 256)] NoRegions
          [DC; didx; op; hold; bits; I0; fin; code_val here; shadow_of ZP; sp; P0 + x_beg X; S + 7160; k1; arr_get (ic_input c) fin;
           k2; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
          (mkst regs ((waddr! (AddrAUS.f_inflate_fast + 0x640)) : word) m s6a_rom) R HR Hfr Hms).
        6: ob_sok_a.
        10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b.
        5: ob_fb.
        4: ob_vb_a.
        35: ob_vb_b. 34: ob_vb_b. 33: ob_vb_b. 32: ob_vb_b. 31: ob_vb_b. 30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b.
        27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b.
        19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b.
        11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b.
        3: ob_pins.
        2: ob_sc_a.
        16: symex_cbn. 16: assert (PGTAG : True) by exact I.
        16: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        16: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        16: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 16: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        16: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 16: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        16: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 16: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        16: try (assert_succeeds (clear PGTAG); solve [ lia ]). 16: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 16: try (clear PGTAG).
        15: symex_cbn. 15: assert (PGTAG : True) by exact I.
        15: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        15: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        15: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 15: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        15: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 15: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        15: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 15: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        15: try (assert_succeeds (clear PGTAG); solve [ lia ]). 15: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 15: try (clear PGTAG).
        14: symex_cbn. 14: assert (PGTAG : True) by exact I.
        14: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        14: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        14: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 14: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        14: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 14: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        14: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 14: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        14: try (assert_succeeds (clear PGTAG); solve [ lia ]). 14: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 14: try (clear PGTAG).
        13: symex_cbn. 13: assert (PGTAG : True) by exact I.
        13: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        13: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        13: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 13: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        13: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 13: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        13: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 13: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        13: try (assert_succeeds (clear PGTAG); solve [ lia ]). 13: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 13: try (clear PGTAG).
        12: symex_cbn. 12: assert (PGTAG : True) by exact I.
        12: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        12: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        12: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 12: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        12: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 12: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        12: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 12: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        12: try (assert_succeeds (clear PGTAG); solve [ lia ]). 12: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 12: try (clear PGTAG).
        11: symex_cbn. 11: assert (PGTAG : True) by exact I.
        11: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        11: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        11: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 11: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        11: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 11: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        11: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 11: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        11: try (assert_succeeds (clear PGTAG); solve [ lia ]). 11: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 11: try (clear PGTAG).
        10: symex_cbn. 10: assert (PGTAG : True) by exact I.
        10: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        10: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        10: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 10: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        10: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 10: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        10: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 10: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        10: try (assert_succeeds (clear PGTAG); solve [ lia ]). 10: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 10: try (clear PGTAG).
        9: symex_cbn. 9: assert (PGTAG : True) by exact I.
        9: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        9: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        9: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 9: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        9: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 9: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        9: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 9: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        9: try (assert_succeeds (clear PGTAG); solve [ lia ]). 9: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 9: try (clear PGTAG).
        8: symex_cbn. 8: assert (PGTAG : True) by exact I.
        8: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        8: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        8: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 8: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        8: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 8: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        8: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 8: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        8: try (assert_succeeds (clear PGTAG); solve [ lia ]). 8: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 8: try (clear PGTAG).
        7: symex_cbn. 7: assert (PGTAG : True) by exact I.
        7: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        7: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        7: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 7: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        7: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 7: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        7: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 7: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        7: try (assert_succeeds (clear PGTAG); solve [ lia ]). 7: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 7: try (clear PGTAG).
        6: symex_cbn. 6: assert (PGTAG : True) by exact I.
        6: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        6: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        6: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 6: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        6: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 6: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        6: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 6: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        6: try (assert_succeeds (clear PGTAG); solve [ lia ]). 6: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 6: try (clear PGTAG).
        5: symex_cbn. 5: assert (PGTAG : True) by exact I.
        5: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        5: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        5: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 5: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        5: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 5: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        5: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 5: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        5: try (assert_succeeds (clear PGTAG); solve [ lia ]). 5: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 5: try (clear PGTAG).
        4: symex_cbn. 4: assert (PGTAG : True) by exact I.
        4: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        4: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        4: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 4: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        4: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 4: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        4: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 4: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        4: try (assert_succeeds (clear PGTAG); solve [ lia ]). 4: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 4: try (clear PGTAG).
        3: symex_cbn. 3: assert (PGTAG : True) by exact I.
        3: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        3: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        3: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 3: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        3: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 3: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        3: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 3: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        3: try (assert_succeeds (clear PGTAG); solve [ lia ]). 3: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 3: try (clear PGTAG).
        2: symex_cbn. 2: assert (PGTAG : True) by exact I.
        2: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        2: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        2: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 2: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        2: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 2: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        2: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 2: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        2: try (assert_succeeds (clear PGTAG); solve [ lia ]). 2: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 2: try (clear PGTAG).
        1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symex_open s6a_segs fastCa 60%nat ([false; false; false] ++ d1 ++ [false; false] ++ d2)
          [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
          [(27, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (14, EVar 34%nat); (25, EVar 35%nat); (26, EVar 36%nat);
           (13, EAdd (EVar 37%nat) (EVar 38%nat)); (20, ELit 2147450880); (31, ELit (-1)); (21, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 32768); (36%nat, 16); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
           (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 8); (45%nat, 256); (46%nat, 8); (47%nat, 256)] NoRegions
          [DC; didx; op; hold; bits; I0; fin; code_val here; shadow_of ZP; sp; P0 + x_beg X; S + 7160; k1; arr_get (ic_input c) fin;
           k2; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
          (mkst regs ((waddr! (AddrAUS.f_inflate_fast + 0x640)) : word) m s6a_rom) R HR Hfr Hms).
        5: ob_sok_a.
        9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
        4: ob_fb.
        3: ob_vb_a.
        34: ob_vb_b. 33: ob_vb_b. 32: ob_vb_b. 31: ob_vb_b. 30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b.
        26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b.
        18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b.
        10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
        2: ob_pins.
        1: ob_sc_a.
        14: symex_cbn. 14: assert (PGTAG : True) by exact I.
        14: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        14: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        14: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 14: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        14: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 14: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        14: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 14: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        14: try (assert_succeeds (clear PGTAG); solve [ lia ]). 14: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 14: try (clear PGTAG).
        13: symex_cbn. 13: assert (PGTAG : True) by exact I.
        13: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        13: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        13: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 13: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        13: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 13: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        13: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 13: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        13: try (assert_succeeds (clear PGTAG); solve [ lia ]). 13: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 13: try (clear PGTAG).
        12: symex_cbn. 12: assert (PGTAG : True) by exact I.
        12: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        12: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        12: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 12: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        12: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 12: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        12: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 12: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        12: try (assert_succeeds (clear PGTAG); solve [ lia ]). 12: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 12: try (clear PGTAG).
        11: symex_cbn. 11: assert (PGTAG : True) by exact I.
        11: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        11: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        11: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 11: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        11: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 11: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        11: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 11: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        11: try (assert_succeeds (clear PGTAG); solve [ lia ]). 11: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 11: try (clear PGTAG).
        10: symex_cbn. 10: assert (PGTAG : True) by exact I.
        10: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        10: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        10: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 10: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        10: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 10: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        10: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 10: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        10: try (assert_succeeds (clear PGTAG); solve [ lia ]). 10: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 10: try (clear PGTAG).
        9: symex_cbn. 9: assert (PGTAG : True) by exact I.
        9: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        9: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        9: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 9: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        9: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 9: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        9: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 9: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        9: try (assert_succeeds (clear PGTAG); solve [ lia ]). 9: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 9: try (clear PGTAG).
        8: symex_cbn. 8: assert (PGTAG : True) by exact I.
        8: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        8: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        8: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 8: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        8: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 8: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        8: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 8: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        8: try (assert_succeeds (clear PGTAG); solve [ lia ]). 8: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 8: try (clear PGTAG).
        7: symex_cbn. 7: assert (PGTAG : True) by exact I.
        7: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        7: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        7: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 7: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        7: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 7: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        7: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 7: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        7: try (assert_succeeds (clear PGTAG); solve [ lia ]). 7: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 7: try (clear PGTAG).
        6: symex_cbn. 6: assert (PGTAG : True) by exact I.
        6: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        6: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        6: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 6: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        6: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 6: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        6: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 6: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        6: try (assert_succeeds (clear PGTAG); solve [ lia ]). 6: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 6: try (clear PGTAG).
        5: symex_cbn. 5: assert (PGTAG : True) by exact I.
        5: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        5: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        5: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 5: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        5: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 5: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        5: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 5: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        5: try (assert_succeeds (clear PGTAG); solve [ lia ]). 5: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 5: try (clear PGTAG).
        4: symex_cbn. 4: assert (PGTAG : True) by exact I.
        4: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        4: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        4: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 4: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        4: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 4: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        4: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 4: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        4: try (assert_succeeds (clear PGTAG); solve [ lia ]). 4: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 4: try (clear PGTAG).
        3: symex_cbn. 3: assert (PGTAG : True) by exact I.
        3: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        3: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        3: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 3: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        3: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 3: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        3: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 3: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        3: try (assert_succeeds (clear PGTAG); solve [ lia ]). 3: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 3: try (clear PGTAG).
        2: symex_cbn. 2: assert (PGTAG : True) by exact I.
        2: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        2: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        2: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 2: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        2: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 2: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        2: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 2: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        2: try (assert_succeeds (clear PGTAG); solve [ lia ]). 2: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 2: try (clear PGTAG).
        1: symex_cbn. 1: assert (PGTAG : True) by exact I.
        1: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia).
        1: try (assert_succeeds (clear PGTAG); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia).
        1: try (assert_succeeds (clear PGTAG); solve [ reflexivity ]). 1: try (assert_succeeds (clear PGTAG); solve [ assumption ]).
        1: try (assert_succeeds (clear PGTAG); solve [ symex_ret_auto ]). 1: try (assert_succeeds (clear PGTAG); solve [ symex_read_auto ]).
        1: try (assert_succeeds (clear PGTAG); solve [ symex_store_auto ]). 1: try (assert_succeeds (clear PGTAG); solve [ symex_sok_auto ]).
        1: try (assert_succeeds (clear PGTAG); solve [ lia ]). 1: try (assert_succeeds (clear PGTAG); solve [ split; lia ]). 1: try (clear PGTAG).
      10: (assert (PGTAG : True) by exact I); (try side).
      10: try (assert_succeeds (clear PGTAG); (rewrite (Z.mod_small _ (2 ^ 64)) by lia)).
      10: try (assert_succeeds (clear PGTAG); (ct0_0 (is_distcode s) didx)).
      10: try (assert_succeeds (clear PGTAG); (ct0_1 (is_distcode s) didx)).
      10: try (assert_succeeds (clear PGTAG); (ct0_2 (is_distcode s) didx)).
      10: try (assert_succeeds (clear PGTAG); (ct0_3 (is_distcode s) didx)).
      10: try (assert_succeeds (clear PGTAG); sh_sep).
      10: try (assert_succeeds (clear PGTAG); (rewrite ?He15; lia)).
      10: try (assert_succeeds (clear PGTAG); (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_a ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_b ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_c ]).
      all: try (clear PGTAG).
      9: (assert (PGTAG : True) by exact I); (try side).
      9: try (assert_succeeds (clear PGTAG); (rewrite (Z.mod_small _ (2 ^ 64)) by lia)).
      9: try (assert_succeeds (clear PGTAG); (ct0_0 (is_distcode s) didx)).
      9: try (assert_succeeds (clear PGTAG); (ct0_1 (is_distcode s) didx)).
      9: try (assert_succeeds (clear PGTAG); (ct0_2 (is_distcode s) didx)).
      9: try (assert_succeeds (clear PGTAG); (ct0_3 (is_distcode s) didx)).
      9: try (assert_succeeds (clear PGTAG); sh_sep).
      9: try (assert_succeeds (clear PGTAG); (rewrite ?He15; lia)).
      9: try (assert_succeeds (clear PGTAG); (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_a ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_b ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_c ]).
      all: try (clear PGTAG).
      8: (assert (PGTAG : True) by exact I); (try side).
      8: try (assert_succeeds (clear PGTAG); (rewrite (Z.mod_small _ (2 ^ 64)) by lia)).
      8: try (assert_succeeds (clear PGTAG); (ct0_0 (is_distcode s) didx)).
      8: try (assert_succeeds (clear PGTAG); (ct0_1 (is_distcode s) didx)).
      8: try (assert_succeeds (clear PGTAG); (ct0_2 (is_distcode s) didx)).
      8: try (assert_succeeds (clear PGTAG); (ct0_3 (is_distcode s) didx)).
      8: try (assert_succeeds (clear PGTAG); sh_sep).
      8: try (assert_succeeds (clear PGTAG); (rewrite ?He15; lia)).
      8: try (assert_succeeds (clear PGTAG); (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_a ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_b ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_c ]).
      all: try (clear PGTAG).
      7: (assert (PGTAG : True) by exact I); (try side).
      7: try (assert_succeeds (clear PGTAG); (rewrite (Z.mod_small _ (2 ^ 64)) by lia)).
      7: try (assert_succeeds (clear PGTAG); (ct0_0 (is_distcode s) didx)).
      7: try (assert_succeeds (clear PGTAG); (ct0_1 (is_distcode s) didx)).
      7: try (assert_succeeds (clear PGTAG); (ct0_2 (is_distcode s) didx)).
      7: try (assert_succeeds (clear PGTAG); (ct0_3 (is_distcode s) didx)).
      7: try (assert_succeeds (clear PGTAG); sh_sep).
      7: try (assert_succeeds (clear PGTAG); (rewrite ?He15; lia)).
      7: try (assert_succeeds (clear PGTAG); (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_a ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_b ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_c ]).
      all: try (clear PGTAG).
      6: (assert (PGTAG : True) by exact I); (try side).
      6: try (assert_succeeds (clear PGTAG); (rewrite (Z.mod_small _ (2 ^ 64)) by lia)).
      6: try (assert_succeeds (clear PGTAG); (ct0_0 (is_distcode s) didx)).
      6: try (assert_succeeds (clear PGTAG); (ct0_1 (is_distcode s) didx)).
      6: try (assert_succeeds (clear PGTAG); (ct0_2 (is_distcode s) didx)).
      6: try (assert_succeeds (clear PGTAG); (ct0_3 (is_distcode s) didx)).
      6: try (assert_succeeds (clear PGTAG); sh_sep).
      6: try (assert_succeeds (clear PGTAG); (rewrite ?He15; lia)).
      6: try (assert_succeeds (clear PGTAG); (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_a ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_b ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_c ]).
      all: try (clear PGTAG).
      5: (assert (PGTAG : True) by exact I); (try side).
      5: try (assert_succeeds (clear PGTAG); (rewrite (Z.mod_small _ (2 ^ 64)) by lia)).
      5: try (assert_succeeds (clear PGTAG); (ct0_0 (is_distcode s) didx)).
      5: try (assert_succeeds (clear PGTAG); (ct0_1 (is_distcode s) didx)).
      5: try (assert_succeeds (clear PGTAG); (ct0_2 (is_distcode s) didx)).
      5: try (assert_succeeds (clear PGTAG); (ct0_3 (is_distcode s) didx)).
      5: try (assert_succeeds (clear PGTAG); sh_sep).
      5: try (assert_succeeds (clear PGTAG); (rewrite ?He15; lia)).
      5: try (assert_succeeds (clear PGTAG); (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_a ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_b ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_c ]).
      all: try (clear PGTAG).
      4: (assert (PGTAG : True) by exact I); (try side).
      4: try (assert_succeeds (clear PGTAG); (rewrite (Z.mod_small _ (2 ^ 64)) by lia)).
      4: try (assert_succeeds (clear PGTAG); (ct0_0 (is_distcode s) didx)).
      4: try (assert_succeeds (clear PGTAG); (ct0_1 (is_distcode s) didx)).
      4: try (assert_succeeds (clear PGTAG); (ct0_2 (is_distcode s) didx)).
      4: try (assert_succeeds (clear PGTAG); (ct0_3 (is_distcode s) didx)).
      4: try (assert_succeeds (clear PGTAG); sh_sep).
      4: try (assert_succeeds (clear PGTAG); (rewrite ?He15; lia)).
      4: try (assert_succeeds (clear PGTAG); (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_a ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_b ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_c ]).
      all: try (clear PGTAG).
      3: (assert (PGTAG : True) by exact I); (try side).
      3: try (assert_succeeds (clear PGTAG); (rewrite (Z.mod_small _ (2 ^ 64)) by lia)).
      3: try (assert_succeeds (clear PGTAG); (ct0_0 (is_distcode s) didx)).
      3: try (assert_succeeds (clear PGTAG); (ct0_1 (is_distcode s) didx)).
      3: try (assert_succeeds (clear PGTAG); (ct0_2 (is_distcode s) didx)).
      3: try (assert_succeeds (clear PGTAG); (ct0_3 (is_distcode s) didx)).
      3: try (assert_succeeds (clear PGTAG); sh_sep).
      3: try (assert_succeeds (clear PGTAG); (rewrite ?He15; lia)).
      3: try (assert_succeeds (clear PGTAG); (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_a ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_b ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_c ]).
      all: try (clear PGTAG).
      2: (assert (PGTAG : True) by exact I); (try side).
      2: try (assert_succeeds (clear PGTAG); (rewrite (Z.mod_small _ (2 ^ 64)) by lia)).
      2: try (assert_succeeds (clear PGTAG); (ct0_0 (is_distcode s) didx)).
      2: try (assert_succeeds (clear PGTAG); (ct0_1 (is_distcode s) didx)).
      2: try (assert_succeeds (clear PGTAG); (ct0_2 (is_distcode s) didx)).
      2: try (assert_succeeds (clear PGTAG); (ct0_3 (is_distcode s) didx)).
      2: try (assert_succeeds (clear PGTAG); sh_sep).
      2: try (assert_succeeds (clear PGTAG); (rewrite ?He15; lia)).
      2: try (assert_succeeds (clear PGTAG); (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_a ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_b ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_c ]).
      all: try (clear PGTAG).
      1: (assert (PGTAG : True) by exact I); (try side).
      1: try (assert_succeeds (clear PGTAG); (rewrite (Z.mod_small _ (2 ^ 64)) by lia)).
      1: try (assert_succeeds (clear PGTAG); (ct0_0 (is_distcode s) didx)).
      1: try (assert_succeeds (clear PGTAG); (ct0_1 (is_distcode s) didx)).
      1: try (assert_succeeds (clear PGTAG); (ct0_2 (is_distcode s) didx)).
      1: try (assert_succeeds (clear PGTAG); (ct0_3 (is_distcode s) didx)).
      1: try (assert_succeeds (clear PGTAG); sh_sep).
      1: try (assert_succeeds (clear PGTAG); (rewrite ?He15; lia)).
      1: try (assert_succeeds (clear PGTAG); (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia)).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_a ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_b ]).
      all: try (assert_succeeds (clear PGTAG); solve [ guards_c ]).
      all: try (clear PGTAG).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DXA-LEFT-2" G end.
      all: exists R; split; [exact Hms|].
      all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      all: symex_reg HR (5%bv : reg) as A13; symex_reg HR (26%bv : reg) as A23; symex_reg HR (25%bv : reg) as A22;
           symex_reg HR (30%bv : reg) as A18; symex_reg HR (13%bv : reg) as A14.
      all: split; [rewrite A13; f_equal; lia|].
      all: split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|].
      all: split; [rewrite A22; rewrite ?szwrap32_small by lia; rewrite ?Z0, ?Z1;
                   first [ f_equal; lia ] |].
      all: split; [rewrite A18; reflexivity|]. all: split; [rewrite A14; f_equal; lia|].
      all: split; [fr_weak Hfr|]. all: lia.
    + exfalso; lia.
  - exfalso; lia.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
