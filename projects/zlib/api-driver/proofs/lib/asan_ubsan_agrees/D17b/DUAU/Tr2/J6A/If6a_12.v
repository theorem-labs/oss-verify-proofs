From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_5I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_3W.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4Wk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_9W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_11.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state} {c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall} {r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.iff_pre OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.ROD6a_LO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.ROD6a_HI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_of s c r).
Local Notation IN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)).
Local Notation ON := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)).
Local Notation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)).
Local Notation LC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)).
Local Notation DC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s)).
Local Notation LCN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)).
Local Notation DCN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ffshA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp ZP S I0 P0 WB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a.
Let Hret := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_ret C.
Let Hzin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_zs_in C. Let Hzain := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_zs_ain C. Let Hzout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_zs_out C. Let Hzaout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_zs_aout C. Let Hzst := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_zs_state C.
Let Hsc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_scalars C. Let Hcodes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_codes C. Let Hcodes_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_codes_b C.
Let Hwin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_win C. Let Hwin_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_win_b C. Let Hinp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_in C. Let Hinp_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_in_b C.
Let Hout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_out C. Let Hout_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_out_b C. Let Hrod := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_rod C.
Let Hsp0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= sp := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_sp C). Let Hsp1 : sp + 272 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_ZP C).
Let HS0 : 0 < S := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_S C).
Let HI0 : 0 <= I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_WB C)).
Let Hd_spZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_spZ C. Let Hd_spS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_spS C. Let Hd_spI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_spI C. Let Hd_spP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_spP C. Let Hd_spW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_spW C.
Let Hd_PZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_PZ C. Let Hd_PS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_PS C. Let Hd_PI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_PI C. Let Hd_PW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_PW C.
Let Hd_ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_ZS C. Let Hd_ZI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_ZI C. Let Hd_ZW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_ZW C. Let Hd_SI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_SI C. Let Hd_SW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_SW C.
Let Hmap_sp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_map_sp C. Let Hmap_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_map_P C. Let Hmap_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_map_Z C. Let Hmap_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_map_S C.
Let Hnin0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_in C)). Let Hnin1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= IN := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_in C)).
Let Hain0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_in C)). Let Hain1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c < 2 ^ 32 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_in C)).
Let Hnout0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_out C). Let Haout0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_out C)).
Let Hroom : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c <= ON := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_out C)).
Let Hbeg0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_start C). Let Hbeg1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_start C).
Let HON : ON < 2 ^ 32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_room C.
Let Hhold0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_hold C). Let Hhold1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_hold C).
Let Hbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_bits C). Let Hbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 64 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_bits C).
Let Hwsize0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C)). Let Hwsize1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s < 2 ^ 31 := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C)).
Let Hwhave0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s := proj1 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C))). Let Hwhave1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C))).
Let Hwnext0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s := proj1 (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C))). Let Hwnext1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C))).
Let Hlenbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_lb C)). Let Hlenbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 15 := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_lb C)).
Let Hdistbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_lb C)). Let Hdistbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s <= 15 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_lb C)).
Let Hsane0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_sane C). Let Hsane1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s < 2 ^ 31 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_sane C).
Let Hlmask0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_lmask_range C). Let Hlmask1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_lmask_range C).
Let Hdmask0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_dmask_range C). Let Hdmask1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_dmask_range C).
Let Hlast0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_last_range C). Let Hlast1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X <= IN + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_last_range C).
Let Hend0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_end_range C). Let Hend1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X <= ON + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_end_range C).
Let Hxbeg0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_beg_range C). Let Hxbeg1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.dc_bounds C)).
Let Hhold64 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ 64 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.lenbits_pow C). Let Hpow_lb1 : 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.distbits_pow C). Let Hpow_db1 : 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.distbits_pow C).
Let Hlmask_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s - 1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_lmask_eq C. Let Hdmask_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s - 1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_dmask_eq C.
Let Hbeg_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c - (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_beg_eq C.
Let HalZ : ZP mod 8 = 0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_align C). Let HalS : S mod 8 = 0 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_align C).
Let HI17 : 0 < I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_hi C).
Let Hrng_f := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.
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
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).


Local Ltac ct0fin := first [ assumption | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_lencode C) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 0); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 1); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 2); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 3); ct0fin] ].

Local Notation KRa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.KREGSa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) LC DC).
Local Notation MEMIa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.MEMINV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) ZP S P0).

Local Notation KC := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_3.KCa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K20 & K12 & K22 & K18 & K16 & K17 & K27 & K31 & K21 & K23 & K1 & K8 & K9).

Local Notation SV0 regs0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.SAVEDa S P0 WB ZP regs0 X).
Local Ltac frs Hr := first [ reflexivity | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac chase :=
  repeat match goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?k = _ =>
      first [ assumption
            | match goal with
              | Hf : forall r0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r0 _ = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ r0 |- _ => rewrite (Hf k eq_refl)
              | Hf : forall r0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ r0 |- _ => rewrite (Hf k)
              end ]
  end.
Local Ltac nf :=
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_hold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_len OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_dist OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_op OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_ob OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_window OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_input OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wsize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wnext OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_whave OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastCtx.ffx_of];
  repeat first [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_in | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.cpn_out | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_hold | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_bits | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_len | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_dist];
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_hold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_len OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_dist OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_op OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_ob OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_window OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_input OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wsize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wnext OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_whave OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastCtx.ffx_of].
Local Ltac fin :=
  first [ assumption
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?k = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?k = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ => rewrite H; f_equal; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastCtx.faddr]; lia end
        | reflexivity | lia | cbn; lia ].


Definition FBa (f : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.ffs) : Prop :=
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold f < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits f /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits f < 64 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in f <= IN /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f <= ON.

Definition CINVa (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.ffs) : Prop :=
  KRa R /\ MEMIa (SV0 regs0) m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob f') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 4 /\
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in f') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold f') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits f') /\
  FBa f'.


Definition mg_ok (mg : option Z) : Prop :=
  match mg with
  | Some g => g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_invalid_literal_length_code \/ g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_invalid_distance_code \/ g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_invalid_distance_too_far_back
  | None => True
  end.

Definition BINVa (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.ffs) (md : Z) (mg : option Z) : Prop :=
  KRa R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in f') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold f') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits f') /\
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 4 /\
  FBa f' /\ mg_ok mg /\
  exists m0, MEMIa (SV0 regs0) m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob f') /\ m' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_4.brk_memA m0 ZP S md mg.

Definition SIMRESa (regs0 regs : bvmap 5 word) (m : word -> option byte) (pc : word) (res : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fstep) : Prop :=
  match res with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FCont f' => exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x470)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                             /\ CINVa regs0 R m' f'
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FBreak f' md mg => exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xed0)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                                    /\ BINVa regs0 R m' f' md mg
  end.

Lemma SIMRESa_steps : forall regs0 regs R m m2 (pc pc2 : word) res,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R pc2 m2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) -> SIMRESa regs0 R m2 pc2 res -> SIMRESa regs0 regs m pc res.
Proof using.
  intros regs0 regs R m m2 pc pc2 res Hms Hres. destruct res as [f'|f' md mg]; cbn [SIMRESa] in *;
    destruct Hres as (R' & m' & Hms' & H'); exists R', m'; (split; [eapply msteps_trans; [exact Hms | exact Hms'] | exact H']).
Qed.


Local Ltac slot_in := intros regs0; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.SAVEDa; cbv beta; cbn [In]; tauto.
Lemma slot_dmask_in : forall regs0, In (40, 8%nat, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X) (SV0 regs0). Proof using. slot_in. Qed.
Lemma slot_beg_in : forall regs0, In (24, 8%nat, P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X) (SV0 regs0). Proof using. slot_in. Qed.
Lemma slot_sane_in : forall regs0, In (8, 8%nat, S + 7160) (SV0 regs0). Proof using. slot_in. Qed.
Lemma slot_whave_in : forall regs0, In (16, 8%nat, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_whave X) (SV0 regs0). Proof using. slot_in. Qed.
Lemma slot_wnext_in : forall regs0, In (144, 8%nat, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wnext X) (SV0 regs0). Proof using. slot_in. Qed.
Lemma slot_wsize_in : forall regs0, In (136, 8%nat, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wsize X) (SV0 regs0). Proof using. slot_in. Qed.
Lemma slot_win_in : forall regs0, In (32, 8%nat, WB) (SV0 regs0). Proof using. slot_in. Qed.
Lemma slot_wsum_in : forall regs0, In (0, 8%nat, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wsize X + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wnext X) (SV0 regs0). Proof using. slot_in. Qed.


Lemma w3_simresA : forall regs0 regs1 regs m1 m (pc1 : word) F,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs1 pc1 m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F <? 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xc24)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb10)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
  KC regs -> MEMIa (SV0 regs0) m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.faddr WB P0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_from F)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 4 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F < 2 ^ 17 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok WN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_from F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.faddr WB P0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_from F) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold F < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F < 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in F <= IN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F <= ON ->
  SIMRESa regs0 regs1 m1 pc1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FCont (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_while3 X F))).
Proof using A HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0.
  intros regs0 regs1 regs m1 m pc1 F Hpre HK HM H24 H6 H15 H13 H25 H26 Hg3 Hg4 Hlen Hsrc Fa0 Bh Bb Bi Bo1 Bo2.
  destruct (w3A C A (SV0 regs0) m F regs HK HM H24 H6 H15 Hlen Bo1 Bo2 Hsrc Fa0)
    as (R & m' & Hms & HKa & HM' & A6 & Hfr & E1 & E2 & E3 & E4 & E5).
  cbn [SIMRESa]. exists R, m'. split; [eapply msteps_trans; [exact Hpre | exact Hms]|].
  unfold CINVa. split; [exact HKa|]. split; [exact HM'|].
  split; [rewrite (Hfr 3%bv eq_refl); exact Hg3|]. split; [rewrite (Hfr 4%bv eq_refl); exact Hg4|].
  split; [rewrite (Hfr 13%bv eq_refl), H13, E1; reflexivity|]. split; [exact A6|].
  split; [rewrite (Hfr 25%bv eq_refl), H25, E2; reflexivity|]. split; [rewrite (Hfr 26%bv eq_refl), H26, E3; reflexivity|].
  unfold FBa. rewrite E1, E2, E3, E4. lia.
Qed.

Local Ltac fz := nf; nf; rewrite ?Z2Nat.id by lia.

Local Ltac obn := fz; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_ob, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_from; fz; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_ob, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_from; fz.


Lemma legW_join_simresA : forall (hd : word) regs0 regs1 regs m1 m (pc1 : word) F wi,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_7.wtripW_stmt (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) hd ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs1 pc1 m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs hd m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
  KC regs -> MEMIa (SV0 regs0) m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (WB + wi) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (WB + wi) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 4 ->
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F < 2 ^ 17 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist F < 2 ^ 17 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist F = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X) ->
  0 <= wi -> wi + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F <= WN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F <= ON ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold F < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F < 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in F <= IN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F ->
  SIMRESa regs0 regs1 m1 pc1
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FCont (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_while3 X
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.cpn X (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FWin wi)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F))) 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist F)))))).
Proof using A HON HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0.
  intros hd regs0 regs1 regs m1 m pc1 F wi TRIP Hpre HK HM H24 H5 H11 H19 H28 H15 H30 H13 H25 H26 Hg3 Hg4
         Hop Hlen Hdist Hopd Hwi0 Hwi1 HfoL Bh Bb Bi Bo.
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  first [ destruct (wlegW_loop C hd TRIP (Z.to_nat (f_op F)) (SV0 regs0) m (f_ob F) wi (f_out F) regs HK HM
              H24 H5 H11 H19 ltac:(rewrite Z2Nat.id by lia; exact H28)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
            as (R3 & m3 & Hms3 & HK3 & HM3 & B19 & B7 & B6 & B24 & Hfr3)
        | destruct (wlegW_loop C A hd TRIP (Z.to_nat (f_op F)) (SV0 regs0) m (f_ob F) wi (f_out F) regs HK HM
              H24 H5 H11 H19 ltac:(rewrite Z2Nat.id by lia; exact H28)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
            as (R3 & m3 & Hms3 & HK3 & HM3 & B19 & B7 & B6 & B24 & Hfr3) ].
  rewrite Z2Nat.id in B19, B7, B6, B24 by lia.
  first [ destruct (blk_WJa C m3 (f_op F) (f_len F) (f_out F + f_op F) (f_dist F) R3 HK3
              ltac:(rewrite (Hfr3 15%bv eq_refl); exact H15) B7 B6 ltac:(rewrite (Hfr3 30%bv eq_refl); exact H30)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
            as (R4 & Hms4 & HK4 & C24 & Hfr4)
        | destruct (blk_WJa m3 (f_op F) (f_len F) (f_out F + f_op F) (f_dist F) R3 HK3
              ltac:(rewrite (Hfr3 15%bv eq_refl); exact H15) B7 B6 ltac:(rewrite (Hfr3 30%bv eq_refl); exact H30)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
            as (R4 & Hms4 & HK4 & C24 & Hfr4)
        | destruct (blk_WJa C A m3 (f_op F) (f_len F) (f_out F + f_op F) (f_dist F) R3 HK3
              ltac:(rewrite (Hfr3 15%bv eq_refl); exact H15) B7 B6 ltac:(rewrite (Hfr3 30%bv eq_refl); exact H30)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
            as (R4 & Hms4 & HK4 & C24 & Hfr4) ].
  eapply (w3_simresA regs0 regs1 R4 m1 m3).
  { eapply msteps_trans; [exact Hpre|]. eapply msteps_trans; [exact Hms3|]. fz. exact Hms4. }
  10-18: obn; chase; fin. 1-9: obn; chase; fin.
Qed.


Lemma stubA_simresA : forall regs0 regs1 regs m1 m (pc1 : word) F wi,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs1 pc1 m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xaf0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
  KC regs -> MEMIa (SV0 regs0) m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_from F = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FWin wi ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (WB + wi) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 4 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F < 2 ^ 17 -> 0 <= wi -> wi + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F <= WN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F <= ON ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold F < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F < 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in F <= IN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F ->
  SIMRESa regs0 regs1 m1 pc1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FCont (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_while3 X F))).
Proof using A HP0 HP1 HS0 HW0 HZP0 Hbits0 Hdistbits0 Hlenbits0.
  intros regs0 regs1 regs m1 m pc1 F wi Hpre HK HM HF H24 H19 H15 H13 H25 H26 Hg3 Hg4 Hlen Hwi0 Hwi1 HfoL Bh Bb Bi Bo.
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  first [ destruct (blk_STUBa C m (P0 + f_out F) (f_len F) regs HK H19 H15 Hlen ltac:(lia)) as (R3 & Hms3 & HK3 & B6 & Hfr3)
        | destruct (blk_STUBa m (P0 + f_out F) (f_len F) regs HK H19 H15 Hlen ltac:(lia)) as (R3 & Hms3 & HK3 & B6 & Hfr3)
        | destruct (blk_STUBa C A m (P0 + f_out F) (f_len F) regs HK H19 H15 Hlen ltac:(lia)) as (R3 & Hms3 & HK3 & B6 & Hfr3) ].
  eapply (w3_simresA regs0 regs1 R3 m1 m pc1 F).
  { eapply msteps_trans; [exact Hpre | exact Hms3]. }
  all: rewrite ?HF; chase; fin.
Qed.


Lemma win_simA : forall regs0 regs m F,
  KC regs -> MEMIa (SV0 regs0) m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wnext X) ->
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist F < 2 ^ 17 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist F = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X) -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len F < 2 ^ 17 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold F < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits F < 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in F <= IN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out F ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastSafe.window_ok X ON WN F = true ->
  SIMRESa regs0 regs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_4.dwa_pc false (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wnext X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_op F)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FCont (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_while3 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.wplace X F)))).
Proof using A HON HP0 HP1 HS0 HW0 HWN0 HWpos HZP0 Hbits0 Hdistbits0 Hlenbits0 Hwnext0 Hwnext1.
  intros regs0 regs m F HK HM H28 H30 H15 H19 H13 H25 H26 Hg3 Hg4 H14 Hop Hdist Hopd Hlen Bh Bb Bi Bo Hwok.
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  unfold window_ok in Hwok. apply andb_prop in Hwok as [HfoL Hwok]. apply Z.leb_le in HfoL.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.wplace, dwa_pc. cbn [x_wsize x_wnext x_whave ffx_of] in Hwok, H14 |- *.
  destruct (Z.eqb_spec (is_wnext s) 0) as [Hw0|Hw0].
  -
    apply andb_prop in Hwok as [Hk1 Hwok]. apply Z.leb_le in Hk1.
    assert (HWB : 0 < WB) by (apply HWpos; destruct (Z.ltb_spec (f_op F) (f_len F)); apply Z.leb_le in Hwok; lia).
    first [ destruct (blk_W1ha C (SV0 regs0) m (f_ob F) (f_op F) (f_len F) (P0 + f_out F) regs HK HM
                (slot_wsize_in regs0) (slot_win_in regs0) HWB H28 H15 H19
                ltac:(lia) ltac:(cbn [x_wsize ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia))
              as (R2 & Hms2 & HK2 & A24 & Alt & Age & Hfr2)
          | destruct (blk_W1ha C A (SV0 regs0) m (f_ob F) (f_op F) (f_len F) (P0 + f_out F) regs HK HM
                (slot_wsize_in regs0) (slot_win_in regs0) HWB H28 H15 H19
                ltac:(lia) ltac:(cbn [x_wsize ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia))
              as (R2 & Hms2 & HK2 & A24 & Alt & Age & Hfr2) ].
    cbn [x_wsize ffx_of] in A24, Alt.
    nf.
    destruct (Z.ltb_spec (f_op F) (f_len F)) as [Hol|Hol].
    + apply Z.leb_le in Hwok. destruct (Alt Hol) as (A5 & A11 & A15).
      rewrite copy_op_cpn by (nf; rewrite ?wrap32_id by lia; lia). nf. rewrite (wrap32_id (f_len F - f_op F)), Z2Nat.id by lia.
      eapply (legW_join_simresA _ regs0 regs R2 m m _ F (is_wsize s - f_op F) (wtripW_8b8 C A)); [exact Hms2 | ..].
      all: chase; fin.
    + apply Z.leb_le in Hwok. pose proof (Age Hol) as A15s.
      eapply (stubA_simresA regs0 regs R2 m m _ (fset_from F (FWin (is_wsize s - f_op F))) (is_wsize s - f_op F)); [exact Hms2 | ..]; nf.
      all: chase; fin.
  - destruct (Z.ltb_spec (is_wnext s) (f_op F)) as [Hwl|Hwl].
    +
      replace (f_op F <=? is_wnext s) with false by (symmetry; apply Z.leb_gt; lia).
      apply andb_prop in Hwok as [Hk1 Hwok]. apply Z.leb_le in Hk1.
      assert (HWB : 0 < WB).
      { apply HWpos. destruct (Z.ltb_spec (f_op F - is_wnext s) (f_len F)); [apply andb_prop in Hwok as [Hwok _]|]; apply Z.leb_le in Hwok; lia. }
      first [ destruct (blk_W2ha C (SV0 regs0) m (f_ob F) (f_op F) (f_len F) (P0 + f_out F) regs HK HM
                  (slot_wsum_in regs0) (slot_win_in regs0) (slot_wnext_in regs0) HWB H28 H15 H19
                  ltac:(cbn [x_wnext ffx_of]; lia) ltac:(cbn [x_wsize x_wnext ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia))
                as (R2 & Hms2 & HK2 & A24 & A6 & Alt & Age & Hfr2)
            | destruct (blk_W2ha C A (SV0 regs0) m (f_ob F) (f_op F) (f_len F) (P0 + f_out F) regs HK HM
                  (slot_wsum_in regs0) (slot_win_in regs0) (slot_wnext_in regs0) HWB H28 H15 H19
                  ltac:(cbn [x_wnext ffx_of]; lia) ltac:(cbn [x_wsize x_wnext ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia))
                as (R2 & Hms2 & HK2 & A24 & A6 & Alt & Age & Hfr2) ].
      cbn [x_wsize x_wnext ffx_of] in A24, A6, Alt, Age, Hms2.
      nf. rewrite (wrap32_id (f_op F - is_wnext s)) by lia.
      set (opp := f_op F - is_wnext s) in *.
      destruct (Z.ltb_spec opp (f_len F)) as [Hol|Hol].
      * apply andb_prop in Hwok as [Hk2 Hwok]. apply Z.leb_le in Hk2. destruct (Alt Hol) as (A7 & A28 & A10 & A15).
        rewrite (copy_op_cpn X (fset_len (fset_op (fset_from F _) _) _)) by (nf; rewrite ?wrap32_id by lia; lia). nf.
        rewrite (wrap32_id (f_len F - opp)) by lia. rewrite ?Z2Nat.id by lia.
        destruct (wleg2aA_loop C A (Z.to_nat opp) (SV0 regs0) m (f_ob F) (is_wsize s + is_wnext s - f_op F) (f_out F) R2 HK2 HM
                    (slot_wnext_in regs0) A24 A7 A10 ltac:(rewrite (Hfr2 19%bv eq_refl); exact H19) A28
                    ltac:(rewrite A6, Z2Nat.id by lia; reflexivity)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
          as (R3 & m3 & Hms3 & HK3 & HM3 & B19 & B5 & B29 & B10 & Hfr3).
        rewrite Z2Nat.id in B19, B5, B29 by lia.
        first [ destruct (blk_W2ma C (SV0 regs0) m3 _ (f_len F) opp R3 HK3 HM3 (slot_win_in regs0)
                    ltac:(rewrite (Hfr3 15%bv eq_refl); exact A15) B10 ltac:(lia) ltac:(lia))
                  as (R4 & Hms4 & HK4 & Clt & Cge & Hfr4)
              | destruct (blk_W2ma C A (SV0 regs0) m3 _ (f_len F) opp R3 HK3 HM3 (slot_win_in regs0)
                    ltac:(rewrite (Hfr3 15%bv eq_refl); exact A15) B10 ltac:(lia) ltac:(lia))
                  as (R4 & Hms4 & HK4 & Clt & Cge & Hfr4) ].
        cbn [x_wnext ffx_of] in Hms4, Clt, Cge.
        destruct (Z.ltb_spec (is_wnext s) (f_len F - opp)) as [Hw2|Hw2].
        --
           apply Z.leb_le in Hwok. destruct (Clt Hw2) as (C15 & C14 & C11).
           rewrite copy_op_cpn by (nf; rewrite ?wrap32_id by lia; lia). nf.
           rewrite (wrap32_id (f_len F - opp - is_wnext s)) by lia. rewrite ?Z2Nat.id by lia.
           destruct (wleg2bA_loop C A (Z.to_nat (is_wnext s)) (SV0 regs0) m3 _ 0 (f_out F + opp) R4 HK4 HM3
                       ltac:(rewrite C11; f_equal; lia) ltac:(rewrite C14; f_equal; lia)
                       ltac:(rewrite (Hfr4 5%bv eq_refl); exact B5) ltac:(rewrite (Hfr4 29%bv eq_refl); exact B29)
                       ltac:(rewrite (Hfr4 10%bv eq_refl), B10; cbn [x_wnext ffx_of]; rewrite Z2Nat.id by lia; reflexivity)
                       ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
             as (R5 & m5 & Hms5 & HK5 & HM5 & D29 & D6 & Hfr5).
           rewrite Z2Nat.id in D29, D6 by lia.
           first [ destruct (blk_W2ea C m5 (f_len F - opp) (f_out F + opp + is_wnext s) (f_dist F) R5 HK5
                       ltac:(rewrite (Hfr5 15%bv eq_refl); exact C15) ltac:(rewrite D29; f_equal; lia) ltac:(rewrite D6; f_equal; lia)
                       ltac:(rewrite (Hfr5 30%bv eq_refl), (Hfr4 30%bv eq_refl), (Hfr3 30%bv eq_refl), (Hfr2 30%bv eq_refl); exact H30)
                       ltac:(cbn [x_wnext ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
                     as (R6 & Hms6 & HK6 & E24 & Hfr6)
                 | destruct (blk_W2ea m5 (f_len F - opp) (f_out F + opp + is_wnext s) (f_dist F) R5 HK5
                       ltac:(rewrite (Hfr5 15%bv eq_refl); exact C15) ltac:(rewrite D29; f_equal; lia) ltac:(rewrite D6; f_equal; lia)
                       ltac:(rewrite (Hfr5 30%bv eq_refl), (Hfr4 30%bv eq_refl), (Hfr3 30%bv eq_refl), (Hfr2 30%bv eq_refl); exact H30)
                       ltac:(cbn [x_wnext ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
                     as (R6 & Hms6 & HK6 & E24 & Hfr6)
                 | destruct (blk_W2ea C A m5 (f_len F - opp) (f_out F + opp + is_wnext s) (f_dist F) R5 HK5
                       ltac:(rewrite (Hfr5 15%bv eq_refl); exact C15) ltac:(rewrite D29; f_equal; lia) ltac:(rewrite D6; f_equal; lia)
                       ltac:(rewrite (Hfr5 30%bv eq_refl), (Hfr4 30%bv eq_refl), (Hfr3 30%bv eq_refl), (Hfr2 30%bv eq_refl); exact H30)
                       ltac:(cbn [x_wnext ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
                     as (R6 & Hms6 & HK6 & E24 & Hfr6) ].
           cbn [x_wnext ffx_of] in Hms6.
           eapply (w3_simresA regs0 regs R6 m m5).
           { eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|].
             eapply msteps_trans; [exact Hms5|]. fz. exact Hms6. }
           13-18: obn; chase; fin. 7-12: obn; chase; fin. 1-6: obn; chase; fin.
        --
           apply Z.leb_le in Hwok. pose proof (Cge Hw2) as C15s.
           first [ destruct (blk_W2sa C (SV0 regs0) m3 _ (f_len F - opp) (P0 + (f_out F + opp)) R4 HK4 HM3 (slot_win_in regs0) C15s
                       ltac:(rewrite (Hfr4 5%bv eq_refl); exact B5) ltac:(lia) ltac:(lia))
                     as (R6 & Hms6 & HK6 & E6 & E24 & Hfr6)
                 | destruct (blk_W2sa C A (SV0 regs0) m3 _ (f_len F - opp) (P0 + (f_out F + opp)) R4 HK4 HM3 (slot_win_in regs0) C15s
                       ltac:(rewrite (Hfr4 5%bv eq_refl); exact B5) ltac:(lia) ltac:(lia))
                     as (R6 & Hms6 & HK6 & E6 & E24 & Hfr6) ].
           eapply (w3_simresA regs0 regs R6 m m3).
           { eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|]. fz. exact Hms6. }
           10-18: obn; chase; fin. 1-9: obn; chase; fin.
      * apply Z.leb_le in Hwok. pose proof (Age Hol) as A15s.
        eapply (stubA_simresA regs0 regs R2 m m _ (fset_op (fset_from F (FWin (is_wsize s + is_wnext s - f_op F))) opp)
                  (is_wsize s + is_wnext s - f_op F)); [exact Hms2 | ..]; nf.
        all: chase; fin.
    +
      replace (f_op F <=? is_wnext s) with true by (symmetry; apply Z.leb_le; lia).
      assert (HWB : 0 < WB) by (apply HWpos; destruct (Z.ltb_spec (f_op F) (f_len F)); apply Z.leb_le in Hwok; lia).
      first [ destruct (blk_W3ha C (SV0 regs0) m (f_ob F) (f_op F) (f_len F) (P0 + f_out F) regs HK HM
                  (slot_win_in regs0) HWB H28 H15 H19 H14
                  ltac:(lia) ltac:(cbn [x_wnext ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia))
                as (R2 & Hms2 & HK2 & A24 & Alt & Age & Hfr2)
            | destruct (blk_W3ha C A (SV0 regs0) m (f_ob F) (f_op F) (f_len F) (P0 + f_out F) regs HK HM
                  (slot_win_in regs0) HWB H28 H15 H19 H14
                  ltac:(lia) ltac:(cbn [x_wnext ffx_of]; lia) ltac:(lia) ltac:(lia) ltac:(lia))
                as (R2 & Hms2 & HK2 & A24 & Alt & Age & Hfr2) ].
      cbn [x_wnext ffx_of] in A24, Alt.
      nf.
      destruct (Z.ltb_spec (f_op F) (f_len F)) as [Hol|Hol].
      * apply Z.leb_le in Hwok. destruct (Alt Hol) as (A5 & A11 & A15).
        rewrite copy_op_cpn by (nf; rewrite ?wrap32_id by lia; lia). nf. rewrite (wrap32_id (f_len F - f_op F)), Z2Nat.id by lia.
        eapply (legW_join_simresA _ regs0 regs R2 m m _ F (is_wnext s - f_op F) (wtripW_950 C A)); [exact Hms2 | ..].
        all: chase; fin.
      * apply Z.leb_le in Hwok. pose proof (Age Hol) as A15s.
        eapply (stubA_simresA regs0 regs R2 m m _ (fset_from F (FWin (is_wnext s - f_op F))) (is_wnext s - f_op F)); [exact Hms2 | ..]; nf.
        all: chase; fin.
Qed.


Lemma dodist_simA_db : forall k regs0 regs m f didx,
  let here := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s) didx in
  let cb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here in
  Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here) 16 <> 0 ->
  KC regs -> MEMIa (SV0 regs0) m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob f) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (DC + 4 * didx) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cb ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold f) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits f) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in f) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 4 ->
  0 <= didx < DCN -> cb <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits f -> FBa f -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f < 2 ^ 17 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastSafe.dodist_ok X s IN ON WN k here f = true ->
  SIMRESa regs0 regs m ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x5ac)) : word) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.dodist k X s here f).
Proof using A HON HP0 HP1 HS0 HW0 HWN0 HWpos HZP0 Hbits0 Hdistbits0 Hinp_b Hlenbits0 Hnin0 Hwnext0 Hwnext1.
  intros k regs0 regs m f didx here cb HoA HK HM H11 H10 H25 H26 H13 H19 H15 Hg3 Hg4 Hdidx Hcb HFB Hlen Hok.
  destruct k as [|k].
  { cbn [dodist_ok] in Hok. discriminate Hok. }
  destruct HFB as (Bh & Bb & Bi & Bo).
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr. pose proof (code_val_range here) as Hval.
  assert (Hh1 : 0 <= f_hold f / 2 ^ cb < 2 ^ (f_bits f - cb)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  first [ destruct (blk_DJDa C (SV0 regs0) m (f_ob f) didx (f_hold f) (f_bits f) regs HK HM Hdidx H11 H10 H25 H26 Bb Bh Hcb)
            as (R1 & Hms1 & HK1 & A25 & A26 & A14 & Hfr1 & _ & _)
        | destruct (blk_DJDa C A (SV0 regs0) m (f_ob f) didx (f_hold f) (f_bits f) regs HK HM Hdidx H11 H10 H25 H26 Bb Bh Hcb)
            as (R1 & Hms1 & HK1 & A25 & A26 & A14 & Hfr1 & _ & _) ].
  fold here cb in A25, A26, A14, Hms1.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dodist_ok_S7_s05 in Hok. fold here cb in Hok. apply andb_prop in Hok as [_ Hok].
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dodist_S_s05. fold here cb.
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.fdrop_eq f cb) in Hok |- *. rewrite (Z.shiftr_div_pow2 (f_hold f) cb), (wrap32_id (f_bits f - cb)) in Hok |- * by lia.
  unfold djd_pc in Hms1.
  assert (X13 : getr R1 13 = zw (I0 + f_in f)) by (rewrite (Hfr1 13%bv eq_refl); exact H13).
  assert (X19 : getr R1 19 = zw (P0 + f_out f)) by (rewrite (Hfr1 19%bv eq_refl); exact H19).
  assert (X15 : getr R1 15 = zw (f_len f)) by (rewrite (Hfr1 15%bv eq_refl); exact H15).
  assert (X3 : getr R1 3 = getr regs0 3) by (rewrite (Hfr1 3%bv eq_refl); exact Hg3).
  assert (X4 : getr R1 4 = getr regs0 4) by (rewrite (Hfr1 4%bv eq_refl); exact Hg4).
  assert (X11 : getr R1 11 = zw (DC + 4 * didx)) by (rewrite (Hfr1 11%bv eq_refl); exact H11).
  pose proof HoA as Ho16. rewrite (proj2 (Z.eqb_neq _ _) HoA) in Hok, Hms1 |- *.
  cbn [negb] in Hok, Hms1 |- *.
  set (hold1 := f_hold f / 2 ^ cb) in *. set (bits1 := f_bits f - cb) in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dko7_pull in Hok. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dk7_pull in Hok |- *.
  unfold fset_dist in Hok |- *. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
  set (e := Z.land (code_op here) 15) in Hok |- *.
  assert (He : e = code_op here mod 2 ^ 4) by (subst e; change 15 with (2 ^ 4 - 1); apply land_ones_mod; lia).
  assert (He16 : 0 <= e < 16) by (rewrite He; apply Z.mod_pos_bound; lia).
  apply andb_prop in Hok as [Hpl Hok].
  assert (Hin1 : bits1 < e -> f_in f + 1 <= IN) by (intros Hc; replace (bits1 <? e) with true in Hpl by (symmetry; apply Z.ltb_lt; lia); apply andb_prop in Hpl as [H _]; apply Z.leb_le in H; lia).
  assert (Hin2 : bits1 + 8 < e -> f_in f + 2 <= IN).
  { intros Hc. replace (bits1 <? e) with true in Hpl by (symmetry; apply Z.ltb_lt; lia). apply andb_prop in Hpl as [_ H].
    replace (bits1 + 8 <? e) with true in H by (symmetry; apply Z.ltb_lt; lia). apply Z.leb_le in H. lia. }
  clear Hpl.
  pose proof Hinp_b as Hinb.
  set (f2 := mkF (f_in f) (f_out f) hold1 bits1 (f_len f) (code_val here) (f_op f) (f_from f) (f_ob f)) in *.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dpull_eq X f2 e) as APS1.
  specialize (APS1 ltac:(subst f2; cbn; lia)).
  specialize (APS1 ltac:(subst f2; cbn; lia)).
  specialize (APS1 He16).
  specialize (APS1 ltac:(subst f2; cbn; intros Hc; apply Hinb; lia)).
  specialize (APS1 ltac:(subst f2; cbn; intros Hc; apply Hinb; lia)).
  destruct APS1 as [Epull Bpull].
  subst f2. cbn [f_bits f_in f_hold f_out f_len f_dist f_op f_from f_ob x_input ffx_of] in Epull, Bpull.
  rewrite Epull in Hok |- *. clear Epull.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_4.dpull (ic_input c) (f_in f) hold1 bits1 e) as [[fin' hold'] bits'] eqn:Hdp.
  cbn [f_bits f_in f_hold f_out f_len f_dist f_op f_from f_ob] in Hok |- *.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dpull_cases _ _ _ _ _ _ _ _ Hdp) as Hdc.
  assert (Bb' : 0 <= bits' < 64) by (clear - Hdc Bb Hcb Hcbr He16; lia). assert (Bi' : ic_next_in c <= fin' <= IN) by (clear - Hdc Bi Hin1 Hin2; lia).
  apply andb_prop in Hok as [Heb Hok]. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Heb. apply Z.leb_le in Heb.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dko7_copy in Hok. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dk7_copy. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dk7_fin in Hok |- *.
  unfold fset_dist in Hok |- *. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.fdrop_eq _ e) in Hok |- *. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
  pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hpe0. pose proof (Z.mod_pos_bound hold' (2 ^ e) Hpe0) as Hme.
  pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.land_wrap32_zmask hold' e) in Hok |- * by lia.
  rewrite (wrap32_id (code_val here + hold' mod 2 ^ e)) in Hok |- * by lia.
  rewrite (Z.shiftr_div_pow2 hold' e) in Hok |- * by lia.
  rewrite (wrap32_id (bits' - e)) in Hok |- * by lia.
  rewrite (wrap32_id (f_out f - x_beg X)) in Hok |- * by lia.
  set (dist := code_val here + hold' mod 2 ^ e) in *. set (opd := f_out f - x_beg X) in *.
  apply andb_prop in Hok as [Hd1 Hok]. apply andb_prop in Hd1 as [Hd1 HfoN]. apply andb_prop in Hd1 as [Hd1 Hl3].
  apply Z.leb_le in Hd1. apply Z.leb_le in Hl3. apply Z.leb_le in HfoN.
  assert (Hh5 : 0 <= hold' / 2 ^ e < 2 ^ (bits' - e)).
  { split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]. }

  pose proof (blk_DXa C A (SV0 regs0) m (f_ob f) didx hold1 bits1 (f_in f) R1 HK1 HM Hdidx X11 A14 A25 A26 X13 ltac:(clear - Bb Hcb Hcbr; lia) Hh1 ltac:(clear - Bi Hnin0; lia)
              ltac:(intros Hc; apply Hin1; rewrite He; exact Hc) ltac:(intros Hc; apply Hin2; rewrite He; exact Hc)) as HDX.
  change (code_op (code_at s (is_distcode s) didx) mod 2 ^ 4) with (code_op here mod 2 ^ 4) in HDX.
  rewrite <- He, Hdp in HDX.
  destruct HDX as (R2 & Hms2 & HK2 & B5 & B26 & B25 & B30 & B13 & Hfr2 & _ & _ & _).
  change (code_at s (is_distcode s) didx) with here in B30.

  first [ destruct (blk_DOPa C (SV0 regs0) m (f_ob f) e bits' hold' (code_val here) (f_out f) R2 HK2 HM (slot_beg_in regs0) B5 B26 B25 B30
              ltac:(rewrite (Hfr2 19%bv eq_refl); exact X19) ltac:(clear - He16 Heb; lia) ltac:(clear - Bb'; lia) ltac:(clear - He16; lia) ltac:(clear - Bpull; lia) ltac:(clear - Hval; lia) ltac:(clear - Bo; lia))
            as (R3 & Hms3 & HK3 & C26 & C25 & C30 & C11 & Hfr3 & _ & Hd17 & _)
        | destruct (blk_DOPa C A (SV0 regs0) m (f_ob f) e bits' hold' (code_val here) (f_out f) R2 HK2 HM (slot_beg_in regs0) B5 B26 B25 B30
              ltac:(rewrite (Hfr2 19%bv eq_refl); exact X19) ltac:(clear - He16 Heb; lia) ltac:(clear - Bb'; lia) ltac:(clear - He16; lia) ltac:(clear - Bpull; lia) ltac:(clear - Hval; lia) ltac:(clear - Bo; lia))
            as (R3 & Hms3 & HK3 & C26 & C25 & C30 & C11 & Hfr3 & _ & Hd17 & _) ].
  replace (hold' mod 2 ^ e + code_val here) with dist in Hms3, C30, Hd17 by lia.
  fold opd in Hms3.
  set (f5 := mkF fin' (f_out f) (hold' / 2 ^ e) (bits' - e) (f_len f) dist (f_op f) (f_from f) (f_ob f)) in *.
  assert (D13 : getr R3 13 = zw (I0 + fin')) by (rewrite (Hfr3 13%bv eq_refl); exact B13).
  assert (D19 : getr R3 19 = zw (P0 + f_out f)) by (rewrite (Hfr3 19%bv eq_refl), (Hfr2 19%bv eq_refl); exact X19).
  assert (D15 : getr R3 15 = zw (f_len f)) by (rewrite (Hfr3 15%bv eq_refl), (Hfr2 15%bv eq_refl); exact X15).
  assert (D3 : getr R3 3 = getr regs0 3) by (rewrite (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl); exact X3).
  assert (D4 : getr R3 4 = getr regs0 4) by (rewrite (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl); exact X4).
  pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hpre2. clear Hms2 Hms3.
  destruct (Z.ltb_spec opd dist) as [Hwnd|Hdir].
  2:{
    replace (dist <=? opd) with true in Hpre2 by (symmetry; apply Z.leb_le; lia).
    pose proof (do3A C A (SV0 regs0) m f5 R3 HK3) as APS2.
    specialize (APS2 ltac:(subst f5; exact HM)).
    specialize (APS2 ltac:(subst f5; cbn [f_dist]; exact C30)).
    specialize (APS2 ltac:(subst f5; cbn [f_out]; exact D19)).
    specialize (APS2 ltac:(subst f5; cbn [f_len]; exact D15)).
    specialize (APS2 ltac:(subst f5; cbn; lia)).
    specialize (APS2 ltac:(subst f5; cbn; lia)).
    specialize (APS2 ltac:(subst f5; cbn; lia)).
    specialize (APS2 ltac:(subst f5; cbn [f_out]; lia)).
    specialize (APS2 ltac:(subst f5; cbn [f_out f_len]; lia)).
    destruct APS2 as (R4 & m4 & Hms4 & HKa4 & HM4 & E6 & Hfr4 & E1 & E2 & E3 & E4 & E5).
    subst f5. cbn [f_in f_hold f_bits f_out f_len f_dist] in E1, E2, E3, E4, E5.
    cbn [SIMRESa]. exists R4, m4. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hpre2 | exact Hms4]|].
    unfold CINVa. split; [exact HKa4|]. split; [exact HM4|].
    split; [rewrite (Hfr4 3%bv eq_refl); exact D3|]. split; [rewrite (Hfr4 4%bv eq_refl); exact D4|].
    split; [rewrite (Hfr4 13%bv eq_refl), D13, E1; reflexivity|]. split; [exact E6|].
    split; [rewrite (Hfr4 25%bv eq_refl), C25, E2; reflexivity|].
    split; [rewrite (Hfr4 26%bv eq_refl), C26, E3; reflexivity|].
    unfold FBa. rewrite E1, E2, E3, E4. lia. }

  replace (dist <=? opd) with false in Hpre2 by (symmetry; apply Z.leb_gt; lia).
  rewrite (wrap32_id (dist - opd)) in Hok |- * by lia.
  set (opw := dist - opd) in *.
  destruct (blk_DWa C A (SV0 regs0) m (f_ob f) dist (f_out f) R3 HK3 HM
              (slot_whave_in regs0) (slot_wnext_in regs0) (slot_sane_in regs0) C30 D19 C11
              ltac:(clear - Hd17; lia) ltac:(clear - Bo; lia) ltac:(clear - Hwnd; lia))
    as (R4 & Hms4 & HK4 & E28 & E14 & Hfr4 & Hopw & Herr).
  fold opd in Hms4, E28, E14, Hopw, Herr. fold opw in Hms4, E28, E14, Hopw, Herr.
  destruct ((x_whave X <? opw) && negb (x_sane X =? 0)) eqn:Eerr.
  {
    destruct (blk_FARa C A (SV0 regs0) m (f_ob f) (f_out f) R4 HK4 HM ltac:(rewrite (Hfr4 19%bv eq_refl); exact D19) ltac:(lia))
      as (R5 & Hms5 & HKa5 & F6 & Hfr5).
    subst f5. cbn [SIMRESa]. exists R5. eexists. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hpre2|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
    unfold BINVa; cbn [f_in f_out f_hold f_bits f_ob fset_op].
    split; [exact HKa5|].
    split; [rewrite (Hfr5 13%bv eq_refl), (Hfr4 13%bv eq_refl); exact D13|].
    split; [exact F6|].
    split; [rewrite (Hfr5 25%bv eq_refl), (Hfr4 25%bv eq_refl); exact C25|].
    split; [rewrite (Hfr5 26%bv eq_refl), (Hfr4 26%bv eq_refl); exact C26|].
    split; [rewrite (Hfr5 3%bv eq_refl), (Hfr4 3%bv eq_refl); exact D3|].
    split; [rewrite (Hfr5 4%bv eq_refl), (Hfr4 4%bv eq_refl); exact D4|].
    split; [unfold FBa; cbn [fset_op f_hold f_bits f_in f_out]; lia|].
    split; [cbn [mg_ok]; right; right; reflexivity|].
    exists m. split; [exact HM | reflexivity]. }
  eapply SIMRESa_steps; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hpre2 | exact Hms4]|].
  match goal with |- SIMRESa _ _ _ _ ?res => change res with (FCont (copy_tail X (copy_while3 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.wplace X (fset_op f5 opw))))) end.
  apply (win_simA regs0 R4 m (fset_op f5 opw)); subst f5; cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob fset_op].
  15-21: first [ assumption | exact E28 | exact (E14 eq_refl) | chase; assumption | subst opw opd; lia | lia ]. 8-14: first [ assumption | exact E28 | exact (E14 eq_refl) | chase; assumption | subst opw opd; lia | lia ]. 1-7: first [ assumption | exact E28 | exact (E14 eq_refl) | chase; assumption | subst opw opd; lia | lia ].
  all: match goal with |- ?G => idtac "DODIST-LEFT" G end.
Qed.

Lemma dodist_simA : forall k regs0 regs m f didx,
  let here := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s) didx in
  let cb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here in
  KC regs -> MEMIa (SV0 regs0) m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob f) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (DC + 4 * didx) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cb ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold f) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits f) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in f) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 4 ->
  0 <= didx < DCN -> cb <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits f -> FBa f -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f < 2 ^ 17 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastSafe.dodist_ok X s IN ON WN k here f = true ->
  SIMRESa regs0 regs m ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x5ac)) : word) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.dodist k X s here f).
Proof using A HON HP0 HP1 HS0 HW0 HWN0 HWpos HZP0 Hbits0 Hdistbits0 Hinp_b Hlenbits0 Hnin0 Hwnext0 Hwnext1.
  induction k as [|k IH]; intros regs0 regs m f didx here cb HK HM H11 H10 H25 H26 H13 H19 H15 Hg3 Hg4 Hdidx Hcb HFB Hlen Hok.
  { cbn [dodist_ok] in Hok. discriminate Hok. }
  destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [HoA|HoA].
  2: { exact (dodist_simA_db (Datatypes.S k) regs0 regs m f didx HoA HK HM H11 H10 H25 H26 H13 H19 H15 Hg3 Hg4 Hdidx Hcb HFB Hlen Hok). }
  destruct HFB as (Bh & Bb & Bi & Bo).
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr. pose proof (code_val_range here) as Hval.
  assert (Hh1 : 0 <= f_hold f / 2 ^ cb < 2 ^ (f_bits f - cb)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  first [ destruct (blk_DJDa C (SV0 regs0) m (f_ob f) didx (f_hold f) (f_bits f) regs HK HM Hdidx H11 H10 H25 H26 Bb Bh Hcb)
            as (R1 & Hms1 & HK1 & A25 & A26 & A14 & Hfr1 & _ & _)
        | destruct (blk_DJDa C A (SV0 regs0) m (f_ob f) didx (f_hold f) (f_bits f) regs HK HM Hdidx H11 H10 H25 H26 Bb Bh Hcb)
            as (R1 & Hms1 & HK1 & A25 & A26 & A14 & Hfr1 & _ & _) ].
  fold here cb in A25, A26, A14, Hms1.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dodist_ok_S7_s05 in Hok. fold here cb in Hok. apply andb_prop in Hok as [_ Hok].
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.dodist_S_s05. fold here cb.
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.fdrop_eq f cb) in Hok |- *. rewrite (Z.shiftr_div_pow2 (f_hold f) cb), (wrap32_id (f_bits f - cb)) in Hok |- * by lia.
  unfold djd_pc in Hms1.
  assert (X13 : getr R1 13 = zw (I0 + f_in f)) by (rewrite (Hfr1 13%bv eq_refl); exact H13).
  assert (X19 : getr R1 19 = zw (P0 + f_out f)) by (rewrite (Hfr1 19%bv eq_refl); exact H19).
  assert (X15 : getr R1 15 = zw (f_len f)) by (rewrite (Hfr1 15%bv eq_refl); exact H15).
  assert (X3 : getr R1 3 = getr regs0 3) by (rewrite (Hfr1 3%bv eq_refl); exact Hg3).
  assert (X4 : getr R1 4 = getr regs0 4) by (rewrite (Hfr1 4%bv eq_refl); exact Hg4).
  assert (X11 : getr R1 11 = zw (DC + 4 * didx)) by (rewrite (Hfr1 11%bv eq_refl); exact H11).
  pose proof HoA as Ho16. rewrite (proj2 (Z.eqb_eq _ _) HoA) in Hok, Hms1 |- *.
  cbn [negb] in Hok, Hms1 |- *.
  - destruct (Z.eqb_spec (Z.land (code_op here) 64) 0) as [H64|H64]; cbn [negb] in Hms1.
    +
      apply andb_prop in Hok as [Hop16 Hok]. apply andb_prop in Hok as [Hi Hok]. apply Z.ltb_lt in Hop16. apply Z.ltb_lt in Hi.
      cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hi, Hok |- *.
      set (hold1 := f_hold f / 2 ^ cb) in *. set (bits1 := f_bits f - cb) in *.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_7.land_zmask hold1 (code_op here)) in Hi, Hok |- * by lia.
      set (didx' := code_val here + hold1 mod 2 ^ code_op here) in *.
      pose proof (Z.mod_pos_bound hold1 (2 ^ code_op here) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
      set (f1 := mkF (f_in f) (f_out f) hold1 bits1 (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f)) in *.
      assert (Hcb' : code_bits (code_at s (is_distcode s) didx') <= bits1).
      { destruct k as [|k'']; cbn [dodist_ok] in Hok; [discriminate Hok|]. apply andb_prop in Hok as [Hc _]. apply Z.leb_le in Hc. exact Hc. }
      assert (Hcb63 : code_bits (code_at s (is_distcode s) didx') <= 63) by lia.
      destruct (blk_DL2a C A (SV0 regs0) m (f_ob f) didx hold1 bits1 R1 HK1 HM Hdidx X11 A14 A25 A26
                  ltac:(lia) ltac:(exact Hh1) Hop16 ltac:(exact Hi) Hcb63)
        as (R2 & Hms2 & HK2 & B11 & B10 & Hfr2).
      eapply SIMRESa_steps; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (IH regs0 R2 m f1 didx'); subst f1; cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob].
      all: try assumption.
      all: try (chase; assumption).
      * split; [subst didx'; lia | exact Hi].
      * unfold FBa. cbn [f_hold f_bits f_in f_out]. lia.
    +
      destruct (blk_BADDa C A (SV0 regs0) m (f_ob f) (f_out f) R1 HK1 HM X19 ltac:(lia)) as (R2 & Hms2 & HKa2 & A6 & Hfr2).
      cbn [SIMRESa]. exists R2. eexists. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      unfold BINVa. cbn [f_in f_out f_hold f_bits f_ob]. split; [exact HKa2|].
      split; [rewrite (Hfr2 13%bv eq_refl); exact X13|]. split; [exact A6|].
      split; [rewrite (Hfr2 25%bv eq_refl); exact A25|]. split; [rewrite (Hfr2 26%bv eq_refl); exact A26|].
      split; [rewrite (Hfr2 3%bv eq_refl); exact X3|]. split; [rewrite (Hfr2 4%bv eq_refl); exact X4|].
      split; [unfold FBa; cbn [f_hold f_bits f_in f_out]; lia|].
      split; [cbn [mg_ok]; right; left; reflexivity|].
      exists m. split; [exact HM | reflexivity].
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
