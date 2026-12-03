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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfFpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF Require Import IfCtxF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF Require Import IfFpTacF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF Require Import IfShF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF Require Import Iff1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF Require Import Iff2.

Local Ltac acc_any :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfFpTac.fpsh RNG ?b _ |- _ => solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfFpTac.acc_shf RNG b _ c X n H); [reflexivity | reflexivity | lia | lia]]
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, ?n) =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ?b _ |- _ => solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfFpTac.acc_base RNG b _ E n H); [lia | lia | lia]]
      end
  end.
Local Ltac symexF_acc ::= first [ acc_fastF | acc_any ].
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state} {c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall} {r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint}.
Variable C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.iff_preA RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.ROD6a_LO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.ROD6a_HI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_of s c r).
Local Notation IN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)).
Local Notation ON := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)).
Local Notation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)).
Local Notation LC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)).
Local Notation DC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s)).
Local Notation LCN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)).
Local Notation DCN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.ffshA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp ZP S I0 P0 WB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a.
Let Hret := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_ret C.
Let Hzin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_zs_in C. Let Hzain := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_zs_ain C. Let Hzout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_zs_out C. Let Hzaout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_zs_aout C. Let Hzst := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_zs_state C.
Let Hsc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_scalars C. Let Hcodes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_codes C. Let Hcodes_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_codes_b C.
Let Hwin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_win C. Let Hwin_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_win_b C. Let Hinp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_in C. Let Hinp_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_in_b C.
Let Hout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_out C. Let Hout_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_out_b C. Let Hrod := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rod C.
Let Hsp0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= sp := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_sp C). Let Hsp1 : sp + 272 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_ZP C).
Let HS0 : 0 < S := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_S C).
Let HI0 : 0 <= I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_WB C)).
Let Hd_spZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_spZ C. Let Hd_spS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_spS C. Let Hd_spI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_spI C. Let Hd_spP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_spP C. Let Hd_spW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_spW C.
Let Hd_PZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_PZ C. Let Hd_PS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_PS C. Let Hd_PI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_PI C. Let Hd_PW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_PW C.
Let Hd_ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_ZS C. Let Hd_ZI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_ZI C. Let Hd_ZW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_ZW C. Let Hd_SI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_SI C. Let Hd_SW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_d_SW C.
Let Hmap_sp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_map_sp C. Let Hmap_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_map_P C. Let Hmap_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_map_Z C. Let Hmap_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_map_S C.
Let Hnin0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_in C)). Let Hnin1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= IN := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_in C)).
Let Hain0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_in C)). Let Hain1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c < 2 ^ 32 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_in C)).
Let Hnout0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_out C). Let Haout0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_out C)).
Let Hroom : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c <= ON := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_out C)).
Let Hbeg0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_start C). Let Hbeg1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_start C).
Let HON : ON < 2 ^ 32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_room C.
Let Hhold0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_hold C). Let Hhold1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_hold C).
Let Hbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_bits C). Let Hbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 64 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_bits C).
Let Hwsize0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_w C)). Let Hwsize1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s < 2 ^ 31 := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_w C)).
Let Hwhave0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s := proj1 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_w C))). Let Hwhave1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_w C))).
Let Hwnext0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s := proj1 (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_w C))). Let Hwnext1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_w C))).
Let Hlenbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_lb C)). Let Hlenbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 15 := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_lb C)).
Let Hdistbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_lb C)). Let Hdistbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s <= 15 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_lb C)).
Let Hsane0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_sane C). Let Hsane1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s < 2 ^ 31 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_sane C).
Let Hlmask0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_lmask_range C). Let Hlmask1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_lmask_range C).
Let Hdmask0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_dmask_range C). Let Hdmask1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_dmask_range C).
Let Hlast0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_last_range C). Let Hlast1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X <= IN + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_last_range C).
Let Hend0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_end_range C). Let Hend1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X <= ON + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_end_range C).
Let Hxbeg0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_beg_range C). Let Hxbeg1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.dc_bounds C)).
Let Hhold64 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ 64 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.lenbits_pow C). Let Hpow_lb1 : 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.distbits_pow C). Let Hpow_db1 : 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.distbits_pow C).
Let Hlmask_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s - 1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_lmask_eq C. Let Hdmask_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s - 1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_dmask_eq C.
Let Hbeg_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c - (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ffx_beg_eq C.
Let HalZ : ZP mod 8 = 0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_align C). Let HalS : S mod 8 = 0 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_align C).
Let HI17 : 0 < I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_hi C).

Let Rgf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rgf C. Let RgZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rgZ C. Let RgS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rgS C. Let RgI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rgI C. Let RgP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rgP C.
Let RgW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rgW C. Let RgL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rgL C. Let RgD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rgD C. Let Rgimg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rgimg C.
Let RsZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rsZ C. Let RsS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rsS C. Let RsI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rsI C. Let RsP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rsP C. Let RsW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rsW C.
Let RsL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rsL C. Let RsD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_rsD C.
Let Rlc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.lc_rng C. Let Rdc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.dc_rng C. Let Rslc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.lc_rsh C. Let Rsdc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.dc_rsh C.
Local Ltac acc_fastF_hook ::= first [ faddr_acc C | win_acc C ].
Let Hrng_f := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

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
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfShF.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).

Local Ltac ct0fin := first [ assumption | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_lencode C) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF.IfCtxF.ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 0); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 1); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 2); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 3); ct0fin] ].

Local Notation KRa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.KREGSa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) LC DC).
Local Notation MEMIa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.MEMINV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) ZP S P0).

Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      match goal with
      | Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a ?n |- _ =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub a n a n x b c Ha Ha ltac:(lia) ltac:(lia) ltac:(lia)); lia
      | Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a ?n, Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?b' ?m' |- _ =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub a n b' m' x b c Ha Hb ltac:(lia) ltac:(lia) ltac:(lia)); lia
      end
  end.

Local Ltac sgn :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => change (2 ^ 3) with 8 in *; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia;
            repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; first [lia | mlia | exfalso; mlia]
  end.

Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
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
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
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
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.

Local Ltac base_of e := lazymatch e with ?x + _ => base_of x | ?x - _ => base_of x | _ => e end.
Local Ltac sh_sep1q :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + ?k1 + 1 <= ?b \/ ?c <= ?x / 2 ^ 3 + ?k2 =>
      let bx := base_of x in let bb := base_of b in
      match goal with
      | Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng bx ?n, Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng bb ?m |- _ =>
          let Hs := fresh "Hs" in
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub bx n bb m x b c Ha Hb ltac:(clear - Ha; lia) ltac:(clear - Hb; lia) ltac:(clear - Hb; lia)) as Hs;
          clear - Hs; lia
      end
  end.

Local Ltac obF_sc_A := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_sc_B := symex_cbn; symex_auto.
Local Ltac obF_acc_A := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_acc_B := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_vb_A := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_vb_B := try exact I; symex_auto.
Local Ltac obF_fb_A := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_fb_B := try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok_A := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac obF_sok_B := try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_pins_A := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_pins_B := try exact I; symex_auto.

Lemma blk_EXITa_h4 : forall regs0 regs m fin fout hold bits, x_last X <= fin - bits / 8 -> x_end X <= fout ->
  KRa regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.fcells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.SAVEDa S P0 WB ZP regs0 X) ->
  (forall x : word, sp <= bv_unsigned x < sp + 272 -> m x <> None) ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 112 -> m x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> m x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m ZP 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S 7176 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1 = ra ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + fin) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 0 <= fin <= IN -> bits / 8 <= fin -> 0 <= fout <= ON ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= fin ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xed0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.exit_mem6 m ZP S I0 P0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X) fin fout hold bits) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + 272)
   /\ (forall k : reg, In k [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R k = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 k)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4
   /\ 0 <= hold mod 2 ^ (bits mod 8) < 2 ^ (bits mod 8).
Proof using C A.
  intros regs0 regs m fin fout hold bits Hc Hd HK HS Wsp WZ WS ShZ ShS H1 H13 H6 H25 H26 Hbits Hhold Hfin Hfinlen Hfout HfinN.
  assert (HxlN : x_last X <= ic_next_in c + 2 ^ 32).
  { clear HS. cbn [x_last ffx_of]. rewrite wrap32_mod. pose proof (Z.mod_pos_bound (ic_avail_in c - 5) (2 ^ 32) ltac:(lia)). lia. }
  assert (Hu : forall k, 0 <= bv_unsigned (getr regs0 k) < 2 ^ 64) by (intros k; apply (u64_range (getr regs0 k))).
  pose proof (Hu 1%bv) as U1. pose proof (Hu 8%bv) as U8. pose proof (Hu 9%bv) as U9. pose proof (Hu 18%bv) as U18. pose proof (Hu 19%bv) as U19.
  pose proof (Hu 20%bv) as U20. pose proof (Hu 21%bv) as U21. pose proof (Hu 22%bv) as U22. pose proof (Hu 23%bv) as U23.
  pose proof (Hu 24%bv) as U24. pose proof (Hu 25%bv) as U25. pose proof (Hu 26%bv) as U26. pose proof (Hu 27%bv) as U27. clear Hu.
  unfold SAVEDa in HS. cbv beta zeta in HS.
  apply fcells_cons_inv in HS as [S264 HS]. apply fcells_cons_inv in HS as [S256 HS]. apply fcells_cons_inv in HS as [S248 HS].
  apply fcells_cons_inv in HS as [S240 HS]. apply fcells_cons_inv in HS as [S232 HS]. apply fcells_cons_inv in HS as [S224 HS].
  apply fcells_cons_inv in HS as [S216 HS]. apply fcells_cons_inv in HS as [S208 HS]. apply fcells_cons_inv in HS as [S200 HS].
  apply fcells_cons_inv in HS as [S192 HS]. apply fcells_cons_inv in HS as [S184 HS]. apply fcells_cons_inv in HS as [S176 HS].
  apply fcells_cons_inv in HS as [S168 HS]. apply fcells_cons_inv in HS as [S160 HS]. apply fcells_cons_inv in HS as [S152 HS].
  apply fcells_cons_inv in HS as [S144 HS]. apply fcells_cons_inv in HS as [S136 HS]. apply fcells_cons_inv in HS as [S128 HS].
  apply fcells_cons_inv in HS as [S120 HS]. apply fcells_cons_inv in HS as [S112 HS]. apply fcells_cons_inv in HS as [S104 HS].
  apply fcells_cons_inv in HS as [S96 HS]. apply fcells_cons_inv in HS as [S88 HS]. apply fcells_cons_inv in HS as [S80 HS].
  apply fcells_cons_inv in HS as [S72 HS]. apply fcells_cons_inv in HS as [S64 HS]. apply fcells_cons_inv in HS as [S56 HS].
  apply fcells_cons_inv in HS as [S48 _].
  unfold cell in S264, S256, S248, S240, S232, S224, S216, S208, S200, S192, S184, S176, S168,
                 S128, S120, S112, S104, S96, S88, S80, S72, S64, S56, S48.
  rewrite shadow_of_div in S128, S112, S96, S80, S56, S48.
  pose proof (Z.mod_pos_bound bits 8 ltac:(lia)) as Hb8.
  pose proof (Z.pow_pos_nonneg 2 (bits mod 8) ltac:(lia) ltac:(lia)) as Hp0.
  pose proof (Z.pow_le_mono_r 2 (bits mod 8) 7 ltac:(lia) ltac:(lia)) as Hp7. change (2 ^ 7) with 128 in Hp7.
  pose proof (Z.mod_pos_bound hold (2 ^ (bits mod 8)) Hp0) as Hhm.
  assert (Hlen : 0 <= bits / 8 < 8) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (L7 : Z.land bits 7 = bits mod 8) by (apply land7_mod; lia).
  assert (NM : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) (bits mod 8)) (-1)) = hold mod 2 ^ (bits mod 8)).
  { rewrite Z.land_comm. apply negmask_land; lia. }
  pose proof (shdiv_lt63 ZP ltac:(lia)) as B0. pose proof (shdiv_lt63 (ZP + 8) ltac:(lia)) as B8.
  pose proof (shdiv_lt63 (ZP + 24) ltac:(lia)) as B24. pose proof (shdiv_lt63 (ZP + 32) ltac:(lia)) as B32.
  pose proof (shdiv_lt63 (S + 96) ltac:(lia)) as B80. pose proof (shdiv_lt63 (S + 104) ltac:(lia)) as B88.
  assert (HZb : ZP + 112 <= 2 ^ 60) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_Z; lia).
  assert (HSb : S + 7176 <= 2 ^ 60) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_S; lia).
  pose proof HK as HK'. kra_destr HK.
  pose proof Hd_spZ as HdspZ. pose proof Hd_spS as HdspS. pose proof Hd_ZS as HdZS. unfold sep in HdspZ, HdspS, HdZS.
  clear_layout.
  destruct (Z.ltb_spec (fin - bits / 8) (x_last X)) as [Hi|Hi]; [exfalso; clear - Hc Hi; lia |].
  destruct (Z.ltb_spec fout (x_end X)) as [Ho|Ho]; [exfalso; clear - Hd Ho; lia |].
  symexF_open s6a_segs (CFG [] [] [EVar 50%nat] [] []) 100%nat
      [false; false; false; false; true; false; false; true; false; false; false; false] exit_rdsA
      [(26, EVar 32%nat); (13, EAdd (EVar 33%nat) (EVar 34%nat)); (6, EAdd (EVar 35%nat) (EVar 36%nat)); (25, EVar 37%nat);
       (18, EAdd (EVar 33%nat) (EVar 38%nat)); (16, EAdd (EVar 35%nat) (EVar 39%nat)); (12, EVar 40%nat); (2, EVar 41%nat)]
      [(32%nat, 64); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 2^64); (38%nat, 2^64); (39%nat, 2^64);
       (40%nat, 2^62); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 2^63);
       (45%nat, 2^63); (46%nat, 2^63); (47%nat, 2^63); (48%nat, 2^63); (49%nat, 2^63);
       (50%nat, 2^64); (51%nat, 2^64); (52%nat, 2^64); (53%nat, 2^64); (54%nat, 2^64); (55%nat, 2^64); (56%nat, 2^64); (57%nat, 2^64);
       (58%nat, 2^64); (59%nat, 2^64); (60%nat, 2^64); (61%nat, 2^64); (62%nat, 2^64)] NoRegions
      [bits; I0; fin; P0; fout; hold; x_last X; x_end X; ZP; sp;
       ZP / 2 ^ 3 + 2147450880; (ZP + 8) / 2 ^ 3 + 2147450880; (ZP + 32) / 2 ^ 3 + 2147450880;
       (ZP + 24) / 2 ^ 3 + 2147450880; (S + 96) / 2 ^ 3 + 2147450880; S + 96; (S + 104) / 2 ^ 3 + 2147450880; S + 104;
       bv_unsigned (getr regs0 1%bv); bv_unsigned (getr regs0 8%bv); bv_unsigned (getr regs0 9%bv); bv_unsigned (getr regs0 18%bv);
       bv_unsigned (getr regs0 19%bv); bv_unsigned (getr regs0 20%bv); bv_unsigned (getr regs0 21%bv); bv_unsigned (getr regs0 22%bv);
       bv_unsigned (getr regs0 23%bv); bv_unsigned (getr regs0 24%bv); bv_unsigned (getr regs0 25%bv); bv_unsigned (getr regs0 26%bv);
       bv_unsigned (getr regs0 27%bv)] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xed0)) : word) m s6a_rom) R HR Hfr Hms.

  6: obF_acc_A.
  41: try obF_acc_B.
  40: try obF_acc_B.
  39: try obF_acc_B.
  38: try obF_acc_B.
  37: try obF_acc_B.
  36: try obF_acc_B.
  35: try obF_acc_B.
  34: try obF_acc_B.
  33: try obF_acc_B.
  32: try obF_acc_B.
  31: try obF_acc_B.
  30: try obF_acc_B.
  29: try obF_acc_B.
  28: try obF_acc_B.
  27: try obF_acc_B.
  26: try obF_acc_B.
  25: try obF_acc_B.
  24: try obF_acc_B.
  23: try obF_acc_B.
  22: try obF_acc_B.
  21: try obF_acc_B.
  20: try obF_acc_B.
  19: try obF_acc_B.
  18: try obF_acc_B.
  17: try obF_acc_B.
  16: try obF_acc_B.
  15: try obF_acc_B.
  14: try obF_acc_B.
  13: try obF_acc_B.
  12: try obF_acc_B.
  11: try obF_acc_B.
  10: try obF_acc_B.
  9: try obF_acc_B.
  8: try obF_acc_B.
  7: try obF_acc_B.
  6: try obF_acc_B.
  5: obF_sok_A.
  21: try obF_sok_B.
  20: try obF_sok_B.
  19: try obF_sok_B.
  18: try obF_sok_B.
  17: try obF_sok_B.
  16: try obF_sok_B.
  15: try obF_sok_B.
  14: try obF_sok_B.
  13: try obF_sok_B.
  12: try obF_sok_B.
  11: try obF_sok_B.
  10: try obF_sok_B.
  9: try obF_sok_B.
  8: try obF_sok_B.
  7: try obF_sok_B.
  6: try obF_sok_B.
  5: try obF_sok_B.
  4: obF_fb_A.
  4: try obF_fb_B.
  3: obF_vb_A.
  65: try obF_vb_B.
  64: try obF_vb_B.
  63: try obF_vb_B.
  62: try obF_vb_B.
  61: try obF_vb_B.
  60: try obF_vb_B.
  59: try obF_vb_B.
  58: try obF_vb_B.
  57: try obF_vb_B.
  56: try obF_vb_B.
  55: try obF_vb_B.
  54: try obF_vb_B.
  53: try obF_vb_B.
  52: try obF_vb_B.
  51: try obF_vb_B.
  50: try obF_vb_B.
  49: try obF_vb_B.
  48: try obF_vb_B.
  47: try obF_vb_B.
  46: try obF_vb_B.
  45: try obF_vb_B.
  44: try obF_vb_B.
  43: try obF_vb_B.
  42: try obF_vb_B.
  41: try obF_vb_B.
  40: try obF_vb_B.
  39: try obF_vb_B.
  38: try obF_vb_B.
  37: try obF_vb_B.
  36: try obF_vb_B.
  35: try obF_vb_B.
  34: try obF_vb_B.
  33: try obF_vb_B.
  32: try obF_vb_B.
  31: try obF_vb_B.
  30: try obF_vb_B.
  29: try obF_vb_B.
  28: try obF_vb_B.
  27: try obF_vb_B.
  26: try obF_vb_B.
  25: try obF_vb_B.
  24: try obF_vb_B.
  23: try obF_vb_B.
  22: try obF_vb_B.
  21: try obF_vb_B.
  20: try obF_vb_B.
  19: try obF_vb_B.
  18: try obF_vb_B.
  17: try obF_vb_B.
  16: try obF_vb_B.
  15: try obF_vb_B.
  14: try obF_vb_B.
  13: try obF_vb_B.
  12: try obF_vb_B.
  11: try obF_vb_B.
  10: try obF_vb_B.
  9: try obF_vb_B.
  8: try obF_vb_B.
  7: try obF_vb_B.
  6: try obF_vb_B.
  5: try obF_vb_B.
  4: try obF_vb_B.
  3: try obF_vb_B.
  2: obF_pins_A.
  10: try obF_pins_B.
  9: try obF_pins_B.
  8: try obF_pins_B.
  7: try obF_pins_B.
  6: try obF_pins_B.
  5: try obF_pins_B.
  4: try obF_pins_B.
  3: try obF_pins_B.
  2: try obF_pins_B.
  1: obF_sc_A.
  52: try obF_sc_B.
  51: try obF_sc_B.
  50: try obF_sc_B.
  49: try obF_sc_B.
  48: try obF_sc_B.
  47: try obF_sc_B.
  46: try obF_sc_B.
  45: try obF_sc_B.
  44: try obF_sc_B.
  43: try obF_sc_B.
  42: try obF_sc_B.
  41: try obF_sc_B.
  40: try obF_sc_B.
  39: try obF_sc_B.
  38: try obF_sc_B.
  37: try obF_sc_B.
  36: try obF_sc_B.
  35: try obF_sc_B.
  34: try obF_sc_B.
  33: try obF_sc_B.
  32: try obF_sc_B.
  31: try obF_sc_B.
  30: try obF_sc_B.
  29: try obF_sc_B.
  28: try obF_sc_B.
  27: try obF_sc_B.
  26: try obF_sc_B.
  25: try obF_sc_B.
  24: try obF_sc_B.
  23: try obF_sc_B.
  22: try obF_sc_B.
  21: try obF_sc_B.
  20: try obF_sc_B.
  19: try obF_sc_B.
  18: try obF_sc_B.
  17: try obF_sc_B.
  16: try obF_sc_B.
  15: try obF_sc_B.
  14: try obF_sc_B.
  13: try obF_sc_B.
  12: try obF_sc_B.
  11: try obF_sc_B.
  10: try obF_sc_B.
  9: try obF_sc_B.
  8: try obF_sc_B.
  7: try obF_sc_B.
  6: try obF_sc_B.
  5: try obF_sc_B.
  4: try obF_sc_B.
  3: try obF_sc_B.
  2: try obF_sc_B.
  1: try obF_sc_B.
  19: try side.
  18: try side.
  17: try side.
  16: try side.
  15: try side.
  14: try side.
  13: try side.
  12: try side.
  11: try side.
  10: try side.
  9: try side.
  8: try side.
  7: try side.
  6: try side.
  5: try side.
  4: try side.
  3: try side.
  2: try side.
  1: try side.
  all: try sh_sep.
  19: try first [sh_sep1q | sh_sep1].
  18: try first [sh_sep1q | sh_sep1].
  17: try first [sh_sep1q | sh_sep1].
  16: try first [sh_sep1q | sh_sep1].
  15: try first [sh_sep1q | sh_sep1].
  14: try first [sh_sep1q | sh_sep1].
  13: try first [sh_sep1q | sh_sep1].
  12: try first [sh_sep1q | sh_sep1].
  11: try first [sh_sep1q | sh_sep1].
  10: try first [sh_sep1q | sh_sep1].
  9: try first [sh_sep1q | sh_sep1].
  8: try first [sh_sep1q | sh_sep1].
  7: try first [sh_sep1q | sh_sep1].
  6: try first [sh_sep1q | sh_sep1].
  5: try first [sh_sep1q | sh_sep1].
  4: try first [sh_sep1q | sh_sep1].
  3: try first [sh_sep1q | sh_sep1].
  2: try first [sh_sep1q | sh_sep1].
  1: try first [sh_sep1q | sh_sep1].
  13: try sh_rd.
  12: try sh_rd.
  11: try sh_rd.
  10: try sh_rd.
  9: try sh_rd.
  8: try sh_rd.
  7: try sh_rd.
  6: try sh_rd.
  5: try sh_rd.
  4: try sh_rd.
  3: try sh_rd.
  2: try sh_rd.
  1: try sh_rd.
  7: try first [ lazymatch goal with |- Z.lxor (if 0 <? ?a then 1 else 0) (if Z.lxor ?o ?k <? 1 then 1 else 0) <> 0 => let Ha := fresh "Ha" in let Hb := fresh "Hb" in let HE := fresh "HE" in destruct (Z.ltb_spec 0 a) as [Ha|Ha]; [| exfalso; clear - Ha HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia]; destruct (Z.ltb_spec (Z.lxor o k) 1) as [Hb|Hb]; [exfalso | discriminate]; assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | exact Hb]); change (2 ^ 3) with 8 in HE; clear - HE HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia end | ub_nullkeep ].
  6: try first [ lazymatch goal with |- Z.lxor (if 0 <? ?a then 1 else 0) (if Z.lxor ?o ?k <? 1 then 1 else 0) <> 0 => let Ha := fresh "Ha" in let Hb := fresh "Hb" in let HE := fresh "HE" in destruct (Z.ltb_spec 0 a) as [Ha|Ha]; [| exfalso; clear - Ha HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia]; destruct (Z.ltb_spec (Z.lxor o k) 1) as [Hb|Hb]; [exfalso | discriminate]; assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | exact Hb]); change (2 ^ 3) with 8 in HE; clear - HE HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia end | ub_nullkeep ].
  5: try first [ lazymatch goal with |- Z.lxor (if 0 <? ?a then 1 else 0) (if Z.lxor ?o ?k <? 1 then 1 else 0) <> 0 => let Ha := fresh "Ha" in let Hb := fresh "Hb" in let HE := fresh "HE" in destruct (Z.ltb_spec 0 a) as [Ha|Ha]; [| exfalso; clear - Ha HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia]; destruct (Z.ltb_spec (Z.lxor o k) 1) as [Hb|Hb]; [exfalso | discriminate]; assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | exact Hb]); change (2 ^ 3) with 8 in HE; clear - HE HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia end | ub_nullkeep ].
  4: try first [ lazymatch goal with |- Z.lxor (if 0 <? ?a then 1 else 0) (if Z.lxor ?o ?k <? 1 then 1 else 0) <> 0 => let Ha := fresh "Ha" in let Hb := fresh "Hb" in let HE := fresh "HE" in destruct (Z.ltb_spec 0 a) as [Ha|Ha]; [| exfalso; clear - Ha HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia]; destruct (Z.ltb_spec (Z.lxor o k) 1) as [Hb|Hb]; [exfalso | discriminate]; assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | exact Hb]); change (2 ^ 3) with 8 in HE; clear - HE HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia end | ub_nullkeep ].
  3: try first [ lazymatch goal with |- Z.lxor (if 0 <? ?a then 1 else 0) (if Z.lxor ?o ?k <? 1 then 1 else 0) <> 0 => let Ha := fresh "Ha" in let Hb := fresh "Hb" in let HE := fresh "HE" in destruct (Z.ltb_spec 0 a) as [Ha|Ha]; [| exfalso; clear - Ha HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia]; destruct (Z.ltb_spec (Z.lxor o k) 1) as [Hb|Hb]; [exfalso | discriminate]; assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | exact Hb]); change (2 ^ 3) with 8 in HE; clear - HE HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia end | ub_nullkeep ].
  2: try first [ lazymatch goal with |- Z.lxor (if 0 <? ?a then 1 else 0) (if Z.lxor ?o ?k <? 1 then 1 else 0) <> 0 => let Ha := fresh "Ha" in let Hb := fresh "Hb" in let HE := fresh "HE" in destruct (Z.ltb_spec 0 a) as [Ha|Ha]; [| exfalso; clear - Ha HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia]; destruct (Z.ltb_spec (Z.lxor o k) 1) as [Hb|Hb]; [exfalso | discriminate]; assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | exact Hb]); change (2 ^ 3) with 8 in HE; clear - HE HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia end | ub_nullkeep ].
  1: try first [ lazymatch goal with |- Z.lxor (if 0 <? ?a then 1 else 0) (if Z.lxor ?o ?k <? 1 then 1 else 0) <> 0 => let Ha := fresh "Ha" in let Hb := fresh "Hb" in let HE := fresh "HE" in destruct (Z.ltb_spec 0 a) as [Ha|Ha]; [| exfalso; clear - Ha HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia]; destruct (Z.ltb_spec (Z.lxor o k) 1) as [Hb|Hb]; [exfalso | discriminate]; assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; change (2 ^ 3) with 8; lia | exact Hb]); change (2 ^ 3) with 8 in HE; clear - HE HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia end | ub_nullkeep ].
  6: first [ lazymatch goal with |- @ex _ _ => idtac end | (change (2 ^ 3) with 8; rewrite ?Z.mod_small by (clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia); clear - Hc Hd Hi Ho HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia) | guards ].
  5: first [ lazymatch goal with |- @ex _ _ => idtac end | (change (2 ^ 3) with 8; rewrite ?Z.mod_small by (clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia); clear - Hc Hd Hi Ho HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia) | guards ].
  4: first [ lazymatch goal with |- @ex _ _ => idtac end | (change (2 ^ 3) with 8; rewrite ?Z.mod_small by (clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia); clear - Hc Hd Hi Ho HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia) | guards ].
  3: first [ lazymatch goal with |- @ex _ _ => idtac end | (change (2 ^ 3) with 8; rewrite ?Z.mod_small by (clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia); clear - Hc Hd Hi Ho HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia) | guards ].
  2: first [ lazymatch goal with |- @ex _ _ => idtac end | (change (2 ^ 3) with 8; rewrite ?Z.mod_small by (clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia); clear - Hc Hd Hi Ho HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia) | guards ].
  1: first [ lazymatch goal with |- @ex _ _ => idtac end | (change (2 ^ 3) with 8; rewrite ?Z.mod_small by (clear - HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia); clear - Hc Hd Hi Ho HI0 HI1 HI17 Hfin Hfinlen Hlen Hlast0 Hlast1 Hfout HP0 HP1 Hend0 Hend1 HON; lia) | guards ].
  all: try sgn.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "EXITA-LEFT" G end.
  all: rewrite H1 in Hms.
  all: exists R; split;
    [ match type of Hms with mstepsF _ _ _ (mkst _ _ ?mm _) =>
        match goal with |- mstepsF _ _ _ (mkst _ _ ?em _) => replace em with mm; [exact Hms|] end end;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.exit_mem6; change (2 ^ 3) with 8;
      first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.wb_congr; [| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.le_congr; first [rewrite L7; reflexivity | lia]] ];
      first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.wb_congr; [| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.le_congr; first [exact NM | rewrite L7, NM; reflexivity | rewrite L7; exact NM]] ];
      first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.wb_congr; [| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.le4_wrap32; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.le4_eqm; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.eqm32_szwrap_add;
                                        apply (f_equal (fun z => z mod 2 ^ 32)); lia] ];
      first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.wb_congr; [| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.le4_wrap32; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.le4_eqm; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.eqm32_szwrap_add;
                                        apply (f_equal (fun z => z mod 2 ^ 32)); lia] ];
      first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.wb_congr; [| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.le_congr; lia] ];
      first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.wb_congr; [reflexivity | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_6.le_congr; lia] ]
    | ].
  all: symex_reg HR (2%bv : reg) as A2.
  all: split; [rewrite A2; f_equal; lia|].
  all: split;
    [ intros k Hk; cbn in Hk;
      repeat (destruct Hk as [<-|Hk]; [lazymatch goal with |- getr _ ?n = _ => let Q := fresh in symex_reg HR n as Q; rewrite Q; first [reflexivity | apply zw_u] end|]);
      destruct Hk
    | ].
  all: split; [apply Hfr; reflexivity|].
  all: split; [apply Hfr; reflexivity|].
  all: exact Hhm.
Qed.
End Walk.
End FXG.
