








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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_5I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4Wk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfFpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfbSrc.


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
Local Ltac symexF_acc ::= first [ acc_fast | acc_any ].
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ => Ltac2.Std.clear
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
Ltac symex_auto ::=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state} {c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall} {r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint}.
Variable C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.iff_pre_wA RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_LO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_HI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_of s c r).
Local Notation IN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)).
Local Notation ON := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)).
Local Notation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)).
Local Notation LC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)).
Local Notation DC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s)).
Local Notation LCN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)).
Local Notation DCN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.ffshA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp ZP S I0 P0 WB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX.
Let Hret := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_ret C.
Let Hzin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_in C. Let Hzain := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_ain C. Let Hzout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_out C. Let Hzaout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_aout C. Let Hzst := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_state C.
Let Hsc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_scalars C. Let Hcodes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_codes C. Let Hcodes_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_codes_b C.
Let Hwin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_win C. Let Hwin_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_win_b C. Let Hinp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_in C. Let Hinp_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_in_b C.
Let Hout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_out C. Let Hout_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_out_b C. Let Hrod := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rod C.
Let Hsp0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= sp := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_sp C). Let Hsp1 : sp + 272 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_ZP C).
Let HS0 : 0 < S := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_S C).
Let HI0 : 0 <= I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_WB C)).
Let Hd_spZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_spZ C. Let Hd_spS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_spS C. Let Hd_spI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_spI C. Let Hd_spP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_spP C. Let Hd_spW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_spW C.
Let Hd_PZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_PZ C. Let Hd_PS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_PS C. Let Hd_PI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_PI C. Let Hd_PW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_PW C.
Let Hd_ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_ZS C. Let Hd_ZI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_ZI C. Let Hd_ZW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_ZW C. Let Hd_SI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_SI C. Let Hd_SW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_SW C.
Let Hmap_sp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_map_sp C. Let Hmap_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_map_P C. Let Hmap_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_map_Z C. Let Hmap_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_map_S C.
Let Hnin0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_in C)). Let Hnin1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= IN := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_in C)).
Let Hain0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_in C)). Let Hain1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c < 2 ^ 32 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_in C)).
Let Hnout0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_out C). Let Haout0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_out C)).
Let Hroom : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c <= ON := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_out C)).
Let Hbeg0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_start C). Let Hbeg1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_start C).
Let HON : ON < 2 ^ 32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_room C.
Let Hhold0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_hold C). Let Hhold1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_hold C).
Let Hbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_bits C). Let Hbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 64 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_bits C).
Let Hwsize0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C)). Let Hwsize1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s < 2 ^ 31 := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C)).
Let Hwhave0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s := proj1 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C))). Let Hwhave1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C))).
Let Hwnext0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s := proj1 (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C))). Let Hwnext1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C))).
Let Hlenbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_lb C)). Let Hlenbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 15 := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_lb C)).
Let Hdistbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_lb C)). Let Hdistbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s <= 15 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_lb C)).
Let Hsane0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_sane C). Let Hsane1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s < 2 ^ 31 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_sane C).
Let Hlmask0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_lmask_range C). Let Hlmask1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_lmask_range C).
Let Hdmask0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_dmask_range C). Let Hdmask1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_dmask_range C).
Let Hlast0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_last_range C). Let Hlast1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X <= IN + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_last_range C).
Let Hend0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_end_range C). Let Hend1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X <= ON + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_end_range C).
Let Hxbeg0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_beg_range C). Let Hxbeg1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.dc_bounds C)).
Let Hhold64 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ 64 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.lenbits_pow C). Let Hpow_lb1 : 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.distbits_pow C). Let Hpow_db1 : 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.distbits_pow C).
Let Hlmask_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s - 1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_lmask_eq C. Let Hdmask_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s - 1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_dmask_eq C.
Let Hbeg_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c - (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_beg_eq C.
Let HalZ : ZP mod 8 = 0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_align C). Let HalS : S mod 8 = 0 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_align C).
Let HI17 : 0 < I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_hi C).
(* the footprint (J6BA/IfwCtxA's record, J6BA/IfwShA's code tables) *)
Let Rgf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgf C. Let RgZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgZ C. Let RgS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgS C. Let RgI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgI C. Let RgP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgP C.
Let RgW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgW C. Let RgL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgL C. Let RgD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgD C. Let Rgimg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgimg C.
Let RsZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsZ C. Let RsS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsS C. Let RsI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsI C. Let RsP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsP C. Let RsW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsW C.
Let RsL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsL C. Let RsD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsD C.
Let Rlc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.lc_rng C. Let Rdc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.dc_rng C. Let Rslc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.lc_rsh C. Let Rsdc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.dc_rsh C.
Let Hrng_f := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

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
(* the shadow facts on the memory m of a block (IfShA.memi_shf) *)
Local Ltac shf SV m ob HM :=
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).

(* a code-table entry byte's shadow read (IfShA.ctab_sh0_rd), at whichever of the entry's 4 bytes the goal names *)
Local Ltac ct0fin := first [ assumption | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_lencode C) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S cp i 0); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S cp i 1); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S cp i 2); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S cp i 3); ct0fin] ].

Local Notation KRa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.KREGSa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) LC DC).
Local Notation MEMIa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.MEMINV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) ZP S P0).

Local Notation KC := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_3.KCa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K20 & K12 & K22 & K18 & K16 & K17 & K27 & K31 & K21 & K23 & K1 & K8 & K9).

Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.
Local Ltac slow1 x k E Ha := first [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.addr_slow1 x k ltac:(lia) Ha E) | pose proof I ].
Local Ltac post_bnd := first [ lia | rewrite ?Z.mod_small by lia; lia | mlia ].

(** The both three-byte copy loop (L127529 .. L127597). Registers: the source's start `from` in s8 (the window or
    the output), out's start in t1, the index j in a0, len in a5. The cut list is If6a_9.v's fastCc. Six trap
    checks a turn: 2 in the first byte, 3 in the second (the third stands after that byte's store, L127559), 1 in
    the third. *)

(** the source byte's shadow check, whichever buffer the source is in (window: shz WB WN; output: shz P0 ON) *)
(* NEW (the trap checks `pointer + 1 is not below 2` need it): a source address is not null *)
(** C3 segment 0: +0xb14 .. +0xb54, src = s8 + j (a1), dst = t1 + j (t0), their successors in t3 / t5 with the two
    trap checks L127532, L127535 *)
(** C3 segment 1: +0xb54 .. +0xb90, the second byte (t3 = src + 1, t5 = dst + 1): two trap checks before it
    (L127546, L127547), one after its store (L127559), then t5 := dst + 2 *)
(** C3 segment 2: +0xb90 .. +0xb14 (another turn) / +0xc1c, the third byte with its trap check (L127561), len -= 3,
    j += 3 *)
Local Ltac frs Hr := first [ reflexivity | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain3 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac via1 Ha H :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.

(** C3a: +0xb10 .. +0xb14, the index a0 := 0 *)
Lemma blk_C3aA : forall m regs, KC regs ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb10)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb14)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using.
  intros m regs HK. pose proof HK as HK'. kca_destr HK. clear_layout.
  symexF s6a_segs fastCc 3%nat NoDirs NoReads (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb10)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side.
  exists R. split; [exact Hms|]. split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A10; rewrite A10; reflexivity | fr_weak Hfr].
Qed.

(** one turn of the copy3 loop: three bytes *)












(** back-mode copy sources (InfBack.cp1_bk): the source fr is the output byte out[fidx fr], at P0 + fidx fr, with
    J6S's src_ok at window length ON (src_ok_fidx / fval_byte_bk / src_read_bk: J6BA/IfwShA) *)
Lemma faddr_range_bk : forall bnd fr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.src_ok ON bnd fr -> bnd <= ON -> 0 <= (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) /\ (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) + 1 < 2 ^ 63.
Proof using HP0 HP1 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0. intros bnd fr H Hb. pose proof (src_ok_fidx bnd fr H Hb). lia. Qed.

Lemma src_sh_byte_bk : forall SV m ob bnd fr, MEMIa SV m ob -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.src_ok ON bnd fr -> bnd <= ON ->
  exists k, 0 <= k < 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr)) k
    /\ exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof using A HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0.
  intros SV m ob bnd fr HM Hs Hb. pose proof (src_ok_fidx bnd fr Hs Hb) as Hi.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).
  specialize (ShP ltac:(lia)). apply (sh_byte s6a_segs m P0 ON); [exact ShP | lia | lia | lia | lia].
Qed.

Lemma faddr_bnd_bk : forall bnd fr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.src_ok ON bnd fr -> bnd <= ON -> 0 <= (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) /\ (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) + 1 < 2 ^ 63.
Proof using HP0 HP1 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0. intros bnd fr H Hb. exact (faddr_range_bk bnd fr H Hb). Qed.

(* the back twin of b2's faddr_pos: a source address is not null *)
Lemma faddr_pos_bk : forall bnd fr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.src_ok ON bnd fr -> bnd <= ON -> 0 < (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr).
Proof using HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0. intros bnd fr H Hb. pose proof (src_ok_fidx bnd fr H Hb). lia. Qed.

(** C3 segment 0, back mode: +0xb14 .. +0xb54 *)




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
Lemma blk_C3b0a_bk : forall SV m ob fr fout (j : nat) regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.of_nat j) ->
  0 <= (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) -> Z.of_nat j < 2 ^ 31 -> 0 <= fout -> fout + Z.of_nat j + 1 <= ON -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.src_ok ON (fout + Z.of_nat j) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb14)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb54)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob (fout + Z.of_nat j) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) + Z.of_nat j) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) + Z.of_nat j + 1)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout + Z.of_nat j) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout + Z.of_nat j + 1)
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 7; 11; 14; 28; 29; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HP1 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP.
  intros SV m ob fr fout j regs HK HM H24 H6 H10 Fa0 Hj Hfo Hfo1 Hsrc.
  pose proof (fval_byte_bk SV m ob (fout + Z.of_nat j) (fr_add fr j) HM Hsrc ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C SV m ob (fout + Z.of_nat j) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (faddr_bnd_bk _ _ Hsrc ltac:(lia)) as Fa. rewrite fidx_add, Z.add_assoc in Fa.
  pose proof (faddr_pos_bk _ _ Hsrc ltac:(lia)) as Fp. rewrite fidx_add, Z.add_assoc in Fp.
  pose proof (src_ok_fidx _ _ Hsrc ltac:(lia)) as Hfi. rewrite fidx_add in Hfi.
  destruct (src_sh_byte_bk SV m ob _ _ HM Hsrc ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1). rewrite fidx_add, Z.add_assoc in Ha1, RK1.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K20.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fout + Z.of_nat j) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 ((P0 + fidx fr) + Z.of_nat j) k1 E1 Ha1; slow1 (P0 + fout + Z.of_nat j) k2 E2 Ha2.
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCc 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(24, EVar 32%nat); (6, EVar 33%nat); (10, EVar 34%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 8); (36%nat, 8); (37%nat, 256)] NoRegions
      [(P0 + fidx fr); P0 + fout; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr j))] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb14)) : word) m s6a_rom) R HR Hfr Hms).
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCc 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(24, EVar 32%nat); (6, EVar 33%nat); (10, EVar 34%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 8); (36%nat, 8); (37%nat, 256)] NoRegions
      [(P0 + fidx fr); P0 + fout; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr j))] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb14)) : word) m s6a_rom) R HR Hfr Hms).
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCc 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(24, EVar 32%nat); (6, EVar 33%nat); (10, EVar 34%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 8); (36%nat, 8); (37%nat, 256)] NoRegions
      [(P0 + fidx fr); P0 + fout; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr j))] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb14)) : word) m s6a_rom) R HR Hfr Hms).
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCc 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(24, EVar 32%nat); (6, EVar 33%nat); (10, EVar 34%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 8); (36%nat, 8); (37%nat, 256)] NoRegions
      [(P0 + fidx fr); P0 + fout; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr j))] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb14)) : word) m s6a_rom) R HR Hfr Hms).
  27: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  26: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  25: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  24: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  23: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  22: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  20: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  19: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  18: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  17: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  16: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  15: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  13: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  12: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  11: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  10: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  9: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  8: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  all: try side.
  all: try (eapply (src_read_bk SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite fidx_add; lia]).
  12: try post_bnd.
  11: try post_bnd.
  10: try post_bnd.
  9: try post_bnd.
  8: try post_bnd.
  7: try post_bnd.
  6: try post_bnd.
  5: try post_bnd.
  4: try post_bnd.
  3: try post_bnd.
  2: try post_bnd.
  1: try post_bnd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "C3B0-BK-LEFT" G end.
  all: replace (P0 + fout + Z.of_nat j) with (P0 + (fout + Z.of_nat j)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [exact HM1|].
  all: symex_reg HR (11%bv : reg) as A11; symex_reg HR (28%bv : reg) as A28; symex_reg HR (5%bv : reg) as A5; symex_reg HR (30%bv : reg) as A30.
  all: split; [rewrite A11; f_equal; post_bnd|]. all: split; [rewrite A28; f_equal; post_bnd|].
  all: split; [rewrite A5; f_equal; post_bnd|]. all: split; [rewrite A30; f_equal; post_bnd|]. all: fr_weak Hfr.
Qed.

(** C3 segment 1, back mode: +0xb54 .. +0xb90 *)
Lemma blk_C3b1a_bk : forall SV m ob fr fout (j : nat) regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) + Z.of_nat j + 1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout + Z.of_nat j + 1) ->
  0 <= (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) -> Z.of_nat j < 2 ^ 31 -> 0 <= fout -> fout + Z.of_nat j + 2 <= ON -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.src_ok ON (fout + Z.of_nat j + 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr (j + 1)) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb54)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb90)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob (fout + Z.of_nat j + 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr (j + 1)))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) + Z.of_nat j + 2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout + Z.of_nat j + 2)
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [7; 14; 28; 29; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HP1 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP.
  intros SV m ob fr fout j regs HK HM H28 H30 Fa0 Hj Hfo Hfo1 Hsrc.
  pose proof (fval_byte_bk SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1)) HM Hsrc ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C SV m ob (fout + Z.of_nat j + 1) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (faddr_bnd_bk _ _ Hsrc ltac:(lia)) as Fa. rewrite fidx_add, Z.add_assoc, Nat2Z.inj_add in Fa.
  pose proof (src_ok_fidx _ _ Hsrc ltac:(lia)) as Hfi. rewrite fidx_add in Hfi.
  destruct (src_sh_byte_bk SV m ob _ _ HM Hsrc ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1). rewrite fidx_add, Z.add_assoc, Nat2Z.inj_add in Ha1, RK1.
  replace ((P0 + fidx fr) + (Z.of_nat j + Z.of_nat 1)) with ((P0 + fidx fr) + Z.of_nat j + 1) in Ha1, RK1 by lia.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K20.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fout + Z.of_nat j + 1) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 ((P0 + fidx fr) + Z.of_nat j + 1) k1 E1 Ha1; slow1 (P0 + fout + Z.of_nat j + 1) k2 E2 Ha2.
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCc 40%nat ([false; false] ++ d1 ++ d2 ++ [false]) [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
      [(28, EVar 32%nat); (30, EVar 33%nat); (20, ELit 2147450880); (31, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 8); (35%nat, 8); (36%nat, 256)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j + 1; P0 + fout + Z.of_nat j + 1; k1; k2; arr_get ob (fidx (fr_add fr (j + 1)))] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb54)) : word) m s6a_rom) R HR Hfr Hms).
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCc 40%nat ([false; false] ++ d1 ++ d2 ++ [false]) [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
      [(28, EVar 32%nat); (30, EVar 33%nat); (20, ELit 2147450880); (31, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 8); (35%nat, 8); (36%nat, 256)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j + 1; P0 + fout + Z.of_nat j + 1; k1; k2; arr_get ob (fidx (fr_add fr (j + 1)))] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb54)) : word) m s6a_rom) R HR Hfr Hms).
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCc 40%nat ([false; false] ++ d1 ++ d2 ++ [false]) [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
      [(28, EVar 32%nat); (30, EVar 33%nat); (20, ELit 2147450880); (31, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 8); (35%nat, 8); (36%nat, 256)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j + 1; P0 + fout + Z.of_nat j + 1; k1; k2; arr_get ob (fidx (fr_add fr (j + 1)))] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb54)) : word) m s6a_rom) R HR Hfr Hms).
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCc 40%nat ([false; false] ++ d1 ++ d2 ++ [false]) [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
      [(28, EVar 32%nat); (30, EVar 33%nat); (20, ELit 2147450880); (31, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 8); (35%nat, 8); (36%nat, 256)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j + 1; P0 + fout + Z.of_nat j + 1; k1; k2; arr_get ob (fidx (fr_add fr (j + 1)))] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb54)) : word) m s6a_rom) R HR Hfr Hms).
  27: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  26: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  25: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  24: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  23: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  22: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  20: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  19: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  18: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  17: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  16: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  15: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  13: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  12: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  11: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  10: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  9: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  8: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  all: try side.
  all: try (eapply (src_read_bk SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite fidx_add, Z.add_assoc, Nat2Z.inj_add; lia]).
  12: try post_bnd.
  11: try post_bnd.
  10: try post_bnd.
  9: try post_bnd.
  8: try post_bnd.
  7: try post_bnd.
  6: try post_bnd.
  5: try post_bnd.
  4: try post_bnd.
  3: try post_bnd.
  2: try post_bnd.
  1: try post_bnd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "C3B1-BK-LEFT" G end.
  all: replace (P0 + fout + Z.of_nat j + 1) with (P0 + (fout + Z.of_nat j + 1)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [exact HM1|].
  all: symex_reg HR (28%bv : reg) as A28; symex_reg HR (30%bv : reg) as A30.
  all: split; [rewrite A28; f_equal; post_bnd|]. all: split; [rewrite A30; f_equal; post_bnd|]. all: fr_weak Hfr.
Qed.

(** C3 segment 2, back mode: +0xb90 .. +0xb14 (another turn) / +0xc1c *)
Lemma blk_C3b2a_bk : forall SV m ob fr fout (j : nat) len regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) + Z.of_nat j) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout + Z.of_nat j) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) + Z.of_nat j + 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout + Z.of_nat j + 2) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.of_nat j) ->
  0 <= (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) -> Z.of_nat j < 2 ^ 31 -> 0 <= fout -> fout + Z.of_nat j + 3 <= ON -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.src_ok ON (fout + Z.of_nat j + 2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr (j + 2)) ->
  3 <= len < 2 ^ 17 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb90)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <? len - 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb14)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xc1c)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob (fout + Z.of_nat j + 2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr (j + 2)))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (len - 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.of_nat j + 3)
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 7; 10; 11; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HP0 HP1 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP.
  intros SV m ob fr fout j len regs HK HM H11 H5 H28 H30 H15 H10 Fa0 Hj Hfo Hfo1 Hsrc Hlen.
  pose proof (fval_byte_bk SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2)) HM Hsrc ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C SV m ob (fout + Z.of_nat j + 2) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (faddr_bnd_bk _ _ Hsrc ltac:(lia)) as Fa. rewrite fidx_add, Z.add_assoc, Nat2Z.inj_add in Fa.
  pose proof (src_ok_fidx _ _ Hsrc ltac:(lia)) as Hfi. rewrite fidx_add in Hfi.
  destruct (src_sh_byte_bk SV m ob _ _ HM Hsrc ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1). rewrite fidx_add, Z.add_assoc, Nat2Z.inj_add in Ha1, RK1.
  replace ((P0 + fidx fr) + (Z.of_nat j + Z.of_nat 2)) with ((P0 + fidx fr) + Z.of_nat j + 2) in Ha1, RK1 by lia.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K20.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fout + Z.of_nat j + 2) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.ltb_spec 2 (len - 3)) as [Hc|Hc];
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 ((P0 + fidx fr) + Z.of_nat j + 2) k1 E1 Ha1; slow1 (P0 + fout + Z.of_nat j + 2) k2 E2 Ha2.
  8: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCc 40%nat ([false] ++ d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (5, EVar 33%nat); (15, EVar 34%nat); (10, EVar 35%nat); (28, EVar 39%nat); (30, EVar 40%nat);
      (21, ELit 2); (31, ELit (-1)); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 2^63); (40%nat, 2^63)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr (j + 2)));
      (P0 + fidx fr) + Z.of_nat j + 2; P0 + fout + Z.of_nat j + 2] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb90)) : word) m s6a_rom) R HR Hfr Hms).
  7: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCc 40%nat ([false] ++ d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (5, EVar 33%nat); (15, EVar 34%nat); (10, EVar 35%nat); (28, EVar 39%nat); (30, EVar 40%nat);
      (21, ELit 2); (31, ELit (-1)); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 2^63); (40%nat, 2^63)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr (j + 2)));
      (P0 + fidx fr) + Z.of_nat j + 2; P0 + fout + Z.of_nat j + 2] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb90)) : word) m s6a_rom) R HR Hfr Hms).
  6: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCc 40%nat ([false] ++ d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (5, EVar 33%nat); (15, EVar 34%nat); (10, EVar 35%nat); (28, EVar 39%nat); (30, EVar 40%nat);
      (21, ELit 2); (31, ELit (-1)); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 2^63); (40%nat, 2^63)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr (j + 2)));
      (P0 + fidx fr) + Z.of_nat j + 2; P0 + fout + Z.of_nat j + 2] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb90)) : word) m s6a_rom) R HR Hfr Hms).
  5: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCc 40%nat ([false] ++ d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (5, EVar 33%nat); (15, EVar 34%nat); (10, EVar 35%nat); (28, EVar 39%nat); (30, EVar 40%nat);
      (21, ELit 2); (31, ELit (-1)); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 2^63); (40%nat, 2^63)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr (j + 2)));
      (P0 + fidx fr) + Z.of_nat j + 2; P0 + fout + Z.of_nat j + 2] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb90)) : word) m s6a_rom) R HR Hfr Hms).
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCc 40%nat ([false] ++ d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (5, EVar 33%nat); (15, EVar 34%nat); (10, EVar 35%nat); (28, EVar 39%nat); (30, EVar 40%nat);
      (21, ELit 2); (31, ELit (-1)); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 2^63); (40%nat, 2^63)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr (j + 2)));
      (P0 + fidx fr) + Z.of_nat j + 2; P0 + fout + Z.of_nat j + 2] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb90)) : word) m s6a_rom) R HR Hfr Hms).
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCc 40%nat ([false] ++ d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (5, EVar 33%nat); (15, EVar 34%nat); (10, EVar 35%nat); (28, EVar 39%nat); (30, EVar 40%nat);
      (21, ELit 2); (31, ELit (-1)); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 2^63); (40%nat, 2^63)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr (j + 2)));
      (P0 + fidx fr) + Z.of_nat j + 2; P0 + fout + Z.of_nat j + 2] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb90)) : word) m s6a_rom) R HR Hfr Hms).
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCc 40%nat ([false] ++ d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (5, EVar 33%nat); (15, EVar 34%nat); (10, EVar 35%nat); (28, EVar 39%nat); (30, EVar 40%nat);
      (21, ELit 2); (31, ELit (-1)); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 2^63); (40%nat, 2^63)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr (j + 2)));
      (P0 + fidx fr) + Z.of_nat j + 2; P0 + fout + Z.of_nat j + 2] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb90)) : word) m s6a_rom) R HR Hfr Hms).
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCc 40%nat ([false] ++ d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (5, EVar 33%nat); (15, EVar 34%nat); (10, EVar 35%nat); (28, EVar 39%nat); (30, EVar 40%nat);
      (21, ELit 2); (31, ELit (-1)); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 2^63); (40%nat, 2^63)] NoRegions
      [(P0 + fidx fr) + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; arr_get ob (fidx (fr_add fr (j + 2)));
      (P0 + fidx fr) + Z.of_nat j + 2; P0 + fout + Z.of_nat j + 2] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0xb90)) : word) m s6a_rom) R HR Hfr Hms).
  55: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  54: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  53: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  52: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  51: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  50: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  48: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  47: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  46: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  45: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  44: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  43: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  41: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  40: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  39: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  38: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  37: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  36: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  34: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  33: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  32: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  31: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  30: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  29: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  27: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  26: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  25: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  24: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  23: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  22: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  20: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  19: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  18: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  17: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  16: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  15: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  13: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  12: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  11: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  10: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  9: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  8: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  40: try side.
  39: try side.
  38: try side.
  37: try side.
  36: try side.
  35: try side.
  34: try side.
  33: try side.
  32: try side.
  31: try side.
  30: try side.
  29: try side.
  28: try side.
  27: try side.
  26: try side.
  25: try side.
  24: try side.
  23: try side.
  22: try side.
  21: try side.
  20: try side.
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
  all: try (eapply (src_read_bk SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite fidx_add, Z.add_assoc, Nat2Z.inj_add; lia]).
  32: try (rewrite ?szwrap32_small by lia; post_bnd).
  31: try (rewrite ?szwrap32_small by lia; post_bnd).
  30: try (rewrite ?szwrap32_small by lia; post_bnd).
  29: try (rewrite ?szwrap32_small by lia; post_bnd).
  28: try (rewrite ?szwrap32_small by lia; post_bnd).
  27: try (rewrite ?szwrap32_small by lia; post_bnd).
  26: try (rewrite ?szwrap32_small by lia; post_bnd).
  25: try (rewrite ?szwrap32_small by lia; post_bnd).
  24: try (rewrite ?szwrap32_small by lia; post_bnd).
  23: try (rewrite ?szwrap32_small by lia; post_bnd).
  22: try (rewrite ?szwrap32_small by lia; post_bnd).
  21: try (rewrite ?szwrap32_small by lia; post_bnd).
  20: try (rewrite ?szwrap32_small by lia; post_bnd).
  19: try (rewrite ?szwrap32_small by lia; post_bnd).
  18: try (rewrite ?szwrap32_small by lia; post_bnd).
  17: try (rewrite ?szwrap32_small by lia; post_bnd).
  16: try (rewrite ?szwrap32_small by lia; post_bnd).
  15: try (rewrite ?szwrap32_small by lia; post_bnd).
  14: try (rewrite ?szwrap32_small by lia; post_bnd).
  13: try (rewrite ?szwrap32_small by lia; post_bnd).
  12: try (rewrite ?szwrap32_small by lia; post_bnd).
  11: try (rewrite ?szwrap32_small by lia; post_bnd).
  10: try (rewrite ?szwrap32_small by lia; post_bnd).
  9: try (rewrite ?szwrap32_small by lia; post_bnd).
  8: try (rewrite ?szwrap32_small by lia; post_bnd).
  7: try (rewrite ?szwrap32_small by lia; post_bnd).
  6: try (rewrite ?szwrap32_small by lia; post_bnd).
  5: try (rewrite ?szwrap32_small by lia; post_bnd).
  4: try (rewrite ?szwrap32_small by lia; post_bnd).
  3: try (rewrite ?szwrap32_small by lia; post_bnd).
  2: try (rewrite ?szwrap32_small by lia; post_bnd).
  1: try (rewrite ?szwrap32_small by lia; post_bnd). all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "C3B2-BK-LEFT" G end.
  all: replace (P0 + fout + Z.of_nat j + 2) with (P0 + (fout + Z.of_nat j + 2)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [exact HM1|].
  all: symex_reg HR (15%bv : reg) as A15; symex_reg HR (10%bv : reg) as A10.
  all: split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
  all: split; [rewrite A10; f_equal; lia|]. all: fr_weak Hfr.
Qed.

Lemma srcn_byteA_bk : forall fout fr (j k : nat) n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok ON (fout + Z.of_nat j) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j) n -> Z.of_nat k < n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.src_ok ON (fout + Z.of_nat j + Z.of_nat k) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr (j + k)).
Proof using HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0.
  intros fout [i|i] j k n H Hk; rewrite ?fr_add_win, ?fr_add_out in *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok in H; cbn [src_ok] in *; lia.
Qed.

Lemma cblit3A_bk : forall fr ob o (j : nat),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.cblit_bk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j) ob o 3
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob o (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j)))) (o + 1)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob o (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr (j + 1))))) (o + 2)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob o (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j)))) (o + 1)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob o (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr (j + 1)))))
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr (j + 2)))).
Proof using S ZP s.
  intros fr ob o j. rewrite (fr_add_add j 1 fr), (fr_add_add j 2 fr). cbn [cblit_bk fr_add].
  replace (o + 2) with (o + 1 + 1) by lia. reflexivity.
Qed.

(** one turn of the copy3 loop, back mode: three bytes *)
Lemma c3_tripA_bk : forall SV m ob fr fout (j : nat) len regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.of_nat j) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len ->
  0 <= (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) -> 3 <= len < 2 ^ 17 -> 0 <= fout -> Z.of_nat j + 3 < 2 ^ 31 -> fout + Z.of_nat j + 3 <= ON ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok ON (fout + Z.of_nat j) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j) 3 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb14)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <? len - 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb14)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xc1c)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.cblit_bk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j) ob (fout + Z.of_nat j) 3)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.of_nat j + 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (len - 3)
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 7; 10; 11; 14; 15; 28; 29; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HP1 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP.
  intros SV m ob fr fout j len regs HK HM H24 H6 H10 H15 Fa0 Hlen Hfo Hj Hfo3 Hsrc.
  pose proof (srcn_byteA_bk fout fr j 0 3 Hsrc ltac:(lia)) as S0. rewrite Nat.add_0_r in S0. change (Z.of_nat 0) with 0 in S0. rewrite Z.add_0_r in S0.
  pose proof (srcn_byteA_bk fout fr j 1 3 Hsrc ltac:(lia)) as S1. change (Z.of_nat 1) with 1 in S1.
  pose proof (srcn_byteA_bk fout fr j 2 3 Hsrc ltac:(lia)) as S2. change (Z.of_nat 2) with 2 in S2.
  destruct (blk_C3b0a_bk SV m ob fr fout j regs HK HM H24 H6 H10 Fa0 ltac:(lia) Hfo ltac:(lia) S0)
    as (R1 & m1 & Hms1 & HK1 & HM1 & A11 & A28 & A5 & A30 & Hfr1).
  destruct (blk_C3b1a_bk SV m1 _ fr fout j R1 HK1 HM1 A28 A30 Fa0 ltac:(lia) Hfo ltac:(lia) S1)
    as (R2 & m2 & Hms2 & HK2 & HM2 & B28 & B30 & Hfr2).
  destruct (blk_C3b2a_bk SV m2 _ fr fout j len R2 HK2 HM2 ltac:(via1 Hfr2 A11) ltac:(via1 Hfr2 A5) B28 B30
              ltac:(rewrite (Hfr2 15%bv eq_refl), (Hfr1 15%bv eq_refl); exact H15)
              ltac:(rewrite (Hfr2 10%bv eq_refl), (Hfr1 10%bv eq_refl); exact H10) Fa0 ltac:(lia) Hfo ltac:(lia) S2 Hlen)
    as (R3 & m3 & Hms3 & HK3 & HM3 & B15 & B10 & Hfr3).
  exists R3, m3. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HK3|].
  split; [rewrite cblit3A_bk; exact HM3|].
  split; [exact B10|]. split; [exact B15|]. fr_chain3 Hfr3 Hfr2 Hfr1.
Qed.

Lemma c3_loopA_bk : forall k SV m ob fr fout (j : nat) rem regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.of_nat j) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (3 * Z.of_nat k + rem) ->
  0 <= (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) -> (1 <= k)%nat -> 0 <= rem <= 2 -> 3 * Z.of_nat k + rem < 2 ^ 17 -> 0 <= fout -> Z.of_nat j + 3 * Z.of_nat k < 2 ^ 31 ->
  fout + Z.of_nat j + 3 * Z.of_nat k <= ON -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok ON (fout + Z.of_nat j) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j) (3 * Z.of_nat k) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb14)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xc1c)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.cblit_bk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fr_add fr j) ob (fout + Z.of_nat j) (3 * k))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.of_nat j + 3 * Z.of_nat k) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rem
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 7; 10; 11; 14; 15; 28; 29; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HP1 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP.
  induction k as [|k IH]; intros SV m ob fr fout j rem regs HK HM H24 H6 H10 H15 Fa0 Hk Hrem Hlen Hfo Hj HfoN Hsrc; [lia|].
  assert (Hs3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok ON (fout + Z.of_nat j) (fr_add fr j) 3).
  { destruct fr as [i|i]; rewrite ?fr_add_win, ?fr_add_out in *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok in *; lia. }
  destruct (c3_tripA_bk SV m ob fr fout j (3 * Z.of_nat (Datatypes.S k) + rem) regs HK HM H24 H6 H10 H15 Fa0 ltac:(lia) Hfo ltac:(lia) ltac:(lia) Hs3)
    as (R1 & m1 & Hms1 & HK1 & HM1 & A10 & A15 & Hfr1).
  destruct k as [|k'].
  - replace (2 <? 3 * Z.of_nat 1 + rem - 3) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
    exists R1, m1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HM1|].
    split; [rewrite A10; f_equal; lia|]. split; [rewrite A15; f_equal; lia| exact Hfr1].
  - replace (2 <? 3 * Z.of_nat (Datatypes.S (Datatypes.S k')) + rem - 3) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
    destruct (IH SV m1 _ fr fout (j + 3)%nat rem R1 HK1 HM1 ltac:(via1 Hfr1 H24) ltac:(via1 Hfr1 H6)
                 ltac:(rewrite A10; f_equal; lia) ltac:(rewrite A15; f_equal; lia) Fa0 ltac:(lia) Hrem ltac:(lia) Hfo ltac:(lia) ltac:(lia)
                 ltac:(destruct fr as [i|i]; rewrite ?fr_add_win, ?fr_add_out in *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok in *; lia))
      as (R2 & m2 & Hms2 & HK2 & HM2 & B10 & B15 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|].
    split; [replace (3 * Datatypes.S (Datatypes.S k'))%nat with (3 + 3 * Datatypes.S k')%nat by lia; rewrite cblit_bk_add, <- fr_add_add;
            replace (fout + Z.of_nat j + Z.of_nat 3) with (fout + Z.of_nat (j + 3)) by lia; exact HM2|].
    split; [rewrite B10; f_equal; lia|]. split; [exact B15|]. fr_chain2 Hfr2 Hfr1.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
