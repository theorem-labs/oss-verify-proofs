(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                          2 border Require(s) re-pointed at the twin's D17b/ texts, 15 line(s) changed; nothing else differs *)
(*        (                ), seat of             ,           ;                   ifbk (my copy of        's                          ) from                    md5          (the BARE form; the laid whole-path edition is md5         , tied by       's verify table)): the Walk section over
   Both/J6BA/IfwCtxA.iff_pre_wA (infback.c's fixed tables, the window free, the footprint in the record), in the
   footprint form (symexF / mstepsF). Top-level definitions stay Both/J6A's. GENERATED. 
   EDITION 4: the access tactic also tries every footprint fact (acc_any). EDITION 5: the zero-step constructor of the footprint form. EDITION 6: the J6BA branch rewrites the goal-pattern form too. *)
(* b2 (                ), seat of             ,             the both twin of               (ASan text md5                                 ), a HAND twin, whole under the template's name (no top-level definition; no stepper call: three compositions): tail12A (the tail's one or two bytes), w3A (the copy after a window part: the three-byte loop and the tail), do3A (the copy from the output), over the both blocks of If6a_5, If6a_9W, If6a_10. On             's        (A) the statements carry no spill list (SVdist / SVcopy) and no reloaded register. The preamble is If6a_3W.v's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_5I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_9W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_10.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfFpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfbSrc.
(* edition 4 (      ): on the both image a table address can come as `idx * 4 + TABLE + k`: the range is not under
   the leftmost summand, where IfFpTac.acc_fast looks (fp_base). Try every footprint fact of the context. *)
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

Local Ltac frs Hr := first [ reflexivity | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain3 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain4 Hfr4 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr4 r), (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac via1 Ha H :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.

(** Three compositions of the both copy blocks (no stepper call here). Registers as in the blocks: from in s8 (x24),
    out in t1 (x6) for the three-byte loop and the tails, out's start in s3 (x19) and dist in t5 (x30) for the copy
    from the output, len in a5 (x15). No memory premise but the block invariant: nothing is spilled or reloaded. *)

(** the tail: one or two bytes from s8 to t1 *)
(** the copy after a window part: copy_tail (copy_while3 f), from +0xb10 (len >= 3) or +0xc24 *)
(** the copy from the output: copy_tail (copy_do3 (from = out - dist)), from the copy-direct test's target +0x7e0 *)
Lemma do3A : forall SV m f regs,
  KC regs -> MEMIa SV m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob f) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f) ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f < 2 ^ 17 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f < 2 ^ 17 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f <= ON ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x7e0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x470)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KRa R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_do3 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from f (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f))))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_do3 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from f (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f))))))
   /\ (forall k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in k [5; 6; 7; 10; 11; 14; 15; 28; 29; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R k = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs k)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_do3 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from f (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f))))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in f
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_do3 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from f (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f))))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold f
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_do3 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from f (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f))))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits f
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_do3 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from f (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f))))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_tail X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.copy_do3 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fset_from f (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f))))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f.
Proof using A HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0.
  intros SV m f regs HK HM H30 H19 H15 Hlen Hdist Hdf Hbeg Hfon.
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  set (f0 := fset_from f (FOut (f_out f - f_dist f))).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.fset_from_fields f (FOut (f_out f - f_dist f))) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  fold f0 in F1, F2, F3, F4, F5, F6, F7, F8.
  rewrite copy_do3_cpn by (rewrite F4; lia). rewrite F4.
  pose proof (Z.div_mod (f_len f) 3 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound (f_len f) 3 ltac:(lia)) as Hm3.
  set (k := Z.to_nat (f_len f / 3)).
  assert (Hk : (1 <= k)%nat) by (subst k; assert (1 <= f_len f / 3) by (apply Z.div_le_lower_bound; lia); lia).
  assert (Hk3 : 3 * Z.of_nat k = 3 * (f_len f / 3)) by (subst k; pose proof (Z.div_pos (f_len f) 3 ltac:(lia) ltac:(lia)); lia).
  first [ destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5.blk_DC0a C m (f_dist f) (f_out f) regs HK H30 H19 ltac:(lia) ltac:(lia) ltac:(lia))
            as (R1 & Hms1 & HK1 & A5 & A30 & A6 & A28 & Hfr1)
        | destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5.blk_DC0a m (f_dist f) (f_out f) regs HK H30 H19 ltac:(lia) ltac:(lia) ltac:(lia))
            as (R1 & Hms1 & HK1 & A5 & A30 & A6 & A28 & Hfr1)
        | destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5.blk_DC0a C A m (f_dist f) (f_out f) regs HK H30 H19 ltac:(lia) ltac:(lia) ltac:(lia))
            as (R1 & Hms1 & HK1 & A5 & A30 & A6 & A28 & Hfr1) ].
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5.do3_loopA C A k SV m (f_ob f) (f_dist f) (f_out f) 0 (f_len f mod 3) R1 HK1 HM
              ltac:(via1 Hfr1 H19) A30 A6 A28 A5 ltac:(rewrite (Hfr1 15%bv eq_refl), H15; f_equal; lia)
              Hk ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R2 & m2 & Hms2 & HK2 & HM2 & B5 & B15 & Hfr2).
  rewrite !Z.add_0_r in HM2. rewrite Z.add_0_l in B5.
  set (f1 := fset_len (cpn X (Z.to_nat (3 * (f_len f / 3))) f0) (f_len f mod 3)).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.fset_len_fields (cpn X (Z.to_nat (3 * (f_len f / 3))) f0) (f_len f mod 3)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  fold f1 in E1, E2, E3, E4, E5, E6, E7, E8.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_ob, F2, F1, F3 in E1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_from, F2, fr_add_out in E2. rewrite cpn_out, F3 in E3.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_in, F5 in E5. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_hold, F6 in E6. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_bits, F7 in E7. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_dist, F8 in E8.
  replace (Z.to_nat (3 * (f_len f / 3))) with (3 * k)%nat in E1, E2, E3 by lia.
  replace (Z.of_nat (3 * k)) with (3 * Z.of_nat k) in E2, E3 by lia.
  rewrite copy_tail_cpn by (rewrite E4; lia). rewrite E4.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_ob, cpn_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_in, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_hold, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.cpn_dist, E1, E2, E3, E5, E6, E7, E8.
  cbn [x_window ffx_of].
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5.blk_DCT1a C A SV m2 _ (f_dist f) (f_out f) (3 * Z.of_nat k) (f_len f mod 3) R2 HK2 HM2
              ltac:(rewrite (Hfr2 19%bv eq_refl); via1 Hfr1 H19) ltac:(rewrite (Hfr2 30%bv eq_refl); exact A30) B5 B15
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & m3 & Hms3 & HK3 & HM3 & C1 & C2 & Hfr3).
  destruct (Z.eqb_spec (f_len f mod 3) 2) as [M2|M2].
  - destruct (C2 M2) as (D11 & D10 & D5 & D6).
    try (replace (f_len f mod 3 =? 2) with true in Hms3 by (symmetry; apply Z.eqb_eq; exact M2)).
    try (replace (f_len f mod 3 =? 2) with true in HM3 by (symmetry; apply Z.eqb_eq; exact M2)).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5.blk_DCT2a C A SV m3 _ (f_dist f) (f_out f) (3 * Z.of_nat k) R3 HK3 HM3 D11 D10 D5 D6
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R4 & m4 & Hms4 & HKa4 & HM4 & C6 & Hfr4).
    exists R4, m4. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
    split; [exact HKa4|].
    split.
    { rewrite M2. cbn [Z.to_nat Pos.to_nat cblit cblit from_succ].
      replace (f_out f - f_dist f + 3 * Z.of_nat k) with (f_out f + 3 * Z.of_nat k - f_dist f) by lia.
      cbn [cblit from_succ] in HM4.
      replace (f_out f + 3 * Z.of_nat k + 1 - f_dist f) with (f_out f + 3 * Z.of_nat k - f_dist f + 1) in HM4 by lia.
      exact HM4. }
    split; [rewrite C6; f_equal; lia|].
    split; [fr_chain4 Hfr4 Hfr3 Hfr2 Hfr1|]. repeat split; lia.
  - destruct (C1 M2) as [HKa C6].
    try (replace (f_len f mod 3 =? 2) with false in Hms3 by (symmetry; apply Z.eqb_neq; exact M2)).
    try (replace (f_len f mod 3 =? 2) with false in HM3 by (symmetry; apply Z.eqb_neq; exact M2)).
    exists R3, m3. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HKa|].
    split; [replace (f_out f - f_dist f + 3 * Z.of_nat k) with (f_out f + 3 * Z.of_nat k - f_dist f) by lia; exact HM3|].
    split; [rewrite C6; f_equal; lia|].
    split; [fr_chain3 Hfr3 Hfr2 Hfr1|]. repeat split; lia.
Qed.
(*        (                ), seat of             ,             THE BOTH ADDENDUM of J6BA/Ifb11 (a HAND text; rule 4c:
   started from        's ASan addendum tools/bk_add/Ifb11.add.v md5                                  and from seat b2's
   both forward walk Both/J6A/If6a_11.v (bare md5                                 ): tail12A, w3A). What        's
   addendum changes in the ASan forward compositions is applied to b2's both forward compositions: the copy source is
   the OUTPUT byte out[fidx fr], at P0 + fidx fr (forward: faddr WB P0 fr), with srcn_ok / src_ok at length ON (forward:
   WN); the model is the back one (cblit_bk, cpn_bk, copy_while3_bk, copy_tail_bk with their _cpn / field lemmas); the
   blocks are the back ones (Ifb10's blk_T1A_bk, blk_T2A_bk, blk_C3eA_bk; Ifb9's c3_loopA_bk); fidx_add for faddr_add.
   The registers (the source x24, out x6, the index x10, len x15), the cuts +0xc24 / +0xb10 / +0xc28 / +0x470, the frame
   lists and the order of the blocks are b2's both ones; as in b2's walk there is no reload and no memory premise but
   the block invariant at SV (       's ASan addendum: SVdist ZP SV and four more register premises). No stepper call
   here. The `first [ .. ]` forms are b2's own (the blocks without a memory premise close over fewer Section variables),
   with one more alternative that names the footprint. *)
(** the tail, back mode: one or two bytes from s8 to t1 *)
Lemma tail12A_bk : forall SV m ob fr fout rem regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fout) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rem ->
  1 <= rem <= 2 -> 0 <= fout -> fout + rem <= ON -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok ON fout fr rem -> 0 <= (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx fr) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xc28)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x470)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KRa R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.cblit_bk fr ob fout (Z.to_nat rem))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + (fout + rem))
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0.
  intros SV m ob fr fout rem regs HK HM H24 H6 H15 Hrem Hfo HfoN Hsrc Fa0.
  assert (S0 : src_ok ON fout fr) by (destruct fr; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok in Hsrc; cbn [src_ok]; lia).
  destruct (blk_T1A_bk C A SV m ob fr fout rem regs HK HM H24 H6 H15 Hrem Hfo HfoN S0)
    as (R1 & m1 & Hms1 & HK1 & HM1 & C1 & C2 & Hfr1).
  destruct (Z.eq_dec rem 1) as [E|E].
  - subst rem. destruct (C1 eq_refl) as [HKa A6]. replace (1 =? 1) with true in Hms1 by reflexivity.
    exists R1, m1. split; [exact Hms1|]. split; [exact HKa|].
    split; [cbn [Z.to_nat Pos.to_nat cblit_bk fidx]; exact HM1|].
    split; [exact A6 | intros q Hq; apply Hfr1; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - assert (E2 : rem = 2) by lia. subst rem. replace (2 =? 1) with false in Hms1 by reflexivity.
    destruct (C2 eq_refl) as (B24 & B6 & B5 & B11).
    assert (S1 : src_ok ON (fout + 1) (from_succ fr)) by (destruct fr; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok in Hsrc; cbn [src_ok from_succ]; lia).
    destruct (blk_T2A_bk C A SV m1 _ fr fout R1 HK1 HM1 B5 B11 B6 Hfo ltac:(lia) S1 Fa0)
      as (R2 & m2 & Hms2 & HKa2 & HM2 & A6 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HKa2|].
    split; [cbn [Z.to_nat Pos.to_nat cblit_bk fidx]; exact HM2|]. split; [rewrite A6; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.

(** the copy after a window part, back mode: copy_tail_bk (copy_while3_bk f), from +0xb10 (len >= 3) or +0xc24 *)
Lemma w3A_bk : forall SV m f regs,
  KC regs -> MEMIa SV m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob f) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_from f))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f < 2 ^ 17 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f <= ON -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok ON (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_from f) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f) ->
  0 <= (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfBkModel.fidx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_from f)) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f <? 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xc24)) : word)
                                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xb10)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x470)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KRa R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_tail_bk X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_while3_bk X f)))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_tail_bk X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_while3_bk X f)))
   /\ (forall k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in k [5; 6; 7; 10; 11; 14; 15; 24; 28; 29; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R k = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs k)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_tail_bk X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_while3_bk X f)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_in f /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_tail_bk X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_while3_bk X f)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_hold f
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_tail_bk X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_while3_bk X f)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_bits f /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_tail_bk X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_while3_bk X f)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_out f + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_len f
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_tail_bk X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_while3_bk X f)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.f_dist f.
Proof using A HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0.
  intros SV m f regs HK HM H24 H6 H15 Hlen Hbeg Hfon Hsrc Fa0.
  rewrite copy_while3_bk_cpn by lia.
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  pose proof (Z.div_mod (f_len f) 3 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound (f_len f) 3 ltac:(lia)) as Hm3.
  pose proof (Z.div_pos (f_len f) 3 ltac:(lia) ltac:(lia)) as Hq0.
  destruct (Z.ltb_spec (f_len f) 3) as [Hlt|Hge].
  - rewrite (Z.div_small (f_len f) 3), (Z.mod_small (f_len f) 3) by lia. cbn [Z.mul Z.to_nat cpn_bk]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.fset_len_id.
    rewrite copy_tail_bk_cpn by lia. rewrite cpn_bk_ob, cpn_bk_in, cpn_bk_hold, cpn_bk_bits, cpn_bk_out, cpn_bk_dist.
    cbn [x_window ffx_of].
    first [ destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb10.blk_T0A C m (f_out f) (f_len f) regs HK H6 H15 ltac:(lia) ltac:(lia)) as (R1 & Hms1 & HK1 & C0 & Cn & Hfr1)
          | destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb10.blk_T0A (RNG:=RNG) m (f_out f) (f_len f) regs HK H6 H15 ltac:(lia) ltac:(lia)) as (R1 & Hms1 & HK1 & C0 & Cn & Hfr1)
          | destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb10.blk_T0A m (f_out f) (f_len f) regs HK H6 H15 ltac:(lia) ltac:(lia)) as (R1 & Hms1 & HK1 & C0 & Cn & Hfr1)
          | destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb10.blk_T0A C A m (f_out f) (f_len f) regs HK H6 H15 ltac:(lia) ltac:(lia)) as (R1 & Hms1 & HK1 & C0 & Cn & Hfr1) ].
    destruct (Z.eqb_spec (f_len f) 0) as [L0|L0].
    + destruct (C0 L0) as [HKa A6]. rewrite L0. cbn [Z.to_nat cblit_bk].
      try (replace (f_len f =? 0) with true in Hms1 by (symmetry; apply Z.eqb_eq; exact L0)).
      exists R1, m. split; [exact Hms1|]. split; [exact HKa|]. split; [exact HM|].
      split; [rewrite A6; f_equal; lia|]. split; [fr_weak Hfr1|]. repeat split; lia.
    + pose proof (Cn L0) as Hsame.
      try (replace (f_len f =? 0) with false in Hms1 by (symmetry; apply Z.eqb_neq; exact L0)).
      destruct (tail12A_bk SV m (f_ob f) (f_from f) (f_out f) (f_len f) R1 HK1 HM
                  ltac:(rewrite Hsame; exact H24) ltac:(rewrite Hsame; exact H6) ltac:(rewrite Hsame; exact H15)
                  ltac:(lia) ltac:(lia) Hfon Hsrc Fa0)
        as (R2 & m2 & Hms2 & HKa2 & HM2 & B6 & Hfr2).
      exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HKa2|].
      split; [exact HM2|]. split; [rewrite B6; f_equal; lia|].
      split; [intros k Hk; rewrite (Hfr2 k), Hsame; [reflexivity | eapply reg_in_sub; [| exact Hk]; reflexivity]|].
      repeat split; lia.
  - set (k := Z.to_nat (f_len f / 3)).
    assert (Hk : (1 <= k)%nat) by (subst k; assert (1 <= f_len f / 3) by (apply Z.div_le_lower_bound; lia); lia).
    assert (Hk3 : 3 * Z.of_nat k = 3 * (f_len f / 3)) by (subst k; lia).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb9.blk_C3aA (RNG:=RNG) m regs HK) as (R1 & Hms1 & HK1 & A10 & Hfr1).
    destruct (c3_loopA_bk C A k SV m (f_ob f) (f_from f) (f_out f) 0%nat (f_len f mod 3) R1 HK1 HM
                ltac:(via1 Hfr1 H24) ltac:(via1 Hfr1 H6) ltac:(rewrite A10; reflexivity)
                ltac:(rewrite (Hfr1 15%bv eq_refl), H15; f_equal; lia) Fa0 Hk ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(cbn [fr_add Z.of_nat]; rewrite Z.add_0_r; destruct (f_from f); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok in *; lia))
      as (R2 & m2 & Hms2 & HK2 & HM2 & B10 & B15 & Hfr2).
    cbn [fr_add Z.of_nat] in HM2. rewrite Z.add_0_r in HM2.
    assert (FaJ : (P0 + fidx (f_from f)) + 3 * Z.of_nat k < 2 ^ 63)
      by (destruct (f_from f); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok in Hsrc; cbn [fidx]; pose proof (ifp_P0 C); pose proof (ifp_WB C); lia).
    first [ destruct (blk_C3eA_bk C m2 (f_from f) (f_out f) (3 * Z.of_nat k) (f_len f mod 3) R2 HK2
                ltac:(rewrite (Hfr2 24%bv eq_refl); via1 Hfr1 H24) ltac:(rewrite (Hfr2 6%bv eq_refl); via1 Hfr1 H6)
                ltac:(rewrite B10; f_equal; lia) B15 Fa0 ltac:(lia) FaJ ltac:(lia) ltac:(lia) ltac:(lia))
              as (R3 & Hms3 & HK3 & D0 & Dn & Hfr3)
          | destruct (blk_C3eA_bk (RNG:=RNG) m2 (f_from f) (f_out f) (3 * Z.of_nat k) (f_len f mod 3) R2 HK2
                ltac:(rewrite (Hfr2 24%bv eq_refl); via1 Hfr1 H24) ltac:(rewrite (Hfr2 6%bv eq_refl); via1 Hfr1 H6)
                ltac:(rewrite B10; f_equal; lia) B15 Fa0 ltac:(lia) FaJ ltac:(lia) ltac:(lia) ltac:(lia))
              as (R3 & Hms3 & HK3 & D0 & Dn & Hfr3)
          | destruct (blk_C3eA_bk m2 (f_from f) (f_out f) (3 * Z.of_nat k) (f_len f mod 3) R2 HK2
                ltac:(rewrite (Hfr2 24%bv eq_refl); via1 Hfr1 H24) ltac:(rewrite (Hfr2 6%bv eq_refl); via1 Hfr1 H6)
                ltac:(rewrite B10; f_equal; lia) B15 Fa0 ltac:(lia) FaJ ltac:(lia) ltac:(lia) ltac:(lia))
              as (R3 & Hms3 & HK3 & D0 & Dn & Hfr3)
          | destruct (blk_C3eA_bk C A m2 (f_from f) (f_out f) (3 * Z.of_nat k) (f_len f mod 3) R2 HK2
                ltac:(rewrite (Hfr2 24%bv eq_refl); via1 Hfr1 H24) ltac:(rewrite (Hfr2 6%bv eq_refl); via1 Hfr1 H6)
                ltac:(rewrite B10; f_equal; lia) B15 Fa0 ltac:(lia) FaJ ltac:(lia) ltac:(lia) ltac:(lia))
              as (R3 & Hms3 & HK3 & D0 & Dn & Hfr3) ].
    set (f1 := fset_len (cpn_bk X (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3)).
    assert (Ef1 : f_ob f1 = cblit_bk (f_from f) (f_ob f) (f_out f) (3 * k) /\ f_from f1 = fr_add (f_from f) (3 * k)
                  /\ f_out f1 = f_out f + 3 * Z.of_nat k /\ f_len f1 = f_len f mod 3
                  /\ f_in f1 = f_in f /\ f_hold f1 = f_hold f /\ f_bits f1 = f_bits f /\ f_dist f1 = f_dist f).
    { subst f1. destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5.fset_len_fields (cpn_bk X (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3)) as (-> & -> & -> & -> & -> & -> & -> & ->).
      rewrite cpn_bk_ob, cpn_bk_from, cpn_bk_out, cpn_bk_in, cpn_bk_hold, cpn_bk_bits, cpn_bk_dist.
      replace (Z.to_nat (3 * (f_len f / 3))) with (3 * k)%nat by lia. cbn [x_window ffx_of]. repeat split; lia. }
    destruct Ef1 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
    rewrite copy_tail_bk_cpn by lia. rewrite cpn_bk_ob, cpn_bk_in, cpn_bk_hold, cpn_bk_bits, cpn_bk_out, cpn_bk_dist.
    rewrite E1, E2, E3, E4, E5, E6, E7, E8. cbn [x_window ffx_of].
    destruct (Z.eqb_spec (f_len f mod 3) 0) as [M0|M0].
    + destruct (D0 M0) as [HKa C6]. rewrite M0. cbn [Z.to_nat cblit_bk].
      try (replace (f_len f mod 3 =? 0) with true in Hms3 by (symmetry; apply Z.eqb_eq; exact M0)).
      exists R3, m2. split.
      { replace (f_len f <? 3) with false by (symmetry; apply Z.ltb_ge; lia).
        eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
      split; [exact HKa|]. split; [exact HM2|]. split; [rewrite C6; f_equal; lia|].
      split; [fr_chain3 Hfr3 Hfr2 Hfr1|]. repeat split; lia.
    + destruct (Dn M0) as (D24 & D6 & D15).
      try (replace (f_len f mod 3 =? 0) with false in Hms3 by (symmetry; apply Z.eqb_neq; exact M0)).
      destruct (tail12A_bk SV m2 _ (fr_add (f_from f) (3 * k)) (f_out f + 3 * Z.of_nat k) (f_len f mod 3) R3 HK3 HM2
                  ltac:(rewrite D24, fidx_add, Z.add_assoc; f_equal; lia) ltac:(rewrite D6; f_equal; lia) D15
                  ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(destruct (f_from f); rewrite ?fr_add_win, ?fr_add_out; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.If6_5I.srcn_ok in *; lia)
                  ltac:(rewrite fidx_add; lia))
        as (R4 & m4 & Hms4 & HKa4 & HM4 & C6 & Hfr4).
      exists R4, m4. split.
      { replace (f_len f <? 3) with false by (symmetry; apply Z.ltb_ge; lia).
        eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
      split; [exact HKa4|]. split; [exact HM4|]. split; [rewrite C6; f_equal; lia|].
      split; [fr_chain4 Hfr4 Hfr3 Hfr2 Hfr1|]. repeat split; lia.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
