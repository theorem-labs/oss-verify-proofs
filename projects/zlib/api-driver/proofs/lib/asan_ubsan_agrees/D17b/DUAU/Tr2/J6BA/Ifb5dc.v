(*            (shared C5               , rules                ):                          ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*             (                         ;           's helper shape, envoy         ): HELPER Ifb5dc of Ifb5 (the
   parent's FILE over 120 s). Heavy proofs blk_DCb0a, blk_DCb1a, blk_DCb2a under the names <lemma>_h, statements and proofs word for word from
   the parent's speed edition; parent lemmas they use kept word for word (none); the parent's Definitions copied
   #[local] (same name, byte-identical body,    ). The parent proves each by exact. *)
(*        (                ), seat of             ,           ;                   ifbk (my copy of        's                          ) from                   md5          (the BARE form; the laid whole-path edition is md5         , tied by       's verify table)): the Walk section over
   Both/J6BA/IfwCtxA.iff_pre_wA (infback.c's fixed tables, the window free, the footprint in the record), in the
   footprint form (symexF / mstepsF). Top-level definitions stay Both/J6A's. GENERATED. 
   EDITION 4: the access tactic also tries every footprint fact (acc_any). EDITION 5: the zero-step constructor of the footprint form. EDITION 6: the J6BA branch rewrites the goal-pattern form too. *)
(* b2 (                ), seat of             ,             the both twin of              (ASan text md5                                 ), a HAND twin and a walk text whole: the copy from the output, +0x7e0 .. +0x988 (L127325 .. L127431): blk_DC0a, the three byte segments blk_DCb0a / blk_DCb1a / blk_DCb2a, do3_tripA, do3_loopA, the tail blk_DCT1a / blk_DCT2a, with the both registers and the block's 12 trap checks. No split and the template's name: on             's        (A) the template's one top-level definition (SVcopy, the fourth spill list) and its four in_SVcopy lemmas are not defined on the both image, so nothing is left outside the Walk section. sh_bounds comes from If6a_4Wk.v. The preamble (context, facts, local tactics) is If6a_3W.v's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4Wk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfFpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb4.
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

Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.
Local Ltac slow1 x k E Ha := first [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.addr_slow1 x k ltac:(lia) Ha E) | pose proof I ].
Local Ltac post_bnd := first [ lia | rewrite ?Z.mod_small by lia; lia ].

(** The both copy from the output (L127325 .. L127431). Registers: out's start in s3 (it does not move during the
    copy), from = out - dist in t5, the index i in t0, len in a5; a turn's two byte pointers from + i (t1), from + i
    + 1 (t3) are computed at the loop head +0x800 / +0x804, BEFORE the stop +0x808: so the head's state names them.
    Every pointer step has its trap check (12 in the block). No frame store, no frame load. *)

(** one byte of the copy: two trap checks (`bltu t3,s5`, `bltu t2,s5`: neither pointer + 1 is below 2), the source
    byte's and the destination byte's shadow checks (output buffer: shz), the load, the store. Segment 0 of a turn:
    +0x808 .. +0x840 *)
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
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
Lemma blk_DCb0a_h : forall SV m ob dist fo0 i regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i + 1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i ->
  1 <= dist <= fo0 -> 0 <= i -> fo0 + i + 1 <= ON ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x808)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x840)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob (fo0 + i) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fval (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (fo0 + i - dist))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i + 1)
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [7; 10; 11; 14; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP.
  intros SV m ob dist fo0 i regs HK HM H19 H6 H28 H5 Hd Hi Hfo.
  set (fr := FOut (fo0 + i - dist)).
  pose proof (fval_byte C SV m ob (fo0 + i) fr HM ltac:(subst fr; cbn; lia) ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C SV m ob (fo0 + i) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K20.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 - dist + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (P0 + fo0 - dist + i) k1 E1 Ha1; slow1 (P0 + fo0 + i) k2 E2 Ha2.
  (*           (    , the form of            's Ifb5dc_e2 l.619): the run on each of the 4 goals of the line above, its own sentence, last first *)
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(19, EVar 32%nat); (6, EVar 33%nat); (28, EVar 34%nat); (5, EVar 35%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [P0 + fo0; P0 + fo0 - dist + i; P0 + fo0 - dist + i + 1; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x808)) : word) m s6a_rom) R HR Hfr Hms).
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(19, EVar 32%nat); (6, EVar 33%nat); (28, EVar 34%nat); (5, EVar 35%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [P0 + fo0; P0 + fo0 - dist + i; P0 + fo0 - dist + i + 1; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x808)) : word) m s6a_rom) R HR Hfr Hms).
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(19, EVar 32%nat); (6, EVar 33%nat); (28, EVar 34%nat); (5, EVar 35%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [P0 + fo0; P0 + fo0 - dist + i; P0 + fo0 - dist + i + 1; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x808)) : word) m s6a_rom) R HR Hfr Hms).
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(19, EVar 32%nat); (6, EVar 33%nat); (28, EVar 34%nat); (5, EVar 35%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [P0 + fo0; P0 + fo0 - dist + i; P0 + fo0 - dist + i + 1; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x808)) : word) m s6a_rom) R HR Hfr Hms).
  28: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  27: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  26: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  25: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  24: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  23: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  22: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  21: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  20: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  19: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  18: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  17: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  16: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  15: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  14: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  13: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  12: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  11: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  10: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  9: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  8: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  7: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  5: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  4: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  3: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  2: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  1: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  24: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  23: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  22: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  21: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  20: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  19: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  18: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  17: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  16: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  15: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  14: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  13: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  12: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  11: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  10: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  9: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  8: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  7: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  6: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  4: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  3: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  2: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  1: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  24: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  23: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  22: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  21: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  20: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  19: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  18: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  17: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  16: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  15: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  14: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  13: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  12: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  11: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  10: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  9: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  8: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  7: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  6: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  5: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  4: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  2: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  1: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  16: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  15: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  14: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  13: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  12: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  11: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  10: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  9: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  8: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  7: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  6: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  5: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  4: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  3: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  2: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  all: try side.
  all: try (eapply (src_read C SV m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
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
  1: try post_bnd.
  12: guards.
  11: guards.
  10: guards.
  9: guards.
  8: guards.
  7: guards.
  6: guards.
  5: guards.
  4: guards.
  3: guards.
  2: guards.
  1: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DCB0-LEFT" G end.
  all: replace (P0 + fo0 + i) with (P0 + (fo0 + i)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [exact HM1|].
  all: symex_reg HR (11%bv : reg) as A11; symex_reg HR (7%bv : reg) as A7.
  all: split; [rewrite A11; f_equal; post_bnd|].
  all: split; [rewrite A7; f_equal; post_bnd|].
  all: fr_weak Hfr.
Qed.

Lemma blk_DCb1a_h : forall SV m ob dist fo0 i regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i + 1) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i + 1) ->
  1 <= dist <= fo0 -> 0 <= i -> fo0 + i + 2 <= ON ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x840)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x874)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob (fo0 + i + 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fval (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (fo0 + i + 1 - dist))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i + 2)
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [6; 10; 14; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP.
  intros SV m ob dist fo0 i regs HK HM H6 H28 H11 H7 Hd Hi Hfo.
  set (fr := FOut (fo0 + i + 1 - dist)).
  pose proof (fval_byte C SV m ob (fo0 + i + 1) fr HM ltac:(subst fr; cbn; lia) ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C SV m ob (fo0 + i + 1) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K20.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 - dist + i + 1) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 + i + 1) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (P0 + fo0 - dist + i + 1) k1 E1 Ha1; slow1 (P0 + fo0 + i + 1) k2 E2 Ha2.
  (*           (    , the form of            's Ifb5dc_e2 l.619): the run on each of the 4 goals of the line above, its own sentence, last first *)
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(6, EVar 32%nat); (28, EVar 33%nat); (11, EVar 34%nat); (7, EVar 35%nat); (20, ELit 2147450880); (31, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [P0 + fo0 - dist + i; P0 + fo0 - dist + i + 1; P0 + fo0 + i; P0 + fo0 + i + 1; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x840)) : word) m s6a_rom) R HR Hfr Hms).
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(6, EVar 32%nat); (28, EVar 33%nat); (11, EVar 34%nat); (7, EVar 35%nat); (20, ELit 2147450880); (31, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [P0 + fo0 - dist + i; P0 + fo0 - dist + i + 1; P0 + fo0 + i; P0 + fo0 + i + 1; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x840)) : word) m s6a_rom) R HR Hfr Hms).
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(6, EVar 32%nat); (28, EVar 33%nat); (11, EVar 34%nat); (7, EVar 35%nat); (20, ELit 2147450880); (31, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [P0 + fo0 - dist + i; P0 + fo0 - dist + i + 1; P0 + fo0 + i; P0 + fo0 + i + 1; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x840)) : word) m s6a_rom) R HR Hfr Hms).
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      symexF_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(6, EVar 32%nat); (28, EVar 33%nat); (11, EVar 34%nat); (7, EVar 35%nat); (20, ELit 2147450880); (31, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [P0 + fo0 - dist + i; P0 + fo0 - dist + i + 1; P0 + fo0 + i; P0 + fo0 + i + 1; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x840)) : word) m s6a_rom) R HR Hfr Hms).
  28: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  27: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  26: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  25: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  24: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  23: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  22: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  21: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  20: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  19: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  18: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  17: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  16: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  15: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  14: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  13: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  12: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  11: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  10: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  9: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  8: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  7: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  5: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  4: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  3: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  2: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  1: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  24: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  23: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  22: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  21: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  20: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  19: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  18: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  17: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  16: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  15: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  14: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  13: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  12: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  11: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  10: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  9: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  8: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  7: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  6: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  4: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  3: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  2: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  1: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  24: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  23: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  22: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  21: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  20: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  19: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  18: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  17: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  16: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  15: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  14: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  13: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  12: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  11: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  10: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  9: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  8: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  7: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  6: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  5: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  4: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  2: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  1: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  16: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  15: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  14: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  13: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  12: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  11: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  10: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  9: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  8: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  7: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  6: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  5: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  4: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  3: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  2: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  all: try side.
  all: try (eapply (src_read C SV m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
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
  1: try post_bnd.
  12: guards.
  11: guards.
  10: guards.
  9: guards.
  8: guards.
  7: guards.
  6: guards.
  5: guards.
  4: guards.
  3: guards.
  2: guards.
  1: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DCB1-LEFT" G end.
  all: replace (P0 + fo0 + i + 1) with (P0 + (fo0 + i + 1)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [exact HM1|].
  all: symex_reg HR (6%bv : reg) as A6.
  all: split; [rewrite A6; f_equal; post_bnd|].
  all: fr_weak Hfr.
Qed.

Lemma blk_DCb2a_h : forall SV m ob dist fo0 i len regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i + 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i ->
  1 <= dist <= fo0 -> 0 <= i < 2 ^ 31 -> fo0 + i + 3 <= ON -> 3 <= len < 2 ^ 17 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x874)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <? len - 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x808)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x900)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob (fo0 + i + 2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fval (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (fo0 + i + 2 - dist))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (len - 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i + 3)
   /\ (2 < len - 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + (i + 3)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + (i + 3) + 1))
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 10; 11; 14; 15; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP.
  intros SV m ob dist fo0 i len regs HK HM H30 H6 H11 H15 H5 Hd Hi Hfo Hlen.
  set (fr := FOut (fo0 + i + 2 - dist)).
  pose proof (fval_byte C SV m ob (fo0 + i + 2) fr HM ltac:(subst fr; cbn; lia) ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C SV m ob (fo0 + i + 2) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K20.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 - dist + i + 2) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 + i + 2) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.ltb_spec 2 (len - 3)) as [Hc|Hc];
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (P0 + fo0 - dist + i + 2) k1 E1 Ha1; slow1 (P0 + fo0 + i + 2) k2 E2 Ha2.
  (*      (           ): the run on each of the 8 goals of the line above, its own sentence, last first *)
  8: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCa 50%nat ([false; false] ++ d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(6, EVar 32%nat); (30, EVar 33%nat); (11, EVar 34%nat); (15, EVar 35%nat); (5, EVar 36%nat); (21, ELit 2); (31, ELit (-1));
      (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^17); (36%nat, 2^31); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [P0 + fo0 - dist + i + 2; P0 + fo0 - dist; P0 + fo0 + i; len; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x874)) : word) m s6a_rom) R HR Hfr Hms).
  7: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCa 50%nat ([false; false] ++ d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(6, EVar 32%nat); (30, EVar 33%nat); (11, EVar 34%nat); (15, EVar 35%nat); (5, EVar 36%nat); (21, ELit 2); (31, ELit (-1));
      (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^17); (36%nat, 2^31); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [P0 + fo0 - dist + i + 2; P0 + fo0 - dist; P0 + fo0 + i; len; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x874)) : word) m s6a_rom) R HR Hfr Hms).
  6: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCa 50%nat ([false; false] ++ d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(6, EVar 32%nat); (30, EVar 33%nat); (11, EVar 34%nat); (15, EVar 35%nat); (5, EVar 36%nat); (21, ELit 2); (31, ELit (-1));
      (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^17); (36%nat, 2^31); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [P0 + fo0 - dist + i + 2; P0 + fo0 - dist; P0 + fo0 + i; len; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x874)) : word) m s6a_rom) R HR Hfr Hms).
  5: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCa 50%nat ([false; false] ++ d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(6, EVar 32%nat); (30, EVar 33%nat); (11, EVar 34%nat); (15, EVar 35%nat); (5, EVar 36%nat); (21, ELit 2); (31, ELit (-1));
      (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^17); (36%nat, 2^31); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [P0 + fo0 - dist + i + 2; P0 + fo0 - dist; P0 + fo0 + i; len; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x874)) : word) m s6a_rom) R HR Hfr Hms).
  4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCa 50%nat ([false; false] ++ d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(6, EVar 32%nat); (30, EVar 33%nat); (11, EVar 34%nat); (15, EVar 35%nat); (5, EVar 36%nat); (21, ELit 2); (31, ELit (-1));
      (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^17); (36%nat, 2^31); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [P0 + fo0 - dist + i + 2; P0 + fo0 - dist; P0 + fo0 + i; len; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x874)) : word) m s6a_rom) R HR Hfr Hms).
  3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCa 50%nat ([false; false] ++ d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(6, EVar 32%nat); (30, EVar 33%nat); (11, EVar 34%nat); (15, EVar 35%nat); (5, EVar 36%nat); (21, ELit 2); (31, ELit (-1));
      (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^17); (36%nat, 2^31); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [P0 + fo0 - dist + i + 2; P0 + fo0 - dist; P0 + fo0 + i; len; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x874)) : word) m s6a_rom) R HR Hfr Hms).
  2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCa 50%nat ([false; false] ++ d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(6, EVar 32%nat); (30, EVar 33%nat); (11, EVar 34%nat); (15, EVar 35%nat); (5, EVar 36%nat); (21, ELit 2); (31, ELit (-1));
      (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^17); (36%nat, 2^31); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [P0 + fo0 - dist + i + 2; P0 + fo0 - dist; P0 + fo0 + i; len; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x874)) : word) m s6a_rom) R HR Hfr Hms).
  1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
      let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
      symexF_open s6a_segs fastCa 50%nat ([false; false] ++ d1 ++ d2 ++ d3) [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(6, EVar 32%nat); (30, EVar 33%nat); (11, EVar 34%nat); (15, EVar 35%nat); (5, EVar 36%nat); (21, ELit 2); (31, ELit (-1));
      (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^17); (36%nat, 2^31); (37%nat, 8); (38%nat, 8); (39%nat, 256)] NoRegions
      [P0 + fo0 - dist + i + 2; P0 + fo0 - dist; P0 + fo0 + i; len; i; k1; k2; fval (is_window s) ob fr] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x874)) : word) m s6a_rom) R HR Hfr Hms).
  56: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  55: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  54: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  53: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  52: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  51: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  50: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  49: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  48: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  47: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  46: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  45: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  44: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  43: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  42: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  41: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  40: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  39: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  38: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  37: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  36: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  35: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  34: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  33: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  32: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  31: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  30: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  29: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  28: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  27: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  26: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  25: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  24: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  23: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  22: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  21: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  20: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  19: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  18: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  17: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  16: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  15: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  14: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  13: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  12: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  11: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  10: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  9: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  8: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  7: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  5: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  4: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  3: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  2: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  1: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
  48: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  47: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  46: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  45: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  44: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  43: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  42: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  41: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  40: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  39: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  38: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  37: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  36: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  35: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  34: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  33: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  32: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  31: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  30: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  29: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  28: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  27: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  26: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  25: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  24: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  23: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  22: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  21: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  20: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  19: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  18: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  17: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  16: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  15: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  14: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  13: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  12: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  11: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  10: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  9: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  8: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  7: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  6: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  4: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  3: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  2: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  1: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  48: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  47: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  46: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  45: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  44: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  43: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  42: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  41: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  40: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  39: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  38: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  37: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  36: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  35: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  34: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  33: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  32: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  31: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  30: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  29: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  28: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  27: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  26: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  25: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  24: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  23: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  22: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  21: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  20: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  19: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  18: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  17: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  16: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  15: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  14: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  13: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  12: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  11: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  10: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  9: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  8: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  7: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  6: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  5: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  4: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  2: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  1: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  32: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  31: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  30: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  29: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  28: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  27: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  26: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  25: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  24: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  23: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  22: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  21: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  20: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  19: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  18: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  17: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  16: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  15: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  14: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  13: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  12: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  11: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  10: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  9: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  8: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  7: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  6: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  5: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  4: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  3: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  2: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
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
  40: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  39: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  38: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  37: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  36: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  35: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  34: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  33: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  32: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  31: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  30: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  29: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  28: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  27: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  26: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  25: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  24: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  23: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  22: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  21: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  20: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  19: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  18: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  17: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  16: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  15: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  14: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  13: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  12: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  11: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  10: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  9: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  8: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  7: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  6: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  5: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  4: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  3: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  2: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
  1: try (eapply (src_read C SV m ob (fo0 + i + 2) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; lia]).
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
  1: try (rewrite ?szwrap32_small by lia; post_bnd).
  24: guards.
  23: guards.
  22: guards.
  21: guards.
  20: guards.
  19: guards.
  18: guards.
  17: guards.
  16: guards.
  15: guards.
  14: guards.
  13: guards.
  12: guards.
  11: guards.
  10: guards.
  9: guards.
  8: guards.
  7: guards.
  6: guards.
  5: guards.
  4: guards.
  3: guards.
  2: guards.
  1: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DCB2-LEFT" G end.
  all: replace (P0 + fo0 + i + 2) with (P0 + (fo0 + i + 2)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [exact HM1|].
  all: symex_reg HR (15%bv : reg) as A15; symex_reg HR (5%bv : reg) as A5.
  all: split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
  all: split; [rewrite A5; f_equal; lia|].
  8: split; [intros Hlp; first [ exfalso; lia
                                 | symex_reg HR (6%bv : reg) as A6; symex_reg HR (28%bv : reg) as A28;
                                   split; [rewrite A6; f_equal; post_bnd | rewrite A28; f_equal; post_bnd] ] |].
  7: split; [intros Hlp; first [ exfalso; lia
                                 | symex_reg HR (6%bv : reg) as A6; symex_reg HR (28%bv : reg) as A28;
                                   split; [rewrite A6; f_equal; post_bnd | rewrite A28; f_equal; post_bnd] ] |].
  6: split; [intros Hlp; first [ exfalso; lia
                                 | symex_reg HR (6%bv : reg) as A6; symex_reg HR (28%bv : reg) as A28;
                                   split; [rewrite A6; f_equal; post_bnd | rewrite A28; f_equal; post_bnd] ] |].
  5: split; [intros Hlp; first [ exfalso; lia
                                 | symex_reg HR (6%bv : reg) as A6; symex_reg HR (28%bv : reg) as A28;
                                   split; [rewrite A6; f_equal; post_bnd | rewrite A28; f_equal; post_bnd] ] |].
  4: split; [intros Hlp; first [ exfalso; lia
                                 | symex_reg HR (6%bv : reg) as A6; symex_reg HR (28%bv : reg) as A28;
                                   split; [rewrite A6; f_equal; post_bnd | rewrite A28; f_equal; post_bnd] ] |].
  3: split; [intros Hlp; first [ exfalso; lia
                                 | symex_reg HR (6%bv : reg) as A6; symex_reg HR (28%bv : reg) as A28;
                                   split; [rewrite A6; f_equal; post_bnd | rewrite A28; f_equal; post_bnd] ] |].
  2: split; [intros Hlp; first [ exfalso; lia
                                 | symex_reg HR (6%bv : reg) as A6; symex_reg HR (28%bv : reg) as A28;
                                   split; [rewrite A6; f_equal; post_bnd | rewrite A28; f_equal; post_bnd] ] |].
  1: split; [intros Hlp; first [ exfalso; lia
                                 | symex_reg HR (6%bv : reg) as A6; symex_reg HR (28%bv : reg) as A28;
                                   split; [rewrite A6; f_equal; post_bnd | rewrite A28; f_equal; post_bnd] ] |].
  all: fr_weak Hfr.
Qed.

Local Ltac frs Hr := first [ reflexivity | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain3 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac via1 Ha H :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.

End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
