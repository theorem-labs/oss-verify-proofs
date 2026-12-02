(*            (shared C5               , rules                ):                          ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (                ), seat of             ,           ;                   ifbk (my copy of        's                          ) from                    md5         ): the Walk section over
   Both/J6BA/IfwCtxA.iff_pre_wA (infback.c's fixed tables, the window free, the footprint in the record), in the
   footprint form (symexF / mstepsF). Top-level definitions stay Both/J6A's. GENERATED. 
   EDITION 3: with the sections over C of the non-walk part Both/J6A/If6a_1.v md5           
   EDITION 4: the access tactic also tries every footprint fact (acc_any). EDITION 5: mstepsF_refl -> mstepsF_refl. *)
(* b2 (                ), seat of             ,             the WALK part of the both twin of             , split by name (            's              ): the template's section Walk whole (prologue_stepA), with the template's Require lines and one more, of If6a_1.v, which keeps the definitions and the step-free lemmas. A text that cites a result named here Requires this text. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpec6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfFpTac.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* edition 3: the section TablesA of the non-walk part                  , over this twin's context *)
Section TablesA.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state} {c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall} {r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint}.
Variable C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.iff_pre_wA RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_LO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_HI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.

Lemma lc_pos_evenA : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) mod 2 = 0.
Proof using C.
  pose proof (ifp_S C) as HS. pose proof (proj2 (ifp_align C)) as HalS. pose proof (ifp_r_lencode C) as Hr.
  destruct (is_lencode s) as [ofs| |]; cbn [codeptr_addr]; unfold IbCtx6a.IB_LENFIX, IbCtx6a.IB_DISTFIX.
  - cbn in Hr. split; [lia|]. replace (S + 1384 + 4 * ofs) with (S + 8 * 173 + 4 * ofs) by lia. clear - HalS Hr. Z.to_euclidean_division_equations; lia.
  - split; reflexivity.
  - split; reflexivity.
Qed.
Lemma dc_pos_evenA : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s) mod 2 = 0.
Proof using C.
  pose proof (ifp_S C) as HS. pose proof (proj2 (ifp_align C)) as HalS. pose proof (ifp_r_distcode C) as Hr.
  destruct (is_distcode s) as [ofs| |]; cbn [codeptr_addr]; unfold IbCtx6a.IB_LENFIX, IbCtx6a.IB_DISTFIX.
  - cbn in Hr. split; [lia|]. replace (S + 1384 + 4 * ofs) with (S + 8 * 173 + 4 * ofs) by lia. clear - HalS Hr. Z.to_euclidean_division_equations; lia.
  - split; reflexivity.
  - split; reflexivity.
Qed.
End TablesA.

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
Let Hret := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_ret C.
Let Hzin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_in C. Let Hzain := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_ain C. Let Hzout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_out C. Let Hzaout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_aout C. Let Hzst := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_state C.
Let Hsc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_scalars C. Let Hcodes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_codes C. Let Hcodes_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_codes_b C.
Let Hwin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_win C. Let Hwin_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_win_b C. Let Hinp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_in C. Let Hinp_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_in_b C.
Let Hout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_out C. Let Hout_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_out_b C. Let Hrod := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rod C.
Let Hsp0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= sp := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_sp C).   (* [comment removed for export] *) Let Hsp1 : sp + 272 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_sp C).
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
(* [comment removed for export] *)
Let HalZ : ZP mod 8 = 0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_align C). Let HalS : S mod 8 = 0 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_align C).
Let HI17 : 0 < I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_hi C).   (* [comment removed for export] *)
Let HWpos : 0 < WN -> 0 < WB := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_hi C).
(* the footprint (J6BA/IfwCtxA's record, J6BA/IfwShA's code tables) *)
Let Rgf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgf C. Let RgZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgZ C. Let RgS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgS C. Let RgI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgI C. Let RgP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgP C.
Let RgW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgW C. Let RgL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgL C. Let RgD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgD C. Let Rgimg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgimg C.
Let RsZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsZ C. Let RsS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsS C. Let RsI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsI C. Let RsP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsP C. Let RsW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsW C.
Let RsL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsL C. Let RsD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsD C.
Let Rlc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.lc_rng C. Let Rdc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.dc_rng C. Let Rslc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.lc_rsh C. Let Rsdc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.dc_rsh C.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac slot_cell :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; [|cbn; lia|cbn; lia|lia|cbn; lia|cbn; lia] ]).
(*      (           ,                  ): slot_cell's lias over the frame bounds alone first (the whole-context lia as
   the fallback), as in my J6AF Iff1 edition 2; mliaq = relevance pruning before the division equations *)
Local Ltac slia_spU :=
  first [ solve [ match goal with A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= sp, B : sp + 272 < 2 ^ 63 |- _ =>
                    clear - A B; lia end ]
        | lia ].
Local Ltac slot_cellF :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; slia_spU
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; [|cbn; slia_spU|cbn; slia_spU|slia_spU|cbn; slia_spU|cbn; slia_spU] ]).
Local Ltac mliaq := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.zify_prune_relevant; Z.to_euclidean_division_equations; lia.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Hypothesis HSB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem.
Hypothesis HZz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem ZP 112.
Hypothesis HSz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem S 7176.
Hypothesis Hrng_f : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng sp 272.
Hypothesis Hrng_Z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
Hypothesis Hrng_S : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.

(** a shadow read of a byte in a client range, against a client write range: DUA/LayoutA.shadow_apart_or *)
Local Ltac apart :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + _ <= _ \/ _ <= ?x / 2 ^ 3 + _ =>
      let Qa := fresh "Qa" in
      first [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 sp 272 x Hrng_Z Hrng_f ltac:(lia)) as Qa
            | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 sp 272 x Hrng_S Hrng_f ltac:(lia)) as Qa ];
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Qa; lia
  end.

Local Notation KRa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.KREGSa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) LC DC).
Local Notation MEMIa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.MEMINV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) ZP S P0).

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
(*      (           ,                    ): each obF_X = obF_X_A; obF_X_B, the block's text cut at a `;` *)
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
(*           e2: the frame-slot reads of the SAVEDa block by five proof-local facts (passed as arguments), every literal
   premise by a boolean check; slot_cellF stays the fallback in each cell sentence *)
Local Ltac slot_litG := apply Z.leb_le; reflexivity.
(* the store / slot shape is matched SYNTACTICALLY first and only the matching fact is applied (round ifb12: a FAILING
   `apply` of a mismatched fact unfolds cell / rdn against the store chain and did not finish in 30 s) *)
Local Ltac slot_cellG cws cws0 cwo cwob0 cwoa0 :=
  repeat lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp) _) sp _ _ => apply cws0
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + ?o)) _) (sp + ?o) _ _ => apply cws; slot_litG
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp) _) (sp + _) _ _ => apply cwob0; [ | slot_litG | slot_litG ]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + _)) _) sp _ _ => apply cwoa0; [ | slot_litG | slot_litG ]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + _)) _) (sp + _) _ _ =>
      apply cwo; [ | slot_litG | slot_litG | slot_litG | slot_litG | first [left; slot_litG | right; slot_litG] ]
  end.
(*           Ifb1 speed edition e1 (    , over            's B1h): the per-goal mlia / ub_nullkeep sentences, the
   KREGSa conjuncts (one per sentence), the store side goals and the two mlia cells try a fast closer first (lia over
   named range facts, a literal check, ring); the B1h tactic stays as the fallback *)
Lemma prologue_stepA : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + 272) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r < 2 ^ 32 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x2f4)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRa R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.VREGSa I0 P0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ff0_of s c) R /\ MEMIa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.SAVEDa S P0 WB ZP regs X) m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 14 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
Proof using HDC0 HDC1 HDCN0 HI0 HI1 HI17 HLC0 HLC1 HLCN0 HON HP0 HP1 HS0 HS1 HSB HSz HW0 HW1 HWN0 HZP0 HZP1 HZz Hain0 Hain1 HalS HalZ Haout0 Hbeg_eq Hbits0 Hbits1 Hd_spS Hd_spZ Hdistbits0 Hdistbits1 Hhold0 Hhold64 Hlenbits0 Hlenbits1 Hmap_sp Hnin0 Hnin1 Hnout0 Hout Hout_b Hpow_db0 Hpow_db1 Hpow_lb0 Hpow_lb1 Hrng_S Hrng_Z Hrng_f Hroom Hsc Hsp0 Hsp1 Hwhave0 Hwhave1 Hwnext0 Hwnext1 Hwsize0 Hwsize1 Hxbeg0 Hxbeg1 Hzain Hzaout Hzin Hzout Hzst RgS RgZ Rgf Rgimg RsS RsZ.
  intros regs H10 H11 H2 Hir.
  pose proof Hmap_sp as Hm. unfold mapped in Hm.
  pose proof (shbase_cells s6a_segs mem HSB) as (Hgot & Hvar).
  assert (HZb : ZP + 112 <= 2 ^ 59) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_Z; lia).
  assert (HSb : S + 7176 <= 2 ^ 59) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_S; lia).
  unfold cell in Hgot, Hvar.
  change (rdn s6a_segs mem (zw A_SHGOT) 8 = Some (Z_to_le_bytes 8 A_SHVAR))
    with (rdn s6a_segs mem (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) in Hgot.
  change (rdn s6a_segs mem (zw A_SHVAR) 8 = Some (Z_to_le_bytes 8 SHB))
    with (rdn s6a_segs mem (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) in Hvar.
  pose proof (islw_wsize _ _ _ _ _ _ _ Hsc) as Fwsize. pose proof (islw_whave _ _ _ _ _ _ _ Hsc) as Fwhave.
  pose proof (islw_wnext _ _ _ _ _ _ _ Hsc) as Fwnext.
  pose proof (islw_window _ _ _ _ _ _ _ Hsc) as Fwindow. cbn [q_window] in Fwindow.
  pose proof (islw_hold _ _ _ _ _ _ _ Hsc) as Fhold. pose proof (islw_bits _ _ _ _ _ _ _ Hsc) as Fbits.
  pose proof (islw_lencode _ _ _ _ _ _ _ Hsc) as Flencode. pose proof (islw_distcode _ _ _ _ _ _ _ Hsc) as Fdistcode.
  pose proof (islw_lenbits _ _ _ _ _ _ _ Hsc) as Flenbits. pose proof (islw_distbits _ _ _ _ _ _ _ Hsc) as Fdistbits.
  pose proof Hzin as Hzin0. rewrite Z.add_0_r in Hzin0.
  pose proof (lc_pos_evenA C) as [HLCp HLCe]. pose proof (dc_pos_evenA C) as [HDCp HDCe].
  pose proof (land7_mod8 ZP ltac:(lia)) as HZ7. pose proof (land7_mod8 S ltac:(lia)) as HS7.
  clear Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hrod Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW Hmap_P Hmap_Z Hmap_S.
  time symexF_open s6a_segs fastCa0 260%nat
    [false; false; true; true; false; false; false; true; false; false; false; false; false; false; false; false; false; false; true; true; false; true; true; false; false; false; false]
    [RVal (ELit A_SHVAR); RVal (ELit SHB);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EAdd (EVar 48%nat) (EVar 49%nat)); RVal (EVar 35%nat);
     RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0); RVal (EAdd (EVar 50%nat) (EVar 51%nat));
     RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat);
     RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat)]
    [(10, EVar 32%nat); (11, EVar 33%nat); (2, EAdd (EVar 34%nat) (ELit 272))]
    [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 2^32); (38%nat, 2^31); (39%nat, 2^31);
     (40%nat, 2^31); (41%nat, 2^63); (42%nat, 2^64); (43%nat, 64); (44%nat, 2^63); (45%nat, 2^63); (46%nat, 16); (47%nat, 16);
     (48%nat, 2^63); (49%nat, 2^63); (50%nat, 2^63); (51%nat, 2^32)] NoRegions
    [ZP; ir_out r; sp; S; ic_avail_in c; ic_avail_out c; is_wsize s; is_whave s; is_wnext s; WB; is_hold s; is_bits s; LC; DC;
     is_lenbits s; is_distbits s; I0; ic_next_in c; P0; ic_next_out c] NoVals F0 F0' RNG
    (mkst regs ((waddr! AddrAU.f_inflate_fast) : word) mem s6a_rom) R HR Hfr Hms.
  7: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
  7: try (clear PGTAG; obF_acc_B).
  6: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
  73: try (clear PGTAG; obF_acc_B).
  72: try (clear PGTAG; obF_acc_B).
  71: try (clear PGTAG; obF_acc_B).
  70: try (clear PGTAG; obF_acc_B).
  69: try (clear PGTAG; obF_acc_B).
  68: try (clear PGTAG; obF_acc_B).
  67: try (clear PGTAG; obF_acc_B).
  66: try (clear PGTAG; obF_acc_B).
  65: try (clear PGTAG; obF_acc_B).
  64: try (clear PGTAG; obF_acc_B).
  63: try (clear PGTAG; obF_acc_B).
  62: try (clear PGTAG; obF_acc_B).
  61: try (clear PGTAG; obF_acc_B).
  60: try (clear PGTAG; obF_acc_B).
  59: try (clear PGTAG; obF_acc_B).
  58: try (clear PGTAG; obF_acc_B).
  57: try (clear PGTAG; obF_acc_B).
  56: try (clear PGTAG; obF_acc_B).
  55: try (clear PGTAG; obF_acc_B).
  54: try (clear PGTAG; obF_acc_B).
  53: try (clear PGTAG; obF_acc_B).
  52: try (clear PGTAG; obF_acc_B).
  51: try (clear PGTAG; obF_acc_B).
  50: try (clear PGTAG; obF_acc_B).
  49: try (clear PGTAG; obF_acc_B).
  48: try (clear PGTAG; obF_acc_B).
  47: try (clear PGTAG; obF_acc_B).
  46: try (clear PGTAG; obF_acc_B).
  45: try (clear PGTAG; obF_acc_B).
  44: try (clear PGTAG; obF_acc_B).
  43: try (clear PGTAG; obF_acc_B).
  42: try (clear PGTAG; obF_acc_B).
  41: try (clear PGTAG; obF_acc_B).
  40: try (clear PGTAG; obF_acc_B).
  39: try (clear PGTAG; obF_acc_B).
  38: try (clear PGTAG; obF_acc_B).
  37: try (clear PGTAG; obF_acc_B).
  36: try (clear PGTAG; obF_acc_B).
  35: try (clear PGTAG; obF_acc_B).
  34: try (clear PGTAG; obF_acc_B).
  33: try (clear PGTAG; obF_acc_B).
  32: try (clear PGTAG; obF_acc_B).
  31: try (clear PGTAG; obF_acc_B).
  30: try (clear PGTAG; obF_acc_B).
  29: try (clear PGTAG; obF_acc_B).
  28: try (clear PGTAG; obF_acc_B).
  27: try (clear PGTAG; obF_acc_B).
  26: try (clear PGTAG; obF_acc_B).
  25: try (clear PGTAG; obF_acc_B).
  24: try (clear PGTAG; obF_acc_B).
  23: try (clear PGTAG; obF_acc_B).
  22: try (clear PGTAG; obF_acc_B).
  21: try (clear PGTAG; obF_acc_B).
  20: try (clear PGTAG; obF_acc_B).
  19: try (clear PGTAG; obF_acc_B).
  18: try (clear PGTAG; obF_acc_B).
  17: try (clear PGTAG; obF_acc_B).
  16: try (clear PGTAG; obF_acc_B).
  15: try (clear PGTAG; obF_acc_B).
  14: try (clear PGTAG; obF_acc_B).
  13: try (clear PGTAG; obF_acc_B).
  12: try (clear PGTAG; obF_acc_B).
  11: try (clear PGTAG; obF_acc_B).
  10: try (clear PGTAG; obF_acc_B).
  9: try (clear PGTAG; obF_acc_B).
  8: try (clear PGTAG; obF_acc_B).
  7: try (clear PGTAG; obF_acc_B).
  6: try (clear PGTAG; obF_acc_B).
  5: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
  5: try (clear PGTAG; obF_acc_B).
  4: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
  4: try (clear PGTAG; obF_acc_B).
  3: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
  3: try (clear PGTAG; obF_acc_B).
  2: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
  2: try (clear PGTAG; obF_acc_B).
  1: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
  1: try (clear PGTAG; obF_acc_B).
  6: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- rg_goals _ _ _ _ => obF_sok_A end).
  6: try (clear PGTAG; obF_sok_B).
  5: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- rg_goals _ _ _ _ => obF_sok_A end).
  58: try (clear PGTAG; obF_sok_B).
  57: try (clear PGTAG; obF_sok_B).
  56: try (clear PGTAG; obF_sok_B).
  55: try (clear PGTAG; obF_sok_B).
  54: try (clear PGTAG; obF_sok_B).
  53: try (clear PGTAG; obF_sok_B).
  52: try (clear PGTAG; obF_sok_B).
  51: try (clear PGTAG; obF_sok_B).
  50: try (clear PGTAG; obF_sok_B).
  49: try (clear PGTAG; obF_sok_B).
  48: try (clear PGTAG; obF_sok_B).
  47: try (clear PGTAG; obF_sok_B).
  46: try (clear PGTAG; obF_sok_B).
  45: try (clear PGTAG; obF_sok_B).
  44: try (clear PGTAG; obF_sok_B).
  43: try (clear PGTAG; obF_sok_B).
  42: try (clear PGTAG; obF_sok_B).
  41: try (clear PGTAG; obF_sok_B).
  40: try (clear PGTAG; obF_sok_B).
  39: try (clear PGTAG; obF_sok_B).
  38: try (clear PGTAG; obF_sok_B).
  37: try (clear PGTAG; obF_sok_B).
  36: try (clear PGTAG; obF_sok_B).
  35: try (clear PGTAG; obF_sok_B).
  34: try (clear PGTAG; obF_sok_B).
  33: try (clear PGTAG; obF_sok_B).
  32: try (clear PGTAG; obF_sok_B).
  31: try (clear PGTAG; obF_sok_B).
  30: try (clear PGTAG; obF_sok_B).
  29: try (clear PGTAG; obF_sok_B).
  28: try (clear PGTAG; obF_sok_B).
  27: try (clear PGTAG; obF_sok_B).
  26: try (clear PGTAG; obF_sok_B).
  25: try (clear PGTAG; obF_sok_B).
  24: try (clear PGTAG; obF_sok_B).
  23: try (clear PGTAG; obF_sok_B).
  22: try (clear PGTAG; obF_sok_B).
  21: try (clear PGTAG; obF_sok_B).
  20: try (clear PGTAG; obF_sok_B).
  19: try (clear PGTAG; obF_sok_B).
  18: try (clear PGTAG; obF_sok_B).
  17: try (clear PGTAG; obF_sok_B).
  16: try (clear PGTAG; obF_sok_B).
  15: try (clear PGTAG; obF_sok_B).
  14: try (clear PGTAG; obF_sok_B).
  13: try (clear PGTAG; obF_sok_B).
  12: try (clear PGTAG; obF_sok_B).
  11: try (clear PGTAG; obF_sok_B).
  10: try (clear PGTAG; obF_sok_B).
  9: try (clear PGTAG; obF_sok_B).
  8: try (clear PGTAG; obF_sok_B).
  7: try (clear PGTAG; obF_sok_B).
  6: try (clear PGTAG; obF_sok_B).
  5: try (clear PGTAG; obF_sok_B).
  4: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- rg_goals _ _ _ _ => obF_sok_A end).
  4: try (clear PGTAG; obF_sok_B).
  3: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- rg_goals _ _ _ _ => obF_sok_A end).
  3: try (clear PGTAG; obF_sok_B).
  2: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- rg_goals _ _ _ _ => obF_sok_A end).
  2: try (clear PGTAG; obF_sok_B).
  1: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- rg_goals _ _ _ _ => obF_sok_A end).
  1: try (clear PGTAG; obF_sok_B).
  all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  19: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  19: try (clear PGTAG; obF_vb_B).
  18: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  18: try (clear PGTAG; obF_vb_B).
  17: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  17: try (clear PGTAG; obF_vb_B).
  16: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  16: try (clear PGTAG; obF_vb_B).
  15: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  15: try (clear PGTAG; obF_vb_B).
  14: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  14: try (clear PGTAG; obF_vb_B).
  13: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  13: try (clear PGTAG; obF_vb_B).
  12: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  12: try (clear PGTAG; obF_vb_B).
  11: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  11: try (clear PGTAG; obF_vb_B).
  10: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  10: try (clear PGTAG; obF_vb_B).
  9: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  9: try (clear PGTAG; obF_vb_B).
  8: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  8: try (clear PGTAG; obF_vb_B).
  7: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  7: try (clear PGTAG; obF_vb_B).
  6: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  6: try (clear PGTAG; obF_vb_B).
  5: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  5: try (clear PGTAG; obF_vb_B).
  4: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  4: try (clear PGTAG; obF_vb_B).
  3: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  43: try (clear PGTAG; obF_vb_B).
  42: try (clear PGTAG; obF_vb_B).
  41: try (clear PGTAG; obF_vb_B).
  40: try (clear PGTAG; obF_vb_B).
  39: try (clear PGTAG; obF_vb_B).
  38: try (clear PGTAG; obF_vb_B).
  37: try (clear PGTAG; obF_vb_B).
  36: try (clear PGTAG; obF_vb_B).
  35: try (clear PGTAG; obF_vb_B).
  34: try (clear PGTAG; obF_vb_B).
  33: try (clear PGTAG; obF_vb_B).
  32: try (clear PGTAG; obF_vb_B).
  31: try (clear PGTAG; obF_vb_B).
  30: try (clear PGTAG; obF_vb_B).
  29: try (clear PGTAG; obF_vb_B).
  28: try (clear PGTAG; obF_vb_B).
  27: try (clear PGTAG; obF_vb_B).
  26: try (clear PGTAG; obF_vb_B).
  25: try (clear PGTAG; obF_vb_B).
  24: try (clear PGTAG; obF_vb_B).
  23: try (clear PGTAG; obF_vb_B).
  22: try (clear PGTAG; obF_vb_B).
  21: try (clear PGTAG; obF_vb_B).
  20: try (clear PGTAG; obF_vb_B).
  19: try (clear PGTAG; obF_vb_B).
  18: try (clear PGTAG; obF_vb_B).
  17: try (clear PGTAG; obF_vb_B).
  16: try (clear PGTAG; obF_vb_B).
  15: try (clear PGTAG; obF_vb_B).
  14: try (clear PGTAG; obF_vb_B).
  13: try (clear PGTAG; obF_vb_B).
  12: try (clear PGTAG; obF_vb_B).
  11: try (clear PGTAG; obF_vb_B).
  10: try (clear PGTAG; obF_vb_B).
  9: try (clear PGTAG; obF_vb_B).
  8: try (clear PGTAG; obF_vb_B).
  7: try (clear PGTAG; obF_vb_B).
  6: try (clear PGTAG; obF_vb_B).
  5: try (clear PGTAG; obF_vb_B).
  4: try (clear PGTAG; obF_vb_B).
  3: try (clear PGTAG; obF_vb_B).
  2: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  2: try (clear PGTAG; obF_vb_B).
  1: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  1: try (clear PGTAG; obF_vb_B).
  all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  17: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  17: try (clear PGTAG; obF_sc_B).
  16: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  16: try (clear PGTAG; obF_sc_B).
  15: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  15: try (clear PGTAG; obF_sc_B).
  14: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  14: try (clear PGTAG; obF_sc_B).
  13: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  13: try (clear PGTAG; obF_sc_B).
  12: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  12: try (clear PGTAG; obF_sc_B).
  11: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  11: try (clear PGTAG; obF_sc_B).
  10: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  10: try (clear PGTAG; obF_sc_B).
  9: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  9: try (clear PGTAG; obF_sc_B).
  8: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  8: try (clear PGTAG; obF_sc_B).
  7: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  7: try (clear PGTAG; obF_sc_B).
  6: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  6: try (clear PGTAG; obF_sc_B).
  5: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  5: try (clear PGTAG; obF_sc_B).
  4: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  4: try (clear PGTAG; obF_sc_B).
  3: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  3: try (clear PGTAG; obF_sc_B).
  2: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  2: try (clear PGTAG; obF_sc_B).
  1: try ((assert (PGTAG : True) by exact I); lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  77: try (clear PGTAG; obF_sc_B).
  76: try (clear PGTAG; obF_sc_B).
  75: try (clear PGTAG; obF_sc_B).
  74: try (clear PGTAG; obF_sc_B).
  73: try (clear PGTAG; obF_sc_B).
  72: try (clear PGTAG; obF_sc_B).
  71: try (clear PGTAG; obF_sc_B).
  70: try (clear PGTAG; obF_sc_B).
  69: try (clear PGTAG; obF_sc_B).
  68: try (clear PGTAG; obF_sc_B).
  67: try (clear PGTAG; obF_sc_B).
  66: try (clear PGTAG; obF_sc_B).
  65: try (clear PGTAG; obF_sc_B).
  64: try (clear PGTAG; obF_sc_B).
  63: try (clear PGTAG; obF_sc_B).
  62: try (clear PGTAG; obF_sc_B).
  61: try (clear PGTAG; obF_sc_B).
  60: try (clear PGTAG; obF_sc_B).
  59: try (clear PGTAG; obF_sc_B).
  58: try (clear PGTAG; obF_sc_B).
  57: try (clear PGTAG; obF_sc_B).
  56: try (clear PGTAG; obF_sc_B).
  55: try (clear PGTAG; obF_sc_B).
  54: try (clear PGTAG; obF_sc_B).
  53: try (clear PGTAG; obF_sc_B).
  52: try (clear PGTAG; obF_sc_B).
  51: try (clear PGTAG; obF_sc_B).
  50: try (clear PGTAG; obF_sc_B).
  49: try (clear PGTAG; obF_sc_B).
  48: try (clear PGTAG; obF_sc_B).
  47: try (clear PGTAG; obF_sc_B).
  46: try (clear PGTAG; obF_sc_B).
  45: try (clear PGTAG; obF_sc_B).
  44: try (clear PGTAG; obF_sc_B).
  43: try (clear PGTAG; obF_sc_B).
  42: try (clear PGTAG; obF_sc_B).
  41: try (clear PGTAG; obF_sc_B).
  40: try (clear PGTAG; obF_sc_B).
  39: try (clear PGTAG; obF_sc_B).
  38: try (clear PGTAG; obF_sc_B).
  37: try (clear PGTAG; obF_sc_B).
  36: try (clear PGTAG; obF_sc_B).
  35: try (clear PGTAG; obF_sc_B).
  34: try (clear PGTAG; obF_sc_B).
  33: try (clear PGTAG; obF_sc_B).
  32: try (clear PGTAG; obF_sc_B).
  31: try (clear PGTAG; obF_sc_B).
  30: try (clear PGTAG; obF_sc_B).
  29: try (clear PGTAG; obF_sc_B).
  28: try (clear PGTAG; obF_sc_B).
  27: try (clear PGTAG; obF_sc_B).
  26: try (clear PGTAG; obF_sc_B).
  25: try (clear PGTAG; obF_sc_B).
  24: try (clear PGTAG; obF_sc_B).
  23: try (clear PGTAG; obF_sc_B).
  22: try (clear PGTAG; obF_sc_B).
  21: try (clear PGTAG; obF_sc_B).
  20: try (clear PGTAG; obF_sc_B).
  19: try (clear PGTAG; obF_sc_B).
  18: try (clear PGTAG; obF_sc_B).
  17: try (clear PGTAG; obF_sc_B).
  16: try (clear PGTAG; obF_sc_B).
  15: try (clear PGTAG; obF_sc_B).
  14: try (clear PGTAG; obF_sc_B).
  13: try (clear PGTAG; obF_sc_B).
  12: try (clear PGTAG; obF_sc_B).
  11: try (clear PGTAG; obF_sc_B).
  10: try (clear PGTAG; obF_sc_B).
  9: try (clear PGTAG; obF_sc_B).
  8: try (clear PGTAG; obF_sc_B).
  7: try (clear PGTAG; obF_sc_B).
  6: try (clear PGTAG; obF_sc_B).
  5: try (clear PGTAG; obF_sc_B).
  4: try (clear PGTAG; obF_sc_B).
  3: try (clear PGTAG; obF_sc_B).
  2: try (clear PGTAG; obF_sc_B).
  1: try (clear PGTAG; obF_sc_B).
  37: try apart.
  35: try apart.
  33: try apart.
  31: try apart.
  29: try apart.
  27: try apart.
  25: try apart.
  23: try apart.
  20: try apart.
  18: try apart.
  12: try apart.
  10: try apart.
  5: try apart.
  3: try apart.
  1: try apart.
  23: try sh_rd.
  22: try sh_rd.
  21: try sh_rd.
  20: try sh_rd.
  19: try sh_rd.
  18: try sh_rd.
  17: try sh_rd.
  16: try sh_rd.
  14: try sh_rd.
  13: try sh_rd.
  8: try sh_rd.
  7: try sh_rd.
  3: try sh_rd.
  2: try sh_rd.
  1: try sh_rd.
  all: try symex_read_auto.
  8: try side.
  1: try side.
  6: try first [ lazymatch goal with |- Z.lxor (if 0 <? ?a then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 => let Ha := fresh "Ha" in let Hb := fresh "Hb" in destruct (Z.ltb_spec 0 a) as [Ha|Ha]; [| exfalso; clear - Ha HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; lia]; destruct (Z.ltb_spec c d) as [Hb|Hb]; [exfalso | discriminate]; first [ solve [clear - Hb HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia] | lazymatch type of Hb with Z.lxor ?o ?k < 1 => let HE := fresh "HE" in assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia | clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia | exact Hb]); clear - HE HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia end ] end | ub_nullkeep ].
  4: try first [ lazymatch goal with |- Z.lxor (if 0 <? ?a then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 => let Ha := fresh "Ha" in let Hb := fresh "Hb" in destruct (Z.ltb_spec 0 a) as [Ha|Ha]; [| exfalso; clear - Ha HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; lia]; destruct (Z.ltb_spec c d) as [Hb|Hb]; [exfalso | discriminate]; first [ solve [clear - Hb HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia] | lazymatch type of Hb with Z.lxor ?o ?k < 1 => let HE := fresh "HE" in assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia | clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia | exact Hb]); clear - HE HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia end ] end | ub_nullkeep ].
  2: try first [ lazymatch goal with |- Z.lxor (if 0 <? ?a then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 => let Ha := fresh "Ha" in let Hb := fresh "Hb" in destruct (Z.ltb_spec 0 a) as [Ha|Ha]; [| exfalso; clear - Ha HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; lia]; destruct (Z.ltb_spec c d) as [Hb|Hb]; [exfalso | discriminate]; first [ solve [clear - Hb HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia] | lazymatch type of Hb with Z.lxor ?o ?k < 1 => let HE := fresh "HE" in assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia | clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia | exact Hb]); clear - HE HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; Z.to_euclidean_division_equations; lia end ] end | ub_nullkeep ].
  18: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  17: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  16: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  15: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  14: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  13: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  12: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  11: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  10: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  9: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  8: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  7: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  6: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  5: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  4: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  3: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  2: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  1: try first [ solve [clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | mlia ].
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "PA1-LEFT" G end.
  exists R. eexists. split; [exact Hms|].
  split.
  { unfold KREGSa. cbn [x_last x_end x_beg x_wsize x_whave x_wnext ffx_of]. rewrite !wrap32_eqmod.
    repeat match goal with |- _ /\ _ => split end.
    14: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    13: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    12: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    11: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    10: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    9: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    8: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    7: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    6: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    5: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    4: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    3: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    2: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.
    1: lazymatch goal with |- getr _ ?n = _ => let G := fresh "A" in symex_reg HR n as G; rewrite G; first [ reflexivity | rewrite shadow_of_div; reflexivity | solve [f_equal; clear - HI0 HI1 HI17 Hnin0 Hnin1 Hain0 Hain1 HP0 HP1 Hnout0 Haout0 Hroom Hbeg_eq Hxbeg0 Hxbeg1 HON Hir HZP0 HZP1 HS0 HS1 HZb HSb; try change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia] | f_equal; mlia | rewrite shadow_of_div; f_equal; mlia | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end. }
  split.
  { unfold VREGSa. cbn [f_in f_out f_hold f_bits ff0_of].
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      let G := fresh "A" in symex_reg HR n as G; first [exact G | rewrite G; f_equal; mlia | match goal with |- ?GG => idtac "PA1-VREG" GG end] end. }
  split.
  2:{ split; [symex_reg HR (5%bv : reg) as A5; exact A5|]. split; apply Hfr; reflexivity. }
  split.
  { apply (FINV_weaken (FF0 sp) (FF1 sp P0 (arr_len (ic_outbuf c)))); [| apply FF0_FF1]. unfold FF0.
    repeat first [ apply (FINV_store_sp C); [| first [ apply Z.leb_le; reflexivity | lia ] | cbn; first [ apply Z.leb_le; reflexivity | lia ]]
                 | lazymatch goal with |- FINV _ _ _ _ _ _ _ (wbytes ?M (zw sp) (Z_to_le_bytes 8 ?v)) =>
                     let HF0 := fresh "HF0" in
                     pose proof (FINV_store_sp C nil M 0 8 v) as HF0; rewrite Z.add_0_r in HF0; apply HF0; [| first [ apply Z.leb_le; reflexivity | lia ] | cbn; first [ apply Z.leb_le; reflexivity | lia ]]; clear HF0 end ].
    exact (FINV_init C). }
  split.
  { unfold SAVEDa. cbv beta. cbn [x_wsize x_wnext x_whave x_dmask x_lmask x_beg ffx_of].
    assert (CWS : forall M o v, 0 <= o -> o + 8 <= 272 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + o)) (LinuxProcessSemantics.LinuxProcessSem.BvBase.Z_to_le_bytes 8 v)) (sp + o) 8 v) by (intros cwM cwo cwv cw1 cw2; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; clear - Hsp0 Hsp1 cw1 cw2; lia).
    assert (CWS0 : forall M v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp) (LinuxProcessSemantics.LinuxProcessSem.BvBase.Z_to_le_bytes 8 v)) sp 8 v) by (intros cwM cwv; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; clear - Hsp0 Hsp1; lia).
    assert (CWO : forall M o o2 v v2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp + o) 8 v -> 0 <= o -> o + 8 <= 272 -> 0 <= o2 -> o2 + 8 <= 272 -> o + 8 <= o2 \/ o2 + 8 <= o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + o2)) (LinuxProcessSemantics.LinuxProcessSem.BvBase.Z_to_le_bytes 8 v2)) (sp + o) 8 v) by (intros cwM cwo cwo2 cwv cwv2 cwc cw1 cw2 cw3 cw4 cwd; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [exact cwc | | | | | ]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; clear - Hsp0 Hsp1 cw1 cw2 cw3 cw4 cwd; lia).
    assert (CWOb0 : forall M o v v2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp + o) 8 v -> 8 <= o -> o + 8 <= 272 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp) (LinuxProcessSemantics.LinuxProcessSem.BvBase.Z_to_le_bytes 8 v2)) (sp + o) 8 v) by (intros cwM cwo cwv cwv2 cwc cw1 cw2; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [exact cwc | | | | | ]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; clear - Hsp0 Hsp1 cw1 cw2; lia).
    assert (CWOa0 : forall M o2 v v2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M sp 8 v -> 8 <= o2 -> o2 + 8 <= 272 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + o2)) (LinuxProcessSemantics.LinuxProcessSem.BvBase.Z_to_le_bytes 8 v2)) sp 8 v) by (intros cwM cwo2 cwv cwv2 cwc cw1 cw2; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [exact cwc | | | | | ]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; clear - Hsp0 Hsp1 cw1 cw2; lia).
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | replace (0 <? LC) with true by (symmetry; apply Z.ltb_lt; exact HLCp); reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | rewrite shadow_of_div; reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | rewrite shadow_of_div; reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | rewrite shadow_of_div; reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | rewrite shadow_of_div; reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | rewrite shadow_of_div; reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | rewrite shadow_of_div; reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | first [ solve [rewrite wrap32_eqmod; f_equal; ring] | (rewrite wrap32_eqmod; f_equal; mliaq) | (rewrite wrap32_eqmod; f_equal; mlia) ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | reflexivity ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ first [ solve [slot_cellG CWS CWS0 CWO CWOb0 CWOa0] | slot_cellF ] | first [ solve [f_equal; ring] | (f_equal; mliaq) | (f_equal; mlia) ] ] |].
    apply fcells_nil. }
  split; [apply SAVEDa_ok|].
  split.
  { repeat first [ apply (out_store_sp C); [| first [ apply Z.leb_le; reflexivity | lia ] | cbn; first [ apply Z.leb_le; reflexivity | lia ]]
                 | lazymatch goal with |- cells _ (wbytes ?M (zw sp) (Z_to_le_bytes 8 ?v)) _ _ _ _ _ =>
                     let HO0 := fresh "HO0" in
                     pose proof (out_store_sp C M (arr_get (ic_outbuf c)) 0 8 v) as HO0; rewrite Z.add_0_r in HO0; apply HO0; [| first [ apply Z.leb_le; reflexivity | lia ] | cbn; first [ apply Z.leb_le; reflexivity | lia ]]; clear HO0 end ].
    exact Hout. }
  split; [reflexivity | exact Hout_b].
Qed.
End Walk.
End FXG.
