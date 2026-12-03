(*            (shared C5               , rules                ):                                   ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  2 border Require(s) re-pointed at the twin's D17b/ texts, 27 line(s) changed; nothing else differs *)
(* b1 (                ), seat of             ,             the both twin (ASan + UBSan) of                       no
   machine step. It differs from its template in ONE NUMBER, in two places: inflate_fast's frame below the callees'
   stack top is 272 bytes (B l.126821 `add sp,sp,-272`; my Both/J6BA/IfBkSpec6a.iff_pre_bkA says 272), 240 on
   ASan: `iff_pre_bkA .. M1 (CSP - 272) ..` and `sep (CSP - 272) 272 P L`. lf_FA (the stores LEN makes before the
   call) keeps the template's words: b3's laid lf_mem1 / lfb_mem14 (IbA_LenFast2a) store into (ZP, 36) and
   (S + 96, 12) only. (       staged the same two changes: L5/b3/stage/Both/J6BA/IbA_LenFast5a.v, not built.)
   Comments below are the ASan text's and may name ASan numbers. *)
(* ZIB_A, LEN's fast path (g-residue,           ): the memory at inflate_fast's call on the dsl ASan image (the twin of
   J6BP/IbA_LenFast3p): the back-mode precondition IfBkSpec6a.iff_pre_bkA at infback.c's fixed tables and IbCtx6a's
   read-only range, with inflate_fast's frame the 240 bytes below the callees' stack top (CSP - 240), after LEN's
   stores, from IBMEM and the loop invariant's facts. The state's scalars the walk does not track are read from memory
   (J6BP/IbA_LenFast1p.sfill); the input is just the unread bytes (IbFastShift.ib_normc), whose memory IBMEM holds. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require RefMemcpyLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout IbFastShift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenFast1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbA_LenFast3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRomL6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfBkSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma ret_ok_lf_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_A).
Proof. unfold ret_ok, lf_A. vm_compute. reflexivity. Qed.

Lemma ib_codeptr_addrA : forall v p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_codeptr v p = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v) p.
Proof. intros v [ofs| |]; reflexivity. Qed.

Lemma roda_below_img : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_HI <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi.
Proof. unfold RODA_HI. lia. Qed.

(** the stores LEN makes before the call *)
Definition lf_FA (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v, 36); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 76, 4); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 96, 12)].

Local Ltac dj := let x := fresh "x" in let Hx := fresh "Hx" in let Hin := fresh "Hin" in
  intros x Hx Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges lf_FA] in Hin; lia.

Section Pre.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).

  Lemma lf_pre_bkA : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M M1 : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN -> 6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> 258 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
               0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + j) < 256) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v ->
    (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) i < 256) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 64 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= 15 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= 15 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 ->
    (match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CDyn ofs => 0 <= ofs <= 1444 | _ => True end) ->
    (match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CDyn ofs => 0 <= ofs <= 1444 | _ => True end) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (lf_FA v) M M1 -> (forall x : word, M x <> None -> M1 x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v) 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v + 8) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v + 24) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v + 32) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 96) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 104) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 76) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 ->
    exists u, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfBkSpec6a.iff_pre_bkA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_LO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_HI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi M1 (CSP - 272) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_A)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.sfill (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) u) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IbFastShift.ib_normc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast1p.lf_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v)
                (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v).
  Proof using C.
    intros b I0 M M1 HM Hmd Hhv Hlf Hil Hnx Hib Hwl Hwb Hput Hpl Hws Hh Hb Hwh Hwn Hlb Hdb Hsn Hlc Hdc HA HG
      C0 C8 C24 C32 C80 C88 C64 Hwh1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.lf_s_proj (b_w b)) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13
                                                     & P14 & P15).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (bx_d_ZS v C) as DZS.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwp Mwc Min Mnx Mput Mrng Mctx Minp Mzs Mtab Mfr Msh MmF MmN MmZ MmS MmW MmC
                    Mcs Marr Mrt Minv Maw].
    destruct (Mtab Hmd) as (T1 & T2 & T3 & T4 & T5). clear Mtab.
    destruct Marr as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    destruct Mzs as (Zm & Zs). destruct Mrng as (Mrng0 & Mrng1).
    unfold IB_CSTK in *.
    assert (S47 : bc_S v + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : bc_ZP v + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (MS1 : mapped M1 (bc_S v) 7176) by (intros x Hx; apply HG, MmS, Hx).
    (* the untracked scalars, strm and next: memory's *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 0) 8 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [js Ujs].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 16) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u1 U1].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 24) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u2 U2].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 28) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u3 U3].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 32) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u4 U4].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 40) 8 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u5 U5].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 48) 8 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u6 U6].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 56) 8 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u7 U7].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 68) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u8 U8].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 108) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u9 U9].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 112) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u10 U10].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 116) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u11 U11].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 144) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u12 U12].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 148) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u13 U13].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 152) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u14 U14].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 156) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u15 U15].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 160) 8 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [jn Ujn].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 7164) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u16 U16].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 7168) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u17 U17].
    (* zlib 1.4 (                 ; the     's isu of p11): reqwrap @20 and reqbits @64 are memory's bytes too
       (inflateBackInit_ never writes them) *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 20) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u18 U18].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenFast3p.cell_of_mapped s6a_segs M1 (bc_S v + 64) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u19 U19].
    exists (ISU u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19).
    (* the window and the unread input, in M1 *)
    assert (Hin_r : bc_NIN v <= I0 + ir_next (w_r (b_w b))
                    /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= bc_NIN v + bc_NN v
                    \/ bc_INP v <= I0 + ir_next (w_r (b_w b))
                    /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= bc_INP v + bc_INN v)
      by (destruct Mrng1 as [H0|[Hr|Hr]]; [lia | left; exact Hr | right; exact Hr]).
    clear Mrng1.
    assert (Win1 : cells s6a_segs M1 (bc_W v) 1 1 (bc_WN v) (arr_get (is_window (w_s (b_w b))))).
    { pose proof (bx_d_ZW v C) as DZW. pose proof (bx_d_SW v C) as DSW.
      eapply cells_agree_out; [exact HA | dj | lia | lia | lia | exact Mwc]. }
    assert (In1 : cells s6a_segs M1 (I0 + ir_next (w_r (b_w b))) 1 1 (ir_have (w_r (b_w b)))
                    (fun j => arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j))).
    { pose proof (bx_d_NZ v C) as DNZ. pose proof (bx_d_IZ v C) as DIZ.
      pose proof (bx_d_NS v C) as DNS. pose proof (bx_d_IS v C) as DIS.
      eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Min].
      intros x Hx Hin. cbn [in_franges lf_FA] in Hin. clear - Hx Hin Hin_r DNZ DIZ DNS DIS CS1. lia. }
    assert (Hlen_n : arr_len (ic_input (ib_normc (lf_c (b_w b)))) = ir_have (w_r (b_w b))).
    { unfold ib_normc, lf_c. cbn [ic_input ic_next_in icset_next_in icset_input icset_avail_out icset_next_out
                                   icset_outbuf icset_avail_in]. rewrite arr_len_init. lia. }
    assert (Hget_n : forall j, arr_get (ic_input (ib_normc (lf_c (b_w b)))) j
                               = arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j)).
    { intros j. unfold ib_normc, lf_c. cbn [ic_input ic_next_in icset_next_in icset_input icset_avail_out icset_next_out
                                           icset_outbuf icset_avail_in].
      rewrite arr_get_init_any. f_equal. lia. }
    (* the frame below the callees' stack top, apart from each object *)
    assert (SpC : forall P L, 0 <= P -> 0 < L -> (forall x, P <= x < P + L -> ~ (CSP - 16384 <= x < CSP)) ->
                  sep (CSP - 272) 272 P L).
    { intros P L HP HL H. unfold sep.
      pose proof (ptw_iv P L (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(replace (CSP - 16384 + 16384) with CSP by lia; exact (H x Hx)))). lia. }
    constructor.
    - exact ret_ok_lf_A.
    - cbn [ib_normc lf_c ic_next_in icset_next_in]. rewrite !Z.add_0_r. exact C0.
    - exact C8.
    - exact C24.
    - exact C32.
    - eapply cell_agree_out; [exact HA | dj | lia | lia | exact Zs].
    - (* the scalars *)
      exists js, jn. cbv [isl_vals_w isl_vals list_upd fields isl_layout]. cbn [sfill u_wrap u_havedict u_flags u_dmax
        u_check u_total u_head u_wbits u_length u_offset u_extra u_ncode u_nlen u_ndist u_have u_back u_was
        u_reqwrap u_reqbits is_reqwrap is_reqbits
        is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
        is_wnext is_window is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits
        is_distbits is_ncode is_nlen is_ndist is_have is_next is_sane is_back is_was q_strm q_window].
      rewrite P1, P2, P3, P4, P6, P7, P8, P9, P13, P14, P15.
      repeat split.
      all: first [ assumption
                 | rewrite Z.add_0_r in Ujs; exact Ujs
                 | eapply cell_agree_out; [exact HA | dj | lia | lia | first [ exact Mmode | exact Mlast | exact Mws
                     | exact Cn | exact Mwp | exact T3 | exact T4 | exact Cs
                     | rewrite <- ib_codeptr_addrA; exact T1 | rewrite <- ib_codeptr_addrA; exact T2 ] ] ].
    - cbn [sfill is_codes]. rewrite P10.
      eapply cells_agree_out; [exact HA | dj | lia | lia | lia | exact Cc].
    - cbn [sfill is_codes]. rewrite P10. exact B3.
    - rewrite Hlen_n. intros i Hi. rewrite Hget_n. exact (In1 i Hi).
    - rewrite Hlen_n. intros i Hi. rewrite Hget_n. exact (Hib i Hi).
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. exact Win1.
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. exact Hwb.
    - intros x Hx. rewrite (HA x); [exact (Mrod x Hx)|]. intros Hin. cbn [in_franges lf_FA] in Hin.
      pose proof (bx_o_Z v C) as OZ. pose proof (bx_o_S v C) as OS. pose proof roda_below_img as RB.
      clear - Hx Hin OZ OS RB CS1 CS2. lia.
    - pose proof iba_fixed_ranges as R. pose proof roda_below_img as RB. assert (0 <= RODA_LO) by (unfold RODA_LO; lia). lia.
    - lia.
    - lia.
    - lia.
    - rewrite Hlen_n. lia.
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. lia.
    - pose proof (bx_o_Z v C) as OZ. lia.
    - pose proof (bx_o_S v C) as OS. lia.
    - pose proof (bx_o_W v C) as OW.
      cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. lia.
    - apply SpC; [lia | lia | intros x Hx; exact (proj1 (bx_d_sZ v C x Hx))].
    - apply SpC; [lia | lia | intros x Hx; exact (proj1 (bx_d_sS v C x Hx))].
    - rewrite Hlen_n. apply SpC; [lia | lia |]. intros x Hx.
      destruct Hin_r as [Hr|Hr]; [exact (proj1 (bx_d_sN v C x ltac:(lia))) | exact (proj1 (bx_d_sI v C x ltac:(lia)))].
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. apply SpC; [lia | lia | intros x Hx; exact (proj1 (bx_d_sW v C x Hx))].
    - pose proof (bx_d_ZW v C) as DZW.
      unfold sep. cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
                       icset_avail_in]. rewrite P5, Hwl. lia.
    - pose proof (bx_d_SW v C) as DSW.
      unfold sep. cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
                       icset_avail_in]. rewrite P5, Hwl. lia.
    - pose proof (bx_d_NW v C) as DNW. pose proof (bx_d_IW v C) as DIW.
      unfold sep. cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
                       icset_avail_in]. rewrite P5, Hwl, Hlen_n. clear - Hin_r DNW DIW Hhv. lia.
    - unfold sep. lia.
    - pose proof (bx_d_NZ v C) as DNZ. pose proof (bx_d_IZ v C) as DIZ.
      unfold sep. rewrite Hlen_n. clear - Hin_r DNZ DIZ Hhv. lia.
    - pose proof (bx_d_NS v C) as DNS. pose proof (bx_d_IS v C) as DIS.
      unfold sep. rewrite Hlen_n. clear - Hin_r DNS DIS Hhv. lia.
    - intros x Hx. apply HG, Mcs. lia.
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. intros x Hx. apply HG, MmW, Hx.
    - intros x Hx. apply HG, MmZ, Hx.
    - exact MS1.
    - split; [exact CZ3 | clear - CS3; Z.div_mod_to_equations; lia].
    - clear - Hin_r NI4 CI1 Hhv. lia.
    - cbn [ib_normc lf_c ic_next_in ic_avail_in icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
           icset_avail_in]. rewrite Hlen_n. lia.
    - cbn [ib_normc lf_c ic_outbuf ic_next_out ic_avail_out icset_next_in icset_input icset_avail_out icset_next_out
           icset_outbuf icset_avail_in]. rewrite P5, Hwl. lia.
    - cbn [ib_normc lf_c lf_r ir_out irset_out ic_next_out ic_avail_out icset_next_in icset_input icset_avail_out
           icset_next_out icset_outbuf icset_avail_in]. rewrite P3. lia.
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. lia.
    - cbn [sfill is_hold is_bits]. rewrite P14, P15. exact Hh.
    - cbn [sfill is_bits]. rewrite P15. exact Hb.
    - cbn [sfill is_wsize is_whave is_wnext]. rewrite P3, P4. lia.
    - cbn [sfill is_lenbits is_distbits]. rewrite P8, P9. lia.
    - cbn [sfill is_sane]. rewrite P13. exact Hsn.
    - cbn [sfill is_lencode]. rewrite P6. exact Hlc.
    - cbn [sfill is_distcode]. rewrite P7. exact Hdc.
    - intros m Hm. exact (iba_lenfix_cells m Hm).
    - intros m Hm. exact (iba_distfix_cells m Hm).
    - pose proof iba_fixed_ranges as R. lia.
  Qed.
End Pre.
End FXG.
